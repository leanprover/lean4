// Lean compiler output
// Module: Lean.Level
// Imports: public import Init.Data.Array.QSort public import Lean.Data.PersistentHashSet public import Lean.Hygiene public import Init.Data.Option.Coe import Init.Data.Nat.Internal.Linear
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
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_cmp___boxed(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t l_Lean_Name_cmp(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_balance___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint32_t lean_uint64_to_uint32(uint64_t);
uint64_t lean_uint32_to_uint64(uint32_t);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_land(uint64_t, uint64_t);
uint8_t lean_uint64_dec_eq(uint64_t, uint64_t);
lean_object* lean_uint32_to_nat(uint32_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
uint8_t l_Lean_Name_lt(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_string_length(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_Name_reprPrec(lean_object*, lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t l_List_compareLex___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_replacePrefix(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_maxView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_minView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkIdent(lean_object*);
lean_object* l_Lean_Syntax_mkNumLit(lean_object*, lean_object*);
lean_object* l_Array_mkArray0___redArg();
lean_object* lean_array_mk(lean_object*);
size_t lean_array_size(lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
size_t lean_ptr_addr(lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_compareLex___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_instBEqOption_beq___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_List_beq___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_uint64_to_nat(uint64_t);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* l_Lean_Name_reprPrec___boxed(lean_object*, lean_object*);
lean_object* l_UInt64_decEq___boxed(lean_object*, lean_object*);
extern lean_object* l_Std_Format_defWidth;
lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Nat_imax(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Nat_imax___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Lean_instInhabitedData___aux__1;
LEAN_EXPORT uint64_t l_Lean_instInhabitedData;
LEAN_EXPORT uint64_t l_Lean_Level_Data_hash(uint64_t);
LEAN_EXPORT lean_object* l_Lean_Level_Data_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_instBEqData___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_UInt64_decEq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instBEqData___closed__0 = (const lean_object*)&l_Lean_instBEqData___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instBEqData = (const lean_object*)&l_Lean_instBEqData___closed__0_value;
LEAN_EXPORT uint32_t l_Lean_Level_Data_depth(uint64_t);
LEAN_EXPORT lean_object* l_Lean_Level_Data_depth___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Level_Data_hasMVar(uint64_t);
LEAN_EXPORT lean_object* l_Lean_Level_Data_hasMVar___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Level_Data_hasParam(uint64_t);
LEAN_EXPORT lean_object* l_Lean_Level_Data_hasParam___boxed(lean_object*);
uint64_t lean_level_mk_data(uint64_t, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Level_mkData___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_instReprData___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = " (hasParam := "};
static const lean_object* l_Lean_instReprData___lam__0___closed__0 = (const lean_object*)&l_Lean_instReprData___lam__0___closed__0_value;
static const lean_string_object l_Lean_instReprData___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l_Lean_instReprData___lam__0___closed__1 = (const lean_object*)&l_Lean_instReprData___lam__0___closed__1_value;
static const lean_string_object l_Lean_instReprData___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l_Lean_instReprData___lam__0___closed__2 = (const lean_object*)&l_Lean_instReprData___lam__0___closed__2_value;
static const lean_string_object l_Lean_instReprData___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = " (hasMVar := "};
static const lean_object* l_Lean_instReprData___lam__0___closed__3 = (const lean_object*)&l_Lean_instReprData___lam__0___closed__3_value;
static const lean_string_object l_Lean_instReprData___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Level.mkData "};
static const lean_object* l_Lean_instReprData___lam__0___closed__4 = (const lean_object*)&l_Lean_instReprData___lam__0___closed__4_value;
static const lean_string_object l_Lean_instReprData___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = " (depth := "};
static const lean_object* l_Lean_instReprData___lam__0___closed__5 = (const lean_object*)&l_Lean_instReprData___lam__0___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_instReprData___lam__0(uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instReprData___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instReprData___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instReprData___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instReprData___closed__0 = (const lean_object*)&l_Lean_instReprData___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instReprData = (const lean_object*)&l_Lean_instReprData___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instInhabitedLevelMVarId_default;
LEAN_EXPORT lean_object* l_Lean_instInhabitedLevelMVarId;
LEAN_EXPORT uint8_t l_Lean_instBEqLevelMVarId_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instBEqLevelMVarId_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instBEqLevelMVarId___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqLevelMVarId_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instBEqLevelMVarId___closed__0 = (const lean_object*)&l_Lean_instBEqLevelMVarId___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instBEqLevelMVarId = (const lean_object*)&l_Lean_instBEqLevelMVarId___closed__0_value;
LEAN_EXPORT uint64_t l_Lean_instHashableLevelMVarId_hash(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instHashableLevelMVarId_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_instHashableLevelMVarId___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instHashableLevelMVarId_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instHashableLevelMVarId___closed__0 = (const lean_object*)&l_Lean_instHashableLevelMVarId___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instHashableLevelMVarId = (const lean_object*)&l_Lean_instHashableLevelMVarId___closed__0_value;
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_instReprLevelMVarId_repr_spec__0(lean_object*);
static const lean_string_object l_Lean_instReprLevelMVarId_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "{ "};
static const lean_object* l_Lean_instReprLevelMVarId_repr___redArg___closed__0 = (const lean_object*)&l_Lean_instReprLevelMVarId_repr___redArg___closed__0_value;
static const lean_string_object l_Lean_instReprLevelMVarId_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "name"};
static const lean_object* l_Lean_instReprLevelMVarId_repr___redArg___closed__1 = (const lean_object*)&l_Lean_instReprLevelMVarId_repr___redArg___closed__1_value;
static const lean_ctor_object l_Lean_instReprLevelMVarId_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprLevelMVarId_repr___redArg___closed__1_value)}};
static const lean_object* l_Lean_instReprLevelMVarId_repr___redArg___closed__2 = (const lean_object*)&l_Lean_instReprLevelMVarId_repr___redArg___closed__2_value;
static const lean_ctor_object l_Lean_instReprLevelMVarId_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instReprLevelMVarId_repr___redArg___closed__2_value)}};
static const lean_object* l_Lean_instReprLevelMVarId_repr___redArg___closed__3 = (const lean_object*)&l_Lean_instReprLevelMVarId_repr___redArg___closed__3_value;
static const lean_string_object l_Lean_instReprLevelMVarId_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l_Lean_instReprLevelMVarId_repr___redArg___closed__4 = (const lean_object*)&l_Lean_instReprLevelMVarId_repr___redArg___closed__4_value;
static const lean_ctor_object l_Lean_instReprLevelMVarId_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprLevelMVarId_repr___redArg___closed__4_value)}};
static const lean_object* l_Lean_instReprLevelMVarId_repr___redArg___closed__5 = (const lean_object*)&l_Lean_instReprLevelMVarId_repr___redArg___closed__5_value;
static const lean_ctor_object l_Lean_instReprLevelMVarId_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprLevelMVarId_repr___redArg___closed__3_value),((lean_object*)&l_Lean_instReprLevelMVarId_repr___redArg___closed__5_value)}};
static const lean_object* l_Lean_instReprLevelMVarId_repr___redArg___closed__6 = (const lean_object*)&l_Lean_instReprLevelMVarId_repr___redArg___closed__6_value;
static lean_once_cell_t l_Lean_instReprLevelMVarId_repr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instReprLevelMVarId_repr___redArg___closed__7;
static const lean_string_object l_Lean_instReprLevelMVarId_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " }"};
static const lean_object* l_Lean_instReprLevelMVarId_repr___redArg___closed__8 = (const lean_object*)&l_Lean_instReprLevelMVarId_repr___redArg___closed__8_value;
static lean_once_cell_t l_Lean_instReprLevelMVarId_repr___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instReprLevelMVarId_repr___redArg___closed__9;
static lean_once_cell_t l_Lean_instReprLevelMVarId_repr___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instReprLevelMVarId_repr___redArg___closed__10;
static const lean_ctor_object l_Lean_instReprLevelMVarId_repr___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprLevelMVarId_repr___redArg___closed__0_value)}};
static const lean_object* l_Lean_instReprLevelMVarId_repr___redArg___closed__11 = (const lean_object*)&l_Lean_instReprLevelMVarId_repr___redArg___closed__11_value;
static const lean_ctor_object l_Lean_instReprLevelMVarId_repr___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprLevelMVarId_repr___redArg___closed__8_value)}};
static const lean_object* l_Lean_instReprLevelMVarId_repr___redArg___closed__12 = (const lean_object*)&l_Lean_instReprLevelMVarId_repr___redArg___closed__12_value;
LEAN_EXPORT lean_object* l_Lean_instReprLevelMVarId_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instReprLevelMVarId_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instReprLevelMVarId_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instReprLevelMVarId___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instReprLevelMVarId_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instReprLevelMVarId___closed__0 = (const lean_object*)&l_Lean_instReprLevelMVarId___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instReprLevelMVarId = (const lean_object*)&l_Lean_instReprLevelMVarId___closed__0_value;
static const lean_closure_object l_Lean_instReprLMVarId___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_reprPrec___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instReprLMVarId___closed__0 = (const lean_object*)&l_Lean_instReprLMVarId___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instReprLMVarId = (const lean_object*)&l_Lean_instReprLMVarId___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instInhabitedLMVarIdSet___aux__1;
LEAN_EXPORT lean_object* l_Lean_instInhabitedLMVarIdSet;
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionLMVarIdSet___aux__1;
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionLMVarIdSet;
LEAN_EXPORT lean_object* l_Lean_instForInLMVarIdSetLMVarIdOfMonad___aux__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instForInLMVarIdSetLMVarIdOfMonad___aux__1___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instForInLMVarIdSetLMVarIdOfMonad___aux__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instForInLMVarIdSetLMVarIdOfMonad___aux__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instForInLMVarIdSetLMVarIdOfMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instForInLMVarIdSetLMVarIdOfMonad(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionLMVarIdMap___aux__1___redArg();
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionLMVarIdMap___aux__1___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionLMVarIdMap___aux__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionLMVarIdMap___redArg();
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionLMVarIdMap___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionLMVarIdMap(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instForInLMVarIdMapProdLMVarIdOfMonad___aux__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instForInLMVarIdMapProdLMVarIdOfMonad___aux__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instForInLMVarIdMapProdLMVarIdOfMonad___aux__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instForInLMVarIdMapProdLMVarIdOfMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instForInLMVarIdMapProdLMVarIdOfMonad(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedLMVarIdMap___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedLMVarIdMap___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedLMVarIdMap(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_zero_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_zero_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_succ_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_succ_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_max_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_max_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_imax_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_imax_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_param_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_param_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_mvar_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_mvar_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_casesOn___override___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_casesOn___override___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_casesOn___override(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_casesOn___override___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_zero___override;
static lean_once_cell_t l_Lean_Level_data___override___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static uint64_t l_Lean_Level_data___override___closed__0;
LEAN_EXPORT uint64_t l_Lean_Level_data___override(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_data___override___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_succ___override(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_max___override(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_imax___override(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_param___override(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_mvar___override(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedLevel_default;
LEAN_EXPORT lean_object* l_Lean_instInhabitedLevel;
static const lean_string_object l_Lean_instReprLevel_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "Lean.Level.zero"};
static const lean_object* l_Lean_instReprLevel_repr___closed__0 = (const lean_object*)&l_Lean_instReprLevel_repr___closed__0_value;
static const lean_ctor_object l_Lean_instReprLevel_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprLevel_repr___closed__0_value)}};
static const lean_object* l_Lean_instReprLevel_repr___closed__1 = (const lean_object*)&l_Lean_instReprLevel_repr___closed__1_value;
static lean_once_cell_t l_Lean_instReprLevel_repr___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instReprLevel_repr___closed__2;
static lean_once_cell_t l_Lean_instReprLevel_repr___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instReprLevel_repr___closed__3;
static const lean_string_object l_Lean_instReprLevel_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "Lean.Level.succ"};
static const lean_object* l_Lean_instReprLevel_repr___closed__4 = (const lean_object*)&l_Lean_instReprLevel_repr___closed__4_value;
static const lean_ctor_object l_Lean_instReprLevel_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprLevel_repr___closed__4_value)}};
static const lean_object* l_Lean_instReprLevel_repr___closed__5 = (const lean_object*)&l_Lean_instReprLevel_repr___closed__5_value;
static const lean_ctor_object l_Lean_instReprLevel_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprLevel_repr___closed__5_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprLevel_repr___closed__6 = (const lean_object*)&l_Lean_instReprLevel_repr___closed__6_value;
static const lean_string_object l_Lean_instReprLevel_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Lean.Level.max"};
static const lean_object* l_Lean_instReprLevel_repr___closed__7 = (const lean_object*)&l_Lean_instReprLevel_repr___closed__7_value;
static const lean_ctor_object l_Lean_instReprLevel_repr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprLevel_repr___closed__7_value)}};
static const lean_object* l_Lean_instReprLevel_repr___closed__8 = (const lean_object*)&l_Lean_instReprLevel_repr___closed__8_value;
static const lean_ctor_object l_Lean_instReprLevel_repr___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprLevel_repr___closed__8_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprLevel_repr___closed__9 = (const lean_object*)&l_Lean_instReprLevel_repr___closed__9_value;
static const lean_string_object l_Lean_instReprLevel_repr___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "Lean.Level.imax"};
static const lean_object* l_Lean_instReprLevel_repr___closed__10 = (const lean_object*)&l_Lean_instReprLevel_repr___closed__10_value;
static const lean_ctor_object l_Lean_instReprLevel_repr___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprLevel_repr___closed__10_value)}};
static const lean_object* l_Lean_instReprLevel_repr___closed__11 = (const lean_object*)&l_Lean_instReprLevel_repr___closed__11_value;
static const lean_ctor_object l_Lean_instReprLevel_repr___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprLevel_repr___closed__11_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprLevel_repr___closed__12 = (const lean_object*)&l_Lean_instReprLevel_repr___closed__12_value;
static const lean_string_object l_Lean_instReprLevel_repr___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Lean.Level.param"};
static const lean_object* l_Lean_instReprLevel_repr___closed__13 = (const lean_object*)&l_Lean_instReprLevel_repr___closed__13_value;
static const lean_ctor_object l_Lean_instReprLevel_repr___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprLevel_repr___closed__13_value)}};
static const lean_object* l_Lean_instReprLevel_repr___closed__14 = (const lean_object*)&l_Lean_instReprLevel_repr___closed__14_value;
static const lean_ctor_object l_Lean_instReprLevel_repr___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprLevel_repr___closed__14_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprLevel_repr___closed__15 = (const lean_object*)&l_Lean_instReprLevel_repr___closed__15_value;
static const lean_string_object l_Lean_instReprLevel_repr___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "Lean.Level.mvar"};
static const lean_object* l_Lean_instReprLevel_repr___closed__16 = (const lean_object*)&l_Lean_instReprLevel_repr___closed__16_value;
static const lean_ctor_object l_Lean_instReprLevel_repr___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprLevel_repr___closed__16_value)}};
static const lean_object* l_Lean_instReprLevel_repr___closed__17 = (const lean_object*)&l_Lean_instReprLevel_repr___closed__17_value;
static const lean_ctor_object l_Lean_instReprLevel_repr___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprLevel_repr___closed__17_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprLevel_repr___closed__18 = (const lean_object*)&l_Lean_instReprLevel_repr___closed__18_value;
LEAN_EXPORT lean_object* l_Lean_instReprLevel_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instReprLevel_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instReprLevel___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instReprLevel_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instReprLevel___closed__0 = (const lean_object*)&l_Lean_instReprLevel___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instReprLevel = (const lean_object*)&l_Lean_instReprLevel___closed__0_value;
LEAN_EXPORT uint64_t l_Lean_Level_hash(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_Level_instHashable___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Level_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Level_instHashable___closed__0 = (const lean_object*)&l_Lean_Level_instHashable___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Level_instHashable = (const lean_object*)&l_Lean_Level_instHashable___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Level_depth(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_depth___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Level_hasMVar(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_hasMVar___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Level_hasParam(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_hasParam___boxed(lean_object*);
LEAN_EXPORT uint32_t lean_level_hash(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_hashEx___boxed(lean_object*);
LEAN_EXPORT uint8_t lean_level_has_mvar(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_hasMVarEx___boxed(lean_object*);
LEAN_EXPORT uint8_t lean_level_has_param(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_hasParamEx___boxed(lean_object*);
LEAN_EXPORT uint32_t lean_level_depth(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_depthEx___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_levelZero;
LEAN_EXPORT lean_object* l_Lean_mkLevelMVar(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkLevelParam(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkLevelSucc(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkLevelMax(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkLevelIMax(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Level_one___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Level_one___closed__0;
LEAN_EXPORT lean_object* l_Lean_Level_one;
LEAN_EXPORT lean_object* l_Lean_levelOne;
LEAN_EXPORT lean_object* l_Lean_mkLevelZeroEx___redArg();
LEAN_EXPORT lean_object* l_Lean_mkLevelZeroEx___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* lean_level_mk_zero(lean_object*);
LEAN_EXPORT lean_object* lean_level_mk_succ(lean_object*);
LEAN_EXPORT lean_object* lean_level_mk_param(lean_object*);
LEAN_EXPORT lean_object* lean_level_mk_max(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_level_mk_imax(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Level_isZero(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_isZero___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Level_isSucc(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_isSucc___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Level_isMax(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_isMax___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Level_isIMax(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_isIMax___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Level_isMaxIMax(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_isMaxIMax___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Level_isParam(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_isParam___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Level_isMVar(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_isMVar___boxed(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Level_mvarId_x21_spec__0(lean_object*);
static const lean_string_object l_Lean_Level_mvarId_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "Lean.Level"};
static const lean_object* l_Lean_Level_mvarId_x21___closed__0 = (const lean_object*)&l_Lean_Level_mvarId_x21___closed__0_value;
static const lean_string_object l_Lean_Level_mvarId_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Lean.Level.mvarId!"};
static const lean_object* l_Lean_Level_mvarId_x21___closed__1 = (const lean_object*)&l_Lean_Level_mvarId_x21___closed__1_value;
static const lean_string_object l_Lean_Level_mvarId_x21___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "metavariable expected"};
static const lean_object* l_Lean_Level_mvarId_x21___closed__2 = (const lean_object*)&l_Lean_Level_mvarId_x21___closed__2_value;
static lean_once_cell_t l_Lean_Level_mvarId_x21___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Level_mvarId_x21___closed__3;
LEAN_EXPORT lean_object* l_Lean_Level_mvarId_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_mvarId_x21___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Level_isNeverZero(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_isNeverZero___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Level_isAlwaysZero(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_isAlwaysZero___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_ofNat(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_ofNat___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_instOfNat(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_instOfNat___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_addOffsetAux(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_addOffset(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Level_isExplicit(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_isExplicit___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_getOffsetAux(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_getOffsetAux___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_getOffset(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_getOffset___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_getLevelOffset(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_getLevelOffset___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_toNat(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_toNat___boxed(lean_object*);
uint8_t lean_level_eq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Level_instBEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Level_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Level_instBEq___closed__0 = (const lean_object*)&l_Lean_Level_instBEq___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Level_instBEq = (const lean_object*)&l_Lean_Level_instBEq___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Level_occurs(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_occurs___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_ctorToNat(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_ctorToNat___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Level_normLtAux(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_normLtAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Level_normLt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_normLt___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Level_isAlreadyNormalizedCheap(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_isAlreadyNormalizedCheap___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_mkIMaxAux(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_getMaxArgsAux(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_getMaxArgsAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_accMax(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_mkMaxAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_mkMaxAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_skipExplicit(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_skipExplicit___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Level_0__Lean_Level_isExplicitSubsumedAux(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_isExplicitSubsumedAux___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Level_0__Lean_Level_isExplicitSubsumed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_isExplicitSubsumed___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Level_normalize_spec__2(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Level_normalize_spec__1___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Level_normalize_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Level_normalize___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Level_normalize___closed__0 = (const lean_object*)&l_Lean_Level_normalize___closed__0_value;
static const lean_closure_object l_Lean_Level_normalize___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Level_normLt___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Level_normalize___closed__1 = (const lean_object*)&l_Lean_Level_normalize___closed__1_value;
static const lean_string_object l_Lean_Level_normalize___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_Level_normalize___closed__3 = (const lean_object*)&l_Lean_Level_normalize___closed__3_value;
static const lean_string_object l_Lean_Level_normalize___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lean.Level.normalize"};
static const lean_object* l_Lean_Level_normalize___closed__2 = (const lean_object*)&l_Lean_Level_normalize___closed__2_value;
static lean_once_cell_t l_Lean_Level_normalize___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Level_normalize___closed__4;
LEAN_EXPORT lean_object* l_Lean_Level_normalize(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_getMaxArgsAux___at___00Lean_Level_normalize_spec__0(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_getMaxArgsAux___at___00Lean_Level_normalize_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_normalize___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Level_normalize_spec__1(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Level_normalize_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Level_Canonical_instOrdName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_cmp___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Level_Canonical_instOrdName___closed__0 = (const lean_object*)&l_Lean_Level_Canonical_instOrdName___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Level_Canonical_instOrdName = (const lean_object*)&l_Lean_Level_Canonical_instOrdName___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_instBEqVarNode_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instBEqVarNode_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Level_Canonical_instBEqVarNode___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Level_Canonical_instBEqVarNode_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Level_Canonical_instBEqVarNode___closed__0 = (const lean_object*)&l_Lean_Level_Canonical_instBEqVarNode___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Level_Canonical_instBEqVarNode = (const lean_object*)&l_Lean_Level_Canonical_instBEqVarNode___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_instOrdVarNode_ord(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instOrdVarNode_ord___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Level_Canonical_instOrdVarNode___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Level_Canonical_instOrdVarNode_ord___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Level_Canonical_instOrdVarNode___closed__0 = (const lean_object*)&l_Lean_Level_Canonical_instOrdVarNode___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Level_Canonical_instOrdVarNode = (const lean_object*)&l_Lean_Level_Canonical_instOrdVarNode___closed__0_value;
static const lean_string_object l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "var"};
static const lean_object* l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__0 = (const lean_object*)&l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__0_value)}};
static const lean_object* l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__1 = (const lean_object*)&l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__1_value)}};
static const lean_object* l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__2 = (const lean_object*)&l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__2_value),((lean_object*)&l_Lean_instReprLevelMVarId_repr___redArg___closed__5_value)}};
static const lean_object* l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__3 = (const lean_object*)&l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__3_value;
static lean_once_cell_t l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__4;
static const lean_string_object l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__5 = (const lean_object*)&l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__5_value;
static const lean_ctor_object l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__5_value)}};
static const lean_object* l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__6 = (const lean_object*)&l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__6_value;
static const lean_string_object l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "offset"};
static const lean_object* l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__7 = (const lean_object*)&l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__7_value;
static const lean_ctor_object l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__7_value)}};
static const lean_object* l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__8 = (const lean_object*)&l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__8_value;
static lean_once_cell_t l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__9;
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instReprVarNode_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instReprVarNode_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instReprVarNode_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Level_Canonical_instReprVarNode___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Level_Canonical_instReprVarNode_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Level_Canonical_instReprVarNode___closed__0 = (const lean_object*)&l_Lean_Level_Canonical_instReprVarNode___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Level_Canonical_instReprVarNode = (const lean_object*)&l_Lean_Level_Canonical_instReprVarNode___closed__0_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0_spec__0(lean_object*, lean_object*);
static const lean_string_object l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "[]"};
static const lean_object* l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__0 = (const lean_object*)&l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__0_value;
static const lean_ctor_object l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__0_value)}};
static const lean_object* l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__1 = (const lean_object*)&l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__1_value;
static const lean_string_object l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__2 = (const lean_object*)&l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__2_value;
static const lean_ctor_object l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__6_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__3 = (const lean_object*)&l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__3_value;
static const lean_string_object l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__4 = (const lean_object*)&l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__4_value;
static lean_once_cell_t l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__5;
static lean_once_cell_t l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__6;
static const lean_ctor_object l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__2_value)}};
static const lean_object* l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__7 = (const lean_object*)&l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__7_value;
static const lean_ctor_object l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__4_value)}};
static const lean_object* l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__8 = (const lean_object*)&l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__8_value;
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg(lean_object*);
static const lean_string_object l_Lean_Level_Canonical_instReprNode_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "const"};
static const lean_object* l_Lean_Level_Canonical_instReprNode_repr___redArg___closed__0 = (const lean_object*)&l_Lean_Level_Canonical_instReprNode_repr___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Level_Canonical_instReprNode_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Level_Canonical_instReprNode_repr___redArg___closed__0_value)}};
static const lean_object* l_Lean_Level_Canonical_instReprNode_repr___redArg___closed__1 = (const lean_object*)&l_Lean_Level_Canonical_instReprNode_repr___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Level_Canonical_instReprNode_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Level_Canonical_instReprNode_repr___redArg___closed__1_value)}};
static const lean_object* l_Lean_Level_Canonical_instReprNode_repr___redArg___closed__2 = (const lean_object*)&l_Lean_Level_Canonical_instReprNode_repr___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Level_Canonical_instReprNode_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Level_Canonical_instReprNode_repr___redArg___closed__2_value),((lean_object*)&l_Lean_instReprLevelMVarId_repr___redArg___closed__5_value)}};
static const lean_object* l_Lean_Level_Canonical_instReprNode_repr___redArg___closed__3 = (const lean_object*)&l_Lean_Level_Canonical_instReprNode_repr___redArg___closed__3_value;
static lean_once_cell_t l_Lean_Level_Canonical_instReprNode_repr___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Level_Canonical_instReprNode_repr___redArg___closed__4;
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instReprNode_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instReprNode_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instReprNode_repr___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Level_Canonical_instReprNode___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Level_Canonical_instReprNode_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Level_Canonical_instReprNode___closed__0 = (const lean_object*)&l_Lean_Level_Canonical_instReprNode___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Level_Canonical_instReprNode = (const lean_object*)&l_Lean_Level_Canonical_instReprNode___closed__0_value;
static const lean_ctor_object l_Lean_Level_Canonical_instInhabitedNode_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Level_Canonical_instInhabitedNode_default___closed__0 = (const lean_object*)&l_Lean_Level_Canonical_instInhabitedNode_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Level_Canonical_instInhabitedNode_default = (const lean_object*)&l_Lean_Level_Canonical_instInhabitedNode_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Level_Canonical_instInhabitedNode = (const lean_object*)&l_Lean_Level_Canonical_instInhabitedNode_default___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_instBEqNode___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instBEqNode___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Level_Canonical_instBEqNode___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Level_Canonical_instBEqNode___lam__0___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Level_Canonical_instBEqVarNode___closed__0_value)} };
static const lean_object* l_Lean_Level_Canonical_instBEqNode___closed__0 = (const lean_object*)&l_Lean_Level_Canonical_instBEqNode___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Level_Canonical_instBEqNode = (const lean_object*)&l_Lean_Level_Canonical_instBEqNode___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_instOrdNode___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instOrdNode___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Level_Canonical_instOrdNode___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Level_Canonical_instOrdNode___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Level_Canonical_instOrdNode___closed__0 = (const lean_object*)&l_Lean_Level_Canonical_instOrdNode___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Level_Canonical_instOrdNode = (const lean_object*)&l_Lean_Level_Canonical_instOrdNode___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_Node_isEmpty(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_Node_isEmpty___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_subset___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_subset___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_subset(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_subset___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_orderedInsert___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_orderedInsert(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instBEqNormLevel___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instBEqNormLevel___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instBEqNormLevel___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instBEqNormLevel___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_List_compareLex___boxed, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Level_Canonical_instOrdName___closed__0_value)} };
static const lean_object* l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__0 = (const lean_object*)&l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__0_value;
static const lean_closure_object l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__1 = (const lean_object*)&l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__1_value;
static const lean_closure_object l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__2 = (const lean_object*)&l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__2_value;
static const lean_closure_object l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__3 = (const lean_object*)&l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__3_value;
static const lean_closure_object l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__4 = (const lean_object*)&l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__4_value;
static const lean_closure_object l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__5 = (const lean_object*)&l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__5_value;
static const lean_closure_object l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__6 = (const lean_object*)&l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__6_value;
static const lean_closure_object l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__7 = (const lean_object*)&l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__7_value;
static const lean_ctor_object l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__1_value),((lean_object*)&l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__2_value)}};
static const lean_object* l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__8 = (const lean_object*)&l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__8_value;
static const lean_ctor_object l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__8_value),((lean_object*)&l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__3_value),((lean_object*)&l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__4_value),((lean_object*)&l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__5_value),((lean_object*)&l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__6_value)}};
static const lean_object* l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__9 = (const lean_object*)&l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__9_value;
static const lean_ctor_object l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__9_value),((lean_object*)&l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__7_value)}};
static const lean_object* l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__10 = (const lean_object*)&l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__10_value;
static const lean_ctor_object l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__11 = (const lean_object*)&l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__11_value;
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_instBEqNormLevel___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instBEqNormLevel___lam__2___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Level_Canonical_instBEqNormLevel___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Level_Canonical_instBEqNormLevel___lam__2___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Level_Canonical_instBEqNode___closed__0_value)} };
static const lean_object* l_Lean_Level_Canonical_instBEqNormLevel___closed__0 = (const lean_object*)&l_Lean_Level_Canonical_instBEqNormLevel___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Level_Canonical_instBEqNormLevel = (const lean_object*)&l_Lean_Level_Canonical_instBEqNormLevel___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_VarNode_addVar(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Lean_Level_Canonical_NormLevel_addVar_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_NormLevel_addVar(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_NormLevel_addNode(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_NormLevel_addConst(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_normalizeAux(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_subsumeVars(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Level_Canonical_Node_subsumeBy_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Level_Canonical_Node_subsumeBy_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_Node_subsumeBy(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_Node_subsumeBy___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_Node_subsume(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_minimize_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_NormLevel_minimize(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_minimize_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__2_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_NormLevel_subsumption(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_normalize(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Level_Canonical_NormLevel_le_spec__0(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_Canonical_NormLevel_le_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_Canonical_NormLevel_le_spec__1___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_Canonical_NormLevel_le_spec__1___closed__0_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_Canonical_NormLevel_le_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_Canonical_NormLevel_le_spec__1___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_Canonical_NormLevel_le_spec__1___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_Canonical_NormLevel_le_spec__1___closed__1_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_Canonical_NormLevel_le_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_Canonical_NormLevel_le_spec__1___closed__1_value)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_Canonical_NormLevel_le_spec__1___closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_Canonical_NormLevel_le_spec__1___closed__2_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_Canonical_NormLevel_le_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_NormLevel_le(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_NormLevel_le___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_beq___at___00instBEqOption_beq___at___00Lean_Level_isEquiv_spec__1_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_beq___at___00instBEqOption_beq___at___00Lean_Level_isEquiv_spec__1_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Level_isEquiv_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Level_isEquiv_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Level_isEquiv_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Level_isEquiv_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_isEquiv_spec__2(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_isEquiv_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lean_level_is_equiv(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_isEquiv___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Level_isEquiv_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Level_isEquiv_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_dec(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_dec___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_leaf_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_leaf_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_num_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_num_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_offset_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_offset_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_maxNode_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_maxNode_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_imaxNode_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_imaxNode_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_succ(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_max(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_imax(lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Level_PP_toResult___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Level_PP_toResult___closed__0 = (const lean_object*)&l_Lean_Level_PP_toResult___closed__0_value;
static const lean_string_object l_Lean_Level_PP_toResult___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "_"};
static const lean_object* l_Lean_Level_PP_toResult___closed__1 = (const lean_object*)&l_Lean_Level_PP_toResult___closed__1_value;
static const lean_ctor_object l_Lean_Level_PP_toResult___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Level_PP_toResult___closed__1_value),LEAN_SCALAR_PTR_LITERAL(168, 60, 211, 188, 58, 220, 100, 184)}};
static const lean_object* l_Lean_Level_PP_toResult___closed__2 = (const lean_object*)&l_Lean_Level_PP_toResult___closed__2_value;
static const lean_ctor_object l_Lean_Level_PP_toResult___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Level_PP_toResult___closed__2_value)}};
static const lean_object* l_Lean_Level_PP_toResult___closed__3 = (const lean_object*)&l_Lean_Level_PP_toResult___closed__3_value;
static const lean_string_object l_Lean_Level_PP_toResult___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "\?u"};
static const lean_object* l_Lean_Level_PP_toResult___closed__4 = (const lean_object*)&l_Lean_Level_PP_toResult___closed__4_value;
static const lean_ctor_object l_Lean_Level_PP_toResult___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Level_PP_toResult___closed__4_value),LEAN_SCALAR_PTR_LITERAL(228, 117, 157, 98, 226, 186, 76, 191)}};
static const lean_object* l_Lean_Level_PP_toResult___closed__5 = (const lean_object*)&l_Lean_Level_PP_toResult___closed__5_value;
static const lean_string_object l_Lean_Level_PP_toResult___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "_uniq"};
static const lean_object* l_Lean_Level_PP_toResult___closed__6 = (const lean_object*)&l_Lean_Level_PP_toResult___closed__6_value;
static const lean_ctor_object l_Lean_Level_PP_toResult___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Level_PP_toResult___closed__6_value),LEAN_SCALAR_PTR_LITERAL(237, 141, 162, 170, 202, 74, 55, 55)}};
static const lean_object* l_Lean_Level_PP_toResult___closed__7 = (const lean_object*)&l_Lean_Level_PP_toResult___closed__7_value;
static const lean_string_object l_Lean_Level_PP_toResult___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "\?_mvar"};
static const lean_object* l_Lean_Level_PP_toResult___closed__8 = (const lean_object*)&l_Lean_Level_PP_toResult___closed__8_value;
static const lean_ctor_object l_Lean_Level_PP_toResult___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Level_PP_toResult___closed__8_value),LEAN_SCALAR_PTR_LITERAL(49, 72, 57, 220, 81, 200, 89, 8)}};
static const lean_object* l_Lean_Level_PP_toResult___closed__9 = (const lean_object*)&l_Lean_Level_PP_toResult___closed__9_value;
LEAN_EXPORT lean_object* l_Lean_Level_PP_toResult(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_PP_toResult___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__0 = (const lean_object*)&l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__0_value;
static lean_once_cell_t l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__1;
static lean_once_cell_t l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__2;
static const lean_ctor_object l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__0_value)}};
static const lean_object* l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__3 = (const lean_object*)&l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__3_value;
static const lean_ctor_object l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprData___lam__0___closed__2_value)}};
static const lean_object* l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__4 = (const lean_object*)&l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__4_value;
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Level_PP_Result_format___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " + "};
static const lean_object* l_Lean_Level_PP_Result_format___closed__0 = (const lean_object*)&l_Lean_Level_PP_Result_format___closed__0_value;
static const lean_ctor_object l_Lean_Level_PP_Result_format___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Level_PP_Result_format___closed__0_value)}};
static const lean_object* l_Lean_Level_PP_Result_format___closed__1 = (const lean_object*)&l_Lean_Level_PP_Result_format___closed__1_value;
static const lean_string_object l_Lean_Level_PP_Result_format___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "max"};
static const lean_object* l_Lean_Level_PP_Result_format___closed__2 = (const lean_object*)&l_Lean_Level_PP_Result_format___closed__2_value;
static const lean_ctor_object l_Lean_Level_PP_Result_format___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Level_PP_Result_format___closed__2_value)}};
static const lean_object* l_Lean_Level_PP_Result_format___closed__3 = (const lean_object*)&l_Lean_Level_PP_Result_format___closed__3_value;
static const lean_string_object l_Lean_Level_PP_Result_format___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "imax"};
static const lean_object* l_Lean_Level_PP_Result_format___closed__4 = (const lean_object*)&l_Lean_Level_PP_Result_format___closed__4_value;
static const lean_ctor_object l_Lean_Level_PP_Result_format___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Level_PP_Result_format___closed__4_value)}};
static const lean_object* l_Lean_Level_PP_Result_format___closed__5 = (const lean_object*)&l_Lean_Level_PP_Result_format___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_format(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_PP_Result_formatLst(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_format___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Level_PP_Result_quote___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Level_PP_Result_quote___closed__0;
static const lean_string_object l_Lean_Level_PP_Result_quote___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "paren"};
static const lean_object* l_Lean_Level_PP_Result_quote___closed__4 = (const lean_object*)&l_Lean_Level_PP_Result_quote___closed__4_value;
static const lean_string_object l_Lean_Level_PP_Result_quote___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Level"};
static const lean_object* l_Lean_Level_PP_Result_quote___closed__3 = (const lean_object*)&l_Lean_Level_PP_Result_quote___closed__3_value;
static const lean_string_object l_Lean_Level_PP_Result_quote___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Level_PP_Result_quote___closed__2 = (const lean_object*)&l_Lean_Level_PP_Result_quote___closed__2_value;
static const lean_string_object l_Lean_Level_PP_Result_quote___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Level_PP_Result_quote___closed__1 = (const lean_object*)&l_Lean_Level_PP_Result_quote___closed__1_value;
static const lean_ctor_object l_Lean_Level_PP_Result_quote___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Level_PP_Result_quote___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Level_PP_Result_quote___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Level_PP_Result_quote___closed__5_value_aux_0),((lean_object*)&l_Lean_Level_PP_Result_quote___closed__2_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Level_PP_Result_quote___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Level_PP_Result_quote___closed__5_value_aux_1),((lean_object*)&l_Lean_Level_PP_Result_quote___closed__3_value),LEAN_SCALAR_PTR_LITERAL(176, 210, 143, 23, 235, 250, 136, 158)}};
static const lean_ctor_object l_Lean_Level_PP_Result_quote___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Level_PP_Result_quote___closed__5_value_aux_2),((lean_object*)&l_Lean_Level_PP_Result_quote___closed__4_value),LEAN_SCALAR_PTR_LITERAL(67, 200, 57, 231, 14, 244, 115, 229)}};
static const lean_object* l_Lean_Level_PP_Result_quote___closed__5 = (const lean_object*)&l_Lean_Level_PP_Result_quote___closed__5_value;
static lean_once_cell_t l_Lean_Level_PP_Result_quote___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Level_PP_Result_quote___closed__6;
static lean_once_cell_t l_Lean_Level_PP_Result_quote___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Level_PP_Result_quote___closed__7;
static const lean_string_object l_Lean_Level_PP_Result_quote___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "addLit"};
static const lean_object* l_Lean_Level_PP_Result_quote___closed__8 = (const lean_object*)&l_Lean_Level_PP_Result_quote___closed__8_value;
static const lean_ctor_object l_Lean_Level_PP_Result_quote___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Level_PP_Result_quote___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Level_PP_Result_quote___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Level_PP_Result_quote___closed__9_value_aux_0),((lean_object*)&l_Lean_Level_PP_Result_quote___closed__2_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Level_PP_Result_quote___closed__9_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Level_PP_Result_quote___closed__9_value_aux_1),((lean_object*)&l_Lean_Level_PP_Result_quote___closed__3_value),LEAN_SCALAR_PTR_LITERAL(176, 210, 143, 23, 235, 250, 136, 158)}};
static const lean_ctor_object l_Lean_Level_PP_Result_quote___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Level_PP_Result_quote___closed__9_value_aux_2),((lean_object*)&l_Lean_Level_PP_Result_quote___closed__8_value),LEAN_SCALAR_PTR_LITERAL(53, 243, 225, 2, 30, 243, 80, 174)}};
static const lean_object* l_Lean_Level_PP_Result_quote___closed__9 = (const lean_object*)&l_Lean_Level_PP_Result_quote___closed__9_value;
static const lean_string_object l_Lean_Level_PP_Result_quote___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "+"};
static const lean_object* l_Lean_Level_PP_Result_quote___closed__10 = (const lean_object*)&l_Lean_Level_PP_Result_quote___closed__10_value;
static const lean_ctor_object l_Lean_Level_PP_Result_quote___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Level_PP_Result_quote___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Level_PP_Result_quote___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Level_PP_Result_quote___closed__11_value_aux_0),((lean_object*)&l_Lean_Level_PP_Result_quote___closed__2_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Level_PP_Result_quote___closed__11_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Level_PP_Result_quote___closed__11_value_aux_1),((lean_object*)&l_Lean_Level_PP_Result_quote___closed__3_value),LEAN_SCALAR_PTR_LITERAL(176, 210, 143, 23, 235, 250, 136, 158)}};
static const lean_ctor_object l_Lean_Level_PP_Result_quote___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Level_PP_Result_quote___closed__11_value_aux_2),((lean_object*)&l_Lean_Level_PP_Result_format___closed__2_value),LEAN_SCALAR_PTR_LITERAL(106, 181, 1, 145, 170, 142, 100, 97)}};
static const lean_object* l_Lean_Level_PP_Result_quote___closed__11 = (const lean_object*)&l_Lean_Level_PP_Result_quote___closed__11_value;
static lean_once_cell_t l_Lean_Level_PP_Result_quote___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Level_PP_Result_quote___closed__12;
static const lean_string_object l_Lean_Level_PP_Result_quote___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_Lean_Level_PP_Result_quote___closed__13 = (const lean_object*)&l_Lean_Level_PP_Result_quote___closed__13_value;
static const lean_ctor_object l_Lean_Level_PP_Result_quote___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Level_PP_Result_quote___closed__13_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_Lean_Level_PP_Result_quote___closed__14 = (const lean_object*)&l_Lean_Level_PP_Result_quote___closed__14_value;
static lean_once_cell_t l_Lean_Level_PP_Result_quote___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Level_PP_Result_quote___closed__15;
static const lean_ctor_object l_Lean_Level_PP_Result_quote___closed__16_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Level_PP_Result_quote___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Level_PP_Result_quote___closed__16_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Level_PP_Result_quote___closed__16_value_aux_0),((lean_object*)&l_Lean_Level_PP_Result_quote___closed__2_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Level_PP_Result_quote___closed__16_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Level_PP_Result_quote___closed__16_value_aux_1),((lean_object*)&l_Lean_Level_PP_Result_quote___closed__3_value),LEAN_SCALAR_PTR_LITERAL(176, 210, 143, 23, 235, 250, 136, 158)}};
static const lean_ctor_object l_Lean_Level_PP_Result_quote___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Level_PP_Result_quote___closed__16_value_aux_2),((lean_object*)&l_Lean_Level_PP_Result_format___closed__4_value),LEAN_SCALAR_PTR_LITERAL(124, 169, 176, 27, 219, 169, 119, 28)}};
static const lean_object* l_Lean_Level_PP_Result_quote___closed__16 = (const lean_object*)&l_Lean_Level_PP_Result_quote___closed__16_value;
static lean_once_cell_t l_Lean_Level_PP_Result_quote___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Level_PP_Result_quote___closed__17;
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_quote(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Level_PP_Result_quote_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Level_PP_Result_quote_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_quote___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_format(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_format___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_instToFormat___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_instToFormat___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_instToFormat___lam__1(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Level_instToFormat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Level_instToFormat___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Level_instToFormat___closed__0 = (const lean_object*)&l_Lean_Level_instToFormat___closed__0_value;
static const lean_closure_object l_Lean_Level_instToFormat___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Level_instToFormat___lam__1, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Level_instToFormat___closed__0_value)} };
static const lean_object* l_Lean_Level_instToFormat___closed__1 = (const lean_object*)&l_Lean_Level_instToFormat___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Level_instToFormat = (const lean_object*)&l_Lean_Level_instToFormat___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Level_instToString___lam__1(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Level_instToString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Level_instToString___lam__1, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Level_instToFormat___closed__0_value)} };
static const lean_object* l_Lean_Level_instToString___closed__0 = (const lean_object*)&l_Lean_Level_instToString___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Level_instToString = (const lean_object*)&l_Lean_Level_instToString___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Level_quote(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_quote___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_instQuoteMkStr1___lam__1(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Level_instQuoteMkStr1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Level_instQuoteMkStr1___lam__1, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Level_instToFormat___closed__0_value)} };
static const lean_object* l_Lean_Level_instQuoteMkStr1___closed__0 = (const lean_object*)&l_Lean_Level_instQuoteMkStr1___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Level_instQuoteMkStr1 = (const lean_object*)&l_Lean_Level_instQuoteMkStr1___closed__0_value;
LEAN_EXPORT uint8_t l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_mkLevelMaxCore(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_mkLevelMaxCore___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkLevelMax_x27(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_simpLevelMax_x27(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_simpLevelMax_x27___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_mkLevelIMaxCore(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkLevelIMax_x27(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_simpLevelIMax_x27(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_simpLevelIMax_x27___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 49, .m_capacity = 49, .m_length = 48, .m_data = "_private.Lean.Level.0.Lean.Level.updateSucc!Impl"};
static const lean_object* l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl___closed__0 = (const lean_object*)&l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl___closed__0_value;
static const lean_string_object l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "succ level expected"};
static const lean_object* l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl___closed__1 = (const lean_object*)&l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl___closed__1_value;
static lean_once_cell_t l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = "_private.Lean.Level.0.Lean.Level.updateMax!Impl"};
static const lean_object* l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl___closed__0 = (const lean_object*)&l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl___closed__0_value;
static const lean_string_object l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "max level expected"};
static const lean_object* l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl___closed__1 = (const lean_object*)&l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl___closed__1_value;
static lean_once_cell_t l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 49, .m_capacity = 49, .m_length = 48, .m_data = "_private.Lean.Level.0.Lean.Level.updateIMax!Impl"};
static const lean_object* l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl___closed__0 = (const lean_object*)&l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl___closed__0_value;
static const lean_string_object l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "imax level expected"};
static const lean_object* l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl___closed__1 = (const lean_object*)&l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl___closed__1_value;
static lean_once_cell_t l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_mkNaryMax(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_substParams_go(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_substParams(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_getParamSubst(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_getParamSubst___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_substParams_go___at___00Lean_Level_instantiateParams_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_substParams_go___at___00Lean_Level_instantiateParams_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_instantiateParams(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_instantiateParams___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_level_instantiate_params(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_instantiateParamsEx___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Level_0__Lean_Level_geq_go(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_geq_go___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lean_level_geq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_geq___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_collectMVars_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Level_collectMVars_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Level_collectMVars_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_collectMVars(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Level_collectMVars_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Level_collectMVars_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_collectMVars_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_find_x3f_visit(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_find_x3f(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Level_any(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_any___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Nat_toLevel(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Nat_toLevel___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Nat_imax(lean_object* v_n_1_, lean_object* v_m_2_){
_start:
{
lean_object* v___x_3_; uint8_t v___x_4_; 
v___x_3_ = lean_unsigned_to_nat(0u);
v___x_4_ = lean_nat_dec_eq(v_m_2_, v___x_3_);
if (v___x_4_ == 0)
{
uint8_t v___x_5_; 
v___x_5_ = lean_nat_dec_le(v_n_1_, v_m_2_);
if (v___x_5_ == 0)
{
lean_inc(v_n_1_);
return v_n_1_;
}
else
{
lean_inc(v_m_2_);
return v_m_2_;
}
}
else
{
return v___x_3_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Nat_imax___boxed(lean_object* v_n_6_, lean_object* v_m_7_){
_start:
{
lean_object* v_res_8_; 
v_res_8_ = l_Lean_Nat_imax(v_n_6_, v_m_7_);
lean_dec(v_m_7_);
lean_dec(v_n_6_);
return v_res_8_;
}
}
static uint64_t _init_l_Lean_instInhabitedData___aux__1(void){
_start:
{
uint64_t v___x_9_; 
v___x_9_ = 0ULL;
return v___x_9_;
}
}
static uint64_t _init_l_Lean_instInhabitedData(void){
_start:
{
uint64_t v___x_10_; 
v___x_10_ = 0ULL;
return v___x_10_;
}
}
LEAN_EXPORT uint64_t l_Lean_Level_Data_hash(uint64_t v_c_11_){
_start:
{
uint32_t v___x_12_; uint64_t v___x_13_; 
v___x_12_ = lean_uint64_to_uint32(v_c_11_);
v___x_13_ = lean_uint32_to_uint64(v___x_12_);
return v___x_13_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Data_hash___boxed(lean_object* v_c_14_){
_start:
{
uint64_t v_c_boxed_15_; uint64_t v_res_16_; lean_object* v_r_17_; 
v_c_boxed_15_ = lean_unbox_uint64(v_c_14_);
lean_dec_ref(v_c_14_);
v_res_16_ = l_Lean_Level_Data_hash(v_c_boxed_15_);
v_r_17_ = lean_box_uint64(v_res_16_);
return v_r_17_;
}
}
LEAN_EXPORT uint32_t l_Lean_Level_Data_depth(uint64_t v_c_20_){
_start:
{
uint64_t v___x_21_; uint64_t v___x_22_; uint32_t v___x_23_; 
v___x_21_ = 40ULL;
v___x_22_ = lean_uint64_shift_right(v_c_20_, v___x_21_);
v___x_23_ = lean_uint64_to_uint32(v___x_22_);
return v___x_23_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Data_depth___boxed(lean_object* v_c_24_){
_start:
{
uint64_t v_c_boxed_25_; uint32_t v_res_26_; lean_object* v_r_27_; 
v_c_boxed_25_ = lean_unbox_uint64(v_c_24_);
lean_dec_ref(v_c_24_);
v_res_26_ = l_Lean_Level_Data_depth(v_c_boxed_25_);
v_r_27_ = lean_box_uint32(v_res_26_);
return v_r_27_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Data_hasMVar(uint64_t v_c_28_){
_start:
{
uint64_t v___x_29_; uint64_t v___x_30_; uint64_t v___x_31_; uint64_t v___x_32_; uint8_t v___x_33_; 
v___x_29_ = 32ULL;
v___x_30_ = lean_uint64_shift_right(v_c_28_, v___x_29_);
v___x_31_ = 1ULL;
v___x_32_ = lean_uint64_land(v___x_30_, v___x_31_);
v___x_33_ = lean_uint64_dec_eq(v___x_32_, v___x_31_);
return v___x_33_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Data_hasMVar___boxed(lean_object* v_c_34_){
_start:
{
uint64_t v_c_boxed_35_; uint8_t v_res_36_; lean_object* v_r_37_; 
v_c_boxed_35_ = lean_unbox_uint64(v_c_34_);
lean_dec_ref(v_c_34_);
v_res_36_ = l_Lean_Level_Data_hasMVar(v_c_boxed_35_);
v_r_37_ = lean_box(v_res_36_);
return v_r_37_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Data_hasParam(uint64_t v_c_38_){
_start:
{
uint64_t v___x_39_; uint64_t v___x_40_; uint64_t v___x_41_; uint64_t v___x_42_; uint8_t v___x_43_; 
v___x_39_ = 33ULL;
v___x_40_ = lean_uint64_shift_right(v_c_38_, v___x_39_);
v___x_41_ = 1ULL;
v___x_42_ = lean_uint64_land(v___x_40_, v___x_41_);
v___x_43_ = lean_uint64_dec_eq(v___x_42_, v___x_41_);
return v___x_43_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Data_hasParam___boxed(lean_object* v_c_44_){
_start:
{
uint64_t v_c_boxed_45_; uint8_t v_res_46_; lean_object* v_r_47_; 
v_c_boxed_45_ = lean_unbox_uint64(v_c_44_);
lean_dec_ref(v_c_44_);
v_res_46_ = l_Lean_Level_Data_hasParam(v_c_boxed_45_);
v_r_47_ = lean_box(v_res_46_);
return v_r_47_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_mkData___boxed(lean_object* v_h_52_, lean_object* v_depth_53_, lean_object* v_hasMVar_54_, lean_object* v_hasParam_55_){
_start:
{
uint64_t v_h_boxed_56_; uint8_t v_hasMVar_boxed_57_; uint8_t v_hasParam_boxed_58_; uint64_t v_res_59_; lean_object* v_r_60_; 
v_h_boxed_56_ = lean_unbox_uint64(v_h_52_);
lean_dec_ref(v_h_52_);
v_hasMVar_boxed_57_ = lean_unbox(v_hasMVar_54_);
v_hasParam_boxed_58_ = lean_unbox(v_hasParam_55_);
v_res_59_ = lean_level_mk_data(v_h_boxed_56_, v_depth_53_, v_hasMVar_boxed_57_, v_hasParam_boxed_58_);
v_r_60_ = lean_box_uint64(v_res_59_);
return v_r_60_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprData___lam__0(uint64_t v_v_67_, lean_object* v_prec_68_){
_start:
{
lean_object* v_r_70_; lean_object* v_r_74_; lean_object* v_r_83_; lean_object* v___x_91_; uint64_t v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v_r_95_; uint32_t v___x_96_; uint32_t v___x_97_; uint8_t v___x_98_; 
v___x_91_ = ((lean_object*)(l_Lean_instReprData___lam__0___closed__4));
v___x_92_ = l_Lean_Level_Data_hash(v_v_67_);
v___x_93_ = lean_uint64_to_nat(v___x_92_);
v___x_94_ = l_Nat_reprFast(v___x_93_);
lean_dec(v___x_93_);
v_r_95_ = lean_string_append(v___x_91_, v___x_94_);
lean_dec_ref(v___x_94_);
v___x_96_ = l_Lean_Level_Data_depth(v_v_67_);
v___x_97_ = 0;
v___x_98_ = lean_uint32_dec_eq(v___x_96_, v___x_97_);
if (v___x_98_ == 0)
{
lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v_r_105_; 
v___x_99_ = ((lean_object*)(l_Lean_instReprData___lam__0___closed__5));
v___x_100_ = lean_string_append(v_r_95_, v___x_99_);
v___x_101_ = lean_uint32_to_nat(v___x_96_);
v___x_102_ = l_Nat_reprFast(v___x_101_);
lean_dec(v___x_101_);
v___x_103_ = lean_string_append(v___x_100_, v___x_102_);
lean_dec_ref(v___x_102_);
v___x_104_ = ((lean_object*)(l_Lean_instReprData___lam__0___closed__2));
v_r_105_ = lean_string_append(v___x_103_, v___x_104_);
v_r_83_ = v_r_105_;
goto v___jp_82_;
}
else
{
v_r_83_ = v_r_95_;
goto v___jp_82_;
}
v___jp_69_:
{
lean_object* v___x_71_; lean_object* v___x_72_; 
v___x_71_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_71_, 0, v_r_70_);
v___x_72_ = l_Repr_addAppParen(v___x_71_, v_prec_68_);
return v___x_72_;
}
v___jp_73_:
{
uint8_t v___x_75_; 
v___x_75_ = l_Lean_Level_Data_hasParam(v_v_67_);
if (v___x_75_ == 0)
{
v_r_70_ = v_r_74_;
goto v___jp_69_;
}
else
{
lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v_r_81_; 
v___x_76_ = ((lean_object*)(l_Lean_instReprData___lam__0___closed__0));
v___x_77_ = lean_string_append(v_r_74_, v___x_76_);
v___x_78_ = ((lean_object*)(l_Lean_instReprData___lam__0___closed__1));
v___x_79_ = lean_string_append(v___x_77_, v___x_78_);
v___x_80_ = ((lean_object*)(l_Lean_instReprData___lam__0___closed__2));
v_r_81_ = lean_string_append(v___x_79_, v___x_80_);
v_r_70_ = v_r_81_;
goto v___jp_69_;
}
}
v___jp_82_:
{
uint8_t v___x_84_; 
v___x_84_ = l_Lean_Level_Data_hasMVar(v_v_67_);
if (v___x_84_ == 0)
{
v_r_74_ = v_r_83_;
goto v___jp_73_;
}
else
{
lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v_r_90_; 
v___x_85_ = ((lean_object*)(l_Lean_instReprData___lam__0___closed__3));
v___x_86_ = lean_string_append(v_r_83_, v___x_85_);
v___x_87_ = ((lean_object*)(l_Lean_instReprData___lam__0___closed__1));
v___x_88_ = lean_string_append(v___x_86_, v___x_87_);
v___x_89_ = ((lean_object*)(l_Lean_instReprData___lam__0___closed__2));
v_r_90_ = lean_string_append(v___x_88_, v___x_89_);
v_r_74_ = v_r_90_;
goto v___jp_73_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instReprData___lam__0___boxed(lean_object* v_v_106_, lean_object* v_prec_107_){
_start:
{
uint64_t v_v_boxed_108_; lean_object* v_res_109_; 
v_v_boxed_108_ = lean_unbox_uint64(v_v_106_);
lean_dec_ref(v_v_106_);
v_res_109_ = l_Lean_instReprData___lam__0(v_v_boxed_108_, v_prec_107_);
lean_dec(v_prec_107_);
return v_res_109_;
}
}
static lean_object* _init_l_Lean_instInhabitedLevelMVarId_default(void){
_start:
{
lean_object* v___x_112_; 
v___x_112_ = lean_box(0);
return v___x_112_;
}
}
static lean_object* _init_l_Lean_instInhabitedLevelMVarId(void){
_start:
{
lean_object* v___x_113_; 
v___x_113_ = lean_box(0);
return v___x_113_;
}
}
LEAN_EXPORT uint8_t l_Lean_instBEqLevelMVarId_beq(lean_object* v_x_114_, lean_object* v_x_115_){
_start:
{
uint8_t v___x_116_; 
v___x_116_ = lean_name_eq(v_x_114_, v_x_115_);
return v___x_116_;
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqLevelMVarId_beq___boxed(lean_object* v_x_117_, lean_object* v_x_118_){
_start:
{
uint8_t v_res_119_; lean_object* v_r_120_; 
v_res_119_ = l_Lean_instBEqLevelMVarId_beq(v_x_117_, v_x_118_);
lean_dec(v_x_118_);
lean_dec(v_x_117_);
v_r_120_ = lean_box(v_res_119_);
return v_r_120_;
}
}
LEAN_EXPORT uint64_t l_Lean_instHashableLevelMVarId_hash(lean_object* v_t_123_){
_start:
{
if (lean_obj_tag(v_t_123_) == 0)
{
uint64_t v___x_124_; 
v___x_124_ = 1723ULL;
return v___x_124_;
}
else
{
uint64_t v_hash_125_; 
v_hash_125_ = lean_ctor_get_uint64(v_t_123_, sizeof(void*)*2);
return v_hash_125_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instHashableLevelMVarId_hash___boxed(lean_object* v_t_126_){
_start:
{
uint64_t v_res_127_; lean_object* v_r_128_; 
v_res_127_ = l_Lean_instHashableLevelMVarId_hash(v_t_126_);
lean_dec(v_t_126_);
v_r_128_ = lean_box_uint64(v_res_127_);
return v_r_128_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_instReprLevelMVarId_repr_spec__0(lean_object* v_a_131_){
_start:
{
lean_object* v___x_132_; 
v___x_132_ = lean_nat_to_int(v_a_131_);
return v___x_132_;
}
}
static lean_object* _init_l_Lean_instReprLevelMVarId_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_146_; lean_object* v___x_147_; 
v___x_146_ = lean_unsigned_to_nat(8u);
v___x_147_ = lean_nat_to_int(v___x_146_);
return v___x_147_;
}
}
static lean_object* _init_l_Lean_instReprLevelMVarId_repr___redArg___closed__9(void){
_start:
{
lean_object* v___x_149_; lean_object* v___x_150_; 
v___x_149_ = ((lean_object*)(l_Lean_instReprLevelMVarId_repr___redArg___closed__0));
v___x_150_ = lean_string_length(v___x_149_);
return v___x_150_;
}
}
static lean_object* _init_l_Lean_instReprLevelMVarId_repr___redArg___closed__10(void){
_start:
{
lean_object* v___x_151_; lean_object* v___x_152_; 
v___x_151_ = lean_obj_once(&l_Lean_instReprLevelMVarId_repr___redArg___closed__9, &l_Lean_instReprLevelMVarId_repr___redArg___closed__9_once, _init_l_Lean_instReprLevelMVarId_repr___redArg___closed__9);
v___x_152_ = lean_nat_to_int(v___x_151_);
return v___x_152_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprLevelMVarId_repr___redArg(lean_object* v_x_157_){
_start:
{
lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v___x_162_; uint8_t v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; 
v___x_158_ = ((lean_object*)(l_Lean_instReprLevelMVarId_repr___redArg___closed__6));
v___x_159_ = lean_obj_once(&l_Lean_instReprLevelMVarId_repr___redArg___closed__7, &l_Lean_instReprLevelMVarId_repr___redArg___closed__7_once, _init_l_Lean_instReprLevelMVarId_repr___redArg___closed__7);
v___x_160_ = lean_unsigned_to_nat(0u);
v___x_161_ = l_Lean_Name_reprPrec(v_x_157_, v___x_160_);
v___x_162_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_162_, 0, v___x_159_);
lean_ctor_set(v___x_162_, 1, v___x_161_);
v___x_163_ = 0;
v___x_164_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_164_, 0, v___x_162_);
lean_ctor_set_uint8(v___x_164_, sizeof(void*)*1, v___x_163_);
v___x_165_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_165_, 0, v___x_158_);
lean_ctor_set(v___x_165_, 1, v___x_164_);
v___x_166_ = lean_obj_once(&l_Lean_instReprLevelMVarId_repr___redArg___closed__10, &l_Lean_instReprLevelMVarId_repr___redArg___closed__10_once, _init_l_Lean_instReprLevelMVarId_repr___redArg___closed__10);
v___x_167_ = ((lean_object*)(l_Lean_instReprLevelMVarId_repr___redArg___closed__11));
v___x_168_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_168_, 0, v___x_167_);
lean_ctor_set(v___x_168_, 1, v___x_165_);
v___x_169_ = ((lean_object*)(l_Lean_instReprLevelMVarId_repr___redArg___closed__12));
v___x_170_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_170_, 0, v___x_168_);
lean_ctor_set(v___x_170_, 1, v___x_169_);
v___x_171_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_171_, 0, v___x_166_);
lean_ctor_set(v___x_171_, 1, v___x_170_);
v___x_172_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_172_, 0, v___x_171_);
lean_ctor_set_uint8(v___x_172_, sizeof(void*)*1, v___x_163_);
return v___x_172_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprLevelMVarId_repr(lean_object* v_x_173_, lean_object* v_prec_174_){
_start:
{
lean_object* v___x_175_; 
v___x_175_ = l_Lean_instReprLevelMVarId_repr___redArg(v_x_173_);
return v___x_175_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprLevelMVarId_repr___boxed(lean_object* v_x_176_, lean_object* v_prec_177_){
_start:
{
lean_object* v_res_178_; 
v_res_178_ = l_Lean_instReprLevelMVarId_repr(v_x_176_, v_prec_177_);
lean_dec(v_prec_177_);
return v_res_178_;
}
}
static lean_object* _init_l_Lean_instInhabitedLMVarIdSet___aux__1(void){
_start:
{
lean_object* v___x_183_; 
v___x_183_ = lean_box(1);
return v___x_183_;
}
}
static lean_object* _init_l_Lean_instInhabitedLMVarIdSet(void){
_start:
{
lean_object* v___x_184_; 
v___x_184_ = lean_box(1);
return v___x_184_;
}
}
static lean_object* _init_l_Lean_instEmptyCollectionLMVarIdSet___aux__1(void){
_start:
{
lean_object* v___x_185_; 
v___x_185_ = lean_box(1);
return v___x_185_;
}
}
static lean_object* _init_l_Lean_instEmptyCollectionLMVarIdSet(void){
_start:
{
lean_object* v___x_186_; 
v___x_186_ = lean_box(1);
return v___x_186_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInLMVarIdSetLMVarIdOfMonad___aux__1___redArg___lam__0(lean_object* v_f_187_, lean_object* v_a_188_, lean_object* v_b_189_, lean_object* v_c_190_){
_start:
{
lean_object* v___x_191_; 
v___x_191_ = lean_apply_2(v_f_187_, v_a_188_, v_c_190_);
return v___x_191_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInLMVarIdSetLMVarIdOfMonad___aux__1___redArg___lam__1(lean_object* v_toPure_192_, lean_object* v_____do__lift_193_){
_start:
{
lean_object* v_a_194_; lean_object* v___x_195_; 
v_a_194_ = lean_ctor_get(v_____do__lift_193_, 0);
lean_inc(v_a_194_);
lean_dec_ref(v_____do__lift_193_);
v___x_195_ = lean_apply_2(v_toPure_192_, lean_box(0), v_a_194_);
return v___x_195_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInLMVarIdSetLMVarIdOfMonad___aux__1___redArg(lean_object* v_inst_196_, lean_object* v_m_197_, lean_object* v_init_198_, lean_object* v_f_199_){
_start:
{
lean_object* v_toApplicative_200_; lean_object* v_toBind_201_; lean_object* v_toPure_202_; lean_object* v___f_203_; lean_object* v___x_204_; lean_object* v___f_205_; lean_object* v___x_206_; 
v_toApplicative_200_ = lean_ctor_get(v_inst_196_, 0);
v_toBind_201_ = lean_ctor_get(v_inst_196_, 1);
lean_inc(v_toBind_201_);
v_toPure_202_ = lean_ctor_get(v_toApplicative_200_, 1);
lean_inc(v_toPure_202_);
v___f_203_ = lean_alloc_closure((void*)(l_Lean_instForInLMVarIdSetLMVarIdOfMonad___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_203_, 0, v_f_199_);
v___x_204_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_196_, v___f_203_, v_init_198_, v_m_197_);
v___f_205_ = lean_alloc_closure((void*)(l_Lean_instForInLMVarIdSetLMVarIdOfMonad___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_205_, 0, v_toPure_202_);
v___x_206_ = lean_apply_4(v_toBind_201_, lean_box(0), lean_box(0), v___x_204_, v___f_205_);
return v___x_206_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInLMVarIdSetLMVarIdOfMonad___aux__1(lean_object* v_m_207_, lean_object* v_inst_208_, lean_object* v_00_u03b2_209_, lean_object* v_m_210_, lean_object* v_init_211_, lean_object* v_f_212_){
_start:
{
lean_object* v_toApplicative_213_; lean_object* v_toBind_214_; lean_object* v_toPure_215_; lean_object* v___f_216_; lean_object* v___x_217_; lean_object* v___f_218_; lean_object* v___x_219_; 
v_toApplicative_213_ = lean_ctor_get(v_inst_208_, 0);
v_toBind_214_ = lean_ctor_get(v_inst_208_, 1);
lean_inc(v_toBind_214_);
v_toPure_215_ = lean_ctor_get(v_toApplicative_213_, 1);
lean_inc(v_toPure_215_);
v___f_216_ = lean_alloc_closure((void*)(l_Lean_instForInLMVarIdSetLMVarIdOfMonad___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_216_, 0, v_f_212_);
v___x_217_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_208_, v___f_216_, v_init_211_, v_m_210_);
v___f_218_ = lean_alloc_closure((void*)(l_Lean_instForInLMVarIdSetLMVarIdOfMonad___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_218_, 0, v_toPure_215_);
v___x_219_ = lean_apply_4(v_toBind_214_, lean_box(0), lean_box(0), v___x_217_, v___f_218_);
return v___x_219_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInLMVarIdSetLMVarIdOfMonad___redArg(lean_object* v_inst_220_){
_start:
{
lean_object* v___x_221_; 
v___x_221_ = lean_alloc_closure((void*)(l_Lean_instForInLMVarIdSetLMVarIdOfMonad___aux__1), 6, 2);
lean_closure_set(v___x_221_, 0, lean_box(0));
lean_closure_set(v___x_221_, 1, v_inst_220_);
return v___x_221_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInLMVarIdSetLMVarIdOfMonad(lean_object* v_m_222_, lean_object* v_inst_223_){
_start:
{
lean_object* v___x_224_; 
v___x_224_ = lean_alloc_closure((void*)(l_Lean_instForInLMVarIdSetLMVarIdOfMonad___aux__1), 6, 2);
lean_closure_set(v___x_224_, 0, lean_box(0));
lean_closure_set(v___x_224_, 1, v_inst_223_);
return v___x_224_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionLMVarIdMap___aux__1___redArg(){
_start:
{
lean_object* v___x_226_; 
v___x_226_ = lean_box(1);
return v___x_226_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionLMVarIdMap___aux__1___redArg___boxed(lean_object* v___dummy_227_){
_start:
{
lean_object* v_res_228_; 
v_res_228_ = l_Lean_instEmptyCollectionLMVarIdMap___aux__1___redArg();
return v_res_228_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionLMVarIdMap___aux__1(lean_object* v_00_u03b1_229_){
_start:
{
lean_object* v___x_230_; 
v___x_230_ = lean_box(1);
return v___x_230_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionLMVarIdMap___redArg(){
_start:
{
lean_object* v___x_232_; 
v___x_232_ = lean_box(1);
return v___x_232_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionLMVarIdMap___redArg___boxed(lean_object* v___dummy_233_){
_start:
{
lean_object* v_res_234_; 
v_res_234_ = l_Lean_instEmptyCollectionLMVarIdMap___redArg();
return v_res_234_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionLMVarIdMap(lean_object* v_00_u03b1_235_){
_start:
{
lean_object* v___x_236_; 
v___x_236_ = lean_box(1);
return v___x_236_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInLMVarIdMapProdLMVarIdOfMonad___aux__1___redArg___lam__0(lean_object* v_f_237_, lean_object* v_a_238_, lean_object* v_b_239_, lean_object* v_c_240_){
_start:
{
lean_object* v___x_241_; lean_object* v___x_242_; 
v___x_241_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_241_, 0, v_a_238_);
lean_ctor_set(v___x_241_, 1, v_b_239_);
v___x_242_ = lean_apply_2(v_f_237_, v___x_241_, v_c_240_);
return v___x_242_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInLMVarIdMapProdLMVarIdOfMonad___aux__1___redArg(lean_object* v_inst_243_, lean_object* v_m_244_, lean_object* v_init_245_, lean_object* v_f_246_){
_start:
{
lean_object* v_toApplicative_247_; lean_object* v_toBind_248_; lean_object* v_toPure_249_; lean_object* v___f_250_; lean_object* v___x_251_; lean_object* v___f_252_; lean_object* v___x_253_; 
v_toApplicative_247_ = lean_ctor_get(v_inst_243_, 0);
v_toBind_248_ = lean_ctor_get(v_inst_243_, 1);
lean_inc(v_toBind_248_);
v_toPure_249_ = lean_ctor_get(v_toApplicative_247_, 1);
lean_inc(v_toPure_249_);
v___f_250_ = lean_alloc_closure((void*)(l_Lean_instForInLMVarIdMapProdLMVarIdOfMonad___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_250_, 0, v_f_246_);
v___x_251_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_243_, v___f_250_, v_init_245_, v_m_244_);
v___f_252_ = lean_alloc_closure((void*)(l_Lean_instForInLMVarIdSetLMVarIdOfMonad___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_252_, 0, v_toPure_249_);
v___x_253_ = lean_apply_4(v_toBind_248_, lean_box(0), lean_box(0), v___x_251_, v___f_252_);
return v___x_253_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInLMVarIdMapProdLMVarIdOfMonad___aux__1(lean_object* v_m_254_, lean_object* v_00_u03b1_255_, lean_object* v_inst_256_, lean_object* v_00_u03b2_257_, lean_object* v_m_258_, lean_object* v_init_259_, lean_object* v_f_260_){
_start:
{
lean_object* v_toApplicative_261_; lean_object* v_toBind_262_; lean_object* v_toPure_263_; lean_object* v___f_264_; lean_object* v___x_265_; lean_object* v___f_266_; lean_object* v___x_267_; 
v_toApplicative_261_ = lean_ctor_get(v_inst_256_, 0);
v_toBind_262_ = lean_ctor_get(v_inst_256_, 1);
lean_inc(v_toBind_262_);
v_toPure_263_ = lean_ctor_get(v_toApplicative_261_, 1);
lean_inc(v_toPure_263_);
v___f_264_ = lean_alloc_closure((void*)(l_Lean_instForInLMVarIdMapProdLMVarIdOfMonad___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_264_, 0, v_f_260_);
v___x_265_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_256_, v___f_264_, v_init_259_, v_m_258_);
v___f_266_ = lean_alloc_closure((void*)(l_Lean_instForInLMVarIdSetLMVarIdOfMonad___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_266_, 0, v_toPure_263_);
v___x_267_ = lean_apply_4(v_toBind_262_, lean_box(0), lean_box(0), v___x_265_, v___f_266_);
return v___x_267_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInLMVarIdMapProdLMVarIdOfMonad___redArg(lean_object* v_inst_268_){
_start:
{
lean_object* v___x_269_; 
v___x_269_ = lean_alloc_closure((void*)(l_Lean_instForInLMVarIdMapProdLMVarIdOfMonad___aux__1), 7, 3);
lean_closure_set(v___x_269_, 0, lean_box(0));
lean_closure_set(v___x_269_, 1, lean_box(0));
lean_closure_set(v___x_269_, 2, v_inst_268_);
return v___x_269_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInLMVarIdMapProdLMVarIdOfMonad(lean_object* v_m_270_, lean_object* v_00_u03b1_271_, lean_object* v_inst_272_){
_start:
{
lean_object* v___x_273_; 
v___x_273_ = lean_alloc_closure((void*)(l_Lean_instForInLMVarIdMapProdLMVarIdOfMonad___aux__1), 7, 3);
lean_closure_set(v___x_273_, 0, lean_box(0));
lean_closure_set(v___x_273_, 1, lean_box(0));
lean_closure_set(v___x_273_, 2, v_inst_272_);
return v___x_273_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedLMVarIdMap___redArg(){
_start:
{
lean_object* v___x_275_; 
v___x_275_ = lean_box(1);
return v___x_275_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedLMVarIdMap___redArg___boxed(lean_object* v___dummy_276_){
_start:
{
lean_object* v_res_277_; 
v_res_277_ = l_Lean_instInhabitedLMVarIdMap___redArg();
return v_res_277_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedLMVarIdMap(lean_object* v_00_u03b1_278_){
_start:
{
lean_object* v___x_279_; 
v___x_279_ = lean_box(1);
return v___x_279_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_ctorIdx___impl(lean_object* v_x_280_){
_start:
{
lean_object* v___x_281_; 
v___x_281_ = lean_obj_tag_nat(v_x_280_);
return v___x_281_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_ctorIdx___impl___boxed(lean_object* v_x_282_){
_start:
{
lean_object* v_res_283_; 
v_res_283_ = l_Lean_Level_ctorIdx___impl(v_x_282_);
lean_dec(v_x_282_);
return v_res_283_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_ctorElim___redArg(lean_object* v_t_284_, lean_object* v_k_285_){
_start:
{
switch(lean_obj_tag(v_t_284_))
{
case 0:
{
return v_k_285_;
}
case 2:
{
lean_object* v_a_286_; lean_object* v_a_287_; lean_object* v___x_288_; 
v_a_286_ = lean_ctor_get(v_t_284_, 0);
lean_inc(v_a_286_);
v_a_287_ = lean_ctor_get(v_t_284_, 1);
lean_inc(v_a_287_);
lean_dec_ref_known(v_t_284_, 2);
v___x_288_ = lean_apply_2(v_k_285_, v_a_286_, v_a_287_);
return v___x_288_;
}
case 3:
{
lean_object* v_a_289_; lean_object* v_a_290_; lean_object* v___x_291_; 
v_a_289_ = lean_ctor_get(v_t_284_, 0);
lean_inc(v_a_289_);
v_a_290_ = lean_ctor_get(v_t_284_, 1);
lean_inc(v_a_290_);
lean_dec_ref_known(v_t_284_, 2);
v___x_291_ = lean_apply_2(v_k_285_, v_a_289_, v_a_290_);
return v___x_291_;
}
default: 
{
lean_object* v_a_292_; lean_object* v___x_293_; 
v_a_292_ = lean_ctor_get(v_t_284_, 0);
lean_inc(v_a_292_);
lean_dec(v_t_284_);
v___x_293_ = lean_apply_1(v_k_285_, v_a_292_);
return v___x_293_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_ctorElim(lean_object* v_motive_294_, lean_object* v_ctorIdx_295_, lean_object* v_t_296_, lean_object* v_h_297_, lean_object* v_k_298_){
_start:
{
lean_object* v___x_299_; 
v___x_299_ = l_Lean_Level_ctorElim___redArg(v_t_296_, v_k_298_);
return v___x_299_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_ctorElim___boxed(lean_object* v_motive_300_, lean_object* v_ctorIdx_301_, lean_object* v_t_302_, lean_object* v_h_303_, lean_object* v_k_304_){
_start:
{
lean_object* v_res_305_; 
v_res_305_ = l_Lean_Level_ctorElim(v_motive_300_, v_ctorIdx_301_, v_t_302_, v_h_303_, v_k_304_);
lean_dec(v_ctorIdx_301_);
return v_res_305_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_zero_elim___redArg(lean_object* v_t_306_, lean_object* v_zero_307_){
_start:
{
lean_object* v___x_308_; 
v___x_308_ = l_Lean_Level_ctorElim___redArg(v_t_306_, v_zero_307_);
return v___x_308_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_zero_elim(lean_object* v_motive_309_, lean_object* v_t_310_, lean_object* v_h_311_, lean_object* v_zero_312_){
_start:
{
lean_object* v___x_313_; 
v___x_313_ = l_Lean_Level_ctorElim___redArg(v_t_310_, v_zero_312_);
return v___x_313_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_succ_elim___redArg(lean_object* v_t_314_, lean_object* v_succ_315_){
_start:
{
lean_object* v___x_316_; 
v___x_316_ = l_Lean_Level_ctorElim___redArg(v_t_314_, v_succ_315_);
return v___x_316_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_succ_elim(lean_object* v_motive_317_, lean_object* v_t_318_, lean_object* v_h_319_, lean_object* v_succ_320_){
_start:
{
lean_object* v___x_321_; 
v___x_321_ = l_Lean_Level_ctorElim___redArg(v_t_318_, v_succ_320_);
return v___x_321_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_max_elim___redArg(lean_object* v_t_322_, lean_object* v_max_323_){
_start:
{
lean_object* v___x_324_; 
v___x_324_ = l_Lean_Level_ctorElim___redArg(v_t_322_, v_max_323_);
return v___x_324_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_max_elim(lean_object* v_motive_325_, lean_object* v_t_326_, lean_object* v_h_327_, lean_object* v_max_328_){
_start:
{
lean_object* v___x_329_; 
v___x_329_ = l_Lean_Level_ctorElim___redArg(v_t_326_, v_max_328_);
return v___x_329_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_imax_elim___redArg(lean_object* v_t_330_, lean_object* v_imax_331_){
_start:
{
lean_object* v___x_332_; 
v___x_332_ = l_Lean_Level_ctorElim___redArg(v_t_330_, v_imax_331_);
return v___x_332_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_imax_elim(lean_object* v_motive_333_, lean_object* v_t_334_, lean_object* v_h_335_, lean_object* v_imax_336_){
_start:
{
lean_object* v___x_337_; 
v___x_337_ = l_Lean_Level_ctorElim___redArg(v_t_334_, v_imax_336_);
return v___x_337_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_param_elim___redArg(lean_object* v_t_338_, lean_object* v_param_339_){
_start:
{
lean_object* v___x_340_; 
v___x_340_ = l_Lean_Level_ctorElim___redArg(v_t_338_, v_param_339_);
return v___x_340_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_param_elim(lean_object* v_motive_341_, lean_object* v_t_342_, lean_object* v_h_343_, lean_object* v_param_344_){
_start:
{
lean_object* v___x_345_; 
v___x_345_ = l_Lean_Level_ctorElim___redArg(v_t_342_, v_param_344_);
return v___x_345_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_mvar_elim___redArg(lean_object* v_t_346_, lean_object* v_mvar_347_){
_start:
{
lean_object* v___x_348_; 
v___x_348_ = l_Lean_Level_ctorElim___redArg(v_t_346_, v_mvar_347_);
return v___x_348_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_mvar_elim(lean_object* v_motive_349_, lean_object* v_t_350_, lean_object* v_h_351_, lean_object* v_mvar_352_){
_start:
{
lean_object* v___x_353_; 
v___x_353_ = l_Lean_Level_ctorElim___redArg(v_t_350_, v_mvar_352_);
return v___x_353_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_casesOn___override___redArg(lean_object* v_t_354_, lean_object* v_zero_355_, lean_object* v_succ_356_, lean_object* v_max_357_, lean_object* v_imax_358_, lean_object* v_param_359_, lean_object* v_mvar_360_){
_start:
{
switch(lean_obj_tag(v_t_354_))
{
case 0:
{
lean_dec(v_mvar_360_);
lean_dec(v_param_359_);
lean_dec(v_imax_358_);
lean_dec(v_max_357_);
lean_dec(v_succ_356_);
lean_inc(v_zero_355_);
return v_zero_355_;
}
case 1:
{
lean_object* v_a_361_; lean_object* v___x_362_; 
lean_dec(v_mvar_360_);
lean_dec(v_param_359_);
lean_dec(v_imax_358_);
lean_dec(v_max_357_);
v_a_361_ = lean_ctor_get(v_t_354_, 0);
lean_inc(v_a_361_);
lean_dec_ref_known(v_t_354_, 1);
v___x_362_ = lean_apply_1(v_succ_356_, v_a_361_);
return v___x_362_;
}
case 2:
{
lean_object* v_a_363_; lean_object* v_a_364_; lean_object* v___x_365_; 
lean_dec(v_mvar_360_);
lean_dec(v_param_359_);
lean_dec(v_imax_358_);
lean_dec(v_succ_356_);
v_a_363_ = lean_ctor_get(v_t_354_, 0);
lean_inc(v_a_363_);
v_a_364_ = lean_ctor_get(v_t_354_, 1);
lean_inc(v_a_364_);
lean_dec_ref_known(v_t_354_, 2);
v___x_365_ = lean_apply_2(v_max_357_, v_a_363_, v_a_364_);
return v___x_365_;
}
case 3:
{
lean_object* v_a_366_; lean_object* v_a_367_; lean_object* v___x_368_; 
lean_dec(v_mvar_360_);
lean_dec(v_param_359_);
lean_dec(v_max_357_);
lean_dec(v_succ_356_);
v_a_366_ = lean_ctor_get(v_t_354_, 0);
lean_inc(v_a_366_);
v_a_367_ = lean_ctor_get(v_t_354_, 1);
lean_inc(v_a_367_);
lean_dec_ref_known(v_t_354_, 2);
v___x_368_ = lean_apply_2(v_imax_358_, v_a_366_, v_a_367_);
return v___x_368_;
}
case 4:
{
lean_object* v_a_369_; lean_object* v___x_370_; 
lean_dec(v_mvar_360_);
lean_dec(v_imax_358_);
lean_dec(v_max_357_);
lean_dec(v_succ_356_);
v_a_369_ = lean_ctor_get(v_t_354_, 0);
lean_inc(v_a_369_);
lean_dec_ref_known(v_t_354_, 1);
v___x_370_ = lean_apply_1(v_param_359_, v_a_369_);
return v___x_370_;
}
case 5:
{
lean_object* v_a_371_; lean_object* v___x_372_; 
lean_dec(v_param_359_);
lean_dec(v_imax_358_);
lean_dec(v_max_357_);
lean_dec(v_succ_356_);
v_a_371_ = lean_ctor_get(v_t_354_, 0);
lean_inc(v_a_371_);
lean_dec_ref_known(v_t_354_, 1);
v___x_372_ = lean_apply_1(v_mvar_360_, v_a_371_);
return v___x_372_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_casesOn___override___redArg___boxed(lean_object* v_t_373_, lean_object* v_zero_374_, lean_object* v_succ_375_, lean_object* v_max_376_, lean_object* v_imax_377_, lean_object* v_param_378_, lean_object* v_mvar_379_){
_start:
{
lean_object* v_res_380_; 
v_res_380_ = l_Lean_Level_casesOn___override___redArg(v_t_373_, v_zero_374_, v_succ_375_, v_max_376_, v_imax_377_, v_param_378_, v_mvar_379_);
lean_dec(v_zero_374_);
return v_res_380_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_casesOn___override(lean_object* v_motive_381_, lean_object* v_t_382_, lean_object* v_zero_383_, lean_object* v_succ_384_, lean_object* v_max_385_, lean_object* v_imax_386_, lean_object* v_param_387_, lean_object* v_mvar_388_){
_start:
{
switch(lean_obj_tag(v_t_382_))
{
case 0:
{
lean_dec(v_mvar_388_);
lean_dec(v_param_387_);
lean_dec(v_imax_386_);
lean_dec(v_max_385_);
lean_dec(v_succ_384_);
lean_inc(v_zero_383_);
return v_zero_383_;
}
case 1:
{
lean_object* v_a_389_; lean_object* v___x_390_; 
lean_dec(v_mvar_388_);
lean_dec(v_param_387_);
lean_dec(v_imax_386_);
lean_dec(v_max_385_);
v_a_389_ = lean_ctor_get(v_t_382_, 0);
lean_inc(v_a_389_);
lean_dec_ref_known(v_t_382_, 1);
v___x_390_ = lean_apply_1(v_succ_384_, v_a_389_);
return v___x_390_;
}
case 2:
{
lean_object* v_a_391_; lean_object* v_a_392_; lean_object* v___x_393_; 
lean_dec(v_mvar_388_);
lean_dec(v_param_387_);
lean_dec(v_imax_386_);
lean_dec(v_succ_384_);
v_a_391_ = lean_ctor_get(v_t_382_, 0);
lean_inc(v_a_391_);
v_a_392_ = lean_ctor_get(v_t_382_, 1);
lean_inc(v_a_392_);
lean_dec_ref_known(v_t_382_, 2);
v___x_393_ = lean_apply_2(v_max_385_, v_a_391_, v_a_392_);
return v___x_393_;
}
case 3:
{
lean_object* v_a_394_; lean_object* v_a_395_; lean_object* v___x_396_; 
lean_dec(v_mvar_388_);
lean_dec(v_param_387_);
lean_dec(v_max_385_);
lean_dec(v_succ_384_);
v_a_394_ = lean_ctor_get(v_t_382_, 0);
lean_inc(v_a_394_);
v_a_395_ = lean_ctor_get(v_t_382_, 1);
lean_inc(v_a_395_);
lean_dec_ref_known(v_t_382_, 2);
v___x_396_ = lean_apply_2(v_imax_386_, v_a_394_, v_a_395_);
return v___x_396_;
}
case 4:
{
lean_object* v_a_397_; lean_object* v___x_398_; 
lean_dec(v_mvar_388_);
lean_dec(v_imax_386_);
lean_dec(v_max_385_);
lean_dec(v_succ_384_);
v_a_397_ = lean_ctor_get(v_t_382_, 0);
lean_inc(v_a_397_);
lean_dec_ref_known(v_t_382_, 1);
v___x_398_ = lean_apply_1(v_param_387_, v_a_397_);
return v___x_398_;
}
case 5:
{
lean_object* v_a_399_; lean_object* v___x_400_; 
lean_dec(v_param_387_);
lean_dec(v_imax_386_);
lean_dec(v_max_385_);
lean_dec(v_succ_384_);
v_a_399_ = lean_ctor_get(v_t_382_, 0);
lean_inc(v_a_399_);
lean_dec_ref_known(v_t_382_, 1);
v___x_400_ = lean_apply_1(v_mvar_388_, v_a_399_);
return v___x_400_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_casesOn___override___boxed(lean_object* v_motive_401_, lean_object* v_t_402_, lean_object* v_zero_403_, lean_object* v_succ_404_, lean_object* v_max_405_, lean_object* v_imax_406_, lean_object* v_param_407_, lean_object* v_mvar_408_){
_start:
{
lean_object* v_res_409_; 
v_res_409_ = l_Lean_Level_casesOn___override(v_motive_401_, v_t_402_, v_zero_403_, v_succ_404_, v_max_405_, v_imax_406_, v_param_407_, v_mvar_408_);
lean_dec(v_zero_403_);
return v_res_409_;
}
}
static lean_object* _init_l_Lean_Level_zero___override(void){
_start:
{
lean_object* v___x_410_; 
v___x_410_ = lean_box(0);
return v___x_410_;
}
}
static uint64_t _init_l_Lean_Level_data___override___closed__0(void){
_start:
{
uint8_t v___x_411_; lean_object* v___x_412_; uint64_t v___x_413_; uint64_t v___x_414_; 
v___x_411_ = 0;
v___x_412_ = lean_unsigned_to_nat(0u);
v___x_413_ = 2221ULL;
v___x_414_ = lean_level_mk_data(v___x_413_, v___x_412_, v___x_411_, v___x_411_);
return v___x_414_;
}
}
LEAN_EXPORT uint64_t l_Lean_Level_data___override(lean_object* v_x_415_){
_start:
{
switch(lean_obj_tag(v_x_415_))
{
case 0:
{
uint64_t v___x_416_; 
v___x_416_ = lean_uint64_once(&l_Lean_Level_data___override___closed__0, &l_Lean_Level_data___override___closed__0_once, _init_l_Lean_Level_data___override___closed__0);
return v___x_416_;
}
case 2:
{
uint64_t v_data_417_; 
v_data_417_ = lean_ctor_get_uint64(v_x_415_, sizeof(void*)*2);
return v_data_417_;
}
case 3:
{
uint64_t v_data_418_; 
v_data_418_ = lean_ctor_get_uint64(v_x_415_, sizeof(void*)*2);
return v_data_418_;
}
default: 
{
uint64_t v_data_419_; 
v_data_419_ = lean_ctor_get_uint64(v_x_415_, sizeof(void*)*1);
return v_data_419_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_data___override___boxed(lean_object* v_x_420_){
_start:
{
uint64_t v_res_421_; lean_object* v_r_422_; 
v_res_421_ = l_Lean_Level_data___override(v_x_420_);
lean_dec(v_x_420_);
v_r_422_ = lean_box_uint64(v_res_421_);
return v_r_422_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_succ___override(lean_object* v_a_423_){
_start:
{
uint64_t v___x_424_; uint64_t v___x_425_; uint64_t v___x_426_; uint64_t v___x_427_; uint32_t v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; lean_object* v___x_431_; uint8_t v___x_432_; uint8_t v___x_433_; uint64_t v___x_434_; lean_object* v___x_435_; 
v___x_424_ = 2243ULL;
v___x_425_ = l_Lean_Level_data___override(v_a_423_);
v___x_426_ = l_Lean_Level_Data_hash(v___x_425_);
v___x_427_ = lean_uint64_mix_hash(v___x_424_, v___x_426_);
v___x_428_ = l_Lean_Level_Data_depth(v___x_425_);
v___x_429_ = lean_uint32_to_nat(v___x_428_);
v___x_430_ = lean_unsigned_to_nat(1u);
v___x_431_ = lean_nat_add(v___x_429_, v___x_430_);
lean_dec(v___x_429_);
v___x_432_ = l_Lean_Level_Data_hasMVar(v___x_425_);
v___x_433_ = l_Lean_Level_Data_hasParam(v___x_425_);
v___x_434_ = lean_level_mk_data(v___x_427_, v___x_431_, v___x_432_, v___x_433_);
v___x_435_ = lean_alloc_ctor(1, 1, 8);
lean_ctor_set(v___x_435_, 0, v_a_423_);
lean_ctor_set_uint64(v___x_435_, sizeof(void*)*1, v___x_434_);
return v___x_435_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_max___override(lean_object* v_a_436_, lean_object* v_a_437_){
_start:
{
uint64_t v___x_438_; uint64_t v___x_439_; uint64_t v___x_440_; uint64_t v___x_441_; uint64_t v___x_442_; uint64_t v___x_443_; uint64_t v___x_444_; lean_object* v___y_446_; uint8_t v___y_447_; uint8_t v___y_448_; lean_object* v___y_452_; uint8_t v___y_453_; lean_object* v___y_457_; uint32_t v___x_462_; lean_object* v___x_463_; uint32_t v___x_464_; lean_object* v___x_465_; uint8_t v___x_466_; 
v___x_438_ = 2251ULL;
v___x_439_ = l_Lean_Level_data___override(v_a_436_);
v___x_440_ = l_Lean_Level_Data_hash(v___x_439_);
v___x_441_ = l_Lean_Level_data___override(v_a_437_);
v___x_442_ = l_Lean_Level_Data_hash(v___x_441_);
v___x_443_ = lean_uint64_mix_hash(v___x_440_, v___x_442_);
v___x_444_ = lean_uint64_mix_hash(v___x_438_, v___x_443_);
v___x_462_ = l_Lean_Level_Data_depth(v___x_439_);
v___x_463_ = lean_uint32_to_nat(v___x_462_);
v___x_464_ = l_Lean_Level_Data_depth(v___x_441_);
v___x_465_ = lean_uint32_to_nat(v___x_464_);
v___x_466_ = lean_nat_dec_le(v___x_463_, v___x_465_);
if (v___x_466_ == 0)
{
lean_dec(v___x_465_);
v___y_457_ = v___x_463_;
goto v___jp_456_;
}
else
{
lean_dec(v___x_463_);
v___y_457_ = v___x_465_;
goto v___jp_456_;
}
v___jp_445_:
{
uint64_t v___x_449_; lean_object* v___x_450_; 
v___x_449_ = lean_level_mk_data(v___x_444_, v___y_446_, v___y_447_, v___y_448_);
v___x_450_ = lean_alloc_ctor(2, 2, 8);
lean_ctor_set(v___x_450_, 0, v_a_436_);
lean_ctor_set(v___x_450_, 1, v_a_437_);
lean_ctor_set_uint64(v___x_450_, sizeof(void*)*2, v___x_449_);
return v___x_450_;
}
v___jp_451_:
{
uint8_t v___x_454_; 
v___x_454_ = l_Lean_Level_Data_hasParam(v___x_439_);
if (v___x_454_ == 0)
{
uint8_t v___x_455_; 
v___x_455_ = l_Lean_Level_Data_hasParam(v___x_441_);
v___y_446_ = v___y_452_;
v___y_447_ = v___y_453_;
v___y_448_ = v___x_455_;
goto v___jp_445_;
}
else
{
v___y_446_ = v___y_452_;
v___y_447_ = v___y_453_;
v___y_448_ = v___x_454_;
goto v___jp_445_;
}
}
v___jp_456_:
{
lean_object* v___x_458_; lean_object* v___x_459_; uint8_t v___x_460_; 
v___x_458_ = lean_unsigned_to_nat(1u);
v___x_459_ = lean_nat_add(v___y_457_, v___x_458_);
lean_dec(v___y_457_);
v___x_460_ = l_Lean_Level_Data_hasMVar(v___x_439_);
if (v___x_460_ == 0)
{
uint8_t v___x_461_; 
v___x_461_ = l_Lean_Level_Data_hasMVar(v___x_441_);
v___y_452_ = v___x_459_;
v___y_453_ = v___x_461_;
goto v___jp_451_;
}
else
{
v___y_452_ = v___x_459_;
v___y_453_ = v___x_460_;
goto v___jp_451_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_imax___override(lean_object* v_a_467_, lean_object* v_a_468_){
_start:
{
uint64_t v___x_469_; uint64_t v___x_470_; uint64_t v___x_471_; uint64_t v___x_472_; uint64_t v___x_473_; uint64_t v___x_474_; uint64_t v___x_475_; lean_object* v___y_477_; uint8_t v___y_478_; uint8_t v___y_479_; lean_object* v___y_483_; uint8_t v___y_484_; lean_object* v___y_488_; uint32_t v___x_493_; lean_object* v___x_494_; uint32_t v___x_495_; lean_object* v___x_496_; uint8_t v___x_497_; 
v___x_469_ = 2267ULL;
v___x_470_ = l_Lean_Level_data___override(v_a_467_);
v___x_471_ = l_Lean_Level_Data_hash(v___x_470_);
v___x_472_ = l_Lean_Level_data___override(v_a_468_);
v___x_473_ = l_Lean_Level_Data_hash(v___x_472_);
v___x_474_ = lean_uint64_mix_hash(v___x_471_, v___x_473_);
v___x_475_ = lean_uint64_mix_hash(v___x_469_, v___x_474_);
v___x_493_ = l_Lean_Level_Data_depth(v___x_470_);
v___x_494_ = lean_uint32_to_nat(v___x_493_);
v___x_495_ = l_Lean_Level_Data_depth(v___x_472_);
v___x_496_ = lean_uint32_to_nat(v___x_495_);
v___x_497_ = lean_nat_dec_le(v___x_494_, v___x_496_);
if (v___x_497_ == 0)
{
lean_dec(v___x_496_);
v___y_488_ = v___x_494_;
goto v___jp_487_;
}
else
{
lean_dec(v___x_494_);
v___y_488_ = v___x_496_;
goto v___jp_487_;
}
v___jp_476_:
{
uint64_t v___x_480_; lean_object* v___x_481_; 
v___x_480_ = lean_level_mk_data(v___x_475_, v___y_477_, v___y_478_, v___y_479_);
v___x_481_ = lean_alloc_ctor(3, 2, 8);
lean_ctor_set(v___x_481_, 0, v_a_467_);
lean_ctor_set(v___x_481_, 1, v_a_468_);
lean_ctor_set_uint64(v___x_481_, sizeof(void*)*2, v___x_480_);
return v___x_481_;
}
v___jp_482_:
{
uint8_t v___x_485_; 
v___x_485_ = l_Lean_Level_Data_hasParam(v___x_470_);
if (v___x_485_ == 0)
{
uint8_t v___x_486_; 
v___x_486_ = l_Lean_Level_Data_hasParam(v___x_472_);
v___y_477_ = v___y_483_;
v___y_478_ = v___y_484_;
v___y_479_ = v___x_486_;
goto v___jp_476_;
}
else
{
v___y_477_ = v___y_483_;
v___y_478_ = v___y_484_;
v___y_479_ = v___x_485_;
goto v___jp_476_;
}
}
v___jp_487_:
{
lean_object* v___x_489_; lean_object* v___x_490_; uint8_t v___x_491_; 
v___x_489_ = lean_unsigned_to_nat(1u);
v___x_490_ = lean_nat_add(v___y_488_, v___x_489_);
lean_dec(v___y_488_);
v___x_491_ = l_Lean_Level_Data_hasMVar(v___x_470_);
if (v___x_491_ == 0)
{
uint8_t v___x_492_; 
v___x_492_ = l_Lean_Level_Data_hasMVar(v___x_472_);
v___y_483_ = v___x_490_;
v___y_484_ = v___x_492_;
goto v___jp_482_;
}
else
{
v___y_483_ = v___x_490_;
v___y_484_ = v___x_491_;
goto v___jp_482_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_param___override(lean_object* v_a_498_){
_start:
{
uint64_t v___x_499_; uint64_t v___y_501_; 
v___x_499_ = 2239ULL;
if (lean_obj_tag(v_a_498_) == 0)
{
uint64_t v___x_508_; 
v___x_508_ = 1723ULL;
v___y_501_ = v___x_508_;
goto v___jp_500_;
}
else
{
uint64_t v_hash_509_; 
v_hash_509_ = lean_ctor_get_uint64(v_a_498_, sizeof(void*)*2);
v___y_501_ = v_hash_509_;
goto v___jp_500_;
}
v___jp_500_:
{
uint64_t v___x_502_; lean_object* v___x_503_; uint8_t v___x_504_; uint8_t v___x_505_; uint64_t v___x_506_; lean_object* v___x_507_; 
v___x_502_ = lean_uint64_mix_hash(v___x_499_, v___y_501_);
v___x_503_ = lean_unsigned_to_nat(0u);
v___x_504_ = 0;
v___x_505_ = 1;
v___x_506_ = lean_level_mk_data(v___x_502_, v___x_503_, v___x_504_, v___x_505_);
v___x_507_ = lean_alloc_ctor(4, 1, 8);
lean_ctor_set(v___x_507_, 0, v_a_498_);
lean_ctor_set_uint64(v___x_507_, sizeof(void*)*1, v___x_506_);
return v___x_507_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_mvar___override(lean_object* v_a_510_){
_start:
{
uint64_t v___x_511_; uint64_t v___x_512_; uint64_t v___x_513_; lean_object* v___x_514_; uint8_t v___x_515_; uint8_t v___x_516_; uint64_t v___x_517_; lean_object* v___x_518_; 
v___x_511_ = 2237ULL;
v___x_512_ = l_Lean_instHashableLevelMVarId_hash(v_a_510_);
v___x_513_ = lean_uint64_mix_hash(v___x_511_, v___x_512_);
v___x_514_ = lean_unsigned_to_nat(0u);
v___x_515_ = 1;
v___x_516_ = 0;
v___x_517_ = lean_level_mk_data(v___x_513_, v___x_514_, v___x_515_, v___x_516_);
v___x_518_ = lean_alloc_ctor(5, 1, 8);
lean_ctor_set(v___x_518_, 0, v_a_510_);
lean_ctor_set_uint64(v___x_518_, sizeof(void*)*1, v___x_517_);
return v___x_518_;
}
}
static lean_object* _init_l_Lean_instInhabitedLevel_default(void){
_start:
{
lean_object* v___x_519_; 
v___x_519_ = lean_box(0);
return v___x_519_;
}
}
static lean_object* _init_l_Lean_instInhabitedLevel(void){
_start:
{
lean_object* v___x_520_; 
v___x_520_ = lean_box(0);
return v___x_520_;
}
}
static lean_object* _init_l_Lean_instReprLevel_repr___closed__2(void){
_start:
{
lean_object* v___x_524_; lean_object* v___x_525_; 
v___x_524_ = lean_unsigned_to_nat(2u);
v___x_525_ = lean_nat_to_int(v___x_524_);
return v___x_525_;
}
}
static lean_object* _init_l_Lean_instReprLevel_repr___closed__3(void){
_start:
{
lean_object* v___x_526_; lean_object* v___x_527_; 
v___x_526_ = lean_unsigned_to_nat(1u);
v___x_527_ = lean_nat_to_int(v___x_526_);
return v___x_527_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprLevel_repr(lean_object* v_x_558_, lean_object* v_prec_559_){
_start:
{
lean_object* v___y_561_; 
switch(lean_obj_tag(v_x_558_))
{
case 0:
{
lean_object* v___x_567_; uint8_t v___x_568_; 
v___x_567_ = lean_unsigned_to_nat(1024u);
v___x_568_ = lean_nat_dec_le(v___x_567_, v_prec_559_);
if (v___x_568_ == 0)
{
lean_object* v___x_569_; 
v___x_569_ = lean_obj_once(&l_Lean_instReprLevel_repr___closed__2, &l_Lean_instReprLevel_repr___closed__2_once, _init_l_Lean_instReprLevel_repr___closed__2);
v___y_561_ = v___x_569_;
goto v___jp_560_;
}
else
{
lean_object* v___x_570_; 
v___x_570_ = lean_obj_once(&l_Lean_instReprLevel_repr___closed__3, &l_Lean_instReprLevel_repr___closed__3_once, _init_l_Lean_instReprLevel_repr___closed__3);
v___y_561_ = v___x_570_;
goto v___jp_560_;
}
}
case 1:
{
lean_object* v_a_571_; lean_object* v___x_572_; lean_object* v___y_574_; uint8_t v___x_582_; 
v_a_571_ = lean_ctor_get(v_x_558_, 0);
lean_inc(v_a_571_);
lean_dec_ref_known(v_x_558_, 1);
v___x_572_ = lean_unsigned_to_nat(1024u);
v___x_582_ = lean_nat_dec_le(v___x_572_, v_prec_559_);
if (v___x_582_ == 0)
{
lean_object* v___x_583_; 
v___x_583_ = lean_obj_once(&l_Lean_instReprLevel_repr___closed__2, &l_Lean_instReprLevel_repr___closed__2_once, _init_l_Lean_instReprLevel_repr___closed__2);
v___y_574_ = v___x_583_;
goto v___jp_573_;
}
else
{
lean_object* v___x_584_; 
v___x_584_ = lean_obj_once(&l_Lean_instReprLevel_repr___closed__3, &l_Lean_instReprLevel_repr___closed__3_once, _init_l_Lean_instReprLevel_repr___closed__3);
v___y_574_ = v___x_584_;
goto v___jp_573_;
}
v___jp_573_:
{
lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_577_; lean_object* v___x_578_; uint8_t v___x_579_; lean_object* v___x_580_; lean_object* v___x_581_; 
v___x_575_ = ((lean_object*)(l_Lean_instReprLevel_repr___closed__6));
v___x_576_ = l_Lean_instReprLevel_repr(v_a_571_, v___x_572_);
v___x_577_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_577_, 0, v___x_575_);
lean_ctor_set(v___x_577_, 1, v___x_576_);
lean_inc(v___y_574_);
v___x_578_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_578_, 0, v___y_574_);
lean_ctor_set(v___x_578_, 1, v___x_577_);
v___x_579_ = 0;
v___x_580_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_580_, 0, v___x_578_);
lean_ctor_set_uint8(v___x_580_, sizeof(void*)*1, v___x_579_);
v___x_581_ = l_Repr_addAppParen(v___x_580_, v_prec_559_);
return v___x_581_;
}
}
case 2:
{
lean_object* v_a_585_; lean_object* v_a_586_; lean_object* v___x_587_; lean_object* v___y_589_; uint8_t v___x_601_; 
v_a_585_ = lean_ctor_get(v_x_558_, 0);
lean_inc(v_a_585_);
v_a_586_ = lean_ctor_get(v_x_558_, 1);
lean_inc(v_a_586_);
lean_dec_ref_known(v_x_558_, 2);
v___x_587_ = lean_unsigned_to_nat(1024u);
v___x_601_ = lean_nat_dec_le(v___x_587_, v_prec_559_);
if (v___x_601_ == 0)
{
lean_object* v___x_602_; 
v___x_602_ = lean_obj_once(&l_Lean_instReprLevel_repr___closed__2, &l_Lean_instReprLevel_repr___closed__2_once, _init_l_Lean_instReprLevel_repr___closed__2);
v___y_589_ = v___x_602_;
goto v___jp_588_;
}
else
{
lean_object* v___x_603_; 
v___x_603_ = lean_obj_once(&l_Lean_instReprLevel_repr___closed__3, &l_Lean_instReprLevel_repr___closed__3_once, _init_l_Lean_instReprLevel_repr___closed__3);
v___y_589_ = v___x_603_;
goto v___jp_588_;
}
v___jp_588_:
{
lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; lean_object* v___x_593_; lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; uint8_t v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; 
v___x_590_ = lean_box(1);
v___x_591_ = ((lean_object*)(l_Lean_instReprLevel_repr___closed__9));
v___x_592_ = l_Lean_instReprLevel_repr(v_a_585_, v___x_587_);
v___x_593_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_593_, 0, v___x_591_);
lean_ctor_set(v___x_593_, 1, v___x_592_);
v___x_594_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_594_, 0, v___x_593_);
lean_ctor_set(v___x_594_, 1, v___x_590_);
v___x_595_ = l_Lean_instReprLevel_repr(v_a_586_, v___x_587_);
v___x_596_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_596_, 0, v___x_594_);
lean_ctor_set(v___x_596_, 1, v___x_595_);
lean_inc(v___y_589_);
v___x_597_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_597_, 0, v___y_589_);
lean_ctor_set(v___x_597_, 1, v___x_596_);
v___x_598_ = 0;
v___x_599_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_599_, 0, v___x_597_);
lean_ctor_set_uint8(v___x_599_, sizeof(void*)*1, v___x_598_);
v___x_600_ = l_Repr_addAppParen(v___x_599_, v_prec_559_);
return v___x_600_;
}
}
case 3:
{
lean_object* v_a_604_; lean_object* v_a_605_; lean_object* v___x_606_; lean_object* v___y_608_; uint8_t v___x_620_; 
v_a_604_ = lean_ctor_get(v_x_558_, 0);
lean_inc(v_a_604_);
v_a_605_ = lean_ctor_get(v_x_558_, 1);
lean_inc(v_a_605_);
lean_dec_ref_known(v_x_558_, 2);
v___x_606_ = lean_unsigned_to_nat(1024u);
v___x_620_ = lean_nat_dec_le(v___x_606_, v_prec_559_);
if (v___x_620_ == 0)
{
lean_object* v___x_621_; 
v___x_621_ = lean_obj_once(&l_Lean_instReprLevel_repr___closed__2, &l_Lean_instReprLevel_repr___closed__2_once, _init_l_Lean_instReprLevel_repr___closed__2);
v___y_608_ = v___x_621_;
goto v___jp_607_;
}
else
{
lean_object* v___x_622_; 
v___x_622_ = lean_obj_once(&l_Lean_instReprLevel_repr___closed__3, &l_Lean_instReprLevel_repr___closed__3_once, _init_l_Lean_instReprLevel_repr___closed__3);
v___y_608_ = v___x_622_;
goto v___jp_607_;
}
v___jp_607_:
{
lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v___x_616_; uint8_t v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; 
v___x_609_ = lean_box(1);
v___x_610_ = ((lean_object*)(l_Lean_instReprLevel_repr___closed__12));
v___x_611_ = l_Lean_instReprLevel_repr(v_a_604_, v___x_606_);
v___x_612_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_612_, 0, v___x_610_);
lean_ctor_set(v___x_612_, 1, v___x_611_);
v___x_613_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_613_, 0, v___x_612_);
lean_ctor_set(v___x_613_, 1, v___x_609_);
v___x_614_ = l_Lean_instReprLevel_repr(v_a_605_, v___x_606_);
v___x_615_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_615_, 0, v___x_613_);
lean_ctor_set(v___x_615_, 1, v___x_614_);
lean_inc(v___y_608_);
v___x_616_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_616_, 0, v___y_608_);
lean_ctor_set(v___x_616_, 1, v___x_615_);
v___x_617_ = 0;
v___x_618_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_618_, 0, v___x_616_);
lean_ctor_set_uint8(v___x_618_, sizeof(void*)*1, v___x_617_);
v___x_619_ = l_Repr_addAppParen(v___x_618_, v_prec_559_);
return v___x_619_;
}
}
case 4:
{
lean_object* v_a_623_; lean_object* v___y_625_; lean_object* v___x_634_; uint8_t v___x_635_; 
v_a_623_ = lean_ctor_get(v_x_558_, 0);
lean_inc(v_a_623_);
lean_dec_ref_known(v_x_558_, 1);
v___x_634_ = lean_unsigned_to_nat(1024u);
v___x_635_ = lean_nat_dec_le(v___x_634_, v_prec_559_);
if (v___x_635_ == 0)
{
lean_object* v___x_636_; 
v___x_636_ = lean_obj_once(&l_Lean_instReprLevel_repr___closed__2, &l_Lean_instReprLevel_repr___closed__2_once, _init_l_Lean_instReprLevel_repr___closed__2);
v___y_625_ = v___x_636_;
goto v___jp_624_;
}
else
{
lean_object* v___x_637_; 
v___x_637_ = lean_obj_once(&l_Lean_instReprLevel_repr___closed__3, &l_Lean_instReprLevel_repr___closed__3_once, _init_l_Lean_instReprLevel_repr___closed__3);
v___y_625_ = v___x_637_;
goto v___jp_624_;
}
v___jp_624_:
{
lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; uint8_t v___x_631_; lean_object* v___x_632_; lean_object* v___x_633_; 
v___x_626_ = ((lean_object*)(l_Lean_instReprLevel_repr___closed__15));
v___x_627_ = lean_unsigned_to_nat(1024u);
v___x_628_ = l_Lean_Name_reprPrec(v_a_623_, v___x_627_);
v___x_629_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_629_, 0, v___x_626_);
lean_ctor_set(v___x_629_, 1, v___x_628_);
lean_inc(v___y_625_);
v___x_630_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_630_, 0, v___y_625_);
lean_ctor_set(v___x_630_, 1, v___x_629_);
v___x_631_ = 0;
v___x_632_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_632_, 0, v___x_630_);
lean_ctor_set_uint8(v___x_632_, sizeof(void*)*1, v___x_631_);
v___x_633_ = l_Repr_addAppParen(v___x_632_, v_prec_559_);
return v___x_633_;
}
}
case 5:
{
lean_object* v_a_638_; lean_object* v___y_640_; lean_object* v___x_649_; uint8_t v___x_650_; 
v_a_638_ = lean_ctor_get(v_x_558_, 0);
lean_inc(v_a_638_);
lean_dec_ref_known(v_x_558_, 1);
v___x_649_ = lean_unsigned_to_nat(1024u);
v___x_650_ = lean_nat_dec_le(v___x_649_, v_prec_559_);
if (v___x_650_ == 0)
{
lean_object* v___x_651_; 
v___x_651_ = lean_obj_once(&l_Lean_instReprLevel_repr___closed__2, &l_Lean_instReprLevel_repr___closed__2_once, _init_l_Lean_instReprLevel_repr___closed__2);
v___y_640_ = v___x_651_;
goto v___jp_639_;
}
else
{
lean_object* v___x_652_; 
v___x_652_ = lean_obj_once(&l_Lean_instReprLevel_repr___closed__3, &l_Lean_instReprLevel_repr___closed__3_once, _init_l_Lean_instReprLevel_repr___closed__3);
v___y_640_ = v___x_652_;
goto v___jp_639_;
}
v___jp_639_:
{
lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_644_; lean_object* v___x_645_; uint8_t v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; 
v___x_641_ = ((lean_object*)(l_Lean_instReprLevel_repr___closed__18));
v___x_642_ = lean_unsigned_to_nat(1024u);
v___x_643_ = l_Lean_Name_reprPrec(v_a_638_, v___x_642_);
v___x_644_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_644_, 0, v___x_641_);
lean_ctor_set(v___x_644_, 1, v___x_643_);
lean_inc(v___y_640_);
v___x_645_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_645_, 0, v___y_640_);
lean_ctor_set(v___x_645_, 1, v___x_644_);
v___x_646_ = 0;
v___x_647_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_647_, 0, v___x_645_);
lean_ctor_set_uint8(v___x_647_, sizeof(void*)*1, v___x_646_);
v___x_648_ = l_Repr_addAppParen(v___x_647_, v_prec_559_);
return v___x_648_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_560_:
{
lean_object* v___x_562_; lean_object* v___x_563_; uint8_t v___x_564_; lean_object* v___x_565_; lean_object* v___x_566_; 
v___x_562_ = ((lean_object*)(l_Lean_instReprLevel_repr___closed__1));
lean_inc(v___y_561_);
v___x_563_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_563_, 0, v___y_561_);
lean_ctor_set(v___x_563_, 1, v___x_562_);
v___x_564_ = 0;
v___x_565_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_565_, 0, v___x_563_);
lean_ctor_set_uint8(v___x_565_, sizeof(void*)*1, v___x_564_);
v___x_566_ = l_Repr_addAppParen(v___x_565_, v_prec_559_);
return v___x_566_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instReprLevel_repr___boxed(lean_object* v_x_653_, lean_object* v_prec_654_){
_start:
{
lean_object* v_res_655_; 
v_res_655_ = l_Lean_instReprLevel_repr(v_x_653_, v_prec_654_);
lean_dec(v_prec_654_);
return v_res_655_;
}
}
LEAN_EXPORT uint64_t l_Lean_Level_hash(lean_object* v_u_658_){
_start:
{
uint64_t v___x_659_; uint64_t v___x_660_; 
v___x_659_ = l_Lean_Level_data___override(v_u_658_);
v___x_660_ = l_Lean_Level_Data_hash(v___x_659_);
return v___x_660_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_hash___boxed(lean_object* v_u_661_){
_start:
{
uint64_t v_res_662_; lean_object* v_r_663_; 
v_res_662_ = l_Lean_Level_hash(v_u_661_);
lean_dec(v_u_661_);
v_r_663_ = lean_box_uint64(v_res_662_);
return v_r_663_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_depth(lean_object* v_u_666_){
_start:
{
uint64_t v___x_667_; uint32_t v___x_668_; lean_object* v___x_669_; 
v___x_667_ = l_Lean_Level_data___override(v_u_666_);
v___x_668_ = l_Lean_Level_Data_depth(v___x_667_);
v___x_669_ = lean_uint32_to_nat(v___x_668_);
return v___x_669_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_depth___boxed(lean_object* v_u_670_){
_start:
{
lean_object* v_res_671_; 
v_res_671_ = l_Lean_Level_depth(v_u_670_);
lean_dec(v_u_670_);
return v_res_671_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_hasMVar(lean_object* v_u_672_){
_start:
{
uint64_t v___x_673_; uint8_t v___x_674_; 
v___x_673_ = l_Lean_Level_data___override(v_u_672_);
v___x_674_ = l_Lean_Level_Data_hasMVar(v___x_673_);
return v___x_674_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_hasMVar___boxed(lean_object* v_u_675_){
_start:
{
uint8_t v_res_676_; lean_object* v_r_677_; 
v_res_676_ = l_Lean_Level_hasMVar(v_u_675_);
lean_dec(v_u_675_);
v_r_677_ = lean_box(v_res_676_);
return v_r_677_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_hasParam(lean_object* v_u_678_){
_start:
{
uint64_t v___x_679_; uint8_t v___x_680_; 
v___x_679_ = l_Lean_Level_data___override(v_u_678_);
v___x_680_ = l_Lean_Level_Data_hasParam(v___x_679_);
return v___x_680_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_hasParam___boxed(lean_object* v_u_681_){
_start:
{
uint8_t v_res_682_; lean_object* v_r_683_; 
v_res_682_ = l_Lean_Level_hasParam(v_u_681_);
lean_dec(v_u_681_);
v_r_683_ = lean_box(v_res_682_);
return v_r_683_;
}
}
LEAN_EXPORT uint32_t lean_level_hash(lean_object* v_u_684_){
_start:
{
uint64_t v___x_685_; uint32_t v___x_686_; 
v___x_685_ = l_Lean_Level_hash(v_u_684_);
lean_dec(v_u_684_);
v___x_686_ = lean_uint64_to_uint32(v___x_685_);
return v___x_686_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_hashEx___boxed(lean_object* v_u_687_){
_start:
{
uint32_t v_res_688_; lean_object* v_r_689_; 
v_res_688_ = lean_level_hash(v_u_687_);
v_r_689_ = lean_box_uint32(v_res_688_);
return v_r_689_;
}
}
LEAN_EXPORT uint8_t lean_level_has_mvar(lean_object* v_u_690_){
_start:
{
uint8_t v___x_691_; 
v___x_691_ = l_Lean_Level_hasMVar(v_u_690_);
lean_dec(v_u_690_);
return v___x_691_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_hasMVarEx___boxed(lean_object* v_u_692_){
_start:
{
uint8_t v_res_693_; lean_object* v_r_694_; 
v_res_693_ = lean_level_has_mvar(v_u_692_);
v_r_694_ = lean_box(v_res_693_);
return v_r_694_;
}
}
LEAN_EXPORT uint8_t lean_level_has_param(lean_object* v_u_695_){
_start:
{
uint8_t v___x_696_; 
v___x_696_ = l_Lean_Level_hasParam(v_u_695_);
lean_dec(v_u_695_);
return v___x_696_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_hasParamEx___boxed(lean_object* v_u_697_){
_start:
{
uint8_t v_res_698_; lean_object* v_r_699_; 
v_res_698_ = lean_level_has_param(v_u_697_);
v_r_699_ = lean_box(v_res_698_);
return v_r_699_;
}
}
LEAN_EXPORT uint32_t lean_level_depth(lean_object* v_u_700_){
_start:
{
uint64_t v___x_701_; uint32_t v___x_702_; 
v___x_701_ = l_Lean_Level_data___override(v_u_700_);
lean_dec(v_u_700_);
v___x_702_ = l_Lean_Level_Data_depth(v___x_701_);
return v___x_702_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_depthEx___boxed(lean_object* v_u_703_){
_start:
{
uint32_t v_res_704_; lean_object* v_r_705_; 
v_res_704_ = lean_level_depth(v_u_703_);
v_r_705_ = lean_box_uint32(v_res_704_);
return v_r_705_;
}
}
static lean_object* _init_l_Lean_levelZero(void){
_start:
{
lean_object* v___x_706_; 
v___x_706_ = lean_box(0);
return v___x_706_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLevelMVar(lean_object* v_mvarId_707_){
_start:
{
lean_object* v___x_708_; 
v___x_708_ = l_Lean_Level_mvar___override(v_mvarId_707_);
return v___x_708_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLevelParam(lean_object* v_name_709_){
_start:
{
lean_object* v___x_710_; 
v___x_710_ = l_Lean_Level_param___override(v_name_709_);
return v___x_710_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLevelSucc(lean_object* v_u_711_){
_start:
{
lean_object* v___x_712_; 
v___x_712_ = l_Lean_Level_succ___override(v_u_711_);
return v___x_712_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLevelMax(lean_object* v_u_713_, lean_object* v_v_714_){
_start:
{
lean_object* v___x_715_; 
v___x_715_ = l_Lean_Level_max___override(v_u_713_, v_v_714_);
return v___x_715_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLevelIMax(lean_object* v_u_716_, lean_object* v_v_717_){
_start:
{
lean_object* v___x_718_; 
v___x_718_ = l_Lean_Level_imax___override(v_u_716_, v_v_717_);
return v___x_718_;
}
}
static lean_object* _init_l_Lean_Level_one___closed__0(void){
_start:
{
lean_object* v___x_719_; lean_object* v___x_720_; 
v___x_719_ = lean_box(0);
v___x_720_ = l_Lean_Level_succ___override(v___x_719_);
return v___x_720_;
}
}
static lean_object* _init_l_Lean_Level_one(void){
_start:
{
lean_object* v___x_721_; 
v___x_721_ = lean_obj_once(&l_Lean_Level_one___closed__0, &l_Lean_Level_one___closed__0_once, _init_l_Lean_Level_one___closed__0);
return v___x_721_;
}
}
static lean_object* _init_l_Lean_levelOne(void){
_start:
{
lean_object* v___x_722_; 
v___x_722_ = lean_obj_once(&l_Lean_Level_one___closed__0, &l_Lean_Level_one___closed__0_once, _init_l_Lean_Level_one___closed__0);
return v___x_722_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLevelZeroEx___redArg(){
_start:
{
lean_object* v___x_724_; 
v___x_724_ = lean_box(0);
return v___x_724_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLevelZeroEx___redArg___boxed(lean_object* v___dummy_725_){
_start:
{
lean_object* v_res_726_; 
v_res_726_ = l_Lean_mkLevelZeroEx___redArg();
return v_res_726_;
}
}
LEAN_EXPORT lean_object* lean_level_mk_zero(lean_object* v_x_727_){
_start:
{
lean_object* v___x_728_; 
v___x_728_ = lean_box(0);
return v___x_728_;
}
}
LEAN_EXPORT lean_object* lean_level_mk_succ(lean_object* v_u_729_){
_start:
{
lean_object* v___x_730_; 
v___x_730_ = l_Lean_Level_succ___override(v_u_729_);
return v___x_730_;
}
}
LEAN_EXPORT lean_object* lean_level_mk_param(lean_object* v_name_731_){
_start:
{
lean_object* v___x_732_; 
v___x_732_ = l_Lean_Level_param___override(v_name_731_);
return v___x_732_;
}
}
LEAN_EXPORT lean_object* lean_level_mk_max(lean_object* v_u_733_, lean_object* v_v_734_){
_start:
{
lean_object* v___x_735_; 
v___x_735_ = l_Lean_Level_max___override(v_u_733_, v_v_734_);
return v___x_735_;
}
}
LEAN_EXPORT lean_object* lean_level_mk_imax(lean_object* v_u_736_, lean_object* v_v_737_){
_start:
{
lean_object* v___x_738_; 
v___x_738_ = l_Lean_Level_imax___override(v_u_736_, v_v_737_);
return v___x_738_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_isZero(lean_object* v_x_739_){
_start:
{
if (lean_obj_tag(v_x_739_) == 0)
{
uint8_t v___x_740_; 
v___x_740_ = 1;
return v___x_740_;
}
else
{
uint8_t v___x_741_; 
v___x_741_ = 0;
return v___x_741_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_isZero___boxed(lean_object* v_x_742_){
_start:
{
uint8_t v_res_743_; lean_object* v_r_744_; 
v_res_743_ = l_Lean_Level_isZero(v_x_742_);
lean_dec(v_x_742_);
v_r_744_ = lean_box(v_res_743_);
return v_r_744_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_isSucc(lean_object* v_x_745_){
_start:
{
if (lean_obj_tag(v_x_745_) == 1)
{
uint8_t v___x_746_; 
v___x_746_ = 1;
return v___x_746_;
}
else
{
uint8_t v___x_747_; 
v___x_747_ = 0;
return v___x_747_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_isSucc___boxed(lean_object* v_x_748_){
_start:
{
uint8_t v_res_749_; lean_object* v_r_750_; 
v_res_749_ = l_Lean_Level_isSucc(v_x_748_);
lean_dec(v_x_748_);
v_r_750_ = lean_box(v_res_749_);
return v_r_750_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_isMax(lean_object* v_x_751_){
_start:
{
if (lean_obj_tag(v_x_751_) == 2)
{
uint8_t v___x_752_; 
v___x_752_ = 1;
return v___x_752_;
}
else
{
uint8_t v___x_753_; 
v___x_753_ = 0;
return v___x_753_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_isMax___boxed(lean_object* v_x_754_){
_start:
{
uint8_t v_res_755_; lean_object* v_r_756_; 
v_res_755_ = l_Lean_Level_isMax(v_x_754_);
lean_dec(v_x_754_);
v_r_756_ = lean_box(v_res_755_);
return v_r_756_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_isIMax(lean_object* v_x_757_){
_start:
{
if (lean_obj_tag(v_x_757_) == 3)
{
uint8_t v___x_758_; 
v___x_758_ = 1;
return v___x_758_;
}
else
{
uint8_t v___x_759_; 
v___x_759_ = 0;
return v___x_759_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_isIMax___boxed(lean_object* v_x_760_){
_start:
{
uint8_t v_res_761_; lean_object* v_r_762_; 
v_res_761_ = l_Lean_Level_isIMax(v_x_760_);
lean_dec(v_x_760_);
v_r_762_ = lean_box(v_res_761_);
return v_r_762_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_isMaxIMax(lean_object* v_x_763_){
_start:
{
switch(lean_obj_tag(v_x_763_))
{
case 2:
{
uint8_t v___x_764_; 
v___x_764_ = 1;
return v___x_764_;
}
case 3:
{
uint8_t v___x_765_; 
v___x_765_ = 1;
return v___x_765_;
}
default: 
{
uint8_t v___x_766_; 
v___x_766_ = 0;
return v___x_766_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_isMaxIMax___boxed(lean_object* v_x_767_){
_start:
{
uint8_t v_res_768_; lean_object* v_r_769_; 
v_res_768_ = l_Lean_Level_isMaxIMax(v_x_767_);
lean_dec(v_x_767_);
v_r_769_ = lean_box(v_res_768_);
return v_r_769_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_isParam(lean_object* v_x_770_){
_start:
{
if (lean_obj_tag(v_x_770_) == 4)
{
uint8_t v___x_771_; 
v___x_771_ = 1;
return v___x_771_;
}
else
{
uint8_t v___x_772_; 
v___x_772_ = 0;
return v___x_772_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_isParam___boxed(lean_object* v_x_773_){
_start:
{
uint8_t v_res_774_; lean_object* v_r_775_; 
v_res_774_ = l_Lean_Level_isParam(v_x_773_);
lean_dec(v_x_773_);
v_r_775_ = lean_box(v_res_774_);
return v_r_775_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_isMVar(lean_object* v_x_776_){
_start:
{
if (lean_obj_tag(v_x_776_) == 5)
{
uint8_t v___x_777_; 
v___x_777_ = 1;
return v___x_777_;
}
else
{
uint8_t v___x_778_; 
v___x_778_ = 0;
return v___x_778_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_isMVar___boxed(lean_object* v_x_779_){
_start:
{
uint8_t v_res_780_; lean_object* v_r_781_; 
v_res_780_ = l_Lean_Level_isMVar(v_x_779_);
lean_dec(v_x_779_);
v_r_781_ = lean_box(v_res_780_);
return v_r_781_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Level_mvarId_x21_spec__0(lean_object* v_msg_782_){
_start:
{
lean_object* v___x_783_; lean_object* v___x_784_; 
v___x_783_ = lean_box(0);
v___x_784_ = lean_panic_fn_borrowed(v___x_783_, v_msg_782_);
return v___x_784_;
}
}
static lean_object* _init_l_Lean_Level_mvarId_x21___closed__3(void){
_start:
{
lean_object* v___x_788_; lean_object* v___x_789_; lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___x_793_; 
v___x_788_ = ((lean_object*)(l_Lean_Level_mvarId_x21___closed__2));
v___x_789_ = lean_unsigned_to_nat(19u);
v___x_790_ = lean_unsigned_to_nat(195u);
v___x_791_ = ((lean_object*)(l_Lean_Level_mvarId_x21___closed__1));
v___x_792_ = ((lean_object*)(l_Lean_Level_mvarId_x21___closed__0));
v___x_793_ = l_mkPanicMessageWithDecl(v___x_792_, v___x_791_, v___x_790_, v___x_789_, v___x_788_);
return v___x_793_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_mvarId_x21(lean_object* v_x_794_){
_start:
{
if (lean_obj_tag(v_x_794_) == 5)
{
lean_object* v_a_795_; 
v_a_795_ = lean_ctor_get(v_x_794_, 0);
lean_inc(v_a_795_);
return v_a_795_;
}
else
{
lean_object* v___x_796_; lean_object* v___x_797_; 
v___x_796_ = lean_obj_once(&l_Lean_Level_mvarId_x21___closed__3, &l_Lean_Level_mvarId_x21___closed__3_once, _init_l_Lean_Level_mvarId_x21___closed__3);
v___x_797_ = l_panic___at___00Lean_Level_mvarId_x21_spec__0(v___x_796_);
return v___x_797_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_mvarId_x21___boxed(lean_object* v_x_798_){
_start:
{
lean_object* v_res_799_; 
v_res_799_ = l_Lean_Level_mvarId_x21(v_x_798_);
lean_dec(v_x_798_);
return v_res_799_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_isNeverZero(lean_object* v_x_800_){
_start:
{
switch(lean_obj_tag(v_x_800_))
{
case 1:
{
uint8_t v___x_801_; 
v___x_801_ = 1;
return v___x_801_;
}
case 2:
{
lean_object* v_a_802_; lean_object* v_a_803_; uint8_t v___x_804_; 
v_a_802_ = lean_ctor_get(v_x_800_, 0);
v_a_803_ = lean_ctor_get(v_x_800_, 1);
v___x_804_ = l_Lean_Level_isNeverZero(v_a_802_);
if (v___x_804_ == 0)
{
v_x_800_ = v_a_803_;
goto _start;
}
else
{
return v___x_804_;
}
}
case 3:
{
lean_object* v_a_806_; 
v_a_806_ = lean_ctor_get(v_x_800_, 1);
v_x_800_ = v_a_806_;
goto _start;
}
default: 
{
uint8_t v___x_808_; 
v___x_808_ = 0;
return v___x_808_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_isNeverZero___boxed(lean_object* v_x_809_){
_start:
{
uint8_t v_res_810_; lean_object* v_r_811_; 
v_res_810_ = l_Lean_Level_isNeverZero(v_x_809_);
lean_dec(v_x_809_);
v_r_811_ = lean_box(v_res_810_);
return v_r_811_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_isAlwaysZero(lean_object* v_x_812_){
_start:
{
switch(lean_obj_tag(v_x_812_))
{
case 0:
{
uint8_t v___x_813_; 
v___x_813_ = 1;
return v___x_813_;
}
case 2:
{
lean_object* v_a_814_; lean_object* v_a_815_; uint8_t v___x_816_; 
v_a_814_ = lean_ctor_get(v_x_812_, 0);
v_a_815_ = lean_ctor_get(v_x_812_, 1);
v___x_816_ = l_Lean_Level_isAlwaysZero(v_a_814_);
if (v___x_816_ == 0)
{
return v___x_816_;
}
else
{
v_x_812_ = v_a_815_;
goto _start;
}
}
case 3:
{
lean_object* v_a_818_; 
v_a_818_ = lean_ctor_get(v_x_812_, 1);
v_x_812_ = v_a_818_;
goto _start;
}
default: 
{
uint8_t v___x_820_; 
v___x_820_ = 0;
return v___x_820_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_isAlwaysZero___boxed(lean_object* v_x_821_){
_start:
{
uint8_t v_res_822_; lean_object* v_r_823_; 
v_res_822_ = l_Lean_Level_isAlwaysZero(v_x_821_);
lean_dec(v_x_821_);
v_r_823_ = lean_box(v_res_822_);
return v_r_823_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_ofNat(lean_object* v_x_824_){
_start:
{
lean_object* v_zero_825_; uint8_t v_isZero_826_; 
v_zero_825_ = lean_unsigned_to_nat(0u);
v_isZero_826_ = lean_nat_dec_eq(v_x_824_, v_zero_825_);
if (v_isZero_826_ == 1)
{
lean_object* v___x_827_; 
v___x_827_ = lean_box(0);
return v___x_827_;
}
else
{
lean_object* v_one_828_; lean_object* v_n_829_; lean_object* v___x_830_; lean_object* v___x_831_; 
v_one_828_ = lean_unsigned_to_nat(1u);
v_n_829_ = lean_nat_sub(v_x_824_, v_one_828_);
v___x_830_ = l_Lean_Level_ofNat(v_n_829_);
lean_dec(v_n_829_);
v___x_831_ = l_Lean_Level_succ___override(v___x_830_);
return v___x_831_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_ofNat___boxed(lean_object* v_x_832_){
_start:
{
lean_object* v_res_833_; 
v_res_833_ = l_Lean_Level_ofNat(v_x_832_);
lean_dec(v_x_832_);
return v_res_833_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_instOfNat(lean_object* v_n_834_){
_start:
{
lean_object* v___x_835_; 
v___x_835_ = l_Lean_Level_ofNat(v_n_834_);
return v___x_835_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_instOfNat___boxed(lean_object* v_n_836_){
_start:
{
lean_object* v_res_837_; 
v_res_837_ = l_Lean_Level_instOfNat(v_n_836_);
lean_dec(v_n_836_);
return v_res_837_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_addOffsetAux(lean_object* v_x_838_, lean_object* v_x_839_){
_start:
{
lean_object* v_zero_840_; uint8_t v_isZero_841_; 
v_zero_840_ = lean_unsigned_to_nat(0u);
v_isZero_841_ = lean_nat_dec_eq(v_x_838_, v_zero_840_);
if (v_isZero_841_ == 1)
{
lean_dec(v_x_838_);
return v_x_839_;
}
else
{
lean_object* v_one_842_; lean_object* v_n_843_; lean_object* v___x_844_; 
v_one_842_ = lean_unsigned_to_nat(1u);
v_n_843_ = lean_nat_sub(v_x_838_, v_one_842_);
lean_dec(v_x_838_);
v___x_844_ = l_Lean_Level_succ___override(v_x_839_);
v_x_838_ = v_n_843_;
v_x_839_ = v___x_844_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_addOffset(lean_object* v_u_846_, lean_object* v_n_847_){
_start:
{
lean_object* v___x_848_; 
v___x_848_ = l_Lean_Level_addOffsetAux(v_n_847_, v_u_846_);
return v___x_848_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_isExplicit(lean_object* v_x_849_){
_start:
{
switch(lean_obj_tag(v_x_849_))
{
case 0:
{
uint8_t v___x_850_; 
v___x_850_ = 1;
return v___x_850_;
}
case 1:
{
lean_object* v_a_851_; uint8_t v___x_852_; 
v_a_851_ = lean_ctor_get(v_x_849_, 0);
v___x_852_ = l_Lean_Level_hasMVar(v_a_851_);
if (v___x_852_ == 0)
{
uint8_t v___x_853_; 
v___x_853_ = l_Lean_Level_hasParam(v_a_851_);
if (v___x_853_ == 0)
{
v_x_849_ = v_a_851_;
goto _start;
}
else
{
return v___x_852_;
}
}
else
{
uint8_t v___x_855_; 
v___x_855_ = 0;
return v___x_855_;
}
}
default: 
{
uint8_t v___x_856_; 
v___x_856_ = 0;
return v___x_856_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_isExplicit___boxed(lean_object* v_x_857_){
_start:
{
uint8_t v_res_858_; lean_object* v_r_859_; 
v_res_858_ = l_Lean_Level_isExplicit(v_x_857_);
lean_dec(v_x_857_);
v_r_859_ = lean_box(v_res_858_);
return v_r_859_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_getOffsetAux(lean_object* v_x_860_, lean_object* v_x_861_){
_start:
{
if (lean_obj_tag(v_x_860_) == 1)
{
lean_object* v_a_862_; lean_object* v___x_863_; lean_object* v___x_864_; 
v_a_862_ = lean_ctor_get(v_x_860_, 0);
v___x_863_ = lean_unsigned_to_nat(1u);
v___x_864_ = lean_nat_add(v_x_861_, v___x_863_);
lean_dec(v_x_861_);
v_x_860_ = v_a_862_;
v_x_861_ = v___x_864_;
goto _start;
}
else
{
return v_x_861_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_getOffsetAux___boxed(lean_object* v_x_866_, lean_object* v_x_867_){
_start:
{
lean_object* v_res_868_; 
v_res_868_ = l_Lean_Level_getOffsetAux(v_x_866_, v_x_867_);
lean_dec(v_x_866_);
return v_res_868_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_getOffset(lean_object* v_lvl_869_){
_start:
{
lean_object* v___x_870_; lean_object* v___x_871_; 
v___x_870_ = lean_unsigned_to_nat(0u);
v___x_871_ = l_Lean_Level_getOffsetAux(v_lvl_869_, v___x_870_);
return v___x_871_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_getOffset___boxed(lean_object* v_lvl_872_){
_start:
{
lean_object* v_res_873_; 
v_res_873_ = l_Lean_Level_getOffset(v_lvl_872_);
lean_dec(v_lvl_872_);
return v_res_873_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_getLevelOffset(lean_object* v_x_874_){
_start:
{
if (lean_obj_tag(v_x_874_) == 1)
{
lean_object* v_a_875_; 
v_a_875_ = lean_ctor_get(v_x_874_, 0);
v_x_874_ = v_a_875_;
goto _start;
}
else
{
lean_inc(v_x_874_);
return v_x_874_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_getLevelOffset___boxed(lean_object* v_x_877_){
_start:
{
lean_object* v_res_878_; 
v_res_878_ = l_Lean_Level_getLevelOffset(v_x_877_);
lean_dec(v_x_877_);
return v_res_878_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_toNat(lean_object* v_lvl_879_){
_start:
{
lean_object* v___x_880_; 
v___x_880_ = l_Lean_Level_getLevelOffset(v_lvl_879_);
if (lean_obj_tag(v___x_880_) == 0)
{
lean_object* v___x_881_; lean_object* v___x_882_; 
v___x_881_ = l_Lean_Level_getOffset(v_lvl_879_);
v___x_882_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_882_, 0, v___x_881_);
return v___x_882_;
}
else
{
lean_object* v___x_883_; 
lean_dec(v___x_880_);
v___x_883_ = lean_box(0);
return v___x_883_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_toNat___boxed(lean_object* v_lvl_884_){
_start:
{
lean_object* v_res_885_; 
v_res_885_ = l_Lean_Level_toNat(v_lvl_884_);
lean_dec(v_lvl_884_);
return v_res_885_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_beq___boxed(lean_object* v_a_888_, lean_object* v_b_889_){
_start:
{
uint8_t v_res_890_; lean_object* v_r_891_; 
v_res_890_ = lean_level_eq(v_a_888_, v_b_889_);
lean_dec(v_b_889_);
lean_dec(v_a_888_);
v_r_891_ = lean_box(v_res_890_);
return v_r_891_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_occurs(lean_object* v_x_894_, lean_object* v_x_895_){
_start:
{
switch(lean_obj_tag(v_x_895_))
{
case 1:
{
lean_object* v_a_896_; uint8_t v___x_897_; 
v_a_896_ = lean_ctor_get(v_x_895_, 0);
v___x_897_ = lean_level_eq(v_x_894_, v_x_895_);
if (v___x_897_ == 0)
{
v_x_895_ = v_a_896_;
goto _start;
}
else
{
return v___x_897_;
}
}
case 2:
{
lean_object* v_a_899_; lean_object* v_a_900_; uint8_t v___x_901_; 
v_a_899_ = lean_ctor_get(v_x_895_, 0);
v_a_900_ = lean_ctor_get(v_x_895_, 1);
v___x_901_ = lean_level_eq(v_x_894_, v_x_895_);
if (v___x_901_ == 0)
{
uint8_t v___x_902_; 
v___x_902_ = l_Lean_Level_occurs(v_x_894_, v_a_899_);
if (v___x_902_ == 0)
{
v_x_895_ = v_a_900_;
goto _start;
}
else
{
return v___x_902_;
}
}
else
{
return v___x_901_;
}
}
case 3:
{
lean_object* v_a_904_; lean_object* v_a_905_; uint8_t v___x_906_; 
v_a_904_ = lean_ctor_get(v_x_895_, 0);
v_a_905_ = lean_ctor_get(v_x_895_, 1);
v___x_906_ = lean_level_eq(v_x_894_, v_x_895_);
if (v___x_906_ == 0)
{
uint8_t v___x_907_; 
v___x_907_ = l_Lean_Level_occurs(v_x_894_, v_a_904_);
if (v___x_907_ == 0)
{
v_x_895_ = v_a_905_;
goto _start;
}
else
{
return v___x_907_;
}
}
else
{
return v___x_906_;
}
}
default: 
{
uint8_t v___x_909_; 
v___x_909_ = lean_level_eq(v_x_894_, v_x_895_);
return v___x_909_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_occurs___boxed(lean_object* v_x_910_, lean_object* v_x_911_){
_start:
{
uint8_t v_res_912_; lean_object* v_r_913_; 
v_res_912_ = l_Lean_Level_occurs(v_x_910_, v_x_911_);
lean_dec(v_x_911_);
lean_dec(v_x_910_);
v_r_913_ = lean_box(v_res_912_);
return v_r_913_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_ctorToNat(lean_object* v_x_914_){
_start:
{
switch(lean_obj_tag(v_x_914_))
{
case 0:
{
lean_object* v___x_915_; 
v___x_915_ = lean_unsigned_to_nat(0u);
return v___x_915_;
}
case 1:
{
lean_object* v___x_916_; 
v___x_916_ = lean_unsigned_to_nat(3u);
return v___x_916_;
}
case 2:
{
lean_object* v___x_917_; 
v___x_917_ = lean_unsigned_to_nat(4u);
return v___x_917_;
}
case 3:
{
lean_object* v___x_918_; 
v___x_918_ = lean_unsigned_to_nat(5u);
return v___x_918_;
}
case 4:
{
lean_object* v___x_919_; 
v___x_919_ = lean_unsigned_to_nat(1u);
return v___x_919_;
}
case 5:
{
lean_object* v___x_920_; 
v___x_920_ = lean_unsigned_to_nat(2u);
return v___x_920_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_ctorToNat___boxed(lean_object* v_x_921_){
_start:
{
lean_object* v_res_922_; 
v_res_922_ = l_Lean_Level_ctorToNat(v_x_921_);
lean_dec(v_x_921_);
return v_res_922_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_normLtAux(lean_object* v_x_923_, lean_object* v_x_924_, lean_object* v_x_925_, lean_object* v_x_926_){
_start:
{
lean_object* v_l_u2081_928_; lean_object* v_k_u2081_929_; lean_object* v_l_u2082_930_; lean_object* v_k_u2082_931_; lean_object* v_l_u2081_936_; lean_object* v_k_u2081_937_; lean_object* v_l_u2082_938_; lean_object* v_k_u2082_939_; 
switch(lean_obj_tag(v_x_923_))
{
case 1:
{
lean_object* v_a_945_; lean_object* v___x_946_; lean_object* v___x_947_; 
v_a_945_ = lean_ctor_get(v_x_923_, 0);
v___x_946_ = lean_unsigned_to_nat(1u);
v___x_947_ = lean_nat_add(v_x_924_, v___x_946_);
lean_dec(v_x_924_);
v_x_923_ = v_a_945_;
v_x_924_ = v___x_947_;
goto _start;
}
case 2:
{
switch(lean_obj_tag(v_x_925_))
{
case 1:
{
lean_object* v_a_949_; 
v_a_949_ = lean_ctor_get(v_x_925_, 0);
v_l_u2081_928_ = v_x_923_;
v_k_u2081_929_ = v_x_924_;
v_l_u2082_930_ = v_a_949_;
v_k_u2082_931_ = v_x_926_;
goto v___jp_927_;
}
case 2:
{
lean_object* v_a_950_; lean_object* v_a_951_; lean_object* v_a_952_; lean_object* v_a_953_; uint8_t v___x_954_; 
v_a_950_ = lean_ctor_get(v_x_923_, 0);
v_a_951_ = lean_ctor_get(v_x_923_, 1);
v_a_952_ = lean_ctor_get(v_x_925_, 0);
v_a_953_ = lean_ctor_get(v_x_925_, 1);
v___x_954_ = lean_level_eq(v_x_923_, v_x_925_);
if (v___x_954_ == 0)
{
uint8_t v___x_955_; 
lean_dec(v_x_926_);
lean_dec(v_x_924_);
v___x_955_ = lean_level_eq(v_a_950_, v_a_952_);
if (v___x_955_ == 0)
{
lean_object* v___x_956_; 
v___x_956_ = lean_unsigned_to_nat(0u);
v_x_923_ = v_a_950_;
v_x_924_ = v___x_956_;
v_x_925_ = v_a_952_;
v_x_926_ = v___x_956_;
goto _start;
}
else
{
lean_object* v___x_958_; 
v___x_958_ = lean_unsigned_to_nat(0u);
v_x_923_ = v_a_951_;
v_x_924_ = v___x_958_;
v_x_925_ = v_a_953_;
v_x_926_ = v___x_958_;
goto _start;
}
}
else
{
uint8_t v___x_960_; 
v___x_960_ = lean_nat_dec_lt(v_x_924_, v_x_926_);
lean_dec(v_x_926_);
lean_dec(v_x_924_);
return v___x_960_;
}
}
default: 
{
v_l_u2081_936_ = v_x_923_;
v_k_u2081_937_ = v_x_924_;
v_l_u2082_938_ = v_x_925_;
v_k_u2082_939_ = v_x_926_;
goto v___jp_935_;
}
}
}
case 3:
{
switch(lean_obj_tag(v_x_925_))
{
case 1:
{
lean_object* v_a_961_; 
v_a_961_ = lean_ctor_get(v_x_925_, 0);
v_l_u2081_928_ = v_x_923_;
v_k_u2081_929_ = v_x_924_;
v_l_u2082_930_ = v_a_961_;
v_k_u2082_931_ = v_x_926_;
goto v___jp_927_;
}
case 3:
{
lean_object* v_a_962_; lean_object* v_a_963_; lean_object* v_a_964_; lean_object* v_a_965_; uint8_t v___x_966_; 
v_a_962_ = lean_ctor_get(v_x_923_, 0);
v_a_963_ = lean_ctor_get(v_x_923_, 1);
v_a_964_ = lean_ctor_get(v_x_925_, 0);
v_a_965_ = lean_ctor_get(v_x_925_, 1);
v___x_966_ = lean_level_eq(v_x_923_, v_x_925_);
if (v___x_966_ == 0)
{
uint8_t v___x_967_; 
lean_dec(v_x_926_);
lean_dec(v_x_924_);
v___x_967_ = lean_level_eq(v_a_962_, v_a_964_);
if (v___x_967_ == 0)
{
lean_object* v___x_968_; 
v___x_968_ = lean_unsigned_to_nat(0u);
v_x_923_ = v_a_962_;
v_x_924_ = v___x_968_;
v_x_925_ = v_a_964_;
v_x_926_ = v___x_968_;
goto _start;
}
else
{
lean_object* v___x_970_; 
v___x_970_ = lean_unsigned_to_nat(0u);
v_x_923_ = v_a_963_;
v_x_924_ = v___x_970_;
v_x_925_ = v_a_965_;
v_x_926_ = v___x_970_;
goto _start;
}
}
else
{
uint8_t v___x_972_; 
v___x_972_ = lean_nat_dec_lt(v_x_924_, v_x_926_);
lean_dec(v_x_926_);
lean_dec(v_x_924_);
return v___x_972_;
}
}
default: 
{
v_l_u2081_936_ = v_x_923_;
v_k_u2081_937_ = v_x_924_;
v_l_u2082_938_ = v_x_925_;
v_k_u2082_939_ = v_x_926_;
goto v___jp_935_;
}
}
}
case 4:
{
switch(lean_obj_tag(v_x_925_))
{
case 1:
{
lean_object* v_a_973_; 
v_a_973_ = lean_ctor_get(v_x_925_, 0);
v_l_u2081_928_ = v_x_923_;
v_k_u2081_929_ = v_x_924_;
v_l_u2082_930_ = v_a_973_;
v_k_u2082_931_ = v_x_926_;
goto v___jp_927_;
}
case 4:
{
lean_object* v_a_974_; lean_object* v_a_975_; uint8_t v___x_976_; 
v_a_974_ = lean_ctor_get(v_x_923_, 0);
v_a_975_ = lean_ctor_get(v_x_925_, 0);
v___x_976_ = lean_name_eq(v_a_974_, v_a_975_);
if (v___x_976_ == 0)
{
uint8_t v___x_977_; 
lean_dec(v_x_926_);
lean_dec(v_x_924_);
v___x_977_ = l_Lean_Name_lt(v_a_974_, v_a_975_);
return v___x_977_;
}
else
{
uint8_t v___x_978_; 
v___x_978_ = lean_nat_dec_lt(v_x_924_, v_x_926_);
lean_dec(v_x_926_);
lean_dec(v_x_924_);
return v___x_978_;
}
}
default: 
{
v_l_u2081_936_ = v_x_923_;
v_k_u2081_937_ = v_x_924_;
v_l_u2082_938_ = v_x_925_;
v_k_u2082_939_ = v_x_926_;
goto v___jp_935_;
}
}
}
case 5:
{
switch(lean_obj_tag(v_x_925_))
{
case 1:
{
lean_object* v_a_979_; 
v_a_979_ = lean_ctor_get(v_x_925_, 0);
v_l_u2081_928_ = v_x_923_;
v_k_u2081_929_ = v_x_924_;
v_l_u2082_930_ = v_a_979_;
v_k_u2082_931_ = v_x_926_;
goto v___jp_927_;
}
case 5:
{
lean_object* v_a_980_; lean_object* v_a_981_; uint8_t v___x_982_; 
v_a_980_ = lean_ctor_get(v_x_923_, 0);
v_a_981_ = lean_ctor_get(v_x_925_, 0);
v___x_982_ = lean_name_eq(v_a_980_, v_a_981_);
if (v___x_982_ == 0)
{
uint8_t v___x_983_; 
lean_dec(v_x_926_);
lean_dec(v_x_924_);
v___x_983_ = l_Lean_Name_lt(v_a_980_, v_a_981_);
return v___x_983_;
}
else
{
uint8_t v___x_984_; 
v___x_984_ = lean_nat_dec_lt(v_x_924_, v_x_926_);
lean_dec(v_x_926_);
lean_dec(v_x_924_);
return v___x_984_;
}
}
default: 
{
v_l_u2081_936_ = v_x_923_;
v_k_u2081_937_ = v_x_924_;
v_l_u2082_938_ = v_x_925_;
v_k_u2082_939_ = v_x_926_;
goto v___jp_935_;
}
}
}
default: 
{
if (lean_obj_tag(v_x_925_) == 1)
{
lean_object* v_a_985_; 
v_a_985_ = lean_ctor_get(v_x_925_, 0);
v_l_u2081_928_ = v_x_923_;
v_k_u2081_929_ = v_x_924_;
v_l_u2082_930_ = v_a_985_;
v_k_u2082_931_ = v_x_926_;
goto v___jp_927_;
}
else
{
v_l_u2081_936_ = v_x_923_;
v_k_u2081_937_ = v_x_924_;
v_l_u2082_938_ = v_x_925_;
v_k_u2082_939_ = v_x_926_;
goto v___jp_935_;
}
}
}
v___jp_927_:
{
lean_object* v___x_932_; lean_object* v___x_933_; 
v___x_932_ = lean_unsigned_to_nat(1u);
v___x_933_ = lean_nat_add(v_k_u2082_931_, v___x_932_);
lean_dec(v_k_u2082_931_);
v_x_923_ = v_l_u2081_928_;
v_x_924_ = v_k_u2081_929_;
v_x_925_ = v_l_u2082_930_;
v_x_926_ = v___x_933_;
goto _start;
}
v___jp_935_:
{
uint8_t v___x_940_; 
v___x_940_ = lean_level_eq(v_l_u2081_936_, v_l_u2082_938_);
if (v___x_940_ == 0)
{
lean_object* v___x_941_; lean_object* v___x_942_; uint8_t v___x_943_; 
lean_dec(v_k_u2082_939_);
lean_dec(v_k_u2081_937_);
v___x_941_ = l_Lean_Level_ctorToNat(v_l_u2081_936_);
v___x_942_ = l_Lean_Level_ctorToNat(v_l_u2082_938_);
v___x_943_ = lean_nat_dec_lt(v___x_941_, v___x_942_);
lean_dec(v___x_942_);
lean_dec(v___x_941_);
return v___x_943_;
}
else
{
uint8_t v___x_944_; 
v___x_944_ = lean_nat_dec_lt(v_k_u2081_937_, v_k_u2082_939_);
lean_dec(v_k_u2082_939_);
lean_dec(v_k_u2081_937_);
return v___x_944_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_normLtAux___boxed(lean_object* v_x_986_, lean_object* v_x_987_, lean_object* v_x_988_, lean_object* v_x_989_){
_start:
{
uint8_t v_res_990_; lean_object* v_r_991_; 
v_res_990_ = l_Lean_Level_normLtAux(v_x_986_, v_x_987_, v_x_988_, v_x_989_);
lean_dec(v_x_988_);
lean_dec(v_x_986_);
v_r_991_ = lean_box(v_res_990_);
return v_r_991_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_normLt(lean_object* v_l_u2081_992_, lean_object* v_l_u2082_993_){
_start:
{
lean_object* v___x_994_; uint8_t v___x_995_; 
v___x_994_ = lean_unsigned_to_nat(0u);
v___x_995_ = l_Lean_Level_normLtAux(v_l_u2081_992_, v___x_994_, v_l_u2082_993_, v___x_994_);
return v___x_995_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_normLt___boxed(lean_object* v_l_u2081_996_, lean_object* v_l_u2082_997_){
_start:
{
uint8_t v_res_998_; lean_object* v_r_999_; 
v_res_998_ = l_Lean_Level_normLt(v_l_u2081_996_, v_l_u2082_997_);
lean_dec(v_l_u2082_997_);
lean_dec(v_l_u2081_996_);
v_r_999_ = lean_box(v_res_998_);
return v_r_999_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_isAlreadyNormalizedCheap(lean_object* v_x_1000_){
_start:
{
switch(lean_obj_tag(v_x_1000_))
{
case 0:
{
uint8_t v___x_1001_; 
v___x_1001_ = 1;
return v___x_1001_;
}
case 4:
{
uint8_t v___x_1002_; 
v___x_1002_ = 1;
return v___x_1002_;
}
case 5:
{
uint8_t v___x_1003_; 
v___x_1003_ = 1;
return v___x_1003_;
}
case 1:
{
lean_object* v_a_1004_; 
v_a_1004_ = lean_ctor_get(v_x_1000_, 0);
v_x_1000_ = v_a_1004_;
goto _start;
}
default: 
{
uint8_t v___x_1006_; 
v___x_1006_ = 0;
return v___x_1006_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_isAlreadyNormalizedCheap___boxed(lean_object* v_x_1007_){
_start:
{
uint8_t v_res_1008_; lean_object* v_r_1009_; 
v_res_1008_ = l_Lean_Level_isAlreadyNormalizedCheap(v_x_1007_);
lean_dec(v_x_1007_);
v_r_1009_ = lean_box(v_res_1008_);
return v_r_1009_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_mkIMaxAux(lean_object* v_x_1010_, lean_object* v_x_1011_){
_start:
{
lean_object* v_u_u2081_1013_; lean_object* v_u_u2082_1014_; 
if (lean_obj_tag(v_x_1011_) == 0)
{
lean_dec(v_x_1010_);
return v_x_1011_;
}
else
{
switch(lean_obj_tag(v_x_1010_))
{
case 0:
{
return v_x_1011_;
}
case 1:
{
lean_object* v_a_1017_; 
v_a_1017_ = lean_ctor_get(v_x_1010_, 0);
if (lean_obj_tag(v_a_1017_) == 0)
{
lean_dec_ref_known(v_x_1010_, 1);
return v_x_1011_;
}
else
{
v_u_u2081_1013_ = v_x_1010_;
v_u_u2082_1014_ = v_x_1011_;
goto v___jp_1012_;
}
}
default: 
{
v_u_u2081_1013_ = v_x_1010_;
v_u_u2082_1014_ = v_x_1011_;
goto v___jp_1012_;
}
}
}
v___jp_1012_:
{
uint8_t v___x_1015_; 
v___x_1015_ = lean_level_eq(v_u_u2081_1013_, v_u_u2082_1014_);
if (v___x_1015_ == 0)
{
lean_object* v___x_1016_; 
v___x_1016_ = l_Lean_Level_imax___override(v_u_u2081_1013_, v_u_u2082_1014_);
return v___x_1016_;
}
else
{
lean_dec(v_u_u2082_1014_);
return v_u_u2081_1013_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_getMaxArgsAux(lean_object* v_normalize_1018_, lean_object* v_x_1019_, uint8_t v_x_1020_, lean_object* v_x_1021_){
_start:
{
if (lean_obj_tag(v_x_1019_) == 2)
{
lean_object* v_a_1022_; lean_object* v_a_1023_; lean_object* v___x_1024_; 
v_a_1022_ = lean_ctor_get(v_x_1019_, 0);
lean_inc(v_a_1022_);
v_a_1023_ = lean_ctor_get(v_x_1019_, 1);
lean_inc(v_a_1023_);
lean_dec_ref_known(v_x_1019_, 2);
lean_inc_ref(v_normalize_1018_);
v___x_1024_ = l___private_Lean_Level_0__Lean_Level_getMaxArgsAux(v_normalize_1018_, v_a_1022_, v_x_1020_, v_x_1021_);
v_x_1019_ = v_a_1023_;
v_x_1021_ = v___x_1024_;
goto _start;
}
else
{
if (v_x_1020_ == 0)
{
lean_object* v___x_1026_; uint8_t v___x_1027_; 
lean_inc_ref(v_normalize_1018_);
v___x_1026_ = lean_apply_1(v_normalize_1018_, v_x_1019_);
v___x_1027_ = 1;
v_x_1019_ = v___x_1026_;
v_x_1020_ = v___x_1027_;
goto _start;
}
else
{
lean_object* v___x_1029_; 
lean_dec_ref(v_normalize_1018_);
v___x_1029_ = lean_array_push(v_x_1021_, v_x_1019_);
return v___x_1029_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_getMaxArgsAux___boxed(lean_object* v_normalize_1030_, lean_object* v_x_1031_, lean_object* v_x_1032_, lean_object* v_x_1033_){
_start:
{
uint8_t v_x_31__boxed_1034_; lean_object* v_res_1035_; 
v_x_31__boxed_1034_ = lean_unbox(v_x_1032_);
v_res_1035_ = l___private_Lean_Level_0__Lean_Level_getMaxArgsAux(v_normalize_1030_, v_x_1031_, v_x_31__boxed_1034_, v_x_1033_);
return v_res_1035_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_accMax(lean_object* v_result_1036_, lean_object* v_prev_1037_, lean_object* v_offset_1038_){
_start:
{
uint8_t v___x_1039_; 
v___x_1039_ = l_Lean_Level_isZero(v_result_1036_);
if (v___x_1039_ == 0)
{
lean_object* v___x_1040_; lean_object* v___x_1041_; 
v___x_1040_ = l_Lean_Level_addOffsetAux(v_offset_1038_, v_prev_1037_);
v___x_1041_ = l_Lean_Level_max___override(v_result_1036_, v___x_1040_);
return v___x_1041_;
}
else
{
lean_object* v___x_1042_; 
lean_dec(v_result_1036_);
v___x_1042_ = l_Lean_Level_addOffsetAux(v_offset_1038_, v_prev_1037_);
return v___x_1042_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_mkMaxAux(lean_object* v_lvls_1043_, lean_object* v_extraK_1044_, lean_object* v_i_1045_, lean_object* v_prev_1046_, lean_object* v_prevK_1047_, lean_object* v_result_1048_){
_start:
{
lean_object* v___x_1049_; uint8_t v___x_1050_; 
v___x_1049_ = lean_array_get_size(v_lvls_1043_);
v___x_1050_ = lean_nat_dec_lt(v_i_1045_, v___x_1049_);
if (v___x_1050_ == 0)
{
lean_object* v___x_1051_; lean_object* v___x_1052_; 
lean_dec(v_i_1045_);
v___x_1051_ = lean_nat_add(v_extraK_1044_, v_prevK_1047_);
lean_dec(v_prevK_1047_);
v___x_1052_ = l___private_Lean_Level_0__Lean_Level_accMax(v_result_1048_, v_prev_1046_, v___x_1051_);
return v___x_1052_;
}
else
{
lean_object* v_lvl_1053_; lean_object* v_curr_1054_; lean_object* v_currK_1055_; uint8_t v___x_1056_; 
v_lvl_1053_ = lean_array_fget_borrowed(v_lvls_1043_, v_i_1045_);
v_curr_1054_ = l_Lean_Level_getLevelOffset(v_lvl_1053_);
v_currK_1055_ = l_Lean_Level_getOffset(v_lvl_1053_);
v___x_1056_ = lean_level_eq(v_curr_1054_, v_prev_1046_);
if (v___x_1056_ == 0)
{
lean_object* v___x_1057_; lean_object* v___x_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; 
v___x_1057_ = lean_unsigned_to_nat(1u);
v___x_1058_ = lean_nat_add(v_i_1045_, v___x_1057_);
lean_dec(v_i_1045_);
v___x_1059_ = lean_nat_add(v_extraK_1044_, v_prevK_1047_);
lean_dec(v_prevK_1047_);
v___x_1060_ = l___private_Lean_Level_0__Lean_Level_accMax(v_result_1048_, v_prev_1046_, v___x_1059_);
v_i_1045_ = v___x_1058_;
v_prev_1046_ = v_curr_1054_;
v_prevK_1047_ = v_currK_1055_;
v_result_1048_ = v___x_1060_;
goto _start;
}
else
{
lean_object* v___x_1062_; lean_object* v___x_1063_; 
lean_dec(v_prevK_1047_);
lean_dec(v_prev_1046_);
v___x_1062_ = lean_unsigned_to_nat(1u);
v___x_1063_ = lean_nat_add(v_i_1045_, v___x_1062_);
lean_dec(v_i_1045_);
v_i_1045_ = v___x_1063_;
v_prev_1046_ = v_curr_1054_;
v_prevK_1047_ = v_currK_1055_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_mkMaxAux___boxed(lean_object* v_lvls_1065_, lean_object* v_extraK_1066_, lean_object* v_i_1067_, lean_object* v_prev_1068_, lean_object* v_prevK_1069_, lean_object* v_result_1070_){
_start:
{
lean_object* v_res_1071_; 
v_res_1071_ = l___private_Lean_Level_0__Lean_Level_mkMaxAux(v_lvls_1065_, v_extraK_1066_, v_i_1067_, v_prev_1068_, v_prevK_1069_, v_result_1070_);
lean_dec(v_extraK_1066_);
lean_dec_ref(v_lvls_1065_);
return v_res_1071_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_skipExplicit(lean_object* v_lvls_1072_, lean_object* v_i_1073_){
_start:
{
lean_object* v___x_1074_; uint8_t v___x_1075_; 
v___x_1074_ = lean_array_get_size(v_lvls_1072_);
v___x_1075_ = lean_nat_dec_lt(v_i_1073_, v___x_1074_);
if (v___x_1075_ == 0)
{
return v_i_1073_;
}
else
{
lean_object* v_lvl_1076_; lean_object* v___x_1077_; uint8_t v___x_1078_; 
v_lvl_1076_ = lean_array_fget_borrowed(v_lvls_1072_, v_i_1073_);
v___x_1077_ = l_Lean_Level_getLevelOffset(v_lvl_1076_);
v___x_1078_ = l_Lean_Level_isZero(v___x_1077_);
lean_dec(v___x_1077_);
if (v___x_1078_ == 0)
{
return v_i_1073_;
}
else
{
lean_object* v___x_1079_; lean_object* v___x_1080_; 
v___x_1079_ = lean_unsigned_to_nat(1u);
v___x_1080_ = lean_nat_add(v_i_1073_, v___x_1079_);
lean_dec(v_i_1073_);
v_i_1073_ = v___x_1080_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_skipExplicit___boxed(lean_object* v_lvls_1082_, lean_object* v_i_1083_){
_start:
{
lean_object* v_res_1084_; 
v_res_1084_ = l___private_Lean_Level_0__Lean_Level_skipExplicit(v_lvls_1082_, v_i_1083_);
lean_dec_ref(v_lvls_1082_);
return v_res_1084_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Level_0__Lean_Level_isExplicitSubsumedAux(lean_object* v_lvls_1085_, lean_object* v_maxExplicit_1086_, lean_object* v_i_1087_){
_start:
{
lean_object* v___x_1088_; uint8_t v___x_1089_; 
v___x_1088_ = lean_array_get_size(v_lvls_1085_);
v___x_1089_ = lean_nat_dec_lt(v_i_1087_, v___x_1088_);
if (v___x_1089_ == 0)
{
lean_dec(v_i_1087_);
return v___x_1089_;
}
else
{
lean_object* v_lvl_1090_; lean_object* v___x_1091_; uint8_t v___x_1092_; 
v_lvl_1090_ = lean_array_fget_borrowed(v_lvls_1085_, v_i_1087_);
v___x_1091_ = l_Lean_Level_getOffset(v_lvl_1090_);
v___x_1092_ = lean_nat_dec_le(v_maxExplicit_1086_, v___x_1091_);
lean_dec(v___x_1091_);
if (v___x_1092_ == 0)
{
lean_object* v___x_1093_; lean_object* v___x_1094_; 
v___x_1093_ = lean_unsigned_to_nat(1u);
v___x_1094_ = lean_nat_add(v_i_1087_, v___x_1093_);
lean_dec(v_i_1087_);
v_i_1087_ = v___x_1094_;
goto _start;
}
else
{
lean_dec(v_i_1087_);
return v___x_1092_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_isExplicitSubsumedAux___boxed(lean_object* v_lvls_1096_, lean_object* v_maxExplicit_1097_, lean_object* v_i_1098_){
_start:
{
uint8_t v_res_1099_; lean_object* v_r_1100_; 
v_res_1099_ = l___private_Lean_Level_0__Lean_Level_isExplicitSubsumedAux(v_lvls_1096_, v_maxExplicit_1097_, v_i_1098_);
lean_dec(v_maxExplicit_1097_);
lean_dec_ref(v_lvls_1096_);
v_r_1100_ = lean_box(v_res_1099_);
return v_r_1100_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Level_0__Lean_Level_isExplicitSubsumed(lean_object* v_lvls_1101_, lean_object* v_firstNonExplicit_1102_){
_start:
{
lean_object* v___x_1103_; uint8_t v___x_1104_; 
v___x_1103_ = lean_unsigned_to_nat(0u);
v___x_1104_ = lean_nat_dec_eq(v_firstNonExplicit_1102_, v___x_1103_);
if (v___x_1104_ == 0)
{
lean_object* v___x_1105_; lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v_max_1109_; uint8_t v___x_1110_; 
v___x_1105_ = lean_box(0);
v___x_1106_ = lean_unsigned_to_nat(1u);
v___x_1107_ = lean_nat_sub(v_firstNonExplicit_1102_, v___x_1106_);
v___x_1108_ = lean_array_get_borrowed(v___x_1105_, v_lvls_1101_, v___x_1107_);
lean_dec(v___x_1107_);
v_max_1109_ = l_Lean_Level_getOffset(v___x_1108_);
v___x_1110_ = l___private_Lean_Level_0__Lean_Level_isExplicitSubsumedAux(v_lvls_1101_, v_max_1109_, v_firstNonExplicit_1102_);
lean_dec(v_max_1109_);
return v___x_1110_;
}
else
{
uint8_t v___x_1111_; 
lean_dec(v_firstNonExplicit_1102_);
v___x_1111_ = 0;
return v___x_1111_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_isExplicitSubsumed___boxed(lean_object* v_lvls_1112_, lean_object* v_firstNonExplicit_1113_){
_start:
{
uint8_t v_res_1114_; lean_object* v_r_1115_; 
v_res_1114_ = l___private_Lean_Level_0__Lean_Level_isExplicitSubsumed(v_lvls_1112_, v_firstNonExplicit_1113_);
lean_dec_ref(v_lvls_1112_);
v_r_1115_ = lean_box(v_res_1114_);
return v_r_1115_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Level_normalize_spec__2(lean_object* v_msg_1116_){
_start:
{
lean_object* v___x_1117_; lean_object* v___x_1118_; 
v___x_1117_ = lean_box(0);
v___x_1118_ = lean_panic_fn_borrowed(v___x_1117_, v_msg_1116_);
return v___x_1118_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Level_normalize_spec__1___redArg(lean_object* v_as_1119_, size_t v_lo_1120_, size_t v_hi_1121_, size_t v_i_1122_, size_t v_k_1123_){
_start:
{
lean_object* v___y_1125_; uint8_t v___x_1137_; 
v___x_1137_ = lean_usize_dec_lt(v_k_1123_, v_hi_1121_);
if (v___x_1137_ == 0)
{
uint8_t v___x_1138_; 
v___x_1138_ = lean_usize_dec_eq(v_lo_1120_, v_hi_1121_);
if (v___x_1138_ == 0)
{
lean_object* v_as_1139_; uint8_t v___x_1140_; 
v_as_1139_ = lean_array_uswap(v_as_1119_, v_i_1122_, v_hi_1121_);
v___x_1140_ = lean_usize_dec_le(v_hi_1121_, v_i_1122_);
if (v___x_1140_ == 0)
{
lean_object* v___x_1141_; size_t v___x_1142_; size_t v___x_1143_; 
v___x_1141_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Level_normalize_spec__1___redArg(v_as_1139_, v_lo_1120_, v_i_1122_, v_lo_1120_, v_lo_1120_);
v___x_1142_ = ((size_t)1ULL);
v___x_1143_ = lean_usize_add(v_i_1122_, v___x_1142_);
v_as_1119_ = v___x_1141_;
v_lo_1120_ = v___x_1143_;
v_i_1122_ = v___x_1143_;
v_k_1123_ = v___x_1143_;
goto _start;
}
else
{
return v_as_1139_;
}
}
else
{
return v_as_1119_;
}
}
else
{
uint8_t v___x_1145_; 
v___x_1145_ = lean_usize_dec_eq(v_k_1123_, v_lo_1120_);
if (v___x_1145_ == 0)
{
v___y_1125_ = v_as_1119_;
goto v___jp_1124_;
}
else
{
size_t v___x_1146_; size_t v___x_1147_; size_t v___x_1148_; size_t v_mid_1149_; lean_object* v___y_1151_; lean_object* v___y_1157_; lean_object* v___x_1162_; lean_object* v___x_1163_; uint8_t v___x_1164_; 
v___x_1146_ = lean_usize_sub(v_hi_1121_, v_lo_1120_);
v___x_1147_ = ((size_t)1ULL);
v___x_1148_ = lean_usize_shift_right(v___x_1146_, v___x_1147_);
v_mid_1149_ = lean_usize_add(v_lo_1120_, v___x_1148_);
v___x_1162_ = lean_array_uget_borrowed(v_as_1119_, v_mid_1149_);
v___x_1163_ = lean_array_uget_borrowed(v_as_1119_, v_lo_1120_);
v___x_1164_ = l_Lean_Level_normLt(v___x_1162_, v___x_1163_);
if (v___x_1164_ == 0)
{
v___y_1157_ = v_as_1119_;
goto v___jp_1156_;
}
else
{
lean_object* v___x_1165_; 
v___x_1165_ = lean_array_uswap(v_as_1119_, v_lo_1120_, v_mid_1149_);
v___y_1157_ = v___x_1165_;
goto v___jp_1156_;
}
v___jp_1150_:
{
lean_object* v___x_1152_; lean_object* v___x_1153_; uint8_t v___x_1154_; 
v___x_1152_ = lean_array_uget_borrowed(v___y_1151_, v_mid_1149_);
v___x_1153_ = lean_array_uget_borrowed(v___y_1151_, v_hi_1121_);
v___x_1154_ = l_Lean_Level_normLt(v___x_1152_, v___x_1153_);
if (v___x_1154_ == 0)
{
v___y_1125_ = v___y_1151_;
goto v___jp_1124_;
}
else
{
lean_object* v___x_1155_; 
v___x_1155_ = lean_array_uswap(v___y_1151_, v_mid_1149_, v_hi_1121_);
v___y_1125_ = v___x_1155_;
goto v___jp_1124_;
}
}
v___jp_1156_:
{
lean_object* v___x_1158_; lean_object* v___x_1159_; uint8_t v___x_1160_; 
v___x_1158_ = lean_array_uget_borrowed(v___y_1157_, v_hi_1121_);
v___x_1159_ = lean_array_uget_borrowed(v___y_1157_, v_lo_1120_);
v___x_1160_ = l_Lean_Level_normLt(v___x_1158_, v___x_1159_);
if (v___x_1160_ == 0)
{
v___y_1151_ = v___y_1157_;
goto v___jp_1150_;
}
else
{
lean_object* v___x_1161_; 
v___x_1161_ = lean_array_uswap(v___y_1157_, v_lo_1120_, v_hi_1121_);
v___y_1151_ = v___x_1161_;
goto v___jp_1150_;
}
}
}
}
v___jp_1124_:
{
lean_object* v___x_1126_; lean_object* v___x_1127_; uint8_t v___x_1128_; 
v___x_1126_ = lean_array_uget_borrowed(v___y_1125_, v_k_1123_);
v___x_1127_ = lean_array_uget_borrowed(v___y_1125_, v_hi_1121_);
v___x_1128_ = l_Lean_Level_normLt(v___x_1126_, v___x_1127_);
if (v___x_1128_ == 0)
{
size_t v___x_1129_; size_t v___x_1130_; 
v___x_1129_ = ((size_t)1ULL);
v___x_1130_ = lean_usize_add(v_k_1123_, v___x_1129_);
v_as_1119_ = v___y_1125_;
v_k_1123_ = v___x_1130_;
goto _start;
}
else
{
lean_object* v___x_1132_; size_t v___x_1133_; size_t v___x_1134_; size_t v___x_1135_; 
v___x_1132_ = lean_array_uswap(v___y_1125_, v_i_1122_, v_k_1123_);
v___x_1133_ = ((size_t)1ULL);
v___x_1134_ = lean_usize_add(v_i_1122_, v___x_1133_);
v___x_1135_ = lean_usize_add(v_k_1123_, v___x_1133_);
v_as_1119_ = v___x_1132_;
v_i_1122_ = v___x_1134_;
v_k_1123_ = v___x_1135_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Level_normalize_spec__1___redArg___boxed(lean_object* v_as_1166_, lean_object* v_lo_1167_, lean_object* v_hi_1168_, lean_object* v_i_1169_, lean_object* v_k_1170_){
_start:
{
size_t v_lo_boxed_1171_; size_t v_hi_boxed_1172_; size_t v_i_boxed_1173_; size_t v_k_boxed_1174_; lean_object* v_res_1175_; 
v_lo_boxed_1171_ = lean_unbox_usize(v_lo_1167_);
lean_dec(v_lo_1167_);
v_hi_boxed_1172_ = lean_unbox_usize(v_hi_1168_);
lean_dec(v_hi_1168_);
v_i_boxed_1173_ = lean_unbox_usize(v_i_1169_);
lean_dec(v_i_1169_);
v_k_boxed_1174_ = lean_unbox_usize(v_k_1170_);
lean_dec(v_k_1170_);
v_res_1175_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Level_normalize_spec__1___redArg(v_as_1166_, v_lo_boxed_1171_, v_hi_boxed_1172_, v_i_boxed_1173_, v_k_boxed_1174_);
return v_res_1175_;
}
}
static lean_object* _init_l_Lean_Level_normalize___closed__4(void){
_start:
{
lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; lean_object* v___x_1184_; lean_object* v___x_1185_; lean_object* v___x_1186_; 
v___x_1181_ = ((lean_object*)(l_Lean_Level_normalize___closed__3));
v___x_1182_ = lean_unsigned_to_nat(11u);
v___x_1183_ = lean_unsigned_to_nat(403u);
v___x_1184_ = ((lean_object*)(l_Lean_Level_normalize___closed__2));
v___x_1185_ = ((lean_object*)(l_Lean_Level_mvarId_x21___closed__0));
v___x_1186_ = l_mkPanicMessageWithDecl(v___x_1185_, v___x_1184_, v___x_1183_, v___x_1182_, v___x_1181_);
return v___x_1186_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_normalize(lean_object* v_l_1187_){
_start:
{
uint8_t v___x_1188_; 
v___x_1188_ = l_Lean_Level_isAlreadyNormalizedCheap(v_l_1187_);
if (v___x_1188_ == 0)
{
lean_object* v_k_1189_; lean_object* v_u_1190_; 
v_k_1189_ = l_Lean_Level_getOffset(v_l_1187_);
v_u_1190_ = l_Lean_Level_getLevelOffset(v_l_1187_);
switch(lean_obj_tag(v_u_1190_))
{
case 2:
{
lean_object* v_a_1191_; lean_object* v_a_1192_; lean_object* v___x_1193_; lean_object* v___x_1194_; lean_object* v___x_1195_; lean_object* v_lvls_1196_; lean_object* v_lvls_1197_; lean_object* v___x_1198_; lean_object* v___y_1200_; lean_object* v___y_1201_; lean_object* v___y_1208_; lean_object* v___x_1212_; uint8_t v___x_1213_; 
v_a_1191_ = lean_ctor_get(v_u_1190_, 0);
lean_inc(v_a_1191_);
v_a_1192_ = lean_ctor_get(v_u_1190_, 1);
lean_inc(v_a_1192_);
lean_dec_ref_known(v_u_1190_, 2);
v___x_1193_ = lean_box(0);
v___x_1194_ = lean_unsigned_to_nat(0u);
v___x_1195_ = ((lean_object*)(l_Lean_Level_normalize___closed__0));
v_lvls_1196_ = l___private_Lean_Level_0__Lean_Level_getMaxArgsAux___at___00Lean_Level_normalize_spec__0(v_a_1191_, v___x_1188_, v___x_1195_);
v_lvls_1197_ = l___private_Lean_Level_0__Lean_Level_getMaxArgsAux___at___00Lean_Level_normalize_spec__0(v_a_1192_, v___x_1188_, v_lvls_1196_);
v___x_1198_ = lean_unsigned_to_nat(1u);
v___x_1212_ = lean_array_get_size(v_lvls_1197_);
v___x_1213_ = lean_nat_dec_eq(v___x_1212_, v___x_1194_);
if (v___x_1213_ == 0)
{
lean_object* v___x_1214_; lean_object* v___y_1216_; lean_object* v___y_1217_; lean_object* v___x_1225_; lean_object* v___y_1227_; uint8_t v___x_1229_; 
v___x_1214_ = ((lean_object*)(l_Lean_Level_normalize___closed__1));
v___x_1225_ = lean_nat_sub(v___x_1212_, v___x_1198_);
v___x_1229_ = lean_nat_dec_le(v___x_1194_, v___x_1225_);
if (v___x_1229_ == 0)
{
lean_inc(v___x_1225_);
v___y_1227_ = v___x_1225_;
goto v___jp_1226_;
}
else
{
v___y_1227_ = v___x_1194_;
goto v___jp_1226_;
}
v___jp_1215_:
{
size_t v___x_1218_; lean_object* v___x_1219_; uint8_t v___x_1220_; 
v___x_1218_ = lean_usize_of_nat(v___x_1212_);
v___x_1219_ = lean_usize_to_nat(v___x_1218_);
v___x_1220_ = lean_nat_dec_eq(v___x_1219_, v___x_1212_);
lean_dec(v___x_1219_);
if (v___x_1220_ == 0)
{
lean_object* v___x_1221_; 
v___x_1221_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___x_1214_, v___x_1212_, v_lvls_1197_, v___y_1216_, v___y_1217_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_1217_);
v___y_1208_ = v___x_1221_;
goto v___jp_1207_;
}
else
{
size_t v_lo_1222_; size_t v_hi_1223_; lean_object* v___x_1224_; 
v_lo_1222_ = lean_usize_of_nat(v___y_1216_);
lean_dec(v___y_1216_);
v_hi_1223_ = lean_usize_of_nat(v___y_1217_);
lean_dec(v___y_1217_);
v___x_1224_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Level_normalize_spec__1___redArg(v_lvls_1197_, v_lo_1222_, v_hi_1223_, v_lo_1222_, v_lo_1222_);
v___y_1208_ = v___x_1224_;
goto v___jp_1207_;
}
}
v___jp_1226_:
{
uint8_t v___x_1228_; 
v___x_1228_ = lean_nat_dec_le(v___y_1227_, v___x_1225_);
if (v___x_1228_ == 0)
{
lean_dec(v___x_1225_);
lean_inc(v___y_1227_);
v___y_1216_ = v___y_1227_;
v___y_1217_ = v___y_1227_;
goto v___jp_1215_;
}
else
{
v___y_1216_ = v___y_1227_;
v___y_1217_ = v___x_1225_;
goto v___jp_1215_;
}
}
}
else
{
v___y_1208_ = v_lvls_1197_;
goto v___jp_1207_;
}
v___jp_1199_:
{
lean_object* v_lvl_u2081_1202_; lean_object* v_prev_1203_; lean_object* v_prevK_1204_; lean_object* v___x_1205_; lean_object* v___x_1206_; 
v_lvl_u2081_1202_ = lean_array_get_borrowed(v___x_1193_, v___y_1200_, v___y_1201_);
v_prev_1203_ = l_Lean_Level_getLevelOffset(v_lvl_u2081_1202_);
v_prevK_1204_ = l_Lean_Level_getOffset(v_lvl_u2081_1202_);
v___x_1205_ = lean_nat_add(v___y_1201_, v___x_1198_);
lean_dec(v___y_1201_);
v___x_1206_ = l___private_Lean_Level_0__Lean_Level_mkMaxAux(v___y_1200_, v_k_1189_, v___x_1205_, v_prev_1203_, v_prevK_1204_, v___x_1193_);
lean_dec(v_k_1189_);
lean_dec_ref(v___y_1200_);
return v___x_1206_;
}
v___jp_1207_:
{
lean_object* v_firstNonExplicit_1209_; uint8_t v___x_1210_; 
v_firstNonExplicit_1209_ = l___private_Lean_Level_0__Lean_Level_skipExplicit(v___y_1208_, v___x_1194_);
lean_inc(v_firstNonExplicit_1209_);
v___x_1210_ = l___private_Lean_Level_0__Lean_Level_isExplicitSubsumed(v___y_1208_, v_firstNonExplicit_1209_);
if (v___x_1210_ == 0)
{
lean_object* v___x_1211_; 
v___x_1211_ = lean_nat_sub(v_firstNonExplicit_1209_, v___x_1198_);
lean_dec(v_firstNonExplicit_1209_);
v___y_1200_ = v___y_1208_;
v___y_1201_ = v___x_1211_;
goto v___jp_1199_;
}
else
{
v___y_1200_ = v___y_1208_;
v___y_1201_ = v_firstNonExplicit_1209_;
goto v___jp_1199_;
}
}
}
case 3:
{
lean_object* v_a_1230_; lean_object* v_a_1231_; uint8_t v___x_1232_; 
v_a_1230_ = lean_ctor_get(v_u_1190_, 0);
lean_inc(v_a_1230_);
v_a_1231_ = lean_ctor_get(v_u_1190_, 1);
lean_inc(v_a_1231_);
lean_dec_ref_known(v_u_1190_, 2);
v___x_1232_ = l_Lean_Level_isNeverZero(v_a_1231_);
if (v___x_1232_ == 0)
{
lean_object* v_l_u2081_1233_; lean_object* v_l_u2082_1234_; lean_object* v___x_1235_; lean_object* v___x_1236_; 
v_l_u2081_1233_ = l_Lean_Level_normalize(v_a_1230_);
lean_dec(v_a_1230_);
v_l_u2082_1234_ = l_Lean_Level_normalize(v_a_1231_);
lean_dec(v_a_1231_);
v___x_1235_ = l___private_Lean_Level_0__Lean_Level_mkIMaxAux(v_l_u2081_1233_, v_l_u2082_1234_);
v___x_1236_ = l_Lean_Level_addOffsetAux(v_k_1189_, v___x_1235_);
return v___x_1236_;
}
else
{
lean_object* v___x_1237_; lean_object* v___x_1238_; lean_object* v___x_1239_; 
v___x_1237_ = l_Lean_Level_max___override(v_a_1230_, v_a_1231_);
v___x_1238_ = l_Lean_Level_normalize(v___x_1237_);
lean_dec(v___x_1237_);
v___x_1239_ = l_Lean_Level_addOffsetAux(v_k_1189_, v___x_1238_);
return v___x_1239_;
}
}
default: 
{
lean_object* v___x_1240_; lean_object* v___x_1241_; 
lean_dec(v_u_1190_);
lean_dec(v_k_1189_);
v___x_1240_ = lean_obj_once(&l_Lean_Level_normalize___closed__4, &l_Lean_Level_normalize___closed__4_once, _init_l_Lean_Level_normalize___closed__4);
v___x_1241_ = l_panic___at___00Lean_Level_normalize_spec__2(v___x_1240_);
return v___x_1241_;
}
}
}
else
{
lean_inc(v_l_1187_);
return v_l_1187_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_getMaxArgsAux___at___00Lean_Level_normalize_spec__0(lean_object* v_x_1242_, uint8_t v_x_1243_, lean_object* v_x_1244_){
_start:
{
if (lean_obj_tag(v_x_1242_) == 2)
{
lean_object* v_a_1245_; lean_object* v_a_1246_; lean_object* v___x_1247_; 
v_a_1245_ = lean_ctor_get(v_x_1242_, 0);
lean_inc(v_a_1245_);
v_a_1246_ = lean_ctor_get(v_x_1242_, 1);
lean_inc(v_a_1246_);
lean_dec_ref_known(v_x_1242_, 2);
v___x_1247_ = l___private_Lean_Level_0__Lean_Level_getMaxArgsAux___at___00Lean_Level_normalize_spec__0(v_a_1245_, v_x_1243_, v_x_1244_);
v_x_1242_ = v_a_1246_;
v_x_1244_ = v___x_1247_;
goto _start;
}
else
{
if (v_x_1243_ == 0)
{
lean_object* v___x_1249_; uint8_t v___x_1250_; 
v___x_1249_ = l_Lean_Level_normalize(v_x_1242_);
lean_dec(v_x_1242_);
v___x_1250_ = 1;
v_x_1242_ = v___x_1249_;
v_x_1243_ = v___x_1250_;
goto _start;
}
else
{
lean_object* v___x_1252_; 
v___x_1252_ = lean_array_push(v_x_1244_, v_x_1242_);
return v___x_1252_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_getMaxArgsAux___at___00Lean_Level_normalize_spec__0___boxed(lean_object* v_x_1253_, lean_object* v_x_1254_, lean_object* v_x_1255_){
_start:
{
uint8_t v_x_494__boxed_1256_; lean_object* v_res_1257_; 
v_x_494__boxed_1256_ = lean_unbox(v_x_1254_);
v_res_1257_ = l___private_Lean_Level_0__Lean_Level_getMaxArgsAux___at___00Lean_Level_normalize_spec__0(v_x_1253_, v_x_494__boxed_1256_, v_x_1255_);
return v_res_1257_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_normalize___boxed(lean_object* v_l_1258_){
_start:
{
lean_object* v_res_1259_; 
v_res_1259_ = l_Lean_Level_normalize(v_l_1258_);
lean_dec(v_l_1258_);
return v_res_1259_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Level_normalize_spec__1(lean_object* v_n_1260_, lean_object* v_as_1261_, size_t v_lo_1262_, size_t v_hi_1263_, size_t v_i_1264_, size_t v_k_1265_, lean_object* v_hli_1266_, lean_object* v_hik_1267_, lean_object* v_hkh_1268_, lean_object* v_hhn_1269_){
_start:
{
lean_object* v___x_1270_; 
v___x_1270_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Level_normalize_spec__1___redArg(v_as_1261_, v_lo_1262_, v_hi_1263_, v_i_1264_, v_k_1265_);
return v___x_1270_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Level_normalize_spec__1___boxed(lean_object* v_n_1271_, lean_object* v_as_1272_, lean_object* v_lo_1273_, lean_object* v_hi_1274_, lean_object* v_i_1275_, lean_object* v_k_1276_, lean_object* v_hli_1277_, lean_object* v_hik_1278_, lean_object* v_hkh_1279_, lean_object* v_hhn_1280_){
_start:
{
size_t v_lo_boxed_1281_; size_t v_hi_boxed_1282_; size_t v_i_boxed_1283_; size_t v_k_boxed_1284_; lean_object* v_res_1285_; 
v_lo_boxed_1281_ = lean_unbox_usize(v_lo_1273_);
lean_dec(v_lo_1273_);
v_hi_boxed_1282_ = lean_unbox_usize(v_hi_1274_);
lean_dec(v_hi_1274_);
v_i_boxed_1283_ = lean_unbox_usize(v_i_1275_);
lean_dec(v_i_1275_);
v_k_boxed_1284_ = lean_unbox_usize(v_k_1276_);
lean_dec(v_k_1276_);
v_res_1285_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Level_normalize_spec__1(v_n_1271_, v_as_1272_, v_lo_boxed_1281_, v_hi_boxed_1282_, v_i_boxed_1283_, v_k_boxed_1284_, v_hli_1277_, v_hik_1278_, v_hkh_1279_, v_hhn_1280_);
lean_dec(v_n_1271_);
return v_res_1285_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_instBEqVarNode_beq(lean_object* v_x_1288_, lean_object* v_x_1289_){
_start:
{
lean_object* v_var_1290_; lean_object* v_offset_1291_; lean_object* v_var_1292_; lean_object* v_offset_1293_; uint8_t v___x_1294_; 
v_var_1290_ = lean_ctor_get(v_x_1288_, 0);
v_offset_1291_ = lean_ctor_get(v_x_1288_, 1);
v_var_1292_ = lean_ctor_get(v_x_1289_, 0);
v_offset_1293_ = lean_ctor_get(v_x_1289_, 1);
v___x_1294_ = lean_name_eq(v_var_1290_, v_var_1292_);
if (v___x_1294_ == 0)
{
return v___x_1294_;
}
else
{
uint8_t v___x_1295_; 
v___x_1295_ = lean_nat_dec_eq(v_offset_1291_, v_offset_1293_);
return v___x_1295_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instBEqVarNode_beq___boxed(lean_object* v_x_1296_, lean_object* v_x_1297_){
_start:
{
uint8_t v_res_1298_; lean_object* v_r_1299_; 
v_res_1298_ = l_Lean_Level_Canonical_instBEqVarNode_beq(v_x_1296_, v_x_1297_);
lean_dec_ref(v_x_1297_);
lean_dec_ref(v_x_1296_);
v_r_1299_ = lean_box(v_res_1298_);
return v_r_1299_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_instOrdVarNode_ord(lean_object* v_x_1302_, lean_object* v_x_1303_){
_start:
{
lean_object* v_var_1304_; lean_object* v_offset_1305_; lean_object* v_var_1306_; lean_object* v_offset_1307_; uint8_t v___x_1308_; 
v_var_1304_ = lean_ctor_get(v_x_1302_, 0);
v_offset_1305_ = lean_ctor_get(v_x_1302_, 1);
v_var_1306_ = lean_ctor_get(v_x_1303_, 0);
v_offset_1307_ = lean_ctor_get(v_x_1303_, 1);
v___x_1308_ = l_Lean_Name_cmp(v_var_1304_, v_var_1306_);
if (v___x_1308_ == 1)
{
uint8_t v___x_1309_; 
v___x_1309_ = lean_nat_dec_lt(v_offset_1305_, v_offset_1307_);
if (v___x_1309_ == 0)
{
uint8_t v___x_1310_; 
v___x_1310_ = lean_nat_dec_eq(v_offset_1305_, v_offset_1307_);
if (v___x_1310_ == 0)
{
uint8_t v___x_1311_; 
v___x_1311_ = 2;
return v___x_1311_;
}
else
{
return v___x_1308_;
}
}
else
{
uint8_t v___x_1312_; 
v___x_1312_ = 0;
return v___x_1312_;
}
}
else
{
return v___x_1308_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instOrdVarNode_ord___boxed(lean_object* v_x_1313_, lean_object* v_x_1314_){
_start:
{
uint8_t v_res_1315_; lean_object* v_r_1316_; 
v_res_1315_ = l_Lean_Level_Canonical_instOrdVarNode_ord(v_x_1313_, v_x_1314_);
lean_dec_ref(v_x_1314_);
lean_dec_ref(v_x_1313_);
v_r_1316_ = lean_box(v_res_1315_);
return v_r_1316_;
}
}
static lean_object* _init_l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__4(void){
_start:
{
lean_object* v___x_1328_; lean_object* v___x_1329_; 
v___x_1328_ = lean_unsigned_to_nat(7u);
v___x_1329_ = lean_nat_to_int(v___x_1328_);
return v___x_1329_;
}
}
static lean_object* _init_l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__9(void){
_start:
{
lean_object* v___x_1336_; lean_object* v___x_1337_; 
v___x_1336_ = lean_unsigned_to_nat(10u);
v___x_1337_ = lean_nat_to_int(v___x_1336_);
return v___x_1337_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instReprVarNode_repr___redArg(lean_object* v_x_1338_){
_start:
{
lean_object* v_var_1339_; lean_object* v_offset_1340_; lean_object* v___x_1342_; uint8_t v_isShared_1343_; uint8_t v_isSharedCheck_1375_; 
v_var_1339_ = lean_ctor_get(v_x_1338_, 0);
v_offset_1340_ = lean_ctor_get(v_x_1338_, 1);
v_isSharedCheck_1375_ = !lean_is_exclusive(v_x_1338_);
if (v_isSharedCheck_1375_ == 0)
{
v___x_1342_ = v_x_1338_;
v_isShared_1343_ = v_isSharedCheck_1375_;
goto v_resetjp_1341_;
}
else
{
lean_inc(v_offset_1340_);
lean_inc(v_var_1339_);
lean_dec(v_x_1338_);
v___x_1342_ = lean_box(0);
v_isShared_1343_ = v_isSharedCheck_1375_;
goto v_resetjp_1341_;
}
v_resetjp_1341_:
{
lean_object* v___x_1344_; lean_object* v___x_1345_; lean_object* v___x_1346_; lean_object* v___x_1347_; lean_object* v___x_1348_; lean_object* v___x_1350_; 
v___x_1344_ = ((lean_object*)(l_Lean_instReprLevelMVarId_repr___redArg___closed__5));
v___x_1345_ = ((lean_object*)(l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__3));
v___x_1346_ = lean_obj_once(&l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__4, &l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__4_once, _init_l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__4);
v___x_1347_ = lean_unsigned_to_nat(0u);
v___x_1348_ = l_Lean_Name_reprPrec(v_var_1339_, v___x_1347_);
if (v_isShared_1343_ == 0)
{
lean_ctor_set_tag(v___x_1342_, 4);
lean_ctor_set(v___x_1342_, 1, v___x_1348_);
lean_ctor_set(v___x_1342_, 0, v___x_1346_);
v___x_1350_ = v___x_1342_;
goto v_reusejp_1349_;
}
else
{
lean_object* v_reuseFailAlloc_1374_; 
v_reuseFailAlloc_1374_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1374_, 0, v___x_1346_);
lean_ctor_set(v_reuseFailAlloc_1374_, 1, v___x_1348_);
v___x_1350_ = v_reuseFailAlloc_1374_;
goto v_reusejp_1349_;
}
v_reusejp_1349_:
{
uint8_t v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; lean_object* v___x_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; lean_object* v___x_1365_; lean_object* v___x_1366_; lean_object* v___x_1367_; lean_object* v___x_1368_; lean_object* v___x_1369_; lean_object* v___x_1370_; lean_object* v___x_1371_; lean_object* v___x_1372_; lean_object* v___x_1373_; 
v___x_1351_ = 0;
v___x_1352_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1352_, 0, v___x_1350_);
lean_ctor_set_uint8(v___x_1352_, sizeof(void*)*1, v___x_1351_);
v___x_1353_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1353_, 0, v___x_1345_);
lean_ctor_set(v___x_1353_, 1, v___x_1352_);
v___x_1354_ = ((lean_object*)(l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__6));
v___x_1355_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1355_, 0, v___x_1353_);
lean_ctor_set(v___x_1355_, 1, v___x_1354_);
v___x_1356_ = lean_box(1);
v___x_1357_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1357_, 0, v___x_1355_);
lean_ctor_set(v___x_1357_, 1, v___x_1356_);
v___x_1358_ = ((lean_object*)(l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__8));
v___x_1359_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1359_, 0, v___x_1357_);
lean_ctor_set(v___x_1359_, 1, v___x_1358_);
v___x_1360_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1360_, 0, v___x_1359_);
lean_ctor_set(v___x_1360_, 1, v___x_1344_);
v___x_1361_ = lean_obj_once(&l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__9, &l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__9_once, _init_l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__9);
v___x_1362_ = l_Nat_reprFast(v_offset_1340_);
lean_dec(v_offset_1340_);
v___x_1363_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1363_, 0, v___x_1362_);
v___x_1364_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1364_, 0, v___x_1361_);
lean_ctor_set(v___x_1364_, 1, v___x_1363_);
v___x_1365_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1365_, 0, v___x_1364_);
lean_ctor_set_uint8(v___x_1365_, sizeof(void*)*1, v___x_1351_);
v___x_1366_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1366_, 0, v___x_1360_);
lean_ctor_set(v___x_1366_, 1, v___x_1365_);
v___x_1367_ = lean_obj_once(&l_Lean_instReprLevelMVarId_repr___redArg___closed__10, &l_Lean_instReprLevelMVarId_repr___redArg___closed__10_once, _init_l_Lean_instReprLevelMVarId_repr___redArg___closed__10);
v___x_1368_ = ((lean_object*)(l_Lean_instReprLevelMVarId_repr___redArg___closed__11));
v___x_1369_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1369_, 0, v___x_1368_);
lean_ctor_set(v___x_1369_, 1, v___x_1366_);
v___x_1370_ = ((lean_object*)(l_Lean_instReprLevelMVarId_repr___redArg___closed__12));
v___x_1371_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1371_, 0, v___x_1369_);
lean_ctor_set(v___x_1371_, 1, v___x_1370_);
v___x_1372_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1372_, 0, v___x_1367_);
lean_ctor_set(v___x_1372_, 1, v___x_1371_);
v___x_1373_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1373_, 0, v___x_1372_);
lean_ctor_set_uint8(v___x_1373_, sizeof(void*)*1, v___x_1351_);
return v___x_1373_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instReprVarNode_repr(lean_object* v_x_1376_, lean_object* v_prec_1377_){
_start:
{
lean_object* v___x_1378_; 
v___x_1378_ = l_Lean_Level_Canonical_instReprVarNode_repr___redArg(v_x_1376_);
return v___x_1378_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instReprVarNode_repr___boxed(lean_object* v_x_1379_, lean_object* v_prec_1380_){
_start:
{
lean_object* v_res_1381_; 
v_res_1381_ = l_Lean_Level_Canonical_instReprVarNode_repr(v_x_1379_, v_prec_1380_);
lean_dec(v_prec_1380_);
return v_res_1381_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0_spec__0_spec__1_spec__2(lean_object* v_x_1384_, lean_object* v_x_1385_, lean_object* v_x_1386_){
_start:
{
if (!lean_is_scalar(v_x_1386_))
{
lean_object* v_head_1387_; lean_object* v_tail_1388_; lean_object* v___x_1390_; uint8_t v_isShared_1391_; uint8_t v_isSharedCheck_1398_; 
v_head_1387_ = lean_ctor_get(v_x_1386_, 0);
v_tail_1388_ = lean_ctor_get(v_x_1386_, 1);
v_isSharedCheck_1398_ = !lean_is_exclusive(v_x_1386_);
if (v_isSharedCheck_1398_ == 0)
{
v___x_1390_ = v_x_1386_;
v_isShared_1391_ = v_isSharedCheck_1398_;
goto v_resetjp_1389_;
}
else
{
lean_inc(v_tail_1388_);
lean_inc(v_head_1387_);
lean_dec(v_x_1386_);
v___x_1390_ = lean_box(0);
v_isShared_1391_ = v_isSharedCheck_1398_;
goto v_resetjp_1389_;
}
v_resetjp_1389_:
{
lean_object* v___x_1393_; 
lean_inc(v_x_1384_);
if (v_isShared_1391_ == 0)
{
lean_ctor_set_tag(v___x_1390_, 5);
lean_ctor_set(v___x_1390_, 1, v_x_1384_);
lean_ctor_set(v___x_1390_, 0, v_x_1385_);
v___x_1393_ = v___x_1390_;
goto v_reusejp_1392_;
}
else
{
lean_object* v_reuseFailAlloc_1397_; 
v_reuseFailAlloc_1397_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1397_, 0, v_x_1385_);
lean_ctor_set(v_reuseFailAlloc_1397_, 1, v_x_1384_);
v___x_1393_ = v_reuseFailAlloc_1397_;
goto v_reusejp_1392_;
}
v_reusejp_1392_:
{
lean_object* v___x_1394_; lean_object* v___x_1395_; 
v___x_1394_ = l_Lean_Level_Canonical_instReprVarNode_repr___redArg(v_head_1387_);
v___x_1395_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1395_, 0, v___x_1393_);
lean_ctor_set(v___x_1395_, 1, v___x_1394_);
v_x_1385_ = v___x_1395_;
v_x_1386_ = v_tail_1388_;
goto _start;
}
}
}
else
{
lean_dec(v_x_1384_);
return v_x_1385_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0_spec__0_spec__1(lean_object* v_x_1399_, lean_object* v_x_1400_, lean_object* v_x_1401_){
_start:
{
if (!lean_is_scalar(v_x_1401_))
{
lean_object* v_head_1402_; lean_object* v_tail_1403_; lean_object* v___x_1405_; uint8_t v_isShared_1406_; uint8_t v_isSharedCheck_1413_; 
v_head_1402_ = lean_ctor_get(v_x_1401_, 0);
v_tail_1403_ = lean_ctor_get(v_x_1401_, 1);
v_isSharedCheck_1413_ = !lean_is_exclusive(v_x_1401_);
if (v_isSharedCheck_1413_ == 0)
{
v___x_1405_ = v_x_1401_;
v_isShared_1406_ = v_isSharedCheck_1413_;
goto v_resetjp_1404_;
}
else
{
lean_inc(v_tail_1403_);
lean_inc(v_head_1402_);
lean_dec(v_x_1401_);
v___x_1405_ = lean_box(0);
v_isShared_1406_ = v_isSharedCheck_1413_;
goto v_resetjp_1404_;
}
v_resetjp_1404_:
{
lean_object* v___x_1408_; 
lean_inc(v_x_1399_);
if (v_isShared_1406_ == 0)
{
lean_ctor_set_tag(v___x_1405_, 5);
lean_ctor_set(v___x_1405_, 1, v_x_1399_);
lean_ctor_set(v___x_1405_, 0, v_x_1400_);
v___x_1408_ = v___x_1405_;
goto v_reusejp_1407_;
}
else
{
lean_object* v_reuseFailAlloc_1412_; 
v_reuseFailAlloc_1412_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1412_, 0, v_x_1400_);
lean_ctor_set(v_reuseFailAlloc_1412_, 1, v_x_1399_);
v___x_1408_ = v_reuseFailAlloc_1412_;
goto v_reusejp_1407_;
}
v_reusejp_1407_:
{
lean_object* v___x_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; 
v___x_1409_ = l_Lean_Level_Canonical_instReprVarNode_repr___redArg(v_head_1402_);
v___x_1410_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1410_, 0, v___x_1408_);
lean_ctor_set(v___x_1410_, 1, v___x_1409_);
v___x_1411_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0_spec__0_spec__1_spec__2(v_x_1399_, v___x_1410_, v_tail_1403_);
return v___x_1411_;
}
}
}
else
{
lean_dec(v_x_1399_);
return v_x_1400_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0_spec__0(lean_object* v_x_1414_, lean_object* v_x_1415_){
_start:
{
if (!lean_is_scalar(v_x_1414_))
{
lean_object* v_tail_1417_; 
v_tail_1417_ = lean_ctor_get(v_x_1414_, 1);
if (!lean_is_scalar(v_tail_1417_))
{
lean_object* v_head_1420_; lean_object* v___x_1421_; lean_object* v___x_1422_; 
lean_inc_ref(v_tail_1417_);
v_head_1420_ = lean_ctor_get(v_x_1414_, 0);
lean_inc(v_head_1420_);
lean_dec_ref_known(v_x_1414_, 2);
v___x_1421_ = l_Lean_Level_Canonical_instReprVarNode_repr___redArg(v_head_1420_);
v___x_1422_ = l_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0_spec__0_spec__1(v_x_1415_, v___x_1421_, v_tail_1417_);
return v___x_1422_;
}
else
{
lean_object* v_head_1418_; lean_object* v___x_1419_; 
lean_dec(v_x_1415_);
v_head_1418_ = lean_ctor_get(v_x_1414_, 0);
lean_inc(v_head_1418_);
lean_dec_ref_known(v_x_1414_, 2);
v___x_1419_ = l_Lean_Level_Canonical_instReprVarNode_repr___redArg(v_head_1418_);
return v___x_1419_;
}
}
else
{
lean_object* v___x_1416_; 
lean_dec(v_x_1415_);
v___x_1416_ = lean_box(0);
return v___x_1416_;
}
}
}
static lean_object* _init_l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__5(void){
_start:
{
lean_object* v___x_1431_; lean_object* v___x_1432_; 
v___x_1431_ = ((lean_object*)(l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__2));
v___x_1432_ = lean_string_length(v___x_1431_);
return v___x_1432_;
}
}
static lean_object* _init_l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__6(void){
_start:
{
lean_object* v___x_1433_; lean_object* v___x_1434_; 
v___x_1433_ = lean_obj_once(&l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__5, &l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__5_once, _init_l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__5);
v___x_1434_ = lean_nat_to_int(v___x_1433_);
return v___x_1434_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg(lean_object* v_a_1439_){
_start:
{
if (!lean_is_scalar(v_a_1439_))
{
lean_object* v___x_1441_; lean_object* v___x_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; lean_object* v___x_1447_; lean_object* v___x_1448_; uint8_t v___x_1449_; lean_object* v___x_1450_; 
v___x_1441_ = ((lean_object*)(l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__3));
v___x_1442_ = l_Std_Format_joinSep___at___00List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0_spec__0(v_a_1439_, v___x_1441_);
v___x_1443_ = lean_obj_once(&l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__6, &l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__6_once, _init_l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__6);
v___x_1444_ = ((lean_object*)(l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__7));
v___x_1445_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1445_, 0, v___x_1444_);
lean_ctor_set(v___x_1445_, 1, v___x_1442_);
v___x_1446_ = ((lean_object*)(l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__8));
v___x_1447_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1447_, 0, v___x_1445_);
lean_ctor_set(v___x_1447_, 1, v___x_1446_);
v___x_1448_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1448_, 0, v___x_1443_);
lean_ctor_set(v___x_1448_, 1, v___x_1447_);
v___x_1449_ = 0;
v___x_1450_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1450_, 0, v___x_1448_);
lean_ctor_set_uint8(v___x_1450_, sizeof(void*)*1, v___x_1449_);
return v___x_1450_;
}
else
{
lean_object* v___x_1440_; 
v___x_1440_ = ((lean_object*)(l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__1));
return v___x_1440_;
}
}
}
static lean_object* _init_l_Lean_Level_Canonical_instReprNode_repr___redArg___closed__4(void){
_start:
{
lean_object* v___x_1460_; lean_object* v___x_1461_; 
v___x_1460_ = lean_unsigned_to_nat(9u);
v___x_1461_ = lean_nat_to_int(v___x_1460_);
return v___x_1461_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instReprNode_repr___redArg(lean_object* v_x_1462_){
_start:
{
lean_object* v_const_1463_; lean_object* v_var_1464_; lean_object* v___x_1466_; uint8_t v_isShared_1467_; uint8_t v_isSharedCheck_1498_; 
v_const_1463_ = lean_ctor_get(v_x_1462_, 0);
v_var_1464_ = lean_ctor_get(v_x_1462_, 1);
v_isSharedCheck_1498_ = !lean_is_exclusive(v_x_1462_);
if (v_isSharedCheck_1498_ == 0)
{
v___x_1466_ = v_x_1462_;
v_isShared_1467_ = v_isSharedCheck_1498_;
goto v_resetjp_1465_;
}
else
{
lean_inc(v_var_1464_);
lean_inc(v_const_1463_);
lean_dec(v_x_1462_);
v___x_1466_ = lean_box(0);
v_isShared_1467_ = v_isSharedCheck_1498_;
goto v_resetjp_1465_;
}
v_resetjp_1465_:
{
lean_object* v___x_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; lean_object* v___x_1474_; 
v___x_1468_ = ((lean_object*)(l_Lean_instReprLevelMVarId_repr___redArg___closed__5));
v___x_1469_ = ((lean_object*)(l_Lean_Level_Canonical_instReprNode_repr___redArg___closed__3));
v___x_1470_ = lean_obj_once(&l_Lean_Level_Canonical_instReprNode_repr___redArg___closed__4, &l_Lean_Level_Canonical_instReprNode_repr___redArg___closed__4_once, _init_l_Lean_Level_Canonical_instReprNode_repr___redArg___closed__4);
v___x_1471_ = l_Nat_reprFast(v_const_1463_);
lean_dec(v_const_1463_);
v___x_1472_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1472_, 0, v___x_1471_);
if (v_isShared_1467_ == 0)
{
lean_ctor_set_tag(v___x_1466_, 4);
lean_ctor_set(v___x_1466_, 1, v___x_1472_);
lean_ctor_set(v___x_1466_, 0, v___x_1470_);
v___x_1474_ = v___x_1466_;
goto v_reusejp_1473_;
}
else
{
lean_object* v_reuseFailAlloc_1497_; 
v_reuseFailAlloc_1497_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1497_, 0, v___x_1470_);
lean_ctor_set(v_reuseFailAlloc_1497_, 1, v___x_1472_);
v___x_1474_ = v_reuseFailAlloc_1497_;
goto v_reusejp_1473_;
}
v_reusejp_1473_:
{
uint8_t v___x_1475_; lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; lean_object* v___x_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; lean_object* v___x_1492_; lean_object* v___x_1493_; lean_object* v___x_1494_; lean_object* v___x_1495_; lean_object* v___x_1496_; 
v___x_1475_ = 0;
v___x_1476_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1476_, 0, v___x_1474_);
lean_ctor_set_uint8(v___x_1476_, sizeof(void*)*1, v___x_1475_);
v___x_1477_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1477_, 0, v___x_1469_);
lean_ctor_set(v___x_1477_, 1, v___x_1476_);
v___x_1478_ = ((lean_object*)(l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__6));
v___x_1479_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1479_, 0, v___x_1477_);
lean_ctor_set(v___x_1479_, 1, v___x_1478_);
v___x_1480_ = lean_box(1);
v___x_1481_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1481_, 0, v___x_1479_);
lean_ctor_set(v___x_1481_, 1, v___x_1480_);
v___x_1482_ = ((lean_object*)(l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__1));
v___x_1483_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1483_, 0, v___x_1481_);
lean_ctor_set(v___x_1483_, 1, v___x_1482_);
v___x_1484_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1484_, 0, v___x_1483_);
lean_ctor_set(v___x_1484_, 1, v___x_1468_);
v___x_1485_ = lean_obj_once(&l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__4, &l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__4_once, _init_l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__4);
v___x_1486_ = l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg(v_var_1464_);
v___x_1487_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1487_, 0, v___x_1485_);
lean_ctor_set(v___x_1487_, 1, v___x_1486_);
v___x_1488_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1488_, 0, v___x_1487_);
lean_ctor_set_uint8(v___x_1488_, sizeof(void*)*1, v___x_1475_);
v___x_1489_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1489_, 0, v___x_1484_);
lean_ctor_set(v___x_1489_, 1, v___x_1488_);
v___x_1490_ = lean_obj_once(&l_Lean_instReprLevelMVarId_repr___redArg___closed__10, &l_Lean_instReprLevelMVarId_repr___redArg___closed__10_once, _init_l_Lean_instReprLevelMVarId_repr___redArg___closed__10);
v___x_1491_ = ((lean_object*)(l_Lean_instReprLevelMVarId_repr___redArg___closed__11));
v___x_1492_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1492_, 0, v___x_1491_);
lean_ctor_set(v___x_1492_, 1, v___x_1489_);
v___x_1493_ = ((lean_object*)(l_Lean_instReprLevelMVarId_repr___redArg___closed__12));
v___x_1494_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1494_, 0, v___x_1492_);
lean_ctor_set(v___x_1494_, 1, v___x_1493_);
v___x_1495_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1495_, 0, v___x_1490_);
lean_ctor_set(v___x_1495_, 1, v___x_1494_);
v___x_1496_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1496_, 0, v___x_1495_);
lean_ctor_set_uint8(v___x_1496_, sizeof(void*)*1, v___x_1475_);
return v___x_1496_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instReprNode_repr(lean_object* v_x_1499_, lean_object* v_prec_1500_){
_start:
{
lean_object* v___x_1501_; 
v___x_1501_ = l_Lean_Level_Canonical_instReprNode_repr___redArg(v_x_1499_);
return v___x_1501_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instReprNode_repr___boxed(lean_object* v_x_1502_, lean_object* v_prec_1503_){
_start:
{
lean_object* v_res_1504_; 
v_res_1504_ = l_Lean_Level_Canonical_instReprNode_repr(v_x_1502_, v_prec_1503_);
lean_dec(v_prec_1503_);
return v_res_1504_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0(lean_object* v_a_1505_, lean_object* v_n_1506_){
_start:
{
lean_object* v___x_1507_; 
v___x_1507_ = l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg(v_a_1505_);
return v___x_1507_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___boxed(lean_object* v_a_1508_, lean_object* v_n_1509_){
_start:
{
lean_object* v_res_1510_; 
v_res_1510_ = l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0(v_a_1508_, v_n_1509_);
lean_dec(v_n_1509_);
return v_res_1510_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_instBEqNode___lam__0(lean_object* v___x_1518_, lean_object* v_n_u2081_1519_, lean_object* v_n_u2082_1520_){
_start:
{
lean_object* v_const_1521_; lean_object* v_var_1522_; lean_object* v_const_1523_; lean_object* v_var_1524_; uint8_t v___x_1525_; 
v_const_1521_ = lean_ctor_get(v_n_u2081_1519_, 0);
lean_inc(v_const_1521_);
v_var_1522_ = lean_ctor_get(v_n_u2081_1519_, 1);
lean_inc(v_var_1522_);
lean_dec_ref(v_n_u2081_1519_);
v_const_1523_ = lean_ctor_get(v_n_u2082_1520_, 0);
lean_inc(v_const_1523_);
v_var_1524_ = lean_ctor_get(v_n_u2082_1520_, 1);
lean_inc(v_var_1524_);
lean_dec_ref(v_n_u2082_1520_);
v___x_1525_ = lean_nat_dec_eq(v_const_1521_, v_const_1523_);
lean_dec(v_const_1523_);
lean_dec(v_const_1521_);
if (v___x_1525_ == 0)
{
lean_dec(v_var_1524_);
lean_dec(v_var_1522_);
lean_dec_ref(v___x_1518_);
return v___x_1525_;
}
else
{
uint8_t v___x_1526_; 
v___x_1526_ = l_List_beq___redArg(v___x_1518_, v_var_1522_, v_var_1524_);
return v___x_1526_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instBEqNode___lam__0___boxed(lean_object* v___x_1527_, lean_object* v_n_u2081_1528_, lean_object* v_n_u2082_1529_){
_start:
{
uint8_t v_res_1530_; lean_object* v_r_1531_; 
v_res_1530_ = l_Lean_Level_Canonical_instBEqNode___lam__0(v___x_1527_, v_n_u2081_1528_, v_n_u2082_1529_);
v_r_1531_ = lean_box(v_res_1530_);
return v_r_1531_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_instOrdNode___lam__0(lean_object* v_n_u2081_1535_, lean_object* v_n_u2082_1536_){
_start:
{
lean_object* v_const_1537_; lean_object* v_var_1538_; lean_object* v_const_1539_; lean_object* v_var_1540_; uint8_t v___x_1541_; 
v_const_1537_ = lean_ctor_get(v_n_u2081_1535_, 0);
lean_inc(v_const_1537_);
v_var_1538_ = lean_ctor_get(v_n_u2081_1535_, 1);
lean_inc(v_var_1538_);
lean_dec_ref(v_n_u2081_1535_);
v_const_1539_ = lean_ctor_get(v_n_u2082_1536_, 0);
lean_inc(v_const_1539_);
v_var_1540_ = lean_ctor_get(v_n_u2082_1536_, 1);
lean_inc(v_var_1540_);
lean_dec_ref(v_n_u2082_1536_);
v___x_1541_ = lean_nat_dec_lt(v_const_1537_, v_const_1539_);
if (v___x_1541_ == 0)
{
uint8_t v___x_1542_; 
v___x_1542_ = lean_nat_dec_eq(v_const_1537_, v_const_1539_);
lean_dec(v_const_1539_);
lean_dec(v_const_1537_);
if (v___x_1542_ == 0)
{
uint8_t v___x_1543_; 
lean_dec(v_var_1540_);
lean_dec(v_var_1538_);
v___x_1543_ = 2;
return v___x_1543_;
}
else
{
lean_object* v___x_1544_; uint8_t v___x_1545_; 
v___x_1544_ = ((lean_object*)(l_Lean_Level_Canonical_instOrdVarNode___closed__0));
v___x_1545_ = l_List_compareLex___redArg(v___x_1544_, v_var_1538_, v_var_1540_);
return v___x_1545_;
}
}
else
{
uint8_t v___x_1546_; 
lean_dec(v_var_1540_);
lean_dec(v_const_1539_);
lean_dec(v_var_1538_);
lean_dec(v_const_1537_);
v___x_1546_ = 0;
return v___x_1546_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instOrdNode___lam__0___boxed(lean_object* v_n_u2081_1547_, lean_object* v_n_u2082_1548_){
_start:
{
uint8_t v_res_1549_; lean_object* v_r_1550_; 
v_res_1549_ = l_Lean_Level_Canonical_instOrdNode___lam__0(v_n_u2081_1547_, v_n_u2082_1548_);
v_r_1550_ = lean_box(v_res_1549_);
return v_r_1550_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_Node_isEmpty(lean_object* v_n_1553_){
_start:
{
lean_object* v_const_1554_; lean_object* v_var_1555_; lean_object* v___x_1556_; uint8_t v___x_1557_; 
v_const_1554_ = lean_ctor_get(v_n_1553_, 0);
v_var_1555_ = lean_ctor_get(v_n_1553_, 1);
v___x_1556_ = lean_unsigned_to_nat(0u);
v___x_1557_ = lean_nat_dec_eq(v_const_1554_, v___x_1556_);
if (v___x_1557_ == 0)
{
return v___x_1557_;
}
else
{
uint8_t v___x_1558_; 
v___x_1558_ = l_List_isEmpty___redArg(v_var_1555_);
return v___x_1558_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_Node_isEmpty___boxed(lean_object* v_n_1559_){
_start:
{
uint8_t v_res_1560_; lean_object* v_r_1561_; 
v_res_1560_ = l_Lean_Level_Canonical_Node_isEmpty(v_n_1559_);
lean_dec_ref(v_n_1559_);
v_r_1561_ = lean_box(v_res_1560_);
return v_r_1561_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_subset___redArg(lean_object* v_cmp_1562_, lean_object* v_x_1563_, lean_object* v_x_1564_){
_start:
{
if (!lean_is_scalar(v_x_1563_))
{
if (!lean_is_scalar(v_x_1564_))
{
lean_object* v_head_1567_; lean_object* v_tail_1568_; lean_object* v_head_1569_; lean_object* v_tail_1570_; lean_object* v___x_1571_; uint8_t v___x_1572_; 
v_head_1567_ = lean_ctor_get(v_x_1563_, 0);
v_tail_1568_ = lean_ctor_get(v_x_1563_, 1);
v_head_1569_ = lean_ctor_get(v_x_1564_, 0);
lean_inc(v_head_1569_);
v_tail_1570_ = lean_ctor_get(v_x_1564_, 1);
lean_inc(v_tail_1570_);
lean_dec_ref_known(v_x_1564_, 2);
lean_inc_ref(v_cmp_1562_);
lean_inc(v_head_1567_);
v___x_1571_ = lean_apply_2(v_cmp_1562_, v_head_1567_, v_head_1569_);
v___x_1572_ = lean_unbox(v___x_1571_);
switch(v___x_1572_)
{
case 0:
{
uint8_t v___x_1573_; 
lean_dec(v_tail_1570_);
lean_dec_ref_known(v_x_1563_, 2);
lean_dec_ref(v_cmp_1562_);
v___x_1573_ = 0;
return v___x_1573_;
}
case 1:
{
lean_inc(v_tail_1568_);
lean_dec_ref_known(v_x_1563_, 2);
v_x_1563_ = v_tail_1568_;
v_x_1564_ = v_tail_1570_;
goto _start;
}
case 2:
{
v_x_1564_ = v_tail_1570_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_1566_; 
lean_dec_ref_known(v_x_1563_, 2);
lean_dec_ref(v_cmp_1562_);
v___x_1566_ = 0;
return v___x_1566_;
}
}
else
{
uint8_t v___x_1565_; 
lean_dec(v_x_1564_);
lean_dec_ref(v_cmp_1562_);
v___x_1565_ = 1;
return v___x_1565_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_subset___redArg___boxed(lean_object* v_cmp_1576_, lean_object* v_x_1577_, lean_object* v_x_1578_){
_start:
{
uint8_t v_res_1579_; lean_object* v_r_1580_; 
v_res_1579_ = l_Lean_Level_Canonical_subset___redArg(v_cmp_1576_, v_x_1577_, v_x_1578_);
v_r_1580_ = lean_box(v_res_1579_);
return v_r_1580_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_subset(lean_object* v_00_u03b1_1581_, lean_object* v_cmp_1582_, lean_object* v_x_1583_, lean_object* v_x_1584_){
_start:
{
uint8_t v___x_1585_; 
v___x_1585_ = l_Lean_Level_Canonical_subset___redArg(v_cmp_1582_, v_x_1583_, v_x_1584_);
return v___x_1585_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_subset___boxed(lean_object* v_00_u03b1_1586_, lean_object* v_cmp_1587_, lean_object* v_x_1588_, lean_object* v_x_1589_){
_start:
{
uint8_t v_res_1590_; lean_object* v_r_1591_; 
v_res_1590_ = l_Lean_Level_Canonical_subset(v_00_u03b1_1586_, v_cmp_1587_, v_x_1588_, v_x_1589_);
v_r_1591_ = lean_box(v_res_1590_);
return v_r_1591_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_orderedInsert___redArg(lean_object* v_cmp_1592_, lean_object* v_a_1593_, lean_object* v_x_1594_){
_start:
{
if (!lean_is_scalar(v_x_1594_))
{
lean_object* v_head_1597_; lean_object* v_tail_1598_; lean_object* v___x_1599_; uint8_t v___x_1600_; 
v_head_1597_ = lean_ctor_get(v_x_1594_, 0);
v_tail_1598_ = lean_ctor_get(v_x_1594_, 1);
lean_inc_ref(v_cmp_1592_);
lean_inc(v_head_1597_);
lean_inc(v_a_1593_);
v___x_1599_ = lean_apply_2(v_cmp_1592_, v_a_1593_, v_head_1597_);
v___x_1600_ = lean_unbox(v___x_1599_);
switch(v___x_1600_)
{
case 0:
{
lean_object* v___x_1601_; lean_object* v___x_1602_; 
lean_dec_ref(v_cmp_1592_);
v___x_1601_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1601_, 0, v_a_1593_);
lean_ctor_set(v___x_1601_, 1, v_x_1594_);
v___x_1602_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1602_, 0, v___x_1601_);
return v___x_1602_;
}
case 1:
{
lean_object* v___x_1603_; 
lean_dec_ref_known(v_x_1594_, 2);
lean_dec(v_a_1593_);
lean_dec_ref(v_cmp_1592_);
v___x_1603_ = lean_box(0);
return v___x_1603_;
}
case 2:
{
lean_object* v___x_1605_; uint8_t v_isShared_1606_; uint8_t v_isSharedCheck_1619_; 
lean_inc(v_tail_1598_);
lean_inc(v_head_1597_);
v_isSharedCheck_1619_ = !lean_is_exclusive(v_x_1594_);
if (v_isSharedCheck_1619_ == 0)
{
lean_object* v_unused_1620_; lean_object* v_unused_1621_; 
v_unused_1620_ = lean_ctor_get(v_x_1594_, 1);
lean_dec(v_unused_1620_);
v_unused_1621_ = lean_ctor_get(v_x_1594_, 0);
lean_dec(v_unused_1621_);
v___x_1605_ = v_x_1594_;
v_isShared_1606_ = v_isSharedCheck_1619_;
goto v_resetjp_1604_;
}
else
{
lean_dec(v_x_1594_);
v___x_1605_ = lean_box(0);
v_isShared_1606_ = v_isSharedCheck_1619_;
goto v_resetjp_1604_;
}
v_resetjp_1604_:
{
lean_object* v___x_1607_; 
v___x_1607_ = l_Lean_Level_Canonical_orderedInsert___redArg(v_cmp_1592_, v_a_1593_, v_tail_1598_);
if (!lean_is_scalar(v___x_1607_))
{
lean_object* v_val_1608_; lean_object* v___x_1610_; uint8_t v_isShared_1611_; uint8_t v_isSharedCheck_1618_; 
v_val_1608_ = lean_ctor_get(v___x_1607_, 0);
v_isSharedCheck_1618_ = !lean_is_exclusive(v___x_1607_);
if (v_isSharedCheck_1618_ == 0)
{
v___x_1610_ = v___x_1607_;
v_isShared_1611_ = v_isSharedCheck_1618_;
goto v_resetjp_1609_;
}
else
{
lean_inc(v_val_1608_);
lean_dec(v___x_1607_);
v___x_1610_ = lean_box(0);
v_isShared_1611_ = v_isSharedCheck_1618_;
goto v_resetjp_1609_;
}
v_resetjp_1609_:
{
lean_object* v___x_1613_; 
if (v_isShared_1606_ == 0)
{
lean_ctor_set(v___x_1605_, 1, v_val_1608_);
v___x_1613_ = v___x_1605_;
goto v_reusejp_1612_;
}
else
{
lean_object* v_reuseFailAlloc_1617_; 
v_reuseFailAlloc_1617_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1617_, 0, v_head_1597_);
lean_ctor_set(v_reuseFailAlloc_1617_, 1, v_val_1608_);
v___x_1613_ = v_reuseFailAlloc_1617_;
goto v_reusejp_1612_;
}
v_reusejp_1612_:
{
lean_object* v___x_1615_; 
if (v_isShared_1611_ == 0)
{
lean_ctor_set(v___x_1610_, 0, v___x_1613_);
v___x_1615_ = v___x_1610_;
goto v_reusejp_1614_;
}
else
{
lean_object* v_reuseFailAlloc_1616_; 
v_reuseFailAlloc_1616_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1616_, 0, v___x_1613_);
v___x_1615_ = v_reuseFailAlloc_1616_;
goto v_reusejp_1614_;
}
v_reusejp_1614_:
{
return v___x_1615_;
}
}
}
}
else
{
lean_del_object(v___x_1605_);
lean_dec(v_head_1597_);
return v___x_1607_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_1595_; lean_object* v___x_1596_; 
lean_dec_ref(v_cmp_1592_);
v___x_1595_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1595_, 0, v_a_1593_);
lean_ctor_set(v___x_1595_, 1, v_x_1594_);
v___x_1596_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1596_, 0, v___x_1595_);
return v___x_1596_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_orderedInsert(lean_object* v_00_u03b1_1622_, lean_object* v_cmp_1623_, lean_object* v_a_1624_, lean_object* v_x_1625_){
_start:
{
lean_object* v___x_1626_; 
v___x_1626_ = l_Lean_Level_Canonical_orderedInsert___redArg(v_cmp_1623_, v_a_1624_, v_x_1625_);
return v___x_1626_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instBEqNormLevel___lam__0(lean_object* v___x_1627_, lean_object* v_l_u2081_1628_, lean_object* v___x_1629_, lean_object* v___x_1630_, lean_object* v___x_1631_, lean_object* v_a_1632_, lean_object* v_b_1633_, lean_object* v_acc_1634_){
_start:
{
lean_object* v___x_1635_; lean_object* v___x_1636_; uint8_t v___x_1637_; 
v___x_1635_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(v___x_1627_, v_l_u2081_1628_, v_a_1632_);
v___x_1636_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1636_, 0, v_b_1633_);
v___x_1637_ = l_instBEqOption_beq___redArg(v___x_1629_, v___x_1635_, v___x_1636_);
if (v___x_1637_ == 0)
{
lean_object* v___x_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; lean_object* v___x_1641_; 
lean_dec_ref(v___x_1631_);
v___x_1638_ = lean_box(v___x_1637_);
v___x_1639_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1639_, 0, v___x_1638_);
v___x_1640_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1640_, 0, v___x_1639_);
lean_ctor_set(v___x_1640_, 1, v___x_1630_);
v___x_1641_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1641_, 0, v___x_1640_);
return v___x_1641_;
}
else
{
lean_object* v___x_1642_; 
v___x_1642_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1642_, 0, v___x_1631_);
return v___x_1642_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instBEqNormLevel___lam__0___boxed(lean_object* v___x_1643_, lean_object* v_l_u2081_1644_, lean_object* v___x_1645_, lean_object* v___x_1646_, lean_object* v___x_1647_, lean_object* v_a_1648_, lean_object* v_b_1649_, lean_object* v_acc_1650_){
_start:
{
lean_object* v_res_1651_; 
v_res_1651_ = l_Lean_Level_Canonical_instBEqNormLevel___lam__0(v___x_1643_, v_l_u2081_1644_, v___x_1645_, v___x_1646_, v___x_1647_, v_a_1648_, v_b_1649_, v_acc_1650_);
lean_dec_ref(v_acc_1650_);
return v_res_1651_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instBEqNormLevel___lam__1(lean_object* v___x_1652_, lean_object* v_l_u2082_1653_, lean_object* v___x_1654_, lean_object* v___x_1655_, lean_object* v___x_1656_, lean_object* v_a_1657_, lean_object* v_b_1658_, lean_object* v_acc_1659_){
_start:
{
lean_object* v___x_1660_; lean_object* v___x_1661_; uint8_t v___x_1662_; 
v___x_1660_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(v___x_1652_, v_l_u2082_1653_, v_a_1657_);
v___x_1661_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1661_, 0, v_b_1658_);
v___x_1662_ = l_instBEqOption_beq___redArg(v___x_1654_, v___x_1660_, v___x_1661_);
if (v___x_1662_ == 0)
{
lean_object* v___x_1663_; lean_object* v___x_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; 
lean_dec_ref(v___x_1656_);
v___x_1663_ = lean_box(v___x_1662_);
v___x_1664_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1664_, 0, v___x_1663_);
v___x_1665_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1665_, 0, v___x_1664_);
lean_ctor_set(v___x_1665_, 1, v___x_1655_);
v___x_1666_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1666_, 0, v___x_1665_);
return v___x_1666_;
}
else
{
lean_object* v___x_1667_; 
v___x_1667_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1667_, 0, v___x_1656_);
return v___x_1667_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instBEqNormLevel___lam__1___boxed(lean_object* v___x_1668_, lean_object* v_l_u2082_1669_, lean_object* v___x_1670_, lean_object* v___x_1671_, lean_object* v___x_1672_, lean_object* v_a_1673_, lean_object* v_b_1674_, lean_object* v_acc_1675_){
_start:
{
lean_object* v_res_1676_; 
v_res_1676_ = l_Lean_Level_Canonical_instBEqNormLevel___lam__1(v___x_1668_, v_l_u2082_1669_, v___x_1670_, v___x_1671_, v___x_1672_, v_a_1673_, v_b_1674_, v_acc_1675_);
lean_dec_ref(v_acc_1675_);
return v_res_1676_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_instBEqNormLevel___lam__2(lean_object* v___x_1701_, lean_object* v_l_u2081_1702_, lean_object* v_l_u2082_1703_){
_start:
{
lean_object* v___y_1705_; lean_object* v___y_1719_; lean_object* v___x_1724_; lean_object* v___x_1725_; lean_object* v___x_1726_; lean_object* v___x_1727_; lean_object* v___f_1728_; lean_object* v___x_1729_; lean_object* v_a_1730_; 
v___x_1724_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__0));
v___x_1725_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__10));
v___x_1726_ = lean_box(0);
v___x_1727_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__11));
lean_inc_ref(v___x_1701_);
lean_inc(v_l_u2082_1703_);
v___f_1728_ = lean_alloc_closure((void*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__1___boxed), 8, 5);
lean_closure_set(v___f_1728_, 0, v___x_1724_);
lean_closure_set(v___f_1728_, 1, v_l_u2082_1703_);
lean_closure_set(v___f_1728_, 2, v___x_1701_);
lean_closure_set(v___f_1728_, 3, v___x_1726_);
lean_closure_set(v___f_1728_, 4, v___x_1727_);
lean_inc(v_l_u2081_1702_);
v___x_1729_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v___x_1725_, v___f_1728_, v___x_1727_, v_l_u2081_1702_);
v_a_1730_ = lean_ctor_get(v___x_1729_, 0);
lean_inc(v_a_1730_);
lean_dec(v___x_1729_);
v___y_1719_ = v_a_1730_;
goto v___jp_1718_;
v___jp_1704_:
{
lean_object* v_fst_1706_; 
v_fst_1706_ = lean_ctor_get(v___y_1705_, 0);
lean_inc(v_fst_1706_);
lean_dec_ref(v___y_1705_);
if (!lean_is_scalar(v_fst_1706_))
{
lean_object* v_val_1708_; uint8_t v___x_1709_; 
v_val_1708_ = lean_ctor_get(v_fst_1706_, 0);
lean_inc(v_val_1708_);
lean_dec_ref_known(v_fst_1706_, 1);
v___x_1709_ = lean_unbox(v_val_1708_);
lean_dec(v_val_1708_);
return v___x_1709_;
}
else
{
uint8_t v___x_1707_; 
v___x_1707_ = 1;
return v___x_1707_;
}
}
v___jp_1710_:
{
lean_object* v___x_1711_; lean_object* v___x_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; lean_object* v___f_1715_; lean_object* v___x_1716_; lean_object* v_a_1717_; 
v___x_1711_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__0));
v___x_1712_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__10));
v___x_1713_ = lean_box(0);
v___x_1714_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__11));
v___f_1715_ = lean_alloc_closure((void*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__0___boxed), 8, 5);
lean_closure_set(v___f_1715_, 0, v___x_1711_);
lean_closure_set(v___f_1715_, 1, v_l_u2081_1702_);
lean_closure_set(v___f_1715_, 2, v___x_1701_);
lean_closure_set(v___f_1715_, 3, v___x_1713_);
lean_closure_set(v___f_1715_, 4, v___x_1714_);
v___x_1716_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v___x_1712_, v___f_1715_, v___x_1714_, v_l_u2082_1703_);
v_a_1717_ = lean_ctor_get(v___x_1716_, 0);
lean_inc(v_a_1717_);
lean_dec(v___x_1716_);
v___y_1705_ = v_a_1717_;
goto v___jp_1704_;
}
v___jp_1718_:
{
lean_object* v_fst_1720_; 
v_fst_1720_ = lean_ctor_get(v___y_1719_, 0);
lean_inc(v_fst_1720_);
lean_dec_ref(v___y_1719_);
if (!lean_is_scalar(v_fst_1720_))
{
lean_object* v_val_1721_; uint8_t v___x_1722_; 
v_val_1721_ = lean_ctor_get(v_fst_1720_, 0);
lean_inc(v_val_1721_);
lean_dec_ref_known(v_fst_1720_, 1);
v___x_1722_ = lean_unbox(v_val_1721_);
if (v___x_1722_ == 0)
{
uint8_t v___x_1723_; 
lean_dec(v_l_u2082_1703_);
lean_dec(v_l_u2081_1702_);
lean_dec_ref(v___x_1701_);
v___x_1723_ = lean_unbox(v_val_1721_);
lean_dec(v_val_1721_);
return v___x_1723_;
}
else
{
lean_dec(v_val_1721_);
goto v___jp_1710_;
}
}
else
{
goto v___jp_1710_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instBEqNormLevel___lam__2___boxed(lean_object* v___x_1731_, lean_object* v_l_u2081_1732_, lean_object* v_l_u2082_1733_){
_start:
{
uint8_t v_res_1734_; lean_object* v_r_1735_; 
v_res_1734_ = l_Lean_Level_Canonical_instBEqNormLevel___lam__2(v___x_1731_, v_l_u2081_1732_, v_l_u2082_1733_);
v_r_1735_ = lean_box(v_res_1734_);
return v_r_1735_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_VarNode_addVar(lean_object* v_v_1739_, lean_object* v_k_1740_, lean_object* v_x_1741_){
_start:
{
if (!lean_is_scalar(v_x_1741_))
{
lean_object* v_head_1744_; lean_object* v_tail_1745_; lean_object* v___y_1747_; lean_object* v_var_1750_; lean_object* v_offset_1751_; uint8_t v___x_1752_; 
v_head_1744_ = lean_ctor_get(v_x_1741_, 0);
lean_inc(v_head_1744_);
v_tail_1745_ = lean_ctor_get(v_x_1741_, 1);
v_var_1750_ = lean_ctor_get(v_head_1744_, 0);
v_offset_1751_ = lean_ctor_get(v_head_1744_, 1);
v___x_1752_ = l_Lean_Name_cmp(v_v_1739_, v_var_1750_);
switch(v___x_1752_)
{
case 0:
{
lean_object* v___x_1754_; uint8_t v_isShared_1755_; uint8_t v_isSharedCheck_1760_; 
v_isSharedCheck_1760_ = !lean_is_exclusive(v_head_1744_);
if (v_isSharedCheck_1760_ == 0)
{
lean_object* v_unused_1761_; lean_object* v_unused_1762_; 
v_unused_1761_ = lean_ctor_get(v_head_1744_, 1);
lean_dec(v_unused_1761_);
v_unused_1762_ = lean_ctor_get(v_head_1744_, 0);
lean_dec(v_unused_1762_);
v___x_1754_ = v_head_1744_;
v_isShared_1755_ = v_isSharedCheck_1760_;
goto v_resetjp_1753_;
}
else
{
lean_dec(v_head_1744_);
v___x_1754_ = lean_box(0);
v_isShared_1755_ = v_isSharedCheck_1760_;
goto v_resetjp_1753_;
}
v_resetjp_1753_:
{
lean_object* v___x_1757_; 
if (v_isShared_1755_ == 0)
{
lean_ctor_set(v___x_1754_, 1, v_k_1740_);
lean_ctor_set(v___x_1754_, 0, v_v_1739_);
v___x_1757_ = v___x_1754_;
goto v_reusejp_1756_;
}
else
{
lean_object* v_reuseFailAlloc_1759_; 
v_reuseFailAlloc_1759_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1759_, 0, v_v_1739_);
lean_ctor_set(v_reuseFailAlloc_1759_, 1, v_k_1740_);
v___x_1757_ = v_reuseFailAlloc_1759_;
goto v_reusejp_1756_;
}
v_reusejp_1756_:
{
lean_object* v___x_1758_; 
v___x_1758_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1758_, 0, v___x_1757_);
lean_ctor_set(v___x_1758_, 1, v_x_1741_);
return v___x_1758_;
}
}
}
case 1:
{
uint8_t v___x_1763_; 
lean_inc(v_offset_1751_);
lean_inc(v_tail_1745_);
lean_dec_ref_known(v_x_1741_, 2);
lean_dec(v_head_1744_);
v___x_1763_ = lean_nat_dec_le(v_offset_1751_, v_k_1740_);
if (v___x_1763_ == 0)
{
lean_dec(v_k_1740_);
v___y_1747_ = v_offset_1751_;
goto v___jp_1746_;
}
else
{
lean_dec(v_offset_1751_);
v___y_1747_ = v_k_1740_;
goto v___jp_1746_;
}
}
case 2:
{
lean_object* v___x_1765_; uint8_t v_isShared_1766_; uint8_t v_isSharedCheck_1771_; 
lean_inc(v_tail_1745_);
v_isSharedCheck_1771_ = !lean_is_exclusive(v_x_1741_);
if (v_isSharedCheck_1771_ == 0)
{
lean_object* v_unused_1772_; lean_object* v_unused_1773_; 
v_unused_1772_ = lean_ctor_get(v_x_1741_, 1);
lean_dec(v_unused_1772_);
v_unused_1773_ = lean_ctor_get(v_x_1741_, 0);
lean_dec(v_unused_1773_);
v___x_1765_ = v_x_1741_;
v_isShared_1766_ = v_isSharedCheck_1771_;
goto v_resetjp_1764_;
}
else
{
lean_dec(v_x_1741_);
v___x_1765_ = lean_box(0);
v_isShared_1766_ = v_isSharedCheck_1771_;
goto v_resetjp_1764_;
}
v_resetjp_1764_:
{
lean_object* v___x_1767_; lean_object* v___x_1769_; 
v___x_1767_ = l_Lean_Level_Canonical_VarNode_addVar(v_v_1739_, v_k_1740_, v_tail_1745_);
if (v_isShared_1766_ == 0)
{
lean_ctor_set(v___x_1765_, 1, v___x_1767_);
v___x_1769_ = v___x_1765_;
goto v_reusejp_1768_;
}
else
{
lean_object* v_reuseFailAlloc_1770_; 
v_reuseFailAlloc_1770_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1770_, 0, v_head_1744_);
lean_ctor_set(v_reuseFailAlloc_1770_, 1, v___x_1767_);
v___x_1769_ = v_reuseFailAlloc_1770_;
goto v_reusejp_1768_;
}
v_reusejp_1768_:
{
return v___x_1769_;
}
}
}
default: LEAN_UNREACHABLE();
}
v___jp_1746_:
{
lean_object* v___x_1748_; lean_object* v___x_1749_; 
v___x_1748_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1748_, 0, v_v_1739_);
lean_ctor_set(v___x_1748_, 1, v___y_1747_);
v___x_1749_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1749_, 0, v___x_1748_);
lean_ctor_set(v___x_1749_, 1, v_tail_1745_);
return v___x_1749_;
}
}
else
{
lean_object* v___x_1742_; lean_object* v___x_1743_; 
v___x_1742_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1742_, 0, v_v_1739_);
lean_ctor_set(v___x_1742_, 1, v_k_1740_);
v___x_1743_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1743_, 0, v___x_1742_);
lean_ctor_set(v___x_1743_, 1, v_x_1741_);
return v___x_1743_;
}
}
}
LEAN_EXPORT uint8_t l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0(lean_object* v_x_1774_, lean_object* v_x_1775_){
_start:
{
if (!lean_is_scalar(v_x_1774_))
{
if (!lean_is_scalar(v_x_1775_))
{
lean_object* v_head_1779_; lean_object* v_tail_1780_; lean_object* v_head_1781_; lean_object* v_tail_1782_; uint8_t v___x_1783_; 
v_head_1779_ = lean_ctor_get(v_x_1774_, 0);
v_tail_1780_ = lean_ctor_get(v_x_1774_, 1);
v_head_1781_ = lean_ctor_get(v_x_1775_, 0);
v_tail_1782_ = lean_ctor_get(v_x_1775_, 1);
v___x_1783_ = l_Lean_Name_cmp(v_head_1779_, v_head_1781_);
if (v___x_1783_ == 1)
{
v_x_1774_ = v_tail_1780_;
v_x_1775_ = v_tail_1782_;
goto _start;
}
else
{
return v___x_1783_;
}
}
else
{
uint8_t v___x_1778_; 
v___x_1778_ = 2;
return v___x_1778_;
}
}
else
{
if (!lean_is_scalar(v_x_1775_))
{
uint8_t v___x_1777_; 
v___x_1777_ = 0;
return v___x_1777_;
}
else
{
uint8_t v___x_1776_; 
v___x_1776_ = 1;
return v___x_1776_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0___boxed(lean_object* v_x_1785_, lean_object* v_x_1786_){
_start:
{
uint8_t v_res_1787_; lean_object* v_r_1788_; 
v_res_1787_ = l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0(v_x_1785_, v_x_1786_);
lean_dec(v_x_1786_);
lean_dec(v_x_1785_);
v_r_1788_ = lean_box(v_res_1787_);
return v_r_1788_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Lean_Level_Canonical_NormLevel_addVar_spec__1(lean_object* v_v_1789_, lean_object* v_k_1790_, lean_object* v_k_1791_, lean_object* v_t_1792_){
_start:
{
if (!lean_is_scalar(v_t_1792_))
{
lean_object* v_size_1793_; lean_object* v_k_1794_; lean_object* v_v_1795_; lean_object* v_l_1796_; lean_object* v_r_1797_; lean_object* v___x_1799_; uint8_t v_isShared_1800_; uint8_t v_isSharedCheck_1823_; 
v_size_1793_ = lean_ctor_get(v_t_1792_, 0);
v_k_1794_ = lean_ctor_get(v_t_1792_, 1);
v_v_1795_ = lean_ctor_get(v_t_1792_, 2);
v_l_1796_ = lean_ctor_get(v_t_1792_, 3);
v_r_1797_ = lean_ctor_get(v_t_1792_, 4);
v_isSharedCheck_1823_ = !lean_is_exclusive(v_t_1792_);
if (v_isSharedCheck_1823_ == 0)
{
v___x_1799_ = v_t_1792_;
v_isShared_1800_ = v_isSharedCheck_1823_;
goto v_resetjp_1798_;
}
else
{
lean_inc(v_r_1797_);
lean_inc(v_l_1796_);
lean_inc(v_v_1795_);
lean_inc(v_k_1794_);
lean_inc(v_size_1793_);
lean_dec(v_t_1792_);
v___x_1799_ = lean_box(0);
v_isShared_1800_ = v_isSharedCheck_1823_;
goto v_resetjp_1798_;
}
v_resetjp_1798_:
{
uint8_t v___x_1801_; 
v___x_1801_ = l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0(v_k_1791_, v_k_1794_);
switch(v___x_1801_)
{
case 0:
{
lean_object* v___x_1802_; lean_object* v___x_1804_; 
v___x_1802_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Lean_Level_Canonical_NormLevel_addVar_spec__1(v_v_1789_, v_k_1790_, v_k_1791_, v_l_1796_);
if (v_isShared_1800_ == 0)
{
lean_ctor_set(v___x_1799_, 3, v___x_1802_);
v___x_1804_ = v___x_1799_;
goto v_reusejp_1803_;
}
else
{
lean_object* v_reuseFailAlloc_1805_; 
v_reuseFailAlloc_1805_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1805_, 0, v_size_1793_);
lean_ctor_set(v_reuseFailAlloc_1805_, 1, v_k_1794_);
lean_ctor_set(v_reuseFailAlloc_1805_, 2, v_v_1795_);
lean_ctor_set(v_reuseFailAlloc_1805_, 3, v___x_1802_);
lean_ctor_set(v_reuseFailAlloc_1805_, 4, v_r_1797_);
v___x_1804_ = v_reuseFailAlloc_1805_;
goto v_reusejp_1803_;
}
v_reusejp_1803_:
{
return v___x_1804_;
}
}
case 1:
{
lean_object* v_const_1806_; lean_object* v_var_1807_; lean_object* v___x_1809_; uint8_t v_isShared_1810_; uint8_t v_isSharedCheck_1818_; 
lean_dec(v_k_1794_);
v_const_1806_ = lean_ctor_get(v_v_1795_, 0);
v_var_1807_ = lean_ctor_get(v_v_1795_, 1);
v_isSharedCheck_1818_ = !lean_is_exclusive(v_v_1795_);
if (v_isSharedCheck_1818_ == 0)
{
v___x_1809_ = v_v_1795_;
v_isShared_1810_ = v_isSharedCheck_1818_;
goto v_resetjp_1808_;
}
else
{
lean_inc(v_var_1807_);
lean_inc(v_const_1806_);
lean_dec(v_v_1795_);
v___x_1809_ = lean_box(0);
v_isShared_1810_ = v_isSharedCheck_1818_;
goto v_resetjp_1808_;
}
v_resetjp_1808_:
{
lean_object* v___x_1811_; lean_object* v___x_1813_; 
v___x_1811_ = l_Lean_Level_Canonical_VarNode_addVar(v_v_1789_, v_k_1790_, v_var_1807_);
if (v_isShared_1810_ == 0)
{
lean_ctor_set(v___x_1809_, 1, v___x_1811_);
v___x_1813_ = v___x_1809_;
goto v_reusejp_1812_;
}
else
{
lean_object* v_reuseFailAlloc_1817_; 
v_reuseFailAlloc_1817_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1817_, 0, v_const_1806_);
lean_ctor_set(v_reuseFailAlloc_1817_, 1, v___x_1811_);
v___x_1813_ = v_reuseFailAlloc_1817_;
goto v_reusejp_1812_;
}
v_reusejp_1812_:
{
lean_object* v___x_1815_; 
if (v_isShared_1800_ == 0)
{
lean_ctor_set(v___x_1799_, 2, v___x_1813_);
lean_ctor_set(v___x_1799_, 1, v_k_1791_);
v___x_1815_ = v___x_1799_;
goto v_reusejp_1814_;
}
else
{
lean_object* v_reuseFailAlloc_1816_; 
v_reuseFailAlloc_1816_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1816_, 0, v_size_1793_);
lean_ctor_set(v_reuseFailAlloc_1816_, 1, v_k_1791_);
lean_ctor_set(v_reuseFailAlloc_1816_, 2, v___x_1813_);
lean_ctor_set(v_reuseFailAlloc_1816_, 3, v_l_1796_);
lean_ctor_set(v_reuseFailAlloc_1816_, 4, v_r_1797_);
v___x_1815_ = v_reuseFailAlloc_1816_;
goto v_reusejp_1814_;
}
v_reusejp_1814_:
{
return v___x_1815_;
}
}
}
}
case 2:
{
lean_object* v___x_1819_; lean_object* v___x_1821_; 
v___x_1819_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Lean_Level_Canonical_NormLevel_addVar_spec__1(v_v_1789_, v_k_1790_, v_k_1791_, v_r_1797_);
if (v_isShared_1800_ == 0)
{
lean_ctor_set(v___x_1799_, 4, v___x_1819_);
v___x_1821_ = v___x_1799_;
goto v_reusejp_1820_;
}
else
{
lean_object* v_reuseFailAlloc_1822_; 
v_reuseFailAlloc_1822_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1822_, 0, v_size_1793_);
lean_ctor_set(v_reuseFailAlloc_1822_, 1, v_k_1794_);
lean_ctor_set(v_reuseFailAlloc_1822_, 2, v_v_1795_);
lean_ctor_set(v_reuseFailAlloc_1822_, 3, v_l_1796_);
lean_ctor_set(v_reuseFailAlloc_1822_, 4, v___x_1819_);
v___x_1821_ = v_reuseFailAlloc_1822_;
goto v_reusejp_1820_;
}
v_reusejp_1820_:
{
return v___x_1821_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_dec(v_k_1791_);
lean_dec(v_k_1790_);
lean_dec(v_v_1789_);
return v_t_1792_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_NormLevel_addVar(lean_object* v_v_1824_, lean_object* v_k_1825_, lean_object* v_path_x27_1826_, lean_object* v_s_1827_){
_start:
{
lean_object* v___x_1828_; 
v___x_1828_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Lean_Level_Canonical_NormLevel_addVar_spec__1(v_v_1824_, v_k_1825_, v_path_x27_1826_, v_s_1827_);
return v___x_1828_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg___lam__0(lean_object* v_v_1829_, lean_object* v_k_1830_, lean_object* v_x_1831_){
_start:
{
if (!lean_is_scalar(v_x_1831_))
{
lean_object* v_val_1838_; lean_object* v___x_1840_; uint8_t v_isShared_1841_; uint8_t v_isSharedCheck_1855_; 
v_val_1838_ = lean_ctor_get(v_x_1831_, 0);
v_isSharedCheck_1855_ = !lean_is_exclusive(v_x_1831_);
if (v_isSharedCheck_1855_ == 0)
{
v___x_1840_ = v_x_1831_;
v_isShared_1841_ = v_isSharedCheck_1855_;
goto v_resetjp_1839_;
}
else
{
lean_inc(v_val_1838_);
lean_dec(v_x_1831_);
v___x_1840_ = lean_box(0);
v_isShared_1841_ = v_isSharedCheck_1855_;
goto v_resetjp_1839_;
}
v_resetjp_1839_:
{
lean_object* v_const_1842_; lean_object* v_var_1843_; lean_object* v___x_1845_; uint8_t v_isShared_1846_; uint8_t v_isSharedCheck_1854_; 
v_const_1842_ = lean_ctor_get(v_val_1838_, 0);
v_var_1843_ = lean_ctor_get(v_val_1838_, 1);
v_isSharedCheck_1854_ = !lean_is_exclusive(v_val_1838_);
if (v_isSharedCheck_1854_ == 0)
{
v___x_1845_ = v_val_1838_;
v_isShared_1846_ = v_isSharedCheck_1854_;
goto v_resetjp_1844_;
}
else
{
lean_inc(v_var_1843_);
lean_inc(v_const_1842_);
lean_dec(v_val_1838_);
v___x_1845_ = lean_box(0);
v_isShared_1846_ = v_isSharedCheck_1854_;
goto v_resetjp_1844_;
}
v_resetjp_1844_:
{
lean_object* v___x_1847_; lean_object* v___x_1849_; 
v___x_1847_ = l_Lean_Level_Canonical_VarNode_addVar(v_v_1829_, v_k_1830_, v_var_1843_);
if (v_isShared_1846_ == 0)
{
lean_ctor_set(v___x_1845_, 1, v___x_1847_);
v___x_1849_ = v___x_1845_;
goto v_reusejp_1848_;
}
else
{
lean_object* v_reuseFailAlloc_1853_; 
v_reuseFailAlloc_1853_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1853_, 0, v_const_1842_);
lean_ctor_set(v_reuseFailAlloc_1853_, 1, v___x_1847_);
v___x_1849_ = v_reuseFailAlloc_1853_;
goto v_reusejp_1848_;
}
v_reusejp_1848_:
{
lean_object* v___x_1851_; 
if (v_isShared_1841_ == 0)
{
lean_ctor_set(v___x_1840_, 0, v___x_1849_);
v___x_1851_ = v___x_1840_;
goto v_reusejp_1850_;
}
else
{
lean_object* v_reuseFailAlloc_1852_; 
v_reuseFailAlloc_1852_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1852_, 0, v___x_1849_);
v___x_1851_ = v_reuseFailAlloc_1852_;
goto v_reusejp_1850_;
}
v_reusejp_1850_:
{
return v___x_1851_;
}
}
}
}
}
else
{
lean_object* v___x_1832_; lean_object* v___x_1833_; lean_object* v___x_1834_; lean_object* v___x_1835_; lean_object* v___x_1836_; lean_object* v___x_1837_; 
v___x_1832_ = lean_unsigned_to_nat(0u);
v___x_1833_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1833_, 0, v_v_1829_);
lean_ctor_set(v___x_1833_, 1, v_k_1830_);
v___x_1834_ = lean_box(0);
v___x_1835_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1835_, 0, v___x_1833_);
lean_ctor_set(v___x_1835_, 1, v___x_1834_);
v___x_1836_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1836_, 0, v___x_1832_);
lean_ctor_set(v___x_1836_, 1, v___x_1835_);
v___x_1837_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1837_, 0, v___x_1836_);
return v___x_1837_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg(lean_object* v_v_1856_, lean_object* v_k_1857_, lean_object* v_k_1858_, lean_object* v_t_1859_){
_start:
{
if (!lean_is_scalar(v_t_1859_))
{
lean_object* v_size_1860_; lean_object* v_k_1861_; lean_object* v_v_1862_; lean_object* v_l_1863_; lean_object* v_r_1864_; lean_object* v___x_1866_; uint8_t v_isShared_1867_; uint8_t v_isSharedCheck_1879_; 
v_size_1860_ = lean_ctor_get(v_t_1859_, 0);
v_k_1861_ = lean_ctor_get(v_t_1859_, 1);
v_v_1862_ = lean_ctor_get(v_t_1859_, 2);
v_l_1863_ = lean_ctor_get(v_t_1859_, 3);
v_r_1864_ = lean_ctor_get(v_t_1859_, 4);
v_isSharedCheck_1879_ = !lean_is_exclusive(v_t_1859_);
if (v_isSharedCheck_1879_ == 0)
{
v___x_1866_ = v_t_1859_;
v_isShared_1867_ = v_isSharedCheck_1879_;
goto v_resetjp_1865_;
}
else
{
lean_inc(v_r_1864_);
lean_inc(v_l_1863_);
lean_inc(v_v_1862_);
lean_inc(v_k_1861_);
lean_inc(v_size_1860_);
lean_dec(v_t_1859_);
v___x_1866_ = lean_box(0);
v_isShared_1867_ = v_isSharedCheck_1879_;
goto v_resetjp_1865_;
}
v_resetjp_1865_:
{
uint8_t v___x_1868_; 
v___x_1868_ = l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0(v_k_1858_, v_k_1861_);
switch(v___x_1868_)
{
case 0:
{
lean_object* v_impl_1869_; lean_object* v___x_1870_; 
lean_del_object(v___x_1866_);
lean_dec(v_size_1860_);
v_impl_1869_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg(v_v_1856_, v_k_1857_, v_k_1858_, v_l_1863_);
v___x_1870_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_1861_, v_v_1862_, v_impl_1869_, v_r_1864_);
return v___x_1870_;
}
case 1:
{
lean_object* v___x_1871_; lean_object* v___x_1872_; lean_object* v_val_1873_; lean_object* v___x_1875_; 
lean_dec(v_k_1861_);
v___x_1871_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1871_, 0, v_v_1862_);
v___x_1872_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg___lam__0(v_v_1856_, v_k_1857_, v___x_1871_);
v_val_1873_ = lean_ctor_get(v___x_1872_, 0);
lean_inc(v_val_1873_);
lean_dec(v___x_1872_);
if (v_isShared_1867_ == 0)
{
lean_ctor_set(v___x_1866_, 2, v_val_1873_);
lean_ctor_set(v___x_1866_, 1, v_k_1858_);
v___x_1875_ = v___x_1866_;
goto v_reusejp_1874_;
}
else
{
lean_object* v_reuseFailAlloc_1876_; 
v_reuseFailAlloc_1876_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1876_, 0, v_size_1860_);
lean_ctor_set(v_reuseFailAlloc_1876_, 1, v_k_1858_);
lean_ctor_set(v_reuseFailAlloc_1876_, 2, v_val_1873_);
lean_ctor_set(v_reuseFailAlloc_1876_, 3, v_l_1863_);
lean_ctor_set(v_reuseFailAlloc_1876_, 4, v_r_1864_);
v___x_1875_ = v_reuseFailAlloc_1876_;
goto v_reusejp_1874_;
}
v_reusejp_1874_:
{
return v___x_1875_;
}
}
case 2:
{
lean_object* v_impl_1877_; lean_object* v___x_1878_; 
lean_del_object(v___x_1866_);
lean_dec(v_size_1860_);
v_impl_1877_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg(v_v_1856_, v_k_1857_, v_k_1858_, v_r_1864_);
v___x_1878_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_1861_, v_v_1862_, v_l_1863_, v_impl_1877_);
return v___x_1878_;
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___x_1880_; lean_object* v___x_1881_; lean_object* v_val_1882_; lean_object* v___x_1883_; lean_object* v___x_1884_; 
v___x_1880_ = lean_box(0);
v___x_1881_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg___lam__0(v_v_1856_, v_k_1857_, v___x_1880_);
v_val_1882_ = lean_ctor_get(v___x_1881_, 0);
lean_inc(v_val_1882_);
lean_dec(v___x_1881_);
v___x_1883_ = lean_unsigned_to_nat(1u);
v___x_1884_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1884_, 0, v___x_1883_);
lean_ctor_set(v___x_1884_, 1, v_k_1858_);
lean_ctor_set(v___x_1884_, 2, v_val_1882_);
lean_ctor_set(v___x_1884_, 3, v_t_1859_);
lean_ctor_set(v___x_1884_, 4, v_t_1859_);
return v___x_1884_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_NormLevel_addNode(lean_object* v_v_1885_, lean_object* v_k_1886_, lean_object* v_path_x27_1887_, lean_object* v_s_1888_){
_start:
{
lean_object* v___x_1889_; 
v___x_1889_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg(v_v_1885_, v_k_1886_, v_path_x27_1887_, v_s_1888_);
return v___x_1889_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0(lean_object* v_v_1890_, lean_object* v_k_1891_, lean_object* v_k_1892_, lean_object* v_t_1893_, lean_object* v_hl_1894_){
_start:
{
lean_object* v___x_1895_; 
v___x_1895_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg(v_v_1890_, v_k_1891_, v_k_1892_, v_t_1893_);
return v___x_1895_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg___lam__0(lean_object* v_k_1896_, lean_object* v_x_1897_){
_start:
{
if (!lean_is_scalar(v_x_1897_))
{
lean_object* v_val_1901_; lean_object* v___x_1903_; uint8_t v_isShared_1904_; uint8_t v_isSharedCheck_1920_; 
v_val_1901_ = lean_ctor_get(v_x_1897_, 0);
v_isSharedCheck_1920_ = !lean_is_exclusive(v_x_1897_);
if (v_isSharedCheck_1920_ == 0)
{
v___x_1903_ = v_x_1897_;
v_isShared_1904_ = v_isSharedCheck_1920_;
goto v_resetjp_1902_;
}
else
{
lean_inc(v_val_1901_);
lean_dec(v_x_1897_);
v___x_1903_ = lean_box(0);
v_isShared_1904_ = v_isSharedCheck_1920_;
goto v_resetjp_1902_;
}
v_resetjp_1902_:
{
lean_object* v_const_1905_; lean_object* v_var_1906_; lean_object* v___x_1908_; uint8_t v_isShared_1909_; uint8_t v_isSharedCheck_1919_; 
v_const_1905_ = lean_ctor_get(v_val_1901_, 0);
v_var_1906_ = lean_ctor_get(v_val_1901_, 1);
v_isSharedCheck_1919_ = !lean_is_exclusive(v_val_1901_);
if (v_isSharedCheck_1919_ == 0)
{
v___x_1908_ = v_val_1901_;
v_isShared_1909_ = v_isSharedCheck_1919_;
goto v_resetjp_1907_;
}
else
{
lean_inc(v_var_1906_);
lean_inc(v_const_1905_);
lean_dec(v_val_1901_);
v___x_1908_ = lean_box(0);
v_isShared_1909_ = v_isSharedCheck_1919_;
goto v_resetjp_1907_;
}
v_resetjp_1907_:
{
lean_object* v___y_1911_; uint8_t v___x_1918_; 
v___x_1918_ = lean_nat_dec_le(v_k_1896_, v_const_1905_);
if (v___x_1918_ == 0)
{
lean_dec(v_const_1905_);
v___y_1911_ = v_k_1896_;
goto v___jp_1910_;
}
else
{
lean_dec(v_k_1896_);
v___y_1911_ = v_const_1905_;
goto v___jp_1910_;
}
v___jp_1910_:
{
lean_object* v___x_1913_; 
if (v_isShared_1909_ == 0)
{
lean_ctor_set(v___x_1908_, 0, v___y_1911_);
v___x_1913_ = v___x_1908_;
goto v_reusejp_1912_;
}
else
{
lean_object* v_reuseFailAlloc_1917_; 
v_reuseFailAlloc_1917_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1917_, 0, v___y_1911_);
lean_ctor_set(v_reuseFailAlloc_1917_, 1, v_var_1906_);
v___x_1913_ = v_reuseFailAlloc_1917_;
goto v_reusejp_1912_;
}
v_reusejp_1912_:
{
lean_object* v___x_1915_; 
if (v_isShared_1904_ == 0)
{
lean_ctor_set(v___x_1903_, 0, v___x_1913_);
v___x_1915_ = v___x_1903_;
goto v_reusejp_1914_;
}
else
{
lean_object* v_reuseFailAlloc_1916_; 
v_reuseFailAlloc_1916_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1916_, 0, v___x_1913_);
v___x_1915_ = v_reuseFailAlloc_1916_;
goto v_reusejp_1914_;
}
v_reusejp_1914_:
{
return v___x_1915_;
}
}
}
}
}
}
else
{
lean_object* v___x_1898_; lean_object* v___x_1899_; lean_object* v___x_1900_; 
v___x_1898_ = lean_box(0);
v___x_1899_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1899_, 0, v_k_1896_);
lean_ctor_set(v___x_1899_, 1, v___x_1898_);
v___x_1900_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1900_, 0, v___x_1899_);
return v___x_1900_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg(lean_object* v_k_1921_, lean_object* v_k_1922_, lean_object* v_t_1923_){
_start:
{
if (!lean_is_scalar(v_t_1923_))
{
lean_object* v_size_1924_; lean_object* v_k_1925_; lean_object* v_v_1926_; lean_object* v_l_1927_; lean_object* v_r_1928_; lean_object* v___x_1930_; uint8_t v_isShared_1931_; uint8_t v_isSharedCheck_1943_; 
v_size_1924_ = lean_ctor_get(v_t_1923_, 0);
v_k_1925_ = lean_ctor_get(v_t_1923_, 1);
v_v_1926_ = lean_ctor_get(v_t_1923_, 2);
v_l_1927_ = lean_ctor_get(v_t_1923_, 3);
v_r_1928_ = lean_ctor_get(v_t_1923_, 4);
v_isSharedCheck_1943_ = !lean_is_exclusive(v_t_1923_);
if (v_isSharedCheck_1943_ == 0)
{
v___x_1930_ = v_t_1923_;
v_isShared_1931_ = v_isSharedCheck_1943_;
goto v_resetjp_1929_;
}
else
{
lean_inc(v_r_1928_);
lean_inc(v_l_1927_);
lean_inc(v_v_1926_);
lean_inc(v_k_1925_);
lean_inc(v_size_1924_);
lean_dec(v_t_1923_);
v___x_1930_ = lean_box(0);
v_isShared_1931_ = v_isSharedCheck_1943_;
goto v_resetjp_1929_;
}
v_resetjp_1929_:
{
uint8_t v___x_1932_; 
v___x_1932_ = l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0(v_k_1922_, v_k_1925_);
switch(v___x_1932_)
{
case 0:
{
lean_object* v_impl_1933_; lean_object* v___x_1934_; 
lean_del_object(v___x_1930_);
lean_dec(v_size_1924_);
v_impl_1933_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg(v_k_1921_, v_k_1922_, v_l_1927_);
v___x_1934_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_1925_, v_v_1926_, v_impl_1933_, v_r_1928_);
return v___x_1934_;
}
case 1:
{
lean_object* v___x_1935_; lean_object* v___x_1936_; lean_object* v_val_1937_; lean_object* v___x_1939_; 
lean_dec(v_k_1925_);
v___x_1935_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1935_, 0, v_v_1926_);
v___x_1936_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg___lam__0(v_k_1921_, v___x_1935_);
v_val_1937_ = lean_ctor_get(v___x_1936_, 0);
lean_inc(v_val_1937_);
lean_dec(v___x_1936_);
if (v_isShared_1931_ == 0)
{
lean_ctor_set(v___x_1930_, 2, v_val_1937_);
lean_ctor_set(v___x_1930_, 1, v_k_1922_);
v___x_1939_ = v___x_1930_;
goto v_reusejp_1938_;
}
else
{
lean_object* v_reuseFailAlloc_1940_; 
v_reuseFailAlloc_1940_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1940_, 0, v_size_1924_);
lean_ctor_set(v_reuseFailAlloc_1940_, 1, v_k_1922_);
lean_ctor_set(v_reuseFailAlloc_1940_, 2, v_val_1937_);
lean_ctor_set(v_reuseFailAlloc_1940_, 3, v_l_1927_);
lean_ctor_set(v_reuseFailAlloc_1940_, 4, v_r_1928_);
v___x_1939_ = v_reuseFailAlloc_1940_;
goto v_reusejp_1938_;
}
v_reusejp_1938_:
{
return v___x_1939_;
}
}
case 2:
{
lean_object* v_impl_1941_; lean_object* v___x_1942_; 
lean_del_object(v___x_1930_);
lean_dec(v_size_1924_);
v_impl_1941_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg(v_k_1921_, v_k_1922_, v_r_1928_);
v___x_1942_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_1925_, v_v_1926_, v_l_1927_, v_impl_1941_);
return v___x_1942_;
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___x_1944_; lean_object* v___x_1945_; lean_object* v_val_1946_; lean_object* v___x_1947_; lean_object* v___x_1948_; 
v___x_1944_ = lean_box(0);
v___x_1945_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg___lam__0(v_k_1921_, v___x_1944_);
v_val_1946_ = lean_ctor_get(v___x_1945_, 0);
lean_inc(v_val_1946_);
lean_dec(v___x_1945_);
v___x_1947_ = lean_unsigned_to_nat(1u);
v___x_1948_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1948_, 0, v___x_1947_);
lean_ctor_set(v___x_1948_, 1, v_k_1922_);
lean_ctor_set(v___x_1948_, 2, v_val_1946_);
lean_ctor_set(v___x_1948_, 3, v_t_1923_);
lean_ctor_set(v___x_1948_, 4, v_t_1923_);
return v___x_1948_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_NormLevel_addConst(lean_object* v_k_1949_, lean_object* v_path_1950_, lean_object* v_acc_1951_){
_start:
{
lean_object* v___x_1952_; uint8_t v___x_1953_; 
v___x_1952_ = lean_unsigned_to_nat(0u);
v___x_1953_ = lean_nat_dec_eq(v_k_1949_, v___x_1952_);
if (v___x_1953_ == 0)
{
lean_object* v___x_1954_; uint8_t v___x_1955_; 
v___x_1954_ = lean_unsigned_to_nat(1u);
v___x_1955_ = lean_nat_dec_eq(v_k_1949_, v___x_1954_);
if (v___x_1955_ == 0)
{
lean_object* v___x_1956_; 
v___x_1956_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg(v_k_1949_, v_path_1950_, v_acc_1951_);
return v___x_1956_;
}
else
{
uint8_t v___x_1957_; 
v___x_1957_ = l_List_isEmpty___redArg(v_path_1950_);
if (v___x_1957_ == 0)
{
lean_dec(v_path_1950_);
lean_dec(v_k_1949_);
return v_acc_1951_;
}
else
{
lean_object* v___x_1958_; 
v___x_1958_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg(v_k_1949_, v_path_1950_, v_acc_1951_);
return v___x_1958_;
}
}
}
else
{
lean_dec(v_path_1950_);
lean_dec(v_k_1949_);
return v_acc_1951_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0(lean_object* v_k_1959_, lean_object* v_k_1960_, lean_object* v_t_1961_, lean_object* v_hl_1962_){
_start:
{
lean_object* v___x_1963_; 
v___x_1963_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg(v_k_1959_, v_k_1960_, v_t_1961_);
return v___x_1963_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_normalizeAux(lean_object* v_l_1964_, lean_object* v_path_1965_, lean_object* v_k_1966_, lean_object* v_acc_1967_){
_start:
{
lean_object* v_v_1969_; 
switch(lean_obj_tag(v_l_1964_))
{
case 0:
{
lean_object* v___x_1978_; 
v___x_1978_ = l_Lean_Level_Canonical_NormLevel_addConst(v_k_1966_, v_path_1965_, v_acc_1967_);
return v___x_1978_;
}
case 1:
{
lean_object* v_a_1979_; lean_object* v___x_1980_; lean_object* v___x_1981_; 
v_a_1979_ = lean_ctor_get(v_l_1964_, 0);
lean_inc(v_a_1979_);
lean_dec_ref_known(v_l_1964_, 1);
v___x_1980_ = lean_unsigned_to_nat(1u);
v___x_1981_ = lean_nat_add(v_k_1966_, v___x_1980_);
lean_dec(v_k_1966_);
v_l_1964_ = v_a_1979_;
v_k_1966_ = v___x_1981_;
goto _start;
}
case 2:
{
lean_object* v_a_1983_; lean_object* v_a_1984_; lean_object* v___x_1985_; 
v_a_1983_ = lean_ctor_get(v_l_1964_, 0);
lean_inc(v_a_1983_);
v_a_1984_ = lean_ctor_get(v_l_1964_, 1);
lean_inc(v_a_1984_);
lean_dec_ref_known(v_l_1964_, 2);
lean_inc(v_k_1966_);
lean_inc(v_path_1965_);
v___x_1985_ = l_Lean_Level_Canonical_normalizeAux(v_a_1983_, v_path_1965_, v_k_1966_, v_acc_1967_);
v_l_1964_ = v_a_1984_;
v_acc_1967_ = v___x_1985_;
goto _start;
}
case 3:
{
lean_object* v_a_1987_; lean_object* v_a_1988_; lean_object* v_v_1990_; 
v_a_1987_ = lean_ctor_get(v_l_1964_, 0);
lean_inc(v_a_1987_);
v_a_1988_ = lean_ctor_get(v_l_1964_, 1);
lean_inc(v_a_1988_);
lean_dec_ref_known(v_l_1964_, 2);
switch(lean_obj_tag(v_a_1988_))
{
case 0:
{
lean_object* v___x_2002_; 
lean_dec(v_a_1987_);
v___x_2002_ = l_Lean_Level_Canonical_NormLevel_addConst(v_k_1966_, v_path_1965_, v_acc_1967_);
return v___x_2002_;
}
case 1:
{
lean_object* v_a_2003_; lean_object* v___x_2004_; lean_object* v___x_2005_; lean_object* v___x_2006_; 
v_a_2003_ = lean_ctor_get(v_a_1988_, 0);
lean_inc(v_a_2003_);
lean_dec_ref_known(v_a_1988_, 1);
v___x_2004_ = lean_unsigned_to_nat(1u);
v___x_2005_ = lean_nat_add(v_k_1966_, v___x_2004_);
lean_inc(v_path_1965_);
v___x_2006_ = l_Lean_Level_Canonical_normalizeAux(v_a_1987_, v_path_1965_, v_k_1966_, v_acc_1967_);
v_l_1964_ = v_a_2003_;
v_k_1966_ = v___x_2005_;
v_acc_1967_ = v___x_2006_;
goto _start;
}
case 2:
{
lean_object* v_a_2008_; lean_object* v_a_2009_; lean_object* v___x_2010_; lean_object* v___x_2011_; lean_object* v___x_2012_; 
v_a_2008_ = lean_ctor_get(v_a_1988_, 0);
lean_inc(v_a_2008_);
v_a_2009_ = lean_ctor_get(v_a_1988_, 1);
lean_inc(v_a_2009_);
lean_dec_ref_known(v_a_1988_, 2);
lean_inc(v_a_1987_);
v___x_2010_ = l_Lean_Level_imax___override(v_a_1987_, v_a_2009_);
v___x_2011_ = l_Lean_Level_imax___override(v_a_1987_, v_a_2008_);
lean_inc(v_k_1966_);
lean_inc(v_path_1965_);
v___x_2012_ = l_Lean_Level_Canonical_normalizeAux(v___x_2011_, v_path_1965_, v_k_1966_, v_acc_1967_);
v_l_1964_ = v___x_2010_;
v_acc_1967_ = v___x_2012_;
goto _start;
}
case 3:
{
lean_object* v_a_2014_; lean_object* v___x_2015_; lean_object* v___x_2016_; 
v_a_2014_ = lean_ctor_get(v_a_1988_, 1);
lean_inc(v_a_2014_);
v___x_2015_ = l_Lean_Level_imax___override(v_a_1987_, v_a_2014_);
lean_inc(v_k_1966_);
lean_inc(v_path_1965_);
v___x_2016_ = l_Lean_Level_Canonical_normalizeAux(v___x_2015_, v_path_1965_, v_k_1966_, v_acc_1967_);
v_l_1964_ = v_a_1988_;
v_acc_1967_ = v___x_2016_;
goto _start;
}
default: 
{
lean_object* v_a_2018_; 
v_a_2018_ = lean_ctor_get(v_a_1988_, 0);
lean_inc(v_a_2018_);
lean_dec(v_a_1988_);
v_v_1990_ = v_a_2018_;
goto v___jp_1989_;
}
}
v___jp_1989_:
{
lean_object* v___x_1991_; lean_object* v___x_1992_; 
v___x_1991_ = ((lean_object*)(l_Lean_Level_Canonical_instOrdName___closed__0));
lean_inc(v_path_1965_);
lean_inc(v_v_1990_);
v___x_1992_ = l_Lean_Level_Canonical_orderedInsert___redArg(v___x_1991_, v_v_1990_, v_path_1965_);
if (!lean_is_scalar(v___x_1992_))
{
lean_object* v_val_1998_; lean_object* v___x_1999_; lean_object* v___x_2000_; 
v_val_1998_ = lean_ctor_get(v___x_1992_, 0);
lean_inc_n(v_val_1998_, 2);
lean_dec_ref_known(v___x_1992_, 1);
lean_inc_n(v_k_1966_, 2);
v___x_1999_ = l_Lean_Level_Canonical_NormLevel_addConst(v_k_1966_, v_path_1965_, v_acc_1967_);
v___x_2000_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg(v_v_1990_, v_k_1966_, v_val_1998_, v___x_1999_);
v_l_1964_ = v_a_1987_;
v_path_1965_ = v_val_1998_;
v_acc_1967_ = v___x_2000_;
goto _start;
}
else
{
lean_object* v___x_1993_; uint8_t v___x_1994_; 
v___x_1993_ = lean_unsigned_to_nat(0u);
v___x_1994_ = lean_nat_dec_eq(v_k_1966_, v___x_1993_);
if (v___x_1994_ == 0)
{
lean_object* v___x_1995_; 
lean_inc(v_path_1965_);
lean_inc(v_k_1966_);
v___x_1995_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Lean_Level_Canonical_NormLevel_addVar_spec__1(v_v_1990_, v_k_1966_, v_path_1965_, v_acc_1967_);
v_l_1964_ = v_a_1987_;
v_acc_1967_ = v___x_1995_;
goto _start;
}
else
{
lean_dec(v_v_1990_);
v_l_1964_ = v_a_1987_;
goto _start;
}
}
}
}
default: 
{
lean_object* v_a_2019_; 
v_a_2019_ = lean_ctor_get(v_l_1964_, 0);
lean_inc(v_a_2019_);
lean_dec(v_l_1964_);
v_v_1969_ = v_a_2019_;
goto v___jp_1968_;
}
}
v___jp_1968_:
{
lean_object* v___x_1970_; lean_object* v___x_1971_; 
v___x_1970_ = ((lean_object*)(l_Lean_Level_Canonical_instOrdName___closed__0));
lean_inc(v_path_1965_);
lean_inc(v_v_1969_);
v___x_1971_ = l_Lean_Level_Canonical_orderedInsert___redArg(v___x_1970_, v_v_1969_, v_path_1965_);
if (!lean_is_scalar(v___x_1971_))
{
lean_object* v_val_1975_; lean_object* v___x_1976_; lean_object* v___x_1977_; 
v_val_1975_ = lean_ctor_get(v___x_1971_, 0);
lean_inc(v_val_1975_);
lean_dec_ref_known(v___x_1971_, 1);
lean_inc(v_k_1966_);
v___x_1976_ = l_Lean_Level_Canonical_NormLevel_addConst(v_k_1966_, v_path_1965_, v_acc_1967_);
v___x_1977_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg(v_v_1969_, v_k_1966_, v_val_1975_, v___x_1976_);
return v___x_1977_;
}
else
{
lean_object* v___x_1972_; uint8_t v___x_1973_; 
v___x_1972_ = lean_unsigned_to_nat(0u);
v___x_1973_ = lean_nat_dec_eq(v_k_1966_, v___x_1972_);
if (v___x_1973_ == 0)
{
lean_object* v___x_1974_; 
v___x_1974_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Lean_Level_Canonical_NormLevel_addVar_spec__1(v_v_1969_, v_k_1966_, v_path_1965_, v_acc_1967_);
return v___x_1974_;
}
else
{
lean_dec(v_v_1969_);
lean_dec(v_k_1966_);
lean_dec(v_path_1965_);
return v_acc_1967_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_subsumeVars(lean_object* v_x_2020_, lean_object* v_x_2021_){
_start:
{
if (!lean_is_scalar(v_x_2020_))
{
if (!lean_is_scalar(v_x_2021_))
{
lean_object* v_head_2022_; lean_object* v_head_2023_; lean_object* v_tail_2024_; lean_object* v_tail_2025_; lean_object* v_var_2026_; lean_object* v_offset_2027_; lean_object* v_var_2028_; lean_object* v_offset_2029_; uint8_t v___x_2030_; 
v_head_2022_ = lean_ctor_get(v_x_2020_, 0);
v_head_2023_ = lean_ctor_get(v_x_2021_, 0);
v_tail_2024_ = lean_ctor_get(v_x_2020_, 1);
v_tail_2025_ = lean_ctor_get(v_x_2021_, 1);
v_var_2026_ = lean_ctor_get(v_head_2022_, 0);
v_offset_2027_ = lean_ctor_get(v_head_2022_, 1);
v_var_2028_ = lean_ctor_get(v_head_2023_, 0);
v_offset_2029_ = lean_ctor_get(v_head_2023_, 1);
v___x_2030_ = l_Lean_Name_cmp(v_var_2026_, v_var_2028_);
switch(v___x_2030_)
{
case 0:
{
lean_object* v___x_2032_; uint8_t v_isShared_2033_; uint8_t v_isSharedCheck_2038_; 
lean_inc(v_tail_2024_);
lean_inc(v_head_2022_);
v_isSharedCheck_2038_ = !lean_is_exclusive(v_x_2020_);
if (v_isSharedCheck_2038_ == 0)
{
lean_object* v_unused_2039_; lean_object* v_unused_2040_; 
v_unused_2039_ = lean_ctor_get(v_x_2020_, 1);
lean_dec(v_unused_2039_);
v_unused_2040_ = lean_ctor_get(v_x_2020_, 0);
lean_dec(v_unused_2040_);
v___x_2032_ = v_x_2020_;
v_isShared_2033_ = v_isSharedCheck_2038_;
goto v_resetjp_2031_;
}
else
{
lean_dec(v_x_2020_);
v___x_2032_ = lean_box(0);
v_isShared_2033_ = v_isSharedCheck_2038_;
goto v_resetjp_2031_;
}
v_resetjp_2031_:
{
lean_object* v___x_2034_; lean_object* v___x_2036_; 
v___x_2034_ = l_Lean_Level_Canonical_subsumeVars(v_tail_2024_, v_x_2021_);
if (v_isShared_2033_ == 0)
{
lean_ctor_set(v___x_2032_, 1, v___x_2034_);
v___x_2036_ = v___x_2032_;
goto v_reusejp_2035_;
}
else
{
lean_object* v_reuseFailAlloc_2037_; 
v_reuseFailAlloc_2037_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2037_, 0, v_head_2022_);
lean_ctor_set(v_reuseFailAlloc_2037_, 1, v___x_2034_);
v___x_2036_ = v_reuseFailAlloc_2037_;
goto v_reusejp_2035_;
}
v_reusejp_2035_:
{
return v___x_2036_;
}
}
}
case 1:
{
lean_object* v___x_2042_; uint8_t v_isShared_2043_; uint8_t v_isSharedCheck_2050_; 
lean_inc(v_offset_2029_);
lean_inc(v_tail_2025_);
lean_inc(v_tail_2024_);
lean_inc(v_head_2022_);
lean_dec_ref_known(v_x_2020_, 2);
v_isSharedCheck_2050_ = !lean_is_exclusive(v_x_2021_);
if (v_isSharedCheck_2050_ == 0)
{
lean_object* v_unused_2051_; lean_object* v_unused_2052_; 
v_unused_2051_ = lean_ctor_get(v_x_2021_, 1);
lean_dec(v_unused_2051_);
v_unused_2052_ = lean_ctor_get(v_x_2021_, 0);
lean_dec(v_unused_2052_);
v___x_2042_ = v_x_2021_;
v_isShared_2043_ = v_isSharedCheck_2050_;
goto v_resetjp_2041_;
}
else
{
lean_dec(v_x_2021_);
v___x_2042_ = lean_box(0);
v_isShared_2043_ = v_isSharedCheck_2050_;
goto v_resetjp_2041_;
}
v_resetjp_2041_:
{
uint8_t v___x_2044_; 
v___x_2044_ = lean_nat_dec_le(v_offset_2027_, v_offset_2029_);
lean_dec(v_offset_2029_);
if (v___x_2044_ == 0)
{
lean_object* v___x_2045_; lean_object* v___x_2047_; 
v___x_2045_ = l_Lean_Level_Canonical_subsumeVars(v_tail_2024_, v_tail_2025_);
if (v_isShared_2043_ == 0)
{
lean_ctor_set(v___x_2042_, 1, v___x_2045_);
lean_ctor_set(v___x_2042_, 0, v_head_2022_);
v___x_2047_ = v___x_2042_;
goto v_reusejp_2046_;
}
else
{
lean_object* v_reuseFailAlloc_2048_; 
v_reuseFailAlloc_2048_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2048_, 0, v_head_2022_);
lean_ctor_set(v_reuseFailAlloc_2048_, 1, v___x_2045_);
v___x_2047_ = v_reuseFailAlloc_2048_;
goto v_reusejp_2046_;
}
v_reusejp_2046_:
{
return v___x_2047_;
}
}
else
{
lean_del_object(v___x_2042_);
lean_dec(v_head_2022_);
v_x_2020_ = v_tail_2024_;
v_x_2021_ = v_tail_2025_;
goto _start;
}
}
}
case 2:
{
lean_inc(v_tail_2025_);
lean_dec_ref_known(v_x_2021_, 2);
v_x_2021_ = v_tail_2025_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
return v_x_2020_;
}
}
else
{
lean_dec(v_x_2021_);
return v_x_2020_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Level_Canonical_Node_subsumeBy_spec__0(lean_object* v_x_2054_, lean_object* v_x_2055_){
_start:
{
if (!lean_is_scalar(v_x_2055_))
{
lean_object* v_head_2056_; lean_object* v_tail_2057_; lean_object* v_offset_2058_; uint8_t v___x_2059_; 
v_head_2056_ = lean_ctor_get(v_x_2055_, 0);
v_tail_2057_ = lean_ctor_get(v_x_2055_, 1);
v_offset_2058_ = lean_ctor_get(v_head_2056_, 1);
v___x_2059_ = lean_nat_dec_le(v_x_2054_, v_offset_2058_);
if (v___x_2059_ == 0)
{
v_x_2055_ = v_tail_2057_;
goto _start;
}
else
{
v_x_2054_ = v_offset_2058_;
v_x_2055_ = v_tail_2057_;
goto _start;
}
}
else
{
lean_inc(v_x_2054_);
return v_x_2054_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Level_Canonical_Node_subsumeBy_spec__0___boxed(lean_object* v_x_2062_, lean_object* v_x_2063_){
_start:
{
lean_object* v_res_2064_; 
v_res_2064_ = l_List_foldl___at___00Lean_Level_Canonical_Node_subsumeBy_spec__0(v_x_2062_, v_x_2063_);
lean_dec(v_x_2063_);
lean_dec(v_x_2062_);
return v_res_2064_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_Node_subsumeBy(uint8_t v_same_2065_, lean_object* v_n_u2081_2066_, lean_object* v_n_u2082_2067_){
_start:
{
lean_object* v___y_2069_; lean_object* v_const_2082_; lean_object* v_var_2083_; lean_object* v___x_2084_; uint8_t v___x_2094_; 
v_const_2082_ = lean_ctor_get(v_n_u2081_2066_, 0);
v_var_2083_ = lean_ctor_get(v_n_u2081_2066_, 1);
v___x_2084_ = lean_unsigned_to_nat(0u);
v___x_2094_ = lean_nat_dec_eq(v_const_2082_, v___x_2084_);
if (v___x_2094_ == 0)
{
if (v_same_2065_ == 0)
{
lean_object* v_const_2095_; uint8_t v___x_2096_; 
v_const_2095_ = lean_ctor_get(v_n_u2082_2067_, 0);
v___x_2096_ = lean_nat_dec_lt(v_const_2095_, v_const_2082_);
if (v___x_2096_ == 0)
{
lean_inc(v_var_2083_);
lean_dec_ref(v_n_u2081_2066_);
goto v___jp_2085_;
}
else
{
goto v___jp_2087_;
}
}
else
{
goto v___jp_2087_;
}
}
else
{
v___y_2069_ = v_n_u2081_2066_;
goto v___jp_2068_;
}
v___jp_2068_:
{
if (v_same_2065_ == 0)
{
lean_object* v_var_2070_; uint8_t v___x_2071_; 
v_var_2070_ = lean_ctor_get(v_n_u2082_2067_, 1);
lean_inc(v_var_2070_);
lean_dec_ref(v_n_u2082_2067_);
v___x_2071_ = l_List_isEmpty___redArg(v_var_2070_);
if (v___x_2071_ == 0)
{
lean_object* v_const_2072_; lean_object* v_var_2073_; lean_object* v___x_2075_; uint8_t v_isShared_2076_; uint8_t v_isSharedCheck_2081_; 
v_const_2072_ = lean_ctor_get(v___y_2069_, 0);
v_var_2073_ = lean_ctor_get(v___y_2069_, 1);
v_isSharedCheck_2081_ = !lean_is_exclusive(v___y_2069_);
if (v_isSharedCheck_2081_ == 0)
{
v___x_2075_ = v___y_2069_;
v_isShared_2076_ = v_isSharedCheck_2081_;
goto v_resetjp_2074_;
}
else
{
lean_inc(v_var_2073_);
lean_inc(v_const_2072_);
lean_dec(v___y_2069_);
v___x_2075_ = lean_box(0);
v_isShared_2076_ = v_isSharedCheck_2081_;
goto v_resetjp_2074_;
}
v_resetjp_2074_:
{
lean_object* v___x_2077_; lean_object* v___x_2079_; 
v___x_2077_ = l_Lean_Level_Canonical_subsumeVars(v_var_2073_, v_var_2070_);
if (v_isShared_2076_ == 0)
{
lean_ctor_set(v___x_2075_, 1, v___x_2077_);
v___x_2079_ = v___x_2075_;
goto v_reusejp_2078_;
}
else
{
lean_object* v_reuseFailAlloc_2080_; 
v_reuseFailAlloc_2080_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2080_, 0, v_const_2072_);
lean_ctor_set(v_reuseFailAlloc_2080_, 1, v___x_2077_);
v___x_2079_ = v_reuseFailAlloc_2080_;
goto v_reusejp_2078_;
}
v_reusejp_2078_:
{
return v___x_2079_;
}
}
}
else
{
lean_dec(v_var_2070_);
return v___y_2069_;
}
}
else
{
lean_dec_ref(v_n_u2082_2067_);
return v___y_2069_;
}
}
v___jp_2085_:
{
lean_object* v___x_2086_; 
v___x_2086_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2086_, 0, v___x_2084_);
lean_ctor_set(v___x_2086_, 1, v_var_2083_);
v___y_2069_ = v___x_2086_;
goto v___jp_2068_;
}
v___jp_2087_:
{
lean_object* v_var_2088_; uint8_t v___x_2089_; 
v_var_2088_ = lean_ctor_get(v_n_u2082_2067_, 1);
v___x_2089_ = l_List_isEmpty___redArg(v_var_2088_);
if (v___x_2089_ == 0)
{
lean_object* v___x_2090_; lean_object* v___x_2091_; lean_object* v___x_2092_; uint8_t v___x_2093_; 
v___x_2090_ = l_List_foldl___at___00Lean_Level_Canonical_Node_subsumeBy_spec__0(v___x_2084_, v_var_2088_);
v___x_2091_ = lean_unsigned_to_nat(1u);
v___x_2092_ = lean_nat_add(v___x_2090_, v___x_2091_);
lean_dec(v___x_2090_);
v___x_2093_ = lean_nat_dec_lt(v___x_2092_, v_const_2082_);
lean_dec(v___x_2092_);
if (v___x_2093_ == 0)
{
lean_inc(v_var_2083_);
lean_dec_ref(v_n_u2081_2066_);
goto v___jp_2085_;
}
else
{
v___y_2069_ = v_n_u2081_2066_;
goto v___jp_2068_;
}
}
else
{
v___y_2069_ = v_n_u2081_2066_;
goto v___jp_2068_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_Node_subsumeBy___boxed(lean_object* v_same_2097_, lean_object* v_n_u2081_2098_, lean_object* v_n_u2082_2099_){
_start:
{
uint8_t v_same_boxed_2100_; lean_object* v_res_2101_; 
v_same_boxed_2100_ = lean_unbox(v_same_2097_);
v_res_2101_ = l_Lean_Level_Canonical_Node_subsumeBy(v_same_boxed_2100_, v_n_u2081_2098_, v_n_u2082_2099_);
return v_res_2101_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_Node_subsume(lean_object* v_p_u2081_2102_, lean_object* v_n_u2081_2103_, lean_object* v_p_u2082_2104_, lean_object* v_n_u2082_2105_){
_start:
{
lean_object* v___x_2106_; uint8_t v___x_2107_; 
v___x_2106_ = ((lean_object*)(l_Lean_Level_Canonical_instOrdName___closed__0));
lean_inc(v_p_u2081_2102_);
lean_inc(v_p_u2082_2104_);
v___x_2107_ = l_Lean_Level_Canonical_subset___redArg(v___x_2106_, v_p_u2082_2104_, v_p_u2081_2102_);
if (v___x_2107_ == 0)
{
lean_dec_ref(v_n_u2082_2105_);
lean_dec(v_p_u2082_2104_);
lean_dec(v_p_u2081_2102_);
return v_n_u2081_2103_;
}
else
{
lean_object* v___x_2108_; lean_object* v___x_2109_; uint8_t v___x_2110_; lean_object* v___x_2111_; 
v___x_2108_ = l_List_lengthTR___redArg(v_p_u2081_2102_);
lean_dec(v_p_u2081_2102_);
v___x_2109_ = l_List_lengthTR___redArg(v_p_u2082_2104_);
lean_dec(v_p_u2082_2104_);
v___x_2110_ = lean_nat_dec_eq(v___x_2108_, v___x_2109_);
lean_dec(v___x_2109_);
lean_dec(v___x_2108_);
v___x_2111_ = l_Lean_Level_Canonical_Node_subsumeBy(v___x_2110_, v_n_u2081_2103_, v_n_u2082_2105_);
return v___x_2111_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_minimize_spec__0_spec__0(lean_object* v_p_u2081_2112_, lean_object* v_init_2113_, lean_object* v_x_2114_){
_start:
{
if (!lean_is_scalar(v_x_2114_))
{
lean_object* v_k_2115_; lean_object* v_v_2116_; lean_object* v_l_2117_; lean_object* v_r_2118_; lean_object* v___x_2119_; lean_object* v___x_2120_; 
v_k_2115_ = lean_ctor_get(v_x_2114_, 1);
lean_inc(v_k_2115_);
v_v_2116_ = lean_ctor_get(v_x_2114_, 2);
lean_inc(v_v_2116_);
v_l_2117_ = lean_ctor_get(v_x_2114_, 3);
lean_inc(v_l_2117_);
v_r_2118_ = lean_ctor_get(v_x_2114_, 4);
lean_inc(v_r_2118_);
lean_dec_ref_known(v_x_2114_, 5);
lean_inc_n(v_p_u2081_2112_, 2);
v___x_2119_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_minimize_spec__0_spec__0(v_p_u2081_2112_, v_init_2113_, v_l_2117_);
v___x_2120_ = l_Lean_Level_Canonical_Node_subsume(v_p_u2081_2112_, v___x_2119_, v_k_2115_, v_v_2116_);
v_init_2113_ = v___x_2120_;
v_x_2114_ = v_r_2118_;
goto _start;
}
else
{
lean_dec(v_p_u2081_2112_);
return v_init_2113_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_NormLevel_minimize(lean_object* v_acc_2122_, lean_object* v_p_u2081_2123_, lean_object* v_n_u2081_2124_){
_start:
{
lean_object* v___x_2125_; 
v___x_2125_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_minimize_spec__0_spec__0(v_p_u2081_2123_, v_n_u2081_2124_, v_acc_2122_);
return v___x_2125_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_minimize_spec__0(lean_object* v_p_u2081_2126_, lean_object* v_init_2127_, lean_object* v_t_2128_){
_start:
{
lean_object* v___x_2129_; 
v___x_2129_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_minimize_spec__0_spec__0(v_p_u2081_2126_, v_init_2127_, v_t_2128_);
return v___x_2129_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__0___redArg(lean_object* v_k_2130_, lean_object* v_v_2131_, lean_object* v_t_2132_){
_start:
{
if (!lean_is_scalar(v_t_2132_))
{
lean_object* v_size_2133_; lean_object* v_k_2134_; lean_object* v_v_2135_; lean_object* v_l_2136_; lean_object* v_r_2137_; lean_object* v___x_2139_; uint8_t v_isShared_2140_; uint8_t v_isSharedCheck_2399_; 
v_size_2133_ = lean_ctor_get(v_t_2132_, 0);
v_k_2134_ = lean_ctor_get(v_t_2132_, 1);
v_v_2135_ = lean_ctor_get(v_t_2132_, 2);
v_l_2136_ = lean_ctor_get(v_t_2132_, 3);
v_r_2137_ = lean_ctor_get(v_t_2132_, 4);
v_isSharedCheck_2399_ = !lean_is_exclusive(v_t_2132_);
if (v_isSharedCheck_2399_ == 0)
{
v___x_2139_ = v_t_2132_;
v_isShared_2140_ = v_isSharedCheck_2399_;
goto v_resetjp_2138_;
}
else
{
lean_inc(v_r_2137_);
lean_inc(v_l_2136_);
lean_inc(v_v_2135_);
lean_inc(v_k_2134_);
lean_inc(v_size_2133_);
lean_dec(v_t_2132_);
v___x_2139_ = lean_box(0);
v_isShared_2140_ = v_isSharedCheck_2399_;
goto v_resetjp_2138_;
}
v_resetjp_2138_:
{
uint8_t v___x_2141_; 
v___x_2141_ = l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0(v_k_2130_, v_k_2134_);
switch(v___x_2141_)
{
case 0:
{
lean_object* v_impl_2142_; lean_object* v___x_2143_; 
lean_dec(v_size_2133_);
v_impl_2142_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__0___redArg(v_k_2130_, v_v_2131_, v_l_2136_);
v___x_2143_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_2137_))
{
lean_object* v_size_2144_; lean_object* v_size_2145_; lean_object* v_k_2146_; lean_object* v_v_2147_; lean_object* v_l_2148_; lean_object* v_r_2149_; lean_object* v___x_2150_; lean_object* v___x_2151_; uint8_t v___x_2152_; 
v_size_2144_ = lean_ctor_get(v_r_2137_, 0);
v_size_2145_ = lean_ctor_get(v_impl_2142_, 0);
v_k_2146_ = lean_ctor_get(v_impl_2142_, 1);
v_v_2147_ = lean_ctor_get(v_impl_2142_, 2);
v_l_2148_ = lean_ctor_get(v_impl_2142_, 3);
v_r_2149_ = lean_ctor_get(v_impl_2142_, 4);
lean_inc(v_r_2149_);
v___x_2150_ = lean_unsigned_to_nat(3u);
v___x_2151_ = lean_nat_mul(v___x_2150_, v_size_2144_);
v___x_2152_ = lean_nat_dec_lt(v___x_2151_, v_size_2145_);
lean_dec(v___x_2151_);
if (v___x_2152_ == 0)
{
lean_object* v___x_2153_; lean_object* v___x_2154_; lean_object* v___x_2156_; 
lean_dec(v_r_2149_);
v___x_2153_ = lean_nat_add(v___x_2143_, v_size_2145_);
v___x_2154_ = lean_nat_add(v___x_2153_, v_size_2144_);
lean_dec(v___x_2153_);
if (v_isShared_2140_ == 0)
{
lean_ctor_set(v___x_2139_, 3, v_impl_2142_);
lean_ctor_set(v___x_2139_, 0, v___x_2154_);
v___x_2156_ = v___x_2139_;
goto v_reusejp_2155_;
}
else
{
lean_object* v_reuseFailAlloc_2157_; 
v_reuseFailAlloc_2157_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2157_, 0, v___x_2154_);
lean_ctor_set(v_reuseFailAlloc_2157_, 1, v_k_2134_);
lean_ctor_set(v_reuseFailAlloc_2157_, 2, v_v_2135_);
lean_ctor_set(v_reuseFailAlloc_2157_, 3, v_impl_2142_);
lean_ctor_set(v_reuseFailAlloc_2157_, 4, v_r_2137_);
v___x_2156_ = v_reuseFailAlloc_2157_;
goto v_reusejp_2155_;
}
v_reusejp_2155_:
{
return v___x_2156_;
}
}
else
{
lean_object* v___x_2159_; uint8_t v_isShared_2160_; uint8_t v_isSharedCheck_2214_; 
lean_inc(v_l_2148_);
lean_inc(v_v_2147_);
lean_inc(v_k_2146_);
lean_inc(v_size_2145_);
v_isSharedCheck_2214_ = !lean_is_exclusive(v_impl_2142_);
if (v_isSharedCheck_2214_ == 0)
{
lean_object* v_unused_2215_; lean_object* v_unused_2216_; lean_object* v_unused_2217_; lean_object* v_unused_2218_; lean_object* v_unused_2219_; 
v_unused_2215_ = lean_ctor_get(v_impl_2142_, 4);
lean_dec(v_unused_2215_);
v_unused_2216_ = lean_ctor_get(v_impl_2142_, 3);
lean_dec(v_unused_2216_);
v_unused_2217_ = lean_ctor_get(v_impl_2142_, 2);
lean_dec(v_unused_2217_);
v_unused_2218_ = lean_ctor_get(v_impl_2142_, 1);
lean_dec(v_unused_2218_);
v_unused_2219_ = lean_ctor_get(v_impl_2142_, 0);
lean_dec(v_unused_2219_);
v___x_2159_ = v_impl_2142_;
v_isShared_2160_ = v_isSharedCheck_2214_;
goto v_resetjp_2158_;
}
else
{
lean_dec(v_impl_2142_);
v___x_2159_ = lean_box(0);
v_isShared_2160_ = v_isSharedCheck_2214_;
goto v_resetjp_2158_;
}
v_resetjp_2158_:
{
lean_object* v_size_2161_; lean_object* v_size_2162_; lean_object* v_k_2163_; lean_object* v_v_2164_; lean_object* v_l_2165_; lean_object* v_r_2166_; lean_object* v___x_2167_; lean_object* v___x_2168_; uint8_t v___x_2169_; 
v_size_2161_ = lean_ctor_get(v_l_2148_, 0);
v_size_2162_ = lean_ctor_get(v_r_2149_, 0);
v_k_2163_ = lean_ctor_get(v_r_2149_, 1);
v_v_2164_ = lean_ctor_get(v_r_2149_, 2);
v_l_2165_ = lean_ctor_get(v_r_2149_, 3);
v_r_2166_ = lean_ctor_get(v_r_2149_, 4);
v___x_2167_ = lean_unsigned_to_nat(2u);
v___x_2168_ = lean_nat_mul(v___x_2167_, v_size_2161_);
v___x_2169_ = lean_nat_dec_lt(v_size_2162_, v___x_2168_);
lean_dec(v___x_2168_);
if (v___x_2169_ == 0)
{
lean_object* v___x_2171_; uint8_t v_isShared_2172_; uint8_t v_isSharedCheck_2198_; 
lean_inc(v_r_2166_);
lean_inc(v_l_2165_);
lean_inc(v_v_2164_);
lean_inc(v_k_2163_);
v_isSharedCheck_2198_ = !lean_is_exclusive(v_r_2149_);
if (v_isSharedCheck_2198_ == 0)
{
lean_object* v_unused_2199_; lean_object* v_unused_2200_; lean_object* v_unused_2201_; lean_object* v_unused_2202_; lean_object* v_unused_2203_; 
v_unused_2199_ = lean_ctor_get(v_r_2149_, 4);
lean_dec(v_unused_2199_);
v_unused_2200_ = lean_ctor_get(v_r_2149_, 3);
lean_dec(v_unused_2200_);
v_unused_2201_ = lean_ctor_get(v_r_2149_, 2);
lean_dec(v_unused_2201_);
v_unused_2202_ = lean_ctor_get(v_r_2149_, 1);
lean_dec(v_unused_2202_);
v_unused_2203_ = lean_ctor_get(v_r_2149_, 0);
lean_dec(v_unused_2203_);
v___x_2171_ = v_r_2149_;
v_isShared_2172_ = v_isSharedCheck_2198_;
goto v_resetjp_2170_;
}
else
{
lean_dec(v_r_2149_);
v___x_2171_ = lean_box(0);
v_isShared_2172_ = v_isSharedCheck_2198_;
goto v_resetjp_2170_;
}
v_resetjp_2170_:
{
lean_object* v___x_2173_; lean_object* v___x_2174_; lean_object* v___y_2176_; lean_object* v___y_2177_; lean_object* v___y_2178_; lean_object* v___x_2186_; lean_object* v___y_2188_; 
v___x_2173_ = lean_nat_add(v___x_2143_, v_size_2145_);
lean_dec(v_size_2145_);
v___x_2174_ = lean_nat_add(v___x_2173_, v_size_2144_);
lean_dec(v___x_2173_);
v___x_2186_ = lean_nat_add(v___x_2143_, v_size_2161_);
if (!lean_is_scalar(v_l_2165_))
{
lean_object* v_size_2196_; 
v_size_2196_ = lean_ctor_get(v_l_2165_, 0);
lean_inc(v_size_2196_);
v___y_2188_ = v_size_2196_;
goto v___jp_2187_;
}
else
{
lean_object* v___x_2197_; 
v___x_2197_ = lean_unsigned_to_nat(0u);
v___y_2188_ = v___x_2197_;
goto v___jp_2187_;
}
v___jp_2175_:
{
lean_object* v___x_2179_; lean_object* v___x_2181_; 
v___x_2179_ = lean_nat_add(v___y_2176_, v___y_2178_);
lean_dec(v___y_2178_);
lean_dec(v___y_2176_);
if (v_isShared_2172_ == 0)
{
lean_ctor_set(v___x_2171_, 4, v_r_2137_);
lean_ctor_set(v___x_2171_, 3, v_r_2166_);
lean_ctor_set(v___x_2171_, 2, v_v_2135_);
lean_ctor_set(v___x_2171_, 1, v_k_2134_);
lean_ctor_set(v___x_2171_, 0, v___x_2179_);
v___x_2181_ = v___x_2171_;
goto v_reusejp_2180_;
}
else
{
lean_object* v_reuseFailAlloc_2185_; 
v_reuseFailAlloc_2185_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2185_, 0, v___x_2179_);
lean_ctor_set(v_reuseFailAlloc_2185_, 1, v_k_2134_);
lean_ctor_set(v_reuseFailAlloc_2185_, 2, v_v_2135_);
lean_ctor_set(v_reuseFailAlloc_2185_, 3, v_r_2166_);
lean_ctor_set(v_reuseFailAlloc_2185_, 4, v_r_2137_);
v___x_2181_ = v_reuseFailAlloc_2185_;
goto v_reusejp_2180_;
}
v_reusejp_2180_:
{
lean_object* v___x_2183_; 
if (v_isShared_2160_ == 0)
{
lean_ctor_set(v___x_2159_, 4, v___x_2181_);
lean_ctor_set(v___x_2159_, 3, v___y_2177_);
lean_ctor_set(v___x_2159_, 2, v_v_2164_);
lean_ctor_set(v___x_2159_, 1, v_k_2163_);
lean_ctor_set(v___x_2159_, 0, v___x_2174_);
v___x_2183_ = v___x_2159_;
goto v_reusejp_2182_;
}
else
{
lean_object* v_reuseFailAlloc_2184_; 
v_reuseFailAlloc_2184_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2184_, 0, v___x_2174_);
lean_ctor_set(v_reuseFailAlloc_2184_, 1, v_k_2163_);
lean_ctor_set(v_reuseFailAlloc_2184_, 2, v_v_2164_);
lean_ctor_set(v_reuseFailAlloc_2184_, 3, v___y_2177_);
lean_ctor_set(v_reuseFailAlloc_2184_, 4, v___x_2181_);
v___x_2183_ = v_reuseFailAlloc_2184_;
goto v_reusejp_2182_;
}
v_reusejp_2182_:
{
return v___x_2183_;
}
}
}
v___jp_2187_:
{
lean_object* v___x_2189_; lean_object* v___x_2191_; 
v___x_2189_ = lean_nat_add(v___x_2186_, v___y_2188_);
lean_dec(v___y_2188_);
lean_dec(v___x_2186_);
if (v_isShared_2140_ == 0)
{
lean_ctor_set(v___x_2139_, 4, v_l_2165_);
lean_ctor_set(v___x_2139_, 3, v_l_2148_);
lean_ctor_set(v___x_2139_, 2, v_v_2147_);
lean_ctor_set(v___x_2139_, 1, v_k_2146_);
lean_ctor_set(v___x_2139_, 0, v___x_2189_);
v___x_2191_ = v___x_2139_;
goto v_reusejp_2190_;
}
else
{
lean_object* v_reuseFailAlloc_2195_; 
v_reuseFailAlloc_2195_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2195_, 0, v___x_2189_);
lean_ctor_set(v_reuseFailAlloc_2195_, 1, v_k_2146_);
lean_ctor_set(v_reuseFailAlloc_2195_, 2, v_v_2147_);
lean_ctor_set(v_reuseFailAlloc_2195_, 3, v_l_2148_);
lean_ctor_set(v_reuseFailAlloc_2195_, 4, v_l_2165_);
v___x_2191_ = v_reuseFailAlloc_2195_;
goto v_reusejp_2190_;
}
v_reusejp_2190_:
{
lean_object* v___x_2192_; 
v___x_2192_ = lean_nat_add(v___x_2143_, v_size_2144_);
if (!lean_is_scalar(v_r_2166_))
{
lean_object* v_size_2193_; 
v_size_2193_ = lean_ctor_get(v_r_2166_, 0);
lean_inc(v_size_2193_);
v___y_2176_ = v___x_2192_;
v___y_2177_ = v___x_2191_;
v___y_2178_ = v_size_2193_;
goto v___jp_2175_;
}
else
{
lean_object* v___x_2194_; 
v___x_2194_ = lean_unsigned_to_nat(0u);
v___y_2176_ = v___x_2192_;
v___y_2177_ = v___x_2191_;
v___y_2178_ = v___x_2194_;
goto v___jp_2175_;
}
}
}
}
}
else
{
lean_object* v___x_2204_; lean_object* v___x_2205_; lean_object* v___x_2206_; lean_object* v___x_2207_; lean_object* v___x_2209_; 
v___x_2204_ = lean_nat_add(v___x_2143_, v_size_2145_);
lean_dec(v_size_2145_);
v___x_2205_ = lean_nat_add(v___x_2204_, v_size_2144_);
lean_dec(v___x_2204_);
v___x_2206_ = lean_nat_add(v___x_2143_, v_size_2144_);
v___x_2207_ = lean_nat_add(v___x_2206_, v_size_2162_);
lean_dec(v___x_2206_);
if (v_isShared_2160_ == 0)
{
lean_ctor_set(v___x_2159_, 4, v_r_2137_);
lean_ctor_set(v___x_2159_, 3, v_r_2149_);
lean_ctor_set(v___x_2159_, 2, v_v_2135_);
lean_ctor_set(v___x_2159_, 1, v_k_2134_);
lean_ctor_set(v___x_2159_, 0, v___x_2207_);
v___x_2209_ = v___x_2159_;
goto v_reusejp_2208_;
}
else
{
lean_object* v_reuseFailAlloc_2213_; 
v_reuseFailAlloc_2213_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2213_, 0, v___x_2207_);
lean_ctor_set(v_reuseFailAlloc_2213_, 1, v_k_2134_);
lean_ctor_set(v_reuseFailAlloc_2213_, 2, v_v_2135_);
lean_ctor_set(v_reuseFailAlloc_2213_, 3, v_r_2149_);
lean_ctor_set(v_reuseFailAlloc_2213_, 4, v_r_2137_);
v___x_2209_ = v_reuseFailAlloc_2213_;
goto v_reusejp_2208_;
}
v_reusejp_2208_:
{
lean_object* v___x_2211_; 
if (v_isShared_2140_ == 0)
{
lean_ctor_set(v___x_2139_, 4, v___x_2209_);
lean_ctor_set(v___x_2139_, 3, v_l_2148_);
lean_ctor_set(v___x_2139_, 2, v_v_2147_);
lean_ctor_set(v___x_2139_, 1, v_k_2146_);
lean_ctor_set(v___x_2139_, 0, v___x_2205_);
v___x_2211_ = v___x_2139_;
goto v_reusejp_2210_;
}
else
{
lean_object* v_reuseFailAlloc_2212_; 
v_reuseFailAlloc_2212_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2212_, 0, v___x_2205_);
lean_ctor_set(v_reuseFailAlloc_2212_, 1, v_k_2146_);
lean_ctor_set(v_reuseFailAlloc_2212_, 2, v_v_2147_);
lean_ctor_set(v_reuseFailAlloc_2212_, 3, v_l_2148_);
lean_ctor_set(v_reuseFailAlloc_2212_, 4, v___x_2209_);
v___x_2211_ = v_reuseFailAlloc_2212_;
goto v_reusejp_2210_;
}
v_reusejp_2210_:
{
return v___x_2211_;
}
}
}
}
}
}
else
{
lean_object* v_l_2220_; 
v_l_2220_ = lean_ctor_get(v_impl_2142_, 3);
if (!lean_is_scalar(v_l_2220_))
{
lean_object* v_r_2221_; lean_object* v_k_2222_; lean_object* v_v_2223_; lean_object* v___x_2225_; uint8_t v_isShared_2226_; uint8_t v_isSharedCheck_2234_; 
lean_inc_ref(v_l_2220_);
v_r_2221_ = lean_ctor_get(v_impl_2142_, 4);
v_k_2222_ = lean_ctor_get(v_impl_2142_, 1);
v_v_2223_ = lean_ctor_get(v_impl_2142_, 2);
v_isSharedCheck_2234_ = !lean_is_exclusive(v_impl_2142_);
if (v_isSharedCheck_2234_ == 0)
{
lean_object* v_unused_2235_; lean_object* v_unused_2236_; 
v_unused_2235_ = lean_ctor_get(v_impl_2142_, 3);
lean_dec(v_unused_2235_);
v_unused_2236_ = lean_ctor_get(v_impl_2142_, 0);
lean_dec(v_unused_2236_);
v___x_2225_ = v_impl_2142_;
v_isShared_2226_ = v_isSharedCheck_2234_;
goto v_resetjp_2224_;
}
else
{
lean_inc(v_r_2221_);
lean_inc(v_v_2223_);
lean_inc(v_k_2222_);
lean_dec(v_impl_2142_);
v___x_2225_ = lean_box(0);
v_isShared_2226_ = v_isSharedCheck_2234_;
goto v_resetjp_2224_;
}
v_resetjp_2224_:
{
lean_object* v___x_2227_; lean_object* v___x_2229_; 
v___x_2227_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_2221_);
if (v_isShared_2226_ == 0)
{
lean_ctor_set(v___x_2225_, 3, v_r_2221_);
lean_ctor_set(v___x_2225_, 2, v_v_2135_);
lean_ctor_set(v___x_2225_, 1, v_k_2134_);
lean_ctor_set(v___x_2225_, 0, v___x_2143_);
v___x_2229_ = v___x_2225_;
goto v_reusejp_2228_;
}
else
{
lean_object* v_reuseFailAlloc_2233_; 
v_reuseFailAlloc_2233_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2233_, 0, v___x_2143_);
lean_ctor_set(v_reuseFailAlloc_2233_, 1, v_k_2134_);
lean_ctor_set(v_reuseFailAlloc_2233_, 2, v_v_2135_);
lean_ctor_set(v_reuseFailAlloc_2233_, 3, v_r_2221_);
lean_ctor_set(v_reuseFailAlloc_2233_, 4, v_r_2221_);
v___x_2229_ = v_reuseFailAlloc_2233_;
goto v_reusejp_2228_;
}
v_reusejp_2228_:
{
lean_object* v___x_2231_; 
if (v_isShared_2140_ == 0)
{
lean_ctor_set(v___x_2139_, 4, v___x_2229_);
lean_ctor_set(v___x_2139_, 3, v_l_2220_);
lean_ctor_set(v___x_2139_, 2, v_v_2223_);
lean_ctor_set(v___x_2139_, 1, v_k_2222_);
lean_ctor_set(v___x_2139_, 0, v___x_2227_);
v___x_2231_ = v___x_2139_;
goto v_reusejp_2230_;
}
else
{
lean_object* v_reuseFailAlloc_2232_; 
v_reuseFailAlloc_2232_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2232_, 0, v___x_2227_);
lean_ctor_set(v_reuseFailAlloc_2232_, 1, v_k_2222_);
lean_ctor_set(v_reuseFailAlloc_2232_, 2, v_v_2223_);
lean_ctor_set(v_reuseFailAlloc_2232_, 3, v_l_2220_);
lean_ctor_set(v_reuseFailAlloc_2232_, 4, v___x_2229_);
v___x_2231_ = v_reuseFailAlloc_2232_;
goto v_reusejp_2230_;
}
v_reusejp_2230_:
{
return v___x_2231_;
}
}
}
}
else
{
lean_object* v_r_2237_; 
v_r_2237_ = lean_ctor_get(v_impl_2142_, 4);
lean_inc(v_r_2237_);
if (!lean_is_scalar(v_r_2237_))
{
lean_object* v_k_2238_; lean_object* v_v_2239_; lean_object* v___x_2241_; uint8_t v_isShared_2242_; uint8_t v_isSharedCheck_2262_; 
lean_inc(v_l_2220_);
v_k_2238_ = lean_ctor_get(v_impl_2142_, 1);
v_v_2239_ = lean_ctor_get(v_impl_2142_, 2);
v_isSharedCheck_2262_ = !lean_is_exclusive(v_impl_2142_);
if (v_isSharedCheck_2262_ == 0)
{
lean_object* v_unused_2263_; lean_object* v_unused_2264_; lean_object* v_unused_2265_; 
v_unused_2263_ = lean_ctor_get(v_impl_2142_, 4);
lean_dec(v_unused_2263_);
v_unused_2264_ = lean_ctor_get(v_impl_2142_, 3);
lean_dec(v_unused_2264_);
v_unused_2265_ = lean_ctor_get(v_impl_2142_, 0);
lean_dec(v_unused_2265_);
v___x_2241_ = v_impl_2142_;
v_isShared_2242_ = v_isSharedCheck_2262_;
goto v_resetjp_2240_;
}
else
{
lean_inc(v_v_2239_);
lean_inc(v_k_2238_);
lean_dec(v_impl_2142_);
v___x_2241_ = lean_box(0);
v_isShared_2242_ = v_isSharedCheck_2262_;
goto v_resetjp_2240_;
}
v_resetjp_2240_:
{
lean_object* v_k_2243_; lean_object* v_v_2244_; lean_object* v___x_2246_; uint8_t v_isShared_2247_; uint8_t v_isSharedCheck_2258_; 
v_k_2243_ = lean_ctor_get(v_r_2237_, 1);
v_v_2244_ = lean_ctor_get(v_r_2237_, 2);
v_isSharedCheck_2258_ = !lean_is_exclusive(v_r_2237_);
if (v_isSharedCheck_2258_ == 0)
{
lean_object* v_unused_2259_; lean_object* v_unused_2260_; lean_object* v_unused_2261_; 
v_unused_2259_ = lean_ctor_get(v_r_2237_, 4);
lean_dec(v_unused_2259_);
v_unused_2260_ = lean_ctor_get(v_r_2237_, 3);
lean_dec(v_unused_2260_);
v_unused_2261_ = lean_ctor_get(v_r_2237_, 0);
lean_dec(v_unused_2261_);
v___x_2246_ = v_r_2237_;
v_isShared_2247_ = v_isSharedCheck_2258_;
goto v_resetjp_2245_;
}
else
{
lean_inc(v_v_2244_);
lean_inc(v_k_2243_);
lean_dec(v_r_2237_);
v___x_2246_ = lean_box(0);
v_isShared_2247_ = v_isSharedCheck_2258_;
goto v_resetjp_2245_;
}
v_resetjp_2245_:
{
lean_object* v___x_2248_; lean_object* v___x_2250_; 
v___x_2248_ = lean_unsigned_to_nat(3u);
if (v_isShared_2247_ == 0)
{
lean_ctor_set(v___x_2246_, 4, v_l_2220_);
lean_ctor_set(v___x_2246_, 3, v_l_2220_);
lean_ctor_set(v___x_2246_, 2, v_v_2239_);
lean_ctor_set(v___x_2246_, 1, v_k_2238_);
lean_ctor_set(v___x_2246_, 0, v___x_2143_);
v___x_2250_ = v___x_2246_;
goto v_reusejp_2249_;
}
else
{
lean_object* v_reuseFailAlloc_2257_; 
v_reuseFailAlloc_2257_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2257_, 0, v___x_2143_);
lean_ctor_set(v_reuseFailAlloc_2257_, 1, v_k_2238_);
lean_ctor_set(v_reuseFailAlloc_2257_, 2, v_v_2239_);
lean_ctor_set(v_reuseFailAlloc_2257_, 3, v_l_2220_);
lean_ctor_set(v_reuseFailAlloc_2257_, 4, v_l_2220_);
v___x_2250_ = v_reuseFailAlloc_2257_;
goto v_reusejp_2249_;
}
v_reusejp_2249_:
{
lean_object* v___x_2252_; 
if (v_isShared_2242_ == 0)
{
lean_ctor_set(v___x_2241_, 4, v_l_2220_);
lean_ctor_set(v___x_2241_, 2, v_v_2135_);
lean_ctor_set(v___x_2241_, 1, v_k_2134_);
lean_ctor_set(v___x_2241_, 0, v___x_2143_);
v___x_2252_ = v___x_2241_;
goto v_reusejp_2251_;
}
else
{
lean_object* v_reuseFailAlloc_2256_; 
v_reuseFailAlloc_2256_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2256_, 0, v___x_2143_);
lean_ctor_set(v_reuseFailAlloc_2256_, 1, v_k_2134_);
lean_ctor_set(v_reuseFailAlloc_2256_, 2, v_v_2135_);
lean_ctor_set(v_reuseFailAlloc_2256_, 3, v_l_2220_);
lean_ctor_set(v_reuseFailAlloc_2256_, 4, v_l_2220_);
v___x_2252_ = v_reuseFailAlloc_2256_;
goto v_reusejp_2251_;
}
v_reusejp_2251_:
{
lean_object* v___x_2254_; 
if (v_isShared_2140_ == 0)
{
lean_ctor_set(v___x_2139_, 4, v___x_2252_);
lean_ctor_set(v___x_2139_, 3, v___x_2250_);
lean_ctor_set(v___x_2139_, 2, v_v_2244_);
lean_ctor_set(v___x_2139_, 1, v_k_2243_);
lean_ctor_set(v___x_2139_, 0, v___x_2248_);
v___x_2254_ = v___x_2139_;
goto v_reusejp_2253_;
}
else
{
lean_object* v_reuseFailAlloc_2255_; 
v_reuseFailAlloc_2255_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2255_, 0, v___x_2248_);
lean_ctor_set(v_reuseFailAlloc_2255_, 1, v_k_2243_);
lean_ctor_set(v_reuseFailAlloc_2255_, 2, v_v_2244_);
lean_ctor_set(v_reuseFailAlloc_2255_, 3, v___x_2250_);
lean_ctor_set(v_reuseFailAlloc_2255_, 4, v___x_2252_);
v___x_2254_ = v_reuseFailAlloc_2255_;
goto v_reusejp_2253_;
}
v_reusejp_2253_:
{
return v___x_2254_;
}
}
}
}
}
}
else
{
lean_object* v___x_2266_; lean_object* v___x_2268_; 
v___x_2266_ = lean_unsigned_to_nat(2u);
if (v_isShared_2140_ == 0)
{
lean_ctor_set(v___x_2139_, 4, v_r_2237_);
lean_ctor_set(v___x_2139_, 3, v_impl_2142_);
lean_ctor_set(v___x_2139_, 0, v___x_2266_);
v___x_2268_ = v___x_2139_;
goto v_reusejp_2267_;
}
else
{
lean_object* v_reuseFailAlloc_2269_; 
v_reuseFailAlloc_2269_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2269_, 0, v___x_2266_);
lean_ctor_set(v_reuseFailAlloc_2269_, 1, v_k_2134_);
lean_ctor_set(v_reuseFailAlloc_2269_, 2, v_v_2135_);
lean_ctor_set(v_reuseFailAlloc_2269_, 3, v_impl_2142_);
lean_ctor_set(v_reuseFailAlloc_2269_, 4, v_r_2237_);
v___x_2268_ = v_reuseFailAlloc_2269_;
goto v_reusejp_2267_;
}
v_reusejp_2267_:
{
return v___x_2268_;
}
}
}
}
}
case 1:
{
lean_object* v___x_2271_; 
lean_dec(v_v_2135_);
lean_dec(v_k_2134_);
if (v_isShared_2140_ == 0)
{
lean_ctor_set(v___x_2139_, 2, v_v_2131_);
lean_ctor_set(v___x_2139_, 1, v_k_2130_);
v___x_2271_ = v___x_2139_;
goto v_reusejp_2270_;
}
else
{
lean_object* v_reuseFailAlloc_2272_; 
v_reuseFailAlloc_2272_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2272_, 0, v_size_2133_);
lean_ctor_set(v_reuseFailAlloc_2272_, 1, v_k_2130_);
lean_ctor_set(v_reuseFailAlloc_2272_, 2, v_v_2131_);
lean_ctor_set(v_reuseFailAlloc_2272_, 3, v_l_2136_);
lean_ctor_set(v_reuseFailAlloc_2272_, 4, v_r_2137_);
v___x_2271_ = v_reuseFailAlloc_2272_;
goto v_reusejp_2270_;
}
v_reusejp_2270_:
{
return v___x_2271_;
}
}
case 2:
{
lean_object* v_impl_2273_; lean_object* v___x_2274_; 
lean_dec(v_size_2133_);
v_impl_2273_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__0___redArg(v_k_2130_, v_v_2131_, v_r_2137_);
v___x_2274_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_2136_))
{
lean_object* v_size_2275_; lean_object* v_size_2276_; lean_object* v_k_2277_; lean_object* v_v_2278_; lean_object* v_l_2279_; lean_object* v_r_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; uint8_t v___x_2283_; 
v_size_2275_ = lean_ctor_get(v_l_2136_, 0);
v_size_2276_ = lean_ctor_get(v_impl_2273_, 0);
v_k_2277_ = lean_ctor_get(v_impl_2273_, 1);
v_v_2278_ = lean_ctor_get(v_impl_2273_, 2);
v_l_2279_ = lean_ctor_get(v_impl_2273_, 3);
lean_inc(v_l_2279_);
v_r_2280_ = lean_ctor_get(v_impl_2273_, 4);
v___x_2281_ = lean_unsigned_to_nat(3u);
v___x_2282_ = lean_nat_mul(v___x_2281_, v_size_2275_);
v___x_2283_ = lean_nat_dec_lt(v___x_2282_, v_size_2276_);
lean_dec(v___x_2282_);
if (v___x_2283_ == 0)
{
lean_object* v___x_2284_; lean_object* v___x_2285_; lean_object* v___x_2287_; 
lean_dec(v_l_2279_);
v___x_2284_ = lean_nat_add(v___x_2274_, v_size_2275_);
v___x_2285_ = lean_nat_add(v___x_2284_, v_size_2276_);
lean_dec(v___x_2284_);
if (v_isShared_2140_ == 0)
{
lean_ctor_set(v___x_2139_, 4, v_impl_2273_);
lean_ctor_set(v___x_2139_, 0, v___x_2285_);
v___x_2287_ = v___x_2139_;
goto v_reusejp_2286_;
}
else
{
lean_object* v_reuseFailAlloc_2288_; 
v_reuseFailAlloc_2288_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2288_, 0, v___x_2285_);
lean_ctor_set(v_reuseFailAlloc_2288_, 1, v_k_2134_);
lean_ctor_set(v_reuseFailAlloc_2288_, 2, v_v_2135_);
lean_ctor_set(v_reuseFailAlloc_2288_, 3, v_l_2136_);
lean_ctor_set(v_reuseFailAlloc_2288_, 4, v_impl_2273_);
v___x_2287_ = v_reuseFailAlloc_2288_;
goto v_reusejp_2286_;
}
v_reusejp_2286_:
{
return v___x_2287_;
}
}
else
{
lean_object* v___x_2290_; uint8_t v_isShared_2291_; uint8_t v_isSharedCheck_2343_; 
lean_inc(v_r_2280_);
lean_inc(v_v_2278_);
lean_inc(v_k_2277_);
lean_inc(v_size_2276_);
v_isSharedCheck_2343_ = !lean_is_exclusive(v_impl_2273_);
if (v_isSharedCheck_2343_ == 0)
{
lean_object* v_unused_2344_; lean_object* v_unused_2345_; lean_object* v_unused_2346_; lean_object* v_unused_2347_; lean_object* v_unused_2348_; 
v_unused_2344_ = lean_ctor_get(v_impl_2273_, 4);
lean_dec(v_unused_2344_);
v_unused_2345_ = lean_ctor_get(v_impl_2273_, 3);
lean_dec(v_unused_2345_);
v_unused_2346_ = lean_ctor_get(v_impl_2273_, 2);
lean_dec(v_unused_2346_);
v_unused_2347_ = lean_ctor_get(v_impl_2273_, 1);
lean_dec(v_unused_2347_);
v_unused_2348_ = lean_ctor_get(v_impl_2273_, 0);
lean_dec(v_unused_2348_);
v___x_2290_ = v_impl_2273_;
v_isShared_2291_ = v_isSharedCheck_2343_;
goto v_resetjp_2289_;
}
else
{
lean_dec(v_impl_2273_);
v___x_2290_ = lean_box(0);
v_isShared_2291_ = v_isSharedCheck_2343_;
goto v_resetjp_2289_;
}
v_resetjp_2289_:
{
lean_object* v_size_2292_; lean_object* v_k_2293_; lean_object* v_v_2294_; lean_object* v_l_2295_; lean_object* v_r_2296_; lean_object* v_size_2297_; lean_object* v___x_2298_; lean_object* v___x_2299_; uint8_t v___x_2300_; 
v_size_2292_ = lean_ctor_get(v_l_2279_, 0);
v_k_2293_ = lean_ctor_get(v_l_2279_, 1);
v_v_2294_ = lean_ctor_get(v_l_2279_, 2);
v_l_2295_ = lean_ctor_get(v_l_2279_, 3);
v_r_2296_ = lean_ctor_get(v_l_2279_, 4);
v_size_2297_ = lean_ctor_get(v_r_2280_, 0);
v___x_2298_ = lean_unsigned_to_nat(2u);
v___x_2299_ = lean_nat_mul(v___x_2298_, v_size_2297_);
v___x_2300_ = lean_nat_dec_lt(v_size_2292_, v___x_2299_);
lean_dec(v___x_2299_);
if (v___x_2300_ == 0)
{
lean_object* v___x_2302_; uint8_t v_isShared_2303_; uint8_t v_isSharedCheck_2328_; 
lean_inc(v_r_2296_);
lean_inc(v_l_2295_);
lean_inc(v_v_2294_);
lean_inc(v_k_2293_);
v_isSharedCheck_2328_ = !lean_is_exclusive(v_l_2279_);
if (v_isSharedCheck_2328_ == 0)
{
lean_object* v_unused_2329_; lean_object* v_unused_2330_; lean_object* v_unused_2331_; lean_object* v_unused_2332_; lean_object* v_unused_2333_; 
v_unused_2329_ = lean_ctor_get(v_l_2279_, 4);
lean_dec(v_unused_2329_);
v_unused_2330_ = lean_ctor_get(v_l_2279_, 3);
lean_dec(v_unused_2330_);
v_unused_2331_ = lean_ctor_get(v_l_2279_, 2);
lean_dec(v_unused_2331_);
v_unused_2332_ = lean_ctor_get(v_l_2279_, 1);
lean_dec(v_unused_2332_);
v_unused_2333_ = lean_ctor_get(v_l_2279_, 0);
lean_dec(v_unused_2333_);
v___x_2302_ = v_l_2279_;
v_isShared_2303_ = v_isSharedCheck_2328_;
goto v_resetjp_2301_;
}
else
{
lean_dec(v_l_2279_);
v___x_2302_ = lean_box(0);
v_isShared_2303_ = v_isSharedCheck_2328_;
goto v_resetjp_2301_;
}
v_resetjp_2301_:
{
lean_object* v___x_2304_; lean_object* v___x_2305_; lean_object* v___y_2307_; lean_object* v___y_2308_; lean_object* v___y_2309_; lean_object* v___y_2318_; 
v___x_2304_ = lean_nat_add(v___x_2274_, v_size_2275_);
v___x_2305_ = lean_nat_add(v___x_2304_, v_size_2276_);
lean_dec(v_size_2276_);
if (!lean_is_scalar(v_l_2295_))
{
lean_object* v_size_2326_; 
v_size_2326_ = lean_ctor_get(v_l_2295_, 0);
lean_inc(v_size_2326_);
v___y_2318_ = v_size_2326_;
goto v___jp_2317_;
}
else
{
lean_object* v___x_2327_; 
v___x_2327_ = lean_unsigned_to_nat(0u);
v___y_2318_ = v___x_2327_;
goto v___jp_2317_;
}
v___jp_2306_:
{
lean_object* v___x_2310_; lean_object* v___x_2312_; 
v___x_2310_ = lean_nat_add(v___y_2308_, v___y_2309_);
lean_dec(v___y_2309_);
lean_dec(v___y_2308_);
if (v_isShared_2303_ == 0)
{
lean_ctor_set(v___x_2302_, 4, v_r_2280_);
lean_ctor_set(v___x_2302_, 3, v_r_2296_);
lean_ctor_set(v___x_2302_, 2, v_v_2278_);
lean_ctor_set(v___x_2302_, 1, v_k_2277_);
lean_ctor_set(v___x_2302_, 0, v___x_2310_);
v___x_2312_ = v___x_2302_;
goto v_reusejp_2311_;
}
else
{
lean_object* v_reuseFailAlloc_2316_; 
v_reuseFailAlloc_2316_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2316_, 0, v___x_2310_);
lean_ctor_set(v_reuseFailAlloc_2316_, 1, v_k_2277_);
lean_ctor_set(v_reuseFailAlloc_2316_, 2, v_v_2278_);
lean_ctor_set(v_reuseFailAlloc_2316_, 3, v_r_2296_);
lean_ctor_set(v_reuseFailAlloc_2316_, 4, v_r_2280_);
v___x_2312_ = v_reuseFailAlloc_2316_;
goto v_reusejp_2311_;
}
v_reusejp_2311_:
{
lean_object* v___x_2314_; 
if (v_isShared_2291_ == 0)
{
lean_ctor_set(v___x_2290_, 4, v___x_2312_);
lean_ctor_set(v___x_2290_, 3, v___y_2307_);
lean_ctor_set(v___x_2290_, 2, v_v_2294_);
lean_ctor_set(v___x_2290_, 1, v_k_2293_);
lean_ctor_set(v___x_2290_, 0, v___x_2305_);
v___x_2314_ = v___x_2290_;
goto v_reusejp_2313_;
}
else
{
lean_object* v_reuseFailAlloc_2315_; 
v_reuseFailAlloc_2315_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2315_, 0, v___x_2305_);
lean_ctor_set(v_reuseFailAlloc_2315_, 1, v_k_2293_);
lean_ctor_set(v_reuseFailAlloc_2315_, 2, v_v_2294_);
lean_ctor_set(v_reuseFailAlloc_2315_, 3, v___y_2307_);
lean_ctor_set(v_reuseFailAlloc_2315_, 4, v___x_2312_);
v___x_2314_ = v_reuseFailAlloc_2315_;
goto v_reusejp_2313_;
}
v_reusejp_2313_:
{
return v___x_2314_;
}
}
}
v___jp_2317_:
{
lean_object* v___x_2319_; lean_object* v___x_2321_; 
v___x_2319_ = lean_nat_add(v___x_2304_, v___y_2318_);
lean_dec(v___y_2318_);
lean_dec(v___x_2304_);
if (v_isShared_2140_ == 0)
{
lean_ctor_set(v___x_2139_, 4, v_l_2295_);
lean_ctor_set(v___x_2139_, 0, v___x_2319_);
v___x_2321_ = v___x_2139_;
goto v_reusejp_2320_;
}
else
{
lean_object* v_reuseFailAlloc_2325_; 
v_reuseFailAlloc_2325_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2325_, 0, v___x_2319_);
lean_ctor_set(v_reuseFailAlloc_2325_, 1, v_k_2134_);
lean_ctor_set(v_reuseFailAlloc_2325_, 2, v_v_2135_);
lean_ctor_set(v_reuseFailAlloc_2325_, 3, v_l_2136_);
lean_ctor_set(v_reuseFailAlloc_2325_, 4, v_l_2295_);
v___x_2321_ = v_reuseFailAlloc_2325_;
goto v_reusejp_2320_;
}
v_reusejp_2320_:
{
lean_object* v___x_2322_; 
v___x_2322_ = lean_nat_add(v___x_2274_, v_size_2297_);
if (!lean_is_scalar(v_r_2296_))
{
lean_object* v_size_2323_; 
v_size_2323_ = lean_ctor_get(v_r_2296_, 0);
lean_inc(v_size_2323_);
v___y_2307_ = v___x_2321_;
v___y_2308_ = v___x_2322_;
v___y_2309_ = v_size_2323_;
goto v___jp_2306_;
}
else
{
lean_object* v___x_2324_; 
v___x_2324_ = lean_unsigned_to_nat(0u);
v___y_2307_ = v___x_2321_;
v___y_2308_ = v___x_2322_;
v___y_2309_ = v___x_2324_;
goto v___jp_2306_;
}
}
}
}
}
else
{
lean_object* v___x_2334_; lean_object* v___x_2335_; lean_object* v___x_2336_; lean_object* v___x_2338_; 
v___x_2334_ = lean_nat_add(v___x_2274_, v_size_2275_);
v___x_2335_ = lean_nat_add(v___x_2334_, v_size_2276_);
lean_dec(v_size_2276_);
v___x_2336_ = lean_nat_add(v___x_2334_, v_size_2292_);
lean_dec(v___x_2334_);
if (v_isShared_2291_ == 0)
{
lean_ctor_set(v___x_2290_, 4, v_l_2279_);
lean_ctor_set(v___x_2290_, 3, v_l_2136_);
lean_ctor_set(v___x_2290_, 2, v_v_2135_);
lean_ctor_set(v___x_2290_, 1, v_k_2134_);
lean_ctor_set(v___x_2290_, 0, v___x_2336_);
v___x_2338_ = v___x_2290_;
goto v_reusejp_2337_;
}
else
{
lean_object* v_reuseFailAlloc_2342_; 
v_reuseFailAlloc_2342_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2342_, 0, v___x_2336_);
lean_ctor_set(v_reuseFailAlloc_2342_, 1, v_k_2134_);
lean_ctor_set(v_reuseFailAlloc_2342_, 2, v_v_2135_);
lean_ctor_set(v_reuseFailAlloc_2342_, 3, v_l_2136_);
lean_ctor_set(v_reuseFailAlloc_2342_, 4, v_l_2279_);
v___x_2338_ = v_reuseFailAlloc_2342_;
goto v_reusejp_2337_;
}
v_reusejp_2337_:
{
lean_object* v___x_2340_; 
if (v_isShared_2140_ == 0)
{
lean_ctor_set(v___x_2139_, 4, v_r_2280_);
lean_ctor_set(v___x_2139_, 3, v___x_2338_);
lean_ctor_set(v___x_2139_, 2, v_v_2278_);
lean_ctor_set(v___x_2139_, 1, v_k_2277_);
lean_ctor_set(v___x_2139_, 0, v___x_2335_);
v___x_2340_ = v___x_2139_;
goto v_reusejp_2339_;
}
else
{
lean_object* v_reuseFailAlloc_2341_; 
v_reuseFailAlloc_2341_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2341_, 0, v___x_2335_);
lean_ctor_set(v_reuseFailAlloc_2341_, 1, v_k_2277_);
lean_ctor_set(v_reuseFailAlloc_2341_, 2, v_v_2278_);
lean_ctor_set(v_reuseFailAlloc_2341_, 3, v___x_2338_);
lean_ctor_set(v_reuseFailAlloc_2341_, 4, v_r_2280_);
v___x_2340_ = v_reuseFailAlloc_2341_;
goto v_reusejp_2339_;
}
v_reusejp_2339_:
{
return v___x_2340_;
}
}
}
}
}
}
else
{
lean_object* v_l_2349_; 
v_l_2349_ = lean_ctor_get(v_impl_2273_, 3);
lean_inc(v_l_2349_);
if (!lean_is_scalar(v_l_2349_))
{
lean_object* v_r_2350_; lean_object* v_k_2351_; lean_object* v_v_2352_; lean_object* v___x_2354_; uint8_t v_isShared_2355_; uint8_t v_isSharedCheck_2375_; 
v_r_2350_ = lean_ctor_get(v_impl_2273_, 4);
v_k_2351_ = lean_ctor_get(v_impl_2273_, 1);
v_v_2352_ = lean_ctor_get(v_impl_2273_, 2);
v_isSharedCheck_2375_ = !lean_is_exclusive(v_impl_2273_);
if (v_isSharedCheck_2375_ == 0)
{
lean_object* v_unused_2376_; lean_object* v_unused_2377_; 
v_unused_2376_ = lean_ctor_get(v_impl_2273_, 3);
lean_dec(v_unused_2376_);
v_unused_2377_ = lean_ctor_get(v_impl_2273_, 0);
lean_dec(v_unused_2377_);
v___x_2354_ = v_impl_2273_;
v_isShared_2355_ = v_isSharedCheck_2375_;
goto v_resetjp_2353_;
}
else
{
lean_inc(v_r_2350_);
lean_inc(v_v_2352_);
lean_inc(v_k_2351_);
lean_dec(v_impl_2273_);
v___x_2354_ = lean_box(0);
v_isShared_2355_ = v_isSharedCheck_2375_;
goto v_resetjp_2353_;
}
v_resetjp_2353_:
{
lean_object* v_k_2356_; lean_object* v_v_2357_; lean_object* v___x_2359_; uint8_t v_isShared_2360_; uint8_t v_isSharedCheck_2371_; 
v_k_2356_ = lean_ctor_get(v_l_2349_, 1);
v_v_2357_ = lean_ctor_get(v_l_2349_, 2);
v_isSharedCheck_2371_ = !lean_is_exclusive(v_l_2349_);
if (v_isSharedCheck_2371_ == 0)
{
lean_object* v_unused_2372_; lean_object* v_unused_2373_; lean_object* v_unused_2374_; 
v_unused_2372_ = lean_ctor_get(v_l_2349_, 4);
lean_dec(v_unused_2372_);
v_unused_2373_ = lean_ctor_get(v_l_2349_, 3);
lean_dec(v_unused_2373_);
v_unused_2374_ = lean_ctor_get(v_l_2349_, 0);
lean_dec(v_unused_2374_);
v___x_2359_ = v_l_2349_;
v_isShared_2360_ = v_isSharedCheck_2371_;
goto v_resetjp_2358_;
}
else
{
lean_inc(v_v_2357_);
lean_inc(v_k_2356_);
lean_dec(v_l_2349_);
v___x_2359_ = lean_box(0);
v_isShared_2360_ = v_isSharedCheck_2371_;
goto v_resetjp_2358_;
}
v_resetjp_2358_:
{
lean_object* v___x_2361_; lean_object* v___x_2363_; 
v___x_2361_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_2350_, 2);
if (v_isShared_2360_ == 0)
{
lean_ctor_set(v___x_2359_, 4, v_r_2350_);
lean_ctor_set(v___x_2359_, 3, v_r_2350_);
lean_ctor_set(v___x_2359_, 2, v_v_2135_);
lean_ctor_set(v___x_2359_, 1, v_k_2134_);
lean_ctor_set(v___x_2359_, 0, v___x_2274_);
v___x_2363_ = v___x_2359_;
goto v_reusejp_2362_;
}
else
{
lean_object* v_reuseFailAlloc_2370_; 
v_reuseFailAlloc_2370_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2370_, 0, v___x_2274_);
lean_ctor_set(v_reuseFailAlloc_2370_, 1, v_k_2134_);
lean_ctor_set(v_reuseFailAlloc_2370_, 2, v_v_2135_);
lean_ctor_set(v_reuseFailAlloc_2370_, 3, v_r_2350_);
lean_ctor_set(v_reuseFailAlloc_2370_, 4, v_r_2350_);
v___x_2363_ = v_reuseFailAlloc_2370_;
goto v_reusejp_2362_;
}
v_reusejp_2362_:
{
lean_object* v___x_2365_; 
lean_inc(v_r_2350_);
if (v_isShared_2355_ == 0)
{
lean_ctor_set(v___x_2354_, 3, v_r_2350_);
lean_ctor_set(v___x_2354_, 0, v___x_2274_);
v___x_2365_ = v___x_2354_;
goto v_reusejp_2364_;
}
else
{
lean_object* v_reuseFailAlloc_2369_; 
v_reuseFailAlloc_2369_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2369_, 0, v___x_2274_);
lean_ctor_set(v_reuseFailAlloc_2369_, 1, v_k_2351_);
lean_ctor_set(v_reuseFailAlloc_2369_, 2, v_v_2352_);
lean_ctor_set(v_reuseFailAlloc_2369_, 3, v_r_2350_);
lean_ctor_set(v_reuseFailAlloc_2369_, 4, v_r_2350_);
v___x_2365_ = v_reuseFailAlloc_2369_;
goto v_reusejp_2364_;
}
v_reusejp_2364_:
{
lean_object* v___x_2367_; 
if (v_isShared_2140_ == 0)
{
lean_ctor_set(v___x_2139_, 4, v___x_2365_);
lean_ctor_set(v___x_2139_, 3, v___x_2363_);
lean_ctor_set(v___x_2139_, 2, v_v_2357_);
lean_ctor_set(v___x_2139_, 1, v_k_2356_);
lean_ctor_set(v___x_2139_, 0, v___x_2361_);
v___x_2367_ = v___x_2139_;
goto v_reusejp_2366_;
}
else
{
lean_object* v_reuseFailAlloc_2368_; 
v_reuseFailAlloc_2368_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2368_, 0, v___x_2361_);
lean_ctor_set(v_reuseFailAlloc_2368_, 1, v_k_2356_);
lean_ctor_set(v_reuseFailAlloc_2368_, 2, v_v_2357_);
lean_ctor_set(v_reuseFailAlloc_2368_, 3, v___x_2363_);
lean_ctor_set(v_reuseFailAlloc_2368_, 4, v___x_2365_);
v___x_2367_ = v_reuseFailAlloc_2368_;
goto v_reusejp_2366_;
}
v_reusejp_2366_:
{
return v___x_2367_;
}
}
}
}
}
}
else
{
lean_object* v_r_2378_; 
v_r_2378_ = lean_ctor_get(v_impl_2273_, 4);
lean_inc(v_r_2378_);
if (!lean_is_scalar(v_r_2378_))
{
lean_object* v_k_2379_; lean_object* v_v_2380_; lean_object* v___x_2382_; uint8_t v_isShared_2383_; uint8_t v_isSharedCheck_2391_; 
v_k_2379_ = lean_ctor_get(v_impl_2273_, 1);
v_v_2380_ = lean_ctor_get(v_impl_2273_, 2);
v_isSharedCheck_2391_ = !lean_is_exclusive(v_impl_2273_);
if (v_isSharedCheck_2391_ == 0)
{
lean_object* v_unused_2392_; lean_object* v_unused_2393_; lean_object* v_unused_2394_; 
v_unused_2392_ = lean_ctor_get(v_impl_2273_, 4);
lean_dec(v_unused_2392_);
v_unused_2393_ = lean_ctor_get(v_impl_2273_, 3);
lean_dec(v_unused_2393_);
v_unused_2394_ = lean_ctor_get(v_impl_2273_, 0);
lean_dec(v_unused_2394_);
v___x_2382_ = v_impl_2273_;
v_isShared_2383_ = v_isSharedCheck_2391_;
goto v_resetjp_2381_;
}
else
{
lean_inc(v_v_2380_);
lean_inc(v_k_2379_);
lean_dec(v_impl_2273_);
v___x_2382_ = lean_box(0);
v_isShared_2383_ = v_isSharedCheck_2391_;
goto v_resetjp_2381_;
}
v_resetjp_2381_:
{
lean_object* v___x_2384_; lean_object* v___x_2386_; 
v___x_2384_ = lean_unsigned_to_nat(3u);
if (v_isShared_2383_ == 0)
{
lean_ctor_set(v___x_2382_, 4, v_l_2349_);
lean_ctor_set(v___x_2382_, 2, v_v_2135_);
lean_ctor_set(v___x_2382_, 1, v_k_2134_);
lean_ctor_set(v___x_2382_, 0, v___x_2274_);
v___x_2386_ = v___x_2382_;
goto v_reusejp_2385_;
}
else
{
lean_object* v_reuseFailAlloc_2390_; 
v_reuseFailAlloc_2390_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2390_, 0, v___x_2274_);
lean_ctor_set(v_reuseFailAlloc_2390_, 1, v_k_2134_);
lean_ctor_set(v_reuseFailAlloc_2390_, 2, v_v_2135_);
lean_ctor_set(v_reuseFailAlloc_2390_, 3, v_l_2349_);
lean_ctor_set(v_reuseFailAlloc_2390_, 4, v_l_2349_);
v___x_2386_ = v_reuseFailAlloc_2390_;
goto v_reusejp_2385_;
}
v_reusejp_2385_:
{
lean_object* v___x_2388_; 
if (v_isShared_2140_ == 0)
{
lean_ctor_set(v___x_2139_, 4, v_r_2378_);
lean_ctor_set(v___x_2139_, 3, v___x_2386_);
lean_ctor_set(v___x_2139_, 2, v_v_2380_);
lean_ctor_set(v___x_2139_, 1, v_k_2379_);
lean_ctor_set(v___x_2139_, 0, v___x_2384_);
v___x_2388_ = v___x_2139_;
goto v_reusejp_2387_;
}
else
{
lean_object* v_reuseFailAlloc_2389_; 
v_reuseFailAlloc_2389_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2389_, 0, v___x_2384_);
lean_ctor_set(v_reuseFailAlloc_2389_, 1, v_k_2379_);
lean_ctor_set(v_reuseFailAlloc_2389_, 2, v_v_2380_);
lean_ctor_set(v_reuseFailAlloc_2389_, 3, v___x_2386_);
lean_ctor_set(v_reuseFailAlloc_2389_, 4, v_r_2378_);
v___x_2388_ = v_reuseFailAlloc_2389_;
goto v_reusejp_2387_;
}
v_reusejp_2387_:
{
return v___x_2388_;
}
}
}
}
else
{
lean_object* v___x_2395_; lean_object* v___x_2397_; 
v___x_2395_ = lean_unsigned_to_nat(2u);
if (v_isShared_2140_ == 0)
{
lean_ctor_set(v___x_2139_, 4, v_impl_2273_);
lean_ctor_set(v___x_2139_, 3, v_r_2378_);
lean_ctor_set(v___x_2139_, 0, v___x_2395_);
v___x_2397_ = v___x_2139_;
goto v_reusejp_2396_;
}
else
{
lean_object* v_reuseFailAlloc_2398_; 
v_reuseFailAlloc_2398_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2398_, 0, v___x_2395_);
lean_ctor_set(v_reuseFailAlloc_2398_, 1, v_k_2134_);
lean_ctor_set(v_reuseFailAlloc_2398_, 2, v_v_2135_);
lean_ctor_set(v_reuseFailAlloc_2398_, 3, v_r_2378_);
lean_ctor_set(v_reuseFailAlloc_2398_, 4, v_impl_2273_);
v___x_2397_ = v_reuseFailAlloc_2398_;
goto v_reusejp_2396_;
}
v_reusejp_2396_:
{
return v___x_2397_;
}
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___x_2400_; lean_object* v___x_2401_; 
v___x_2400_ = lean_unsigned_to_nat(1u);
v___x_2401_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2401_, 0, v___x_2400_);
lean_ctor_set(v___x_2401_, 1, v_k_2130_);
lean_ctor_set(v___x_2401_, 2, v_v_2131_);
lean_ctor_set(v___x_2401_, 3, v_t_2132_);
lean_ctor_set(v___x_2401_, 4, v_t_2132_);
return v___x_2401_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1___redArg(lean_object* v_k_2402_, lean_object* v_t_2403_){
_start:
{
if (!lean_is_scalar(v_t_2403_))
{
lean_object* v_k_2404_; lean_object* v_v_2405_; lean_object* v_l_2406_; lean_object* v_r_2407_; lean_object* v___x_2409_; uint8_t v_isShared_2410_; uint8_t v_isSharedCheck_3034_; 
v_k_2404_ = lean_ctor_get(v_t_2403_, 1);
v_v_2405_ = lean_ctor_get(v_t_2403_, 2);
v_l_2406_ = lean_ctor_get(v_t_2403_, 3);
v_r_2407_ = lean_ctor_get(v_t_2403_, 4);
v_isSharedCheck_3034_ = !lean_is_exclusive(v_t_2403_);
if (v_isSharedCheck_3034_ == 0)
{
lean_object* v_unused_3035_; 
v_unused_3035_ = lean_ctor_get(v_t_2403_, 0);
lean_dec(v_unused_3035_);
v___x_2409_ = v_t_2403_;
v_isShared_2410_ = v_isSharedCheck_3034_;
goto v_resetjp_2408_;
}
else
{
lean_inc(v_r_2407_);
lean_inc(v_l_2406_);
lean_inc(v_v_2405_);
lean_inc(v_k_2404_);
lean_dec(v_t_2403_);
v___x_2409_ = lean_box(0);
v_isShared_2410_ = v_isSharedCheck_3034_;
goto v_resetjp_2408_;
}
v_resetjp_2408_:
{
uint8_t v___x_2411_; 
v___x_2411_ = l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0(v_k_2402_, v_k_2404_);
switch(v___x_2411_)
{
case 0:
{
lean_object* v_impl_2412_; lean_object* v___x_2413_; 
v_impl_2412_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1___redArg(v_k_2402_, v_l_2406_);
v___x_2413_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_2412_))
{
if (!lean_is_scalar(v_r_2407_))
{
lean_object* v_size_2414_; lean_object* v_size_2415_; lean_object* v_k_2416_; lean_object* v_v_2417_; lean_object* v_l_2418_; lean_object* v_r_2419_; lean_object* v___x_2420_; lean_object* v___x_2421_; uint8_t v___x_2422_; 
v_size_2414_ = lean_ctor_get(v_impl_2412_, 0);
v_size_2415_ = lean_ctor_get(v_r_2407_, 0);
v_k_2416_ = lean_ctor_get(v_r_2407_, 1);
v_v_2417_ = lean_ctor_get(v_r_2407_, 2);
v_l_2418_ = lean_ctor_get(v_r_2407_, 3);
lean_inc(v_l_2418_);
v_r_2419_ = lean_ctor_get(v_r_2407_, 4);
v___x_2420_ = lean_unsigned_to_nat(3u);
v___x_2421_ = lean_nat_mul(v___x_2420_, v_size_2414_);
v___x_2422_ = lean_nat_dec_lt(v___x_2421_, v_size_2415_);
lean_dec(v___x_2421_);
if (v___x_2422_ == 0)
{
lean_object* v___x_2423_; lean_object* v___x_2424_; lean_object* v___x_2426_; 
lean_dec(v_l_2418_);
v___x_2423_ = lean_nat_add(v___x_2413_, v_size_2414_);
v___x_2424_ = lean_nat_add(v___x_2423_, v_size_2415_);
lean_dec(v___x_2423_);
if (v_isShared_2410_ == 0)
{
lean_ctor_set(v___x_2409_, 3, v_impl_2412_);
lean_ctor_set(v___x_2409_, 0, v___x_2424_);
v___x_2426_ = v___x_2409_;
goto v_reusejp_2425_;
}
else
{
lean_object* v_reuseFailAlloc_2427_; 
v_reuseFailAlloc_2427_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2427_, 0, v___x_2424_);
lean_ctor_set(v_reuseFailAlloc_2427_, 1, v_k_2404_);
lean_ctor_set(v_reuseFailAlloc_2427_, 2, v_v_2405_);
lean_ctor_set(v_reuseFailAlloc_2427_, 3, v_impl_2412_);
lean_ctor_set(v_reuseFailAlloc_2427_, 4, v_r_2407_);
v___x_2426_ = v_reuseFailAlloc_2427_;
goto v_reusejp_2425_;
}
v_reusejp_2425_:
{
return v___x_2426_;
}
}
else
{
lean_object* v___x_2429_; uint8_t v_isShared_2430_; uint8_t v_isSharedCheck_2482_; 
lean_inc(v_r_2419_);
lean_inc(v_v_2417_);
lean_inc(v_k_2416_);
lean_inc(v_size_2415_);
v_isSharedCheck_2482_ = !lean_is_exclusive(v_r_2407_);
if (v_isSharedCheck_2482_ == 0)
{
lean_object* v_unused_2483_; lean_object* v_unused_2484_; lean_object* v_unused_2485_; lean_object* v_unused_2486_; lean_object* v_unused_2487_; 
v_unused_2483_ = lean_ctor_get(v_r_2407_, 4);
lean_dec(v_unused_2483_);
v_unused_2484_ = lean_ctor_get(v_r_2407_, 3);
lean_dec(v_unused_2484_);
v_unused_2485_ = lean_ctor_get(v_r_2407_, 2);
lean_dec(v_unused_2485_);
v_unused_2486_ = lean_ctor_get(v_r_2407_, 1);
lean_dec(v_unused_2486_);
v_unused_2487_ = lean_ctor_get(v_r_2407_, 0);
lean_dec(v_unused_2487_);
v___x_2429_ = v_r_2407_;
v_isShared_2430_ = v_isSharedCheck_2482_;
goto v_resetjp_2428_;
}
else
{
lean_dec(v_r_2407_);
v___x_2429_ = lean_box(0);
v_isShared_2430_ = v_isSharedCheck_2482_;
goto v_resetjp_2428_;
}
v_resetjp_2428_:
{
lean_object* v_size_2431_; lean_object* v_k_2432_; lean_object* v_v_2433_; lean_object* v_l_2434_; lean_object* v_r_2435_; lean_object* v_size_2436_; lean_object* v___x_2437_; lean_object* v___x_2438_; uint8_t v___x_2439_; 
v_size_2431_ = lean_ctor_get(v_l_2418_, 0);
v_k_2432_ = lean_ctor_get(v_l_2418_, 1);
v_v_2433_ = lean_ctor_get(v_l_2418_, 2);
v_l_2434_ = lean_ctor_get(v_l_2418_, 3);
v_r_2435_ = lean_ctor_get(v_l_2418_, 4);
v_size_2436_ = lean_ctor_get(v_r_2419_, 0);
v___x_2437_ = lean_unsigned_to_nat(2u);
v___x_2438_ = lean_nat_mul(v___x_2437_, v_size_2436_);
v___x_2439_ = lean_nat_dec_lt(v_size_2431_, v___x_2438_);
lean_dec(v___x_2438_);
if (v___x_2439_ == 0)
{
lean_object* v___x_2441_; uint8_t v_isShared_2442_; uint8_t v_isSharedCheck_2467_; 
lean_inc(v_r_2435_);
lean_inc(v_l_2434_);
lean_inc(v_v_2433_);
lean_inc(v_k_2432_);
v_isSharedCheck_2467_ = !lean_is_exclusive(v_l_2418_);
if (v_isSharedCheck_2467_ == 0)
{
lean_object* v_unused_2468_; lean_object* v_unused_2469_; lean_object* v_unused_2470_; lean_object* v_unused_2471_; lean_object* v_unused_2472_; 
v_unused_2468_ = lean_ctor_get(v_l_2418_, 4);
lean_dec(v_unused_2468_);
v_unused_2469_ = lean_ctor_get(v_l_2418_, 3);
lean_dec(v_unused_2469_);
v_unused_2470_ = lean_ctor_get(v_l_2418_, 2);
lean_dec(v_unused_2470_);
v_unused_2471_ = lean_ctor_get(v_l_2418_, 1);
lean_dec(v_unused_2471_);
v_unused_2472_ = lean_ctor_get(v_l_2418_, 0);
lean_dec(v_unused_2472_);
v___x_2441_ = v_l_2418_;
v_isShared_2442_ = v_isSharedCheck_2467_;
goto v_resetjp_2440_;
}
else
{
lean_dec(v_l_2418_);
v___x_2441_ = lean_box(0);
v_isShared_2442_ = v_isSharedCheck_2467_;
goto v_resetjp_2440_;
}
v_resetjp_2440_:
{
lean_object* v___x_2443_; lean_object* v___x_2444_; lean_object* v___y_2446_; lean_object* v___y_2447_; lean_object* v___y_2448_; lean_object* v___y_2457_; 
v___x_2443_ = lean_nat_add(v___x_2413_, v_size_2414_);
v___x_2444_ = lean_nat_add(v___x_2443_, v_size_2415_);
lean_dec(v_size_2415_);
if (!lean_is_scalar(v_l_2434_))
{
lean_object* v_size_2465_; 
v_size_2465_ = lean_ctor_get(v_l_2434_, 0);
lean_inc(v_size_2465_);
v___y_2457_ = v_size_2465_;
goto v___jp_2456_;
}
else
{
lean_object* v___x_2466_; 
v___x_2466_ = lean_unsigned_to_nat(0u);
v___y_2457_ = v___x_2466_;
goto v___jp_2456_;
}
v___jp_2445_:
{
lean_object* v___x_2449_; lean_object* v___x_2451_; 
v___x_2449_ = lean_nat_add(v___y_2447_, v___y_2448_);
lean_dec(v___y_2448_);
lean_dec(v___y_2447_);
if (v_isShared_2442_ == 0)
{
lean_ctor_set(v___x_2441_, 4, v_r_2419_);
lean_ctor_set(v___x_2441_, 3, v_r_2435_);
lean_ctor_set(v___x_2441_, 2, v_v_2417_);
lean_ctor_set(v___x_2441_, 1, v_k_2416_);
lean_ctor_set(v___x_2441_, 0, v___x_2449_);
v___x_2451_ = v___x_2441_;
goto v_reusejp_2450_;
}
else
{
lean_object* v_reuseFailAlloc_2455_; 
v_reuseFailAlloc_2455_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2455_, 0, v___x_2449_);
lean_ctor_set(v_reuseFailAlloc_2455_, 1, v_k_2416_);
lean_ctor_set(v_reuseFailAlloc_2455_, 2, v_v_2417_);
lean_ctor_set(v_reuseFailAlloc_2455_, 3, v_r_2435_);
lean_ctor_set(v_reuseFailAlloc_2455_, 4, v_r_2419_);
v___x_2451_ = v_reuseFailAlloc_2455_;
goto v_reusejp_2450_;
}
v_reusejp_2450_:
{
lean_object* v___x_2453_; 
if (v_isShared_2430_ == 0)
{
lean_ctor_set(v___x_2429_, 4, v___x_2451_);
lean_ctor_set(v___x_2429_, 3, v___y_2446_);
lean_ctor_set(v___x_2429_, 2, v_v_2433_);
lean_ctor_set(v___x_2429_, 1, v_k_2432_);
lean_ctor_set(v___x_2429_, 0, v___x_2444_);
v___x_2453_ = v___x_2429_;
goto v_reusejp_2452_;
}
else
{
lean_object* v_reuseFailAlloc_2454_; 
v_reuseFailAlloc_2454_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2454_, 0, v___x_2444_);
lean_ctor_set(v_reuseFailAlloc_2454_, 1, v_k_2432_);
lean_ctor_set(v_reuseFailAlloc_2454_, 2, v_v_2433_);
lean_ctor_set(v_reuseFailAlloc_2454_, 3, v___y_2446_);
lean_ctor_set(v_reuseFailAlloc_2454_, 4, v___x_2451_);
v___x_2453_ = v_reuseFailAlloc_2454_;
goto v_reusejp_2452_;
}
v_reusejp_2452_:
{
return v___x_2453_;
}
}
}
v___jp_2456_:
{
lean_object* v___x_2458_; lean_object* v___x_2460_; 
v___x_2458_ = lean_nat_add(v___x_2443_, v___y_2457_);
lean_dec(v___y_2457_);
lean_dec(v___x_2443_);
if (v_isShared_2410_ == 0)
{
lean_ctor_set(v___x_2409_, 4, v_l_2434_);
lean_ctor_set(v___x_2409_, 3, v_impl_2412_);
lean_ctor_set(v___x_2409_, 0, v___x_2458_);
v___x_2460_ = v___x_2409_;
goto v_reusejp_2459_;
}
else
{
lean_object* v_reuseFailAlloc_2464_; 
v_reuseFailAlloc_2464_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2464_, 0, v___x_2458_);
lean_ctor_set(v_reuseFailAlloc_2464_, 1, v_k_2404_);
lean_ctor_set(v_reuseFailAlloc_2464_, 2, v_v_2405_);
lean_ctor_set(v_reuseFailAlloc_2464_, 3, v_impl_2412_);
lean_ctor_set(v_reuseFailAlloc_2464_, 4, v_l_2434_);
v___x_2460_ = v_reuseFailAlloc_2464_;
goto v_reusejp_2459_;
}
v_reusejp_2459_:
{
lean_object* v___x_2461_; 
v___x_2461_ = lean_nat_add(v___x_2413_, v_size_2436_);
if (!lean_is_scalar(v_r_2435_))
{
lean_object* v_size_2462_; 
v_size_2462_ = lean_ctor_get(v_r_2435_, 0);
lean_inc(v_size_2462_);
v___y_2446_ = v___x_2460_;
v___y_2447_ = v___x_2461_;
v___y_2448_ = v_size_2462_;
goto v___jp_2445_;
}
else
{
lean_object* v___x_2463_; 
v___x_2463_ = lean_unsigned_to_nat(0u);
v___y_2446_ = v___x_2460_;
v___y_2447_ = v___x_2461_;
v___y_2448_ = v___x_2463_;
goto v___jp_2445_;
}
}
}
}
}
else
{
lean_object* v___x_2473_; lean_object* v___x_2474_; lean_object* v___x_2475_; lean_object* v___x_2477_; 
v___x_2473_ = lean_nat_add(v___x_2413_, v_size_2414_);
v___x_2474_ = lean_nat_add(v___x_2473_, v_size_2415_);
lean_dec(v_size_2415_);
v___x_2475_ = lean_nat_add(v___x_2473_, v_size_2431_);
lean_dec(v___x_2473_);
if (v_isShared_2430_ == 0)
{
lean_ctor_set(v___x_2429_, 4, v_l_2418_);
lean_ctor_set(v___x_2429_, 3, v_impl_2412_);
lean_ctor_set(v___x_2429_, 2, v_v_2405_);
lean_ctor_set(v___x_2429_, 1, v_k_2404_);
lean_ctor_set(v___x_2429_, 0, v___x_2475_);
v___x_2477_ = v___x_2429_;
goto v_reusejp_2476_;
}
else
{
lean_object* v_reuseFailAlloc_2481_; 
v_reuseFailAlloc_2481_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2481_, 0, v___x_2475_);
lean_ctor_set(v_reuseFailAlloc_2481_, 1, v_k_2404_);
lean_ctor_set(v_reuseFailAlloc_2481_, 2, v_v_2405_);
lean_ctor_set(v_reuseFailAlloc_2481_, 3, v_impl_2412_);
lean_ctor_set(v_reuseFailAlloc_2481_, 4, v_l_2418_);
v___x_2477_ = v_reuseFailAlloc_2481_;
goto v_reusejp_2476_;
}
v_reusejp_2476_:
{
lean_object* v___x_2479_; 
if (v_isShared_2410_ == 0)
{
lean_ctor_set(v___x_2409_, 4, v_r_2419_);
lean_ctor_set(v___x_2409_, 3, v___x_2477_);
lean_ctor_set(v___x_2409_, 2, v_v_2417_);
lean_ctor_set(v___x_2409_, 1, v_k_2416_);
lean_ctor_set(v___x_2409_, 0, v___x_2474_);
v___x_2479_ = v___x_2409_;
goto v_reusejp_2478_;
}
else
{
lean_object* v_reuseFailAlloc_2480_; 
v_reuseFailAlloc_2480_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2480_, 0, v___x_2474_);
lean_ctor_set(v_reuseFailAlloc_2480_, 1, v_k_2416_);
lean_ctor_set(v_reuseFailAlloc_2480_, 2, v_v_2417_);
lean_ctor_set(v_reuseFailAlloc_2480_, 3, v___x_2477_);
lean_ctor_set(v_reuseFailAlloc_2480_, 4, v_r_2419_);
v___x_2479_ = v_reuseFailAlloc_2480_;
goto v_reusejp_2478_;
}
v_reusejp_2478_:
{
return v___x_2479_;
}
}
}
}
}
}
else
{
lean_object* v_size_2488_; lean_object* v___x_2489_; lean_object* v___x_2491_; 
v_size_2488_ = lean_ctor_get(v_impl_2412_, 0);
v___x_2489_ = lean_nat_add(v___x_2413_, v_size_2488_);
if (v_isShared_2410_ == 0)
{
lean_ctor_set(v___x_2409_, 3, v_impl_2412_);
lean_ctor_set(v___x_2409_, 0, v___x_2489_);
v___x_2491_ = v___x_2409_;
goto v_reusejp_2490_;
}
else
{
lean_object* v_reuseFailAlloc_2492_; 
v_reuseFailAlloc_2492_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2492_, 0, v___x_2489_);
lean_ctor_set(v_reuseFailAlloc_2492_, 1, v_k_2404_);
lean_ctor_set(v_reuseFailAlloc_2492_, 2, v_v_2405_);
lean_ctor_set(v_reuseFailAlloc_2492_, 3, v_impl_2412_);
lean_ctor_set(v_reuseFailAlloc_2492_, 4, v_r_2407_);
v___x_2491_ = v_reuseFailAlloc_2492_;
goto v_reusejp_2490_;
}
v_reusejp_2490_:
{
return v___x_2491_;
}
}
}
else
{
if (!lean_is_scalar(v_r_2407_))
{
lean_object* v_l_2493_; 
v_l_2493_ = lean_ctor_get(v_r_2407_, 3);
lean_inc(v_l_2493_);
if (!lean_is_scalar(v_l_2493_))
{
lean_object* v_r_2494_; 
v_r_2494_ = lean_ctor_get(v_r_2407_, 4);
lean_inc(v_r_2494_);
if (!lean_is_scalar(v_r_2494_))
{
lean_object* v_size_2495_; lean_object* v_k_2496_; lean_object* v_v_2497_; lean_object* v___x_2499_; uint8_t v_isShared_2500_; uint8_t v_isSharedCheck_2510_; 
v_size_2495_ = lean_ctor_get(v_r_2407_, 0);
v_k_2496_ = lean_ctor_get(v_r_2407_, 1);
v_v_2497_ = lean_ctor_get(v_r_2407_, 2);
v_isSharedCheck_2510_ = !lean_is_exclusive(v_r_2407_);
if (v_isSharedCheck_2510_ == 0)
{
lean_object* v_unused_2511_; lean_object* v_unused_2512_; 
v_unused_2511_ = lean_ctor_get(v_r_2407_, 4);
lean_dec(v_unused_2511_);
v_unused_2512_ = lean_ctor_get(v_r_2407_, 3);
lean_dec(v_unused_2512_);
v___x_2499_ = v_r_2407_;
v_isShared_2500_ = v_isSharedCheck_2510_;
goto v_resetjp_2498_;
}
else
{
lean_inc(v_v_2497_);
lean_inc(v_k_2496_);
lean_inc(v_size_2495_);
lean_dec(v_r_2407_);
v___x_2499_ = lean_box(0);
v_isShared_2500_ = v_isSharedCheck_2510_;
goto v_resetjp_2498_;
}
v_resetjp_2498_:
{
lean_object* v_size_2501_; lean_object* v___x_2502_; lean_object* v___x_2503_; lean_object* v___x_2505_; 
v_size_2501_ = lean_ctor_get(v_l_2493_, 0);
v___x_2502_ = lean_nat_add(v___x_2413_, v_size_2495_);
lean_dec(v_size_2495_);
v___x_2503_ = lean_nat_add(v___x_2413_, v_size_2501_);
if (v_isShared_2500_ == 0)
{
lean_ctor_set(v___x_2499_, 4, v_l_2493_);
lean_ctor_set(v___x_2499_, 3, v_impl_2412_);
lean_ctor_set(v___x_2499_, 2, v_v_2405_);
lean_ctor_set(v___x_2499_, 1, v_k_2404_);
lean_ctor_set(v___x_2499_, 0, v___x_2503_);
v___x_2505_ = v___x_2499_;
goto v_reusejp_2504_;
}
else
{
lean_object* v_reuseFailAlloc_2509_; 
v_reuseFailAlloc_2509_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2509_, 0, v___x_2503_);
lean_ctor_set(v_reuseFailAlloc_2509_, 1, v_k_2404_);
lean_ctor_set(v_reuseFailAlloc_2509_, 2, v_v_2405_);
lean_ctor_set(v_reuseFailAlloc_2509_, 3, v_impl_2412_);
lean_ctor_set(v_reuseFailAlloc_2509_, 4, v_l_2493_);
v___x_2505_ = v_reuseFailAlloc_2509_;
goto v_reusejp_2504_;
}
v_reusejp_2504_:
{
lean_object* v___x_2507_; 
if (v_isShared_2410_ == 0)
{
lean_ctor_set(v___x_2409_, 4, v_r_2494_);
lean_ctor_set(v___x_2409_, 3, v___x_2505_);
lean_ctor_set(v___x_2409_, 2, v_v_2497_);
lean_ctor_set(v___x_2409_, 1, v_k_2496_);
lean_ctor_set(v___x_2409_, 0, v___x_2502_);
v___x_2507_ = v___x_2409_;
goto v_reusejp_2506_;
}
else
{
lean_object* v_reuseFailAlloc_2508_; 
v_reuseFailAlloc_2508_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2508_, 0, v___x_2502_);
lean_ctor_set(v_reuseFailAlloc_2508_, 1, v_k_2496_);
lean_ctor_set(v_reuseFailAlloc_2508_, 2, v_v_2497_);
lean_ctor_set(v_reuseFailAlloc_2508_, 3, v___x_2505_);
lean_ctor_set(v_reuseFailAlloc_2508_, 4, v_r_2494_);
v___x_2507_ = v_reuseFailAlloc_2508_;
goto v_reusejp_2506_;
}
v_reusejp_2506_:
{
return v___x_2507_;
}
}
}
}
else
{
lean_object* v_k_2513_; lean_object* v_v_2514_; lean_object* v___x_2516_; uint8_t v_isShared_2517_; uint8_t v_isSharedCheck_2537_; 
v_k_2513_ = lean_ctor_get(v_r_2407_, 1);
v_v_2514_ = lean_ctor_get(v_r_2407_, 2);
v_isSharedCheck_2537_ = !lean_is_exclusive(v_r_2407_);
if (v_isSharedCheck_2537_ == 0)
{
lean_object* v_unused_2538_; lean_object* v_unused_2539_; lean_object* v_unused_2540_; 
v_unused_2538_ = lean_ctor_get(v_r_2407_, 4);
lean_dec(v_unused_2538_);
v_unused_2539_ = lean_ctor_get(v_r_2407_, 3);
lean_dec(v_unused_2539_);
v_unused_2540_ = lean_ctor_get(v_r_2407_, 0);
lean_dec(v_unused_2540_);
v___x_2516_ = v_r_2407_;
v_isShared_2517_ = v_isSharedCheck_2537_;
goto v_resetjp_2515_;
}
else
{
lean_inc(v_v_2514_);
lean_inc(v_k_2513_);
lean_dec(v_r_2407_);
v___x_2516_ = lean_box(0);
v_isShared_2517_ = v_isSharedCheck_2537_;
goto v_resetjp_2515_;
}
v_resetjp_2515_:
{
lean_object* v_k_2518_; lean_object* v_v_2519_; lean_object* v___x_2521_; uint8_t v_isShared_2522_; uint8_t v_isSharedCheck_2533_; 
v_k_2518_ = lean_ctor_get(v_l_2493_, 1);
v_v_2519_ = lean_ctor_get(v_l_2493_, 2);
v_isSharedCheck_2533_ = !lean_is_exclusive(v_l_2493_);
if (v_isSharedCheck_2533_ == 0)
{
lean_object* v_unused_2534_; lean_object* v_unused_2535_; lean_object* v_unused_2536_; 
v_unused_2534_ = lean_ctor_get(v_l_2493_, 4);
lean_dec(v_unused_2534_);
v_unused_2535_ = lean_ctor_get(v_l_2493_, 3);
lean_dec(v_unused_2535_);
v_unused_2536_ = lean_ctor_get(v_l_2493_, 0);
lean_dec(v_unused_2536_);
v___x_2521_ = v_l_2493_;
v_isShared_2522_ = v_isSharedCheck_2533_;
goto v_resetjp_2520_;
}
else
{
lean_inc(v_v_2519_);
lean_inc(v_k_2518_);
lean_dec(v_l_2493_);
v___x_2521_ = lean_box(0);
v_isShared_2522_ = v_isSharedCheck_2533_;
goto v_resetjp_2520_;
}
v_resetjp_2520_:
{
lean_object* v___x_2523_; lean_object* v___x_2525_; 
v___x_2523_ = lean_unsigned_to_nat(3u);
if (v_isShared_2522_ == 0)
{
lean_ctor_set(v___x_2521_, 4, v_r_2494_);
lean_ctor_set(v___x_2521_, 3, v_r_2494_);
lean_ctor_set(v___x_2521_, 2, v_v_2405_);
lean_ctor_set(v___x_2521_, 1, v_k_2404_);
lean_ctor_set(v___x_2521_, 0, v___x_2413_);
v___x_2525_ = v___x_2521_;
goto v_reusejp_2524_;
}
else
{
lean_object* v_reuseFailAlloc_2532_; 
v_reuseFailAlloc_2532_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2532_, 0, v___x_2413_);
lean_ctor_set(v_reuseFailAlloc_2532_, 1, v_k_2404_);
lean_ctor_set(v_reuseFailAlloc_2532_, 2, v_v_2405_);
lean_ctor_set(v_reuseFailAlloc_2532_, 3, v_r_2494_);
lean_ctor_set(v_reuseFailAlloc_2532_, 4, v_r_2494_);
v___x_2525_ = v_reuseFailAlloc_2532_;
goto v_reusejp_2524_;
}
v_reusejp_2524_:
{
lean_object* v___x_2527_; 
if (v_isShared_2517_ == 0)
{
lean_ctor_set(v___x_2516_, 3, v_r_2494_);
lean_ctor_set(v___x_2516_, 0, v___x_2413_);
v___x_2527_ = v___x_2516_;
goto v_reusejp_2526_;
}
else
{
lean_object* v_reuseFailAlloc_2531_; 
v_reuseFailAlloc_2531_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2531_, 0, v___x_2413_);
lean_ctor_set(v_reuseFailAlloc_2531_, 1, v_k_2513_);
lean_ctor_set(v_reuseFailAlloc_2531_, 2, v_v_2514_);
lean_ctor_set(v_reuseFailAlloc_2531_, 3, v_r_2494_);
lean_ctor_set(v_reuseFailAlloc_2531_, 4, v_r_2494_);
v___x_2527_ = v_reuseFailAlloc_2531_;
goto v_reusejp_2526_;
}
v_reusejp_2526_:
{
lean_object* v___x_2529_; 
if (v_isShared_2410_ == 0)
{
lean_ctor_set(v___x_2409_, 4, v___x_2527_);
lean_ctor_set(v___x_2409_, 3, v___x_2525_);
lean_ctor_set(v___x_2409_, 2, v_v_2519_);
lean_ctor_set(v___x_2409_, 1, v_k_2518_);
lean_ctor_set(v___x_2409_, 0, v___x_2523_);
v___x_2529_ = v___x_2409_;
goto v_reusejp_2528_;
}
else
{
lean_object* v_reuseFailAlloc_2530_; 
v_reuseFailAlloc_2530_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2530_, 0, v___x_2523_);
lean_ctor_set(v_reuseFailAlloc_2530_, 1, v_k_2518_);
lean_ctor_set(v_reuseFailAlloc_2530_, 2, v_v_2519_);
lean_ctor_set(v_reuseFailAlloc_2530_, 3, v___x_2525_);
lean_ctor_set(v_reuseFailAlloc_2530_, 4, v___x_2527_);
v___x_2529_ = v_reuseFailAlloc_2530_;
goto v_reusejp_2528_;
}
v_reusejp_2528_:
{
return v___x_2529_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_2541_; 
v_r_2541_ = lean_ctor_get(v_r_2407_, 4);
lean_inc(v_r_2541_);
if (!lean_is_scalar(v_r_2541_))
{
lean_object* v_k_2542_; lean_object* v_v_2543_; lean_object* v___x_2545_; uint8_t v_isShared_2546_; uint8_t v_isSharedCheck_2554_; 
v_k_2542_ = lean_ctor_get(v_r_2407_, 1);
v_v_2543_ = lean_ctor_get(v_r_2407_, 2);
v_isSharedCheck_2554_ = !lean_is_exclusive(v_r_2407_);
if (v_isSharedCheck_2554_ == 0)
{
lean_object* v_unused_2555_; lean_object* v_unused_2556_; lean_object* v_unused_2557_; 
v_unused_2555_ = lean_ctor_get(v_r_2407_, 4);
lean_dec(v_unused_2555_);
v_unused_2556_ = lean_ctor_get(v_r_2407_, 3);
lean_dec(v_unused_2556_);
v_unused_2557_ = lean_ctor_get(v_r_2407_, 0);
lean_dec(v_unused_2557_);
v___x_2545_ = v_r_2407_;
v_isShared_2546_ = v_isSharedCheck_2554_;
goto v_resetjp_2544_;
}
else
{
lean_inc(v_v_2543_);
lean_inc(v_k_2542_);
lean_dec(v_r_2407_);
v___x_2545_ = lean_box(0);
v_isShared_2546_ = v_isSharedCheck_2554_;
goto v_resetjp_2544_;
}
v_resetjp_2544_:
{
lean_object* v___x_2547_; lean_object* v___x_2549_; 
v___x_2547_ = lean_unsigned_to_nat(3u);
if (v_isShared_2546_ == 0)
{
lean_ctor_set(v___x_2545_, 4, v_l_2493_);
lean_ctor_set(v___x_2545_, 2, v_v_2405_);
lean_ctor_set(v___x_2545_, 1, v_k_2404_);
lean_ctor_set(v___x_2545_, 0, v___x_2413_);
v___x_2549_ = v___x_2545_;
goto v_reusejp_2548_;
}
else
{
lean_object* v_reuseFailAlloc_2553_; 
v_reuseFailAlloc_2553_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2553_, 0, v___x_2413_);
lean_ctor_set(v_reuseFailAlloc_2553_, 1, v_k_2404_);
lean_ctor_set(v_reuseFailAlloc_2553_, 2, v_v_2405_);
lean_ctor_set(v_reuseFailAlloc_2553_, 3, v_l_2493_);
lean_ctor_set(v_reuseFailAlloc_2553_, 4, v_l_2493_);
v___x_2549_ = v_reuseFailAlloc_2553_;
goto v_reusejp_2548_;
}
v_reusejp_2548_:
{
lean_object* v___x_2551_; 
if (v_isShared_2410_ == 0)
{
lean_ctor_set(v___x_2409_, 4, v_r_2541_);
lean_ctor_set(v___x_2409_, 3, v___x_2549_);
lean_ctor_set(v___x_2409_, 2, v_v_2543_);
lean_ctor_set(v___x_2409_, 1, v_k_2542_);
lean_ctor_set(v___x_2409_, 0, v___x_2547_);
v___x_2551_ = v___x_2409_;
goto v_reusejp_2550_;
}
else
{
lean_object* v_reuseFailAlloc_2552_; 
v_reuseFailAlloc_2552_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2552_, 0, v___x_2547_);
lean_ctor_set(v_reuseFailAlloc_2552_, 1, v_k_2542_);
lean_ctor_set(v_reuseFailAlloc_2552_, 2, v_v_2543_);
lean_ctor_set(v_reuseFailAlloc_2552_, 3, v___x_2549_);
lean_ctor_set(v_reuseFailAlloc_2552_, 4, v_r_2541_);
v___x_2551_ = v_reuseFailAlloc_2552_;
goto v_reusejp_2550_;
}
v_reusejp_2550_:
{
return v___x_2551_;
}
}
}
}
else
{
lean_object* v_size_2558_; lean_object* v_k_2559_; lean_object* v_v_2560_; lean_object* v___x_2562_; uint8_t v_isShared_2563_; uint8_t v_isSharedCheck_2571_; 
v_size_2558_ = lean_ctor_get(v_r_2407_, 0);
v_k_2559_ = lean_ctor_get(v_r_2407_, 1);
v_v_2560_ = lean_ctor_get(v_r_2407_, 2);
v_isSharedCheck_2571_ = !lean_is_exclusive(v_r_2407_);
if (v_isSharedCheck_2571_ == 0)
{
lean_object* v_unused_2572_; lean_object* v_unused_2573_; 
v_unused_2572_ = lean_ctor_get(v_r_2407_, 4);
lean_dec(v_unused_2572_);
v_unused_2573_ = lean_ctor_get(v_r_2407_, 3);
lean_dec(v_unused_2573_);
v___x_2562_ = v_r_2407_;
v_isShared_2563_ = v_isSharedCheck_2571_;
goto v_resetjp_2561_;
}
else
{
lean_inc(v_v_2560_);
lean_inc(v_k_2559_);
lean_inc(v_size_2558_);
lean_dec(v_r_2407_);
v___x_2562_ = lean_box(0);
v_isShared_2563_ = v_isSharedCheck_2571_;
goto v_resetjp_2561_;
}
v_resetjp_2561_:
{
lean_object* v___x_2565_; 
if (v_isShared_2563_ == 0)
{
lean_ctor_set(v___x_2562_, 3, v_r_2541_);
v___x_2565_ = v___x_2562_;
goto v_reusejp_2564_;
}
else
{
lean_object* v_reuseFailAlloc_2570_; 
v_reuseFailAlloc_2570_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2570_, 0, v_size_2558_);
lean_ctor_set(v_reuseFailAlloc_2570_, 1, v_k_2559_);
lean_ctor_set(v_reuseFailAlloc_2570_, 2, v_v_2560_);
lean_ctor_set(v_reuseFailAlloc_2570_, 3, v_r_2541_);
lean_ctor_set(v_reuseFailAlloc_2570_, 4, v_r_2541_);
v___x_2565_ = v_reuseFailAlloc_2570_;
goto v_reusejp_2564_;
}
v_reusejp_2564_:
{
lean_object* v___x_2566_; lean_object* v___x_2568_; 
v___x_2566_ = lean_unsigned_to_nat(2u);
if (v_isShared_2410_ == 0)
{
lean_ctor_set(v___x_2409_, 4, v___x_2565_);
lean_ctor_set(v___x_2409_, 3, v_r_2541_);
lean_ctor_set(v___x_2409_, 0, v___x_2566_);
v___x_2568_ = v___x_2409_;
goto v_reusejp_2567_;
}
else
{
lean_object* v_reuseFailAlloc_2569_; 
v_reuseFailAlloc_2569_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2569_, 0, v___x_2566_);
lean_ctor_set(v_reuseFailAlloc_2569_, 1, v_k_2404_);
lean_ctor_set(v_reuseFailAlloc_2569_, 2, v_v_2405_);
lean_ctor_set(v_reuseFailAlloc_2569_, 3, v_r_2541_);
lean_ctor_set(v_reuseFailAlloc_2569_, 4, v___x_2565_);
v___x_2568_ = v_reuseFailAlloc_2569_;
goto v_reusejp_2567_;
}
v_reusejp_2567_:
{
return v___x_2568_;
}
}
}
}
}
}
else
{
lean_object* v___x_2575_; 
if (v_isShared_2410_ == 0)
{
lean_ctor_set(v___x_2409_, 3, v_r_2407_);
lean_ctor_set(v___x_2409_, 0, v___x_2413_);
v___x_2575_ = v___x_2409_;
goto v_reusejp_2574_;
}
else
{
lean_object* v_reuseFailAlloc_2576_; 
v_reuseFailAlloc_2576_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2576_, 0, v___x_2413_);
lean_ctor_set(v_reuseFailAlloc_2576_, 1, v_k_2404_);
lean_ctor_set(v_reuseFailAlloc_2576_, 2, v_v_2405_);
lean_ctor_set(v_reuseFailAlloc_2576_, 3, v_r_2407_);
lean_ctor_set(v_reuseFailAlloc_2576_, 4, v_r_2407_);
v___x_2575_ = v_reuseFailAlloc_2576_;
goto v_reusejp_2574_;
}
v_reusejp_2574_:
{
return v___x_2575_;
}
}
}
}
case 1:
{
lean_del_object(v___x_2409_);
lean_dec(v_v_2405_);
lean_dec(v_k_2404_);
if (!lean_is_scalar(v_l_2406_))
{
if (!lean_is_scalar(v_r_2407_))
{
lean_object* v_size_2577_; lean_object* v_k_2578_; lean_object* v_v_2579_; lean_object* v_l_2580_; lean_object* v_r_2581_; lean_object* v_size_2582_; lean_object* v_k_2583_; lean_object* v_v_2584_; lean_object* v_l_2585_; lean_object* v_r_2586_; lean_object* v___x_2587_; uint8_t v___x_2588_; 
v_size_2577_ = lean_ctor_get(v_l_2406_, 0);
v_k_2578_ = lean_ctor_get(v_l_2406_, 1);
v_v_2579_ = lean_ctor_get(v_l_2406_, 2);
v_l_2580_ = lean_ctor_get(v_l_2406_, 3);
v_r_2581_ = lean_ctor_get(v_l_2406_, 4);
lean_inc(v_r_2581_);
v_size_2582_ = lean_ctor_get(v_r_2407_, 0);
v_k_2583_ = lean_ctor_get(v_r_2407_, 1);
v_v_2584_ = lean_ctor_get(v_r_2407_, 2);
v_l_2585_ = lean_ctor_get(v_r_2407_, 3);
lean_inc(v_l_2585_);
v_r_2586_ = lean_ctor_get(v_r_2407_, 4);
v___x_2587_ = lean_unsigned_to_nat(1u);
v___x_2588_ = lean_nat_dec_lt(v_size_2577_, v_size_2582_);
if (v___x_2588_ == 0)
{
lean_object* v___x_2590_; uint8_t v_isShared_2591_; uint8_t v_isSharedCheck_2724_; 
lean_inc(v_l_2580_);
lean_inc(v_v_2579_);
lean_inc(v_k_2578_);
v_isSharedCheck_2724_ = !lean_is_exclusive(v_l_2406_);
if (v_isSharedCheck_2724_ == 0)
{
lean_object* v_unused_2725_; lean_object* v_unused_2726_; lean_object* v_unused_2727_; lean_object* v_unused_2728_; lean_object* v_unused_2729_; 
v_unused_2725_ = lean_ctor_get(v_l_2406_, 4);
lean_dec(v_unused_2725_);
v_unused_2726_ = lean_ctor_get(v_l_2406_, 3);
lean_dec(v_unused_2726_);
v_unused_2727_ = lean_ctor_get(v_l_2406_, 2);
lean_dec(v_unused_2727_);
v_unused_2728_ = lean_ctor_get(v_l_2406_, 1);
lean_dec(v_unused_2728_);
v_unused_2729_ = lean_ctor_get(v_l_2406_, 0);
lean_dec(v_unused_2729_);
v___x_2590_ = v_l_2406_;
v_isShared_2591_ = v_isSharedCheck_2724_;
goto v_resetjp_2589_;
}
else
{
lean_dec(v_l_2406_);
v___x_2590_ = lean_box(0);
v_isShared_2591_ = v_isSharedCheck_2724_;
goto v_resetjp_2589_;
}
v_resetjp_2589_:
{
lean_object* v___x_2592_; lean_object* v_tree_2593_; 
v___x_2592_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_2578_, v_v_2579_, v_l_2580_, v_r_2581_);
v_tree_2593_ = lean_ctor_get(v___x_2592_, 2);
if (!lean_is_scalar(v_tree_2593_))
{
lean_object* v_k_2594_; lean_object* v_v_2595_; lean_object* v_size_2596_; lean_object* v___x_2597_; lean_object* v___x_2598_; uint8_t v___x_2599_; 
lean_inc_ref(v_tree_2593_);
v_k_2594_ = lean_ctor_get(v___x_2592_, 0);
lean_inc(v_k_2594_);
v_v_2595_ = lean_ctor_get(v___x_2592_, 1);
lean_inc(v_v_2595_);
lean_dec_ref(v___x_2592_);
v_size_2596_ = lean_ctor_get(v_tree_2593_, 0);
v___x_2597_ = lean_unsigned_to_nat(3u);
v___x_2598_ = lean_nat_mul(v___x_2597_, v_size_2596_);
v___x_2599_ = lean_nat_dec_lt(v___x_2598_, v_size_2582_);
lean_dec(v___x_2598_);
if (v___x_2599_ == 0)
{
lean_object* v___x_2600_; lean_object* v___x_2601_; lean_object* v___x_2603_; 
lean_dec(v_l_2585_);
v___x_2600_ = lean_nat_add(v___x_2587_, v_size_2596_);
v___x_2601_ = lean_nat_add(v___x_2600_, v_size_2582_);
lean_dec(v___x_2600_);
if (v_isShared_2591_ == 0)
{
lean_ctor_set(v___x_2590_, 4, v_r_2407_);
lean_ctor_set(v___x_2590_, 3, v_tree_2593_);
lean_ctor_set(v___x_2590_, 2, v_v_2595_);
lean_ctor_set(v___x_2590_, 1, v_k_2594_);
lean_ctor_set(v___x_2590_, 0, v___x_2601_);
v___x_2603_ = v___x_2590_;
goto v_reusejp_2602_;
}
else
{
lean_object* v_reuseFailAlloc_2604_; 
v_reuseFailAlloc_2604_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2604_, 0, v___x_2601_);
lean_ctor_set(v_reuseFailAlloc_2604_, 1, v_k_2594_);
lean_ctor_set(v_reuseFailAlloc_2604_, 2, v_v_2595_);
lean_ctor_set(v_reuseFailAlloc_2604_, 3, v_tree_2593_);
lean_ctor_set(v_reuseFailAlloc_2604_, 4, v_r_2407_);
v___x_2603_ = v_reuseFailAlloc_2604_;
goto v_reusejp_2602_;
}
v_reusejp_2602_:
{
return v___x_2603_;
}
}
else
{
lean_object* v___x_2606_; uint8_t v_isShared_2607_; uint8_t v_isSharedCheck_2659_; 
lean_inc(v_r_2586_);
lean_inc(v_v_2584_);
lean_inc(v_k_2583_);
lean_inc(v_size_2582_);
v_isSharedCheck_2659_ = !lean_is_exclusive(v_r_2407_);
if (v_isSharedCheck_2659_ == 0)
{
lean_object* v_unused_2660_; lean_object* v_unused_2661_; lean_object* v_unused_2662_; lean_object* v_unused_2663_; lean_object* v_unused_2664_; 
v_unused_2660_ = lean_ctor_get(v_r_2407_, 4);
lean_dec(v_unused_2660_);
v_unused_2661_ = lean_ctor_get(v_r_2407_, 3);
lean_dec(v_unused_2661_);
v_unused_2662_ = lean_ctor_get(v_r_2407_, 2);
lean_dec(v_unused_2662_);
v_unused_2663_ = lean_ctor_get(v_r_2407_, 1);
lean_dec(v_unused_2663_);
v_unused_2664_ = lean_ctor_get(v_r_2407_, 0);
lean_dec(v_unused_2664_);
v___x_2606_ = v_r_2407_;
v_isShared_2607_ = v_isSharedCheck_2659_;
goto v_resetjp_2605_;
}
else
{
lean_dec(v_r_2407_);
v___x_2606_ = lean_box(0);
v_isShared_2607_ = v_isSharedCheck_2659_;
goto v_resetjp_2605_;
}
v_resetjp_2605_:
{
lean_object* v_size_2608_; lean_object* v_k_2609_; lean_object* v_v_2610_; lean_object* v_l_2611_; lean_object* v_r_2612_; lean_object* v_size_2613_; lean_object* v___x_2614_; lean_object* v___x_2615_; uint8_t v___x_2616_; 
v_size_2608_ = lean_ctor_get(v_l_2585_, 0);
v_k_2609_ = lean_ctor_get(v_l_2585_, 1);
v_v_2610_ = lean_ctor_get(v_l_2585_, 2);
v_l_2611_ = lean_ctor_get(v_l_2585_, 3);
v_r_2612_ = lean_ctor_get(v_l_2585_, 4);
v_size_2613_ = lean_ctor_get(v_r_2586_, 0);
v___x_2614_ = lean_unsigned_to_nat(2u);
v___x_2615_ = lean_nat_mul(v___x_2614_, v_size_2613_);
v___x_2616_ = lean_nat_dec_lt(v_size_2608_, v___x_2615_);
lean_dec(v___x_2615_);
if (v___x_2616_ == 0)
{
lean_object* v___x_2618_; uint8_t v_isShared_2619_; uint8_t v_isSharedCheck_2644_; 
lean_inc(v_r_2612_);
lean_inc(v_l_2611_);
lean_inc(v_v_2610_);
lean_inc(v_k_2609_);
v_isSharedCheck_2644_ = !lean_is_exclusive(v_l_2585_);
if (v_isSharedCheck_2644_ == 0)
{
lean_object* v_unused_2645_; lean_object* v_unused_2646_; lean_object* v_unused_2647_; lean_object* v_unused_2648_; lean_object* v_unused_2649_; 
v_unused_2645_ = lean_ctor_get(v_l_2585_, 4);
lean_dec(v_unused_2645_);
v_unused_2646_ = lean_ctor_get(v_l_2585_, 3);
lean_dec(v_unused_2646_);
v_unused_2647_ = lean_ctor_get(v_l_2585_, 2);
lean_dec(v_unused_2647_);
v_unused_2648_ = lean_ctor_get(v_l_2585_, 1);
lean_dec(v_unused_2648_);
v_unused_2649_ = lean_ctor_get(v_l_2585_, 0);
lean_dec(v_unused_2649_);
v___x_2618_ = v_l_2585_;
v_isShared_2619_ = v_isSharedCheck_2644_;
goto v_resetjp_2617_;
}
else
{
lean_dec(v_l_2585_);
v___x_2618_ = lean_box(0);
v_isShared_2619_ = v_isSharedCheck_2644_;
goto v_resetjp_2617_;
}
v_resetjp_2617_:
{
lean_object* v___x_2620_; lean_object* v___x_2621_; lean_object* v___y_2623_; lean_object* v___y_2624_; lean_object* v___y_2625_; lean_object* v___y_2634_; 
v___x_2620_ = lean_nat_add(v___x_2587_, v_size_2596_);
v___x_2621_ = lean_nat_add(v___x_2620_, v_size_2582_);
lean_dec(v_size_2582_);
if (!lean_is_scalar(v_l_2611_))
{
lean_object* v_size_2642_; 
v_size_2642_ = lean_ctor_get(v_l_2611_, 0);
lean_inc(v_size_2642_);
v___y_2634_ = v_size_2642_;
goto v___jp_2633_;
}
else
{
lean_object* v___x_2643_; 
v___x_2643_ = lean_unsigned_to_nat(0u);
v___y_2634_ = v___x_2643_;
goto v___jp_2633_;
}
v___jp_2622_:
{
lean_object* v___x_2626_; lean_object* v___x_2628_; 
v___x_2626_ = lean_nat_add(v___y_2624_, v___y_2625_);
lean_dec(v___y_2625_);
lean_dec(v___y_2624_);
if (v_isShared_2619_ == 0)
{
lean_ctor_set(v___x_2618_, 4, v_r_2586_);
lean_ctor_set(v___x_2618_, 3, v_r_2612_);
lean_ctor_set(v___x_2618_, 2, v_v_2584_);
lean_ctor_set(v___x_2618_, 1, v_k_2583_);
lean_ctor_set(v___x_2618_, 0, v___x_2626_);
v___x_2628_ = v___x_2618_;
goto v_reusejp_2627_;
}
else
{
lean_object* v_reuseFailAlloc_2632_; 
v_reuseFailAlloc_2632_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2632_, 0, v___x_2626_);
lean_ctor_set(v_reuseFailAlloc_2632_, 1, v_k_2583_);
lean_ctor_set(v_reuseFailAlloc_2632_, 2, v_v_2584_);
lean_ctor_set(v_reuseFailAlloc_2632_, 3, v_r_2612_);
lean_ctor_set(v_reuseFailAlloc_2632_, 4, v_r_2586_);
v___x_2628_ = v_reuseFailAlloc_2632_;
goto v_reusejp_2627_;
}
v_reusejp_2627_:
{
lean_object* v___x_2630_; 
if (v_isShared_2607_ == 0)
{
lean_ctor_set(v___x_2606_, 4, v___x_2628_);
lean_ctor_set(v___x_2606_, 3, v___y_2623_);
lean_ctor_set(v___x_2606_, 2, v_v_2610_);
lean_ctor_set(v___x_2606_, 1, v_k_2609_);
lean_ctor_set(v___x_2606_, 0, v___x_2621_);
v___x_2630_ = v___x_2606_;
goto v_reusejp_2629_;
}
else
{
lean_object* v_reuseFailAlloc_2631_; 
v_reuseFailAlloc_2631_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2631_, 0, v___x_2621_);
lean_ctor_set(v_reuseFailAlloc_2631_, 1, v_k_2609_);
lean_ctor_set(v_reuseFailAlloc_2631_, 2, v_v_2610_);
lean_ctor_set(v_reuseFailAlloc_2631_, 3, v___y_2623_);
lean_ctor_set(v_reuseFailAlloc_2631_, 4, v___x_2628_);
v___x_2630_ = v_reuseFailAlloc_2631_;
goto v_reusejp_2629_;
}
v_reusejp_2629_:
{
return v___x_2630_;
}
}
}
v___jp_2633_:
{
lean_object* v___x_2635_; lean_object* v___x_2637_; 
v___x_2635_ = lean_nat_add(v___x_2620_, v___y_2634_);
lean_dec(v___y_2634_);
lean_dec(v___x_2620_);
if (v_isShared_2591_ == 0)
{
lean_ctor_set(v___x_2590_, 4, v_l_2611_);
lean_ctor_set(v___x_2590_, 3, v_tree_2593_);
lean_ctor_set(v___x_2590_, 2, v_v_2595_);
lean_ctor_set(v___x_2590_, 1, v_k_2594_);
lean_ctor_set(v___x_2590_, 0, v___x_2635_);
v___x_2637_ = v___x_2590_;
goto v_reusejp_2636_;
}
else
{
lean_object* v_reuseFailAlloc_2641_; 
v_reuseFailAlloc_2641_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2641_, 0, v___x_2635_);
lean_ctor_set(v_reuseFailAlloc_2641_, 1, v_k_2594_);
lean_ctor_set(v_reuseFailAlloc_2641_, 2, v_v_2595_);
lean_ctor_set(v_reuseFailAlloc_2641_, 3, v_tree_2593_);
lean_ctor_set(v_reuseFailAlloc_2641_, 4, v_l_2611_);
v___x_2637_ = v_reuseFailAlloc_2641_;
goto v_reusejp_2636_;
}
v_reusejp_2636_:
{
lean_object* v___x_2638_; 
v___x_2638_ = lean_nat_add(v___x_2587_, v_size_2613_);
if (!lean_is_scalar(v_r_2612_))
{
lean_object* v_size_2639_; 
v_size_2639_ = lean_ctor_get(v_r_2612_, 0);
lean_inc(v_size_2639_);
v___y_2623_ = v___x_2637_;
v___y_2624_ = v___x_2638_;
v___y_2625_ = v_size_2639_;
goto v___jp_2622_;
}
else
{
lean_object* v___x_2640_; 
v___x_2640_ = lean_unsigned_to_nat(0u);
v___y_2623_ = v___x_2637_;
v___y_2624_ = v___x_2638_;
v___y_2625_ = v___x_2640_;
goto v___jp_2622_;
}
}
}
}
}
else
{
lean_object* v___x_2650_; lean_object* v___x_2651_; lean_object* v___x_2652_; lean_object* v___x_2654_; 
v___x_2650_ = lean_nat_add(v___x_2587_, v_size_2596_);
v___x_2651_ = lean_nat_add(v___x_2650_, v_size_2582_);
lean_dec(v_size_2582_);
v___x_2652_ = lean_nat_add(v___x_2650_, v_size_2608_);
lean_dec(v___x_2650_);
if (v_isShared_2607_ == 0)
{
lean_ctor_set(v___x_2606_, 4, v_l_2585_);
lean_ctor_set(v___x_2606_, 3, v_tree_2593_);
lean_ctor_set(v___x_2606_, 2, v_v_2595_);
lean_ctor_set(v___x_2606_, 1, v_k_2594_);
lean_ctor_set(v___x_2606_, 0, v___x_2652_);
v___x_2654_ = v___x_2606_;
goto v_reusejp_2653_;
}
else
{
lean_object* v_reuseFailAlloc_2658_; 
v_reuseFailAlloc_2658_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2658_, 0, v___x_2652_);
lean_ctor_set(v_reuseFailAlloc_2658_, 1, v_k_2594_);
lean_ctor_set(v_reuseFailAlloc_2658_, 2, v_v_2595_);
lean_ctor_set(v_reuseFailAlloc_2658_, 3, v_tree_2593_);
lean_ctor_set(v_reuseFailAlloc_2658_, 4, v_l_2585_);
v___x_2654_ = v_reuseFailAlloc_2658_;
goto v_reusejp_2653_;
}
v_reusejp_2653_:
{
lean_object* v___x_2656_; 
if (v_isShared_2591_ == 0)
{
lean_ctor_set(v___x_2590_, 4, v_r_2586_);
lean_ctor_set(v___x_2590_, 3, v___x_2654_);
lean_ctor_set(v___x_2590_, 2, v_v_2584_);
lean_ctor_set(v___x_2590_, 1, v_k_2583_);
lean_ctor_set(v___x_2590_, 0, v___x_2651_);
v___x_2656_ = v___x_2590_;
goto v_reusejp_2655_;
}
else
{
lean_object* v_reuseFailAlloc_2657_; 
v_reuseFailAlloc_2657_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2657_, 0, v___x_2651_);
lean_ctor_set(v_reuseFailAlloc_2657_, 1, v_k_2583_);
lean_ctor_set(v_reuseFailAlloc_2657_, 2, v_v_2584_);
lean_ctor_set(v_reuseFailAlloc_2657_, 3, v___x_2654_);
lean_ctor_set(v_reuseFailAlloc_2657_, 4, v_r_2586_);
v___x_2656_ = v_reuseFailAlloc_2657_;
goto v_reusejp_2655_;
}
v_reusejp_2655_:
{
return v___x_2656_;
}
}
}
}
}
}
else
{
lean_object* v___x_2666_; uint8_t v_isShared_2667_; uint8_t v_isSharedCheck_2718_; 
lean_inc(v_r_2586_);
lean_inc(v_v_2584_);
lean_inc(v_k_2583_);
lean_inc(v_size_2582_);
v_isSharedCheck_2718_ = !lean_is_exclusive(v_r_2407_);
if (v_isSharedCheck_2718_ == 0)
{
lean_object* v_unused_2719_; lean_object* v_unused_2720_; lean_object* v_unused_2721_; lean_object* v_unused_2722_; lean_object* v_unused_2723_; 
v_unused_2719_ = lean_ctor_get(v_r_2407_, 4);
lean_dec(v_unused_2719_);
v_unused_2720_ = lean_ctor_get(v_r_2407_, 3);
lean_dec(v_unused_2720_);
v_unused_2721_ = lean_ctor_get(v_r_2407_, 2);
lean_dec(v_unused_2721_);
v_unused_2722_ = lean_ctor_get(v_r_2407_, 1);
lean_dec(v_unused_2722_);
v_unused_2723_ = lean_ctor_get(v_r_2407_, 0);
lean_dec(v_unused_2723_);
v___x_2666_ = v_r_2407_;
v_isShared_2667_ = v_isSharedCheck_2718_;
goto v_resetjp_2665_;
}
else
{
lean_dec(v_r_2407_);
v___x_2666_ = lean_box(0);
v_isShared_2667_ = v_isSharedCheck_2718_;
goto v_resetjp_2665_;
}
v_resetjp_2665_:
{
if (!lean_is_scalar(v_l_2585_))
{
if (!lean_is_scalar(v_r_2586_))
{
lean_object* v_k_2668_; lean_object* v_v_2669_; lean_object* v_size_2670_; lean_object* v___x_2671_; lean_object* v___x_2672_; lean_object* v___x_2674_; 
lean_inc(v_tree_2593_);
v_k_2668_ = lean_ctor_get(v___x_2592_, 0);
lean_inc(v_k_2668_);
v_v_2669_ = lean_ctor_get(v___x_2592_, 1);
lean_inc(v_v_2669_);
lean_dec_ref(v___x_2592_);
v_size_2670_ = lean_ctor_get(v_l_2585_, 0);
v___x_2671_ = lean_nat_add(v___x_2587_, v_size_2582_);
lean_dec(v_size_2582_);
v___x_2672_ = lean_nat_add(v___x_2587_, v_size_2670_);
if (v_isShared_2667_ == 0)
{
lean_ctor_set(v___x_2666_, 4, v_l_2585_);
lean_ctor_set(v___x_2666_, 3, v_tree_2593_);
lean_ctor_set(v___x_2666_, 2, v_v_2669_);
lean_ctor_set(v___x_2666_, 1, v_k_2668_);
lean_ctor_set(v___x_2666_, 0, v___x_2672_);
v___x_2674_ = v___x_2666_;
goto v_reusejp_2673_;
}
else
{
lean_object* v_reuseFailAlloc_2678_; 
v_reuseFailAlloc_2678_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2678_, 0, v___x_2672_);
lean_ctor_set(v_reuseFailAlloc_2678_, 1, v_k_2668_);
lean_ctor_set(v_reuseFailAlloc_2678_, 2, v_v_2669_);
lean_ctor_set(v_reuseFailAlloc_2678_, 3, v_tree_2593_);
lean_ctor_set(v_reuseFailAlloc_2678_, 4, v_l_2585_);
v___x_2674_ = v_reuseFailAlloc_2678_;
goto v_reusejp_2673_;
}
v_reusejp_2673_:
{
lean_object* v___x_2676_; 
if (v_isShared_2591_ == 0)
{
lean_ctor_set(v___x_2590_, 4, v_r_2586_);
lean_ctor_set(v___x_2590_, 3, v___x_2674_);
lean_ctor_set(v___x_2590_, 2, v_v_2584_);
lean_ctor_set(v___x_2590_, 1, v_k_2583_);
lean_ctor_set(v___x_2590_, 0, v___x_2671_);
v___x_2676_ = v___x_2590_;
goto v_reusejp_2675_;
}
else
{
lean_object* v_reuseFailAlloc_2677_; 
v_reuseFailAlloc_2677_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2677_, 0, v___x_2671_);
lean_ctor_set(v_reuseFailAlloc_2677_, 1, v_k_2583_);
lean_ctor_set(v_reuseFailAlloc_2677_, 2, v_v_2584_);
lean_ctor_set(v_reuseFailAlloc_2677_, 3, v___x_2674_);
lean_ctor_set(v_reuseFailAlloc_2677_, 4, v_r_2586_);
v___x_2676_ = v_reuseFailAlloc_2677_;
goto v_reusejp_2675_;
}
v_reusejp_2675_:
{
return v___x_2676_;
}
}
}
else
{
lean_object* v_k_2679_; lean_object* v_v_2680_; lean_object* v_k_2681_; lean_object* v_v_2682_; lean_object* v___x_2684_; uint8_t v_isShared_2685_; uint8_t v_isSharedCheck_2696_; 
lean_dec(v_size_2582_);
v_k_2679_ = lean_ctor_get(v___x_2592_, 0);
lean_inc(v_k_2679_);
v_v_2680_ = lean_ctor_get(v___x_2592_, 1);
lean_inc(v_v_2680_);
lean_dec_ref(v___x_2592_);
v_k_2681_ = lean_ctor_get(v_l_2585_, 1);
v_v_2682_ = lean_ctor_get(v_l_2585_, 2);
v_isSharedCheck_2696_ = !lean_is_exclusive(v_l_2585_);
if (v_isSharedCheck_2696_ == 0)
{
lean_object* v_unused_2697_; lean_object* v_unused_2698_; lean_object* v_unused_2699_; 
v_unused_2697_ = lean_ctor_get(v_l_2585_, 4);
lean_dec(v_unused_2697_);
v_unused_2698_ = lean_ctor_get(v_l_2585_, 3);
lean_dec(v_unused_2698_);
v_unused_2699_ = lean_ctor_get(v_l_2585_, 0);
lean_dec(v_unused_2699_);
v___x_2684_ = v_l_2585_;
v_isShared_2685_ = v_isSharedCheck_2696_;
goto v_resetjp_2683_;
}
else
{
lean_inc(v_v_2682_);
lean_inc(v_k_2681_);
lean_dec(v_l_2585_);
v___x_2684_ = lean_box(0);
v_isShared_2685_ = v_isSharedCheck_2696_;
goto v_resetjp_2683_;
}
v_resetjp_2683_:
{
lean_object* v___x_2686_; lean_object* v___x_2688_; 
v___x_2686_ = lean_unsigned_to_nat(3u);
if (v_isShared_2685_ == 0)
{
lean_ctor_set(v___x_2684_, 4, v_r_2586_);
lean_ctor_set(v___x_2684_, 3, v_r_2586_);
lean_ctor_set(v___x_2684_, 2, v_v_2680_);
lean_ctor_set(v___x_2684_, 1, v_k_2679_);
lean_ctor_set(v___x_2684_, 0, v___x_2587_);
v___x_2688_ = v___x_2684_;
goto v_reusejp_2687_;
}
else
{
lean_object* v_reuseFailAlloc_2695_; 
v_reuseFailAlloc_2695_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2695_, 0, v___x_2587_);
lean_ctor_set(v_reuseFailAlloc_2695_, 1, v_k_2679_);
lean_ctor_set(v_reuseFailAlloc_2695_, 2, v_v_2680_);
lean_ctor_set(v_reuseFailAlloc_2695_, 3, v_r_2586_);
lean_ctor_set(v_reuseFailAlloc_2695_, 4, v_r_2586_);
v___x_2688_ = v_reuseFailAlloc_2695_;
goto v_reusejp_2687_;
}
v_reusejp_2687_:
{
lean_object* v___x_2690_; 
if (v_isShared_2667_ == 0)
{
lean_ctor_set(v___x_2666_, 3, v_r_2586_);
lean_ctor_set(v___x_2666_, 0, v___x_2587_);
v___x_2690_ = v___x_2666_;
goto v_reusejp_2689_;
}
else
{
lean_object* v_reuseFailAlloc_2694_; 
v_reuseFailAlloc_2694_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2694_, 0, v___x_2587_);
lean_ctor_set(v_reuseFailAlloc_2694_, 1, v_k_2583_);
lean_ctor_set(v_reuseFailAlloc_2694_, 2, v_v_2584_);
lean_ctor_set(v_reuseFailAlloc_2694_, 3, v_r_2586_);
lean_ctor_set(v_reuseFailAlloc_2694_, 4, v_r_2586_);
v___x_2690_ = v_reuseFailAlloc_2694_;
goto v_reusejp_2689_;
}
v_reusejp_2689_:
{
lean_object* v___x_2692_; 
if (v_isShared_2591_ == 0)
{
lean_ctor_set(v___x_2590_, 4, v___x_2690_);
lean_ctor_set(v___x_2590_, 3, v___x_2688_);
lean_ctor_set(v___x_2590_, 2, v_v_2682_);
lean_ctor_set(v___x_2590_, 1, v_k_2681_);
lean_ctor_set(v___x_2590_, 0, v___x_2686_);
v___x_2692_ = v___x_2590_;
goto v_reusejp_2691_;
}
else
{
lean_object* v_reuseFailAlloc_2693_; 
v_reuseFailAlloc_2693_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2693_, 0, v___x_2686_);
lean_ctor_set(v_reuseFailAlloc_2693_, 1, v_k_2681_);
lean_ctor_set(v_reuseFailAlloc_2693_, 2, v_v_2682_);
lean_ctor_set(v_reuseFailAlloc_2693_, 3, v___x_2688_);
lean_ctor_set(v_reuseFailAlloc_2693_, 4, v___x_2690_);
v___x_2692_ = v_reuseFailAlloc_2693_;
goto v_reusejp_2691_;
}
v_reusejp_2691_:
{
return v___x_2692_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_2586_))
{
lean_object* v_k_2700_; lean_object* v_v_2701_; lean_object* v___x_2702_; lean_object* v___x_2704_; 
lean_dec(v_size_2582_);
v_k_2700_ = lean_ctor_get(v___x_2592_, 0);
lean_inc(v_k_2700_);
v_v_2701_ = lean_ctor_get(v___x_2592_, 1);
lean_inc(v_v_2701_);
lean_dec_ref(v___x_2592_);
v___x_2702_ = lean_unsigned_to_nat(3u);
if (v_isShared_2667_ == 0)
{
lean_ctor_set(v___x_2666_, 4, v_l_2585_);
lean_ctor_set(v___x_2666_, 2, v_v_2701_);
lean_ctor_set(v___x_2666_, 1, v_k_2700_);
lean_ctor_set(v___x_2666_, 0, v___x_2587_);
v___x_2704_ = v___x_2666_;
goto v_reusejp_2703_;
}
else
{
lean_object* v_reuseFailAlloc_2708_; 
v_reuseFailAlloc_2708_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2708_, 0, v___x_2587_);
lean_ctor_set(v_reuseFailAlloc_2708_, 1, v_k_2700_);
lean_ctor_set(v_reuseFailAlloc_2708_, 2, v_v_2701_);
lean_ctor_set(v_reuseFailAlloc_2708_, 3, v_l_2585_);
lean_ctor_set(v_reuseFailAlloc_2708_, 4, v_l_2585_);
v___x_2704_ = v_reuseFailAlloc_2708_;
goto v_reusejp_2703_;
}
v_reusejp_2703_:
{
lean_object* v___x_2706_; 
if (v_isShared_2591_ == 0)
{
lean_ctor_set(v___x_2590_, 4, v_r_2586_);
lean_ctor_set(v___x_2590_, 3, v___x_2704_);
lean_ctor_set(v___x_2590_, 2, v_v_2584_);
lean_ctor_set(v___x_2590_, 1, v_k_2583_);
lean_ctor_set(v___x_2590_, 0, v___x_2702_);
v___x_2706_ = v___x_2590_;
goto v_reusejp_2705_;
}
else
{
lean_object* v_reuseFailAlloc_2707_; 
v_reuseFailAlloc_2707_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2707_, 0, v___x_2702_);
lean_ctor_set(v_reuseFailAlloc_2707_, 1, v_k_2583_);
lean_ctor_set(v_reuseFailAlloc_2707_, 2, v_v_2584_);
lean_ctor_set(v_reuseFailAlloc_2707_, 3, v___x_2704_);
lean_ctor_set(v_reuseFailAlloc_2707_, 4, v_r_2586_);
v___x_2706_ = v_reuseFailAlloc_2707_;
goto v_reusejp_2705_;
}
v_reusejp_2705_:
{
return v___x_2706_;
}
}
}
else
{
lean_object* v_k_2709_; lean_object* v_v_2710_; lean_object* v___x_2712_; 
v_k_2709_ = lean_ctor_get(v___x_2592_, 0);
lean_inc(v_k_2709_);
v_v_2710_ = lean_ctor_get(v___x_2592_, 1);
lean_inc(v_v_2710_);
lean_dec_ref(v___x_2592_);
if (v_isShared_2667_ == 0)
{
lean_ctor_set(v___x_2666_, 3, v_r_2586_);
v___x_2712_ = v___x_2666_;
goto v_reusejp_2711_;
}
else
{
lean_object* v_reuseFailAlloc_2717_; 
v_reuseFailAlloc_2717_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2717_, 0, v_size_2582_);
lean_ctor_set(v_reuseFailAlloc_2717_, 1, v_k_2583_);
lean_ctor_set(v_reuseFailAlloc_2717_, 2, v_v_2584_);
lean_ctor_set(v_reuseFailAlloc_2717_, 3, v_r_2586_);
lean_ctor_set(v_reuseFailAlloc_2717_, 4, v_r_2586_);
v___x_2712_ = v_reuseFailAlloc_2717_;
goto v_reusejp_2711_;
}
v_reusejp_2711_:
{
lean_object* v___x_2713_; lean_object* v___x_2715_; 
v___x_2713_ = lean_unsigned_to_nat(2u);
if (v_isShared_2591_ == 0)
{
lean_ctor_set(v___x_2590_, 4, v___x_2712_);
lean_ctor_set(v___x_2590_, 3, v_r_2586_);
lean_ctor_set(v___x_2590_, 2, v_v_2710_);
lean_ctor_set(v___x_2590_, 1, v_k_2709_);
lean_ctor_set(v___x_2590_, 0, v___x_2713_);
v___x_2715_ = v___x_2590_;
goto v_reusejp_2714_;
}
else
{
lean_object* v_reuseFailAlloc_2716_; 
v_reuseFailAlloc_2716_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2716_, 0, v___x_2713_);
lean_ctor_set(v_reuseFailAlloc_2716_, 1, v_k_2709_);
lean_ctor_set(v_reuseFailAlloc_2716_, 2, v_v_2710_);
lean_ctor_set(v_reuseFailAlloc_2716_, 3, v_r_2586_);
lean_ctor_set(v_reuseFailAlloc_2716_, 4, v___x_2712_);
v___x_2715_ = v_reuseFailAlloc_2716_;
goto v_reusejp_2714_;
}
v_reusejp_2714_:
{
return v___x_2715_;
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
lean_object* v___x_2731_; uint8_t v_isShared_2732_; uint8_t v_isSharedCheck_2873_; 
lean_inc(v_r_2586_);
lean_inc(v_v_2584_);
lean_inc(v_k_2583_);
v_isSharedCheck_2873_ = !lean_is_exclusive(v_r_2407_);
if (v_isSharedCheck_2873_ == 0)
{
lean_object* v_unused_2874_; lean_object* v_unused_2875_; lean_object* v_unused_2876_; lean_object* v_unused_2877_; lean_object* v_unused_2878_; 
v_unused_2874_ = lean_ctor_get(v_r_2407_, 4);
lean_dec(v_unused_2874_);
v_unused_2875_ = lean_ctor_get(v_r_2407_, 3);
lean_dec(v_unused_2875_);
v_unused_2876_ = lean_ctor_get(v_r_2407_, 2);
lean_dec(v_unused_2876_);
v_unused_2877_ = lean_ctor_get(v_r_2407_, 1);
lean_dec(v_unused_2877_);
v_unused_2878_ = lean_ctor_get(v_r_2407_, 0);
lean_dec(v_unused_2878_);
v___x_2731_ = v_r_2407_;
v_isShared_2732_ = v_isSharedCheck_2873_;
goto v_resetjp_2730_;
}
else
{
lean_dec(v_r_2407_);
v___x_2731_ = lean_box(0);
v_isShared_2732_ = v_isSharedCheck_2873_;
goto v_resetjp_2730_;
}
v_resetjp_2730_:
{
lean_object* v___x_2733_; lean_object* v_tree_2734_; 
v___x_2733_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_2583_, v_v_2584_, v_l_2585_, v_r_2586_);
v_tree_2734_ = lean_ctor_get(v___x_2733_, 2);
if (!lean_is_scalar(v_tree_2734_))
{
lean_object* v_k_2735_; lean_object* v_v_2736_; lean_object* v_size_2737_; lean_object* v___x_2738_; lean_object* v___x_2739_; uint8_t v___x_2740_; 
lean_inc_ref(v_tree_2734_);
v_k_2735_ = lean_ctor_get(v___x_2733_, 0);
lean_inc(v_k_2735_);
v_v_2736_ = lean_ctor_get(v___x_2733_, 1);
lean_inc(v_v_2736_);
lean_dec_ref(v___x_2733_);
v_size_2737_ = lean_ctor_get(v_tree_2734_, 0);
v___x_2738_ = lean_unsigned_to_nat(3u);
v___x_2739_ = lean_nat_mul(v___x_2738_, v_size_2737_);
v___x_2740_ = lean_nat_dec_lt(v___x_2739_, v_size_2577_);
lean_dec(v___x_2739_);
if (v___x_2740_ == 0)
{
lean_object* v___x_2741_; lean_object* v___x_2742_; lean_object* v___x_2744_; 
lean_dec(v_r_2581_);
v___x_2741_ = lean_nat_add(v___x_2587_, v_size_2577_);
v___x_2742_ = lean_nat_add(v___x_2741_, v_size_2737_);
lean_dec(v___x_2741_);
if (v_isShared_2732_ == 0)
{
lean_ctor_set(v___x_2731_, 4, v_tree_2734_);
lean_ctor_set(v___x_2731_, 3, v_l_2406_);
lean_ctor_set(v___x_2731_, 2, v_v_2736_);
lean_ctor_set(v___x_2731_, 1, v_k_2735_);
lean_ctor_set(v___x_2731_, 0, v___x_2742_);
v___x_2744_ = v___x_2731_;
goto v_reusejp_2743_;
}
else
{
lean_object* v_reuseFailAlloc_2745_; 
v_reuseFailAlloc_2745_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2745_, 0, v___x_2742_);
lean_ctor_set(v_reuseFailAlloc_2745_, 1, v_k_2735_);
lean_ctor_set(v_reuseFailAlloc_2745_, 2, v_v_2736_);
lean_ctor_set(v_reuseFailAlloc_2745_, 3, v_l_2406_);
lean_ctor_set(v_reuseFailAlloc_2745_, 4, v_tree_2734_);
v___x_2744_ = v_reuseFailAlloc_2745_;
goto v_reusejp_2743_;
}
v_reusejp_2743_:
{
return v___x_2744_;
}
}
else
{
lean_object* v___x_2747_; uint8_t v_isShared_2748_; uint8_t v_isSharedCheck_2802_; 
lean_inc(v_l_2580_);
lean_inc(v_v_2579_);
lean_inc(v_k_2578_);
lean_inc(v_size_2577_);
v_isSharedCheck_2802_ = !lean_is_exclusive(v_l_2406_);
if (v_isSharedCheck_2802_ == 0)
{
lean_object* v_unused_2803_; lean_object* v_unused_2804_; lean_object* v_unused_2805_; lean_object* v_unused_2806_; lean_object* v_unused_2807_; 
v_unused_2803_ = lean_ctor_get(v_l_2406_, 4);
lean_dec(v_unused_2803_);
v_unused_2804_ = lean_ctor_get(v_l_2406_, 3);
lean_dec(v_unused_2804_);
v_unused_2805_ = lean_ctor_get(v_l_2406_, 2);
lean_dec(v_unused_2805_);
v_unused_2806_ = lean_ctor_get(v_l_2406_, 1);
lean_dec(v_unused_2806_);
v_unused_2807_ = lean_ctor_get(v_l_2406_, 0);
lean_dec(v_unused_2807_);
v___x_2747_ = v_l_2406_;
v_isShared_2748_ = v_isSharedCheck_2802_;
goto v_resetjp_2746_;
}
else
{
lean_dec(v_l_2406_);
v___x_2747_ = lean_box(0);
v_isShared_2748_ = v_isSharedCheck_2802_;
goto v_resetjp_2746_;
}
v_resetjp_2746_:
{
lean_object* v_size_2749_; lean_object* v_size_2750_; lean_object* v_k_2751_; lean_object* v_v_2752_; lean_object* v_l_2753_; lean_object* v_r_2754_; lean_object* v___x_2755_; lean_object* v___x_2756_; uint8_t v___x_2757_; 
v_size_2749_ = lean_ctor_get(v_l_2580_, 0);
v_size_2750_ = lean_ctor_get(v_r_2581_, 0);
v_k_2751_ = lean_ctor_get(v_r_2581_, 1);
v_v_2752_ = lean_ctor_get(v_r_2581_, 2);
v_l_2753_ = lean_ctor_get(v_r_2581_, 3);
v_r_2754_ = lean_ctor_get(v_r_2581_, 4);
v___x_2755_ = lean_unsigned_to_nat(2u);
v___x_2756_ = lean_nat_mul(v___x_2755_, v_size_2749_);
v___x_2757_ = lean_nat_dec_lt(v_size_2750_, v___x_2756_);
lean_dec(v___x_2756_);
if (v___x_2757_ == 0)
{
lean_object* v___x_2759_; uint8_t v_isShared_2760_; uint8_t v_isSharedCheck_2786_; 
lean_inc(v_r_2754_);
lean_inc(v_l_2753_);
lean_inc(v_v_2752_);
lean_inc(v_k_2751_);
v_isSharedCheck_2786_ = !lean_is_exclusive(v_r_2581_);
if (v_isSharedCheck_2786_ == 0)
{
lean_object* v_unused_2787_; lean_object* v_unused_2788_; lean_object* v_unused_2789_; lean_object* v_unused_2790_; lean_object* v_unused_2791_; 
v_unused_2787_ = lean_ctor_get(v_r_2581_, 4);
lean_dec(v_unused_2787_);
v_unused_2788_ = lean_ctor_get(v_r_2581_, 3);
lean_dec(v_unused_2788_);
v_unused_2789_ = lean_ctor_get(v_r_2581_, 2);
lean_dec(v_unused_2789_);
v_unused_2790_ = lean_ctor_get(v_r_2581_, 1);
lean_dec(v_unused_2790_);
v_unused_2791_ = lean_ctor_get(v_r_2581_, 0);
lean_dec(v_unused_2791_);
v___x_2759_ = v_r_2581_;
v_isShared_2760_ = v_isSharedCheck_2786_;
goto v_resetjp_2758_;
}
else
{
lean_dec(v_r_2581_);
v___x_2759_ = lean_box(0);
v_isShared_2760_ = v_isSharedCheck_2786_;
goto v_resetjp_2758_;
}
v_resetjp_2758_:
{
lean_object* v___x_2761_; lean_object* v___x_2762_; lean_object* v___y_2764_; lean_object* v___y_2765_; lean_object* v___y_2766_; lean_object* v___x_2774_; lean_object* v___y_2776_; 
v___x_2761_ = lean_nat_add(v___x_2587_, v_size_2577_);
lean_dec(v_size_2577_);
v___x_2762_ = lean_nat_add(v___x_2761_, v_size_2737_);
lean_dec(v___x_2761_);
v___x_2774_ = lean_nat_add(v___x_2587_, v_size_2749_);
if (!lean_is_scalar(v_l_2753_))
{
lean_object* v_size_2784_; 
v_size_2784_ = lean_ctor_get(v_l_2753_, 0);
lean_inc(v_size_2784_);
v___y_2776_ = v_size_2784_;
goto v___jp_2775_;
}
else
{
lean_object* v___x_2785_; 
v___x_2785_ = lean_unsigned_to_nat(0u);
v___y_2776_ = v___x_2785_;
goto v___jp_2775_;
}
v___jp_2763_:
{
lean_object* v___x_2767_; lean_object* v___x_2769_; 
v___x_2767_ = lean_nat_add(v___y_2764_, v___y_2766_);
lean_dec(v___y_2766_);
lean_dec(v___y_2764_);
if (v_isShared_2760_ == 0)
{
lean_ctor_set(v___x_2759_, 4, v_tree_2734_);
lean_ctor_set(v___x_2759_, 3, v_r_2754_);
lean_ctor_set(v___x_2759_, 2, v_v_2736_);
lean_ctor_set(v___x_2759_, 1, v_k_2735_);
lean_ctor_set(v___x_2759_, 0, v___x_2767_);
v___x_2769_ = v___x_2759_;
goto v_reusejp_2768_;
}
else
{
lean_object* v_reuseFailAlloc_2773_; 
v_reuseFailAlloc_2773_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2773_, 0, v___x_2767_);
lean_ctor_set(v_reuseFailAlloc_2773_, 1, v_k_2735_);
lean_ctor_set(v_reuseFailAlloc_2773_, 2, v_v_2736_);
lean_ctor_set(v_reuseFailAlloc_2773_, 3, v_r_2754_);
lean_ctor_set(v_reuseFailAlloc_2773_, 4, v_tree_2734_);
v___x_2769_ = v_reuseFailAlloc_2773_;
goto v_reusejp_2768_;
}
v_reusejp_2768_:
{
lean_object* v___x_2771_; 
if (v_isShared_2732_ == 0)
{
lean_ctor_set(v___x_2731_, 4, v___x_2769_);
lean_ctor_set(v___x_2731_, 3, v___y_2765_);
lean_ctor_set(v___x_2731_, 2, v_v_2752_);
lean_ctor_set(v___x_2731_, 1, v_k_2751_);
lean_ctor_set(v___x_2731_, 0, v___x_2762_);
v___x_2771_ = v___x_2731_;
goto v_reusejp_2770_;
}
else
{
lean_object* v_reuseFailAlloc_2772_; 
v_reuseFailAlloc_2772_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2772_, 0, v___x_2762_);
lean_ctor_set(v_reuseFailAlloc_2772_, 1, v_k_2751_);
lean_ctor_set(v_reuseFailAlloc_2772_, 2, v_v_2752_);
lean_ctor_set(v_reuseFailAlloc_2772_, 3, v___y_2765_);
lean_ctor_set(v_reuseFailAlloc_2772_, 4, v___x_2769_);
v___x_2771_ = v_reuseFailAlloc_2772_;
goto v_reusejp_2770_;
}
v_reusejp_2770_:
{
return v___x_2771_;
}
}
}
v___jp_2775_:
{
lean_object* v___x_2777_; lean_object* v___x_2779_; 
v___x_2777_ = lean_nat_add(v___x_2774_, v___y_2776_);
lean_dec(v___y_2776_);
lean_dec(v___x_2774_);
if (v_isShared_2748_ == 0)
{
lean_ctor_set(v___x_2747_, 4, v_l_2753_);
lean_ctor_set(v___x_2747_, 0, v___x_2777_);
v___x_2779_ = v___x_2747_;
goto v_reusejp_2778_;
}
else
{
lean_object* v_reuseFailAlloc_2783_; 
v_reuseFailAlloc_2783_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2783_, 0, v___x_2777_);
lean_ctor_set(v_reuseFailAlloc_2783_, 1, v_k_2578_);
lean_ctor_set(v_reuseFailAlloc_2783_, 2, v_v_2579_);
lean_ctor_set(v_reuseFailAlloc_2783_, 3, v_l_2580_);
lean_ctor_set(v_reuseFailAlloc_2783_, 4, v_l_2753_);
v___x_2779_ = v_reuseFailAlloc_2783_;
goto v_reusejp_2778_;
}
v_reusejp_2778_:
{
lean_object* v___x_2780_; 
v___x_2780_ = lean_nat_add(v___x_2587_, v_size_2737_);
if (!lean_is_scalar(v_r_2754_))
{
lean_object* v_size_2781_; 
v_size_2781_ = lean_ctor_get(v_r_2754_, 0);
lean_inc(v_size_2781_);
v___y_2764_ = v___x_2780_;
v___y_2765_ = v___x_2779_;
v___y_2766_ = v_size_2781_;
goto v___jp_2763_;
}
else
{
lean_object* v___x_2782_; 
v___x_2782_ = lean_unsigned_to_nat(0u);
v___y_2764_ = v___x_2780_;
v___y_2765_ = v___x_2779_;
v___y_2766_ = v___x_2782_;
goto v___jp_2763_;
}
}
}
}
}
else
{
lean_object* v___x_2792_; lean_object* v___x_2793_; lean_object* v___x_2794_; lean_object* v___x_2795_; lean_object* v___x_2797_; 
v___x_2792_ = lean_nat_add(v___x_2587_, v_size_2577_);
lean_dec(v_size_2577_);
v___x_2793_ = lean_nat_add(v___x_2792_, v_size_2737_);
lean_dec(v___x_2792_);
v___x_2794_ = lean_nat_add(v___x_2587_, v_size_2737_);
v___x_2795_ = lean_nat_add(v___x_2794_, v_size_2750_);
lean_dec(v___x_2794_);
if (v_isShared_2732_ == 0)
{
lean_ctor_set(v___x_2731_, 4, v_tree_2734_);
lean_ctor_set(v___x_2731_, 3, v_r_2581_);
lean_ctor_set(v___x_2731_, 2, v_v_2736_);
lean_ctor_set(v___x_2731_, 1, v_k_2735_);
lean_ctor_set(v___x_2731_, 0, v___x_2795_);
v___x_2797_ = v___x_2731_;
goto v_reusejp_2796_;
}
else
{
lean_object* v_reuseFailAlloc_2801_; 
v_reuseFailAlloc_2801_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2801_, 0, v___x_2795_);
lean_ctor_set(v_reuseFailAlloc_2801_, 1, v_k_2735_);
lean_ctor_set(v_reuseFailAlloc_2801_, 2, v_v_2736_);
lean_ctor_set(v_reuseFailAlloc_2801_, 3, v_r_2581_);
lean_ctor_set(v_reuseFailAlloc_2801_, 4, v_tree_2734_);
v___x_2797_ = v_reuseFailAlloc_2801_;
goto v_reusejp_2796_;
}
v_reusejp_2796_:
{
lean_object* v___x_2799_; 
if (v_isShared_2748_ == 0)
{
lean_ctor_set(v___x_2747_, 4, v___x_2797_);
lean_ctor_set(v___x_2747_, 0, v___x_2793_);
v___x_2799_ = v___x_2747_;
goto v_reusejp_2798_;
}
else
{
lean_object* v_reuseFailAlloc_2800_; 
v_reuseFailAlloc_2800_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2800_, 0, v___x_2793_);
lean_ctor_set(v_reuseFailAlloc_2800_, 1, v_k_2578_);
lean_ctor_set(v_reuseFailAlloc_2800_, 2, v_v_2579_);
lean_ctor_set(v_reuseFailAlloc_2800_, 3, v_l_2580_);
lean_ctor_set(v_reuseFailAlloc_2800_, 4, v___x_2797_);
v___x_2799_ = v_reuseFailAlloc_2800_;
goto v_reusejp_2798_;
}
v_reusejp_2798_:
{
return v___x_2799_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_l_2580_))
{
lean_object* v___x_2809_; uint8_t v_isShared_2810_; uint8_t v_isSharedCheck_2831_; 
lean_inc_ref(v_l_2580_);
lean_inc(v_v_2579_);
lean_inc(v_k_2578_);
lean_inc(v_size_2577_);
v_isSharedCheck_2831_ = !lean_is_exclusive(v_l_2406_);
if (v_isSharedCheck_2831_ == 0)
{
lean_object* v_unused_2832_; lean_object* v_unused_2833_; lean_object* v_unused_2834_; lean_object* v_unused_2835_; lean_object* v_unused_2836_; 
v_unused_2832_ = lean_ctor_get(v_l_2406_, 4);
lean_dec(v_unused_2832_);
v_unused_2833_ = lean_ctor_get(v_l_2406_, 3);
lean_dec(v_unused_2833_);
v_unused_2834_ = lean_ctor_get(v_l_2406_, 2);
lean_dec(v_unused_2834_);
v_unused_2835_ = lean_ctor_get(v_l_2406_, 1);
lean_dec(v_unused_2835_);
v_unused_2836_ = lean_ctor_get(v_l_2406_, 0);
lean_dec(v_unused_2836_);
v___x_2809_ = v_l_2406_;
v_isShared_2810_ = v_isSharedCheck_2831_;
goto v_resetjp_2808_;
}
else
{
lean_dec(v_l_2406_);
v___x_2809_ = lean_box(0);
v_isShared_2810_ = v_isSharedCheck_2831_;
goto v_resetjp_2808_;
}
v_resetjp_2808_:
{
if (!lean_is_scalar(v_r_2581_))
{
lean_object* v_k_2811_; lean_object* v_v_2812_; lean_object* v_size_2813_; lean_object* v___x_2814_; lean_object* v___x_2815_; lean_object* v___x_2817_; 
lean_inc(v_tree_2734_);
v_k_2811_ = lean_ctor_get(v___x_2733_, 0);
lean_inc(v_k_2811_);
v_v_2812_ = lean_ctor_get(v___x_2733_, 1);
lean_inc(v_v_2812_);
lean_dec_ref(v___x_2733_);
v_size_2813_ = lean_ctor_get(v_r_2581_, 0);
v___x_2814_ = lean_nat_add(v___x_2587_, v_size_2577_);
lean_dec(v_size_2577_);
v___x_2815_ = lean_nat_add(v___x_2587_, v_size_2813_);
if (v_isShared_2732_ == 0)
{
lean_ctor_set(v___x_2731_, 4, v_tree_2734_);
lean_ctor_set(v___x_2731_, 3, v_r_2581_);
lean_ctor_set(v___x_2731_, 2, v_v_2812_);
lean_ctor_set(v___x_2731_, 1, v_k_2811_);
lean_ctor_set(v___x_2731_, 0, v___x_2815_);
v___x_2817_ = v___x_2731_;
goto v_reusejp_2816_;
}
else
{
lean_object* v_reuseFailAlloc_2821_; 
v_reuseFailAlloc_2821_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2821_, 0, v___x_2815_);
lean_ctor_set(v_reuseFailAlloc_2821_, 1, v_k_2811_);
lean_ctor_set(v_reuseFailAlloc_2821_, 2, v_v_2812_);
lean_ctor_set(v_reuseFailAlloc_2821_, 3, v_r_2581_);
lean_ctor_set(v_reuseFailAlloc_2821_, 4, v_tree_2734_);
v___x_2817_ = v_reuseFailAlloc_2821_;
goto v_reusejp_2816_;
}
v_reusejp_2816_:
{
lean_object* v___x_2819_; 
if (v_isShared_2810_ == 0)
{
lean_ctor_set(v___x_2809_, 4, v___x_2817_);
lean_ctor_set(v___x_2809_, 0, v___x_2814_);
v___x_2819_ = v___x_2809_;
goto v_reusejp_2818_;
}
else
{
lean_object* v_reuseFailAlloc_2820_; 
v_reuseFailAlloc_2820_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2820_, 0, v___x_2814_);
lean_ctor_set(v_reuseFailAlloc_2820_, 1, v_k_2578_);
lean_ctor_set(v_reuseFailAlloc_2820_, 2, v_v_2579_);
lean_ctor_set(v_reuseFailAlloc_2820_, 3, v_l_2580_);
lean_ctor_set(v_reuseFailAlloc_2820_, 4, v___x_2817_);
v___x_2819_ = v_reuseFailAlloc_2820_;
goto v_reusejp_2818_;
}
v_reusejp_2818_:
{
return v___x_2819_;
}
}
}
else
{
lean_object* v_k_2822_; lean_object* v_v_2823_; lean_object* v___x_2824_; lean_object* v___x_2826_; 
lean_dec(v_size_2577_);
v_k_2822_ = lean_ctor_get(v___x_2733_, 0);
lean_inc(v_k_2822_);
v_v_2823_ = lean_ctor_get(v___x_2733_, 1);
lean_inc(v_v_2823_);
lean_dec_ref(v___x_2733_);
v___x_2824_ = lean_unsigned_to_nat(3u);
if (v_isShared_2732_ == 0)
{
lean_ctor_set(v___x_2731_, 4, v_r_2581_);
lean_ctor_set(v___x_2731_, 3, v_r_2581_);
lean_ctor_set(v___x_2731_, 2, v_v_2823_);
lean_ctor_set(v___x_2731_, 1, v_k_2822_);
lean_ctor_set(v___x_2731_, 0, v___x_2587_);
v___x_2826_ = v___x_2731_;
goto v_reusejp_2825_;
}
else
{
lean_object* v_reuseFailAlloc_2830_; 
v_reuseFailAlloc_2830_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2830_, 0, v___x_2587_);
lean_ctor_set(v_reuseFailAlloc_2830_, 1, v_k_2822_);
lean_ctor_set(v_reuseFailAlloc_2830_, 2, v_v_2823_);
lean_ctor_set(v_reuseFailAlloc_2830_, 3, v_r_2581_);
lean_ctor_set(v_reuseFailAlloc_2830_, 4, v_r_2581_);
v___x_2826_ = v_reuseFailAlloc_2830_;
goto v_reusejp_2825_;
}
v_reusejp_2825_:
{
lean_object* v___x_2828_; 
if (v_isShared_2810_ == 0)
{
lean_ctor_set(v___x_2809_, 4, v___x_2826_);
lean_ctor_set(v___x_2809_, 0, v___x_2824_);
v___x_2828_ = v___x_2809_;
goto v_reusejp_2827_;
}
else
{
lean_object* v_reuseFailAlloc_2829_; 
v_reuseFailAlloc_2829_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2829_, 0, v___x_2824_);
lean_ctor_set(v_reuseFailAlloc_2829_, 1, v_k_2578_);
lean_ctor_set(v_reuseFailAlloc_2829_, 2, v_v_2579_);
lean_ctor_set(v_reuseFailAlloc_2829_, 3, v_l_2580_);
lean_ctor_set(v_reuseFailAlloc_2829_, 4, v___x_2826_);
v___x_2828_ = v_reuseFailAlloc_2829_;
goto v_reusejp_2827_;
}
v_reusejp_2827_:
{
return v___x_2828_;
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_2581_))
{
lean_object* v___x_2838_; uint8_t v_isShared_2839_; uint8_t v_isSharedCheck_2861_; 
lean_inc(v_l_2580_);
lean_inc(v_v_2579_);
lean_inc(v_k_2578_);
v_isSharedCheck_2861_ = !lean_is_exclusive(v_l_2406_);
if (v_isSharedCheck_2861_ == 0)
{
lean_object* v_unused_2862_; lean_object* v_unused_2863_; lean_object* v_unused_2864_; lean_object* v_unused_2865_; lean_object* v_unused_2866_; 
v_unused_2862_ = lean_ctor_get(v_l_2406_, 4);
lean_dec(v_unused_2862_);
v_unused_2863_ = lean_ctor_get(v_l_2406_, 3);
lean_dec(v_unused_2863_);
v_unused_2864_ = lean_ctor_get(v_l_2406_, 2);
lean_dec(v_unused_2864_);
v_unused_2865_ = lean_ctor_get(v_l_2406_, 1);
lean_dec(v_unused_2865_);
v_unused_2866_ = lean_ctor_get(v_l_2406_, 0);
lean_dec(v_unused_2866_);
v___x_2838_ = v_l_2406_;
v_isShared_2839_ = v_isSharedCheck_2861_;
goto v_resetjp_2837_;
}
else
{
lean_dec(v_l_2406_);
v___x_2838_ = lean_box(0);
v_isShared_2839_ = v_isSharedCheck_2861_;
goto v_resetjp_2837_;
}
v_resetjp_2837_:
{
lean_object* v_k_2840_; lean_object* v_v_2841_; lean_object* v_k_2842_; lean_object* v_v_2843_; lean_object* v___x_2845_; uint8_t v_isShared_2846_; uint8_t v_isSharedCheck_2857_; 
v_k_2840_ = lean_ctor_get(v___x_2733_, 0);
lean_inc(v_k_2840_);
v_v_2841_ = lean_ctor_get(v___x_2733_, 1);
lean_inc(v_v_2841_);
lean_dec_ref(v___x_2733_);
v_k_2842_ = lean_ctor_get(v_r_2581_, 1);
v_v_2843_ = lean_ctor_get(v_r_2581_, 2);
v_isSharedCheck_2857_ = !lean_is_exclusive(v_r_2581_);
if (v_isSharedCheck_2857_ == 0)
{
lean_object* v_unused_2858_; lean_object* v_unused_2859_; lean_object* v_unused_2860_; 
v_unused_2858_ = lean_ctor_get(v_r_2581_, 4);
lean_dec(v_unused_2858_);
v_unused_2859_ = lean_ctor_get(v_r_2581_, 3);
lean_dec(v_unused_2859_);
v_unused_2860_ = lean_ctor_get(v_r_2581_, 0);
lean_dec(v_unused_2860_);
v___x_2845_ = v_r_2581_;
v_isShared_2846_ = v_isSharedCheck_2857_;
goto v_resetjp_2844_;
}
else
{
lean_inc(v_v_2843_);
lean_inc(v_k_2842_);
lean_dec(v_r_2581_);
v___x_2845_ = lean_box(0);
v_isShared_2846_ = v_isSharedCheck_2857_;
goto v_resetjp_2844_;
}
v_resetjp_2844_:
{
lean_object* v___x_2847_; lean_object* v___x_2849_; 
v___x_2847_ = lean_unsigned_to_nat(3u);
if (v_isShared_2846_ == 0)
{
lean_ctor_set(v___x_2845_, 4, v_l_2580_);
lean_ctor_set(v___x_2845_, 3, v_l_2580_);
lean_ctor_set(v___x_2845_, 2, v_v_2579_);
lean_ctor_set(v___x_2845_, 1, v_k_2578_);
lean_ctor_set(v___x_2845_, 0, v___x_2587_);
v___x_2849_ = v___x_2845_;
goto v_reusejp_2848_;
}
else
{
lean_object* v_reuseFailAlloc_2856_; 
v_reuseFailAlloc_2856_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2856_, 0, v___x_2587_);
lean_ctor_set(v_reuseFailAlloc_2856_, 1, v_k_2578_);
lean_ctor_set(v_reuseFailAlloc_2856_, 2, v_v_2579_);
lean_ctor_set(v_reuseFailAlloc_2856_, 3, v_l_2580_);
lean_ctor_set(v_reuseFailAlloc_2856_, 4, v_l_2580_);
v___x_2849_ = v_reuseFailAlloc_2856_;
goto v_reusejp_2848_;
}
v_reusejp_2848_:
{
lean_object* v___x_2851_; 
if (v_isShared_2732_ == 0)
{
lean_ctor_set(v___x_2731_, 4, v_l_2580_);
lean_ctor_set(v___x_2731_, 3, v_l_2580_);
lean_ctor_set(v___x_2731_, 2, v_v_2841_);
lean_ctor_set(v___x_2731_, 1, v_k_2840_);
lean_ctor_set(v___x_2731_, 0, v___x_2587_);
v___x_2851_ = v___x_2731_;
goto v_reusejp_2850_;
}
else
{
lean_object* v_reuseFailAlloc_2855_; 
v_reuseFailAlloc_2855_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2855_, 0, v___x_2587_);
lean_ctor_set(v_reuseFailAlloc_2855_, 1, v_k_2840_);
lean_ctor_set(v_reuseFailAlloc_2855_, 2, v_v_2841_);
lean_ctor_set(v_reuseFailAlloc_2855_, 3, v_l_2580_);
lean_ctor_set(v_reuseFailAlloc_2855_, 4, v_l_2580_);
v___x_2851_ = v_reuseFailAlloc_2855_;
goto v_reusejp_2850_;
}
v_reusejp_2850_:
{
lean_object* v___x_2853_; 
if (v_isShared_2839_ == 0)
{
lean_ctor_set(v___x_2838_, 4, v___x_2851_);
lean_ctor_set(v___x_2838_, 3, v___x_2849_);
lean_ctor_set(v___x_2838_, 2, v_v_2843_);
lean_ctor_set(v___x_2838_, 1, v_k_2842_);
lean_ctor_set(v___x_2838_, 0, v___x_2847_);
v___x_2853_ = v___x_2838_;
goto v_reusejp_2852_;
}
else
{
lean_object* v_reuseFailAlloc_2854_; 
v_reuseFailAlloc_2854_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2854_, 0, v___x_2847_);
lean_ctor_set(v_reuseFailAlloc_2854_, 1, v_k_2842_);
lean_ctor_set(v_reuseFailAlloc_2854_, 2, v_v_2843_);
lean_ctor_set(v_reuseFailAlloc_2854_, 3, v___x_2849_);
lean_ctor_set(v_reuseFailAlloc_2854_, 4, v___x_2851_);
v___x_2853_ = v_reuseFailAlloc_2854_;
goto v_reusejp_2852_;
}
v_reusejp_2852_:
{
return v___x_2853_;
}
}
}
}
}
}
else
{
lean_object* v_k_2867_; lean_object* v_v_2868_; lean_object* v___x_2869_; lean_object* v___x_2871_; 
v_k_2867_ = lean_ctor_get(v___x_2733_, 0);
lean_inc(v_k_2867_);
v_v_2868_ = lean_ctor_get(v___x_2733_, 1);
lean_inc(v_v_2868_);
lean_dec_ref(v___x_2733_);
v___x_2869_ = lean_unsigned_to_nat(2u);
if (v_isShared_2732_ == 0)
{
lean_ctor_set(v___x_2731_, 4, v_r_2581_);
lean_ctor_set(v___x_2731_, 3, v_l_2406_);
lean_ctor_set(v___x_2731_, 2, v_v_2868_);
lean_ctor_set(v___x_2731_, 1, v_k_2867_);
lean_ctor_set(v___x_2731_, 0, v___x_2869_);
v___x_2871_ = v___x_2731_;
goto v_reusejp_2870_;
}
else
{
lean_object* v_reuseFailAlloc_2872_; 
v_reuseFailAlloc_2872_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2872_, 0, v___x_2869_);
lean_ctor_set(v_reuseFailAlloc_2872_, 1, v_k_2867_);
lean_ctor_set(v_reuseFailAlloc_2872_, 2, v_v_2868_);
lean_ctor_set(v_reuseFailAlloc_2872_, 3, v_l_2406_);
lean_ctor_set(v_reuseFailAlloc_2872_, 4, v_r_2581_);
v___x_2871_ = v_reuseFailAlloc_2872_;
goto v_reusejp_2870_;
}
v_reusejp_2870_:
{
return v___x_2871_;
}
}
}
}
}
}
}
else
{
return v_l_2406_;
}
}
else
{
return v_r_2407_;
}
}
case 2:
{
lean_object* v_impl_2879_; lean_object* v___x_2880_; 
v_impl_2879_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1___redArg(v_k_2402_, v_r_2407_);
v___x_2880_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_2879_))
{
if (!lean_is_scalar(v_l_2406_))
{
lean_object* v_size_2881_; lean_object* v_size_2882_; lean_object* v_k_2883_; lean_object* v_v_2884_; lean_object* v_l_2885_; lean_object* v_r_2886_; lean_object* v___x_2887_; lean_object* v___x_2888_; uint8_t v___x_2889_; 
v_size_2881_ = lean_ctor_get(v_impl_2879_, 0);
v_size_2882_ = lean_ctor_get(v_l_2406_, 0);
v_k_2883_ = lean_ctor_get(v_l_2406_, 1);
v_v_2884_ = lean_ctor_get(v_l_2406_, 2);
v_l_2885_ = lean_ctor_get(v_l_2406_, 3);
v_r_2886_ = lean_ctor_get(v_l_2406_, 4);
lean_inc(v_r_2886_);
v___x_2887_ = lean_unsigned_to_nat(3u);
v___x_2888_ = lean_nat_mul(v___x_2887_, v_size_2881_);
v___x_2889_ = lean_nat_dec_lt(v___x_2888_, v_size_2882_);
lean_dec(v___x_2888_);
if (v___x_2889_ == 0)
{
lean_object* v___x_2890_; lean_object* v___x_2891_; lean_object* v___x_2893_; 
lean_dec(v_r_2886_);
v___x_2890_ = lean_nat_add(v___x_2880_, v_size_2882_);
v___x_2891_ = lean_nat_add(v___x_2890_, v_size_2881_);
lean_dec(v___x_2890_);
if (v_isShared_2410_ == 0)
{
lean_ctor_set(v___x_2409_, 4, v_impl_2879_);
lean_ctor_set(v___x_2409_, 0, v___x_2891_);
v___x_2893_ = v___x_2409_;
goto v_reusejp_2892_;
}
else
{
lean_object* v_reuseFailAlloc_2894_; 
v_reuseFailAlloc_2894_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2894_, 0, v___x_2891_);
lean_ctor_set(v_reuseFailAlloc_2894_, 1, v_k_2404_);
lean_ctor_set(v_reuseFailAlloc_2894_, 2, v_v_2405_);
lean_ctor_set(v_reuseFailAlloc_2894_, 3, v_l_2406_);
lean_ctor_set(v_reuseFailAlloc_2894_, 4, v_impl_2879_);
v___x_2893_ = v_reuseFailAlloc_2894_;
goto v_reusejp_2892_;
}
v_reusejp_2892_:
{
return v___x_2893_;
}
}
else
{
lean_object* v___x_2896_; uint8_t v_isShared_2897_; uint8_t v_isSharedCheck_2951_; 
lean_inc(v_l_2885_);
lean_inc(v_v_2884_);
lean_inc(v_k_2883_);
lean_inc(v_size_2882_);
v_isSharedCheck_2951_ = !lean_is_exclusive(v_l_2406_);
if (v_isSharedCheck_2951_ == 0)
{
lean_object* v_unused_2952_; lean_object* v_unused_2953_; lean_object* v_unused_2954_; lean_object* v_unused_2955_; lean_object* v_unused_2956_; 
v_unused_2952_ = lean_ctor_get(v_l_2406_, 4);
lean_dec(v_unused_2952_);
v_unused_2953_ = lean_ctor_get(v_l_2406_, 3);
lean_dec(v_unused_2953_);
v_unused_2954_ = lean_ctor_get(v_l_2406_, 2);
lean_dec(v_unused_2954_);
v_unused_2955_ = lean_ctor_get(v_l_2406_, 1);
lean_dec(v_unused_2955_);
v_unused_2956_ = lean_ctor_get(v_l_2406_, 0);
lean_dec(v_unused_2956_);
v___x_2896_ = v_l_2406_;
v_isShared_2897_ = v_isSharedCheck_2951_;
goto v_resetjp_2895_;
}
else
{
lean_dec(v_l_2406_);
v___x_2896_ = lean_box(0);
v_isShared_2897_ = v_isSharedCheck_2951_;
goto v_resetjp_2895_;
}
v_resetjp_2895_:
{
lean_object* v_size_2898_; lean_object* v_size_2899_; lean_object* v_k_2900_; lean_object* v_v_2901_; lean_object* v_l_2902_; lean_object* v_r_2903_; lean_object* v___x_2904_; lean_object* v___x_2905_; uint8_t v___x_2906_; 
v_size_2898_ = lean_ctor_get(v_l_2885_, 0);
v_size_2899_ = lean_ctor_get(v_r_2886_, 0);
v_k_2900_ = lean_ctor_get(v_r_2886_, 1);
v_v_2901_ = lean_ctor_get(v_r_2886_, 2);
v_l_2902_ = lean_ctor_get(v_r_2886_, 3);
v_r_2903_ = lean_ctor_get(v_r_2886_, 4);
v___x_2904_ = lean_unsigned_to_nat(2u);
v___x_2905_ = lean_nat_mul(v___x_2904_, v_size_2898_);
v___x_2906_ = lean_nat_dec_lt(v_size_2899_, v___x_2905_);
lean_dec(v___x_2905_);
if (v___x_2906_ == 0)
{
lean_object* v___x_2908_; uint8_t v_isShared_2909_; uint8_t v_isSharedCheck_2935_; 
lean_inc(v_r_2903_);
lean_inc(v_l_2902_);
lean_inc(v_v_2901_);
lean_inc(v_k_2900_);
v_isSharedCheck_2935_ = !lean_is_exclusive(v_r_2886_);
if (v_isSharedCheck_2935_ == 0)
{
lean_object* v_unused_2936_; lean_object* v_unused_2937_; lean_object* v_unused_2938_; lean_object* v_unused_2939_; lean_object* v_unused_2940_; 
v_unused_2936_ = lean_ctor_get(v_r_2886_, 4);
lean_dec(v_unused_2936_);
v_unused_2937_ = lean_ctor_get(v_r_2886_, 3);
lean_dec(v_unused_2937_);
v_unused_2938_ = lean_ctor_get(v_r_2886_, 2);
lean_dec(v_unused_2938_);
v_unused_2939_ = lean_ctor_get(v_r_2886_, 1);
lean_dec(v_unused_2939_);
v_unused_2940_ = lean_ctor_get(v_r_2886_, 0);
lean_dec(v_unused_2940_);
v___x_2908_ = v_r_2886_;
v_isShared_2909_ = v_isSharedCheck_2935_;
goto v_resetjp_2907_;
}
else
{
lean_dec(v_r_2886_);
v___x_2908_ = lean_box(0);
v_isShared_2909_ = v_isSharedCheck_2935_;
goto v_resetjp_2907_;
}
v_resetjp_2907_:
{
lean_object* v___x_2910_; lean_object* v___x_2911_; lean_object* v___y_2913_; lean_object* v___y_2914_; lean_object* v___y_2915_; lean_object* v___x_2923_; lean_object* v___y_2925_; 
v___x_2910_ = lean_nat_add(v___x_2880_, v_size_2882_);
lean_dec(v_size_2882_);
v___x_2911_ = lean_nat_add(v___x_2910_, v_size_2881_);
lean_dec(v___x_2910_);
v___x_2923_ = lean_nat_add(v___x_2880_, v_size_2898_);
if (!lean_is_scalar(v_l_2902_))
{
lean_object* v_size_2933_; 
v_size_2933_ = lean_ctor_get(v_l_2902_, 0);
lean_inc(v_size_2933_);
v___y_2925_ = v_size_2933_;
goto v___jp_2924_;
}
else
{
lean_object* v___x_2934_; 
v___x_2934_ = lean_unsigned_to_nat(0u);
v___y_2925_ = v___x_2934_;
goto v___jp_2924_;
}
v___jp_2912_:
{
lean_object* v___x_2916_; lean_object* v___x_2918_; 
v___x_2916_ = lean_nat_add(v___y_2914_, v___y_2915_);
lean_dec(v___y_2915_);
lean_dec(v___y_2914_);
if (v_isShared_2909_ == 0)
{
lean_ctor_set(v___x_2908_, 4, v_impl_2879_);
lean_ctor_set(v___x_2908_, 3, v_r_2903_);
lean_ctor_set(v___x_2908_, 2, v_v_2405_);
lean_ctor_set(v___x_2908_, 1, v_k_2404_);
lean_ctor_set(v___x_2908_, 0, v___x_2916_);
v___x_2918_ = v___x_2908_;
goto v_reusejp_2917_;
}
else
{
lean_object* v_reuseFailAlloc_2922_; 
v_reuseFailAlloc_2922_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2922_, 0, v___x_2916_);
lean_ctor_set(v_reuseFailAlloc_2922_, 1, v_k_2404_);
lean_ctor_set(v_reuseFailAlloc_2922_, 2, v_v_2405_);
lean_ctor_set(v_reuseFailAlloc_2922_, 3, v_r_2903_);
lean_ctor_set(v_reuseFailAlloc_2922_, 4, v_impl_2879_);
v___x_2918_ = v_reuseFailAlloc_2922_;
goto v_reusejp_2917_;
}
v_reusejp_2917_:
{
lean_object* v___x_2920_; 
if (v_isShared_2897_ == 0)
{
lean_ctor_set(v___x_2896_, 4, v___x_2918_);
lean_ctor_set(v___x_2896_, 3, v___y_2913_);
lean_ctor_set(v___x_2896_, 2, v_v_2901_);
lean_ctor_set(v___x_2896_, 1, v_k_2900_);
lean_ctor_set(v___x_2896_, 0, v___x_2911_);
v___x_2920_ = v___x_2896_;
goto v_reusejp_2919_;
}
else
{
lean_object* v_reuseFailAlloc_2921_; 
v_reuseFailAlloc_2921_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2921_, 0, v___x_2911_);
lean_ctor_set(v_reuseFailAlloc_2921_, 1, v_k_2900_);
lean_ctor_set(v_reuseFailAlloc_2921_, 2, v_v_2901_);
lean_ctor_set(v_reuseFailAlloc_2921_, 3, v___y_2913_);
lean_ctor_set(v_reuseFailAlloc_2921_, 4, v___x_2918_);
v___x_2920_ = v_reuseFailAlloc_2921_;
goto v_reusejp_2919_;
}
v_reusejp_2919_:
{
return v___x_2920_;
}
}
}
v___jp_2924_:
{
lean_object* v___x_2926_; lean_object* v___x_2928_; 
v___x_2926_ = lean_nat_add(v___x_2923_, v___y_2925_);
lean_dec(v___y_2925_);
lean_dec(v___x_2923_);
if (v_isShared_2410_ == 0)
{
lean_ctor_set(v___x_2409_, 4, v_l_2902_);
lean_ctor_set(v___x_2409_, 3, v_l_2885_);
lean_ctor_set(v___x_2409_, 2, v_v_2884_);
lean_ctor_set(v___x_2409_, 1, v_k_2883_);
lean_ctor_set(v___x_2409_, 0, v___x_2926_);
v___x_2928_ = v___x_2409_;
goto v_reusejp_2927_;
}
else
{
lean_object* v_reuseFailAlloc_2932_; 
v_reuseFailAlloc_2932_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2932_, 0, v___x_2926_);
lean_ctor_set(v_reuseFailAlloc_2932_, 1, v_k_2883_);
lean_ctor_set(v_reuseFailAlloc_2932_, 2, v_v_2884_);
lean_ctor_set(v_reuseFailAlloc_2932_, 3, v_l_2885_);
lean_ctor_set(v_reuseFailAlloc_2932_, 4, v_l_2902_);
v___x_2928_ = v_reuseFailAlloc_2932_;
goto v_reusejp_2927_;
}
v_reusejp_2927_:
{
lean_object* v___x_2929_; 
v___x_2929_ = lean_nat_add(v___x_2880_, v_size_2881_);
if (!lean_is_scalar(v_r_2903_))
{
lean_object* v_size_2930_; 
v_size_2930_ = lean_ctor_get(v_r_2903_, 0);
lean_inc(v_size_2930_);
v___y_2913_ = v___x_2928_;
v___y_2914_ = v___x_2929_;
v___y_2915_ = v_size_2930_;
goto v___jp_2912_;
}
else
{
lean_object* v___x_2931_; 
v___x_2931_ = lean_unsigned_to_nat(0u);
v___y_2913_ = v___x_2928_;
v___y_2914_ = v___x_2929_;
v___y_2915_ = v___x_2931_;
goto v___jp_2912_;
}
}
}
}
}
else
{
lean_object* v___x_2941_; lean_object* v___x_2942_; lean_object* v___x_2943_; lean_object* v___x_2944_; lean_object* v___x_2946_; 
v___x_2941_ = lean_nat_add(v___x_2880_, v_size_2882_);
lean_dec(v_size_2882_);
v___x_2942_ = lean_nat_add(v___x_2941_, v_size_2881_);
lean_dec(v___x_2941_);
v___x_2943_ = lean_nat_add(v___x_2880_, v_size_2881_);
v___x_2944_ = lean_nat_add(v___x_2943_, v_size_2899_);
lean_dec(v___x_2943_);
if (v_isShared_2897_ == 0)
{
lean_ctor_set(v___x_2896_, 4, v_impl_2879_);
lean_ctor_set(v___x_2896_, 3, v_r_2886_);
lean_ctor_set(v___x_2896_, 2, v_v_2405_);
lean_ctor_set(v___x_2896_, 1, v_k_2404_);
lean_ctor_set(v___x_2896_, 0, v___x_2944_);
v___x_2946_ = v___x_2896_;
goto v_reusejp_2945_;
}
else
{
lean_object* v_reuseFailAlloc_2950_; 
v_reuseFailAlloc_2950_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2950_, 0, v___x_2944_);
lean_ctor_set(v_reuseFailAlloc_2950_, 1, v_k_2404_);
lean_ctor_set(v_reuseFailAlloc_2950_, 2, v_v_2405_);
lean_ctor_set(v_reuseFailAlloc_2950_, 3, v_r_2886_);
lean_ctor_set(v_reuseFailAlloc_2950_, 4, v_impl_2879_);
v___x_2946_ = v_reuseFailAlloc_2950_;
goto v_reusejp_2945_;
}
v_reusejp_2945_:
{
lean_object* v___x_2948_; 
if (v_isShared_2410_ == 0)
{
lean_ctor_set(v___x_2409_, 4, v___x_2946_);
lean_ctor_set(v___x_2409_, 3, v_l_2885_);
lean_ctor_set(v___x_2409_, 2, v_v_2884_);
lean_ctor_set(v___x_2409_, 1, v_k_2883_);
lean_ctor_set(v___x_2409_, 0, v___x_2942_);
v___x_2948_ = v___x_2409_;
goto v_reusejp_2947_;
}
else
{
lean_object* v_reuseFailAlloc_2949_; 
v_reuseFailAlloc_2949_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2949_, 0, v___x_2942_);
lean_ctor_set(v_reuseFailAlloc_2949_, 1, v_k_2883_);
lean_ctor_set(v_reuseFailAlloc_2949_, 2, v_v_2884_);
lean_ctor_set(v_reuseFailAlloc_2949_, 3, v_l_2885_);
lean_ctor_set(v_reuseFailAlloc_2949_, 4, v___x_2946_);
v___x_2948_ = v_reuseFailAlloc_2949_;
goto v_reusejp_2947_;
}
v_reusejp_2947_:
{
return v___x_2948_;
}
}
}
}
}
}
else
{
lean_object* v_size_2957_; lean_object* v___x_2958_; lean_object* v___x_2960_; 
v_size_2957_ = lean_ctor_get(v_impl_2879_, 0);
v___x_2958_ = lean_nat_add(v___x_2880_, v_size_2957_);
if (v_isShared_2410_ == 0)
{
lean_ctor_set(v___x_2409_, 4, v_impl_2879_);
lean_ctor_set(v___x_2409_, 0, v___x_2958_);
v___x_2960_ = v___x_2409_;
goto v_reusejp_2959_;
}
else
{
lean_object* v_reuseFailAlloc_2961_; 
v_reuseFailAlloc_2961_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2961_, 0, v___x_2958_);
lean_ctor_set(v_reuseFailAlloc_2961_, 1, v_k_2404_);
lean_ctor_set(v_reuseFailAlloc_2961_, 2, v_v_2405_);
lean_ctor_set(v_reuseFailAlloc_2961_, 3, v_l_2406_);
lean_ctor_set(v_reuseFailAlloc_2961_, 4, v_impl_2879_);
v___x_2960_ = v_reuseFailAlloc_2961_;
goto v_reusejp_2959_;
}
v_reusejp_2959_:
{
return v___x_2960_;
}
}
}
else
{
if (!lean_is_scalar(v_l_2406_))
{
lean_object* v_l_2962_; 
v_l_2962_ = lean_ctor_get(v_l_2406_, 3);
if (!lean_is_scalar(v_l_2962_))
{
lean_object* v_r_2963_; 
lean_inc_ref(v_l_2962_);
v_r_2963_ = lean_ctor_get(v_l_2406_, 4);
lean_inc(v_r_2963_);
if (!lean_is_scalar(v_r_2963_))
{
lean_object* v_size_2964_; lean_object* v_k_2965_; lean_object* v_v_2966_; lean_object* v___x_2968_; uint8_t v_isShared_2969_; uint8_t v_isSharedCheck_2979_; 
v_size_2964_ = lean_ctor_get(v_l_2406_, 0);
v_k_2965_ = lean_ctor_get(v_l_2406_, 1);
v_v_2966_ = lean_ctor_get(v_l_2406_, 2);
v_isSharedCheck_2979_ = !lean_is_exclusive(v_l_2406_);
if (v_isSharedCheck_2979_ == 0)
{
lean_object* v_unused_2980_; lean_object* v_unused_2981_; 
v_unused_2980_ = lean_ctor_get(v_l_2406_, 4);
lean_dec(v_unused_2980_);
v_unused_2981_ = lean_ctor_get(v_l_2406_, 3);
lean_dec(v_unused_2981_);
v___x_2968_ = v_l_2406_;
v_isShared_2969_ = v_isSharedCheck_2979_;
goto v_resetjp_2967_;
}
else
{
lean_inc(v_v_2966_);
lean_inc(v_k_2965_);
lean_inc(v_size_2964_);
lean_dec(v_l_2406_);
v___x_2968_ = lean_box(0);
v_isShared_2969_ = v_isSharedCheck_2979_;
goto v_resetjp_2967_;
}
v_resetjp_2967_:
{
lean_object* v_size_2970_; lean_object* v___x_2971_; lean_object* v___x_2972_; lean_object* v___x_2974_; 
v_size_2970_ = lean_ctor_get(v_r_2963_, 0);
v___x_2971_ = lean_nat_add(v___x_2880_, v_size_2964_);
lean_dec(v_size_2964_);
v___x_2972_ = lean_nat_add(v___x_2880_, v_size_2970_);
if (v_isShared_2969_ == 0)
{
lean_ctor_set(v___x_2968_, 4, v_impl_2879_);
lean_ctor_set(v___x_2968_, 3, v_r_2963_);
lean_ctor_set(v___x_2968_, 2, v_v_2405_);
lean_ctor_set(v___x_2968_, 1, v_k_2404_);
lean_ctor_set(v___x_2968_, 0, v___x_2972_);
v___x_2974_ = v___x_2968_;
goto v_reusejp_2973_;
}
else
{
lean_object* v_reuseFailAlloc_2978_; 
v_reuseFailAlloc_2978_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2978_, 0, v___x_2972_);
lean_ctor_set(v_reuseFailAlloc_2978_, 1, v_k_2404_);
lean_ctor_set(v_reuseFailAlloc_2978_, 2, v_v_2405_);
lean_ctor_set(v_reuseFailAlloc_2978_, 3, v_r_2963_);
lean_ctor_set(v_reuseFailAlloc_2978_, 4, v_impl_2879_);
v___x_2974_ = v_reuseFailAlloc_2978_;
goto v_reusejp_2973_;
}
v_reusejp_2973_:
{
lean_object* v___x_2976_; 
if (v_isShared_2410_ == 0)
{
lean_ctor_set(v___x_2409_, 4, v___x_2974_);
lean_ctor_set(v___x_2409_, 3, v_l_2962_);
lean_ctor_set(v___x_2409_, 2, v_v_2966_);
lean_ctor_set(v___x_2409_, 1, v_k_2965_);
lean_ctor_set(v___x_2409_, 0, v___x_2971_);
v___x_2976_ = v___x_2409_;
goto v_reusejp_2975_;
}
else
{
lean_object* v_reuseFailAlloc_2977_; 
v_reuseFailAlloc_2977_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2977_, 0, v___x_2971_);
lean_ctor_set(v_reuseFailAlloc_2977_, 1, v_k_2965_);
lean_ctor_set(v_reuseFailAlloc_2977_, 2, v_v_2966_);
lean_ctor_set(v_reuseFailAlloc_2977_, 3, v_l_2962_);
lean_ctor_set(v_reuseFailAlloc_2977_, 4, v___x_2974_);
v___x_2976_ = v_reuseFailAlloc_2977_;
goto v_reusejp_2975_;
}
v_reusejp_2975_:
{
return v___x_2976_;
}
}
}
}
else
{
lean_object* v_k_2982_; lean_object* v_v_2983_; lean_object* v___x_2985_; uint8_t v_isShared_2986_; uint8_t v_isSharedCheck_2994_; 
v_k_2982_ = lean_ctor_get(v_l_2406_, 1);
v_v_2983_ = lean_ctor_get(v_l_2406_, 2);
v_isSharedCheck_2994_ = !lean_is_exclusive(v_l_2406_);
if (v_isSharedCheck_2994_ == 0)
{
lean_object* v_unused_2995_; lean_object* v_unused_2996_; lean_object* v_unused_2997_; 
v_unused_2995_ = lean_ctor_get(v_l_2406_, 4);
lean_dec(v_unused_2995_);
v_unused_2996_ = lean_ctor_get(v_l_2406_, 3);
lean_dec(v_unused_2996_);
v_unused_2997_ = lean_ctor_get(v_l_2406_, 0);
lean_dec(v_unused_2997_);
v___x_2985_ = v_l_2406_;
v_isShared_2986_ = v_isSharedCheck_2994_;
goto v_resetjp_2984_;
}
else
{
lean_inc(v_v_2983_);
lean_inc(v_k_2982_);
lean_dec(v_l_2406_);
v___x_2985_ = lean_box(0);
v_isShared_2986_ = v_isSharedCheck_2994_;
goto v_resetjp_2984_;
}
v_resetjp_2984_:
{
lean_object* v___x_2987_; lean_object* v___x_2989_; 
v___x_2987_ = lean_unsigned_to_nat(3u);
if (v_isShared_2986_ == 0)
{
lean_ctor_set(v___x_2985_, 3, v_r_2963_);
lean_ctor_set(v___x_2985_, 2, v_v_2405_);
lean_ctor_set(v___x_2985_, 1, v_k_2404_);
lean_ctor_set(v___x_2985_, 0, v___x_2880_);
v___x_2989_ = v___x_2985_;
goto v_reusejp_2988_;
}
else
{
lean_object* v_reuseFailAlloc_2993_; 
v_reuseFailAlloc_2993_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2993_, 0, v___x_2880_);
lean_ctor_set(v_reuseFailAlloc_2993_, 1, v_k_2404_);
lean_ctor_set(v_reuseFailAlloc_2993_, 2, v_v_2405_);
lean_ctor_set(v_reuseFailAlloc_2993_, 3, v_r_2963_);
lean_ctor_set(v_reuseFailAlloc_2993_, 4, v_r_2963_);
v___x_2989_ = v_reuseFailAlloc_2993_;
goto v_reusejp_2988_;
}
v_reusejp_2988_:
{
lean_object* v___x_2991_; 
if (v_isShared_2410_ == 0)
{
lean_ctor_set(v___x_2409_, 4, v___x_2989_);
lean_ctor_set(v___x_2409_, 3, v_l_2962_);
lean_ctor_set(v___x_2409_, 2, v_v_2983_);
lean_ctor_set(v___x_2409_, 1, v_k_2982_);
lean_ctor_set(v___x_2409_, 0, v___x_2987_);
v___x_2991_ = v___x_2409_;
goto v_reusejp_2990_;
}
else
{
lean_object* v_reuseFailAlloc_2992_; 
v_reuseFailAlloc_2992_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2992_, 0, v___x_2987_);
lean_ctor_set(v_reuseFailAlloc_2992_, 1, v_k_2982_);
lean_ctor_set(v_reuseFailAlloc_2992_, 2, v_v_2983_);
lean_ctor_set(v_reuseFailAlloc_2992_, 3, v_l_2962_);
lean_ctor_set(v_reuseFailAlloc_2992_, 4, v___x_2989_);
v___x_2991_ = v_reuseFailAlloc_2992_;
goto v_reusejp_2990_;
}
v_reusejp_2990_:
{
return v___x_2991_;
}
}
}
}
}
else
{
lean_object* v_r_2998_; 
v_r_2998_ = lean_ctor_get(v_l_2406_, 4);
lean_inc(v_r_2998_);
if (!lean_is_scalar(v_r_2998_))
{
lean_object* v_k_2999_; lean_object* v_v_3000_; lean_object* v___x_3002_; uint8_t v_isShared_3003_; uint8_t v_isSharedCheck_3023_; 
lean_inc(v_l_2962_);
v_k_2999_ = lean_ctor_get(v_l_2406_, 1);
v_v_3000_ = lean_ctor_get(v_l_2406_, 2);
v_isSharedCheck_3023_ = !lean_is_exclusive(v_l_2406_);
if (v_isSharedCheck_3023_ == 0)
{
lean_object* v_unused_3024_; lean_object* v_unused_3025_; lean_object* v_unused_3026_; 
v_unused_3024_ = lean_ctor_get(v_l_2406_, 4);
lean_dec(v_unused_3024_);
v_unused_3025_ = lean_ctor_get(v_l_2406_, 3);
lean_dec(v_unused_3025_);
v_unused_3026_ = lean_ctor_get(v_l_2406_, 0);
lean_dec(v_unused_3026_);
v___x_3002_ = v_l_2406_;
v_isShared_3003_ = v_isSharedCheck_3023_;
goto v_resetjp_3001_;
}
else
{
lean_inc(v_v_3000_);
lean_inc(v_k_2999_);
lean_dec(v_l_2406_);
v___x_3002_ = lean_box(0);
v_isShared_3003_ = v_isSharedCheck_3023_;
goto v_resetjp_3001_;
}
v_resetjp_3001_:
{
lean_object* v_k_3004_; lean_object* v_v_3005_; lean_object* v___x_3007_; uint8_t v_isShared_3008_; uint8_t v_isSharedCheck_3019_; 
v_k_3004_ = lean_ctor_get(v_r_2998_, 1);
v_v_3005_ = lean_ctor_get(v_r_2998_, 2);
v_isSharedCheck_3019_ = !lean_is_exclusive(v_r_2998_);
if (v_isSharedCheck_3019_ == 0)
{
lean_object* v_unused_3020_; lean_object* v_unused_3021_; lean_object* v_unused_3022_; 
v_unused_3020_ = lean_ctor_get(v_r_2998_, 4);
lean_dec(v_unused_3020_);
v_unused_3021_ = lean_ctor_get(v_r_2998_, 3);
lean_dec(v_unused_3021_);
v_unused_3022_ = lean_ctor_get(v_r_2998_, 0);
lean_dec(v_unused_3022_);
v___x_3007_ = v_r_2998_;
v_isShared_3008_ = v_isSharedCheck_3019_;
goto v_resetjp_3006_;
}
else
{
lean_inc(v_v_3005_);
lean_inc(v_k_3004_);
lean_dec(v_r_2998_);
v___x_3007_ = lean_box(0);
v_isShared_3008_ = v_isSharedCheck_3019_;
goto v_resetjp_3006_;
}
v_resetjp_3006_:
{
lean_object* v___x_3009_; lean_object* v___x_3011_; 
v___x_3009_ = lean_unsigned_to_nat(3u);
if (v_isShared_3008_ == 0)
{
lean_ctor_set(v___x_3007_, 4, v_l_2962_);
lean_ctor_set(v___x_3007_, 3, v_l_2962_);
lean_ctor_set(v___x_3007_, 2, v_v_3000_);
lean_ctor_set(v___x_3007_, 1, v_k_2999_);
lean_ctor_set(v___x_3007_, 0, v___x_2880_);
v___x_3011_ = v___x_3007_;
goto v_reusejp_3010_;
}
else
{
lean_object* v_reuseFailAlloc_3018_; 
v_reuseFailAlloc_3018_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3018_, 0, v___x_2880_);
lean_ctor_set(v_reuseFailAlloc_3018_, 1, v_k_2999_);
lean_ctor_set(v_reuseFailAlloc_3018_, 2, v_v_3000_);
lean_ctor_set(v_reuseFailAlloc_3018_, 3, v_l_2962_);
lean_ctor_set(v_reuseFailAlloc_3018_, 4, v_l_2962_);
v___x_3011_ = v_reuseFailAlloc_3018_;
goto v_reusejp_3010_;
}
v_reusejp_3010_:
{
lean_object* v___x_3013_; 
if (v_isShared_3003_ == 0)
{
lean_ctor_set(v___x_3002_, 4, v_l_2962_);
lean_ctor_set(v___x_3002_, 2, v_v_2405_);
lean_ctor_set(v___x_3002_, 1, v_k_2404_);
lean_ctor_set(v___x_3002_, 0, v___x_2880_);
v___x_3013_ = v___x_3002_;
goto v_reusejp_3012_;
}
else
{
lean_object* v_reuseFailAlloc_3017_; 
v_reuseFailAlloc_3017_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3017_, 0, v___x_2880_);
lean_ctor_set(v_reuseFailAlloc_3017_, 1, v_k_2404_);
lean_ctor_set(v_reuseFailAlloc_3017_, 2, v_v_2405_);
lean_ctor_set(v_reuseFailAlloc_3017_, 3, v_l_2962_);
lean_ctor_set(v_reuseFailAlloc_3017_, 4, v_l_2962_);
v___x_3013_ = v_reuseFailAlloc_3017_;
goto v_reusejp_3012_;
}
v_reusejp_3012_:
{
lean_object* v___x_3015_; 
if (v_isShared_2410_ == 0)
{
lean_ctor_set(v___x_2409_, 4, v___x_3013_);
lean_ctor_set(v___x_2409_, 3, v___x_3011_);
lean_ctor_set(v___x_2409_, 2, v_v_3005_);
lean_ctor_set(v___x_2409_, 1, v_k_3004_);
lean_ctor_set(v___x_2409_, 0, v___x_3009_);
v___x_3015_ = v___x_2409_;
goto v_reusejp_3014_;
}
else
{
lean_object* v_reuseFailAlloc_3016_; 
v_reuseFailAlloc_3016_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3016_, 0, v___x_3009_);
lean_ctor_set(v_reuseFailAlloc_3016_, 1, v_k_3004_);
lean_ctor_set(v_reuseFailAlloc_3016_, 2, v_v_3005_);
lean_ctor_set(v_reuseFailAlloc_3016_, 3, v___x_3011_);
lean_ctor_set(v_reuseFailAlloc_3016_, 4, v___x_3013_);
v___x_3015_ = v_reuseFailAlloc_3016_;
goto v_reusejp_3014_;
}
v_reusejp_3014_:
{
return v___x_3015_;
}
}
}
}
}
}
else
{
lean_object* v___x_3027_; lean_object* v___x_3029_; 
v___x_3027_ = lean_unsigned_to_nat(2u);
if (v_isShared_2410_ == 0)
{
lean_ctor_set(v___x_2409_, 4, v_r_2998_);
lean_ctor_set(v___x_2409_, 0, v___x_3027_);
v___x_3029_ = v___x_2409_;
goto v_reusejp_3028_;
}
else
{
lean_object* v_reuseFailAlloc_3030_; 
v_reuseFailAlloc_3030_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3030_, 0, v___x_3027_);
lean_ctor_set(v_reuseFailAlloc_3030_, 1, v_k_2404_);
lean_ctor_set(v_reuseFailAlloc_3030_, 2, v_v_2405_);
lean_ctor_set(v_reuseFailAlloc_3030_, 3, v_l_2406_);
lean_ctor_set(v_reuseFailAlloc_3030_, 4, v_r_2998_);
v___x_3029_ = v_reuseFailAlloc_3030_;
goto v_reusejp_3028_;
}
v_reusejp_3028_:
{
return v___x_3029_;
}
}
}
}
else
{
lean_object* v___x_3032_; 
if (v_isShared_2410_ == 0)
{
lean_ctor_set(v___x_2409_, 4, v_l_2406_);
lean_ctor_set(v___x_2409_, 0, v___x_2880_);
v___x_3032_ = v___x_2409_;
goto v_reusejp_3031_;
}
else
{
lean_object* v_reuseFailAlloc_3033_; 
v_reuseFailAlloc_3033_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3033_, 0, v___x_2880_);
lean_ctor_set(v_reuseFailAlloc_3033_, 1, v_k_2404_);
lean_ctor_set(v_reuseFailAlloc_3033_, 2, v_v_2405_);
lean_ctor_set(v_reuseFailAlloc_3033_, 3, v_l_2406_);
lean_ctor_set(v_reuseFailAlloc_3033_, 4, v_l_2406_);
v___x_3032_ = v_reuseFailAlloc_3033_;
goto v_reusejp_3031_;
}
v_reusejp_3031_:
{
return v___x_3032_;
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
return v_t_2403_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1___redArg___boxed(lean_object* v_k_3036_, lean_object* v_t_3037_){
_start:
{
lean_object* v_res_3038_; 
v_res_3038_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1___redArg(v_k_3036_, v_t_3037_);
lean_dec(v_k_3036_);
return v_res_3038_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__2_spec__2(lean_object* v_init_3039_, lean_object* v_x_3040_){
_start:
{
if (!lean_is_scalar(v_x_3040_))
{
lean_object* v_k_3041_; lean_object* v_v_3042_; lean_object* v_l_3043_; lean_object* v_r_3044_; lean_object* v___x_3045_; lean_object* v_n_3046_; uint8_t v___x_3047_; 
v_k_3041_ = lean_ctor_get(v_x_3040_, 1);
lean_inc_n(v_k_3041_, 2);
v_v_3042_ = lean_ctor_get(v_x_3040_, 2);
lean_inc(v_v_3042_);
v_l_3043_ = lean_ctor_get(v_x_3040_, 3);
lean_inc(v_l_3043_);
v_r_3044_ = lean_ctor_get(v_x_3040_, 4);
lean_inc(v_r_3044_);
lean_dec_ref_known(v_x_3040_, 5);
v___x_3045_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__2_spec__2(v_init_3039_, v_l_3043_);
lean_inc(v___x_3045_);
v_n_3046_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_minimize_spec__0_spec__0(v_k_3041_, v_v_3042_, v___x_3045_);
v___x_3047_ = l_Lean_Level_Canonical_Node_isEmpty(v_n_3046_);
if (v___x_3047_ == 0)
{
lean_object* v___x_3048_; 
v___x_3048_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__0___redArg(v_k_3041_, v_n_3046_, v___x_3045_);
v_init_3039_ = v___x_3048_;
v_x_3040_ = v_r_3044_;
goto _start;
}
else
{
lean_object* v___x_3050_; 
lean_dec_ref(v_n_3046_);
v___x_3050_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1___redArg(v_k_3041_, v___x_3045_);
lean_dec(v_k_3041_);
v_init_3039_ = v___x_3050_;
v_x_3040_ = v_r_3044_;
goto _start;
}
}
else
{
return v_init_3039_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_NormLevel_subsumption(lean_object* v_acc_3052_){
_start:
{
lean_object* v___x_3053_; 
lean_inc(v_acc_3052_);
v___x_3053_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__2_spec__2(v_acc_3052_, v_acc_3052_);
return v___x_3053_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__0(lean_object* v_00_u03b2_3054_, lean_object* v_k_3055_, lean_object* v_v_3056_, lean_object* v_t_3057_, lean_object* v_hl_3058_){
_start:
{
lean_object* v___x_3059_; 
v___x_3059_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__0___redArg(v_k_3055_, v_v_3056_, v_t_3057_);
return v___x_3059_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1(lean_object* v_00_u03b2_3060_, lean_object* v_k_3061_, lean_object* v_t_3062_, lean_object* v_h_3063_){
_start:
{
lean_object* v___x_3064_; 
v___x_3064_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1___redArg(v_k_3061_, v_t_3062_);
return v___x_3064_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1___boxed(lean_object* v_00_u03b2_3065_, lean_object* v_k_3066_, lean_object* v_t_3067_, lean_object* v_h_3068_){
_start:
{
lean_object* v_res_3069_; 
v_res_3069_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1(v_00_u03b2_3065_, v_k_3066_, v_t_3067_, v_h_3068_);
lean_dec(v_k_3066_);
return v_res_3069_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__2(lean_object* v_init_3070_, lean_object* v_t_3071_){
_start:
{
lean_object* v___x_3072_; 
v___x_3072_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__2_spec__2(v_init_3070_, v_t_3071_);
return v___x_3072_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_normalize(lean_object* v_l_3073_){
_start:
{
lean_object* v___x_3074_; lean_object* v___x_3075_; lean_object* v___x_3076_; lean_object* v___x_3077_; lean_object* v___x_3078_; 
v___x_3074_ = lean_box(0);
v___x_3075_ = lean_unsigned_to_nat(0u);
v___x_3076_ = lean_box(1);
v___x_3077_ = l_Lean_Level_Canonical_normalizeAux(v_l_3073_, v___x_3074_, v___x_3075_, v___x_3076_);
lean_inc(v___x_3077_);
v___x_3078_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__2_spec__2(v___x_3077_, v___x_3077_);
return v___x_3078_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Level_Canonical_NormLevel_le_spec__0(lean_object* v_a_3079_, lean_object* v_init_3080_, lean_object* v_x_3081_){
_start:
{
if (!lean_is_scalar(v_x_3081_))
{
lean_object* v_k_3082_; lean_object* v_v_3083_; lean_object* v_l_3084_; lean_object* v_r_3085_; lean_object* v___x_3086_; 
v_k_3082_ = lean_ctor_get(v_x_3081_, 1);
lean_inc(v_k_3082_);
v_v_3083_ = lean_ctor_get(v_x_3081_, 2);
lean_inc(v_v_3083_);
v_l_3084_ = lean_ctor_get(v_x_3081_, 3);
lean_inc(v_l_3084_);
v_r_3085_ = lean_ctor_get(v_x_3081_, 4);
lean_inc(v_r_3085_);
lean_dec_ref_known(v_x_3081_, 5);
lean_inc(v_a_3079_);
v___x_3086_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Level_Canonical_NormLevel_le_spec__0(v_a_3079_, v_init_3080_, v_l_3084_);
if (!lean_is_scalar(v___x_3086_))
{
lean_object* v_val_3087_; lean_object* v___x_3088_; uint8_t v___x_3089_; 
v_val_3087_ = lean_ctor_get(v___x_3086_, 0);
lean_inc(v_val_3087_);
lean_dec_ref_known(v___x_3086_, 1);
v___x_3088_ = ((lean_object*)(l_Lean_Level_Canonical_instOrdName___closed__0));
lean_inc(v_a_3079_);
v___x_3089_ = l_Lean_Level_Canonical_subset___redArg(v___x_3088_, v_k_3082_, v_a_3079_);
if (v___x_3089_ == 0)
{
lean_dec(v_v_3083_);
v_init_3080_ = v_val_3087_;
v_x_3081_ = v_r_3085_;
goto _start;
}
else
{
uint8_t v___x_3091_; lean_object* v_n_3092_; uint8_t v___x_3093_; 
v___x_3091_ = 0;
v_n_3092_ = l_Lean_Level_Canonical_Node_subsumeBy(v___x_3091_, v_val_3087_, v_v_3083_);
v___x_3093_ = l_Lean_Level_Canonical_Node_isEmpty(v_n_3092_);
if (v___x_3093_ == 0)
{
v_init_3080_ = v_n_3092_;
v_x_3081_ = v_r_3085_;
goto _start;
}
else
{
lean_object* v___x_3095_; 
lean_dec_ref(v_n_3092_);
lean_dec(v_r_3085_);
lean_dec(v_a_3079_);
v___x_3095_ = lean_box(0);
return v___x_3095_;
}
}
}
else
{
lean_dec(v_r_3085_);
lean_dec(v_v_3083_);
lean_dec(v_k_3082_);
lean_dec(v_a_3079_);
return v___x_3086_;
}
}
else
{
lean_object* v___x_3096_; 
lean_dec(v_a_3079_);
v___x_3096_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3096_, 0, v_init_3080_);
return v___x_3096_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_Canonical_NormLevel_le_spec__1(lean_object* v_l_u2082_3105_, lean_object* v_init_3106_, lean_object* v_x_3107_){
_start:
{
if (!lean_is_scalar(v_x_3107_))
{
lean_object* v_k_3108_; lean_object* v_v_3109_; lean_object* v_l_3110_; lean_object* v_r_3111_; lean_object* v___x_3112_; 
v_k_3108_ = lean_ctor_get(v_x_3107_, 1);
lean_inc(v_k_3108_);
v_v_3109_ = lean_ctor_get(v_x_3107_, 2);
lean_inc(v_v_3109_);
v_l_3110_ = lean_ctor_get(v_x_3107_, 3);
lean_inc(v_l_3110_);
v_r_3111_ = lean_ctor_get(v_x_3107_, 4);
lean_inc(v_r_3111_);
lean_dec_ref_known(v_x_3107_, 5);
lean_inc(v_l_u2082_3105_);
v___x_3112_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_Canonical_NormLevel_le_spec__1(v_l_u2082_3105_, v_init_3106_, v_l_3110_);
if (lean_ptr_tag(v___x_3112_) == 0)
{
lean_dec(v_r_3111_);
lean_dec(v_v_3109_);
lean_dec(v_k_3108_);
lean_dec(v_l_u2082_3105_);
return v___x_3112_;
}
else
{
lean_object* v___x_3113_; 
lean_dec_ref_known(v___x_3112_, 1);
lean_inc(v_l_u2082_3105_);
v___x_3113_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Level_Canonical_NormLevel_le_spec__0(v_k_3108_, v_v_3109_, v_l_u2082_3105_);
if (!lean_is_scalar(v___x_3113_))
{
lean_object* v___x_3116_; 
lean_dec_ref_known(v___x_3113_, 1);
lean_dec(v_r_3111_);
lean_dec(v_l_u2082_3105_);
v___x_3116_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_Canonical_NormLevel_le_spec__1___closed__2));
return v___x_3116_;
}
else
{
lean_object* v___x_3114_; 
v___x_3114_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__11));
v_init_3106_ = v___x_3114_;
v_x_3107_ = v_r_3111_;
goto _start;
}
}
}
else
{
lean_object* v___x_3117_; 
lean_dec(v_l_u2082_3105_);
v___x_3117_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3117_, 0, v_init_3106_);
return v___x_3117_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_NormLevel_le(lean_object* v_l_u2081_3118_, lean_object* v_l_u2082_3119_){
_start:
{
lean_object* v___y_3121_; lean_object* v___x_3126_; lean_object* v___x_3127_; lean_object* v_a_3128_; 
v___x_3126_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__11));
v___x_3127_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_Canonical_NormLevel_le_spec__1(v_l_u2082_3119_, v___x_3126_, v_l_u2081_3118_);
v_a_3128_ = lean_ctor_get(v___x_3127_, 0);
lean_inc(v_a_3128_);
lean_dec_ref(v___x_3127_);
v___y_3121_ = v_a_3128_;
goto v___jp_3120_;
v___jp_3120_:
{
lean_object* v_fst_3122_; 
v_fst_3122_ = lean_ctor_get(v___y_3121_, 0);
lean_inc(v_fst_3122_);
lean_dec_ref(v___y_3121_);
if (!lean_is_scalar(v_fst_3122_))
{
lean_object* v_val_3124_; uint8_t v___x_3125_; 
v_val_3124_ = lean_ctor_get(v_fst_3122_, 0);
lean_inc(v_val_3124_);
lean_dec_ref_known(v_fst_3122_, 1);
v___x_3125_ = lean_unbox(v_val_3124_);
lean_dec(v_val_3124_);
return v___x_3125_;
}
else
{
uint8_t v___x_3123_; 
v___x_3123_ = 1;
return v___x_3123_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_NormLevel_le___boxed(lean_object* v_l_u2081_3129_, lean_object* v_l_u2082_3130_){
_start:
{
uint8_t v_res_3131_; lean_object* v_r_3132_; 
v_res_3131_ = l_Lean_Level_Canonical_NormLevel_le(v_l_u2081_3129_, v_l_u2082_3130_);
v_r_3132_ = lean_box(v_res_3131_);
return v_r_3132_;
}
}
LEAN_EXPORT uint8_t l_List_beq___at___00instBEqOption_beq___at___00Lean_Level_isEquiv_spec__1_spec__1(lean_object* v_x_3133_, lean_object* v_x_3134_){
_start:
{
if (!lean_is_scalar(v_x_3133_))
{
if (!lean_is_scalar(v_x_3134_))
{
lean_object* v_head_3138_; lean_object* v_tail_3139_; lean_object* v_head_3140_; lean_object* v_tail_3141_; uint8_t v___x_3142_; 
v_head_3138_ = lean_ctor_get(v_x_3133_, 0);
v_tail_3139_ = lean_ctor_get(v_x_3133_, 1);
v_head_3140_ = lean_ctor_get(v_x_3134_, 0);
v_tail_3141_ = lean_ctor_get(v_x_3134_, 1);
v___x_3142_ = l_Lean_Level_Canonical_instBEqVarNode_beq(v_head_3138_, v_head_3140_);
if (v___x_3142_ == 0)
{
return v___x_3142_;
}
else
{
v_x_3133_ = v_tail_3139_;
v_x_3134_ = v_tail_3141_;
goto _start;
}
}
else
{
uint8_t v___x_3137_; 
v___x_3137_ = 0;
return v___x_3137_;
}
}
else
{
if (!lean_is_scalar(v_x_3134_))
{
uint8_t v___x_3136_; 
v___x_3136_ = 0;
return v___x_3136_;
}
else
{
uint8_t v___x_3135_; 
v___x_3135_ = 1;
return v___x_3135_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_beq___at___00instBEqOption_beq___at___00Lean_Level_isEquiv_spec__1_spec__1___boxed(lean_object* v_x_3144_, lean_object* v_x_3145_){
_start:
{
uint8_t v_res_3146_; lean_object* v_r_3147_; 
v_res_3146_ = l_List_beq___at___00instBEqOption_beq___at___00Lean_Level_isEquiv_spec__1_spec__1(v_x_3144_, v_x_3145_);
lean_dec(v_x_3145_);
lean_dec(v_x_3144_);
v_r_3147_ = lean_box(v_res_3146_);
return v_r_3147_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Level_isEquiv_spec__1(lean_object* v_x_3148_, lean_object* v_x_3149_){
_start:
{
if (!lean_is_scalar(v_x_3148_))
{
if (!lean_is_scalar(v_x_3149_))
{
lean_object* v_val_3153_; lean_object* v_val_3154_; lean_object* v_const_3155_; lean_object* v_var_3156_; lean_object* v_const_3157_; lean_object* v_var_3158_; uint8_t v___x_3159_; 
v_val_3153_ = lean_ctor_get(v_x_3148_, 0);
v_val_3154_ = lean_ctor_get(v_x_3149_, 0);
v_const_3155_ = lean_ctor_get(v_val_3153_, 0);
v_var_3156_ = lean_ctor_get(v_val_3153_, 1);
v_const_3157_ = lean_ctor_get(v_val_3154_, 0);
v_var_3158_ = lean_ctor_get(v_val_3154_, 1);
v___x_3159_ = lean_nat_dec_eq(v_const_3155_, v_const_3157_);
if (v___x_3159_ == 0)
{
return v___x_3159_;
}
else
{
uint8_t v___x_3160_; 
v___x_3160_ = l_List_beq___at___00instBEqOption_beq___at___00Lean_Level_isEquiv_spec__1_spec__1(v_var_3156_, v_var_3158_);
return v___x_3160_;
}
}
else
{
uint8_t v___x_3152_; 
v___x_3152_ = 0;
return v___x_3152_;
}
}
else
{
if (!lean_is_scalar(v_x_3149_))
{
uint8_t v___x_3151_; 
v___x_3151_ = 0;
return v___x_3151_;
}
else
{
uint8_t v___x_3150_; 
v___x_3150_ = 1;
return v___x_3150_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Level_isEquiv_spec__1___boxed(lean_object* v_x_3161_, lean_object* v_x_3162_){
_start:
{
uint8_t v_res_3163_; lean_object* v_r_3164_; 
v_res_3163_ = l_instBEqOption_beq___at___00Lean_Level_isEquiv_spec__1(v_x_3161_, v_x_3162_);
lean_dec(v_x_3162_);
lean_dec(v_x_3161_);
v_r_3164_ = lean_box(v_res_3163_);
return v_r_3164_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Level_isEquiv_spec__0___redArg(lean_object* v_t_3165_, lean_object* v_k_3166_){
_start:
{
if (!lean_is_scalar(v_t_3165_))
{
lean_object* v_k_3167_; lean_object* v_v_3168_; lean_object* v_l_3169_; lean_object* v_r_3170_; uint8_t v___x_3171_; 
v_k_3167_ = lean_ctor_get(v_t_3165_, 1);
v_v_3168_ = lean_ctor_get(v_t_3165_, 2);
v_l_3169_ = lean_ctor_get(v_t_3165_, 3);
v_r_3170_ = lean_ctor_get(v_t_3165_, 4);
v___x_3171_ = l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0(v_k_3166_, v_k_3167_);
switch(v___x_3171_)
{
case 0:
{
v_t_3165_ = v_l_3169_;
goto _start;
}
case 1:
{
lean_object* v___x_3173_; 
lean_inc(v_v_3168_);
v___x_3173_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3173_, 0, v_v_3168_);
return v___x_3173_;
}
case 2:
{
v_t_3165_ = v_r_3170_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_3175_; 
v___x_3175_ = lean_box(0);
return v___x_3175_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Level_isEquiv_spec__0___redArg___boxed(lean_object* v_t_3176_, lean_object* v_k_3177_){
_start:
{
lean_object* v_res_3178_; 
v_res_3178_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Level_isEquiv_spec__0___redArg(v_t_3176_, v_k_3177_);
lean_dec(v_k_3177_);
lean_dec(v_t_3176_);
return v_res_3178_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_isEquiv_spec__2(uint8_t v___x_3179_, lean_object* v___x_3180_, lean_object* v_init_3181_, lean_object* v_x_3182_){
_start:
{
if (!lean_is_scalar(v_x_3182_))
{
lean_object* v_k_3183_; lean_object* v_v_3184_; lean_object* v_l_3185_; lean_object* v_r_3186_; lean_object* v___x_3187_; 
v_k_3183_ = lean_ctor_get(v_x_3182_, 1);
v_v_3184_ = lean_ctor_get(v_x_3182_, 2);
v_l_3185_ = lean_ctor_get(v_x_3182_, 3);
v_r_3186_ = lean_ctor_get(v_x_3182_, 4);
v___x_3187_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_isEquiv_spec__2(v___x_3179_, v___x_3180_, v_init_3181_, v_l_3185_);
if (lean_ptr_tag(v___x_3187_) == 0)
{
return v___x_3187_;
}
else
{
lean_object* v___x_3189_; uint8_t v_isShared_3190_; uint8_t v_isSharedCheck_3204_; 
v_isSharedCheck_3204_ = !lean_is_exclusive(v___x_3187_);
if (v_isSharedCheck_3204_ == 0)
{
lean_object* v_unused_3205_; 
v_unused_3205_ = lean_ctor_get(v___x_3187_, 0);
lean_dec(v_unused_3205_);
v___x_3189_ = v___x_3187_;
v_isShared_3190_ = v_isSharedCheck_3204_;
goto v_resetjp_3188_;
}
else
{
lean_dec(v___x_3187_);
v___x_3189_ = lean_box(0);
v_isShared_3190_ = v_isSharedCheck_3204_;
goto v_resetjp_3188_;
}
v_resetjp_3188_:
{
lean_object* v___x_3191_; lean_object* v___x_3199_; lean_object* v___x_3200_; uint8_t v___x_3201_; 
v___x_3191_ = lean_box(0);
v___x_3199_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Level_isEquiv_spec__0___redArg(v___x_3180_, v_k_3183_);
lean_inc(v_v_3184_);
v___x_3200_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3200_, 0, v_v_3184_);
v___x_3201_ = l_instBEqOption_beq___at___00Lean_Level_isEquiv_spec__1(v___x_3199_, v___x_3200_);
lean_dec_ref_known(v___x_3200_, 1);
lean_dec(v___x_3199_);
if (v___x_3201_ == 0)
{
goto v___jp_3192_;
}
else
{
if (v___x_3179_ == 0)
{
lean_object* v___x_3202_; 
lean_del_object(v___x_3189_);
v___x_3202_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__11));
v_init_3181_ = v___x_3202_;
v_x_3182_ = v_r_3186_;
goto _start;
}
else
{
goto v___jp_3192_;
}
}
v___jp_3192_:
{
lean_object* v___x_3193_; lean_object* v___x_3194_; lean_object* v___x_3195_; lean_object* v___x_3197_; 
v___x_3193_ = lean_box(v___x_3179_);
v___x_3194_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3194_, 0, v___x_3193_);
v___x_3195_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3195_, 0, v___x_3194_);
lean_ctor_set(v___x_3195_, 1, v___x_3191_);
if (v_isShared_3190_ == 0)
{
lean_ctor_set_tag(v___x_3189_, 0);
lean_ctor_set(v___x_3189_, 0, v___x_3195_);
v___x_3197_ = v___x_3189_;
goto v_reusejp_3196_;
}
else
{
lean_object* v_reuseFailAlloc_3198_; 
v_reuseFailAlloc_3198_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3198_, 0, v___x_3195_);
v___x_3197_ = v_reuseFailAlloc_3198_;
goto v_reusejp_3196_;
}
v_reusejp_3196_:
{
return v___x_3197_;
}
}
}
}
}
else
{
lean_object* v___x_3206_; 
v___x_3206_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3206_, 0, v_init_3181_);
return v___x_3206_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_isEquiv_spec__2___boxed(lean_object* v___x_3207_, lean_object* v___x_3208_, lean_object* v_init_3209_, lean_object* v_x_3210_){
_start:
{
uint8_t v___x_494__boxed_3211_; lean_object* v_res_3212_; 
v___x_494__boxed_3211_ = lean_unbox(v___x_3207_);
v_res_3212_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_isEquiv_spec__2(v___x_494__boxed_3211_, v___x_3208_, v_init_3209_, v_x_3210_);
lean_dec(v_x_3210_);
lean_dec(v___x_3208_);
return v_res_3212_;
}
}
LEAN_EXPORT uint8_t lean_level_is_equiv(lean_object* v_u_3213_, lean_object* v_v_3214_){
_start:
{
lean_object* v___y_3216_; uint8_t v___x_3221_; uint8_t v___x_3222_; 
v___x_3221_ = lean_level_eq(v_u_3213_, v_v_3214_);
v___x_3222_ = 1;
if (v___x_3221_ == 0)
{
lean_object* v_un_3223_; lean_object* v_vn_3224_; uint8_t v___x_3225_; 
v_un_3223_ = l_Lean_Level_normalize(v_u_3213_);
v_vn_3224_ = l_Lean_Level_normalize(v_v_3214_);
v___x_3225_ = lean_level_eq(v_un_3223_, v_vn_3224_);
if (v___x_3225_ == 0)
{
lean_object* v___x_3226_; lean_object* v___x_3227_; lean_object* v___y_3233_; lean_object* v___x_3238_; lean_object* v___x_3239_; lean_object* v_a_3240_; 
v___x_3226_ = l_Lean_Level_Canonical_normalize(v_un_3223_);
v___x_3227_ = l_Lean_Level_Canonical_normalize(v_vn_3224_);
v___x_3238_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__11));
v___x_3239_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_isEquiv_spec__2(v___x_3225_, v___x_3227_, v___x_3238_, v___x_3226_);
v_a_3240_ = lean_ctor_get(v___x_3239_, 0);
lean_inc(v_a_3240_);
lean_dec_ref(v___x_3239_);
v___y_3233_ = v_a_3240_;
goto v___jp_3232_;
v___jp_3228_:
{
lean_object* v___x_3229_; lean_object* v___x_3230_; lean_object* v_a_3231_; 
v___x_3229_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__11));
v___x_3230_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_isEquiv_spec__2(v___x_3225_, v___x_3226_, v___x_3229_, v___x_3227_);
lean_dec(v___x_3227_);
lean_dec(v___x_3226_);
v_a_3231_ = lean_ctor_get(v___x_3230_, 0);
lean_inc(v_a_3231_);
lean_dec_ref(v___x_3230_);
v___y_3216_ = v_a_3231_;
goto v___jp_3215_;
}
v___jp_3232_:
{
lean_object* v_fst_3234_; 
v_fst_3234_ = lean_ctor_get(v___y_3233_, 0);
lean_inc(v_fst_3234_);
lean_dec_ref(v___y_3233_);
if (!lean_is_scalar(v_fst_3234_))
{
lean_object* v_val_3235_; uint8_t v___x_3236_; 
v_val_3235_ = lean_ctor_get(v_fst_3234_, 0);
lean_inc(v_val_3235_);
lean_dec_ref_known(v_fst_3234_, 1);
v___x_3236_ = lean_unbox(v_val_3235_);
if (v___x_3236_ == 0)
{
uint8_t v___x_3237_; 
lean_dec(v___x_3227_);
lean_dec(v___x_3226_);
v___x_3237_ = lean_unbox(v_val_3235_);
lean_dec(v_val_3235_);
return v___x_3237_;
}
else
{
lean_dec(v_val_3235_);
goto v___jp_3228_;
}
}
else
{
goto v___jp_3228_;
}
}
}
else
{
lean_dec(v_vn_3224_);
lean_dec(v_un_3223_);
return v___x_3222_;
}
}
else
{
return v___x_3222_;
}
v___jp_3215_:
{
lean_object* v_fst_3217_; 
v_fst_3217_ = lean_ctor_get(v___y_3216_, 0);
lean_inc(v_fst_3217_);
lean_dec_ref(v___y_3216_);
if (!lean_is_scalar(v_fst_3217_))
{
lean_object* v_val_3219_; uint8_t v___x_3220_; 
v_val_3219_ = lean_ctor_get(v_fst_3217_, 0);
lean_inc(v_val_3219_);
lean_dec_ref_known(v_fst_3217_, 1);
v___x_3220_ = lean_unbox(v_val_3219_);
lean_dec(v_val_3219_);
return v___x_3220_;
}
else
{
uint8_t v___x_3218_; 
v___x_3218_ = 1;
return v___x_3218_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_isEquiv___boxed(lean_object* v_u_3241_, lean_object* v_v_3242_){
_start:
{
uint8_t v_res_3243_; lean_object* v_r_3244_; 
v_res_3243_ = lean_level_is_equiv(v_u_3241_, v_v_3242_);
lean_dec(v_v_3242_);
lean_dec(v_u_3241_);
v_r_3244_ = lean_box(v_res_3243_);
return v_r_3244_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Level_isEquiv_spec__0(lean_object* v_00_u03b4_3245_, lean_object* v_t_3246_, lean_object* v_k_3247_){
_start:
{
lean_object* v___x_3248_; 
v___x_3248_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Level_isEquiv_spec__0___redArg(v_t_3246_, v_k_3247_);
return v___x_3248_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Level_isEquiv_spec__0___boxed(lean_object* v_00_u03b4_3249_, lean_object* v_t_3250_, lean_object* v_k_3251_){
_start:
{
lean_object* v_res_3252_; 
v_res_3252_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Level_isEquiv_spec__0(v_00_u03b4_3249_, v_t_3250_, v_k_3251_);
lean_dec(v_k_3251_);
lean_dec(v_t_3250_);
return v_res_3252_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_dec(lean_object* v_x_3253_){
_start:
{
lean_object* v_l_u2081_3255_; lean_object* v_l_u2082_3256_; 
switch(lean_obj_tag(v_x_3253_))
{
case 1:
{
lean_object* v_a_3269_; lean_object* v___x_3270_; 
v_a_3269_ = lean_ctor_get(v_x_3253_, 0);
lean_inc(v_a_3269_);
v___x_3270_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3270_, 0, v_a_3269_);
return v___x_3270_;
}
case 2:
{
lean_object* v_a_3271_; lean_object* v_a_3272_; 
v_a_3271_ = lean_ctor_get(v_x_3253_, 0);
v_a_3272_ = lean_ctor_get(v_x_3253_, 1);
v_l_u2081_3255_ = v_a_3271_;
v_l_u2082_3256_ = v_a_3272_;
goto v___jp_3254_;
}
case 3:
{
lean_object* v_a_3273_; lean_object* v_a_3274_; 
v_a_3273_ = lean_ctor_get(v_x_3253_, 0);
v_a_3274_ = lean_ctor_get(v_x_3253_, 1);
v_l_u2081_3255_ = v_a_3273_;
v_l_u2082_3256_ = v_a_3274_;
goto v___jp_3254_;
}
default: 
{
lean_object* v___x_3275_; 
v___x_3275_ = lean_box(0);
return v___x_3275_;
}
}
v___jp_3254_:
{
lean_object* v___x_3257_; 
v___x_3257_ = l_Lean_Level_dec(v_l_u2081_3255_);
if (!lean_is_scalar(v___x_3257_))
{
lean_object* v_val_3258_; lean_object* v___x_3259_; 
v_val_3258_ = lean_ctor_get(v___x_3257_, 0);
lean_inc(v_val_3258_);
lean_dec_ref_known(v___x_3257_, 1);
v___x_3259_ = l_Lean_Level_dec(v_l_u2082_3256_);
if (!lean_is_scalar(v___x_3259_))
{
lean_object* v_val_3260_; lean_object* v___x_3262_; uint8_t v_isShared_3263_; uint8_t v_isSharedCheck_3268_; 
v_val_3260_ = lean_ctor_get(v___x_3259_, 0);
v_isSharedCheck_3268_ = !lean_is_exclusive(v___x_3259_);
if (v_isSharedCheck_3268_ == 0)
{
v___x_3262_ = v___x_3259_;
v_isShared_3263_ = v_isSharedCheck_3268_;
goto v_resetjp_3261_;
}
else
{
lean_inc(v_val_3260_);
lean_dec(v___x_3259_);
v___x_3262_ = lean_box(0);
v_isShared_3263_ = v_isSharedCheck_3268_;
goto v_resetjp_3261_;
}
v_resetjp_3261_:
{
lean_object* v___x_3264_; lean_object* v___x_3266_; 
v___x_3264_ = l_Lean_Level_max___override(v_val_3258_, v_val_3260_);
if (v_isShared_3263_ == 0)
{
lean_ctor_set(v___x_3262_, 0, v___x_3264_);
v___x_3266_ = v___x_3262_;
goto v_reusejp_3265_;
}
else
{
lean_object* v_reuseFailAlloc_3267_; 
v_reuseFailAlloc_3267_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3267_, 0, v___x_3264_);
v___x_3266_ = v_reuseFailAlloc_3267_;
goto v_reusejp_3265_;
}
v_reusejp_3265_:
{
return v___x_3266_;
}
}
}
else
{
lean_dec(v_val_3258_);
return v___x_3259_;
}
}
else
{
return v___x_3257_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_dec___boxed(lean_object* v_x_3276_){
_start:
{
lean_object* v_res_3277_; 
v_res_3277_ = l_Lean_Level_dec(v_x_3276_);
lean_dec(v_x_3276_);
return v_res_3277_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_ctorIdx___impl(lean_object* v_x_3278_){
_start:
{
lean_object* v___x_3279_; 
v___x_3279_ = lean_obj_tag_nat(v_x_3278_);
return v___x_3279_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_ctorIdx___impl___boxed(lean_object* v_x_3280_){
_start:
{
lean_object* v_res_3281_; 
v_res_3281_ = l_Lean_Level_PP_Result_ctorIdx___impl(v_x_3280_);
lean_dec_ref(v_x_3280_);
return v_res_3281_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_ctorElim___redArg(lean_object* v_t_3282_, lean_object* v_k_3283_){
_start:
{
if (lean_ptr_tag(v_t_3282_) == 2)
{
lean_object* v_a_3284_; lean_object* v_a_3285_; lean_object* v___x_3286_; 
v_a_3284_ = lean_ctor_get(v_t_3282_, 0);
lean_inc_ref(v_a_3284_);
v_a_3285_ = lean_ctor_get(v_t_3282_, 1);
lean_inc(v_a_3285_);
lean_dec_ref_known(v_t_3282_, 2);
v___x_3286_ = lean_apply_2(v_k_3283_, v_a_3284_, v_a_3285_);
return v___x_3286_;
}
else
{
lean_object* v_a_3287_; lean_object* v___x_3288_; 
v_a_3287_ = lean_ctor_get(v_t_3282_, 0);
lean_inc(v_a_3287_);
lean_dec_ref(v_t_3282_);
v___x_3288_ = lean_apply_1(v_k_3283_, v_a_3287_);
return v___x_3288_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_ctorElim(lean_object* v_motive__1_3289_, lean_object* v_ctorIdx_3290_, lean_object* v_t_3291_, lean_object* v_h_3292_, lean_object* v_k_3293_){
_start:
{
lean_object* v___x_3294_; 
v___x_3294_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3291_, v_k_3293_);
return v___x_3294_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_ctorElim___boxed(lean_object* v_motive__1_3295_, lean_object* v_ctorIdx_3296_, lean_object* v_t_3297_, lean_object* v_h_3298_, lean_object* v_k_3299_){
_start:
{
lean_object* v_res_3300_; 
v_res_3300_ = l_Lean_Level_PP_Result_ctorElim(v_motive__1_3295_, v_ctorIdx_3296_, v_t_3297_, v_h_3298_, v_k_3299_);
lean_dec(v_ctorIdx_3296_);
return v_res_3300_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_leaf_elim___redArg(lean_object* v_t_3301_, lean_object* v_leaf_3302_){
_start:
{
lean_object* v___x_3303_; 
v___x_3303_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3301_, v_leaf_3302_);
return v___x_3303_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_leaf_elim(lean_object* v_motive__1_3304_, lean_object* v_t_3305_, lean_object* v_h_3306_, lean_object* v_leaf_3307_){
_start:
{
lean_object* v___x_3308_; 
v___x_3308_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3305_, v_leaf_3307_);
return v___x_3308_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_num_elim___redArg(lean_object* v_t_3309_, lean_object* v_num_3310_){
_start:
{
lean_object* v___x_3311_; 
v___x_3311_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3309_, v_num_3310_);
return v___x_3311_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_num_elim(lean_object* v_motive__1_3312_, lean_object* v_t_3313_, lean_object* v_h_3314_, lean_object* v_num_3315_){
_start:
{
lean_object* v___x_3316_; 
v___x_3316_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3313_, v_num_3315_);
return v___x_3316_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_offset_elim___redArg(lean_object* v_t_3317_, lean_object* v_offset_3318_){
_start:
{
lean_object* v___x_3319_; 
v___x_3319_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3317_, v_offset_3318_);
return v___x_3319_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_offset_elim(lean_object* v_motive__1_3320_, lean_object* v_t_3321_, lean_object* v_h_3322_, lean_object* v_offset_3323_){
_start:
{
lean_object* v___x_3324_; 
v___x_3324_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3321_, v_offset_3323_);
return v___x_3324_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_maxNode_elim___redArg(lean_object* v_t_3325_, lean_object* v_maxNode_3326_){
_start:
{
lean_object* v___x_3327_; 
v___x_3327_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3325_, v_maxNode_3326_);
return v___x_3327_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_maxNode_elim(lean_object* v_motive__1_3328_, lean_object* v_t_3329_, lean_object* v_h_3330_, lean_object* v_maxNode_3331_){
_start:
{
lean_object* v___x_3332_; 
v___x_3332_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3329_, v_maxNode_3331_);
return v___x_3332_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_imaxNode_elim___redArg(lean_object* v_t_3333_, lean_object* v_imaxNode_3334_){
_start:
{
lean_object* v___x_3335_; 
v___x_3335_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3333_, v_imaxNode_3334_);
return v___x_3335_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_imaxNode_elim(lean_object* v_motive__1_3336_, lean_object* v_t_3337_, lean_object* v_h_3338_, lean_object* v_imaxNode_3339_){
_start:
{
lean_object* v___x_3340_; 
v___x_3340_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3337_, v_imaxNode_3339_);
return v___x_3340_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_succ(lean_object* v_x_3341_){
_start:
{
switch(lean_ptr_tag(v_x_3341_))
{
case 2:
{
lean_object* v_a_3342_; lean_object* v_a_3343_; lean_object* v___x_3345_; uint8_t v_isShared_3346_; uint8_t v_isSharedCheck_3352_; 
v_a_3342_ = lean_ctor_get(v_x_3341_, 0);
v_a_3343_ = lean_ctor_get(v_x_3341_, 1);
v_isSharedCheck_3352_ = !lean_is_exclusive(v_x_3341_);
if (v_isSharedCheck_3352_ == 0)
{
v___x_3345_ = v_x_3341_;
v_isShared_3346_ = v_isSharedCheck_3352_;
goto v_resetjp_3344_;
}
else
{
lean_inc(v_a_3343_);
lean_inc(v_a_3342_);
lean_dec(v_x_3341_);
v___x_3345_ = lean_box(0);
v_isShared_3346_ = v_isSharedCheck_3352_;
goto v_resetjp_3344_;
}
v_resetjp_3344_:
{
lean_object* v___x_3347_; lean_object* v___x_3348_; lean_object* v___x_3350_; 
v___x_3347_ = lean_unsigned_to_nat(1u);
v___x_3348_ = lean_nat_add(v_a_3343_, v___x_3347_);
lean_dec(v_a_3343_);
if (v_isShared_3346_ == 0)
{
lean_ctor_set(v___x_3345_, 1, v___x_3348_);
v___x_3350_ = v___x_3345_;
goto v_reusejp_3349_;
}
else
{
lean_object* v_reuseFailAlloc_3351_; 
v_reuseFailAlloc_3351_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3351_, 0, v_a_3342_);
lean_ctor_set(v_reuseFailAlloc_3351_, 1, v___x_3348_);
v___x_3350_ = v_reuseFailAlloc_3351_;
goto v_reusejp_3349_;
}
v_reusejp_3349_:
{
return v___x_3350_;
}
}
}
case 1:
{
lean_object* v_a_3353_; lean_object* v___x_3355_; uint8_t v_isShared_3356_; uint8_t v_isSharedCheck_3362_; 
v_a_3353_ = lean_ctor_get(v_x_3341_, 0);
v_isSharedCheck_3362_ = !lean_is_exclusive(v_x_3341_);
if (v_isSharedCheck_3362_ == 0)
{
v___x_3355_ = v_x_3341_;
v_isShared_3356_ = v_isSharedCheck_3362_;
goto v_resetjp_3354_;
}
else
{
lean_inc(v_a_3353_);
lean_dec(v_x_3341_);
v___x_3355_ = lean_box(0);
v_isShared_3356_ = v_isSharedCheck_3362_;
goto v_resetjp_3354_;
}
v_resetjp_3354_:
{
lean_object* v___x_3357_; lean_object* v___x_3358_; lean_object* v___x_3360_; 
v___x_3357_ = lean_unsigned_to_nat(1u);
v___x_3358_ = lean_nat_add(v_a_3353_, v___x_3357_);
lean_dec(v_a_3353_);
if (v_isShared_3356_ == 0)
{
lean_ctor_set(v___x_3355_, 0, v___x_3358_);
v___x_3360_ = v___x_3355_;
goto v_reusejp_3359_;
}
else
{
lean_object* v_reuseFailAlloc_3361_; 
v_reuseFailAlloc_3361_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3361_, 0, v___x_3358_);
v___x_3360_ = v_reuseFailAlloc_3361_;
goto v_reusejp_3359_;
}
v_reusejp_3359_:
{
return v___x_3360_;
}
}
}
default: 
{
lean_object* v___x_3363_; lean_object* v___x_3364_; 
v___x_3363_ = lean_unsigned_to_nat(1u);
v___x_3364_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3364_, 0, v_x_3341_);
lean_ctor_set(v___x_3364_, 1, v___x_3363_);
return v___x_3364_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_max(lean_object* v_x_3365_, lean_object* v_x_3366_){
_start:
{
if (lean_ptr_tag(v_x_3366_) == 3)
{
lean_object* v_a_3367_; lean_object* v___x_3369_; uint8_t v_isShared_3370_; uint8_t v_isSharedCheck_3375_; 
v_a_3367_ = lean_ctor_get(v_x_3366_, 0);
v_isSharedCheck_3375_ = !lean_is_exclusive(v_x_3366_);
if (v_isSharedCheck_3375_ == 0)
{
v___x_3369_ = v_x_3366_;
v_isShared_3370_ = v_isSharedCheck_3375_;
goto v_resetjp_3368_;
}
else
{
lean_inc(v_a_3367_);
lean_dec(v_x_3366_);
v___x_3369_ = lean_box(0);
v_isShared_3370_ = v_isSharedCheck_3375_;
goto v_resetjp_3368_;
}
v_resetjp_3368_:
{
lean_object* v___x_3371_; lean_object* v___x_3373_; 
v___x_3371_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3371_, 0, v_x_3365_);
lean_ctor_set(v___x_3371_, 1, v_a_3367_);
if (v_isShared_3370_ == 0)
{
lean_ctor_set(v___x_3369_, 0, v___x_3371_);
v___x_3373_ = v___x_3369_;
goto v_reusejp_3372_;
}
else
{
lean_object* v_reuseFailAlloc_3374_; 
v_reuseFailAlloc_3374_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3374_, 0, v___x_3371_);
v___x_3373_ = v_reuseFailAlloc_3374_;
goto v_reusejp_3372_;
}
v_reusejp_3372_:
{
return v___x_3373_;
}
}
}
else
{
lean_object* v___x_3376_; lean_object* v___x_3377_; lean_object* v___x_3378_; lean_object* v___x_3379_; 
v___x_3376_ = lean_box(0);
v___x_3377_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3377_, 0, v_x_3366_);
lean_ctor_set(v___x_3377_, 1, v___x_3376_);
v___x_3378_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3378_, 0, v_x_3365_);
lean_ctor_set(v___x_3378_, 1, v___x_3377_);
v___x_3379_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3379_, 0, v___x_3378_);
return v___x_3379_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_imax(lean_object* v_x_3380_, lean_object* v_x_3381_){
_start:
{
if (lean_ptr_tag(v_x_3381_) == 4)
{
lean_object* v_a_3382_; lean_object* v___x_3384_; uint8_t v_isShared_3385_; uint8_t v_isSharedCheck_3390_; 
v_a_3382_ = lean_ctor_get(v_x_3381_, 0);
v_isSharedCheck_3390_ = !lean_is_exclusive(v_x_3381_);
if (v_isSharedCheck_3390_ == 0)
{
v___x_3384_ = v_x_3381_;
v_isShared_3385_ = v_isSharedCheck_3390_;
goto v_resetjp_3383_;
}
else
{
lean_inc(v_a_3382_);
lean_dec(v_x_3381_);
v___x_3384_ = lean_box(0);
v_isShared_3385_ = v_isSharedCheck_3390_;
goto v_resetjp_3383_;
}
v_resetjp_3383_:
{
lean_object* v___x_3386_; lean_object* v___x_3388_; 
v___x_3386_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3386_, 0, v_x_3380_);
lean_ctor_set(v___x_3386_, 1, v_a_3382_);
if (v_isShared_3385_ == 0)
{
lean_ctor_set(v___x_3384_, 0, v___x_3386_);
v___x_3388_ = v___x_3384_;
goto v_reusejp_3387_;
}
else
{
lean_object* v_reuseFailAlloc_3389_; 
v_reuseFailAlloc_3389_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3389_, 0, v___x_3386_);
v___x_3388_ = v_reuseFailAlloc_3389_;
goto v_reusejp_3387_;
}
v_reusejp_3387_:
{
return v___x_3388_;
}
}
}
else
{
lean_object* v___x_3391_; lean_object* v___x_3392_; lean_object* v___x_3393_; lean_object* v___x_3394_; 
v___x_3391_ = lean_box(0);
v___x_3392_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3392_, 0, v_x_3381_);
lean_ctor_set(v___x_3392_, 1, v___x_3391_);
v___x_3393_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3393_, 0, v_x_3380_);
lean_ctor_set(v___x_3393_, 1, v___x_3392_);
v___x_3394_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_3394_, 0, v___x_3393_);
return v___x_3394_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_toResult(lean_object* v_l_3413_, lean_object* v_a_3414_){
_start:
{
switch(lean_obj_tag(v_l_3413_))
{
case 0:
{
lean_object* v___x_3415_; 
v___x_3415_ = ((lean_object*)(l_Lean_Level_PP_toResult___closed__0));
return v___x_3415_;
}
case 1:
{
lean_object* v_a_3416_; lean_object* v___x_3417_; lean_object* v___x_3418_; 
v_a_3416_ = lean_ctor_get(v_l_3413_, 0);
lean_inc(v_a_3416_);
lean_dec_ref_known(v_l_3413_, 1);
v___x_3417_ = l_Lean_Level_PP_toResult(v_a_3416_, v_a_3414_);
v___x_3418_ = l_Lean_Level_PP_Result_succ(v___x_3417_);
return v___x_3418_;
}
case 2:
{
lean_object* v_a_3419_; lean_object* v_a_3420_; lean_object* v___x_3421_; lean_object* v___x_3422_; lean_object* v___x_3423_; 
v_a_3419_ = lean_ctor_get(v_l_3413_, 0);
lean_inc(v_a_3419_);
v_a_3420_ = lean_ctor_get(v_l_3413_, 1);
lean_inc(v_a_3420_);
lean_dec_ref_known(v_l_3413_, 2);
v___x_3421_ = l_Lean_Level_PP_toResult(v_a_3419_, v_a_3414_);
v___x_3422_ = l_Lean_Level_PP_toResult(v_a_3420_, v_a_3414_);
v___x_3423_ = l_Lean_Level_PP_Result_max(v___x_3421_, v___x_3422_);
return v___x_3423_;
}
case 3:
{
lean_object* v_a_3424_; lean_object* v_a_3425_; lean_object* v___x_3426_; lean_object* v___x_3427_; lean_object* v___x_3428_; 
v_a_3424_ = lean_ctor_get(v_l_3413_, 0);
lean_inc(v_a_3424_);
v_a_3425_ = lean_ctor_get(v_l_3413_, 1);
lean_inc(v_a_3425_);
lean_dec_ref_known(v_l_3413_, 2);
v___x_3426_ = l_Lean_Level_PP_toResult(v_a_3424_, v_a_3414_);
v___x_3427_ = l_Lean_Level_PP_toResult(v_a_3425_, v_a_3414_);
v___x_3428_ = l_Lean_Level_PP_Result_imax(v___x_3426_, v___x_3427_);
return v___x_3428_;
}
case 4:
{
lean_object* v_a_3429_; lean_object* v___x_3430_; 
v_a_3429_ = lean_ctor_get(v_l_3413_, 0);
lean_inc(v_a_3429_);
lean_dec_ref_known(v_l_3413_, 1);
v___x_3430_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3430_, 0, v_a_3429_);
return v___x_3430_;
}
case 5:
{
uint8_t v_mvars_3431_; 
v_mvars_3431_ = lean_ctor_get_uint8(v_a_3414_, sizeof(void*)*1);
if (v_mvars_3431_ == 0)
{
lean_object* v___x_3432_; 
lean_dec_ref_known(v_l_3413_, 1);
v___x_3432_ = ((lean_object*)(l_Lean_Level_PP_toResult___closed__3));
return v___x_3432_;
}
else
{
lean_object* v_a_3433_; lean_object* v_lIndex_x3f_3434_; lean_object* v___x_3435_; 
v_a_3433_ = lean_ctor_get(v_l_3413_, 0);
lean_inc_n(v_a_3433_, 2);
lean_dec_ref_known(v_l_3413_, 1);
v_lIndex_x3f_3434_ = lean_ctor_get(v_a_3414_, 0);
lean_inc_ref(v_lIndex_x3f_3434_);
v___x_3435_ = lean_apply_1(v_lIndex_x3f_3434_, v_a_3433_);
if (lean_obj_tag(v___x_3435_) == 1)
{
lean_object* v_val_3436_; lean_object* v___x_3438_; uint8_t v_isShared_3439_; uint8_t v_isSharedCheck_3447_; 
lean_dec(v_a_3433_);
v_val_3436_ = lean_ctor_get(v___x_3435_, 0);
v_isSharedCheck_3447_ = !lean_is_exclusive(v___x_3435_);
if (v_isSharedCheck_3447_ == 0)
{
v___x_3438_ = v___x_3435_;
v_isShared_3439_ = v_isSharedCheck_3447_;
goto v_resetjp_3437_;
}
else
{
lean_inc(v_val_3436_);
lean_dec(v___x_3435_);
v___x_3438_ = lean_box(0);
v_isShared_3439_ = v_isSharedCheck_3447_;
goto v_resetjp_3437_;
}
v_resetjp_3437_:
{
lean_object* v___x_3440_; lean_object* v___x_3441_; lean_object* v___x_3442_; lean_object* v___x_3443_; lean_object* v___x_3445_; 
v___x_3440_ = ((lean_object*)(l_Lean_Level_PP_toResult___closed__5));
v___x_3441_ = lean_unsigned_to_nat(1u);
v___x_3442_ = lean_nat_add(v_val_3436_, v___x_3441_);
lean_dec(v_val_3436_);
v___x_3443_ = l_Lean_Name_num___override(v___x_3440_, v___x_3442_);
if (v_isShared_3439_ == 0)
{
lean_ctor_set_tag(v___x_3438_, 0);
lean_ctor_set(v___x_3438_, 0, v___x_3443_);
v___x_3445_ = v___x_3438_;
goto v_reusejp_3444_;
}
else
{
lean_object* v_reuseFailAlloc_3446_; 
v_reuseFailAlloc_3446_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3446_, 0, v___x_3443_);
v___x_3445_ = v_reuseFailAlloc_3446_;
goto v_reusejp_3444_;
}
v_reusejp_3444_:
{
return v___x_3445_;
}
}
}
else
{
lean_object* v___x_3448_; lean_object* v___x_3449_; lean_object* v___x_3450_; lean_object* v___x_3451_; 
lean_dec(v___x_3435_);
v___x_3448_ = ((lean_object*)(l_Lean_Level_PP_toResult___closed__7));
v___x_3449_ = ((lean_object*)(l_Lean_Level_PP_toResult___closed__9));
v___x_3450_ = l_Lean_Name_replacePrefix(v_a_3433_, v___x_3448_, v___x_3449_);
v___x_3451_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3451_, 0, v___x_3450_);
return v___x_3451_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_toResult___boxed(lean_object* v_l_3452_, lean_object* v_a_3453_){
_start:
{
lean_object* v_res_3454_; 
v_res_3454_ = l_Lean_Level_PP_toResult(v_l_3452_, v_a_3453_);
lean_dec_ref(v_a_3453_);
return v_res_3454_;
}
}
static lean_object* _init_l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__1(void){
_start:
{
lean_object* v___x_3456_; lean_object* v___x_3457_; 
v___x_3456_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__0));
v___x_3457_ = lean_string_length(v___x_3456_);
return v___x_3457_;
}
}
static lean_object* _init_l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__2(void){
_start:
{
lean_object* v___x_3458_; lean_object* v___x_3459_; 
v___x_3458_ = lean_obj_once(&l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__1, &l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__1_once, _init_l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__1);
v___x_3459_ = lean_nat_to_int(v___x_3458_);
return v___x_3459_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse(lean_object* v_x_3464_, uint8_t v_x_3465_){
_start:
{
if (v_x_3465_ == 0)
{
lean_object* v___x_3466_; lean_object* v___x_3467_; lean_object* v___x_3468_; lean_object* v___x_3469_; lean_object* v___x_3470_; lean_object* v___x_3471_; uint8_t v___x_3472_; lean_object* v___x_3473_; 
v___x_3466_ = lean_obj_once(&l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__2, &l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__2_once, _init_l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__2);
v___x_3467_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__3));
v___x_3468_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3468_, 0, v___x_3467_);
lean_ctor_set(v___x_3468_, 1, v_x_3464_);
v___x_3469_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__4));
v___x_3470_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3470_, 0, v___x_3468_);
lean_ctor_set(v___x_3470_, 1, v___x_3469_);
v___x_3471_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3471_, 0, v___x_3466_);
lean_ctor_set(v___x_3471_, 1, v___x_3470_);
v___x_3472_ = 0;
v___x_3473_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3473_, 0, v___x_3471_);
lean_ctor_set_uint8(v___x_3473_, sizeof(void*)*1, v___x_3472_);
return v___x_3473_;
}
else
{
return v_x_3464_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___boxed(lean_object* v_x_3474_, lean_object* v_x_3475_){
_start:
{
uint8_t v_x_57__boxed_3476_; lean_object* v_res_3477_; 
v_x_57__boxed_3476_ = lean_unbox(v_x_3475_);
v_res_3477_ = l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse(v_x_3474_, v_x_57__boxed_3476_);
return v_res_3477_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_format(lean_object* v_x_3487_, uint8_t v_x_3488_){
_start:
{
switch(lean_ptr_tag(v_x_3487_))
{
case 0:
{
lean_object* v_a_3489_; lean_object* v___x_3491_; uint8_t v_isShared_3492_; uint8_t v_isSharedCheck_3498_; 
v_a_3489_ = lean_ctor_get(v_x_3487_, 0);
v_isSharedCheck_3498_ = !lean_is_exclusive(v_x_3487_);
if (v_isSharedCheck_3498_ == 0)
{
v___x_3491_ = v_x_3487_;
v_isShared_3492_ = v_isSharedCheck_3498_;
goto v_resetjp_3490_;
}
else
{
lean_inc(v_a_3489_);
lean_dec(v_x_3487_);
v___x_3491_ = lean_box(0);
v_isShared_3492_ = v_isSharedCheck_3498_;
goto v_resetjp_3490_;
}
v_resetjp_3490_:
{
uint8_t v___x_3493_; lean_object* v___x_3494_; lean_object* v___x_3496_; 
v___x_3493_ = 1;
v___x_3494_ = l_Lean_Name_toString(v_a_3489_, v___x_3493_);
if (v_isShared_3492_ == 0)
{
lean_ctor_set_tag(v___x_3491_, 3);
lean_ctor_set(v___x_3491_, 0, v___x_3494_);
v___x_3496_ = v___x_3491_;
goto v_reusejp_3495_;
}
else
{
lean_object* v_reuseFailAlloc_3497_; 
v_reuseFailAlloc_3497_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3497_, 0, v___x_3494_);
v___x_3496_ = v_reuseFailAlloc_3497_;
goto v_reusejp_3495_;
}
v_reusejp_3495_:
{
return v___x_3496_;
}
}
}
case 1:
{
lean_object* v_a_3499_; lean_object* v___x_3501_; uint8_t v_isShared_3502_; uint8_t v_isSharedCheck_3507_; 
v_a_3499_ = lean_ctor_get(v_x_3487_, 0);
v_isSharedCheck_3507_ = !lean_is_exclusive(v_x_3487_);
if (v_isSharedCheck_3507_ == 0)
{
v___x_3501_ = v_x_3487_;
v_isShared_3502_ = v_isSharedCheck_3507_;
goto v_resetjp_3500_;
}
else
{
lean_inc(v_a_3499_);
lean_dec(v_x_3487_);
v___x_3501_ = lean_box(0);
v_isShared_3502_ = v_isSharedCheck_3507_;
goto v_resetjp_3500_;
}
v_resetjp_3500_:
{
lean_object* v___x_3503_; lean_object* v___x_3505_; 
v___x_3503_ = l_Nat_reprFast(v_a_3499_);
lean_dec(v_a_3499_);
if (v_isShared_3502_ == 0)
{
lean_ctor_set_tag(v___x_3501_, 3);
lean_ctor_set(v___x_3501_, 0, v___x_3503_);
v___x_3505_ = v___x_3501_;
goto v_reusejp_3504_;
}
else
{
lean_object* v_reuseFailAlloc_3506_; 
v_reuseFailAlloc_3506_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3506_, 0, v___x_3503_);
v___x_3505_ = v_reuseFailAlloc_3506_;
goto v_reusejp_3504_;
}
v_reusejp_3504_:
{
return v___x_3505_;
}
}
}
case 2:
{
lean_object* v_a_3508_; lean_object* v_a_3509_; lean_object* v___x_3511_; uint8_t v_isShared_3512_; uint8_t v_isSharedCheck_3528_; 
v_a_3508_ = lean_ctor_get(v_x_3487_, 0);
v_a_3509_ = lean_ctor_get(v_x_3487_, 1);
v_isSharedCheck_3528_ = !lean_is_exclusive(v_x_3487_);
if (v_isSharedCheck_3528_ == 0)
{
v___x_3511_ = v_x_3487_;
v_isShared_3512_ = v_isSharedCheck_3528_;
goto v_resetjp_3510_;
}
else
{
lean_inc(v_a_3509_);
lean_inc(v_a_3508_);
lean_dec(v_x_3487_);
v___x_3511_ = lean_box(0);
v_isShared_3512_ = v_isSharedCheck_3528_;
goto v_resetjp_3510_;
}
v_resetjp_3510_:
{
lean_object* v_zero_3513_; uint8_t v_isZero_3514_; 
v_zero_3513_ = lean_unsigned_to_nat(0u);
v_isZero_3514_ = lean_nat_dec_eq(v_a_3509_, v_zero_3513_);
if (v_isZero_3514_ == 1)
{
lean_del_object(v___x_3511_);
lean_dec(v_a_3509_);
v_x_3487_ = v_a_3508_;
goto _start;
}
else
{
lean_object* v_one_3516_; lean_object* v_n_3517_; lean_object* v_f_x27_3518_; lean_object* v___x_3519_; lean_object* v___x_3521_; 
v_one_3516_ = lean_unsigned_to_nat(1u);
v_n_3517_ = lean_nat_sub(v_a_3509_, v_one_3516_);
lean_dec(v_a_3509_);
v_f_x27_3518_ = l_Lean_Level_PP_Result_format(v_a_3508_, v_isZero_3514_);
v___x_3519_ = ((lean_object*)(l_Lean_Level_PP_Result_format___closed__1));
if (v_isShared_3512_ == 0)
{
lean_ctor_set_tag(v___x_3511_, 5);
lean_ctor_set(v___x_3511_, 1, v___x_3519_);
lean_ctor_set(v___x_3511_, 0, v_f_x27_3518_);
v___x_3521_ = v___x_3511_;
goto v_reusejp_3520_;
}
else
{
lean_object* v_reuseFailAlloc_3527_; 
v_reuseFailAlloc_3527_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3527_, 0, v_f_x27_3518_);
lean_ctor_set(v_reuseFailAlloc_3527_, 1, v___x_3519_);
v___x_3521_ = v_reuseFailAlloc_3527_;
goto v_reusejp_3520_;
}
v_reusejp_3520_:
{
lean_object* v___x_3522_; lean_object* v___x_3523_; lean_object* v___x_3524_; lean_object* v___x_3525_; lean_object* v___x_3526_; 
v___x_3522_ = lean_nat_add(v_n_3517_, v_one_3516_);
lean_dec(v_n_3517_);
v___x_3523_ = l_Nat_reprFast(v___x_3522_);
lean_dec(v___x_3522_);
v___x_3524_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3524_, 0, v___x_3523_);
v___x_3525_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3525_, 0, v___x_3521_);
lean_ctor_set(v___x_3525_, 1, v___x_3524_);
v___x_3526_ = l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse(v___x_3525_, v_x_3488_);
return v___x_3526_;
}
}
}
}
case 3:
{
lean_object* v_a_3529_; lean_object* v___x_3530_; lean_object* v___x_3531_; lean_object* v___x_3532_; uint8_t v___x_3533_; lean_object* v___x_3534_; lean_object* v___x_3535_; 
v_a_3529_ = lean_ctor_get(v_x_3487_, 0);
lean_inc(v_a_3529_);
lean_dec_ref_known(v_x_3487_, 1);
v___x_3530_ = ((lean_object*)(l_Lean_Level_PP_Result_format___closed__3));
v___x_3531_ = l___private_Lean_Level_0__Lean_Level_PP_Result_formatLst(v_a_3529_);
v___x_3532_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3532_, 0, v___x_3530_);
lean_ctor_set(v___x_3532_, 1, v___x_3531_);
v___x_3533_ = 0;
v___x_3534_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3534_, 0, v___x_3532_);
lean_ctor_set_uint8(v___x_3534_, sizeof(void*)*1, v___x_3533_);
v___x_3535_ = l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse(v___x_3534_, v_x_3488_);
return v___x_3535_;
}
case 4:
{
lean_object* v_a_3536_; lean_object* v___x_3537_; lean_object* v___x_3538_; lean_object* v___x_3539_; uint8_t v___x_3540_; lean_object* v___x_3541_; lean_object* v___x_3542_; 
v_a_3536_ = lean_ctor_get(v_x_3487_, 0);
lean_inc(v_a_3536_);
lean_dec_ref_known(v_x_3487_, 1);
v___x_3537_ = ((lean_object*)(l_Lean_Level_PP_Result_format___closed__5));
v___x_3538_ = l___private_Lean_Level_0__Lean_Level_PP_Result_formatLst(v_a_3536_);
v___x_3539_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3539_, 0, v___x_3537_);
lean_ctor_set(v___x_3539_, 1, v___x_3538_);
v___x_3540_ = 0;
v___x_3541_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3541_, 0, v___x_3539_);
lean_ctor_set_uint8(v___x_3541_, sizeof(void*)*1, v___x_3540_);
v___x_3542_ = l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse(v___x_3541_, v_x_3488_);
return v___x_3542_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_PP_Result_formatLst(lean_object* v_x_3543_){
_start:
{
if (!lean_is_scalar(v_x_3543_))
{
lean_object* v_head_3545_; lean_object* v_tail_3546_; lean_object* v___x_3548_; uint8_t v_isShared_3549_; uint8_t v_isSharedCheck_3558_; 
v_head_3545_ = lean_ctor_get(v_x_3543_, 0);
v_tail_3546_ = lean_ctor_get(v_x_3543_, 1);
v_isSharedCheck_3558_ = !lean_is_exclusive(v_x_3543_);
if (v_isSharedCheck_3558_ == 0)
{
v___x_3548_ = v_x_3543_;
v_isShared_3549_ = v_isSharedCheck_3558_;
goto v_resetjp_3547_;
}
else
{
lean_inc(v_tail_3546_);
lean_inc(v_head_3545_);
lean_dec(v_x_3543_);
v___x_3548_ = lean_box(0);
v_isShared_3549_ = v_isSharedCheck_3558_;
goto v_resetjp_3547_;
}
v_resetjp_3547_:
{
lean_object* v___x_3550_; uint8_t v___x_3551_; lean_object* v___x_3552_; lean_object* v___x_3554_; 
v___x_3550_ = lean_box(1);
v___x_3551_ = 0;
v___x_3552_ = l_Lean_Level_PP_Result_format(v_head_3545_, v___x_3551_);
if (v_isShared_3549_ == 0)
{
lean_ctor_set_tag(v___x_3548_, 5);
lean_ctor_set(v___x_3548_, 1, v___x_3552_);
lean_ctor_set(v___x_3548_, 0, v___x_3550_);
v___x_3554_ = v___x_3548_;
goto v_reusejp_3553_;
}
else
{
lean_object* v_reuseFailAlloc_3557_; 
v_reuseFailAlloc_3557_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3557_, 0, v___x_3550_);
lean_ctor_set(v_reuseFailAlloc_3557_, 1, v___x_3552_);
v___x_3554_ = v_reuseFailAlloc_3557_;
goto v_reusejp_3553_;
}
v_reusejp_3553_:
{
lean_object* v___x_3555_; lean_object* v___x_3556_; 
v___x_3555_ = l___private_Lean_Level_0__Lean_Level_PP_Result_formatLst(v_tail_3546_);
v___x_3556_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3556_, 0, v___x_3554_);
lean_ctor_set(v___x_3556_, 1, v___x_3555_);
return v___x_3556_;
}
}
}
else
{
lean_object* v___x_3544_; 
v___x_3544_ = lean_box(0);
return v___x_3544_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_format___boxed(lean_object* v_x_3559_, lean_object* v_x_3560_){
_start:
{
uint8_t v_x_270__boxed_3561_; lean_object* v_res_3562_; 
v_x_270__boxed_3561_ = lean_unbox(v_x_3560_);
v_res_3562_ = l_Lean_Level_PP_Result_format(v_x_3559_, v_x_270__boxed_3561_);
return v_res_3562_;
}
}
static lean_object* _init_l_Lean_Level_PP_Result_quote___closed__0(void){
_start:
{
uint8_t v___x_3563_; lean_object* v___x_3564_; lean_object* v___x_3565_; 
v___x_3563_ = 0;
v___x_3564_ = lean_box(0);
v___x_3565_ = l_Lean_SourceInfo_fromRef(v___x_3564_, v___x_3563_);
return v___x_3565_;
}
}
static lean_object* _init_l_Lean_Level_PP_Result_quote___closed__6(void){
_start:
{
lean_object* v___x_3575_; lean_object* v___x_3576_; lean_object* v___x_3577_; 
v___x_3575_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__0));
v___x_3576_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__0, &l_Lean_Level_PP_Result_quote___closed__0_once, _init_l_Lean_Level_PP_Result_quote___closed__0);
v___x_3577_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3577_, 0, v___x_3576_);
lean_ctor_set(v___x_3577_, 1, v___x_3575_);
return v___x_3577_;
}
}
static lean_object* _init_l_Lean_Level_PP_Result_quote___closed__7(void){
_start:
{
lean_object* v___x_3578_; lean_object* v___x_3579_; lean_object* v___x_3580_; 
v___x_3578_ = ((lean_object*)(l_Lean_instReprData___lam__0___closed__2));
v___x_3579_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__0, &l_Lean_Level_PP_Result_quote___closed__0_once, _init_l_Lean_Level_PP_Result_quote___closed__0);
v___x_3580_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3580_, 0, v___x_3579_);
lean_ctor_set(v___x_3580_, 1, v___x_3578_);
return v___x_3580_;
}
}
static lean_object* _init_l_Lean_Level_PP_Result_quote___closed__12(void){
_start:
{
lean_object* v___x_3593_; lean_object* v___x_3594_; lean_object* v___x_3595_; 
v___x_3593_ = ((lean_object*)(l_Lean_Level_PP_Result_format___closed__2));
v___x_3594_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__0, &l_Lean_Level_PP_Result_quote___closed__0_once, _init_l_Lean_Level_PP_Result_quote___closed__0);
v___x_3595_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3595_, 0, v___x_3594_);
lean_ctor_set(v___x_3595_, 1, v___x_3593_);
return v___x_3595_;
}
}
static lean_object* _init_l_Lean_Level_PP_Result_quote___closed__15(void){
_start:
{
lean_object* v___x_3599_; 
v___x_3599_ = l_Array_mkArray0___redArg();
return v___x_3599_;
}
}
static lean_object* _init_l_Lean_Level_PP_Result_quote___closed__17(void){
_start:
{
lean_object* v___x_3605_; lean_object* v___x_3606_; lean_object* v___x_3607_; 
v___x_3605_ = ((lean_object*)(l_Lean_Level_PP_Result_format___closed__4));
v___x_3606_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__0, &l_Lean_Level_PP_Result_quote___closed__0_once, _init_l_Lean_Level_PP_Result_quote___closed__0);
v___x_3607_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3607_, 0, v___x_3606_);
lean_ctor_set(v___x_3607_, 1, v___x_3605_);
return v___x_3607_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_quote(lean_object* v_r_3608_, lean_object* v_prec_3609_){
_start:
{
lean_object* v_s_3611_; 
switch(lean_ptr_tag(v_r_3608_))
{
case 0:
{
lean_object* v_a_3619_; lean_object* v___x_3620_; 
v_a_3619_ = lean_ctor_get(v_r_3608_, 0);
lean_inc(v_a_3619_);
lean_dec_ref_known(v_r_3608_, 1);
v___x_3620_ = l_Lean_mkIdent(v_a_3619_);
return v___x_3620_;
}
case 1:
{
lean_object* v_a_3621_; lean_object* v___x_3622_; lean_object* v___x_3623_; lean_object* v___x_3624_; 
v_a_3621_ = lean_ctor_get(v_r_3608_, 0);
lean_inc(v_a_3621_);
lean_dec_ref_known(v_r_3608_, 1);
v___x_3622_ = l_Nat_reprFast(v_a_3621_);
lean_dec(v_a_3621_);
v___x_3623_ = lean_box(2);
v___x_3624_ = l_Lean_Syntax_mkNumLit(v___x_3622_, v___x_3623_);
return v___x_3624_;
}
case 2:
{
lean_object* v_a_3625_; lean_object* v_a_3626_; lean_object* v___x_3628_; uint8_t v_isShared_3629_; uint8_t v_isSharedCheck_3649_; 
v_a_3625_ = lean_ctor_get(v_r_3608_, 0);
v_a_3626_ = lean_ctor_get(v_r_3608_, 1);
v_isSharedCheck_3649_ = !lean_is_exclusive(v_r_3608_);
if (v_isSharedCheck_3649_ == 0)
{
v___x_3628_ = v_r_3608_;
v_isShared_3629_ = v_isSharedCheck_3649_;
goto v_resetjp_3627_;
}
else
{
lean_inc(v_a_3626_);
lean_inc(v_a_3625_);
lean_dec(v_r_3608_);
v___x_3628_ = lean_box(0);
v_isShared_3629_ = v_isSharedCheck_3649_;
goto v_resetjp_3627_;
}
v_resetjp_3627_:
{
lean_object* v_zero_3630_; uint8_t v_isZero_3631_; 
v_zero_3630_ = lean_unsigned_to_nat(0u);
v_isZero_3631_ = lean_nat_dec_eq(v_a_3626_, v_zero_3630_);
if (v_isZero_3631_ == 1)
{
lean_del_object(v___x_3628_);
lean_dec(v_a_3626_);
v_r_3608_ = v_a_3625_;
goto _start;
}
else
{
lean_object* v_one_3633_; lean_object* v_n_3634_; lean_object* v___x_3635_; lean_object* v___x_3636_; lean_object* v___x_3637_; lean_object* v___x_3638_; lean_object* v___x_3639_; lean_object* v___x_3640_; lean_object* v___x_3642_; 
v_one_3633_ = lean_unsigned_to_nat(1u);
v_n_3634_ = lean_nat_sub(v_a_3626_, v_one_3633_);
lean_dec(v_a_3626_);
v___x_3635_ = lean_box(0);
v___x_3636_ = l_Lean_SourceInfo_fromRef(v___x_3635_, v_isZero_3631_);
v___x_3637_ = ((lean_object*)(l_Lean_Level_PP_Result_quote___closed__9));
v___x_3638_ = lean_unsigned_to_nat(65u);
v___x_3639_ = l_Lean_Level_PP_Result_quote(v_a_3625_, v___x_3638_);
v___x_3640_ = ((lean_object*)(l_Lean_Level_PP_Result_quote___closed__10));
lean_inc(v___x_3636_);
if (v_isShared_3629_ == 0)
{
lean_ctor_set(v___x_3628_, 1, v___x_3640_);
lean_ctor_set(v___x_3628_, 0, v___x_3636_);
v___x_3642_ = v___x_3628_;
goto v_reusejp_3641_;
}
else
{
lean_object* v_reuseFailAlloc_3648_; 
v_reuseFailAlloc_3648_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3648_, 0, v___x_3636_);
lean_ctor_set(v_reuseFailAlloc_3648_, 1, v___x_3640_);
v___x_3642_ = v_reuseFailAlloc_3648_;
goto v_reusejp_3641_;
}
v_reusejp_3641_:
{
lean_object* v___x_3643_; lean_object* v___x_3644_; lean_object* v___x_3645_; lean_object* v___x_3646_; lean_object* v___x_3647_; 
v___x_3643_ = lean_nat_add(v_n_3634_, v_one_3633_);
lean_dec(v_n_3634_);
v___x_3644_ = l_Nat_reprFast(v___x_3643_);
lean_dec(v___x_3643_);
v___x_3645_ = lean_box(2);
v___x_3646_ = l_Lean_Syntax_mkNumLit(v___x_3644_, v___x_3645_);
v___x_3647_ = l_Lean_Syntax_node3(v___x_3636_, v___x_3637_, v___x_3639_, v___x_3642_, v___x_3646_);
v_s_3611_ = v___x_3647_;
goto v___jp_3610_;
}
}
}
}
case 3:
{
lean_object* v_a_3650_; lean_object* v___x_3651_; lean_object* v___x_3652_; lean_object* v___x_3653_; lean_object* v___x_3654_; lean_object* v___x_3655_; lean_object* v___x_3656_; size_t v_sz_3657_; size_t v___x_3658_; lean_object* v___x_3659_; lean_object* v___x_3660_; lean_object* v___x_3661_; lean_object* v___x_3662_; 
v_a_3650_ = lean_ctor_get(v_r_3608_, 0);
lean_inc(v_a_3650_);
lean_dec_ref_known(v_r_3608_, 1);
v___x_3651_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__0, &l_Lean_Level_PP_Result_quote___closed__0_once, _init_l_Lean_Level_PP_Result_quote___closed__0);
v___x_3652_ = ((lean_object*)(l_Lean_Level_PP_Result_quote___closed__11));
v___x_3653_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__12, &l_Lean_Level_PP_Result_quote___closed__12_once, _init_l_Lean_Level_PP_Result_quote___closed__12);
v___x_3654_ = ((lean_object*)(l_Lean_Level_PP_Result_quote___closed__14));
v___x_3655_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__15, &l_Lean_Level_PP_Result_quote___closed__15_once, _init_l_Lean_Level_PP_Result_quote___closed__15);
v___x_3656_ = lean_array_mk(v_a_3650_);
v_sz_3657_ = lean_array_size(v___x_3656_);
v___x_3658_ = ((size_t)0ULL);
v___x_3659_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Level_PP_Result_quote_spec__0(v_sz_3657_, v___x_3658_, v___x_3656_);
v___x_3660_ = l_Array_append___redArg(v___x_3655_, v___x_3659_);
lean_dec_ref(v___x_3659_);
v___x_3661_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3661_, 0, v___x_3651_);
lean_ctor_set(v___x_3661_, 1, v___x_3654_);
lean_ctor_set(v___x_3661_, 2, v___x_3660_);
v___x_3662_ = l_Lean_Syntax_node2(v___x_3651_, v___x_3652_, v___x_3653_, v___x_3661_);
v_s_3611_ = v___x_3662_;
goto v___jp_3610_;
}
case 4:
{
lean_object* v_a_3663_; lean_object* v___x_3664_; lean_object* v___x_3665_; lean_object* v___x_3666_; lean_object* v___x_3667_; lean_object* v___x_3668_; lean_object* v___x_3669_; size_t v_sz_3670_; size_t v___x_3671_; lean_object* v___x_3672_; lean_object* v___x_3673_; lean_object* v___x_3674_; lean_object* v___x_3675_; 
v_a_3663_ = lean_ctor_get(v_r_3608_, 0);
lean_inc(v_a_3663_);
lean_dec_ref_known(v_r_3608_, 1);
v___x_3664_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__0, &l_Lean_Level_PP_Result_quote___closed__0_once, _init_l_Lean_Level_PP_Result_quote___closed__0);
v___x_3665_ = ((lean_object*)(l_Lean_Level_PP_Result_quote___closed__16));
v___x_3666_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__17, &l_Lean_Level_PP_Result_quote___closed__17_once, _init_l_Lean_Level_PP_Result_quote___closed__17);
v___x_3667_ = ((lean_object*)(l_Lean_Level_PP_Result_quote___closed__14));
v___x_3668_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__15, &l_Lean_Level_PP_Result_quote___closed__15_once, _init_l_Lean_Level_PP_Result_quote___closed__15);
v___x_3669_ = lean_array_mk(v_a_3663_);
v_sz_3670_ = lean_array_size(v___x_3669_);
v___x_3671_ = ((size_t)0ULL);
v___x_3672_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Level_PP_Result_quote_spec__0(v_sz_3670_, v___x_3671_, v___x_3669_);
v___x_3673_ = l_Array_append___redArg(v___x_3668_, v___x_3672_);
lean_dec_ref(v___x_3672_);
v___x_3674_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3674_, 0, v___x_3664_);
lean_ctor_set(v___x_3674_, 1, v___x_3667_);
lean_ctor_set(v___x_3674_, 2, v___x_3673_);
v___x_3675_ = l_Lean_Syntax_node2(v___x_3664_, v___x_3665_, v___x_3666_, v___x_3674_);
v_s_3611_ = v___x_3675_;
goto v___jp_3610_;
}
default: LEAN_UNREACHABLE();
}
v___jp_3610_:
{
lean_object* v___x_3612_; uint8_t v___x_3613_; 
v___x_3612_ = lean_unsigned_to_nat(0u);
v___x_3613_ = lean_nat_dec_lt(v___x_3612_, v_prec_3609_);
if (v___x_3613_ == 0)
{
return v_s_3611_;
}
else
{
lean_object* v___x_3614_; lean_object* v___x_3615_; lean_object* v___x_3616_; lean_object* v___x_3617_; lean_object* v___x_3618_; 
v___x_3614_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__0, &l_Lean_Level_PP_Result_quote___closed__0_once, _init_l_Lean_Level_PP_Result_quote___closed__0);
v___x_3615_ = ((lean_object*)(l_Lean_Level_PP_Result_quote___closed__5));
v___x_3616_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__6, &l_Lean_Level_PP_Result_quote___closed__6_once, _init_l_Lean_Level_PP_Result_quote___closed__6);
v___x_3617_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__7, &l_Lean_Level_PP_Result_quote___closed__7_once, _init_l_Lean_Level_PP_Result_quote___closed__7);
v___x_3618_ = l_Lean_Syntax_node3(v___x_3614_, v___x_3615_, v___x_3616_, v_s_3611_, v___x_3617_);
return v___x_3618_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Level_PP_Result_quote_spec__0(size_t v_sz_3676_, size_t v_i_3677_, lean_object* v_bs_3678_){
_start:
{
uint8_t v___x_3679_; 
v___x_3679_ = lean_usize_dec_lt(v_i_3677_, v_sz_3676_);
if (v___x_3679_ == 0)
{
return v_bs_3678_;
}
else
{
lean_object* v_v_3680_; lean_object* v___x_3681_; lean_object* v_bs_x27_3682_; lean_object* v___x_3683_; lean_object* v___x_3684_; size_t v___x_3685_; size_t v___x_3686_; lean_object* v___x_3687_; 
v_v_3680_ = lean_array_uget(v_bs_3678_, v_i_3677_);
v___x_3681_ = lean_unsigned_to_nat(0u);
v_bs_x27_3682_ = lean_array_uset(v_bs_3678_, v_i_3677_, v___x_3681_);
v___x_3683_ = lean_unsigned_to_nat(1024u);
v___x_3684_ = l_Lean_Level_PP_Result_quote(v_v_3680_, v___x_3683_);
v___x_3685_ = ((size_t)1ULL);
v___x_3686_ = lean_usize_add(v_i_3677_, v___x_3685_);
v___x_3687_ = lean_array_uset(v_bs_x27_3682_, v_i_3677_, v___x_3684_);
v_i_3677_ = v___x_3686_;
v_bs_3678_ = v___x_3687_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Level_PP_Result_quote_spec__0___boxed(lean_object* v_sz_3689_, lean_object* v_i_3690_, lean_object* v_bs_3691_){
_start:
{
size_t v_sz_boxed_3692_; size_t v_i_boxed_3693_; lean_object* v_res_3694_; 
v_sz_boxed_3692_ = lean_unbox_usize(v_sz_3689_);
lean_dec(v_sz_3689_);
v_i_boxed_3693_ = lean_unbox_usize(v_i_3690_);
lean_dec(v_i_3690_);
v_res_3694_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Level_PP_Result_quote_spec__0(v_sz_boxed_3692_, v_i_boxed_3693_, v_bs_3691_);
return v_res_3694_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_quote___boxed(lean_object* v_r_3695_, lean_object* v_prec_3696_){
_start:
{
lean_object* v_res_3697_; 
v_res_3697_ = l_Lean_Level_PP_Result_quote(v_r_3695_, v_prec_3696_);
lean_dec(v_prec_3696_);
return v_res_3697_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_format(lean_object* v_u_3698_, uint8_t v_mvars_3699_, lean_object* v_lIndex_x3f_3700_){
_start:
{
lean_object* v___x_3701_; lean_object* v___x_3702_; uint8_t v___x_3703_; lean_object* v___x_3704_; 
v___x_3701_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3701_, 0, v_lIndex_x3f_3700_);
lean_ctor_set_uint8(v___x_3701_, sizeof(void*)*1, v_mvars_3699_);
v___x_3702_ = l_Lean_Level_PP_toResult(v_u_3698_, v___x_3701_);
lean_dec_ref_known(v___x_3701_, 1);
v___x_3703_ = 1;
v___x_3704_ = l_Lean_Level_PP_Result_format(v___x_3702_, v___x_3703_);
return v___x_3704_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_format___boxed(lean_object* v_u_3705_, lean_object* v_mvars_3706_, lean_object* v_lIndex_x3f_3707_){
_start:
{
uint8_t v_mvars_boxed_3708_; lean_object* v_res_3709_; 
v_mvars_boxed_3708_ = lean_unbox(v_mvars_3706_);
v_res_3709_ = l_Lean_Level_format(v_u_3705_, v_mvars_boxed_3708_, v_lIndex_x3f_3707_);
return v_res_3709_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_instToFormat___lam__0(lean_object* v_x_3710_){
_start:
{
lean_object* v___x_3711_; 
v___x_3711_ = lean_box(0);
return v___x_3711_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_instToFormat___lam__0___boxed(lean_object* v_x_3712_){
_start:
{
lean_object* v_res_3713_; 
v_res_3713_ = l_Lean_Level_instToFormat___lam__0(v_x_3712_);
lean_dec(v_x_3712_);
return v_res_3713_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_instToFormat___lam__1(lean_object* v___f_3714_, lean_object* v_u_3715_){
_start:
{
uint8_t v___x_3716_; lean_object* v___x_3717_; 
v___x_3716_ = 1;
v___x_3717_ = l_Lean_Level_format(v_u_3715_, v___x_3716_, v___f_3714_);
return v___x_3717_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_instToString___lam__1(lean_object* v___f_3722_, lean_object* v_u_3723_){
_start:
{
uint8_t v___x_3724_; lean_object* v___x_3725_; lean_object* v___x_3726_; lean_object* v___x_3727_; lean_object* v___x_3728_; 
v___x_3724_ = 1;
v___x_3725_ = l_Lean_Level_format(v_u_3723_, v___x_3724_, v___f_3722_);
v___x_3726_ = l_Std_Format_defWidth;
v___x_3727_ = lean_unsigned_to_nat(0u);
v___x_3728_ = l_Std_Format_pretty(v___x_3725_, v___x_3726_, v___x_3727_, v___x_3727_);
return v___x_3728_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_quote(lean_object* v_u_3732_, lean_object* v_prec_3733_, uint8_t v_mvars_3734_, lean_object* v_lIndex_x3f_3735_){
_start:
{
lean_object* v___x_3736_; lean_object* v___x_3737_; lean_object* v___x_3738_; 
v___x_3736_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3736_, 0, v_lIndex_x3f_3735_);
lean_ctor_set_uint8(v___x_3736_, sizeof(void*)*1, v_mvars_3734_);
v___x_3737_ = l_Lean_Level_PP_toResult(v_u_3732_, v___x_3736_);
lean_dec_ref_known(v___x_3736_, 1);
v___x_3738_ = l_Lean_Level_PP_Result_quote(v___x_3737_, v_prec_3733_);
return v___x_3738_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_quote___boxed(lean_object* v_u_3739_, lean_object* v_prec_3740_, lean_object* v_mvars_3741_, lean_object* v_lIndex_x3f_3742_){
_start:
{
uint8_t v_mvars_boxed_3743_; lean_object* v_res_3744_; 
v_mvars_boxed_3743_ = lean_unbox(v_mvars_3741_);
v_res_3744_ = l_Lean_Level_quote(v_u_3739_, v_prec_3740_, v_mvars_boxed_3743_, v_lIndex_x3f_3742_);
lean_dec(v_prec_3740_);
return v_res_3744_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_instQuoteMkStr1___lam__1(lean_object* v___f_3745_, lean_object* v_u_3746_){
_start:
{
lean_object* v___x_3747_; uint8_t v___x_3748_; lean_object* v___x_3749_; 
v___x_3747_ = lean_unsigned_to_nat(0u);
v___x_3748_ = 1;
v___x_3749_ = l_Lean_Level_quote(v_u_3746_, v___x_3747_, v___x_3748_, v___f_3745_);
return v___x_3749_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0(lean_object* v_u_3753_, lean_object* v_v_3754_){
_start:
{
uint8_t v___y_3756_; uint8_t v___x_3761_; 
v___x_3761_ = l_Lean_Level_isExplicit(v_v_3754_);
if (v___x_3761_ == 0)
{
v___y_3756_ = v___x_3761_;
goto v___jp_3755_;
}
else
{
lean_object* v___x_3762_; lean_object* v___x_3763_; uint8_t v___x_3764_; 
v___x_3762_ = l_Lean_Level_getOffset(v_v_3754_);
v___x_3763_ = l_Lean_Level_getOffset(v_u_3753_);
v___x_3764_ = lean_nat_dec_le(v___x_3762_, v___x_3763_);
lean_dec(v___x_3763_);
lean_dec(v___x_3762_);
if (v___x_3764_ == 0)
{
v___y_3756_ = v___x_3764_;
goto v___jp_3755_;
}
else
{
return v___x_3761_;
}
}
v___jp_3755_:
{
if (lean_obj_tag(v_u_3753_) == 2)
{
lean_object* v_a_3757_; lean_object* v_a_3758_; uint8_t v___x_3759_; 
v_a_3757_ = lean_ctor_get(v_u_3753_, 0);
v_a_3758_ = lean_ctor_get(v_u_3753_, 1);
v___x_3759_ = lean_level_eq(v_v_3754_, v_a_3757_);
if (v___x_3759_ == 0)
{
uint8_t v___x_3760_; 
v___x_3760_ = lean_level_eq(v_v_3754_, v_a_3758_);
return v___x_3760_;
}
else
{
return v___x_3759_;
}
}
else
{
return v___y_3756_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0___boxed(lean_object* v_u_3765_, lean_object* v_v_3766_){
_start:
{
uint8_t v_res_3767_; lean_object* v_r_3768_; 
v_res_3767_ = l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0(v_u_3765_, v_v_3766_);
lean_dec(v_v_3766_);
lean_dec(v_u_3765_);
v_r_3768_ = lean_box(v_res_3767_);
return v_r_3768_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_mkLevelMaxCore(lean_object* v_u_3769_, lean_object* v_v_3770_, lean_object* v_elseK_3771_){
_start:
{
uint8_t v___x_3772_; 
v___x_3772_ = lean_level_eq(v_u_3769_, v_v_3770_);
if (v___x_3772_ == 0)
{
uint8_t v___x_3773_; 
v___x_3773_ = l_Lean_Level_isZero(v_u_3769_);
if (v___x_3773_ == 0)
{
uint8_t v___x_3774_; 
v___x_3774_ = l_Lean_Level_isZero(v_v_3770_);
if (v___x_3774_ == 0)
{
uint8_t v___x_3775_; 
v___x_3775_ = l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0(v_u_3769_, v_v_3770_);
if (v___x_3775_ == 0)
{
uint8_t v___x_3776_; 
v___x_3776_ = l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0(v_v_3770_, v_u_3769_);
if (v___x_3776_ == 0)
{
lean_object* v___x_3777_; lean_object* v___x_3778_; uint8_t v___x_3779_; 
v___x_3777_ = l_Lean_Level_getLevelOffset(v_u_3769_);
v___x_3778_ = l_Lean_Level_getLevelOffset(v_v_3770_);
v___x_3779_ = lean_level_eq(v___x_3777_, v___x_3778_);
lean_dec(v___x_3778_);
lean_dec(v___x_3777_);
if (v___x_3779_ == 0)
{
lean_object* v___x_3780_; lean_object* v___x_3781_; 
v___x_3780_ = lean_box(0);
v___x_3781_ = lean_apply_1(v_elseK_3771_, v___x_3780_);
return v___x_3781_;
}
else
{
lean_object* v___x_3782_; lean_object* v___x_3783_; uint8_t v___x_3784_; 
lean_dec_ref(v_elseK_3771_);
v___x_3782_ = l_Lean_Level_getOffset(v_v_3770_);
v___x_3783_ = l_Lean_Level_getOffset(v_u_3769_);
v___x_3784_ = lean_nat_dec_le(v___x_3782_, v___x_3783_);
lean_dec(v___x_3783_);
lean_dec(v___x_3782_);
if (v___x_3784_ == 0)
{
lean_inc(v_v_3770_);
return v_v_3770_;
}
else
{
lean_inc(v_u_3769_);
return v_u_3769_;
}
}
}
else
{
lean_dec_ref(v_elseK_3771_);
lean_inc(v_v_3770_);
return v_v_3770_;
}
}
else
{
lean_dec_ref(v_elseK_3771_);
lean_inc(v_u_3769_);
return v_u_3769_;
}
}
else
{
lean_dec_ref(v_elseK_3771_);
lean_inc(v_u_3769_);
return v_u_3769_;
}
}
else
{
lean_dec_ref(v_elseK_3771_);
lean_inc(v_v_3770_);
return v_v_3770_;
}
}
else
{
lean_dec_ref(v_elseK_3771_);
lean_inc(v_u_3769_);
return v_u_3769_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_mkLevelMaxCore___boxed(lean_object* v_u_3785_, lean_object* v_v_3786_, lean_object* v_elseK_3787_){
_start:
{
lean_object* v_res_3788_; 
v_res_3788_ = l___private_Lean_Level_0__Lean_mkLevelMaxCore(v_u_3785_, v_v_3786_, v_elseK_3787_);
lean_dec(v_v_3786_);
lean_dec(v_u_3785_);
return v_res_3788_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLevelMax_x27(lean_object* v_u_3789_, lean_object* v_v_3790_){
_start:
{
uint8_t v___x_3791_; 
v___x_3791_ = lean_level_eq(v_u_3789_, v_v_3790_);
if (v___x_3791_ == 0)
{
uint8_t v___x_3792_; 
v___x_3792_ = l_Lean_Level_isZero(v_u_3789_);
if (v___x_3792_ == 0)
{
uint8_t v___x_3793_; 
v___x_3793_ = l_Lean_Level_isZero(v_v_3790_);
if (v___x_3793_ == 0)
{
uint8_t v___x_3794_; 
v___x_3794_ = l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0(v_u_3789_, v_v_3790_);
if (v___x_3794_ == 0)
{
uint8_t v___x_3795_; 
v___x_3795_ = l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0(v_v_3790_, v_u_3789_);
if (v___x_3795_ == 0)
{
lean_object* v___x_3796_; lean_object* v___x_3797_; uint8_t v___x_3798_; 
v___x_3796_ = l_Lean_Level_getLevelOffset(v_u_3789_);
v___x_3797_ = l_Lean_Level_getLevelOffset(v_v_3790_);
v___x_3798_ = lean_level_eq(v___x_3796_, v___x_3797_);
lean_dec(v___x_3797_);
lean_dec(v___x_3796_);
if (v___x_3798_ == 0)
{
lean_object* v___x_3799_; 
v___x_3799_ = l_Lean_Level_max___override(v_u_3789_, v_v_3790_);
return v___x_3799_;
}
else
{
lean_object* v___x_3800_; lean_object* v___x_3801_; uint8_t v___x_3802_; 
v___x_3800_ = l_Lean_Level_getOffset(v_v_3790_);
v___x_3801_ = l_Lean_Level_getOffset(v_u_3789_);
v___x_3802_ = lean_nat_dec_le(v___x_3800_, v___x_3801_);
lean_dec(v___x_3801_);
lean_dec(v___x_3800_);
if (v___x_3802_ == 0)
{
lean_dec(v_u_3789_);
return v_v_3790_;
}
else
{
lean_dec(v_v_3790_);
return v_u_3789_;
}
}
}
else
{
lean_dec(v_u_3789_);
return v_v_3790_;
}
}
else
{
lean_dec(v_v_3790_);
return v_u_3789_;
}
}
else
{
lean_dec(v_v_3790_);
return v_u_3789_;
}
}
else
{
lean_dec(v_u_3789_);
return v_v_3790_;
}
}
else
{
lean_dec(v_v_3790_);
return v_u_3789_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_simpLevelMax_x27(lean_object* v_u_3803_, lean_object* v_v_3804_, lean_object* v_d_3805_){
_start:
{
uint8_t v___x_3806_; 
v___x_3806_ = lean_level_eq(v_u_3803_, v_v_3804_);
if (v___x_3806_ == 0)
{
uint8_t v___x_3807_; 
v___x_3807_ = l_Lean_Level_isZero(v_u_3803_);
if (v___x_3807_ == 0)
{
uint8_t v___x_3808_; 
v___x_3808_ = l_Lean_Level_isZero(v_v_3804_);
if (v___x_3808_ == 0)
{
uint8_t v___x_3809_; 
v___x_3809_ = l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0(v_u_3803_, v_v_3804_);
if (v___x_3809_ == 0)
{
uint8_t v___x_3810_; 
v___x_3810_ = l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0(v_v_3804_, v_u_3803_);
if (v___x_3810_ == 0)
{
lean_object* v___x_3811_; lean_object* v___x_3812_; uint8_t v___x_3813_; 
v___x_3811_ = l_Lean_Level_getLevelOffset(v_u_3803_);
v___x_3812_ = l_Lean_Level_getLevelOffset(v_v_3804_);
v___x_3813_ = lean_level_eq(v___x_3811_, v___x_3812_);
lean_dec(v___x_3812_);
lean_dec(v___x_3811_);
if (v___x_3813_ == 0)
{
lean_inc(v_d_3805_);
return v_d_3805_;
}
else
{
lean_object* v___x_3814_; lean_object* v___x_3815_; uint8_t v___x_3816_; 
v___x_3814_ = l_Lean_Level_getOffset(v_v_3804_);
v___x_3815_ = l_Lean_Level_getOffset(v_u_3803_);
v___x_3816_ = lean_nat_dec_le(v___x_3814_, v___x_3815_);
lean_dec(v___x_3815_);
lean_dec(v___x_3814_);
if (v___x_3816_ == 0)
{
lean_inc(v_v_3804_);
return v_v_3804_;
}
else
{
lean_inc(v_u_3803_);
return v_u_3803_;
}
}
}
else
{
lean_inc(v_v_3804_);
return v_v_3804_;
}
}
else
{
lean_inc(v_u_3803_);
return v_u_3803_;
}
}
else
{
lean_inc(v_u_3803_);
return v_u_3803_;
}
}
else
{
lean_inc(v_v_3804_);
return v_v_3804_;
}
}
else
{
lean_inc(v_u_3803_);
return v_u_3803_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_simpLevelMax_x27___boxed(lean_object* v_u_3817_, lean_object* v_v_3818_, lean_object* v_d_3819_){
_start:
{
lean_object* v_res_3820_; 
v_res_3820_ = l_Lean_simpLevelMax_x27(v_u_3817_, v_v_3818_, v_d_3819_);
lean_dec(v_d_3819_);
lean_dec(v_v_3818_);
lean_dec(v_u_3817_);
return v_res_3820_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_mkLevelIMaxCore(lean_object* v_u_3821_, lean_object* v_v_3822_, lean_object* v_elseK_3823_){
_start:
{
uint8_t v___x_3824_; 
v___x_3824_ = l_Lean_Level_isNeverZero(v_v_3822_);
if (v___x_3824_ == 0)
{
uint8_t v___x_3825_; 
v___x_3825_ = l_Lean_Level_isZero(v_v_3822_);
if (v___x_3825_ == 0)
{
uint8_t v___x_3826_; 
v___x_3826_ = l_Lean_Level_isZero(v_u_3821_);
if (v___x_3826_ == 0)
{
uint8_t v___x_3827_; 
v___x_3827_ = lean_level_eq(v_u_3821_, v_v_3822_);
lean_dec(v_v_3822_);
if (v___x_3827_ == 0)
{
lean_object* v___x_3828_; lean_object* v___x_3829_; 
lean_dec(v_u_3821_);
v___x_3828_ = lean_box(0);
v___x_3829_ = lean_apply_1(v_elseK_3823_, v___x_3828_);
return v___x_3829_;
}
else
{
lean_dec_ref(v_elseK_3823_);
return v_u_3821_;
}
}
else
{
lean_dec_ref(v_elseK_3823_);
lean_dec(v_u_3821_);
return v_v_3822_;
}
}
else
{
lean_dec_ref(v_elseK_3823_);
lean_dec(v_u_3821_);
return v_v_3822_;
}
}
else
{
lean_object* v___x_3830_; 
lean_dec_ref(v_elseK_3823_);
v___x_3830_ = l_Lean_mkLevelMax_x27(v_u_3821_, v_v_3822_);
return v___x_3830_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkLevelIMax_x27(lean_object* v_u_3831_, lean_object* v_v_3832_){
_start:
{
uint8_t v___x_3833_; 
v___x_3833_ = l_Lean_Level_isNeverZero(v_v_3832_);
if (v___x_3833_ == 0)
{
uint8_t v___x_3834_; 
v___x_3834_ = l_Lean_Level_isZero(v_v_3832_);
if (v___x_3834_ == 0)
{
uint8_t v___x_3835_; 
v___x_3835_ = l_Lean_Level_isZero(v_u_3831_);
if (v___x_3835_ == 0)
{
uint8_t v___x_3836_; 
v___x_3836_ = lean_level_eq(v_u_3831_, v_v_3832_);
if (v___x_3836_ == 0)
{
lean_object* v___x_3837_; 
v___x_3837_ = l_Lean_Level_imax___override(v_u_3831_, v_v_3832_);
return v___x_3837_;
}
else
{
lean_dec(v_v_3832_);
return v_u_3831_;
}
}
else
{
lean_dec(v_u_3831_);
return v_v_3832_;
}
}
else
{
lean_dec(v_u_3831_);
return v_v_3832_;
}
}
else
{
lean_object* v___x_3838_; 
v___x_3838_ = l_Lean_mkLevelMax_x27(v_u_3831_, v_v_3832_);
return v___x_3838_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_simpLevelIMax_x27(lean_object* v_u_3839_, lean_object* v_v_3840_, lean_object* v_d_3841_){
_start:
{
uint8_t v___x_3842_; 
v___x_3842_ = l_Lean_Level_isNeverZero(v_v_3840_);
if (v___x_3842_ == 0)
{
uint8_t v___x_3843_; 
v___x_3843_ = l_Lean_Level_isZero(v_v_3840_);
if (v___x_3843_ == 0)
{
uint8_t v___x_3844_; 
v___x_3844_ = l_Lean_Level_isZero(v_u_3839_);
if (v___x_3844_ == 0)
{
uint8_t v___x_3845_; 
v___x_3845_ = lean_level_eq(v_u_3839_, v_v_3840_);
lean_dec(v_v_3840_);
if (v___x_3845_ == 0)
{
lean_dec(v_u_3839_);
lean_inc(v_d_3841_);
return v_d_3841_;
}
else
{
return v_u_3839_;
}
}
else
{
lean_dec(v_u_3839_);
return v_v_3840_;
}
}
else
{
lean_dec(v_u_3839_);
return v_v_3840_;
}
}
else
{
lean_object* v___x_3846_; 
v___x_3846_ = l_Lean_mkLevelMax_x27(v_u_3839_, v_v_3840_);
return v___x_3846_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_simpLevelIMax_x27___boxed(lean_object* v_u_3847_, lean_object* v_v_3848_, lean_object* v_d_3849_){
_start:
{
lean_object* v_res_3850_; 
v_res_3850_ = l_Lean_simpLevelIMax_x27(v_u_3847_, v_v_3848_, v_d_3849_);
lean_dec(v_d_3849_);
return v_res_3850_;
}
}
static lean_object* _init_l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl___closed__2(void){
_start:
{
lean_object* v___x_3853_; lean_object* v___x_3854_; lean_object* v___x_3855_; lean_object* v___x_3856_; lean_object* v___x_3857_; lean_object* v___x_3858_; 
v___x_3853_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl___closed__1));
v___x_3854_ = lean_unsigned_to_nat(14u);
v___x_3855_ = lean_unsigned_to_nat(738u);
v___x_3856_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl___closed__0));
v___x_3857_ = ((lean_object*)(l_Lean_Level_mvarId_x21___closed__0));
v___x_3858_ = l_mkPanicMessageWithDecl(v___x_3857_, v___x_3856_, v___x_3855_, v___x_3854_, v___x_3853_);
return v___x_3858_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl(lean_object* v_lvl_3859_, lean_object* v_newLvl_3860_){
_start:
{
if (lean_obj_tag(v_lvl_3859_) == 1)
{
lean_object* v_a_3861_; size_t v___x_3862_; size_t v___x_3863_; uint8_t v___x_3864_; 
v_a_3861_ = lean_ctor_get(v_lvl_3859_, 0);
v___x_3862_ = lean_ptr_addr(v_a_3861_);
v___x_3863_ = lean_ptr_addr(v_newLvl_3860_);
v___x_3864_ = lean_usize_dec_eq(v___x_3862_, v___x_3863_);
if (v___x_3864_ == 0)
{
lean_object* v___x_3865_; 
v___x_3865_ = l_Lean_Level_succ___override(v_newLvl_3860_);
return v___x_3865_;
}
else
{
lean_dec(v_newLvl_3860_);
lean_inc_ref(v_lvl_3859_);
return v_lvl_3859_;
}
}
else
{
lean_object* v___x_3866_; lean_object* v___x_3867_; lean_object* v___x_3868_; 
lean_dec(v_newLvl_3860_);
v___x_3866_ = lean_box(0);
v___x_3867_ = lean_obj_once(&l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl___closed__2, &l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl___closed__2_once, _init_l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl___closed__2);
v___x_3868_ = l_panic___redArg(v___x_3866_, v___x_3867_);
return v___x_3868_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl___boxed(lean_object* v_lvl_3869_, lean_object* v_newLvl_3870_){
_start:
{
lean_object* v_res_3871_; 
v_res_3871_ = l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl(v_lvl_3869_, v_newLvl_3870_);
lean_dec(v_lvl_3869_);
return v_res_3871_;
}
}
static lean_object* _init_l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl___closed__2(void){
_start:
{
lean_object* v___x_3874_; lean_object* v___x_3875_; lean_object* v___x_3876_; lean_object* v___x_3877_; lean_object* v___x_3878_; lean_object* v___x_3879_; 
v___x_3874_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl___closed__1));
v___x_3875_ = lean_unsigned_to_nat(19u);
v___x_3876_ = lean_unsigned_to_nat(749u);
v___x_3877_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl___closed__0));
v___x_3878_ = ((lean_object*)(l_Lean_Level_mvarId_x21___closed__0));
v___x_3879_ = l_mkPanicMessageWithDecl(v___x_3878_, v___x_3877_, v___x_3876_, v___x_3875_, v___x_3874_);
return v___x_3879_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl(lean_object* v_lvl_3880_, lean_object* v_newLhs_3881_, lean_object* v_newRhs_3882_){
_start:
{
if (lean_obj_tag(v_lvl_3880_) == 2)
{
lean_object* v_a_3883_; lean_object* v_a_3884_; size_t v___x_3885_; size_t v___x_3886_; uint8_t v___x_3887_; 
v_a_3883_ = lean_ctor_get(v_lvl_3880_, 0);
v_a_3884_ = lean_ctor_get(v_lvl_3880_, 1);
v___x_3885_ = lean_ptr_addr(v_a_3883_);
v___x_3886_ = lean_ptr_addr(v_newLhs_3881_);
v___x_3887_ = lean_usize_dec_eq(v___x_3885_, v___x_3886_);
if (v___x_3887_ == 0)
{
lean_object* v___x_3888_; 
v___x_3888_ = l_Lean_mkLevelMax_x27(v_newLhs_3881_, v_newRhs_3882_);
return v___x_3888_;
}
else
{
size_t v___x_3889_; size_t v___x_3890_; uint8_t v___x_3891_; 
v___x_3889_ = lean_ptr_addr(v_a_3884_);
v___x_3890_ = lean_ptr_addr(v_newRhs_3882_);
v___x_3891_ = lean_usize_dec_eq(v___x_3889_, v___x_3890_);
if (v___x_3891_ == 0)
{
lean_object* v___x_3892_; 
v___x_3892_ = l_Lean_mkLevelMax_x27(v_newLhs_3881_, v_newRhs_3882_);
return v___x_3892_;
}
else
{
lean_object* v___x_3893_; 
v___x_3893_ = l_Lean_simpLevelMax_x27(v_newLhs_3881_, v_newRhs_3882_, v_lvl_3880_);
lean_dec(v_newRhs_3882_);
lean_dec(v_newLhs_3881_);
return v___x_3893_;
}
}
}
else
{
lean_object* v___x_3894_; lean_object* v___x_3895_; lean_object* v___x_3896_; 
lean_dec(v_newRhs_3882_);
lean_dec(v_newLhs_3881_);
v___x_3894_ = lean_box(0);
v___x_3895_ = lean_obj_once(&l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl___closed__2, &l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl___closed__2_once, _init_l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl___closed__2);
v___x_3896_ = l_panic___redArg(v___x_3894_, v___x_3895_);
return v___x_3896_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl___boxed(lean_object* v_lvl_3897_, lean_object* v_newLhs_3898_, lean_object* v_newRhs_3899_){
_start:
{
lean_object* v_res_3900_; 
v_res_3900_ = l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl(v_lvl_3897_, v_newLhs_3898_, v_newRhs_3899_);
lean_dec(v_lvl_3897_);
return v_res_3900_;
}
}
static lean_object* _init_l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl___closed__2(void){
_start:
{
lean_object* v___x_3903_; lean_object* v___x_3904_; lean_object* v___x_3905_; lean_object* v___x_3906_; lean_object* v___x_3907_; lean_object* v___x_3908_; 
v___x_3903_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl___closed__1));
v___x_3904_ = lean_unsigned_to_nat(20u);
v___x_3905_ = lean_unsigned_to_nat(760u);
v___x_3906_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl___closed__0));
v___x_3907_ = ((lean_object*)(l_Lean_Level_mvarId_x21___closed__0));
v___x_3908_ = l_mkPanicMessageWithDecl(v___x_3907_, v___x_3906_, v___x_3905_, v___x_3904_, v___x_3903_);
return v___x_3908_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl(lean_object* v_lvl_3909_, lean_object* v_newLhs_3910_, lean_object* v_newRhs_3911_){
_start:
{
if (lean_obj_tag(v_lvl_3909_) == 3)
{
lean_object* v_a_3912_; lean_object* v_a_3913_; size_t v___x_3914_; size_t v___x_3915_; uint8_t v___x_3916_; 
v_a_3912_ = lean_ctor_get(v_lvl_3909_, 0);
v_a_3913_ = lean_ctor_get(v_lvl_3909_, 1);
v___x_3914_ = lean_ptr_addr(v_a_3912_);
v___x_3915_ = lean_ptr_addr(v_newLhs_3910_);
v___x_3916_ = lean_usize_dec_eq(v___x_3914_, v___x_3915_);
if (v___x_3916_ == 0)
{
lean_object* v___x_3917_; 
v___x_3917_ = l_Lean_mkLevelIMax_x27(v_newLhs_3910_, v_newRhs_3911_);
return v___x_3917_;
}
else
{
size_t v___x_3918_; size_t v___x_3919_; uint8_t v___x_3920_; 
v___x_3918_ = lean_ptr_addr(v_a_3913_);
v___x_3919_ = lean_ptr_addr(v_newRhs_3911_);
v___x_3920_ = lean_usize_dec_eq(v___x_3918_, v___x_3919_);
if (v___x_3920_ == 0)
{
lean_object* v___x_3921_; 
v___x_3921_ = l_Lean_mkLevelIMax_x27(v_newLhs_3910_, v_newRhs_3911_);
return v___x_3921_;
}
else
{
lean_object* v___x_3922_; 
v___x_3922_ = l_Lean_simpLevelIMax_x27(v_newLhs_3910_, v_newRhs_3911_, v_lvl_3909_);
return v___x_3922_;
}
}
}
else
{
lean_object* v___x_3923_; lean_object* v___x_3924_; lean_object* v___x_3925_; 
lean_dec(v_newRhs_3911_);
lean_dec(v_newLhs_3910_);
v___x_3923_ = lean_box(0);
v___x_3924_ = lean_obj_once(&l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl___closed__2, &l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl___closed__2_once, _init_l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl___closed__2);
v___x_3925_ = l_panic___redArg(v___x_3923_, v___x_3924_);
return v___x_3925_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl___boxed(lean_object* v_lvl_3926_, lean_object* v_newLhs_3927_, lean_object* v_newRhs_3928_){
_start:
{
lean_object* v_res_3929_; 
v_res_3929_ = l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl(v_lvl_3926_, v_newLhs_3927_, v_newRhs_3928_);
lean_dec(v_lvl_3926_);
return v_res_3929_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_mkNaryMax(lean_object* v_x_3930_){
_start:
{
if (!lean_is_scalar(v_x_3930_))
{
lean_object* v_tail_3932_; 
v_tail_3932_ = lean_ctor_get(v_x_3930_, 1);
if (lean_obj_tag(v_tail_3932_) == 0)
{
lean_object* v_head_3933_; 
v_head_3933_ = lean_ctor_get(v_x_3930_, 0);
lean_inc(v_head_3933_);
lean_dec_ref_known(v_x_3930_, 2);
return v_head_3933_;
}
else
{
lean_object* v_head_3934_; lean_object* v___x_3935_; lean_object* v___x_3936_; 
lean_inc(v_tail_3932_);
v_head_3934_ = lean_ctor_get(v_x_3930_, 0);
lean_inc(v_head_3934_);
lean_dec_ref_known(v_x_3930_, 2);
v___x_3935_ = l_Lean_Level_mkNaryMax(v_tail_3932_);
v___x_3936_ = l_Lean_mkLevelMax_x27(v_head_3934_, v___x_3935_);
return v___x_3936_;
}
}
else
{
lean_object* v___x_3931_; 
v___x_3931_ = lean_box(0);
return v___x_3931_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_substParams_go(lean_object* v_s_3937_, lean_object* v_u_3938_){
_start:
{
switch(lean_obj_tag(v_u_3938_))
{
case 1:
{
lean_object* v_a_3939_; uint8_t v___x_3940_; 
v_a_3939_ = lean_ctor_get(v_u_3938_, 0);
v___x_3940_ = l_Lean_Level_hasParam(v_u_3938_);
if (v___x_3940_ == 0)
{
lean_dec_ref(v_s_3937_);
return v_u_3938_;
}
else
{
lean_object* v___x_3941_; size_t v___x_3942_; size_t v___x_3943_; uint8_t v___x_3944_; 
lean_inc(v_a_3939_);
v___x_3941_ = l___private_Lean_Level_0__Lean_Level_substParams_go(v_s_3937_, v_a_3939_);
v___x_3942_ = lean_ptr_addr(v_a_3939_);
v___x_3943_ = lean_ptr_addr(v___x_3941_);
v___x_3944_ = lean_usize_dec_eq(v___x_3942_, v___x_3943_);
if (v___x_3944_ == 0)
{
lean_object* v___x_3945_; 
lean_dec_ref_known(v_u_3938_, 1);
v___x_3945_ = l_Lean_Level_succ___override(v___x_3941_);
return v___x_3945_;
}
else
{
lean_dec(v___x_3941_);
return v_u_3938_;
}
}
}
case 2:
{
lean_object* v_a_3946_; lean_object* v_a_3947_; uint8_t v___x_3948_; 
v_a_3946_ = lean_ctor_get(v_u_3938_, 0);
v_a_3947_ = lean_ctor_get(v_u_3938_, 1);
v___x_3948_ = l_Lean_Level_hasParam(v_u_3938_);
if (v___x_3948_ == 0)
{
lean_dec_ref(v_s_3937_);
return v_u_3938_;
}
else
{
lean_object* v___x_3949_; lean_object* v___x_3950_; size_t v___x_3951_; size_t v___x_3952_; uint8_t v___x_3953_; 
lean_inc(v_a_3946_);
lean_inc_ref(v_s_3937_);
v___x_3949_ = l___private_Lean_Level_0__Lean_Level_substParams_go(v_s_3937_, v_a_3946_);
lean_inc(v_a_3947_);
v___x_3950_ = l___private_Lean_Level_0__Lean_Level_substParams_go(v_s_3937_, v_a_3947_);
v___x_3951_ = lean_ptr_addr(v_a_3946_);
v___x_3952_ = lean_ptr_addr(v___x_3949_);
v___x_3953_ = lean_usize_dec_eq(v___x_3951_, v___x_3952_);
if (v___x_3953_ == 0)
{
lean_object* v___x_3954_; 
lean_dec_ref_known(v_u_3938_, 2);
v___x_3954_ = l_Lean_mkLevelMax_x27(v___x_3949_, v___x_3950_);
return v___x_3954_;
}
else
{
size_t v___x_3955_; size_t v___x_3956_; uint8_t v___x_3957_; 
v___x_3955_ = lean_ptr_addr(v_a_3947_);
v___x_3956_ = lean_ptr_addr(v___x_3950_);
v___x_3957_ = lean_usize_dec_eq(v___x_3955_, v___x_3956_);
if (v___x_3957_ == 0)
{
lean_object* v___x_3958_; 
lean_dec_ref_known(v_u_3938_, 2);
v___x_3958_ = l_Lean_mkLevelMax_x27(v___x_3949_, v___x_3950_);
return v___x_3958_;
}
else
{
lean_object* v___x_3959_; 
v___x_3959_ = l_Lean_simpLevelMax_x27(v___x_3949_, v___x_3950_, v_u_3938_);
lean_dec_ref_known(v_u_3938_, 2);
lean_dec(v___x_3950_);
lean_dec(v___x_3949_);
return v___x_3959_;
}
}
}
}
case 3:
{
lean_object* v_a_3960_; lean_object* v_a_3961_; uint8_t v___x_3962_; 
v_a_3960_ = lean_ctor_get(v_u_3938_, 0);
v_a_3961_ = lean_ctor_get(v_u_3938_, 1);
v___x_3962_ = l_Lean_Level_hasParam(v_u_3938_);
if (v___x_3962_ == 0)
{
lean_dec_ref(v_s_3937_);
return v_u_3938_;
}
else
{
lean_object* v___x_3963_; lean_object* v___x_3964_; size_t v___x_3965_; size_t v___x_3966_; uint8_t v___x_3967_; 
lean_inc(v_a_3960_);
lean_inc_ref(v_s_3937_);
v___x_3963_ = l___private_Lean_Level_0__Lean_Level_substParams_go(v_s_3937_, v_a_3960_);
lean_inc(v_a_3961_);
v___x_3964_ = l___private_Lean_Level_0__Lean_Level_substParams_go(v_s_3937_, v_a_3961_);
v___x_3965_ = lean_ptr_addr(v_a_3960_);
v___x_3966_ = lean_ptr_addr(v___x_3963_);
v___x_3967_ = lean_usize_dec_eq(v___x_3965_, v___x_3966_);
if (v___x_3967_ == 0)
{
lean_object* v___x_3968_; 
lean_dec_ref_known(v_u_3938_, 2);
v___x_3968_ = l_Lean_mkLevelIMax_x27(v___x_3963_, v___x_3964_);
return v___x_3968_;
}
else
{
size_t v___x_3969_; size_t v___x_3970_; uint8_t v___x_3971_; 
v___x_3969_ = lean_ptr_addr(v_a_3961_);
v___x_3970_ = lean_ptr_addr(v___x_3964_);
v___x_3971_ = lean_usize_dec_eq(v___x_3969_, v___x_3970_);
if (v___x_3971_ == 0)
{
lean_object* v___x_3972_; 
lean_dec_ref_known(v_u_3938_, 2);
v___x_3972_ = l_Lean_mkLevelIMax_x27(v___x_3963_, v___x_3964_);
return v___x_3972_;
}
else
{
lean_object* v___x_3973_; 
v___x_3973_ = l_Lean_simpLevelIMax_x27(v___x_3963_, v___x_3964_, v_u_3938_);
lean_dec_ref_known(v_u_3938_, 2);
return v___x_3973_;
}
}
}
}
case 4:
{
lean_object* v_a_3974_; lean_object* v___x_3975_; 
v_a_3974_ = lean_ctor_get(v_u_3938_, 0);
lean_inc(v_a_3974_);
v___x_3975_ = lean_apply_1(v_s_3937_, v_a_3974_);
if (!lean_is_scalar(v___x_3975_))
{
lean_object* v_val_3976_; 
lean_dec_ref_known(v_u_3938_, 1);
v_val_3976_ = lean_ctor_get(v___x_3975_, 0);
lean_inc(v_val_3976_);
lean_dec_ref_known(v___x_3975_, 1);
return v_val_3976_;
}
else
{
return v_u_3938_;
}
}
default: 
{
lean_dec_ref(v_s_3937_);
return v_u_3938_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_substParams(lean_object* v_u_3977_, lean_object* v_s_3978_){
_start:
{
lean_object* v___x_3979_; 
v___x_3979_ = l___private_Lean_Level_0__Lean_Level_substParams_go(v_s_3978_, v_u_3977_);
return v___x_3979_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_getParamSubst(lean_object* v_x_3980_, lean_object* v_x_3981_, lean_object* v_x_3982_){
_start:
{
if (lean_obj_tag(v_x_3980_) == 1)
{
if (lean_obj_tag(v_x_3981_) == 1)
{
lean_object* v_head_3983_; lean_object* v_tail_3984_; lean_object* v_head_3985_; lean_object* v_tail_3986_; uint8_t v___x_3987_; 
v_head_3983_ = lean_ctor_get(v_x_3980_, 0);
v_tail_3984_ = lean_ctor_get(v_x_3980_, 1);
v_head_3985_ = lean_ctor_get(v_x_3981_, 0);
v_tail_3986_ = lean_ctor_get(v_x_3981_, 1);
v___x_3987_ = lean_name_eq(v_head_3983_, v_x_3982_);
if (v___x_3987_ == 0)
{
v_x_3980_ = v_tail_3984_;
v_x_3981_ = v_tail_3986_;
goto _start;
}
else
{
lean_object* v___x_3989_; 
lean_inc(v_head_3985_);
v___x_3989_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3989_, 0, v_head_3985_);
return v___x_3989_;
}
}
else
{
lean_object* v___x_3990_; 
v___x_3990_ = lean_box(0);
return v___x_3990_;
}
}
else
{
lean_object* v___x_3991_; 
v___x_3991_ = lean_box(0);
return v___x_3991_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_getParamSubst___boxed(lean_object* v_x_3992_, lean_object* v_x_3993_, lean_object* v_x_3994_){
_start:
{
lean_object* v_res_3995_; 
v_res_3995_ = l_Lean_Level_getParamSubst(v_x_3992_, v_x_3993_, v_x_3994_);
lean_dec(v_x_3994_);
lean_dec(v_x_3993_);
lean_dec(v_x_3992_);
return v_res_3995_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_substParams_go___at___00Lean_Level_instantiateParams_spec__0(lean_object* v_paramNames_3996_, lean_object* v_vs_3997_, lean_object* v_u_3998_){
_start:
{
switch(lean_obj_tag(v_u_3998_))
{
case 1:
{
lean_object* v_a_3999_; uint8_t v___x_4000_; 
v_a_3999_ = lean_ctor_get(v_u_3998_, 0);
v___x_4000_ = l_Lean_Level_hasParam(v_u_3998_);
if (v___x_4000_ == 0)
{
lean_inc_ref(v_u_3998_);
return v_u_3998_;
}
else
{
lean_object* v___x_4001_; size_t v___x_4002_; size_t v___x_4003_; uint8_t v___x_4004_; 
v___x_4001_ = l___private_Lean_Level_0__Lean_Level_substParams_go___at___00Lean_Level_instantiateParams_spec__0(v_paramNames_3996_, v_vs_3997_, v_a_3999_);
v___x_4002_ = lean_ptr_addr(v_a_3999_);
v___x_4003_ = lean_ptr_addr(v___x_4001_);
v___x_4004_ = lean_usize_dec_eq(v___x_4002_, v___x_4003_);
if (v___x_4004_ == 0)
{
lean_object* v___x_4005_; 
v___x_4005_ = l_Lean_Level_succ___override(v___x_4001_);
return v___x_4005_;
}
else
{
lean_dec(v___x_4001_);
lean_inc_ref(v_u_3998_);
return v_u_3998_;
}
}
}
case 2:
{
lean_object* v_a_4006_; lean_object* v_a_4007_; uint8_t v___x_4008_; 
v_a_4006_ = lean_ctor_get(v_u_3998_, 0);
v_a_4007_ = lean_ctor_get(v_u_3998_, 1);
v___x_4008_ = l_Lean_Level_hasParam(v_u_3998_);
if (v___x_4008_ == 0)
{
lean_inc_ref(v_u_3998_);
return v_u_3998_;
}
else
{
lean_object* v___x_4009_; lean_object* v___x_4010_; size_t v___x_4011_; size_t v___x_4012_; uint8_t v___x_4013_; 
v___x_4009_ = l___private_Lean_Level_0__Lean_Level_substParams_go___at___00Lean_Level_instantiateParams_spec__0(v_paramNames_3996_, v_vs_3997_, v_a_4006_);
v___x_4010_ = l___private_Lean_Level_0__Lean_Level_substParams_go___at___00Lean_Level_instantiateParams_spec__0(v_paramNames_3996_, v_vs_3997_, v_a_4007_);
v___x_4011_ = lean_ptr_addr(v_a_4006_);
v___x_4012_ = lean_ptr_addr(v___x_4009_);
v___x_4013_ = lean_usize_dec_eq(v___x_4011_, v___x_4012_);
if (v___x_4013_ == 0)
{
lean_object* v___x_4014_; 
v___x_4014_ = l_Lean_mkLevelMax_x27(v___x_4009_, v___x_4010_);
return v___x_4014_;
}
else
{
size_t v___x_4015_; size_t v___x_4016_; uint8_t v___x_4017_; 
v___x_4015_ = lean_ptr_addr(v_a_4007_);
v___x_4016_ = lean_ptr_addr(v___x_4010_);
v___x_4017_ = lean_usize_dec_eq(v___x_4015_, v___x_4016_);
if (v___x_4017_ == 0)
{
lean_object* v___x_4018_; 
v___x_4018_ = l_Lean_mkLevelMax_x27(v___x_4009_, v___x_4010_);
return v___x_4018_;
}
else
{
lean_object* v___x_4019_; 
v___x_4019_ = l_Lean_simpLevelMax_x27(v___x_4009_, v___x_4010_, v_u_3998_);
lean_dec(v___x_4010_);
lean_dec(v___x_4009_);
return v___x_4019_;
}
}
}
}
case 3:
{
lean_object* v_a_4020_; lean_object* v_a_4021_; uint8_t v___x_4022_; 
v_a_4020_ = lean_ctor_get(v_u_3998_, 0);
v_a_4021_ = lean_ctor_get(v_u_3998_, 1);
v___x_4022_ = l_Lean_Level_hasParam(v_u_3998_);
if (v___x_4022_ == 0)
{
lean_inc_ref(v_u_3998_);
return v_u_3998_;
}
else
{
lean_object* v___x_4023_; lean_object* v___x_4024_; size_t v___x_4025_; size_t v___x_4026_; uint8_t v___x_4027_; 
v___x_4023_ = l___private_Lean_Level_0__Lean_Level_substParams_go___at___00Lean_Level_instantiateParams_spec__0(v_paramNames_3996_, v_vs_3997_, v_a_4020_);
v___x_4024_ = l___private_Lean_Level_0__Lean_Level_substParams_go___at___00Lean_Level_instantiateParams_spec__0(v_paramNames_3996_, v_vs_3997_, v_a_4021_);
v___x_4025_ = lean_ptr_addr(v_a_4020_);
v___x_4026_ = lean_ptr_addr(v___x_4023_);
v___x_4027_ = lean_usize_dec_eq(v___x_4025_, v___x_4026_);
if (v___x_4027_ == 0)
{
lean_object* v___x_4028_; 
v___x_4028_ = l_Lean_mkLevelIMax_x27(v___x_4023_, v___x_4024_);
return v___x_4028_;
}
else
{
size_t v___x_4029_; size_t v___x_4030_; uint8_t v___x_4031_; 
v___x_4029_ = lean_ptr_addr(v_a_4021_);
v___x_4030_ = lean_ptr_addr(v___x_4024_);
v___x_4031_ = lean_usize_dec_eq(v___x_4029_, v___x_4030_);
if (v___x_4031_ == 0)
{
lean_object* v___x_4032_; 
v___x_4032_ = l_Lean_mkLevelIMax_x27(v___x_4023_, v___x_4024_);
return v___x_4032_;
}
else
{
lean_object* v___x_4033_; 
v___x_4033_ = l_Lean_simpLevelIMax_x27(v___x_4023_, v___x_4024_, v_u_3998_);
return v___x_4033_;
}
}
}
}
case 4:
{
lean_object* v_a_4034_; lean_object* v___x_4035_; 
v_a_4034_ = lean_ctor_get(v_u_3998_, 0);
v___x_4035_ = l_Lean_Level_getParamSubst(v_paramNames_3996_, v_vs_3997_, v_a_4034_);
if (!lean_is_scalar(v___x_4035_))
{
lean_object* v_val_4036_; 
v_val_4036_ = lean_ctor_get(v___x_4035_, 0);
lean_inc(v_val_4036_);
lean_dec_ref_known(v___x_4035_, 1);
return v_val_4036_;
}
else
{
lean_inc_ref(v_u_3998_);
return v_u_3998_;
}
}
default: 
{
lean_inc(v_u_3998_);
return v_u_3998_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_substParams_go___at___00Lean_Level_instantiateParams_spec__0___boxed(lean_object* v_paramNames_4037_, lean_object* v_vs_4038_, lean_object* v_u_4039_){
_start:
{
lean_object* v_res_4040_; 
v_res_4040_ = l___private_Lean_Level_0__Lean_Level_substParams_go___at___00Lean_Level_instantiateParams_spec__0(v_paramNames_4037_, v_vs_4038_, v_u_4039_);
lean_dec(v_u_4039_);
lean_dec(v_vs_4038_);
lean_dec(v_paramNames_4037_);
return v_res_4040_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_instantiateParams(lean_object* v_u_4041_, lean_object* v_paramNames_4042_, lean_object* v_vs_4043_){
_start:
{
lean_object* v___x_4044_; 
v___x_4044_ = l___private_Lean_Level_0__Lean_Level_substParams_go___at___00Lean_Level_instantiateParams_spec__0(v_paramNames_4042_, v_vs_4043_, v_u_4041_);
return v___x_4044_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_instantiateParams___boxed(lean_object* v_u_4045_, lean_object* v_paramNames_4046_, lean_object* v_vs_4047_){
_start:
{
lean_object* v_res_4048_; 
v_res_4048_ = l_Lean_Level_instantiateParams(v_u_4045_, v_paramNames_4046_, v_vs_4047_);
lean_dec(v_vs_4047_);
lean_dec(v_paramNames_4046_);
lean_dec(v_u_4045_);
return v_res_4048_;
}
}
LEAN_EXPORT lean_object* lean_level_instantiate_params(lean_object* v_u_4049_, lean_object* v_paramNames_4050_, lean_object* v_vs_4051_){
_start:
{
lean_object* v___x_4052_; 
v___x_4052_ = l___private_Lean_Level_0__Lean_Level_substParams_go___at___00Lean_Level_instantiateParams_spec__0(v_paramNames_4050_, v_vs_4051_, v_u_4049_);
lean_dec(v_u_4049_);
return v___x_4052_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_instantiateParamsEx___boxed(lean_object* v_u_4053_, lean_object* v_paramNames_4054_, lean_object* v_vs_4055_){
_start:
{
lean_object* v_res_4056_; 
v_res_4056_ = lean_level_instantiate_params(v_u_4053_, v_paramNames_4054_, v_vs_4055_);
lean_dec(v_vs_4055_);
lean_dec(v_paramNames_4054_);
return v_res_4056_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Level_0__Lean_Level_geq_go(lean_object* v_u_4057_, lean_object* v_v_4058_){
_start:
{
lean_object* v_u_u2081_4073_; lean_object* v_u_u2082_4074_; lean_object* v_v_4075_; uint8_t v___x_4078_; 
v___x_4078_ = lean_level_eq(v_u_4057_, v_v_4058_);
if (v___x_4078_ == 0)
{
switch(lean_obj_tag(v_v_4058_))
{
case 0:
{
uint8_t v___x_4079_; 
v___x_4079_ = 1;
return v___x_4079_;
}
case 2:
{
lean_object* v_a_4080_; lean_object* v_a_4081_; uint8_t v___x_4082_; 
v_a_4080_ = lean_ctor_get(v_v_4058_, 0);
v_a_4081_ = lean_ctor_get(v_v_4058_, 1);
v___x_4082_ = l___private_Lean_Level_0__Lean_Level_geq_go(v_u_4057_, v_a_4080_);
if (v___x_4082_ == 0)
{
return v___x_4082_;
}
else
{
v_v_4058_ = v_a_4081_;
goto _start;
}
}
case 1:
{
switch(lean_obj_tag(v_u_4057_))
{
case 2:
{
lean_object* v_a_4084_; lean_object* v_a_4085_; 
v_a_4084_ = lean_ctor_get(v_u_4057_, 0);
v_a_4085_ = lean_ctor_get(v_u_4057_, 1);
v_u_u2081_4073_ = v_a_4084_;
v_u_u2082_4074_ = v_a_4085_;
v_v_4075_ = v_v_4058_;
goto v___jp_4072_;
}
case 3:
{
lean_object* v_a_4086_; 
v_a_4086_ = lean_ctor_get(v_u_4057_, 1);
v_u_4057_ = v_a_4086_;
goto _start;
}
case 1:
{
lean_object* v_a_4088_; lean_object* v_a_4089_; 
v_a_4088_ = lean_ctor_get(v_v_4058_, 0);
v_a_4089_ = lean_ctor_get(v_u_4057_, 0);
v_u_4057_ = v_a_4089_;
v_v_4058_ = v_a_4088_;
goto _start;
}
default: 
{
goto v___jp_4063_;
}
}
}
default: 
{
switch(lean_obj_tag(v_u_4057_))
{
case 2:
{
lean_object* v_a_4091_; lean_object* v_a_4092_; 
v_a_4091_ = lean_ctor_get(v_u_4057_, 0);
v_a_4092_ = lean_ctor_get(v_u_4057_, 1);
v_u_u2081_4073_ = v_a_4091_;
v_u_u2082_4074_ = v_a_4092_;
v_v_4075_ = v_v_4058_;
goto v___jp_4072_;
}
case 3:
{
lean_object* v_a_4093_; 
v_a_4093_ = lean_ctor_get(v_u_4057_, 1);
v_u_4057_ = v_a_4093_;
goto _start;
}
default: 
{
goto v___jp_4063_;
}
}
}
}
}
else
{
return v___x_4078_;
}
v___jp_4059_:
{
lean_object* v___x_4060_; lean_object* v___x_4061_; uint8_t v___x_4062_; 
v___x_4060_ = l_Lean_Level_getOffset(v_v_4058_);
v___x_4061_ = l_Lean_Level_getOffset(v_u_4057_);
v___x_4062_ = lean_nat_dec_le(v___x_4060_, v___x_4061_);
lean_dec(v___x_4061_);
lean_dec(v___x_4060_);
return v___x_4062_;
}
v___jp_4063_:
{
if (lean_obj_tag(v_v_4058_) == 3)
{
lean_object* v_a_4064_; lean_object* v_a_4065_; uint8_t v___x_4066_; 
v_a_4064_ = lean_ctor_get(v_v_4058_, 0);
v_a_4065_ = lean_ctor_get(v_v_4058_, 1);
v___x_4066_ = l___private_Lean_Level_0__Lean_Level_geq_go(v_u_4057_, v_a_4064_);
if (v___x_4066_ == 0)
{
return v___x_4066_;
}
else
{
v_v_4058_ = v_a_4065_;
goto _start;
}
}
else
{
lean_object* v_v_x27_4068_; lean_object* v___x_4069_; uint8_t v___x_4070_; 
v_v_x27_4068_ = l_Lean_Level_getLevelOffset(v_v_4058_);
v___x_4069_ = l_Lean_Level_getLevelOffset(v_u_4057_);
v___x_4070_ = lean_level_eq(v___x_4069_, v_v_x27_4068_);
lean_dec(v___x_4069_);
if (v___x_4070_ == 0)
{
uint8_t v___x_4071_; 
v___x_4071_ = l_Lean_Level_isZero(v_v_x27_4068_);
lean_dec(v_v_x27_4068_);
if (v___x_4071_ == 0)
{
return v___x_4071_;
}
else
{
goto v___jp_4059_;
}
}
else
{
lean_dec(v_v_x27_4068_);
goto v___jp_4059_;
}
}
}
v___jp_4072_:
{
uint8_t v___x_4076_; 
v___x_4076_ = l___private_Lean_Level_0__Lean_Level_geq_go(v_u_u2081_4073_, v_v_4075_);
if (v___x_4076_ == 0)
{
uint8_t v___x_4077_; 
v___x_4077_ = l___private_Lean_Level_0__Lean_Level_geq_go(v_u_u2082_4074_, v_v_4075_);
if (v___x_4077_ == 0)
{
goto v___jp_4063_;
}
else
{
return v___x_4077_;
}
}
else
{
return v___x_4076_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_geq_go___boxed(lean_object* v_u_4095_, lean_object* v_v_4096_){
_start:
{
uint8_t v_res_4097_; lean_object* v_r_4098_; 
v_res_4097_ = l___private_Lean_Level_0__Lean_Level_geq_go(v_u_4095_, v_v_4096_);
lean_dec(v_v_4096_);
lean_dec(v_u_4095_);
v_r_4098_ = lean_box(v_res_4097_);
return v_r_4098_;
}
}
LEAN_EXPORT uint8_t lean_level_geq(lean_object* v_u_4099_, lean_object* v_v_4100_){
_start:
{
uint8_t v___x_4101_; 
v___x_4101_ = lean_level_eq(v_u_4099_, v_v_4100_);
if (v___x_4101_ == 0)
{
lean_object* v___x_4102_; lean_object* v___x_4103_; uint8_t v___x_4104_; 
v___x_4102_ = l_Lean_Level_normalize(v_u_4099_);
v___x_4103_ = l_Lean_Level_normalize(v_v_4100_);
v___x_4104_ = l___private_Lean_Level_0__Lean_Level_geq_go(v___x_4102_, v___x_4103_);
lean_dec(v___x_4103_);
lean_dec(v___x_4102_);
if (v___x_4104_ == 0)
{
lean_object* v___x_4105_; lean_object* v___x_4106_; uint8_t v___x_4107_; 
lean_inc(v_v_4100_);
v___x_4105_ = l_Lean_Level_Canonical_normalize(v_v_4100_);
lean_inc(v_u_4099_);
v___x_4106_ = l_Lean_Level_Canonical_normalize(v_u_4099_);
v___x_4107_ = l_Lean_Level_Canonical_NormLevel_le(v___x_4105_, v___x_4106_);
return v___x_4107_;
}
else
{
return v___x_4104_;
}
}
else
{
return v___x_4101_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_geq___boxed(lean_object* v_u_4108_, lean_object* v_v_4109_){
_start:
{
uint8_t v_res_4110_; lean_object* v_r_4111_; 
v_res_4110_ = lean_level_geq(v_u_4108_, v_v_4109_);
lean_dec(v_v_4109_);
lean_dec(v_u_4108_);
v_r_4111_ = lean_box(v_res_4110_);
return v_r_4111_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_collectMVars_spec__1___redArg(lean_object* v_k_4112_, lean_object* v_v_4113_, lean_object* v_t_4114_){
_start:
{
if (!lean_is_scalar(v_t_4114_))
{
lean_object* v_size_4115_; lean_object* v_k_4116_; lean_object* v_v_4117_; lean_object* v_l_4118_; lean_object* v_r_4119_; lean_object* v___x_4121_; uint8_t v_isShared_4122_; uint8_t v_isSharedCheck_4381_; 
v_size_4115_ = lean_ctor_get(v_t_4114_, 0);
v_k_4116_ = lean_ctor_get(v_t_4114_, 1);
v_v_4117_ = lean_ctor_get(v_t_4114_, 2);
v_l_4118_ = lean_ctor_get(v_t_4114_, 3);
v_r_4119_ = lean_ctor_get(v_t_4114_, 4);
v_isSharedCheck_4381_ = !lean_is_exclusive(v_t_4114_);
if (v_isSharedCheck_4381_ == 0)
{
v___x_4121_ = v_t_4114_;
v_isShared_4122_ = v_isSharedCheck_4381_;
goto v_resetjp_4120_;
}
else
{
lean_inc(v_r_4119_);
lean_inc(v_l_4118_);
lean_inc(v_v_4117_);
lean_inc(v_k_4116_);
lean_inc(v_size_4115_);
lean_dec(v_t_4114_);
v___x_4121_ = lean_box(0);
v_isShared_4122_ = v_isSharedCheck_4381_;
goto v_resetjp_4120_;
}
v_resetjp_4120_:
{
uint8_t v___x_4123_; 
v___x_4123_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_4112_, v_k_4116_);
switch(v___x_4123_)
{
case 0:
{
lean_object* v_impl_4124_; lean_object* v___x_4125_; 
lean_dec(v_size_4115_);
v_impl_4124_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_collectMVars_spec__1___redArg(v_k_4112_, v_v_4113_, v_l_4118_);
v___x_4125_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_4119_))
{
lean_object* v_size_4126_; lean_object* v_size_4127_; lean_object* v_k_4128_; lean_object* v_v_4129_; lean_object* v_l_4130_; lean_object* v_r_4131_; lean_object* v___x_4132_; lean_object* v___x_4133_; uint8_t v___x_4134_; 
v_size_4126_ = lean_ctor_get(v_r_4119_, 0);
v_size_4127_ = lean_ctor_get(v_impl_4124_, 0);
v_k_4128_ = lean_ctor_get(v_impl_4124_, 1);
v_v_4129_ = lean_ctor_get(v_impl_4124_, 2);
v_l_4130_ = lean_ctor_get(v_impl_4124_, 3);
v_r_4131_ = lean_ctor_get(v_impl_4124_, 4);
lean_inc(v_r_4131_);
v___x_4132_ = lean_unsigned_to_nat(3u);
v___x_4133_ = lean_nat_mul(v___x_4132_, v_size_4126_);
v___x_4134_ = lean_nat_dec_lt(v___x_4133_, v_size_4127_);
lean_dec(v___x_4133_);
if (v___x_4134_ == 0)
{
lean_object* v___x_4135_; lean_object* v___x_4136_; lean_object* v___x_4138_; 
lean_dec(v_r_4131_);
v___x_4135_ = lean_nat_add(v___x_4125_, v_size_4127_);
v___x_4136_ = lean_nat_add(v___x_4135_, v_size_4126_);
lean_dec(v___x_4135_);
if (v_isShared_4122_ == 0)
{
lean_ctor_set(v___x_4121_, 3, v_impl_4124_);
lean_ctor_set(v___x_4121_, 0, v___x_4136_);
v___x_4138_ = v___x_4121_;
goto v_reusejp_4137_;
}
else
{
lean_object* v_reuseFailAlloc_4139_; 
v_reuseFailAlloc_4139_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4139_, 0, v___x_4136_);
lean_ctor_set(v_reuseFailAlloc_4139_, 1, v_k_4116_);
lean_ctor_set(v_reuseFailAlloc_4139_, 2, v_v_4117_);
lean_ctor_set(v_reuseFailAlloc_4139_, 3, v_impl_4124_);
lean_ctor_set(v_reuseFailAlloc_4139_, 4, v_r_4119_);
v___x_4138_ = v_reuseFailAlloc_4139_;
goto v_reusejp_4137_;
}
v_reusejp_4137_:
{
return v___x_4138_;
}
}
else
{
lean_object* v___x_4141_; uint8_t v_isShared_4142_; uint8_t v_isSharedCheck_4196_; 
lean_inc(v_l_4130_);
lean_inc(v_v_4129_);
lean_inc(v_k_4128_);
lean_inc(v_size_4127_);
v_isSharedCheck_4196_ = !lean_is_exclusive(v_impl_4124_);
if (v_isSharedCheck_4196_ == 0)
{
lean_object* v_unused_4197_; lean_object* v_unused_4198_; lean_object* v_unused_4199_; lean_object* v_unused_4200_; lean_object* v_unused_4201_; 
v_unused_4197_ = lean_ctor_get(v_impl_4124_, 4);
lean_dec(v_unused_4197_);
v_unused_4198_ = lean_ctor_get(v_impl_4124_, 3);
lean_dec(v_unused_4198_);
v_unused_4199_ = lean_ctor_get(v_impl_4124_, 2);
lean_dec(v_unused_4199_);
v_unused_4200_ = lean_ctor_get(v_impl_4124_, 1);
lean_dec(v_unused_4200_);
v_unused_4201_ = lean_ctor_get(v_impl_4124_, 0);
lean_dec(v_unused_4201_);
v___x_4141_ = v_impl_4124_;
v_isShared_4142_ = v_isSharedCheck_4196_;
goto v_resetjp_4140_;
}
else
{
lean_dec(v_impl_4124_);
v___x_4141_ = lean_box(0);
v_isShared_4142_ = v_isSharedCheck_4196_;
goto v_resetjp_4140_;
}
v_resetjp_4140_:
{
lean_object* v_size_4143_; lean_object* v_size_4144_; lean_object* v_k_4145_; lean_object* v_v_4146_; lean_object* v_l_4147_; lean_object* v_r_4148_; lean_object* v___x_4149_; lean_object* v___x_4150_; uint8_t v___x_4151_; 
v_size_4143_ = lean_ctor_get(v_l_4130_, 0);
v_size_4144_ = lean_ctor_get(v_r_4131_, 0);
v_k_4145_ = lean_ctor_get(v_r_4131_, 1);
v_v_4146_ = lean_ctor_get(v_r_4131_, 2);
v_l_4147_ = lean_ctor_get(v_r_4131_, 3);
v_r_4148_ = lean_ctor_get(v_r_4131_, 4);
v___x_4149_ = lean_unsigned_to_nat(2u);
v___x_4150_ = lean_nat_mul(v___x_4149_, v_size_4143_);
v___x_4151_ = lean_nat_dec_lt(v_size_4144_, v___x_4150_);
lean_dec(v___x_4150_);
if (v___x_4151_ == 0)
{
lean_object* v___x_4153_; uint8_t v_isShared_4154_; uint8_t v_isSharedCheck_4180_; 
lean_inc(v_r_4148_);
lean_inc(v_l_4147_);
lean_inc(v_v_4146_);
lean_inc(v_k_4145_);
v_isSharedCheck_4180_ = !lean_is_exclusive(v_r_4131_);
if (v_isSharedCheck_4180_ == 0)
{
lean_object* v_unused_4181_; lean_object* v_unused_4182_; lean_object* v_unused_4183_; lean_object* v_unused_4184_; lean_object* v_unused_4185_; 
v_unused_4181_ = lean_ctor_get(v_r_4131_, 4);
lean_dec(v_unused_4181_);
v_unused_4182_ = lean_ctor_get(v_r_4131_, 3);
lean_dec(v_unused_4182_);
v_unused_4183_ = lean_ctor_get(v_r_4131_, 2);
lean_dec(v_unused_4183_);
v_unused_4184_ = lean_ctor_get(v_r_4131_, 1);
lean_dec(v_unused_4184_);
v_unused_4185_ = lean_ctor_get(v_r_4131_, 0);
lean_dec(v_unused_4185_);
v___x_4153_ = v_r_4131_;
v_isShared_4154_ = v_isSharedCheck_4180_;
goto v_resetjp_4152_;
}
else
{
lean_dec(v_r_4131_);
v___x_4153_ = lean_box(0);
v_isShared_4154_ = v_isSharedCheck_4180_;
goto v_resetjp_4152_;
}
v_resetjp_4152_:
{
lean_object* v___x_4155_; lean_object* v___x_4156_; lean_object* v___y_4158_; lean_object* v___y_4159_; lean_object* v___y_4160_; lean_object* v___x_4168_; lean_object* v___y_4170_; 
v___x_4155_ = lean_nat_add(v___x_4125_, v_size_4127_);
lean_dec(v_size_4127_);
v___x_4156_ = lean_nat_add(v___x_4155_, v_size_4126_);
lean_dec(v___x_4155_);
v___x_4168_ = lean_nat_add(v___x_4125_, v_size_4143_);
if (!lean_is_scalar(v_l_4147_))
{
lean_object* v_size_4178_; 
v_size_4178_ = lean_ctor_get(v_l_4147_, 0);
lean_inc(v_size_4178_);
v___y_4170_ = v_size_4178_;
goto v___jp_4169_;
}
else
{
lean_object* v___x_4179_; 
v___x_4179_ = lean_unsigned_to_nat(0u);
v___y_4170_ = v___x_4179_;
goto v___jp_4169_;
}
v___jp_4157_:
{
lean_object* v___x_4161_; lean_object* v___x_4163_; 
v___x_4161_ = lean_nat_add(v___y_4159_, v___y_4160_);
lean_dec(v___y_4160_);
lean_dec(v___y_4159_);
if (v_isShared_4154_ == 0)
{
lean_ctor_set(v___x_4153_, 4, v_r_4119_);
lean_ctor_set(v___x_4153_, 3, v_r_4148_);
lean_ctor_set(v___x_4153_, 2, v_v_4117_);
lean_ctor_set(v___x_4153_, 1, v_k_4116_);
lean_ctor_set(v___x_4153_, 0, v___x_4161_);
v___x_4163_ = v___x_4153_;
goto v_reusejp_4162_;
}
else
{
lean_object* v_reuseFailAlloc_4167_; 
v_reuseFailAlloc_4167_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4167_, 0, v___x_4161_);
lean_ctor_set(v_reuseFailAlloc_4167_, 1, v_k_4116_);
lean_ctor_set(v_reuseFailAlloc_4167_, 2, v_v_4117_);
lean_ctor_set(v_reuseFailAlloc_4167_, 3, v_r_4148_);
lean_ctor_set(v_reuseFailAlloc_4167_, 4, v_r_4119_);
v___x_4163_ = v_reuseFailAlloc_4167_;
goto v_reusejp_4162_;
}
v_reusejp_4162_:
{
lean_object* v___x_4165_; 
if (v_isShared_4142_ == 0)
{
lean_ctor_set(v___x_4141_, 4, v___x_4163_);
lean_ctor_set(v___x_4141_, 3, v___y_4158_);
lean_ctor_set(v___x_4141_, 2, v_v_4146_);
lean_ctor_set(v___x_4141_, 1, v_k_4145_);
lean_ctor_set(v___x_4141_, 0, v___x_4156_);
v___x_4165_ = v___x_4141_;
goto v_reusejp_4164_;
}
else
{
lean_object* v_reuseFailAlloc_4166_; 
v_reuseFailAlloc_4166_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4166_, 0, v___x_4156_);
lean_ctor_set(v_reuseFailAlloc_4166_, 1, v_k_4145_);
lean_ctor_set(v_reuseFailAlloc_4166_, 2, v_v_4146_);
lean_ctor_set(v_reuseFailAlloc_4166_, 3, v___y_4158_);
lean_ctor_set(v_reuseFailAlloc_4166_, 4, v___x_4163_);
v___x_4165_ = v_reuseFailAlloc_4166_;
goto v_reusejp_4164_;
}
v_reusejp_4164_:
{
return v___x_4165_;
}
}
}
v___jp_4169_:
{
lean_object* v___x_4171_; lean_object* v___x_4173_; 
v___x_4171_ = lean_nat_add(v___x_4168_, v___y_4170_);
lean_dec(v___y_4170_);
lean_dec(v___x_4168_);
if (v_isShared_4122_ == 0)
{
lean_ctor_set(v___x_4121_, 4, v_l_4147_);
lean_ctor_set(v___x_4121_, 3, v_l_4130_);
lean_ctor_set(v___x_4121_, 2, v_v_4129_);
lean_ctor_set(v___x_4121_, 1, v_k_4128_);
lean_ctor_set(v___x_4121_, 0, v___x_4171_);
v___x_4173_ = v___x_4121_;
goto v_reusejp_4172_;
}
else
{
lean_object* v_reuseFailAlloc_4177_; 
v_reuseFailAlloc_4177_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4177_, 0, v___x_4171_);
lean_ctor_set(v_reuseFailAlloc_4177_, 1, v_k_4128_);
lean_ctor_set(v_reuseFailAlloc_4177_, 2, v_v_4129_);
lean_ctor_set(v_reuseFailAlloc_4177_, 3, v_l_4130_);
lean_ctor_set(v_reuseFailAlloc_4177_, 4, v_l_4147_);
v___x_4173_ = v_reuseFailAlloc_4177_;
goto v_reusejp_4172_;
}
v_reusejp_4172_:
{
lean_object* v___x_4174_; 
v___x_4174_ = lean_nat_add(v___x_4125_, v_size_4126_);
if (!lean_is_scalar(v_r_4148_))
{
lean_object* v_size_4175_; 
v_size_4175_ = lean_ctor_get(v_r_4148_, 0);
lean_inc(v_size_4175_);
v___y_4158_ = v___x_4173_;
v___y_4159_ = v___x_4174_;
v___y_4160_ = v_size_4175_;
goto v___jp_4157_;
}
else
{
lean_object* v___x_4176_; 
v___x_4176_ = lean_unsigned_to_nat(0u);
v___y_4158_ = v___x_4173_;
v___y_4159_ = v___x_4174_;
v___y_4160_ = v___x_4176_;
goto v___jp_4157_;
}
}
}
}
}
else
{
lean_object* v___x_4186_; lean_object* v___x_4187_; lean_object* v___x_4188_; lean_object* v___x_4189_; lean_object* v___x_4191_; 
v___x_4186_ = lean_nat_add(v___x_4125_, v_size_4127_);
lean_dec(v_size_4127_);
v___x_4187_ = lean_nat_add(v___x_4186_, v_size_4126_);
lean_dec(v___x_4186_);
v___x_4188_ = lean_nat_add(v___x_4125_, v_size_4126_);
v___x_4189_ = lean_nat_add(v___x_4188_, v_size_4144_);
lean_dec(v___x_4188_);
if (v_isShared_4142_ == 0)
{
lean_ctor_set(v___x_4141_, 4, v_r_4119_);
lean_ctor_set(v___x_4141_, 3, v_r_4131_);
lean_ctor_set(v___x_4141_, 2, v_v_4117_);
lean_ctor_set(v___x_4141_, 1, v_k_4116_);
lean_ctor_set(v___x_4141_, 0, v___x_4189_);
v___x_4191_ = v___x_4141_;
goto v_reusejp_4190_;
}
else
{
lean_object* v_reuseFailAlloc_4195_; 
v_reuseFailAlloc_4195_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4195_, 0, v___x_4189_);
lean_ctor_set(v_reuseFailAlloc_4195_, 1, v_k_4116_);
lean_ctor_set(v_reuseFailAlloc_4195_, 2, v_v_4117_);
lean_ctor_set(v_reuseFailAlloc_4195_, 3, v_r_4131_);
lean_ctor_set(v_reuseFailAlloc_4195_, 4, v_r_4119_);
v___x_4191_ = v_reuseFailAlloc_4195_;
goto v_reusejp_4190_;
}
v_reusejp_4190_:
{
lean_object* v___x_4193_; 
if (v_isShared_4122_ == 0)
{
lean_ctor_set(v___x_4121_, 4, v___x_4191_);
lean_ctor_set(v___x_4121_, 3, v_l_4130_);
lean_ctor_set(v___x_4121_, 2, v_v_4129_);
lean_ctor_set(v___x_4121_, 1, v_k_4128_);
lean_ctor_set(v___x_4121_, 0, v___x_4187_);
v___x_4193_ = v___x_4121_;
goto v_reusejp_4192_;
}
else
{
lean_object* v_reuseFailAlloc_4194_; 
v_reuseFailAlloc_4194_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4194_, 0, v___x_4187_);
lean_ctor_set(v_reuseFailAlloc_4194_, 1, v_k_4128_);
lean_ctor_set(v_reuseFailAlloc_4194_, 2, v_v_4129_);
lean_ctor_set(v_reuseFailAlloc_4194_, 3, v_l_4130_);
lean_ctor_set(v_reuseFailAlloc_4194_, 4, v___x_4191_);
v___x_4193_ = v_reuseFailAlloc_4194_;
goto v_reusejp_4192_;
}
v_reusejp_4192_:
{
return v___x_4193_;
}
}
}
}
}
}
else
{
lean_object* v_l_4202_; 
v_l_4202_ = lean_ctor_get(v_impl_4124_, 3);
if (!lean_is_scalar(v_l_4202_))
{
lean_object* v_r_4203_; lean_object* v_k_4204_; lean_object* v_v_4205_; lean_object* v___x_4207_; uint8_t v_isShared_4208_; uint8_t v_isSharedCheck_4216_; 
lean_inc_ref(v_l_4202_);
v_r_4203_ = lean_ctor_get(v_impl_4124_, 4);
v_k_4204_ = lean_ctor_get(v_impl_4124_, 1);
v_v_4205_ = lean_ctor_get(v_impl_4124_, 2);
v_isSharedCheck_4216_ = !lean_is_exclusive(v_impl_4124_);
if (v_isSharedCheck_4216_ == 0)
{
lean_object* v_unused_4217_; lean_object* v_unused_4218_; 
v_unused_4217_ = lean_ctor_get(v_impl_4124_, 3);
lean_dec(v_unused_4217_);
v_unused_4218_ = lean_ctor_get(v_impl_4124_, 0);
lean_dec(v_unused_4218_);
v___x_4207_ = v_impl_4124_;
v_isShared_4208_ = v_isSharedCheck_4216_;
goto v_resetjp_4206_;
}
else
{
lean_inc(v_r_4203_);
lean_inc(v_v_4205_);
lean_inc(v_k_4204_);
lean_dec(v_impl_4124_);
v___x_4207_ = lean_box(0);
v_isShared_4208_ = v_isSharedCheck_4216_;
goto v_resetjp_4206_;
}
v_resetjp_4206_:
{
lean_object* v___x_4209_; lean_object* v___x_4211_; 
v___x_4209_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_4203_);
if (v_isShared_4208_ == 0)
{
lean_ctor_set(v___x_4207_, 3, v_r_4203_);
lean_ctor_set(v___x_4207_, 2, v_v_4117_);
lean_ctor_set(v___x_4207_, 1, v_k_4116_);
lean_ctor_set(v___x_4207_, 0, v___x_4125_);
v___x_4211_ = v___x_4207_;
goto v_reusejp_4210_;
}
else
{
lean_object* v_reuseFailAlloc_4215_; 
v_reuseFailAlloc_4215_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4215_, 0, v___x_4125_);
lean_ctor_set(v_reuseFailAlloc_4215_, 1, v_k_4116_);
lean_ctor_set(v_reuseFailAlloc_4215_, 2, v_v_4117_);
lean_ctor_set(v_reuseFailAlloc_4215_, 3, v_r_4203_);
lean_ctor_set(v_reuseFailAlloc_4215_, 4, v_r_4203_);
v___x_4211_ = v_reuseFailAlloc_4215_;
goto v_reusejp_4210_;
}
v_reusejp_4210_:
{
lean_object* v___x_4213_; 
if (v_isShared_4122_ == 0)
{
lean_ctor_set(v___x_4121_, 4, v___x_4211_);
lean_ctor_set(v___x_4121_, 3, v_l_4202_);
lean_ctor_set(v___x_4121_, 2, v_v_4205_);
lean_ctor_set(v___x_4121_, 1, v_k_4204_);
lean_ctor_set(v___x_4121_, 0, v___x_4209_);
v___x_4213_ = v___x_4121_;
goto v_reusejp_4212_;
}
else
{
lean_object* v_reuseFailAlloc_4214_; 
v_reuseFailAlloc_4214_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4214_, 0, v___x_4209_);
lean_ctor_set(v_reuseFailAlloc_4214_, 1, v_k_4204_);
lean_ctor_set(v_reuseFailAlloc_4214_, 2, v_v_4205_);
lean_ctor_set(v_reuseFailAlloc_4214_, 3, v_l_4202_);
lean_ctor_set(v_reuseFailAlloc_4214_, 4, v___x_4211_);
v___x_4213_ = v_reuseFailAlloc_4214_;
goto v_reusejp_4212_;
}
v_reusejp_4212_:
{
return v___x_4213_;
}
}
}
}
else
{
lean_object* v_r_4219_; 
v_r_4219_ = lean_ctor_get(v_impl_4124_, 4);
lean_inc(v_r_4219_);
if (!lean_is_scalar(v_r_4219_))
{
lean_object* v_k_4220_; lean_object* v_v_4221_; lean_object* v___x_4223_; uint8_t v_isShared_4224_; uint8_t v_isSharedCheck_4244_; 
lean_inc(v_l_4202_);
v_k_4220_ = lean_ctor_get(v_impl_4124_, 1);
v_v_4221_ = lean_ctor_get(v_impl_4124_, 2);
v_isSharedCheck_4244_ = !lean_is_exclusive(v_impl_4124_);
if (v_isSharedCheck_4244_ == 0)
{
lean_object* v_unused_4245_; lean_object* v_unused_4246_; lean_object* v_unused_4247_; 
v_unused_4245_ = lean_ctor_get(v_impl_4124_, 4);
lean_dec(v_unused_4245_);
v_unused_4246_ = lean_ctor_get(v_impl_4124_, 3);
lean_dec(v_unused_4246_);
v_unused_4247_ = lean_ctor_get(v_impl_4124_, 0);
lean_dec(v_unused_4247_);
v___x_4223_ = v_impl_4124_;
v_isShared_4224_ = v_isSharedCheck_4244_;
goto v_resetjp_4222_;
}
else
{
lean_inc(v_v_4221_);
lean_inc(v_k_4220_);
lean_dec(v_impl_4124_);
v___x_4223_ = lean_box(0);
v_isShared_4224_ = v_isSharedCheck_4244_;
goto v_resetjp_4222_;
}
v_resetjp_4222_:
{
lean_object* v_k_4225_; lean_object* v_v_4226_; lean_object* v___x_4228_; uint8_t v_isShared_4229_; uint8_t v_isSharedCheck_4240_; 
v_k_4225_ = lean_ctor_get(v_r_4219_, 1);
v_v_4226_ = lean_ctor_get(v_r_4219_, 2);
v_isSharedCheck_4240_ = !lean_is_exclusive(v_r_4219_);
if (v_isSharedCheck_4240_ == 0)
{
lean_object* v_unused_4241_; lean_object* v_unused_4242_; lean_object* v_unused_4243_; 
v_unused_4241_ = lean_ctor_get(v_r_4219_, 4);
lean_dec(v_unused_4241_);
v_unused_4242_ = lean_ctor_get(v_r_4219_, 3);
lean_dec(v_unused_4242_);
v_unused_4243_ = lean_ctor_get(v_r_4219_, 0);
lean_dec(v_unused_4243_);
v___x_4228_ = v_r_4219_;
v_isShared_4229_ = v_isSharedCheck_4240_;
goto v_resetjp_4227_;
}
else
{
lean_inc(v_v_4226_);
lean_inc(v_k_4225_);
lean_dec(v_r_4219_);
v___x_4228_ = lean_box(0);
v_isShared_4229_ = v_isSharedCheck_4240_;
goto v_resetjp_4227_;
}
v_resetjp_4227_:
{
lean_object* v___x_4230_; lean_object* v___x_4232_; 
v___x_4230_ = lean_unsigned_to_nat(3u);
if (v_isShared_4229_ == 0)
{
lean_ctor_set(v___x_4228_, 4, v_l_4202_);
lean_ctor_set(v___x_4228_, 3, v_l_4202_);
lean_ctor_set(v___x_4228_, 2, v_v_4221_);
lean_ctor_set(v___x_4228_, 1, v_k_4220_);
lean_ctor_set(v___x_4228_, 0, v___x_4125_);
v___x_4232_ = v___x_4228_;
goto v_reusejp_4231_;
}
else
{
lean_object* v_reuseFailAlloc_4239_; 
v_reuseFailAlloc_4239_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4239_, 0, v___x_4125_);
lean_ctor_set(v_reuseFailAlloc_4239_, 1, v_k_4220_);
lean_ctor_set(v_reuseFailAlloc_4239_, 2, v_v_4221_);
lean_ctor_set(v_reuseFailAlloc_4239_, 3, v_l_4202_);
lean_ctor_set(v_reuseFailAlloc_4239_, 4, v_l_4202_);
v___x_4232_ = v_reuseFailAlloc_4239_;
goto v_reusejp_4231_;
}
v_reusejp_4231_:
{
lean_object* v___x_4234_; 
if (v_isShared_4224_ == 0)
{
lean_ctor_set(v___x_4223_, 4, v_l_4202_);
lean_ctor_set(v___x_4223_, 2, v_v_4117_);
lean_ctor_set(v___x_4223_, 1, v_k_4116_);
lean_ctor_set(v___x_4223_, 0, v___x_4125_);
v___x_4234_ = v___x_4223_;
goto v_reusejp_4233_;
}
else
{
lean_object* v_reuseFailAlloc_4238_; 
v_reuseFailAlloc_4238_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4238_, 0, v___x_4125_);
lean_ctor_set(v_reuseFailAlloc_4238_, 1, v_k_4116_);
lean_ctor_set(v_reuseFailAlloc_4238_, 2, v_v_4117_);
lean_ctor_set(v_reuseFailAlloc_4238_, 3, v_l_4202_);
lean_ctor_set(v_reuseFailAlloc_4238_, 4, v_l_4202_);
v___x_4234_ = v_reuseFailAlloc_4238_;
goto v_reusejp_4233_;
}
v_reusejp_4233_:
{
lean_object* v___x_4236_; 
if (v_isShared_4122_ == 0)
{
lean_ctor_set(v___x_4121_, 4, v___x_4234_);
lean_ctor_set(v___x_4121_, 3, v___x_4232_);
lean_ctor_set(v___x_4121_, 2, v_v_4226_);
lean_ctor_set(v___x_4121_, 1, v_k_4225_);
lean_ctor_set(v___x_4121_, 0, v___x_4230_);
v___x_4236_ = v___x_4121_;
goto v_reusejp_4235_;
}
else
{
lean_object* v_reuseFailAlloc_4237_; 
v_reuseFailAlloc_4237_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4237_, 0, v___x_4230_);
lean_ctor_set(v_reuseFailAlloc_4237_, 1, v_k_4225_);
lean_ctor_set(v_reuseFailAlloc_4237_, 2, v_v_4226_);
lean_ctor_set(v_reuseFailAlloc_4237_, 3, v___x_4232_);
lean_ctor_set(v_reuseFailAlloc_4237_, 4, v___x_4234_);
v___x_4236_ = v_reuseFailAlloc_4237_;
goto v_reusejp_4235_;
}
v_reusejp_4235_:
{
return v___x_4236_;
}
}
}
}
}
}
else
{
lean_object* v___x_4248_; lean_object* v___x_4250_; 
v___x_4248_ = lean_unsigned_to_nat(2u);
if (v_isShared_4122_ == 0)
{
lean_ctor_set(v___x_4121_, 4, v_r_4219_);
lean_ctor_set(v___x_4121_, 3, v_impl_4124_);
lean_ctor_set(v___x_4121_, 0, v___x_4248_);
v___x_4250_ = v___x_4121_;
goto v_reusejp_4249_;
}
else
{
lean_object* v_reuseFailAlloc_4251_; 
v_reuseFailAlloc_4251_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4251_, 0, v___x_4248_);
lean_ctor_set(v_reuseFailAlloc_4251_, 1, v_k_4116_);
lean_ctor_set(v_reuseFailAlloc_4251_, 2, v_v_4117_);
lean_ctor_set(v_reuseFailAlloc_4251_, 3, v_impl_4124_);
lean_ctor_set(v_reuseFailAlloc_4251_, 4, v_r_4219_);
v___x_4250_ = v_reuseFailAlloc_4251_;
goto v_reusejp_4249_;
}
v_reusejp_4249_:
{
return v___x_4250_;
}
}
}
}
}
case 1:
{
lean_object* v___x_4253_; 
lean_dec(v_v_4117_);
lean_dec(v_k_4116_);
if (v_isShared_4122_ == 0)
{
lean_ctor_set(v___x_4121_, 2, v_v_4113_);
lean_ctor_set(v___x_4121_, 1, v_k_4112_);
v___x_4253_ = v___x_4121_;
goto v_reusejp_4252_;
}
else
{
lean_object* v_reuseFailAlloc_4254_; 
v_reuseFailAlloc_4254_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4254_, 0, v_size_4115_);
lean_ctor_set(v_reuseFailAlloc_4254_, 1, v_k_4112_);
lean_ctor_set(v_reuseFailAlloc_4254_, 2, v_v_4113_);
lean_ctor_set(v_reuseFailAlloc_4254_, 3, v_l_4118_);
lean_ctor_set(v_reuseFailAlloc_4254_, 4, v_r_4119_);
v___x_4253_ = v_reuseFailAlloc_4254_;
goto v_reusejp_4252_;
}
v_reusejp_4252_:
{
return v___x_4253_;
}
}
case 2:
{
lean_object* v_impl_4255_; lean_object* v___x_4256_; 
lean_dec(v_size_4115_);
v_impl_4255_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_collectMVars_spec__1___redArg(v_k_4112_, v_v_4113_, v_r_4119_);
v___x_4256_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_4118_))
{
lean_object* v_size_4257_; lean_object* v_size_4258_; lean_object* v_k_4259_; lean_object* v_v_4260_; lean_object* v_l_4261_; lean_object* v_r_4262_; lean_object* v___x_4263_; lean_object* v___x_4264_; uint8_t v___x_4265_; 
v_size_4257_ = lean_ctor_get(v_l_4118_, 0);
v_size_4258_ = lean_ctor_get(v_impl_4255_, 0);
v_k_4259_ = lean_ctor_get(v_impl_4255_, 1);
v_v_4260_ = lean_ctor_get(v_impl_4255_, 2);
v_l_4261_ = lean_ctor_get(v_impl_4255_, 3);
lean_inc(v_l_4261_);
v_r_4262_ = lean_ctor_get(v_impl_4255_, 4);
v___x_4263_ = lean_unsigned_to_nat(3u);
v___x_4264_ = lean_nat_mul(v___x_4263_, v_size_4257_);
v___x_4265_ = lean_nat_dec_lt(v___x_4264_, v_size_4258_);
lean_dec(v___x_4264_);
if (v___x_4265_ == 0)
{
lean_object* v___x_4266_; lean_object* v___x_4267_; lean_object* v___x_4269_; 
lean_dec(v_l_4261_);
v___x_4266_ = lean_nat_add(v___x_4256_, v_size_4257_);
v___x_4267_ = lean_nat_add(v___x_4266_, v_size_4258_);
lean_dec(v___x_4266_);
if (v_isShared_4122_ == 0)
{
lean_ctor_set(v___x_4121_, 4, v_impl_4255_);
lean_ctor_set(v___x_4121_, 0, v___x_4267_);
v___x_4269_ = v___x_4121_;
goto v_reusejp_4268_;
}
else
{
lean_object* v_reuseFailAlloc_4270_; 
v_reuseFailAlloc_4270_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4270_, 0, v___x_4267_);
lean_ctor_set(v_reuseFailAlloc_4270_, 1, v_k_4116_);
lean_ctor_set(v_reuseFailAlloc_4270_, 2, v_v_4117_);
lean_ctor_set(v_reuseFailAlloc_4270_, 3, v_l_4118_);
lean_ctor_set(v_reuseFailAlloc_4270_, 4, v_impl_4255_);
v___x_4269_ = v_reuseFailAlloc_4270_;
goto v_reusejp_4268_;
}
v_reusejp_4268_:
{
return v___x_4269_;
}
}
else
{
lean_object* v___x_4272_; uint8_t v_isShared_4273_; uint8_t v_isSharedCheck_4325_; 
lean_inc(v_r_4262_);
lean_inc(v_v_4260_);
lean_inc(v_k_4259_);
lean_inc(v_size_4258_);
v_isSharedCheck_4325_ = !lean_is_exclusive(v_impl_4255_);
if (v_isSharedCheck_4325_ == 0)
{
lean_object* v_unused_4326_; lean_object* v_unused_4327_; lean_object* v_unused_4328_; lean_object* v_unused_4329_; lean_object* v_unused_4330_; 
v_unused_4326_ = lean_ctor_get(v_impl_4255_, 4);
lean_dec(v_unused_4326_);
v_unused_4327_ = lean_ctor_get(v_impl_4255_, 3);
lean_dec(v_unused_4327_);
v_unused_4328_ = lean_ctor_get(v_impl_4255_, 2);
lean_dec(v_unused_4328_);
v_unused_4329_ = lean_ctor_get(v_impl_4255_, 1);
lean_dec(v_unused_4329_);
v_unused_4330_ = lean_ctor_get(v_impl_4255_, 0);
lean_dec(v_unused_4330_);
v___x_4272_ = v_impl_4255_;
v_isShared_4273_ = v_isSharedCheck_4325_;
goto v_resetjp_4271_;
}
else
{
lean_dec(v_impl_4255_);
v___x_4272_ = lean_box(0);
v_isShared_4273_ = v_isSharedCheck_4325_;
goto v_resetjp_4271_;
}
v_resetjp_4271_:
{
lean_object* v_size_4274_; lean_object* v_k_4275_; lean_object* v_v_4276_; lean_object* v_l_4277_; lean_object* v_r_4278_; lean_object* v_size_4279_; lean_object* v___x_4280_; lean_object* v___x_4281_; uint8_t v___x_4282_; 
v_size_4274_ = lean_ctor_get(v_l_4261_, 0);
v_k_4275_ = lean_ctor_get(v_l_4261_, 1);
v_v_4276_ = lean_ctor_get(v_l_4261_, 2);
v_l_4277_ = lean_ctor_get(v_l_4261_, 3);
v_r_4278_ = lean_ctor_get(v_l_4261_, 4);
v_size_4279_ = lean_ctor_get(v_r_4262_, 0);
v___x_4280_ = lean_unsigned_to_nat(2u);
v___x_4281_ = lean_nat_mul(v___x_4280_, v_size_4279_);
v___x_4282_ = lean_nat_dec_lt(v_size_4274_, v___x_4281_);
lean_dec(v___x_4281_);
if (v___x_4282_ == 0)
{
lean_object* v___x_4284_; uint8_t v_isShared_4285_; uint8_t v_isSharedCheck_4310_; 
lean_inc(v_r_4278_);
lean_inc(v_l_4277_);
lean_inc(v_v_4276_);
lean_inc(v_k_4275_);
v_isSharedCheck_4310_ = !lean_is_exclusive(v_l_4261_);
if (v_isSharedCheck_4310_ == 0)
{
lean_object* v_unused_4311_; lean_object* v_unused_4312_; lean_object* v_unused_4313_; lean_object* v_unused_4314_; lean_object* v_unused_4315_; 
v_unused_4311_ = lean_ctor_get(v_l_4261_, 4);
lean_dec(v_unused_4311_);
v_unused_4312_ = lean_ctor_get(v_l_4261_, 3);
lean_dec(v_unused_4312_);
v_unused_4313_ = lean_ctor_get(v_l_4261_, 2);
lean_dec(v_unused_4313_);
v_unused_4314_ = lean_ctor_get(v_l_4261_, 1);
lean_dec(v_unused_4314_);
v_unused_4315_ = lean_ctor_get(v_l_4261_, 0);
lean_dec(v_unused_4315_);
v___x_4284_ = v_l_4261_;
v_isShared_4285_ = v_isSharedCheck_4310_;
goto v_resetjp_4283_;
}
else
{
lean_dec(v_l_4261_);
v___x_4284_ = lean_box(0);
v_isShared_4285_ = v_isSharedCheck_4310_;
goto v_resetjp_4283_;
}
v_resetjp_4283_:
{
lean_object* v___x_4286_; lean_object* v___x_4287_; lean_object* v___y_4289_; lean_object* v___y_4290_; lean_object* v___y_4291_; lean_object* v___y_4300_; 
v___x_4286_ = lean_nat_add(v___x_4256_, v_size_4257_);
v___x_4287_ = lean_nat_add(v___x_4286_, v_size_4258_);
lean_dec(v_size_4258_);
if (!lean_is_scalar(v_l_4277_))
{
lean_object* v_size_4308_; 
v_size_4308_ = lean_ctor_get(v_l_4277_, 0);
lean_inc(v_size_4308_);
v___y_4300_ = v_size_4308_;
goto v___jp_4299_;
}
else
{
lean_object* v___x_4309_; 
v___x_4309_ = lean_unsigned_to_nat(0u);
v___y_4300_ = v___x_4309_;
goto v___jp_4299_;
}
v___jp_4288_:
{
lean_object* v___x_4292_; lean_object* v___x_4294_; 
v___x_4292_ = lean_nat_add(v___y_4289_, v___y_4291_);
lean_dec(v___y_4291_);
lean_dec(v___y_4289_);
if (v_isShared_4285_ == 0)
{
lean_ctor_set(v___x_4284_, 4, v_r_4262_);
lean_ctor_set(v___x_4284_, 3, v_r_4278_);
lean_ctor_set(v___x_4284_, 2, v_v_4260_);
lean_ctor_set(v___x_4284_, 1, v_k_4259_);
lean_ctor_set(v___x_4284_, 0, v___x_4292_);
v___x_4294_ = v___x_4284_;
goto v_reusejp_4293_;
}
else
{
lean_object* v_reuseFailAlloc_4298_; 
v_reuseFailAlloc_4298_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4298_, 0, v___x_4292_);
lean_ctor_set(v_reuseFailAlloc_4298_, 1, v_k_4259_);
lean_ctor_set(v_reuseFailAlloc_4298_, 2, v_v_4260_);
lean_ctor_set(v_reuseFailAlloc_4298_, 3, v_r_4278_);
lean_ctor_set(v_reuseFailAlloc_4298_, 4, v_r_4262_);
v___x_4294_ = v_reuseFailAlloc_4298_;
goto v_reusejp_4293_;
}
v_reusejp_4293_:
{
lean_object* v___x_4296_; 
if (v_isShared_4273_ == 0)
{
lean_ctor_set(v___x_4272_, 4, v___x_4294_);
lean_ctor_set(v___x_4272_, 3, v___y_4290_);
lean_ctor_set(v___x_4272_, 2, v_v_4276_);
lean_ctor_set(v___x_4272_, 1, v_k_4275_);
lean_ctor_set(v___x_4272_, 0, v___x_4287_);
v___x_4296_ = v___x_4272_;
goto v_reusejp_4295_;
}
else
{
lean_object* v_reuseFailAlloc_4297_; 
v_reuseFailAlloc_4297_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4297_, 0, v___x_4287_);
lean_ctor_set(v_reuseFailAlloc_4297_, 1, v_k_4275_);
lean_ctor_set(v_reuseFailAlloc_4297_, 2, v_v_4276_);
lean_ctor_set(v_reuseFailAlloc_4297_, 3, v___y_4290_);
lean_ctor_set(v_reuseFailAlloc_4297_, 4, v___x_4294_);
v___x_4296_ = v_reuseFailAlloc_4297_;
goto v_reusejp_4295_;
}
v_reusejp_4295_:
{
return v___x_4296_;
}
}
}
v___jp_4299_:
{
lean_object* v___x_4301_; lean_object* v___x_4303_; 
v___x_4301_ = lean_nat_add(v___x_4286_, v___y_4300_);
lean_dec(v___y_4300_);
lean_dec(v___x_4286_);
if (v_isShared_4122_ == 0)
{
lean_ctor_set(v___x_4121_, 4, v_l_4277_);
lean_ctor_set(v___x_4121_, 0, v___x_4301_);
v___x_4303_ = v___x_4121_;
goto v_reusejp_4302_;
}
else
{
lean_object* v_reuseFailAlloc_4307_; 
v_reuseFailAlloc_4307_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4307_, 0, v___x_4301_);
lean_ctor_set(v_reuseFailAlloc_4307_, 1, v_k_4116_);
lean_ctor_set(v_reuseFailAlloc_4307_, 2, v_v_4117_);
lean_ctor_set(v_reuseFailAlloc_4307_, 3, v_l_4118_);
lean_ctor_set(v_reuseFailAlloc_4307_, 4, v_l_4277_);
v___x_4303_ = v_reuseFailAlloc_4307_;
goto v_reusejp_4302_;
}
v_reusejp_4302_:
{
lean_object* v___x_4304_; 
v___x_4304_ = lean_nat_add(v___x_4256_, v_size_4279_);
if (!lean_is_scalar(v_r_4278_))
{
lean_object* v_size_4305_; 
v_size_4305_ = lean_ctor_get(v_r_4278_, 0);
lean_inc(v_size_4305_);
v___y_4289_ = v___x_4304_;
v___y_4290_ = v___x_4303_;
v___y_4291_ = v_size_4305_;
goto v___jp_4288_;
}
else
{
lean_object* v___x_4306_; 
v___x_4306_ = lean_unsigned_to_nat(0u);
v___y_4289_ = v___x_4304_;
v___y_4290_ = v___x_4303_;
v___y_4291_ = v___x_4306_;
goto v___jp_4288_;
}
}
}
}
}
else
{
lean_object* v___x_4316_; lean_object* v___x_4317_; lean_object* v___x_4318_; lean_object* v___x_4320_; 
v___x_4316_ = lean_nat_add(v___x_4256_, v_size_4257_);
v___x_4317_ = lean_nat_add(v___x_4316_, v_size_4258_);
lean_dec(v_size_4258_);
v___x_4318_ = lean_nat_add(v___x_4316_, v_size_4274_);
lean_dec(v___x_4316_);
if (v_isShared_4273_ == 0)
{
lean_ctor_set(v___x_4272_, 4, v_l_4261_);
lean_ctor_set(v___x_4272_, 3, v_l_4118_);
lean_ctor_set(v___x_4272_, 2, v_v_4117_);
lean_ctor_set(v___x_4272_, 1, v_k_4116_);
lean_ctor_set(v___x_4272_, 0, v___x_4318_);
v___x_4320_ = v___x_4272_;
goto v_reusejp_4319_;
}
else
{
lean_object* v_reuseFailAlloc_4324_; 
v_reuseFailAlloc_4324_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4324_, 0, v___x_4318_);
lean_ctor_set(v_reuseFailAlloc_4324_, 1, v_k_4116_);
lean_ctor_set(v_reuseFailAlloc_4324_, 2, v_v_4117_);
lean_ctor_set(v_reuseFailAlloc_4324_, 3, v_l_4118_);
lean_ctor_set(v_reuseFailAlloc_4324_, 4, v_l_4261_);
v___x_4320_ = v_reuseFailAlloc_4324_;
goto v_reusejp_4319_;
}
v_reusejp_4319_:
{
lean_object* v___x_4322_; 
if (v_isShared_4122_ == 0)
{
lean_ctor_set(v___x_4121_, 4, v_r_4262_);
lean_ctor_set(v___x_4121_, 3, v___x_4320_);
lean_ctor_set(v___x_4121_, 2, v_v_4260_);
lean_ctor_set(v___x_4121_, 1, v_k_4259_);
lean_ctor_set(v___x_4121_, 0, v___x_4317_);
v___x_4322_ = v___x_4121_;
goto v_reusejp_4321_;
}
else
{
lean_object* v_reuseFailAlloc_4323_; 
v_reuseFailAlloc_4323_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4323_, 0, v___x_4317_);
lean_ctor_set(v_reuseFailAlloc_4323_, 1, v_k_4259_);
lean_ctor_set(v_reuseFailAlloc_4323_, 2, v_v_4260_);
lean_ctor_set(v_reuseFailAlloc_4323_, 3, v___x_4320_);
lean_ctor_set(v_reuseFailAlloc_4323_, 4, v_r_4262_);
v___x_4322_ = v_reuseFailAlloc_4323_;
goto v_reusejp_4321_;
}
v_reusejp_4321_:
{
return v___x_4322_;
}
}
}
}
}
}
else
{
lean_object* v_l_4331_; 
v_l_4331_ = lean_ctor_get(v_impl_4255_, 3);
lean_inc(v_l_4331_);
if (!lean_is_scalar(v_l_4331_))
{
lean_object* v_r_4332_; lean_object* v_k_4333_; lean_object* v_v_4334_; lean_object* v___x_4336_; uint8_t v_isShared_4337_; uint8_t v_isSharedCheck_4357_; 
v_r_4332_ = lean_ctor_get(v_impl_4255_, 4);
v_k_4333_ = lean_ctor_get(v_impl_4255_, 1);
v_v_4334_ = lean_ctor_get(v_impl_4255_, 2);
v_isSharedCheck_4357_ = !lean_is_exclusive(v_impl_4255_);
if (v_isSharedCheck_4357_ == 0)
{
lean_object* v_unused_4358_; lean_object* v_unused_4359_; 
v_unused_4358_ = lean_ctor_get(v_impl_4255_, 3);
lean_dec(v_unused_4358_);
v_unused_4359_ = lean_ctor_get(v_impl_4255_, 0);
lean_dec(v_unused_4359_);
v___x_4336_ = v_impl_4255_;
v_isShared_4337_ = v_isSharedCheck_4357_;
goto v_resetjp_4335_;
}
else
{
lean_inc(v_r_4332_);
lean_inc(v_v_4334_);
lean_inc(v_k_4333_);
lean_dec(v_impl_4255_);
v___x_4336_ = lean_box(0);
v_isShared_4337_ = v_isSharedCheck_4357_;
goto v_resetjp_4335_;
}
v_resetjp_4335_:
{
lean_object* v_k_4338_; lean_object* v_v_4339_; lean_object* v___x_4341_; uint8_t v_isShared_4342_; uint8_t v_isSharedCheck_4353_; 
v_k_4338_ = lean_ctor_get(v_l_4331_, 1);
v_v_4339_ = lean_ctor_get(v_l_4331_, 2);
v_isSharedCheck_4353_ = !lean_is_exclusive(v_l_4331_);
if (v_isSharedCheck_4353_ == 0)
{
lean_object* v_unused_4354_; lean_object* v_unused_4355_; lean_object* v_unused_4356_; 
v_unused_4354_ = lean_ctor_get(v_l_4331_, 4);
lean_dec(v_unused_4354_);
v_unused_4355_ = lean_ctor_get(v_l_4331_, 3);
lean_dec(v_unused_4355_);
v_unused_4356_ = lean_ctor_get(v_l_4331_, 0);
lean_dec(v_unused_4356_);
v___x_4341_ = v_l_4331_;
v_isShared_4342_ = v_isSharedCheck_4353_;
goto v_resetjp_4340_;
}
else
{
lean_inc(v_v_4339_);
lean_inc(v_k_4338_);
lean_dec(v_l_4331_);
v___x_4341_ = lean_box(0);
v_isShared_4342_ = v_isSharedCheck_4353_;
goto v_resetjp_4340_;
}
v_resetjp_4340_:
{
lean_object* v___x_4343_; lean_object* v___x_4345_; 
v___x_4343_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_4332_, 2);
if (v_isShared_4342_ == 0)
{
lean_ctor_set(v___x_4341_, 4, v_r_4332_);
lean_ctor_set(v___x_4341_, 3, v_r_4332_);
lean_ctor_set(v___x_4341_, 2, v_v_4117_);
lean_ctor_set(v___x_4341_, 1, v_k_4116_);
lean_ctor_set(v___x_4341_, 0, v___x_4256_);
v___x_4345_ = v___x_4341_;
goto v_reusejp_4344_;
}
else
{
lean_object* v_reuseFailAlloc_4352_; 
v_reuseFailAlloc_4352_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4352_, 0, v___x_4256_);
lean_ctor_set(v_reuseFailAlloc_4352_, 1, v_k_4116_);
lean_ctor_set(v_reuseFailAlloc_4352_, 2, v_v_4117_);
lean_ctor_set(v_reuseFailAlloc_4352_, 3, v_r_4332_);
lean_ctor_set(v_reuseFailAlloc_4352_, 4, v_r_4332_);
v___x_4345_ = v_reuseFailAlloc_4352_;
goto v_reusejp_4344_;
}
v_reusejp_4344_:
{
lean_object* v___x_4347_; 
lean_inc(v_r_4332_);
if (v_isShared_4337_ == 0)
{
lean_ctor_set(v___x_4336_, 3, v_r_4332_);
lean_ctor_set(v___x_4336_, 0, v___x_4256_);
v___x_4347_ = v___x_4336_;
goto v_reusejp_4346_;
}
else
{
lean_object* v_reuseFailAlloc_4351_; 
v_reuseFailAlloc_4351_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4351_, 0, v___x_4256_);
lean_ctor_set(v_reuseFailAlloc_4351_, 1, v_k_4333_);
lean_ctor_set(v_reuseFailAlloc_4351_, 2, v_v_4334_);
lean_ctor_set(v_reuseFailAlloc_4351_, 3, v_r_4332_);
lean_ctor_set(v_reuseFailAlloc_4351_, 4, v_r_4332_);
v___x_4347_ = v_reuseFailAlloc_4351_;
goto v_reusejp_4346_;
}
v_reusejp_4346_:
{
lean_object* v___x_4349_; 
if (v_isShared_4122_ == 0)
{
lean_ctor_set(v___x_4121_, 4, v___x_4347_);
lean_ctor_set(v___x_4121_, 3, v___x_4345_);
lean_ctor_set(v___x_4121_, 2, v_v_4339_);
lean_ctor_set(v___x_4121_, 1, v_k_4338_);
lean_ctor_set(v___x_4121_, 0, v___x_4343_);
v___x_4349_ = v___x_4121_;
goto v_reusejp_4348_;
}
else
{
lean_object* v_reuseFailAlloc_4350_; 
v_reuseFailAlloc_4350_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4350_, 0, v___x_4343_);
lean_ctor_set(v_reuseFailAlloc_4350_, 1, v_k_4338_);
lean_ctor_set(v_reuseFailAlloc_4350_, 2, v_v_4339_);
lean_ctor_set(v_reuseFailAlloc_4350_, 3, v___x_4345_);
lean_ctor_set(v_reuseFailAlloc_4350_, 4, v___x_4347_);
v___x_4349_ = v_reuseFailAlloc_4350_;
goto v_reusejp_4348_;
}
v_reusejp_4348_:
{
return v___x_4349_;
}
}
}
}
}
}
else
{
lean_object* v_r_4360_; 
v_r_4360_ = lean_ctor_get(v_impl_4255_, 4);
lean_inc(v_r_4360_);
if (!lean_is_scalar(v_r_4360_))
{
lean_object* v_k_4361_; lean_object* v_v_4362_; lean_object* v___x_4364_; uint8_t v_isShared_4365_; uint8_t v_isSharedCheck_4373_; 
v_k_4361_ = lean_ctor_get(v_impl_4255_, 1);
v_v_4362_ = lean_ctor_get(v_impl_4255_, 2);
v_isSharedCheck_4373_ = !lean_is_exclusive(v_impl_4255_);
if (v_isSharedCheck_4373_ == 0)
{
lean_object* v_unused_4374_; lean_object* v_unused_4375_; lean_object* v_unused_4376_; 
v_unused_4374_ = lean_ctor_get(v_impl_4255_, 4);
lean_dec(v_unused_4374_);
v_unused_4375_ = lean_ctor_get(v_impl_4255_, 3);
lean_dec(v_unused_4375_);
v_unused_4376_ = lean_ctor_get(v_impl_4255_, 0);
lean_dec(v_unused_4376_);
v___x_4364_ = v_impl_4255_;
v_isShared_4365_ = v_isSharedCheck_4373_;
goto v_resetjp_4363_;
}
else
{
lean_inc(v_v_4362_);
lean_inc(v_k_4361_);
lean_dec(v_impl_4255_);
v___x_4364_ = lean_box(0);
v_isShared_4365_ = v_isSharedCheck_4373_;
goto v_resetjp_4363_;
}
v_resetjp_4363_:
{
lean_object* v___x_4366_; lean_object* v___x_4368_; 
v___x_4366_ = lean_unsigned_to_nat(3u);
if (v_isShared_4365_ == 0)
{
lean_ctor_set(v___x_4364_, 4, v_l_4331_);
lean_ctor_set(v___x_4364_, 2, v_v_4117_);
lean_ctor_set(v___x_4364_, 1, v_k_4116_);
lean_ctor_set(v___x_4364_, 0, v___x_4256_);
v___x_4368_ = v___x_4364_;
goto v_reusejp_4367_;
}
else
{
lean_object* v_reuseFailAlloc_4372_; 
v_reuseFailAlloc_4372_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4372_, 0, v___x_4256_);
lean_ctor_set(v_reuseFailAlloc_4372_, 1, v_k_4116_);
lean_ctor_set(v_reuseFailAlloc_4372_, 2, v_v_4117_);
lean_ctor_set(v_reuseFailAlloc_4372_, 3, v_l_4331_);
lean_ctor_set(v_reuseFailAlloc_4372_, 4, v_l_4331_);
v___x_4368_ = v_reuseFailAlloc_4372_;
goto v_reusejp_4367_;
}
v_reusejp_4367_:
{
lean_object* v___x_4370_; 
if (v_isShared_4122_ == 0)
{
lean_ctor_set(v___x_4121_, 4, v_r_4360_);
lean_ctor_set(v___x_4121_, 3, v___x_4368_);
lean_ctor_set(v___x_4121_, 2, v_v_4362_);
lean_ctor_set(v___x_4121_, 1, v_k_4361_);
lean_ctor_set(v___x_4121_, 0, v___x_4366_);
v___x_4370_ = v___x_4121_;
goto v_reusejp_4369_;
}
else
{
lean_object* v_reuseFailAlloc_4371_; 
v_reuseFailAlloc_4371_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4371_, 0, v___x_4366_);
lean_ctor_set(v_reuseFailAlloc_4371_, 1, v_k_4361_);
lean_ctor_set(v_reuseFailAlloc_4371_, 2, v_v_4362_);
lean_ctor_set(v_reuseFailAlloc_4371_, 3, v___x_4368_);
lean_ctor_set(v_reuseFailAlloc_4371_, 4, v_r_4360_);
v___x_4370_ = v_reuseFailAlloc_4371_;
goto v_reusejp_4369_;
}
v_reusejp_4369_:
{
return v___x_4370_;
}
}
}
}
else
{
lean_object* v___x_4377_; lean_object* v___x_4379_; 
v___x_4377_ = lean_unsigned_to_nat(2u);
if (v_isShared_4122_ == 0)
{
lean_ctor_set(v___x_4121_, 4, v_impl_4255_);
lean_ctor_set(v___x_4121_, 3, v_r_4360_);
lean_ctor_set(v___x_4121_, 0, v___x_4377_);
v___x_4379_ = v___x_4121_;
goto v_reusejp_4378_;
}
else
{
lean_object* v_reuseFailAlloc_4380_; 
v_reuseFailAlloc_4380_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4380_, 0, v___x_4377_);
lean_ctor_set(v_reuseFailAlloc_4380_, 1, v_k_4116_);
lean_ctor_set(v_reuseFailAlloc_4380_, 2, v_v_4117_);
lean_ctor_set(v_reuseFailAlloc_4380_, 3, v_r_4360_);
lean_ctor_set(v_reuseFailAlloc_4380_, 4, v_impl_4255_);
v___x_4379_ = v_reuseFailAlloc_4380_;
goto v_reusejp_4378_;
}
v_reusejp_4378_:
{
return v___x_4379_;
}
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___x_4382_; lean_object* v___x_4383_; 
v___x_4382_ = lean_unsigned_to_nat(1u);
v___x_4383_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4383_, 0, v___x_4382_);
lean_ctor_set(v___x_4383_, 1, v_k_4112_);
lean_ctor_set(v___x_4383_, 2, v_v_4113_);
lean_ctor_set(v___x_4383_, 3, v_t_4114_);
lean_ctor_set(v___x_4383_, 4, v_t_4114_);
return v___x_4383_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Level_collectMVars_spec__0___redArg(lean_object* v_k_4384_, lean_object* v_t_4385_){
_start:
{
if (!lean_is_scalar(v_t_4385_))
{
lean_object* v_k_4386_; lean_object* v_l_4387_; lean_object* v_r_4388_; uint8_t v___x_4389_; 
v_k_4386_ = lean_ctor_get(v_t_4385_, 1);
v_l_4387_ = lean_ctor_get(v_t_4385_, 3);
v_r_4388_ = lean_ctor_get(v_t_4385_, 4);
v___x_4389_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_4384_, v_k_4386_);
switch(v___x_4389_)
{
case 0:
{
v_t_4385_ = v_l_4387_;
goto _start;
}
case 1:
{
uint8_t v___x_4391_; 
v___x_4391_ = 1;
return v___x_4391_;
}
case 2:
{
v_t_4385_ = v_r_4388_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_4393_; 
v___x_4393_ = 0;
return v___x_4393_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Level_collectMVars_spec__0___redArg___boxed(lean_object* v_k_4394_, lean_object* v_t_4395_){
_start:
{
uint8_t v_res_4396_; lean_object* v_r_4397_; 
v_res_4396_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Level_collectMVars_spec__0___redArg(v_k_4394_, v_t_4395_);
lean_dec(v_t_4395_);
lean_dec(v_k_4394_);
v_r_4397_ = lean_box(v_res_4396_);
return v_r_4397_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_collectMVars(lean_object* v_u_4398_, lean_object* v_s_4399_){
_start:
{
lean_object* v_u_4401_; lean_object* v_v_4402_; 
switch(lean_obj_tag(v_u_4398_))
{
case 1:
{
lean_object* v_a_4405_; 
v_a_4405_ = lean_ctor_get(v_u_4398_, 0);
lean_inc(v_a_4405_);
lean_dec_ref_known(v_u_4398_, 1);
v_u_4398_ = v_a_4405_;
goto _start;
}
case 2:
{
lean_object* v_a_4407_; lean_object* v_a_4408_; 
v_a_4407_ = lean_ctor_get(v_u_4398_, 0);
lean_inc(v_a_4407_);
v_a_4408_ = lean_ctor_get(v_u_4398_, 1);
lean_inc(v_a_4408_);
lean_dec_ref_known(v_u_4398_, 2);
v_u_4401_ = v_a_4407_;
v_v_4402_ = v_a_4408_;
goto v___jp_4400_;
}
case 3:
{
lean_object* v_a_4409_; lean_object* v_a_4410_; 
v_a_4409_ = lean_ctor_get(v_u_4398_, 0);
lean_inc(v_a_4409_);
v_a_4410_ = lean_ctor_get(v_u_4398_, 1);
lean_inc(v_a_4410_);
lean_dec_ref_known(v_u_4398_, 2);
v_u_4401_ = v_a_4409_;
v_v_4402_ = v_a_4410_;
goto v___jp_4400_;
}
case 5:
{
lean_object* v_a_4411_; uint8_t v___x_4412_; 
v_a_4411_ = lean_ctor_get(v_u_4398_, 0);
lean_inc(v_a_4411_);
lean_dec_ref_known(v_u_4398_, 1);
v___x_4412_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Level_collectMVars_spec__0___redArg(v_a_4411_, v_s_4399_);
if (v___x_4412_ == 0)
{
lean_object* v___x_4413_; lean_object* v___x_4414_; 
v___x_4413_ = lean_box(0);
v___x_4414_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_collectMVars_spec__1___redArg(v_a_4411_, v___x_4413_, v_s_4399_);
return v___x_4414_;
}
else
{
lean_dec(v_a_4411_);
return v_s_4399_;
}
}
default: 
{
lean_dec(v_u_4398_);
return v_s_4399_;
}
}
v___jp_4400_:
{
lean_object* v___x_4403_; 
v___x_4403_ = l_Lean_Level_collectMVars(v_v_4402_, v_s_4399_);
v_u_4398_ = v_u_4401_;
v_s_4399_ = v___x_4403_;
goto _start;
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Level_collectMVars_spec__0(lean_object* v_00_u03b2_4415_, lean_object* v_k_4416_, lean_object* v_t_4417_){
_start:
{
uint8_t v___x_4418_; 
v___x_4418_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Level_collectMVars_spec__0___redArg(v_k_4416_, v_t_4417_);
return v___x_4418_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Level_collectMVars_spec__0___boxed(lean_object* v_00_u03b2_4419_, lean_object* v_k_4420_, lean_object* v_t_4421_){
_start:
{
uint8_t v_res_4422_; lean_object* v_r_4423_; 
v_res_4422_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Level_collectMVars_spec__0(v_00_u03b2_4419_, v_k_4420_, v_t_4421_);
lean_dec(v_t_4421_);
lean_dec(v_k_4420_);
v_r_4423_ = lean_box(v_res_4422_);
return v_r_4423_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_collectMVars_spec__1(lean_object* v_00_u03b2_4424_, lean_object* v_k_4425_, lean_object* v_v_4426_, lean_object* v_t_4427_, lean_object* v_hl_4428_){
_start:
{
lean_object* v___x_4429_; 
v___x_4429_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_collectMVars_spec__1___redArg(v_k_4425_, v_v_4426_, v_t_4427_);
return v___x_4429_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_find_x3f_visit(lean_object* v_p_4430_, lean_object* v_u_4431_){
_start:
{
lean_object* v_u_4433_; lean_object* v_v_4434_; lean_object* v___x_4437_; uint8_t v___x_4438_; 
lean_inc_ref(v_p_4430_);
lean_inc(v_u_4431_);
v___x_4437_ = lean_apply_1(v_p_4430_, v_u_4431_);
v___x_4438_ = lean_unbox(v___x_4437_);
if (v___x_4438_ == 0)
{
switch(lean_obj_tag(v_u_4431_))
{
case 1:
{
lean_object* v_a_4439_; 
v_a_4439_ = lean_ctor_get(v_u_4431_, 0);
lean_inc(v_a_4439_);
lean_dec_ref_known(v_u_4431_, 1);
v_u_4431_ = v_a_4439_;
goto _start;
}
case 2:
{
lean_object* v_a_4441_; lean_object* v_a_4442_; 
v_a_4441_ = lean_ctor_get(v_u_4431_, 0);
lean_inc(v_a_4441_);
v_a_4442_ = lean_ctor_get(v_u_4431_, 1);
lean_inc(v_a_4442_);
lean_dec_ref_known(v_u_4431_, 2);
v_u_4433_ = v_a_4441_;
v_v_4434_ = v_a_4442_;
goto v___jp_4432_;
}
case 3:
{
lean_object* v_a_4443_; lean_object* v_a_4444_; 
v_a_4443_ = lean_ctor_get(v_u_4431_, 0);
lean_inc(v_a_4443_);
v_a_4444_ = lean_ctor_get(v_u_4431_, 1);
lean_inc(v_a_4444_);
lean_dec_ref_known(v_u_4431_, 2);
v_u_4433_ = v_a_4443_;
v_v_4434_ = v_a_4444_;
goto v___jp_4432_;
}
default: 
{
lean_object* v___x_4445_; 
lean_dec(v_u_4431_);
lean_dec_ref(v_p_4430_);
v___x_4445_ = lean_box(0);
return v___x_4445_;
}
}
}
else
{
lean_object* v___x_4446_; 
lean_dec_ref(v_p_4430_);
v___x_4446_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4446_, 0, v_u_4431_);
return v___x_4446_;
}
v___jp_4432_:
{
lean_object* v___x_4435_; 
lean_inc_ref(v_p_4430_);
v___x_4435_ = l___private_Lean_Level_0__Lean_Level_find_x3f_visit(v_p_4430_, v_u_4433_);
if (!lean_is_scalar(v___x_4435_))
{
lean_dec(v_v_4434_);
lean_dec_ref(v_p_4430_);
return v___x_4435_;
}
else
{
v_u_4431_ = v_v_4434_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_find_x3f(lean_object* v_u_4447_, lean_object* v_p_4448_){
_start:
{
lean_object* v___x_4449_; 
v___x_4449_ = l___private_Lean_Level_0__Lean_Level_find_x3f_visit(v_p_4448_, v_u_4447_);
return v___x_4449_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_any(lean_object* v_u_4450_, lean_object* v_p_4451_){
_start:
{
lean_object* v___x_4452_; 
v___x_4452_ = l___private_Lean_Level_0__Lean_Level_find_x3f_visit(v_p_4451_, v_u_4450_);
if (!lean_is_scalar(v___x_4452_))
{
uint8_t v___x_4454_; 
lean_dec_ref_known(v___x_4452_, 1);
v___x_4454_ = 1;
return v___x_4454_;
}
else
{
uint8_t v___x_4453_; 
v___x_4453_ = 0;
return v___x_4453_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_any___boxed(lean_object* v_u_4455_, lean_object* v_p_4456_){
_start:
{
uint8_t v_res_4457_; lean_object* v_r_4458_; 
v_res_4457_ = l_Lean_Level_any(v_u_4455_, v_p_4456_);
v_r_4458_ = lean_box(v_res_4457_);
return v_r_4458_;
}
}
LEAN_EXPORT lean_object* l_Lean_Nat_toLevel(lean_object* v_n_4459_){
_start:
{
lean_object* v___x_4460_; 
v___x_4460_ = l_Lean_Level_ofNat(v_n_4459_);
return v___x_4460_;
}
}
LEAN_EXPORT lean_object* l_Lean_Nat_toLevel___boxed(lean_object* v_n_4461_){
_start:
{
lean_object* v_res_4462_; 
v_res_4462_ = l_Lean_Nat_toLevel(v_n_4461_);
lean_dec(v_n_4461_);
return v_res_4462_;
}
}
lean_object* runtime_initialize_Init_Data_Array_QSort(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_PersistentHashSet(uint8_t builtin);
lean_object* runtime_initialize_Lean_Hygiene(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Option_Coe(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Internal_Linear(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Level(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Array_QSort(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_PersistentHashSet(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Hygiene(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Option_Coe(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Internal_Linear(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_instInhabitedData___aux__1 = _init_l_Lean_instInhabitedData___aux__1();
l_Lean_instInhabitedData = _init_l_Lean_instInhabitedData();
l_Lean_instInhabitedLevelMVarId_default = _init_l_Lean_instInhabitedLevelMVarId_default();
lean_mark_persistent(l_Lean_instInhabitedLevelMVarId_default);
l_Lean_instInhabitedLevelMVarId = _init_l_Lean_instInhabitedLevelMVarId();
lean_mark_persistent(l_Lean_instInhabitedLevelMVarId);
l_Lean_instInhabitedLMVarIdSet___aux__1 = _init_l_Lean_instInhabitedLMVarIdSet___aux__1();
lean_mark_persistent(l_Lean_instInhabitedLMVarIdSet___aux__1);
l_Lean_instInhabitedLMVarIdSet = _init_l_Lean_instInhabitedLMVarIdSet();
lean_mark_persistent(l_Lean_instInhabitedLMVarIdSet);
l_Lean_instEmptyCollectionLMVarIdSet___aux__1 = _init_l_Lean_instEmptyCollectionLMVarIdSet___aux__1();
lean_mark_persistent(l_Lean_instEmptyCollectionLMVarIdSet___aux__1);
l_Lean_instEmptyCollectionLMVarIdSet = _init_l_Lean_instEmptyCollectionLMVarIdSet();
lean_mark_persistent(l_Lean_instEmptyCollectionLMVarIdSet);
l_Lean_Level_zero___override = _init_l_Lean_Level_zero___override();
lean_mark_persistent(l_Lean_Level_zero___override);
l_Lean_instInhabitedLevel_default = _init_l_Lean_instInhabitedLevel_default();
lean_mark_persistent(l_Lean_instInhabitedLevel_default);
l_Lean_instInhabitedLevel = _init_l_Lean_instInhabitedLevel();
lean_mark_persistent(l_Lean_instInhabitedLevel);
l_Lean_levelZero = _init_l_Lean_levelZero();
lean_mark_persistent(l_Lean_levelZero);
l_Lean_Level_one = _init_l_Lean_Level_one();
lean_mark_persistent(l_Lean_Level_one);
l_Lean_levelOne = _init_l_Lean_levelOne();
lean_mark_persistent(l_Lean_levelOne);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Level(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Array_QSort(uint8_t builtin);
lean_object* initialize_Lean_Data_PersistentHashSet(uint8_t builtin);
lean_object* initialize_Lean_Hygiene(uint8_t builtin);
lean_object* initialize_Init_Data_Option_Coe(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Internal_Linear(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Level(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Array_QSort(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_PersistentHashSet(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Hygiene(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Option_Coe(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Internal_Linear(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Level(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Level(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Level(builtin);
}
#ifdef __cplusplus
}
#endif
