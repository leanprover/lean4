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
lean_object* lean_string_length(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_Name_reprPrec(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t l_List_compareLex___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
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
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fswap(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_lt(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Level_normalize___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Level_normalize___closed__0 = (const lean_object*)&l_Lean_Level_normalize___closed__0_value;
static const lean_string_object l_Lean_Level_normalize___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_Level_normalize___closed__2 = (const lean_object*)&l_Lean_Level_normalize___closed__2_value;
static const lean_string_object l_Lean_Level_normalize___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lean.Level.normalize"};
static const lean_object* l_Lean_Level_normalize___closed__1 = (const lean_object*)&l_Lean_Level_normalize___closed__1_value;
static lean_once_cell_t l_Lean_Level_normalize___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Level_normalize___closed__3;
LEAN_EXPORT lean_object* l_Lean_Level_normalize(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_getMaxArgsAux___at___00Lean_Level_normalize_spec__0(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_getMaxArgsAux___at___00Lean_Level_normalize_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_normalize___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Level_instantiateParams(lean_object*, lean_object*, lean_object*);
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
default: 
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
default: 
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
default: 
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
default: 
{
lean_object* v___x_920_; 
v___x_920_ = lean_unsigned_to_nat(2u);
return v___x_920_;
}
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1_spec__1___redArg(lean_object* v_hi_1119_, lean_object* v_pivot_1120_, lean_object* v_as_1121_, lean_object* v_i_1122_, lean_object* v_k_1123_){
_start:
{
uint8_t v___x_1124_; 
v___x_1124_ = lean_nat_dec_lt(v_k_1123_, v_hi_1119_);
if (v___x_1124_ == 0)
{
lean_object* v___x_1125_; lean_object* v___x_1126_; 
lean_dec(v_k_1123_);
v___x_1125_ = lean_array_fswap(v_as_1121_, v_i_1122_, v_hi_1119_);
v___x_1126_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1126_, 0, v_i_1122_);
lean_ctor_set(v___x_1126_, 1, v___x_1125_);
return v___x_1126_;
}
else
{
lean_object* v___x_1127_; uint8_t v___x_1128_; 
v___x_1127_ = lean_array_fget_borrowed(v_as_1121_, v_k_1123_);
v___x_1128_ = l_Lean_Level_normLt(v___x_1127_, v_pivot_1120_);
if (v___x_1128_ == 0)
{
lean_object* v___x_1129_; lean_object* v___x_1130_; 
v___x_1129_ = lean_unsigned_to_nat(1u);
v___x_1130_ = lean_nat_add(v_k_1123_, v___x_1129_);
lean_dec(v_k_1123_);
v_k_1123_ = v___x_1130_;
goto _start;
}
else
{
lean_object* v___x_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; lean_object* v___x_1135_; 
v___x_1132_ = lean_array_fswap(v_as_1121_, v_i_1122_, v_k_1123_);
v___x_1133_ = lean_unsigned_to_nat(1u);
v___x_1134_ = lean_nat_add(v_i_1122_, v___x_1133_);
lean_dec(v_i_1122_);
v___x_1135_ = lean_nat_add(v_k_1123_, v___x_1133_);
lean_dec(v_k_1123_);
v_as_1121_ = v___x_1132_;
v_i_1122_ = v___x_1134_;
v_k_1123_ = v___x_1135_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1_spec__1___redArg___boxed(lean_object* v_hi_1137_, lean_object* v_pivot_1138_, lean_object* v_as_1139_, lean_object* v_i_1140_, lean_object* v_k_1141_){
_start:
{
lean_object* v_res_1142_; 
v_res_1142_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1_spec__1___redArg(v_hi_1137_, v_pivot_1138_, v_as_1139_, v_i_1140_, v_k_1141_);
lean_dec(v_pivot_1138_);
lean_dec(v_hi_1137_);
return v_res_1142_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1___redArg(lean_object* v_n_1143_, lean_object* v_as_1144_, lean_object* v_lo_1145_, lean_object* v_hi_1146_){
_start:
{
lean_object* v___y_1148_; uint8_t v___x_1158_; 
v___x_1158_ = lean_nat_dec_lt(v_lo_1145_, v_hi_1146_);
if (v___x_1158_ == 0)
{
lean_dec(v_lo_1145_);
return v_as_1144_;
}
else
{
lean_object* v___x_1159_; lean_object* v___x_1160_; lean_object* v_mid_1161_; lean_object* v___y_1163_; lean_object* v___y_1169_; lean_object* v___x_1174_; lean_object* v___x_1175_; uint8_t v___x_1176_; 
v___x_1159_ = lean_nat_add(v_lo_1145_, v_hi_1146_);
v___x_1160_ = lean_unsigned_to_nat(1u);
v_mid_1161_ = lean_nat_shiftr(v___x_1159_, v___x_1160_);
lean_dec(v___x_1159_);
v___x_1174_ = lean_array_fget_borrowed(v_as_1144_, v_mid_1161_);
v___x_1175_ = lean_array_fget_borrowed(v_as_1144_, v_lo_1145_);
v___x_1176_ = l_Lean_Level_normLt(v___x_1174_, v___x_1175_);
if (v___x_1176_ == 0)
{
v___y_1169_ = v_as_1144_;
goto v___jp_1168_;
}
else
{
lean_object* v___x_1177_; 
v___x_1177_ = lean_array_fswap(v_as_1144_, v_lo_1145_, v_mid_1161_);
v___y_1169_ = v___x_1177_;
goto v___jp_1168_;
}
v___jp_1162_:
{
lean_object* v___x_1164_; lean_object* v___x_1165_; uint8_t v___x_1166_; 
v___x_1164_ = lean_array_fget_borrowed(v___y_1163_, v_mid_1161_);
v___x_1165_ = lean_array_fget_borrowed(v___y_1163_, v_hi_1146_);
v___x_1166_ = l_Lean_Level_normLt(v___x_1164_, v___x_1165_);
if (v___x_1166_ == 0)
{
lean_dec(v_mid_1161_);
v___y_1148_ = v___y_1163_;
goto v___jp_1147_;
}
else
{
lean_object* v___x_1167_; 
v___x_1167_ = lean_array_fswap(v___y_1163_, v_mid_1161_, v_hi_1146_);
lean_dec(v_mid_1161_);
v___y_1148_ = v___x_1167_;
goto v___jp_1147_;
}
}
v___jp_1168_:
{
lean_object* v___x_1170_; lean_object* v___x_1171_; uint8_t v___x_1172_; 
v___x_1170_ = lean_array_fget_borrowed(v___y_1169_, v_hi_1146_);
v___x_1171_ = lean_array_fget_borrowed(v___y_1169_, v_lo_1145_);
v___x_1172_ = l_Lean_Level_normLt(v___x_1170_, v___x_1171_);
if (v___x_1172_ == 0)
{
v___y_1163_ = v___y_1169_;
goto v___jp_1162_;
}
else
{
lean_object* v___x_1173_; 
v___x_1173_ = lean_array_fswap(v___y_1169_, v_lo_1145_, v_hi_1146_);
v___y_1163_ = v___x_1173_;
goto v___jp_1162_;
}
}
}
v___jp_1147_:
{
lean_object* v_pivot_1149_; lean_object* v___x_1150_; lean_object* v_fst_1151_; lean_object* v_snd_1152_; uint8_t v___x_1153_; 
v_pivot_1149_ = lean_array_fget(v___y_1148_, v_hi_1146_);
lean_inc_n(v_lo_1145_, 2);
v___x_1150_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1_spec__1___redArg(v_hi_1146_, v_pivot_1149_, v___y_1148_, v_lo_1145_, v_lo_1145_);
lean_dec(v_pivot_1149_);
v_fst_1151_ = lean_ctor_get(v___x_1150_, 0);
lean_inc(v_fst_1151_);
v_snd_1152_ = lean_ctor_get(v___x_1150_, 1);
lean_inc(v_snd_1152_);
lean_dec_ref(v___x_1150_);
v___x_1153_ = lean_nat_dec_le(v_hi_1146_, v_fst_1151_);
if (v___x_1153_ == 0)
{
lean_object* v___x_1154_; lean_object* v___x_1155_; lean_object* v___x_1156_; 
v___x_1154_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1___redArg(v_n_1143_, v_snd_1152_, v_lo_1145_, v_fst_1151_);
v___x_1155_ = lean_unsigned_to_nat(1u);
v___x_1156_ = lean_nat_add(v_fst_1151_, v___x_1155_);
lean_dec(v_fst_1151_);
v_as_1144_ = v___x_1154_;
v_lo_1145_ = v___x_1156_;
goto _start;
}
else
{
lean_dec(v_fst_1151_);
lean_dec(v_lo_1145_);
return v_snd_1152_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1___redArg___boxed(lean_object* v_n_1178_, lean_object* v_as_1179_, lean_object* v_lo_1180_, lean_object* v_hi_1181_){
_start:
{
lean_object* v_res_1182_; 
v_res_1182_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1___redArg(v_n_1178_, v_as_1179_, v_lo_1180_, v_hi_1181_);
lean_dec(v_hi_1181_);
lean_dec(v_n_1178_);
return v_res_1182_;
}
}
static lean_object* _init_l_Lean_Level_normalize___closed__3(void){
_start:
{
lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; lean_object* v___x_1191_; lean_object* v___x_1192_; 
v___x_1187_ = ((lean_object*)(l_Lean_Level_normalize___closed__2));
v___x_1188_ = lean_unsigned_to_nat(11u);
v___x_1189_ = lean_unsigned_to_nat(403u);
v___x_1190_ = ((lean_object*)(l_Lean_Level_normalize___closed__1));
v___x_1191_ = ((lean_object*)(l_Lean_Level_mvarId_x21___closed__0));
v___x_1192_ = l_mkPanicMessageWithDecl(v___x_1191_, v___x_1190_, v___x_1189_, v___x_1188_, v___x_1187_);
return v___x_1192_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_normalize(lean_object* v_l_1193_){
_start:
{
uint8_t v___x_1194_; 
v___x_1194_ = l_Lean_Level_isAlreadyNormalizedCheap(v_l_1193_);
if (v___x_1194_ == 0)
{
lean_object* v_k_1195_; lean_object* v_u_1196_; 
v_k_1195_ = l_Lean_Level_getOffset(v_l_1193_);
v_u_1196_ = l_Lean_Level_getLevelOffset(v_l_1193_);
switch(lean_obj_tag(v_u_1196_))
{
case 2:
{
lean_object* v_a_1197_; lean_object* v_a_1198_; lean_object* v___x_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; lean_object* v_lvls_1202_; lean_object* v_lvls_1203_; lean_object* v___x_1204_; lean_object* v___y_1206_; lean_object* v___y_1207_; lean_object* v___y_1214_; lean_object* v___x_1218_; lean_object* v___y_1220_; lean_object* v___y_1221_; uint8_t v___x_1223_; 
v_a_1197_ = lean_ctor_get(v_u_1196_, 0);
lean_inc(v_a_1197_);
v_a_1198_ = lean_ctor_get(v_u_1196_, 1);
lean_inc(v_a_1198_);
lean_dec_ref_known(v_u_1196_, 2);
v___x_1199_ = lean_box(0);
v___x_1200_ = lean_unsigned_to_nat(0u);
v___x_1201_ = ((lean_object*)(l_Lean_Level_normalize___closed__0));
v_lvls_1202_ = l___private_Lean_Level_0__Lean_Level_getMaxArgsAux___at___00Lean_Level_normalize_spec__0(v_a_1197_, v___x_1194_, v___x_1201_);
v_lvls_1203_ = l___private_Lean_Level_0__Lean_Level_getMaxArgsAux___at___00Lean_Level_normalize_spec__0(v_a_1198_, v___x_1194_, v_lvls_1202_);
v___x_1204_ = lean_unsigned_to_nat(1u);
v___x_1218_ = lean_array_get_size(v_lvls_1203_);
v___x_1223_ = lean_nat_dec_eq(v___x_1218_, v___x_1200_);
if (v___x_1223_ == 0)
{
lean_object* v___x_1224_; lean_object* v___y_1226_; uint8_t v___x_1228_; 
v___x_1224_ = lean_nat_sub(v___x_1218_, v___x_1204_);
v___x_1228_ = lean_nat_dec_le(v___x_1200_, v___x_1224_);
if (v___x_1228_ == 0)
{
lean_inc(v___x_1224_);
v___y_1226_ = v___x_1224_;
goto v___jp_1225_;
}
else
{
v___y_1226_ = v___x_1200_;
goto v___jp_1225_;
}
v___jp_1225_:
{
uint8_t v___x_1227_; 
v___x_1227_ = lean_nat_dec_le(v___y_1226_, v___x_1224_);
if (v___x_1227_ == 0)
{
lean_dec(v___x_1224_);
lean_inc(v___y_1226_);
v___y_1220_ = v___y_1226_;
v___y_1221_ = v___y_1226_;
goto v___jp_1219_;
}
else
{
v___y_1220_ = v___y_1226_;
v___y_1221_ = v___x_1224_;
goto v___jp_1219_;
}
}
}
else
{
v___y_1214_ = v_lvls_1203_;
goto v___jp_1213_;
}
v___jp_1205_:
{
lean_object* v_lvl_u2081_1208_; lean_object* v_prev_1209_; lean_object* v_prevK_1210_; lean_object* v___x_1211_; lean_object* v___x_1212_; 
v_lvl_u2081_1208_ = lean_array_get_borrowed(v___x_1199_, v___y_1206_, v___y_1207_);
v_prev_1209_ = l_Lean_Level_getLevelOffset(v_lvl_u2081_1208_);
v_prevK_1210_ = l_Lean_Level_getOffset(v_lvl_u2081_1208_);
v___x_1211_ = lean_nat_add(v___y_1207_, v___x_1204_);
lean_dec(v___y_1207_);
v___x_1212_ = l___private_Lean_Level_0__Lean_Level_mkMaxAux(v___y_1206_, v_k_1195_, v___x_1211_, v_prev_1209_, v_prevK_1210_, v___x_1199_);
lean_dec(v_k_1195_);
lean_dec_ref(v___y_1206_);
return v___x_1212_;
}
v___jp_1213_:
{
lean_object* v_firstNonExplicit_1215_; uint8_t v___x_1216_; 
v_firstNonExplicit_1215_ = l___private_Lean_Level_0__Lean_Level_skipExplicit(v___y_1214_, v___x_1200_);
lean_inc(v_firstNonExplicit_1215_);
v___x_1216_ = l___private_Lean_Level_0__Lean_Level_isExplicitSubsumed(v___y_1214_, v_firstNonExplicit_1215_);
if (v___x_1216_ == 0)
{
lean_object* v___x_1217_; 
v___x_1217_ = lean_nat_sub(v_firstNonExplicit_1215_, v___x_1204_);
lean_dec(v_firstNonExplicit_1215_);
v___y_1206_ = v___y_1214_;
v___y_1207_ = v___x_1217_;
goto v___jp_1205_;
}
else
{
v___y_1206_ = v___y_1214_;
v___y_1207_ = v_firstNonExplicit_1215_;
goto v___jp_1205_;
}
}
v___jp_1219_:
{
lean_object* v___x_1222_; 
v___x_1222_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1___redArg(v___x_1218_, v_lvls_1203_, v___y_1220_, v___y_1221_);
lean_dec(v___y_1221_);
v___y_1214_ = v___x_1222_;
goto v___jp_1213_;
}
}
case 3:
{
lean_object* v_a_1229_; lean_object* v_a_1230_; uint8_t v___x_1231_; 
v_a_1229_ = lean_ctor_get(v_u_1196_, 0);
lean_inc(v_a_1229_);
v_a_1230_ = lean_ctor_get(v_u_1196_, 1);
lean_inc(v_a_1230_);
lean_dec_ref_known(v_u_1196_, 2);
v___x_1231_ = l_Lean_Level_isNeverZero(v_a_1230_);
if (v___x_1231_ == 0)
{
lean_object* v_l_u2081_1232_; lean_object* v_l_u2082_1233_; lean_object* v___x_1234_; lean_object* v___x_1235_; 
v_l_u2081_1232_ = l_Lean_Level_normalize(v_a_1229_);
lean_dec(v_a_1229_);
v_l_u2082_1233_ = l_Lean_Level_normalize(v_a_1230_);
lean_dec(v_a_1230_);
v___x_1234_ = l___private_Lean_Level_0__Lean_Level_mkIMaxAux(v_l_u2081_1232_, v_l_u2082_1233_);
v___x_1235_ = l_Lean_Level_addOffsetAux(v_k_1195_, v___x_1234_);
return v___x_1235_;
}
else
{
lean_object* v___x_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; 
v___x_1236_ = l_Lean_Level_max___override(v_a_1229_, v_a_1230_);
v___x_1237_ = l_Lean_Level_normalize(v___x_1236_);
lean_dec(v___x_1236_);
v___x_1238_ = l_Lean_Level_addOffsetAux(v_k_1195_, v___x_1237_);
return v___x_1238_;
}
}
default: 
{
lean_object* v___x_1239_; lean_object* v___x_1240_; 
lean_dec(v_u_1196_);
lean_dec(v_k_1195_);
v___x_1239_ = lean_obj_once(&l_Lean_Level_normalize___closed__3, &l_Lean_Level_normalize___closed__3_once, _init_l_Lean_Level_normalize___closed__3);
v___x_1240_ = l_panic___at___00Lean_Level_normalize_spec__2(v___x_1239_);
return v___x_1240_;
}
}
}
else
{
lean_inc(v_l_1193_);
return v_l_1193_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_getMaxArgsAux___at___00Lean_Level_normalize_spec__0(lean_object* v_x_1241_, uint8_t v_x_1242_, lean_object* v_x_1243_){
_start:
{
if (lean_obj_tag(v_x_1241_) == 2)
{
lean_object* v_a_1244_; lean_object* v_a_1245_; lean_object* v___x_1246_; 
v_a_1244_ = lean_ctor_get(v_x_1241_, 0);
lean_inc(v_a_1244_);
v_a_1245_ = lean_ctor_get(v_x_1241_, 1);
lean_inc(v_a_1245_);
lean_dec_ref_known(v_x_1241_, 2);
v___x_1246_ = l___private_Lean_Level_0__Lean_Level_getMaxArgsAux___at___00Lean_Level_normalize_spec__0(v_a_1244_, v_x_1242_, v_x_1243_);
v_x_1241_ = v_a_1245_;
v_x_1243_ = v___x_1246_;
goto _start;
}
else
{
if (v_x_1242_ == 0)
{
lean_object* v___x_1248_; uint8_t v___x_1249_; 
v___x_1248_ = l_Lean_Level_normalize(v_x_1241_);
lean_dec(v_x_1241_);
v___x_1249_ = 1;
v_x_1241_ = v___x_1248_;
v_x_1242_ = v___x_1249_;
goto _start;
}
else
{
lean_object* v___x_1251_; 
v___x_1251_ = lean_array_push(v_x_1243_, v_x_1241_);
return v___x_1251_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_getMaxArgsAux___at___00Lean_Level_normalize_spec__0___boxed(lean_object* v_x_1252_, lean_object* v_x_1253_, lean_object* v_x_1254_){
_start:
{
uint8_t v_x_483__boxed_1255_; lean_object* v_res_1256_; 
v_x_483__boxed_1255_ = lean_unbox(v_x_1253_);
v_res_1256_ = l___private_Lean_Level_0__Lean_Level_getMaxArgsAux___at___00Lean_Level_normalize_spec__0(v_x_1252_, v_x_483__boxed_1255_, v_x_1254_);
return v_res_1256_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_normalize___boxed(lean_object* v_l_1257_){
_start:
{
lean_object* v_res_1258_; 
v_res_1258_ = l_Lean_Level_normalize(v_l_1257_);
lean_dec(v_l_1257_);
return v_res_1258_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1(lean_object* v_n_1259_, lean_object* v_as_1260_, lean_object* v_lo_1261_, lean_object* v_hi_1262_, lean_object* v_w_1263_, lean_object* v_hlo_1264_, lean_object* v_hhi_1265_){
_start:
{
lean_object* v___x_1266_; 
v___x_1266_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1___redArg(v_n_1259_, v_as_1260_, v_lo_1261_, v_hi_1262_);
return v___x_1266_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1___boxed(lean_object* v_n_1267_, lean_object* v_as_1268_, lean_object* v_lo_1269_, lean_object* v_hi_1270_, lean_object* v_w_1271_, lean_object* v_hlo_1272_, lean_object* v_hhi_1273_){
_start:
{
lean_object* v_res_1274_; 
v_res_1274_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1(v_n_1267_, v_as_1268_, v_lo_1269_, v_hi_1270_, v_w_1271_, v_hlo_1272_, v_hhi_1273_);
lean_dec(v_hi_1270_);
lean_dec(v_n_1267_);
return v_res_1274_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1_spec__1(lean_object* v_n_1275_, lean_object* v_lo_1276_, lean_object* v_hi_1277_, lean_object* v_hhi_1278_, lean_object* v_pivot_1279_, lean_object* v_as_1280_, lean_object* v_i_1281_, lean_object* v_k_1282_, lean_object* v_ilo_1283_, lean_object* v_ik_1284_, lean_object* v_w_1285_){
_start:
{
lean_object* v___x_1286_; 
v___x_1286_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1_spec__1___redArg(v_hi_1277_, v_pivot_1279_, v_as_1280_, v_i_1281_, v_k_1282_);
return v___x_1286_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1_spec__1___boxed(lean_object* v_n_1287_, lean_object* v_lo_1288_, lean_object* v_hi_1289_, lean_object* v_hhi_1290_, lean_object* v_pivot_1291_, lean_object* v_as_1292_, lean_object* v_i_1293_, lean_object* v_k_1294_, lean_object* v_ilo_1295_, lean_object* v_ik_1296_, lean_object* v_w_1297_){
_start:
{
lean_object* v_res_1298_; 
v_res_1298_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1_spec__1(v_n_1287_, v_lo_1288_, v_hi_1289_, v_hhi_1290_, v_pivot_1291_, v_as_1292_, v_i_1293_, v_k_1294_, v_ilo_1295_, v_ik_1296_, v_w_1297_);
lean_dec(v_pivot_1291_);
lean_dec(v_hi_1289_);
lean_dec(v_lo_1288_);
lean_dec(v_n_1287_);
return v_res_1298_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_instBEqVarNode_beq(lean_object* v_x_1301_, lean_object* v_x_1302_){
_start:
{
lean_object* v_var_1303_; lean_object* v_offset_1304_; lean_object* v_var_1305_; lean_object* v_offset_1306_; uint8_t v___x_1307_; 
v_var_1303_ = lean_ctor_get(v_x_1301_, 0);
v_offset_1304_ = lean_ctor_get(v_x_1301_, 1);
v_var_1305_ = lean_ctor_get(v_x_1302_, 0);
v_offset_1306_ = lean_ctor_get(v_x_1302_, 1);
v___x_1307_ = lean_name_eq(v_var_1303_, v_var_1305_);
if (v___x_1307_ == 0)
{
return v___x_1307_;
}
else
{
uint8_t v___x_1308_; 
v___x_1308_ = lean_nat_dec_eq(v_offset_1304_, v_offset_1306_);
return v___x_1308_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instBEqVarNode_beq___boxed(lean_object* v_x_1309_, lean_object* v_x_1310_){
_start:
{
uint8_t v_res_1311_; lean_object* v_r_1312_; 
v_res_1311_ = l_Lean_Level_Canonical_instBEqVarNode_beq(v_x_1309_, v_x_1310_);
lean_dec_ref(v_x_1310_);
lean_dec_ref(v_x_1309_);
v_r_1312_ = lean_box(v_res_1311_);
return v_r_1312_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_instOrdVarNode_ord(lean_object* v_x_1315_, lean_object* v_x_1316_){
_start:
{
lean_object* v_var_1317_; lean_object* v_offset_1318_; lean_object* v_var_1319_; lean_object* v_offset_1320_; uint8_t v___x_1321_; 
v_var_1317_ = lean_ctor_get(v_x_1315_, 0);
v_offset_1318_ = lean_ctor_get(v_x_1315_, 1);
v_var_1319_ = lean_ctor_get(v_x_1316_, 0);
v_offset_1320_ = lean_ctor_get(v_x_1316_, 1);
v___x_1321_ = l_Lean_Name_cmp(v_var_1317_, v_var_1319_);
if (v___x_1321_ == 1)
{
uint8_t v___x_1322_; 
v___x_1322_ = lean_nat_dec_lt(v_offset_1318_, v_offset_1320_);
if (v___x_1322_ == 0)
{
uint8_t v___x_1323_; 
v___x_1323_ = lean_nat_dec_eq(v_offset_1318_, v_offset_1320_);
if (v___x_1323_ == 0)
{
uint8_t v___x_1324_; 
v___x_1324_ = 2;
return v___x_1324_;
}
else
{
return v___x_1321_;
}
}
else
{
uint8_t v___x_1325_; 
v___x_1325_ = 0;
return v___x_1325_;
}
}
else
{
return v___x_1321_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instOrdVarNode_ord___boxed(lean_object* v_x_1326_, lean_object* v_x_1327_){
_start:
{
uint8_t v_res_1328_; lean_object* v_r_1329_; 
v_res_1328_ = l_Lean_Level_Canonical_instOrdVarNode_ord(v_x_1326_, v_x_1327_);
lean_dec_ref(v_x_1327_);
lean_dec_ref(v_x_1326_);
v_r_1329_ = lean_box(v_res_1328_);
return v_r_1329_;
}
}
static lean_object* _init_l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__4(void){
_start:
{
lean_object* v___x_1341_; lean_object* v___x_1342_; 
v___x_1341_ = lean_unsigned_to_nat(7u);
v___x_1342_ = lean_nat_to_int(v___x_1341_);
return v___x_1342_;
}
}
static lean_object* _init_l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__9(void){
_start:
{
lean_object* v___x_1349_; lean_object* v___x_1350_; 
v___x_1349_ = lean_unsigned_to_nat(10u);
v___x_1350_ = lean_nat_to_int(v___x_1349_);
return v___x_1350_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instReprVarNode_repr___redArg(lean_object* v_x_1351_){
_start:
{
lean_object* v_var_1352_; lean_object* v_offset_1353_; lean_object* v___x_1355_; uint8_t v_isShared_1356_; uint8_t v_isSharedCheck_1388_; 
v_var_1352_ = lean_ctor_get(v_x_1351_, 0);
v_offset_1353_ = lean_ctor_get(v_x_1351_, 1);
v_isSharedCheck_1388_ = !lean_is_exclusive(v_x_1351_);
if (v_isSharedCheck_1388_ == 0)
{
v___x_1355_ = v_x_1351_;
v_isShared_1356_ = v_isSharedCheck_1388_;
goto v_resetjp_1354_;
}
else
{
lean_inc(v_offset_1353_);
lean_inc(v_var_1352_);
lean_dec(v_x_1351_);
v___x_1355_ = lean_box(0);
v_isShared_1356_ = v_isSharedCheck_1388_;
goto v_resetjp_1354_;
}
v_resetjp_1354_:
{
lean_object* v___x_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1363_; 
v___x_1357_ = ((lean_object*)(l_Lean_instReprLevelMVarId_repr___redArg___closed__5));
v___x_1358_ = ((lean_object*)(l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__3));
v___x_1359_ = lean_obj_once(&l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__4, &l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__4_once, _init_l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__4);
v___x_1360_ = lean_unsigned_to_nat(0u);
v___x_1361_ = l_Lean_Name_reprPrec(v_var_1352_, v___x_1360_);
if (v_isShared_1356_ == 0)
{
lean_ctor_set_tag(v___x_1355_, 4);
lean_ctor_set(v___x_1355_, 1, v___x_1361_);
lean_ctor_set(v___x_1355_, 0, v___x_1359_);
v___x_1363_ = v___x_1355_;
goto v_reusejp_1362_;
}
else
{
lean_object* v_reuseFailAlloc_1387_; 
v_reuseFailAlloc_1387_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1387_, 0, v___x_1359_);
lean_ctor_set(v_reuseFailAlloc_1387_, 1, v___x_1361_);
v___x_1363_ = v_reuseFailAlloc_1387_;
goto v_reusejp_1362_;
}
v_reusejp_1362_:
{
uint8_t v___x_1364_; lean_object* v___x_1365_; lean_object* v___x_1366_; lean_object* v___x_1367_; lean_object* v___x_1368_; lean_object* v___x_1369_; lean_object* v___x_1370_; lean_object* v___x_1371_; lean_object* v___x_1372_; lean_object* v___x_1373_; lean_object* v___x_1374_; lean_object* v___x_1375_; lean_object* v___x_1376_; lean_object* v___x_1377_; lean_object* v___x_1378_; lean_object* v___x_1379_; lean_object* v___x_1380_; lean_object* v___x_1381_; lean_object* v___x_1382_; lean_object* v___x_1383_; lean_object* v___x_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; 
v___x_1364_ = 0;
v___x_1365_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1365_, 0, v___x_1363_);
lean_ctor_set_uint8(v___x_1365_, sizeof(void*)*1, v___x_1364_);
v___x_1366_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1366_, 0, v___x_1358_);
lean_ctor_set(v___x_1366_, 1, v___x_1365_);
v___x_1367_ = ((lean_object*)(l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__6));
v___x_1368_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1368_, 0, v___x_1366_);
lean_ctor_set(v___x_1368_, 1, v___x_1367_);
v___x_1369_ = lean_box(1);
v___x_1370_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1370_, 0, v___x_1368_);
lean_ctor_set(v___x_1370_, 1, v___x_1369_);
v___x_1371_ = ((lean_object*)(l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__8));
v___x_1372_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1372_, 0, v___x_1370_);
lean_ctor_set(v___x_1372_, 1, v___x_1371_);
v___x_1373_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1373_, 0, v___x_1372_);
lean_ctor_set(v___x_1373_, 1, v___x_1357_);
v___x_1374_ = lean_obj_once(&l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__9, &l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__9_once, _init_l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__9);
v___x_1375_ = l_Nat_reprFast(v_offset_1353_);
lean_dec(v_offset_1353_);
v___x_1376_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1376_, 0, v___x_1375_);
v___x_1377_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1377_, 0, v___x_1374_);
lean_ctor_set(v___x_1377_, 1, v___x_1376_);
v___x_1378_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1378_, 0, v___x_1377_);
lean_ctor_set_uint8(v___x_1378_, sizeof(void*)*1, v___x_1364_);
v___x_1379_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1379_, 0, v___x_1373_);
lean_ctor_set(v___x_1379_, 1, v___x_1378_);
v___x_1380_ = lean_obj_once(&l_Lean_instReprLevelMVarId_repr___redArg___closed__10, &l_Lean_instReprLevelMVarId_repr___redArg___closed__10_once, _init_l_Lean_instReprLevelMVarId_repr___redArg___closed__10);
v___x_1381_ = ((lean_object*)(l_Lean_instReprLevelMVarId_repr___redArg___closed__11));
v___x_1382_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1382_, 0, v___x_1381_);
lean_ctor_set(v___x_1382_, 1, v___x_1379_);
v___x_1383_ = ((lean_object*)(l_Lean_instReprLevelMVarId_repr___redArg___closed__12));
v___x_1384_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1384_, 0, v___x_1382_);
lean_ctor_set(v___x_1384_, 1, v___x_1383_);
v___x_1385_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1385_, 0, v___x_1380_);
lean_ctor_set(v___x_1385_, 1, v___x_1384_);
v___x_1386_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1386_, 0, v___x_1385_);
lean_ctor_set_uint8(v___x_1386_, sizeof(void*)*1, v___x_1364_);
return v___x_1386_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instReprVarNode_repr(lean_object* v_x_1389_, lean_object* v_prec_1390_){
_start:
{
lean_object* v___x_1391_; 
v___x_1391_ = l_Lean_Level_Canonical_instReprVarNode_repr___redArg(v_x_1389_);
return v___x_1391_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instReprVarNode_repr___boxed(lean_object* v_x_1392_, lean_object* v_prec_1393_){
_start:
{
lean_object* v_res_1394_; 
v_res_1394_ = l_Lean_Level_Canonical_instReprVarNode_repr(v_x_1392_, v_prec_1393_);
lean_dec(v_prec_1393_);
return v_res_1394_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0_spec__0_spec__1_spec__2(lean_object* v_x_1397_, lean_object* v_x_1398_, lean_object* v_x_1399_){
_start:
{
if (lean_obj_tag(v_x_1399_) == 0)
{
lean_dec(v_x_1397_);
return v_x_1398_;
}
else
{
lean_object* v_head_1400_; lean_object* v_tail_1401_; lean_object* v___x_1403_; uint8_t v_isShared_1404_; uint8_t v_isSharedCheck_1411_; 
v_head_1400_ = lean_ctor_get(v_x_1399_, 0);
v_tail_1401_ = lean_ctor_get(v_x_1399_, 1);
v_isSharedCheck_1411_ = !lean_is_exclusive(v_x_1399_);
if (v_isSharedCheck_1411_ == 0)
{
v___x_1403_ = v_x_1399_;
v_isShared_1404_ = v_isSharedCheck_1411_;
goto v_resetjp_1402_;
}
else
{
lean_inc(v_tail_1401_);
lean_inc(v_head_1400_);
lean_dec(v_x_1399_);
v___x_1403_ = lean_box(0);
v_isShared_1404_ = v_isSharedCheck_1411_;
goto v_resetjp_1402_;
}
v_resetjp_1402_:
{
lean_object* v___x_1406_; 
lean_inc(v_x_1397_);
if (v_isShared_1404_ == 0)
{
lean_ctor_set_tag(v___x_1403_, 5);
lean_ctor_set(v___x_1403_, 1, v_x_1397_);
lean_ctor_set(v___x_1403_, 0, v_x_1398_);
v___x_1406_ = v___x_1403_;
goto v_reusejp_1405_;
}
else
{
lean_object* v_reuseFailAlloc_1410_; 
v_reuseFailAlloc_1410_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1410_, 0, v_x_1398_);
lean_ctor_set(v_reuseFailAlloc_1410_, 1, v_x_1397_);
v___x_1406_ = v_reuseFailAlloc_1410_;
goto v_reusejp_1405_;
}
v_reusejp_1405_:
{
lean_object* v___x_1407_; lean_object* v___x_1408_; 
v___x_1407_ = l_Lean_Level_Canonical_instReprVarNode_repr___redArg(v_head_1400_);
v___x_1408_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1408_, 0, v___x_1406_);
lean_ctor_set(v___x_1408_, 1, v___x_1407_);
v_x_1398_ = v___x_1408_;
v_x_1399_ = v_tail_1401_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0_spec__0_spec__1(lean_object* v_x_1412_, lean_object* v_x_1413_, lean_object* v_x_1414_){
_start:
{
if (lean_obj_tag(v_x_1414_) == 0)
{
lean_dec(v_x_1412_);
return v_x_1413_;
}
else
{
lean_object* v_head_1415_; lean_object* v_tail_1416_; lean_object* v___x_1418_; uint8_t v_isShared_1419_; uint8_t v_isSharedCheck_1426_; 
v_head_1415_ = lean_ctor_get(v_x_1414_, 0);
v_tail_1416_ = lean_ctor_get(v_x_1414_, 1);
v_isSharedCheck_1426_ = !lean_is_exclusive(v_x_1414_);
if (v_isSharedCheck_1426_ == 0)
{
v___x_1418_ = v_x_1414_;
v_isShared_1419_ = v_isSharedCheck_1426_;
goto v_resetjp_1417_;
}
else
{
lean_inc(v_tail_1416_);
lean_inc(v_head_1415_);
lean_dec(v_x_1414_);
v___x_1418_ = lean_box(0);
v_isShared_1419_ = v_isSharedCheck_1426_;
goto v_resetjp_1417_;
}
v_resetjp_1417_:
{
lean_object* v___x_1421_; 
lean_inc(v_x_1412_);
if (v_isShared_1419_ == 0)
{
lean_ctor_set_tag(v___x_1418_, 5);
lean_ctor_set(v___x_1418_, 1, v_x_1412_);
lean_ctor_set(v___x_1418_, 0, v_x_1413_);
v___x_1421_ = v___x_1418_;
goto v_reusejp_1420_;
}
else
{
lean_object* v_reuseFailAlloc_1425_; 
v_reuseFailAlloc_1425_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1425_, 0, v_x_1413_);
lean_ctor_set(v_reuseFailAlloc_1425_, 1, v_x_1412_);
v___x_1421_ = v_reuseFailAlloc_1425_;
goto v_reusejp_1420_;
}
v_reusejp_1420_:
{
lean_object* v___x_1422_; lean_object* v___x_1423_; lean_object* v___x_1424_; 
v___x_1422_ = l_Lean_Level_Canonical_instReprVarNode_repr___redArg(v_head_1415_);
v___x_1423_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1423_, 0, v___x_1421_);
lean_ctor_set(v___x_1423_, 1, v___x_1422_);
v___x_1424_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0_spec__0_spec__1_spec__2(v_x_1412_, v___x_1423_, v_tail_1416_);
return v___x_1424_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0_spec__0(lean_object* v_x_1427_, lean_object* v_x_1428_){
_start:
{
if (lean_obj_tag(v_x_1427_) == 0)
{
lean_object* v___x_1429_; 
lean_dec(v_x_1428_);
v___x_1429_ = lean_box(0);
return v___x_1429_;
}
else
{
lean_object* v_tail_1430_; 
v_tail_1430_ = lean_ctor_get(v_x_1427_, 1);
if (lean_obj_tag(v_tail_1430_) == 0)
{
lean_object* v_head_1431_; lean_object* v___x_1432_; 
lean_dec(v_x_1428_);
v_head_1431_ = lean_ctor_get(v_x_1427_, 0);
lean_inc(v_head_1431_);
lean_dec_ref_known(v_x_1427_, 2);
v___x_1432_ = l_Lean_Level_Canonical_instReprVarNode_repr___redArg(v_head_1431_);
return v___x_1432_;
}
else
{
lean_object* v_head_1433_; lean_object* v___x_1434_; lean_object* v___x_1435_; 
lean_inc_ref(v_tail_1430_);
v_head_1433_ = lean_ctor_get(v_x_1427_, 0);
lean_inc(v_head_1433_);
lean_dec_ref_known(v_x_1427_, 2);
v___x_1434_ = l_Lean_Level_Canonical_instReprVarNode_repr___redArg(v_head_1433_);
v___x_1435_ = l_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0_spec__0_spec__1(v_x_1428_, v___x_1434_, v_tail_1430_);
return v___x_1435_;
}
}
}
}
static lean_object* _init_l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__5(void){
_start:
{
lean_object* v___x_1444_; lean_object* v___x_1445_; 
v___x_1444_ = ((lean_object*)(l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__2));
v___x_1445_ = lean_string_length(v___x_1444_);
return v___x_1445_;
}
}
static lean_object* _init_l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__6(void){
_start:
{
lean_object* v___x_1446_; lean_object* v___x_1447_; 
v___x_1446_ = lean_obj_once(&l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__5, &l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__5_once, _init_l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__5);
v___x_1447_ = lean_nat_to_int(v___x_1446_);
return v___x_1447_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg(lean_object* v_a_1452_){
_start:
{
if (lean_obj_tag(v_a_1452_) == 0)
{
lean_object* v___x_1453_; 
v___x_1453_ = ((lean_object*)(l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__1));
return v___x_1453_;
}
else
{
lean_object* v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; lean_object* v___x_1459_; lean_object* v___x_1460_; lean_object* v___x_1461_; uint8_t v___x_1462_; lean_object* v___x_1463_; 
v___x_1454_ = ((lean_object*)(l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__3));
v___x_1455_ = l_Std_Format_joinSep___at___00List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0_spec__0(v_a_1452_, v___x_1454_);
v___x_1456_ = lean_obj_once(&l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__6, &l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__6_once, _init_l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__6);
v___x_1457_ = ((lean_object*)(l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__7));
v___x_1458_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1458_, 0, v___x_1457_);
lean_ctor_set(v___x_1458_, 1, v___x_1455_);
v___x_1459_ = ((lean_object*)(l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__8));
v___x_1460_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1460_, 0, v___x_1458_);
lean_ctor_set(v___x_1460_, 1, v___x_1459_);
v___x_1461_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1461_, 0, v___x_1456_);
lean_ctor_set(v___x_1461_, 1, v___x_1460_);
v___x_1462_ = 0;
v___x_1463_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1463_, 0, v___x_1461_);
lean_ctor_set_uint8(v___x_1463_, sizeof(void*)*1, v___x_1462_);
return v___x_1463_;
}
}
}
static lean_object* _init_l_Lean_Level_Canonical_instReprNode_repr___redArg___closed__4(void){
_start:
{
lean_object* v___x_1473_; lean_object* v___x_1474_; 
v___x_1473_ = lean_unsigned_to_nat(9u);
v___x_1474_ = lean_nat_to_int(v___x_1473_);
return v___x_1474_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instReprNode_repr___redArg(lean_object* v_x_1475_){
_start:
{
lean_object* v_const_1476_; lean_object* v_var_1477_; lean_object* v___x_1479_; uint8_t v_isShared_1480_; uint8_t v_isSharedCheck_1511_; 
v_const_1476_ = lean_ctor_get(v_x_1475_, 0);
v_var_1477_ = lean_ctor_get(v_x_1475_, 1);
v_isSharedCheck_1511_ = !lean_is_exclusive(v_x_1475_);
if (v_isSharedCheck_1511_ == 0)
{
v___x_1479_ = v_x_1475_;
v_isShared_1480_ = v_isSharedCheck_1511_;
goto v_resetjp_1478_;
}
else
{
lean_inc(v_var_1477_);
lean_inc(v_const_1476_);
lean_dec(v_x_1475_);
v___x_1479_ = lean_box(0);
v_isShared_1480_ = v_isSharedCheck_1511_;
goto v_resetjp_1478_;
}
v_resetjp_1478_:
{
lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1487_; 
v___x_1481_ = ((lean_object*)(l_Lean_instReprLevelMVarId_repr___redArg___closed__5));
v___x_1482_ = ((lean_object*)(l_Lean_Level_Canonical_instReprNode_repr___redArg___closed__3));
v___x_1483_ = lean_obj_once(&l_Lean_Level_Canonical_instReprNode_repr___redArg___closed__4, &l_Lean_Level_Canonical_instReprNode_repr___redArg___closed__4_once, _init_l_Lean_Level_Canonical_instReprNode_repr___redArg___closed__4);
v___x_1484_ = l_Nat_reprFast(v_const_1476_);
lean_dec(v_const_1476_);
v___x_1485_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1485_, 0, v___x_1484_);
if (v_isShared_1480_ == 0)
{
lean_ctor_set_tag(v___x_1479_, 4);
lean_ctor_set(v___x_1479_, 1, v___x_1485_);
lean_ctor_set(v___x_1479_, 0, v___x_1483_);
v___x_1487_ = v___x_1479_;
goto v_reusejp_1486_;
}
else
{
lean_object* v_reuseFailAlloc_1510_; 
v_reuseFailAlloc_1510_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1510_, 0, v___x_1483_);
lean_ctor_set(v_reuseFailAlloc_1510_, 1, v___x_1485_);
v___x_1487_ = v_reuseFailAlloc_1510_;
goto v_reusejp_1486_;
}
v_reusejp_1486_:
{
uint8_t v___x_1488_; lean_object* v___x_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; lean_object* v___x_1492_; lean_object* v___x_1493_; lean_object* v___x_1494_; lean_object* v___x_1495_; lean_object* v___x_1496_; lean_object* v___x_1497_; lean_object* v___x_1498_; lean_object* v___x_1499_; lean_object* v___x_1500_; lean_object* v___x_1501_; lean_object* v___x_1502_; lean_object* v___x_1503_; lean_object* v___x_1504_; lean_object* v___x_1505_; lean_object* v___x_1506_; lean_object* v___x_1507_; lean_object* v___x_1508_; lean_object* v___x_1509_; 
v___x_1488_ = 0;
v___x_1489_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1489_, 0, v___x_1487_);
lean_ctor_set_uint8(v___x_1489_, sizeof(void*)*1, v___x_1488_);
v___x_1490_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1490_, 0, v___x_1482_);
lean_ctor_set(v___x_1490_, 1, v___x_1489_);
v___x_1491_ = ((lean_object*)(l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__6));
v___x_1492_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1492_, 0, v___x_1490_);
lean_ctor_set(v___x_1492_, 1, v___x_1491_);
v___x_1493_ = lean_box(1);
v___x_1494_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1494_, 0, v___x_1492_);
lean_ctor_set(v___x_1494_, 1, v___x_1493_);
v___x_1495_ = ((lean_object*)(l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__1));
v___x_1496_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1496_, 0, v___x_1494_);
lean_ctor_set(v___x_1496_, 1, v___x_1495_);
v___x_1497_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1497_, 0, v___x_1496_);
lean_ctor_set(v___x_1497_, 1, v___x_1481_);
v___x_1498_ = lean_obj_once(&l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__4, &l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__4_once, _init_l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__4);
v___x_1499_ = l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg(v_var_1477_);
v___x_1500_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1500_, 0, v___x_1498_);
lean_ctor_set(v___x_1500_, 1, v___x_1499_);
v___x_1501_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1501_, 0, v___x_1500_);
lean_ctor_set_uint8(v___x_1501_, sizeof(void*)*1, v___x_1488_);
v___x_1502_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1502_, 0, v___x_1497_);
lean_ctor_set(v___x_1502_, 1, v___x_1501_);
v___x_1503_ = lean_obj_once(&l_Lean_instReprLevelMVarId_repr___redArg___closed__10, &l_Lean_instReprLevelMVarId_repr___redArg___closed__10_once, _init_l_Lean_instReprLevelMVarId_repr___redArg___closed__10);
v___x_1504_ = ((lean_object*)(l_Lean_instReprLevelMVarId_repr___redArg___closed__11));
v___x_1505_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1505_, 0, v___x_1504_);
lean_ctor_set(v___x_1505_, 1, v___x_1502_);
v___x_1506_ = ((lean_object*)(l_Lean_instReprLevelMVarId_repr___redArg___closed__12));
v___x_1507_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1507_, 0, v___x_1505_);
lean_ctor_set(v___x_1507_, 1, v___x_1506_);
v___x_1508_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1508_, 0, v___x_1503_);
lean_ctor_set(v___x_1508_, 1, v___x_1507_);
v___x_1509_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1509_, 0, v___x_1508_);
lean_ctor_set_uint8(v___x_1509_, sizeof(void*)*1, v___x_1488_);
return v___x_1509_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instReprNode_repr(lean_object* v_x_1512_, lean_object* v_prec_1513_){
_start:
{
lean_object* v___x_1514_; 
v___x_1514_ = l_Lean_Level_Canonical_instReprNode_repr___redArg(v_x_1512_);
return v___x_1514_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instReprNode_repr___boxed(lean_object* v_x_1515_, lean_object* v_prec_1516_){
_start:
{
lean_object* v_res_1517_; 
v_res_1517_ = l_Lean_Level_Canonical_instReprNode_repr(v_x_1515_, v_prec_1516_);
lean_dec(v_prec_1516_);
return v_res_1517_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0(lean_object* v_a_1518_, lean_object* v_n_1519_){
_start:
{
lean_object* v___x_1520_; 
v___x_1520_ = l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg(v_a_1518_);
return v___x_1520_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___boxed(lean_object* v_a_1521_, lean_object* v_n_1522_){
_start:
{
lean_object* v_res_1523_; 
v_res_1523_ = l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0(v_a_1521_, v_n_1522_);
lean_dec(v_n_1522_);
return v_res_1523_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_instBEqNode___lam__0(lean_object* v___x_1531_, lean_object* v_n_u2081_1532_, lean_object* v_n_u2082_1533_){
_start:
{
lean_object* v_const_1534_; lean_object* v_var_1535_; lean_object* v_const_1536_; lean_object* v_var_1537_; uint8_t v___x_1538_; 
v_const_1534_ = lean_ctor_get(v_n_u2081_1532_, 0);
lean_inc(v_const_1534_);
v_var_1535_ = lean_ctor_get(v_n_u2081_1532_, 1);
lean_inc(v_var_1535_);
lean_dec_ref(v_n_u2081_1532_);
v_const_1536_ = lean_ctor_get(v_n_u2082_1533_, 0);
lean_inc(v_const_1536_);
v_var_1537_ = lean_ctor_get(v_n_u2082_1533_, 1);
lean_inc(v_var_1537_);
lean_dec_ref(v_n_u2082_1533_);
v___x_1538_ = lean_nat_dec_eq(v_const_1534_, v_const_1536_);
lean_dec(v_const_1536_);
lean_dec(v_const_1534_);
if (v___x_1538_ == 0)
{
lean_dec(v_var_1537_);
lean_dec(v_var_1535_);
lean_dec_ref(v___x_1531_);
return v___x_1538_;
}
else
{
uint8_t v___x_1539_; 
v___x_1539_ = l_List_beq___redArg(v___x_1531_, v_var_1535_, v_var_1537_);
return v___x_1539_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instBEqNode___lam__0___boxed(lean_object* v___x_1540_, lean_object* v_n_u2081_1541_, lean_object* v_n_u2082_1542_){
_start:
{
uint8_t v_res_1543_; lean_object* v_r_1544_; 
v_res_1543_ = l_Lean_Level_Canonical_instBEqNode___lam__0(v___x_1540_, v_n_u2081_1541_, v_n_u2082_1542_);
v_r_1544_ = lean_box(v_res_1543_);
return v_r_1544_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_instOrdNode___lam__0(lean_object* v_n_u2081_1548_, lean_object* v_n_u2082_1549_){
_start:
{
lean_object* v_const_1550_; lean_object* v_var_1551_; lean_object* v_const_1552_; lean_object* v_var_1553_; uint8_t v___x_1554_; 
v_const_1550_ = lean_ctor_get(v_n_u2081_1548_, 0);
lean_inc(v_const_1550_);
v_var_1551_ = lean_ctor_get(v_n_u2081_1548_, 1);
lean_inc(v_var_1551_);
lean_dec_ref(v_n_u2081_1548_);
v_const_1552_ = lean_ctor_get(v_n_u2082_1549_, 0);
lean_inc(v_const_1552_);
v_var_1553_ = lean_ctor_get(v_n_u2082_1549_, 1);
lean_inc(v_var_1553_);
lean_dec_ref(v_n_u2082_1549_);
v___x_1554_ = lean_nat_dec_lt(v_const_1550_, v_const_1552_);
if (v___x_1554_ == 0)
{
uint8_t v___x_1555_; 
v___x_1555_ = lean_nat_dec_eq(v_const_1550_, v_const_1552_);
lean_dec(v_const_1552_);
lean_dec(v_const_1550_);
if (v___x_1555_ == 0)
{
uint8_t v___x_1556_; 
lean_dec(v_var_1553_);
lean_dec(v_var_1551_);
v___x_1556_ = 2;
return v___x_1556_;
}
else
{
lean_object* v___x_1557_; uint8_t v___x_1558_; 
v___x_1557_ = ((lean_object*)(l_Lean_Level_Canonical_instOrdVarNode___closed__0));
v___x_1558_ = l_List_compareLex___redArg(v___x_1557_, v_var_1551_, v_var_1553_);
return v___x_1558_;
}
}
else
{
uint8_t v___x_1559_; 
lean_dec(v_var_1553_);
lean_dec(v_const_1552_);
lean_dec(v_var_1551_);
lean_dec(v_const_1550_);
v___x_1559_ = 0;
return v___x_1559_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instOrdNode___lam__0___boxed(lean_object* v_n_u2081_1560_, lean_object* v_n_u2082_1561_){
_start:
{
uint8_t v_res_1562_; lean_object* v_r_1563_; 
v_res_1562_ = l_Lean_Level_Canonical_instOrdNode___lam__0(v_n_u2081_1560_, v_n_u2082_1561_);
v_r_1563_ = lean_box(v_res_1562_);
return v_r_1563_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_Node_isEmpty(lean_object* v_n_1566_){
_start:
{
lean_object* v_const_1567_; lean_object* v_var_1568_; lean_object* v___x_1569_; uint8_t v___x_1570_; 
v_const_1567_ = lean_ctor_get(v_n_1566_, 0);
v_var_1568_ = lean_ctor_get(v_n_1566_, 1);
v___x_1569_ = lean_unsigned_to_nat(0u);
v___x_1570_ = lean_nat_dec_eq(v_const_1567_, v___x_1569_);
if (v___x_1570_ == 0)
{
return v___x_1570_;
}
else
{
uint8_t v___x_1571_; 
v___x_1571_ = l_List_isEmpty___redArg(v_var_1568_);
return v___x_1571_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_Node_isEmpty___boxed(lean_object* v_n_1572_){
_start:
{
uint8_t v_res_1573_; lean_object* v_r_1574_; 
v_res_1573_ = l_Lean_Level_Canonical_Node_isEmpty(v_n_1572_);
lean_dec_ref(v_n_1572_);
v_r_1574_ = lean_box(v_res_1573_);
return v_r_1574_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_subset___redArg(lean_object* v_cmp_1575_, lean_object* v_x_1576_, lean_object* v_x_1577_){
_start:
{
if (lean_obj_tag(v_x_1576_) == 0)
{
uint8_t v___x_1578_; 
lean_dec(v_x_1577_);
lean_dec_ref(v_cmp_1575_);
v___x_1578_ = 1;
return v___x_1578_;
}
else
{
if (lean_obj_tag(v_x_1577_) == 0)
{
uint8_t v___x_1579_; 
lean_dec_ref_known(v_x_1576_, 2);
lean_dec_ref(v_cmp_1575_);
v___x_1579_ = 0;
return v___x_1579_;
}
else
{
lean_object* v_head_1580_; lean_object* v_tail_1581_; lean_object* v_head_1582_; lean_object* v_tail_1583_; lean_object* v___x_1584_; uint8_t v___x_1585_; 
v_head_1580_ = lean_ctor_get(v_x_1576_, 0);
v_tail_1581_ = lean_ctor_get(v_x_1576_, 1);
v_head_1582_ = lean_ctor_get(v_x_1577_, 0);
lean_inc(v_head_1582_);
v_tail_1583_ = lean_ctor_get(v_x_1577_, 1);
lean_inc(v_tail_1583_);
lean_dec_ref_known(v_x_1577_, 2);
lean_inc_ref(v_cmp_1575_);
lean_inc(v_head_1580_);
v___x_1584_ = lean_apply_2(v_cmp_1575_, v_head_1580_, v_head_1582_);
v___x_1585_ = lean_unbox(v___x_1584_);
switch(v___x_1585_)
{
case 0:
{
uint8_t v___x_1586_; 
lean_dec(v_tail_1583_);
lean_dec_ref_known(v_x_1576_, 2);
lean_dec_ref(v_cmp_1575_);
v___x_1586_ = 0;
return v___x_1586_;
}
case 1:
{
lean_inc(v_tail_1581_);
lean_dec_ref_known(v_x_1576_, 2);
v_x_1576_ = v_tail_1581_;
v_x_1577_ = v_tail_1583_;
goto _start;
}
default: 
{
v_x_1577_ = v_tail_1583_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_subset___redArg___boxed(lean_object* v_cmp_1589_, lean_object* v_x_1590_, lean_object* v_x_1591_){
_start:
{
uint8_t v_res_1592_; lean_object* v_r_1593_; 
v_res_1592_ = l_Lean_Level_Canonical_subset___redArg(v_cmp_1589_, v_x_1590_, v_x_1591_);
v_r_1593_ = lean_box(v_res_1592_);
return v_r_1593_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_subset(lean_object* v_00_u03b1_1594_, lean_object* v_cmp_1595_, lean_object* v_x_1596_, lean_object* v_x_1597_){
_start:
{
uint8_t v___x_1598_; 
v___x_1598_ = l_Lean_Level_Canonical_subset___redArg(v_cmp_1595_, v_x_1596_, v_x_1597_);
return v___x_1598_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_subset___boxed(lean_object* v_00_u03b1_1599_, lean_object* v_cmp_1600_, lean_object* v_x_1601_, lean_object* v_x_1602_){
_start:
{
uint8_t v_res_1603_; lean_object* v_r_1604_; 
v_res_1603_ = l_Lean_Level_Canonical_subset(v_00_u03b1_1599_, v_cmp_1600_, v_x_1601_, v_x_1602_);
v_r_1604_ = lean_box(v_res_1603_);
return v_r_1604_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_orderedInsert___redArg(lean_object* v_cmp_1605_, lean_object* v_a_1606_, lean_object* v_x_1607_){
_start:
{
if (lean_obj_tag(v_x_1607_) == 0)
{
lean_object* v___x_1608_; lean_object* v___x_1609_; 
lean_dec_ref(v_cmp_1605_);
v___x_1608_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1608_, 0, v_a_1606_);
lean_ctor_set(v___x_1608_, 1, v_x_1607_);
v___x_1609_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1609_, 0, v___x_1608_);
return v___x_1609_;
}
else
{
lean_object* v_head_1610_; lean_object* v_tail_1611_; lean_object* v___x_1612_; uint8_t v___x_1613_; 
v_head_1610_ = lean_ctor_get(v_x_1607_, 0);
v_tail_1611_ = lean_ctor_get(v_x_1607_, 1);
lean_inc_ref(v_cmp_1605_);
lean_inc(v_head_1610_);
lean_inc(v_a_1606_);
v___x_1612_ = lean_apply_2(v_cmp_1605_, v_a_1606_, v_head_1610_);
v___x_1613_ = lean_unbox(v___x_1612_);
switch(v___x_1613_)
{
case 0:
{
lean_object* v___x_1614_; lean_object* v___x_1615_; 
lean_dec_ref(v_cmp_1605_);
v___x_1614_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1614_, 0, v_a_1606_);
lean_ctor_set(v___x_1614_, 1, v_x_1607_);
v___x_1615_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1615_, 0, v___x_1614_);
return v___x_1615_;
}
case 1:
{
lean_object* v___x_1616_; 
lean_dec_ref_known(v_x_1607_, 2);
lean_dec(v_a_1606_);
lean_dec_ref(v_cmp_1605_);
v___x_1616_ = lean_box(0);
return v___x_1616_;
}
default: 
{
lean_object* v___x_1618_; uint8_t v_isShared_1619_; uint8_t v_isSharedCheck_1632_; 
lean_inc(v_tail_1611_);
lean_inc(v_head_1610_);
v_isSharedCheck_1632_ = !lean_is_exclusive(v_x_1607_);
if (v_isSharedCheck_1632_ == 0)
{
lean_object* v_unused_1633_; lean_object* v_unused_1634_; 
v_unused_1633_ = lean_ctor_get(v_x_1607_, 1);
lean_dec(v_unused_1633_);
v_unused_1634_ = lean_ctor_get(v_x_1607_, 0);
lean_dec(v_unused_1634_);
v___x_1618_ = v_x_1607_;
v_isShared_1619_ = v_isSharedCheck_1632_;
goto v_resetjp_1617_;
}
else
{
lean_dec(v_x_1607_);
v___x_1618_ = lean_box(0);
v_isShared_1619_ = v_isSharedCheck_1632_;
goto v_resetjp_1617_;
}
v_resetjp_1617_:
{
lean_object* v___x_1620_; 
v___x_1620_ = l_Lean_Level_Canonical_orderedInsert___redArg(v_cmp_1605_, v_a_1606_, v_tail_1611_);
if (lean_obj_tag(v___x_1620_) == 0)
{
lean_del_object(v___x_1618_);
lean_dec(v_head_1610_);
return v___x_1620_;
}
else
{
lean_object* v_val_1621_; lean_object* v___x_1623_; uint8_t v_isShared_1624_; uint8_t v_isSharedCheck_1631_; 
v_val_1621_ = lean_ctor_get(v___x_1620_, 0);
v_isSharedCheck_1631_ = !lean_is_exclusive(v___x_1620_);
if (v_isSharedCheck_1631_ == 0)
{
v___x_1623_ = v___x_1620_;
v_isShared_1624_ = v_isSharedCheck_1631_;
goto v_resetjp_1622_;
}
else
{
lean_inc(v_val_1621_);
lean_dec(v___x_1620_);
v___x_1623_ = lean_box(0);
v_isShared_1624_ = v_isSharedCheck_1631_;
goto v_resetjp_1622_;
}
v_resetjp_1622_:
{
lean_object* v___x_1626_; 
if (v_isShared_1619_ == 0)
{
lean_ctor_set(v___x_1618_, 1, v_val_1621_);
v___x_1626_ = v___x_1618_;
goto v_reusejp_1625_;
}
else
{
lean_object* v_reuseFailAlloc_1630_; 
v_reuseFailAlloc_1630_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1630_, 0, v_head_1610_);
lean_ctor_set(v_reuseFailAlloc_1630_, 1, v_val_1621_);
v___x_1626_ = v_reuseFailAlloc_1630_;
goto v_reusejp_1625_;
}
v_reusejp_1625_:
{
lean_object* v___x_1628_; 
if (v_isShared_1624_ == 0)
{
lean_ctor_set(v___x_1623_, 0, v___x_1626_);
v___x_1628_ = v___x_1623_;
goto v_reusejp_1627_;
}
else
{
lean_object* v_reuseFailAlloc_1629_; 
v_reuseFailAlloc_1629_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1629_, 0, v___x_1626_);
v___x_1628_ = v_reuseFailAlloc_1629_;
goto v_reusejp_1627_;
}
v_reusejp_1627_:
{
return v___x_1628_;
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_orderedInsert(lean_object* v_00_u03b1_1635_, lean_object* v_cmp_1636_, lean_object* v_a_1637_, lean_object* v_x_1638_){
_start:
{
lean_object* v___x_1639_; 
v___x_1639_ = l_Lean_Level_Canonical_orderedInsert___redArg(v_cmp_1636_, v_a_1637_, v_x_1638_);
return v___x_1639_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instBEqNormLevel___lam__0(lean_object* v___x_1640_, lean_object* v_l_u2081_1641_, lean_object* v___x_1642_, lean_object* v___x_1643_, lean_object* v___x_1644_, lean_object* v_a_1645_, lean_object* v_b_1646_, lean_object* v_acc_1647_){
_start:
{
lean_object* v___x_1648_; lean_object* v___x_1649_; uint8_t v___x_1650_; 
v___x_1648_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(v___x_1640_, v_l_u2081_1641_, v_a_1645_);
v___x_1649_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1649_, 0, v_b_1646_);
v___x_1650_ = l_instBEqOption_beq___redArg(v___x_1642_, v___x_1648_, v___x_1649_);
if (v___x_1650_ == 0)
{
lean_object* v___x_1651_; lean_object* v___x_1652_; lean_object* v___x_1653_; lean_object* v___x_1654_; 
lean_dec_ref(v___x_1644_);
v___x_1651_ = lean_box(v___x_1650_);
v___x_1652_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1652_, 0, v___x_1651_);
v___x_1653_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1653_, 0, v___x_1652_);
lean_ctor_set(v___x_1653_, 1, v___x_1643_);
v___x_1654_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1654_, 0, v___x_1653_);
return v___x_1654_;
}
else
{
lean_object* v___x_1655_; 
v___x_1655_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1655_, 0, v___x_1644_);
return v___x_1655_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instBEqNormLevel___lam__0___boxed(lean_object* v___x_1656_, lean_object* v_l_u2081_1657_, lean_object* v___x_1658_, lean_object* v___x_1659_, lean_object* v___x_1660_, lean_object* v_a_1661_, lean_object* v_b_1662_, lean_object* v_acc_1663_){
_start:
{
lean_object* v_res_1664_; 
v_res_1664_ = l_Lean_Level_Canonical_instBEqNormLevel___lam__0(v___x_1656_, v_l_u2081_1657_, v___x_1658_, v___x_1659_, v___x_1660_, v_a_1661_, v_b_1662_, v_acc_1663_);
lean_dec_ref(v_acc_1663_);
return v_res_1664_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instBEqNormLevel___lam__1(lean_object* v___x_1665_, lean_object* v_l_u2082_1666_, lean_object* v___x_1667_, lean_object* v___x_1668_, lean_object* v___x_1669_, lean_object* v_a_1670_, lean_object* v_b_1671_, lean_object* v_acc_1672_){
_start:
{
lean_object* v___x_1673_; lean_object* v___x_1674_; uint8_t v___x_1675_; 
v___x_1673_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(v___x_1665_, v_l_u2082_1666_, v_a_1670_);
v___x_1674_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1674_, 0, v_b_1671_);
v___x_1675_ = l_instBEqOption_beq___redArg(v___x_1667_, v___x_1673_, v___x_1674_);
if (v___x_1675_ == 0)
{
lean_object* v___x_1676_; lean_object* v___x_1677_; lean_object* v___x_1678_; lean_object* v___x_1679_; 
lean_dec_ref(v___x_1669_);
v___x_1676_ = lean_box(v___x_1675_);
v___x_1677_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1677_, 0, v___x_1676_);
v___x_1678_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1678_, 0, v___x_1677_);
lean_ctor_set(v___x_1678_, 1, v___x_1668_);
v___x_1679_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1679_, 0, v___x_1678_);
return v___x_1679_;
}
else
{
lean_object* v___x_1680_; 
v___x_1680_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1680_, 0, v___x_1669_);
return v___x_1680_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instBEqNormLevel___lam__1___boxed(lean_object* v___x_1681_, lean_object* v_l_u2082_1682_, lean_object* v___x_1683_, lean_object* v___x_1684_, lean_object* v___x_1685_, lean_object* v_a_1686_, lean_object* v_b_1687_, lean_object* v_acc_1688_){
_start:
{
lean_object* v_res_1689_; 
v_res_1689_ = l_Lean_Level_Canonical_instBEqNormLevel___lam__1(v___x_1681_, v_l_u2082_1682_, v___x_1683_, v___x_1684_, v___x_1685_, v_a_1686_, v_b_1687_, v_acc_1688_);
lean_dec_ref(v_acc_1688_);
return v_res_1689_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_instBEqNormLevel___lam__2(lean_object* v___x_1714_, lean_object* v_l_u2081_1715_, lean_object* v_l_u2082_1716_){
_start:
{
lean_object* v___y_1718_; lean_object* v___y_1732_; lean_object* v___x_1737_; lean_object* v___x_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; lean_object* v___f_1741_; lean_object* v___x_1742_; lean_object* v_a_1743_; 
v___x_1737_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__0));
v___x_1738_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__10));
v___x_1739_ = lean_box(0);
v___x_1740_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__11));
lean_inc_ref(v___x_1714_);
lean_inc(v_l_u2082_1716_);
v___f_1741_ = lean_alloc_closure((void*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__1___boxed), 8, 5);
lean_closure_set(v___f_1741_, 0, v___x_1737_);
lean_closure_set(v___f_1741_, 1, v_l_u2082_1716_);
lean_closure_set(v___f_1741_, 2, v___x_1714_);
lean_closure_set(v___f_1741_, 3, v___x_1739_);
lean_closure_set(v___f_1741_, 4, v___x_1740_);
lean_inc(v_l_u2081_1715_);
v___x_1742_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v___x_1738_, v___f_1741_, v___x_1740_, v_l_u2081_1715_);
v_a_1743_ = lean_ctor_get(v___x_1742_, 0);
lean_inc(v_a_1743_);
lean_dec(v___x_1742_);
v___y_1732_ = v_a_1743_;
goto v___jp_1731_;
v___jp_1717_:
{
lean_object* v_fst_1719_; 
v_fst_1719_ = lean_ctor_get(v___y_1718_, 0);
lean_inc(v_fst_1719_);
lean_dec_ref(v___y_1718_);
if (lean_obj_tag(v_fst_1719_) == 0)
{
uint8_t v___x_1720_; 
v___x_1720_ = 1;
return v___x_1720_;
}
else
{
lean_object* v_val_1721_; uint8_t v___x_1722_; 
v_val_1721_ = lean_ctor_get(v_fst_1719_, 0);
lean_inc(v_val_1721_);
lean_dec_ref_known(v_fst_1719_, 1);
v___x_1722_ = lean_unbox(v_val_1721_);
lean_dec(v_val_1721_);
return v___x_1722_;
}
}
v___jp_1723_:
{
lean_object* v___x_1724_; lean_object* v___x_1725_; lean_object* v___x_1726_; lean_object* v___x_1727_; lean_object* v___f_1728_; lean_object* v___x_1729_; lean_object* v_a_1730_; 
v___x_1724_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__0));
v___x_1725_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__10));
v___x_1726_ = lean_box(0);
v___x_1727_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__11));
v___f_1728_ = lean_alloc_closure((void*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__0___boxed), 8, 5);
lean_closure_set(v___f_1728_, 0, v___x_1724_);
lean_closure_set(v___f_1728_, 1, v_l_u2081_1715_);
lean_closure_set(v___f_1728_, 2, v___x_1714_);
lean_closure_set(v___f_1728_, 3, v___x_1726_);
lean_closure_set(v___f_1728_, 4, v___x_1727_);
v___x_1729_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v___x_1725_, v___f_1728_, v___x_1727_, v_l_u2082_1716_);
v_a_1730_ = lean_ctor_get(v___x_1729_, 0);
lean_inc(v_a_1730_);
lean_dec(v___x_1729_);
v___y_1718_ = v_a_1730_;
goto v___jp_1717_;
}
v___jp_1731_:
{
lean_object* v_fst_1733_; 
v_fst_1733_ = lean_ctor_get(v___y_1732_, 0);
lean_inc(v_fst_1733_);
lean_dec_ref(v___y_1732_);
if (lean_obj_tag(v_fst_1733_) == 0)
{
goto v___jp_1723_;
}
else
{
lean_object* v_val_1734_; uint8_t v___x_1735_; 
v_val_1734_ = lean_ctor_get(v_fst_1733_, 0);
lean_inc(v_val_1734_);
lean_dec_ref_known(v_fst_1733_, 1);
v___x_1735_ = lean_unbox(v_val_1734_);
if (v___x_1735_ == 0)
{
uint8_t v___x_1736_; 
lean_dec(v_l_u2082_1716_);
lean_dec(v_l_u2081_1715_);
lean_dec_ref(v___x_1714_);
v___x_1736_ = lean_unbox(v_val_1734_);
lean_dec(v_val_1734_);
return v___x_1736_;
}
else
{
lean_dec(v_val_1734_);
goto v___jp_1723_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instBEqNormLevel___lam__2___boxed(lean_object* v___x_1744_, lean_object* v_l_u2081_1745_, lean_object* v_l_u2082_1746_){
_start:
{
uint8_t v_res_1747_; lean_object* v_r_1748_; 
v_res_1747_ = l_Lean_Level_Canonical_instBEqNormLevel___lam__2(v___x_1744_, v_l_u2081_1745_, v_l_u2082_1746_);
v_r_1748_ = lean_box(v_res_1747_);
return v_r_1748_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_VarNode_addVar(lean_object* v_v_1752_, lean_object* v_k_1753_, lean_object* v_x_1754_){
_start:
{
if (lean_obj_tag(v_x_1754_) == 0)
{
lean_object* v___x_1755_; lean_object* v___x_1756_; 
v___x_1755_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1755_, 0, v_v_1752_);
lean_ctor_set(v___x_1755_, 1, v_k_1753_);
v___x_1756_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1756_, 0, v___x_1755_);
lean_ctor_set(v___x_1756_, 1, v_x_1754_);
return v___x_1756_;
}
else
{
lean_object* v_head_1757_; lean_object* v_tail_1758_; lean_object* v___y_1760_; lean_object* v_var_1763_; lean_object* v_offset_1764_; uint8_t v___x_1765_; 
v_head_1757_ = lean_ctor_get(v_x_1754_, 0);
lean_inc(v_head_1757_);
v_tail_1758_ = lean_ctor_get(v_x_1754_, 1);
v_var_1763_ = lean_ctor_get(v_head_1757_, 0);
v_offset_1764_ = lean_ctor_get(v_head_1757_, 1);
v___x_1765_ = l_Lean_Name_cmp(v_v_1752_, v_var_1763_);
switch(v___x_1765_)
{
case 0:
{
lean_object* v___x_1767_; uint8_t v_isShared_1768_; uint8_t v_isSharedCheck_1773_; 
v_isSharedCheck_1773_ = !lean_is_exclusive(v_head_1757_);
if (v_isSharedCheck_1773_ == 0)
{
lean_object* v_unused_1774_; lean_object* v_unused_1775_; 
v_unused_1774_ = lean_ctor_get(v_head_1757_, 1);
lean_dec(v_unused_1774_);
v_unused_1775_ = lean_ctor_get(v_head_1757_, 0);
lean_dec(v_unused_1775_);
v___x_1767_ = v_head_1757_;
v_isShared_1768_ = v_isSharedCheck_1773_;
goto v_resetjp_1766_;
}
else
{
lean_dec(v_head_1757_);
v___x_1767_ = lean_box(0);
v_isShared_1768_ = v_isSharedCheck_1773_;
goto v_resetjp_1766_;
}
v_resetjp_1766_:
{
lean_object* v___x_1770_; 
if (v_isShared_1768_ == 0)
{
lean_ctor_set(v___x_1767_, 1, v_k_1753_);
lean_ctor_set(v___x_1767_, 0, v_v_1752_);
v___x_1770_ = v___x_1767_;
goto v_reusejp_1769_;
}
else
{
lean_object* v_reuseFailAlloc_1772_; 
v_reuseFailAlloc_1772_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1772_, 0, v_v_1752_);
lean_ctor_set(v_reuseFailAlloc_1772_, 1, v_k_1753_);
v___x_1770_ = v_reuseFailAlloc_1772_;
goto v_reusejp_1769_;
}
v_reusejp_1769_:
{
lean_object* v___x_1771_; 
v___x_1771_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1771_, 0, v___x_1770_);
lean_ctor_set(v___x_1771_, 1, v_x_1754_);
return v___x_1771_;
}
}
}
case 1:
{
uint8_t v___x_1776_; 
lean_inc(v_offset_1764_);
lean_inc(v_tail_1758_);
lean_dec_ref_known(v_x_1754_, 2);
lean_dec(v_head_1757_);
v___x_1776_ = lean_nat_dec_le(v_offset_1764_, v_k_1753_);
if (v___x_1776_ == 0)
{
lean_dec(v_k_1753_);
v___y_1760_ = v_offset_1764_;
goto v___jp_1759_;
}
else
{
lean_dec(v_offset_1764_);
v___y_1760_ = v_k_1753_;
goto v___jp_1759_;
}
}
default: 
{
lean_object* v___x_1778_; uint8_t v_isShared_1779_; uint8_t v_isSharedCheck_1784_; 
lean_inc(v_tail_1758_);
v_isSharedCheck_1784_ = !lean_is_exclusive(v_x_1754_);
if (v_isSharedCheck_1784_ == 0)
{
lean_object* v_unused_1785_; lean_object* v_unused_1786_; 
v_unused_1785_ = lean_ctor_get(v_x_1754_, 1);
lean_dec(v_unused_1785_);
v_unused_1786_ = lean_ctor_get(v_x_1754_, 0);
lean_dec(v_unused_1786_);
v___x_1778_ = v_x_1754_;
v_isShared_1779_ = v_isSharedCheck_1784_;
goto v_resetjp_1777_;
}
else
{
lean_dec(v_x_1754_);
v___x_1778_ = lean_box(0);
v_isShared_1779_ = v_isSharedCheck_1784_;
goto v_resetjp_1777_;
}
v_resetjp_1777_:
{
lean_object* v___x_1780_; lean_object* v___x_1782_; 
v___x_1780_ = l_Lean_Level_Canonical_VarNode_addVar(v_v_1752_, v_k_1753_, v_tail_1758_);
if (v_isShared_1779_ == 0)
{
lean_ctor_set(v___x_1778_, 1, v___x_1780_);
v___x_1782_ = v___x_1778_;
goto v_reusejp_1781_;
}
else
{
lean_object* v_reuseFailAlloc_1783_; 
v_reuseFailAlloc_1783_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1783_, 0, v_head_1757_);
lean_ctor_set(v_reuseFailAlloc_1783_, 1, v___x_1780_);
v___x_1782_ = v_reuseFailAlloc_1783_;
goto v_reusejp_1781_;
}
v_reusejp_1781_:
{
return v___x_1782_;
}
}
}
}
v___jp_1759_:
{
lean_object* v___x_1761_; lean_object* v___x_1762_; 
v___x_1761_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1761_, 0, v_v_1752_);
lean_ctor_set(v___x_1761_, 1, v___y_1760_);
v___x_1762_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1762_, 0, v___x_1761_);
lean_ctor_set(v___x_1762_, 1, v_tail_1758_);
return v___x_1762_;
}
}
}
}
LEAN_EXPORT uint8_t l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0(lean_object* v_x_1787_, lean_object* v_x_1788_){
_start:
{
if (lean_obj_tag(v_x_1787_) == 0)
{
if (lean_obj_tag(v_x_1788_) == 0)
{
uint8_t v___x_1789_; 
v___x_1789_ = 1;
return v___x_1789_;
}
else
{
uint8_t v___x_1790_; 
v___x_1790_ = 0;
return v___x_1790_;
}
}
else
{
if (lean_obj_tag(v_x_1788_) == 0)
{
uint8_t v___x_1791_; 
v___x_1791_ = 2;
return v___x_1791_;
}
else
{
lean_object* v_head_1792_; lean_object* v_tail_1793_; lean_object* v_head_1794_; lean_object* v_tail_1795_; uint8_t v___x_1796_; 
v_head_1792_ = lean_ctor_get(v_x_1787_, 0);
v_tail_1793_ = lean_ctor_get(v_x_1787_, 1);
v_head_1794_ = lean_ctor_get(v_x_1788_, 0);
v_tail_1795_ = lean_ctor_get(v_x_1788_, 1);
v___x_1796_ = l_Lean_Name_cmp(v_head_1792_, v_head_1794_);
if (v___x_1796_ == 1)
{
v_x_1787_ = v_tail_1793_;
v_x_1788_ = v_tail_1795_;
goto _start;
}
else
{
return v___x_1796_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0___boxed(lean_object* v_x_1798_, lean_object* v_x_1799_){
_start:
{
uint8_t v_res_1800_; lean_object* v_r_1801_; 
v_res_1800_ = l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0(v_x_1798_, v_x_1799_);
lean_dec(v_x_1799_);
lean_dec(v_x_1798_);
v_r_1801_ = lean_box(v_res_1800_);
return v_r_1801_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Lean_Level_Canonical_NormLevel_addVar_spec__1(lean_object* v_v_1802_, lean_object* v_k_1803_, lean_object* v_k_1804_, lean_object* v_t_1805_){
_start:
{
if (lean_obj_tag(v_t_1805_) == 0)
{
lean_object* v_size_1806_; lean_object* v_k_1807_; lean_object* v_v_1808_; lean_object* v_l_1809_; lean_object* v_r_1810_; lean_object* v___x_1812_; uint8_t v_isShared_1813_; uint8_t v_isSharedCheck_1836_; 
v_size_1806_ = lean_ctor_get(v_t_1805_, 0);
v_k_1807_ = lean_ctor_get(v_t_1805_, 1);
v_v_1808_ = lean_ctor_get(v_t_1805_, 2);
v_l_1809_ = lean_ctor_get(v_t_1805_, 3);
v_r_1810_ = lean_ctor_get(v_t_1805_, 4);
v_isSharedCheck_1836_ = !lean_is_exclusive(v_t_1805_);
if (v_isSharedCheck_1836_ == 0)
{
v___x_1812_ = v_t_1805_;
v_isShared_1813_ = v_isSharedCheck_1836_;
goto v_resetjp_1811_;
}
else
{
lean_inc(v_r_1810_);
lean_inc(v_l_1809_);
lean_inc(v_v_1808_);
lean_inc(v_k_1807_);
lean_inc(v_size_1806_);
lean_dec(v_t_1805_);
v___x_1812_ = lean_box(0);
v_isShared_1813_ = v_isSharedCheck_1836_;
goto v_resetjp_1811_;
}
v_resetjp_1811_:
{
uint8_t v___x_1814_; 
v___x_1814_ = l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0(v_k_1804_, v_k_1807_);
switch(v___x_1814_)
{
case 0:
{
lean_object* v___x_1815_; lean_object* v___x_1817_; 
v___x_1815_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Lean_Level_Canonical_NormLevel_addVar_spec__1(v_v_1802_, v_k_1803_, v_k_1804_, v_l_1809_);
if (v_isShared_1813_ == 0)
{
lean_ctor_set(v___x_1812_, 3, v___x_1815_);
v___x_1817_ = v___x_1812_;
goto v_reusejp_1816_;
}
else
{
lean_object* v_reuseFailAlloc_1818_; 
v_reuseFailAlloc_1818_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1818_, 0, v_size_1806_);
lean_ctor_set(v_reuseFailAlloc_1818_, 1, v_k_1807_);
lean_ctor_set(v_reuseFailAlloc_1818_, 2, v_v_1808_);
lean_ctor_set(v_reuseFailAlloc_1818_, 3, v___x_1815_);
lean_ctor_set(v_reuseFailAlloc_1818_, 4, v_r_1810_);
v___x_1817_ = v_reuseFailAlloc_1818_;
goto v_reusejp_1816_;
}
v_reusejp_1816_:
{
return v___x_1817_;
}
}
case 1:
{
lean_object* v_const_1819_; lean_object* v_var_1820_; lean_object* v___x_1822_; uint8_t v_isShared_1823_; uint8_t v_isSharedCheck_1831_; 
lean_dec(v_k_1807_);
v_const_1819_ = lean_ctor_get(v_v_1808_, 0);
v_var_1820_ = lean_ctor_get(v_v_1808_, 1);
v_isSharedCheck_1831_ = !lean_is_exclusive(v_v_1808_);
if (v_isSharedCheck_1831_ == 0)
{
v___x_1822_ = v_v_1808_;
v_isShared_1823_ = v_isSharedCheck_1831_;
goto v_resetjp_1821_;
}
else
{
lean_inc(v_var_1820_);
lean_inc(v_const_1819_);
lean_dec(v_v_1808_);
v___x_1822_ = lean_box(0);
v_isShared_1823_ = v_isSharedCheck_1831_;
goto v_resetjp_1821_;
}
v_resetjp_1821_:
{
lean_object* v___x_1824_; lean_object* v___x_1826_; 
v___x_1824_ = l_Lean_Level_Canonical_VarNode_addVar(v_v_1802_, v_k_1803_, v_var_1820_);
if (v_isShared_1823_ == 0)
{
lean_ctor_set(v___x_1822_, 1, v___x_1824_);
v___x_1826_ = v___x_1822_;
goto v_reusejp_1825_;
}
else
{
lean_object* v_reuseFailAlloc_1830_; 
v_reuseFailAlloc_1830_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1830_, 0, v_const_1819_);
lean_ctor_set(v_reuseFailAlloc_1830_, 1, v___x_1824_);
v___x_1826_ = v_reuseFailAlloc_1830_;
goto v_reusejp_1825_;
}
v_reusejp_1825_:
{
lean_object* v___x_1828_; 
if (v_isShared_1813_ == 0)
{
lean_ctor_set(v___x_1812_, 2, v___x_1826_);
lean_ctor_set(v___x_1812_, 1, v_k_1804_);
v___x_1828_ = v___x_1812_;
goto v_reusejp_1827_;
}
else
{
lean_object* v_reuseFailAlloc_1829_; 
v_reuseFailAlloc_1829_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1829_, 0, v_size_1806_);
lean_ctor_set(v_reuseFailAlloc_1829_, 1, v_k_1804_);
lean_ctor_set(v_reuseFailAlloc_1829_, 2, v___x_1826_);
lean_ctor_set(v_reuseFailAlloc_1829_, 3, v_l_1809_);
lean_ctor_set(v_reuseFailAlloc_1829_, 4, v_r_1810_);
v___x_1828_ = v_reuseFailAlloc_1829_;
goto v_reusejp_1827_;
}
v_reusejp_1827_:
{
return v___x_1828_;
}
}
}
}
default: 
{
lean_object* v___x_1832_; lean_object* v___x_1834_; 
v___x_1832_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Lean_Level_Canonical_NormLevel_addVar_spec__1(v_v_1802_, v_k_1803_, v_k_1804_, v_r_1810_);
if (v_isShared_1813_ == 0)
{
lean_ctor_set(v___x_1812_, 4, v___x_1832_);
v___x_1834_ = v___x_1812_;
goto v_reusejp_1833_;
}
else
{
lean_object* v_reuseFailAlloc_1835_; 
v_reuseFailAlloc_1835_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1835_, 0, v_size_1806_);
lean_ctor_set(v_reuseFailAlloc_1835_, 1, v_k_1807_);
lean_ctor_set(v_reuseFailAlloc_1835_, 2, v_v_1808_);
lean_ctor_set(v_reuseFailAlloc_1835_, 3, v_l_1809_);
lean_ctor_set(v_reuseFailAlloc_1835_, 4, v___x_1832_);
v___x_1834_ = v_reuseFailAlloc_1835_;
goto v_reusejp_1833_;
}
v_reusejp_1833_:
{
return v___x_1834_;
}
}
}
}
}
else
{
lean_dec(v_k_1804_);
lean_dec(v_k_1803_);
lean_dec(v_v_1802_);
return v_t_1805_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_NormLevel_addVar(lean_object* v_v_1837_, lean_object* v_k_1838_, lean_object* v_path_x27_1839_, lean_object* v_s_1840_){
_start:
{
lean_object* v___x_1841_; 
v___x_1841_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Lean_Level_Canonical_NormLevel_addVar_spec__1(v_v_1837_, v_k_1838_, v_path_x27_1839_, v_s_1840_);
return v___x_1841_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg___lam__0(lean_object* v_v_1842_, lean_object* v_k_1843_, lean_object* v_x_1844_){
_start:
{
if (lean_obj_tag(v_x_1844_) == 0)
{
lean_object* v___x_1845_; lean_object* v___x_1846_; lean_object* v___x_1847_; lean_object* v___x_1848_; lean_object* v___x_1849_; lean_object* v___x_1850_; 
v___x_1845_ = lean_unsigned_to_nat(0u);
v___x_1846_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1846_, 0, v_v_1842_);
lean_ctor_set(v___x_1846_, 1, v_k_1843_);
v___x_1847_ = lean_box(0);
v___x_1848_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1848_, 0, v___x_1846_);
lean_ctor_set(v___x_1848_, 1, v___x_1847_);
v___x_1849_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1849_, 0, v___x_1845_);
lean_ctor_set(v___x_1849_, 1, v___x_1848_);
v___x_1850_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1850_, 0, v___x_1849_);
return v___x_1850_;
}
else
{
lean_object* v_val_1851_; lean_object* v___x_1853_; uint8_t v_isShared_1854_; uint8_t v_isSharedCheck_1868_; 
v_val_1851_ = lean_ctor_get(v_x_1844_, 0);
v_isSharedCheck_1868_ = !lean_is_exclusive(v_x_1844_);
if (v_isSharedCheck_1868_ == 0)
{
v___x_1853_ = v_x_1844_;
v_isShared_1854_ = v_isSharedCheck_1868_;
goto v_resetjp_1852_;
}
else
{
lean_inc(v_val_1851_);
lean_dec(v_x_1844_);
v___x_1853_ = lean_box(0);
v_isShared_1854_ = v_isSharedCheck_1868_;
goto v_resetjp_1852_;
}
v_resetjp_1852_:
{
lean_object* v_const_1855_; lean_object* v_var_1856_; lean_object* v___x_1858_; uint8_t v_isShared_1859_; uint8_t v_isSharedCheck_1867_; 
v_const_1855_ = lean_ctor_get(v_val_1851_, 0);
v_var_1856_ = lean_ctor_get(v_val_1851_, 1);
v_isSharedCheck_1867_ = !lean_is_exclusive(v_val_1851_);
if (v_isSharedCheck_1867_ == 0)
{
v___x_1858_ = v_val_1851_;
v_isShared_1859_ = v_isSharedCheck_1867_;
goto v_resetjp_1857_;
}
else
{
lean_inc(v_var_1856_);
lean_inc(v_const_1855_);
lean_dec(v_val_1851_);
v___x_1858_ = lean_box(0);
v_isShared_1859_ = v_isSharedCheck_1867_;
goto v_resetjp_1857_;
}
v_resetjp_1857_:
{
lean_object* v___x_1860_; lean_object* v___x_1862_; 
v___x_1860_ = l_Lean_Level_Canonical_VarNode_addVar(v_v_1842_, v_k_1843_, v_var_1856_);
if (v_isShared_1859_ == 0)
{
lean_ctor_set(v___x_1858_, 1, v___x_1860_);
v___x_1862_ = v___x_1858_;
goto v_reusejp_1861_;
}
else
{
lean_object* v_reuseFailAlloc_1866_; 
v_reuseFailAlloc_1866_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1866_, 0, v_const_1855_);
lean_ctor_set(v_reuseFailAlloc_1866_, 1, v___x_1860_);
v___x_1862_ = v_reuseFailAlloc_1866_;
goto v_reusejp_1861_;
}
v_reusejp_1861_:
{
lean_object* v___x_1864_; 
if (v_isShared_1854_ == 0)
{
lean_ctor_set(v___x_1853_, 0, v___x_1862_);
v___x_1864_ = v___x_1853_;
goto v_reusejp_1863_;
}
else
{
lean_object* v_reuseFailAlloc_1865_; 
v_reuseFailAlloc_1865_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1865_, 0, v___x_1862_);
v___x_1864_ = v_reuseFailAlloc_1865_;
goto v_reusejp_1863_;
}
v_reusejp_1863_:
{
return v___x_1864_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg(lean_object* v_v_1869_, lean_object* v_k_1870_, lean_object* v_k_1871_, lean_object* v_t_1872_){
_start:
{
if (lean_obj_tag(v_t_1872_) == 0)
{
lean_object* v_size_1873_; lean_object* v_k_1874_; lean_object* v_v_1875_; lean_object* v_l_1876_; lean_object* v_r_1877_; lean_object* v___x_1879_; uint8_t v_isShared_1880_; uint8_t v_isSharedCheck_1892_; 
v_size_1873_ = lean_ctor_get(v_t_1872_, 0);
v_k_1874_ = lean_ctor_get(v_t_1872_, 1);
v_v_1875_ = lean_ctor_get(v_t_1872_, 2);
v_l_1876_ = lean_ctor_get(v_t_1872_, 3);
v_r_1877_ = lean_ctor_get(v_t_1872_, 4);
v_isSharedCheck_1892_ = !lean_is_exclusive(v_t_1872_);
if (v_isSharedCheck_1892_ == 0)
{
v___x_1879_ = v_t_1872_;
v_isShared_1880_ = v_isSharedCheck_1892_;
goto v_resetjp_1878_;
}
else
{
lean_inc(v_r_1877_);
lean_inc(v_l_1876_);
lean_inc(v_v_1875_);
lean_inc(v_k_1874_);
lean_inc(v_size_1873_);
lean_dec(v_t_1872_);
v___x_1879_ = lean_box(0);
v_isShared_1880_ = v_isSharedCheck_1892_;
goto v_resetjp_1878_;
}
v_resetjp_1878_:
{
uint8_t v___x_1881_; 
v___x_1881_ = l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0(v_k_1871_, v_k_1874_);
switch(v___x_1881_)
{
case 0:
{
lean_object* v_impl_1882_; lean_object* v___x_1883_; 
lean_del_object(v___x_1879_);
lean_dec(v_size_1873_);
v_impl_1882_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg(v_v_1869_, v_k_1870_, v_k_1871_, v_l_1876_);
v___x_1883_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_1874_, v_v_1875_, v_impl_1882_, v_r_1877_);
return v___x_1883_;
}
case 1:
{
lean_object* v___x_1884_; lean_object* v___x_1885_; lean_object* v_val_1886_; lean_object* v___x_1888_; 
lean_dec(v_k_1874_);
v___x_1884_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1884_, 0, v_v_1875_);
v___x_1885_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg___lam__0(v_v_1869_, v_k_1870_, v___x_1884_);
v_val_1886_ = lean_ctor_get(v___x_1885_, 0);
lean_inc(v_val_1886_);
lean_dec(v___x_1885_);
if (v_isShared_1880_ == 0)
{
lean_ctor_set(v___x_1879_, 2, v_val_1886_);
lean_ctor_set(v___x_1879_, 1, v_k_1871_);
v___x_1888_ = v___x_1879_;
goto v_reusejp_1887_;
}
else
{
lean_object* v_reuseFailAlloc_1889_; 
v_reuseFailAlloc_1889_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1889_, 0, v_size_1873_);
lean_ctor_set(v_reuseFailAlloc_1889_, 1, v_k_1871_);
lean_ctor_set(v_reuseFailAlloc_1889_, 2, v_val_1886_);
lean_ctor_set(v_reuseFailAlloc_1889_, 3, v_l_1876_);
lean_ctor_set(v_reuseFailAlloc_1889_, 4, v_r_1877_);
v___x_1888_ = v_reuseFailAlloc_1889_;
goto v_reusejp_1887_;
}
v_reusejp_1887_:
{
return v___x_1888_;
}
}
default: 
{
lean_object* v_impl_1890_; lean_object* v___x_1891_; 
lean_del_object(v___x_1879_);
lean_dec(v_size_1873_);
v_impl_1890_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg(v_v_1869_, v_k_1870_, v_k_1871_, v_r_1877_);
v___x_1891_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_1874_, v_v_1875_, v_l_1876_, v_impl_1890_);
return v___x_1891_;
}
}
}
}
else
{
lean_object* v___x_1893_; lean_object* v___x_1894_; lean_object* v_val_1895_; lean_object* v___x_1896_; lean_object* v___x_1897_; 
v___x_1893_ = lean_box(0);
v___x_1894_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg___lam__0(v_v_1869_, v_k_1870_, v___x_1893_);
v_val_1895_ = lean_ctor_get(v___x_1894_, 0);
lean_inc(v_val_1895_);
lean_dec(v___x_1894_);
v___x_1896_ = lean_unsigned_to_nat(1u);
v___x_1897_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1897_, 0, v___x_1896_);
lean_ctor_set(v___x_1897_, 1, v_k_1871_);
lean_ctor_set(v___x_1897_, 2, v_val_1895_);
lean_ctor_set(v___x_1897_, 3, v_t_1872_);
lean_ctor_set(v___x_1897_, 4, v_t_1872_);
return v___x_1897_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_NormLevel_addNode(lean_object* v_v_1898_, lean_object* v_k_1899_, lean_object* v_path_x27_1900_, lean_object* v_s_1901_){
_start:
{
lean_object* v___x_1902_; 
v___x_1902_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg(v_v_1898_, v_k_1899_, v_path_x27_1900_, v_s_1901_);
return v___x_1902_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0(lean_object* v_v_1903_, lean_object* v_k_1904_, lean_object* v_k_1905_, lean_object* v_t_1906_, lean_object* v_hl_1907_){
_start:
{
lean_object* v___x_1908_; 
v___x_1908_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg(v_v_1903_, v_k_1904_, v_k_1905_, v_t_1906_);
return v___x_1908_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg___lam__0(lean_object* v_k_1909_, lean_object* v_x_1910_){
_start:
{
if (lean_obj_tag(v_x_1910_) == 0)
{
lean_object* v___x_1911_; lean_object* v___x_1912_; lean_object* v___x_1913_; 
v___x_1911_ = lean_box(0);
v___x_1912_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1912_, 0, v_k_1909_);
lean_ctor_set(v___x_1912_, 1, v___x_1911_);
v___x_1913_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1913_, 0, v___x_1912_);
return v___x_1913_;
}
else
{
lean_object* v_val_1914_; lean_object* v___x_1916_; uint8_t v_isShared_1917_; uint8_t v_isSharedCheck_1933_; 
v_val_1914_ = lean_ctor_get(v_x_1910_, 0);
v_isSharedCheck_1933_ = !lean_is_exclusive(v_x_1910_);
if (v_isSharedCheck_1933_ == 0)
{
v___x_1916_ = v_x_1910_;
v_isShared_1917_ = v_isSharedCheck_1933_;
goto v_resetjp_1915_;
}
else
{
lean_inc(v_val_1914_);
lean_dec(v_x_1910_);
v___x_1916_ = lean_box(0);
v_isShared_1917_ = v_isSharedCheck_1933_;
goto v_resetjp_1915_;
}
v_resetjp_1915_:
{
lean_object* v_const_1918_; lean_object* v_var_1919_; lean_object* v___x_1921_; uint8_t v_isShared_1922_; uint8_t v_isSharedCheck_1932_; 
v_const_1918_ = lean_ctor_get(v_val_1914_, 0);
v_var_1919_ = lean_ctor_get(v_val_1914_, 1);
v_isSharedCheck_1932_ = !lean_is_exclusive(v_val_1914_);
if (v_isSharedCheck_1932_ == 0)
{
v___x_1921_ = v_val_1914_;
v_isShared_1922_ = v_isSharedCheck_1932_;
goto v_resetjp_1920_;
}
else
{
lean_inc(v_var_1919_);
lean_inc(v_const_1918_);
lean_dec(v_val_1914_);
v___x_1921_ = lean_box(0);
v_isShared_1922_ = v_isSharedCheck_1932_;
goto v_resetjp_1920_;
}
v_resetjp_1920_:
{
lean_object* v___y_1924_; uint8_t v___x_1931_; 
v___x_1931_ = lean_nat_dec_le(v_k_1909_, v_const_1918_);
if (v___x_1931_ == 0)
{
lean_dec(v_const_1918_);
v___y_1924_ = v_k_1909_;
goto v___jp_1923_;
}
else
{
lean_dec(v_k_1909_);
v___y_1924_ = v_const_1918_;
goto v___jp_1923_;
}
v___jp_1923_:
{
lean_object* v___x_1926_; 
if (v_isShared_1922_ == 0)
{
lean_ctor_set(v___x_1921_, 0, v___y_1924_);
v___x_1926_ = v___x_1921_;
goto v_reusejp_1925_;
}
else
{
lean_object* v_reuseFailAlloc_1930_; 
v_reuseFailAlloc_1930_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1930_, 0, v___y_1924_);
lean_ctor_set(v_reuseFailAlloc_1930_, 1, v_var_1919_);
v___x_1926_ = v_reuseFailAlloc_1930_;
goto v_reusejp_1925_;
}
v_reusejp_1925_:
{
lean_object* v___x_1928_; 
if (v_isShared_1917_ == 0)
{
lean_ctor_set(v___x_1916_, 0, v___x_1926_);
v___x_1928_ = v___x_1916_;
goto v_reusejp_1927_;
}
else
{
lean_object* v_reuseFailAlloc_1929_; 
v_reuseFailAlloc_1929_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1929_, 0, v___x_1926_);
v___x_1928_ = v_reuseFailAlloc_1929_;
goto v_reusejp_1927_;
}
v_reusejp_1927_:
{
return v___x_1928_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg(lean_object* v_k_1934_, lean_object* v_k_1935_, lean_object* v_t_1936_){
_start:
{
if (lean_obj_tag(v_t_1936_) == 0)
{
lean_object* v_size_1937_; lean_object* v_k_1938_; lean_object* v_v_1939_; lean_object* v_l_1940_; lean_object* v_r_1941_; lean_object* v___x_1943_; uint8_t v_isShared_1944_; uint8_t v_isSharedCheck_1956_; 
v_size_1937_ = lean_ctor_get(v_t_1936_, 0);
v_k_1938_ = lean_ctor_get(v_t_1936_, 1);
v_v_1939_ = lean_ctor_get(v_t_1936_, 2);
v_l_1940_ = lean_ctor_get(v_t_1936_, 3);
v_r_1941_ = lean_ctor_get(v_t_1936_, 4);
v_isSharedCheck_1956_ = !lean_is_exclusive(v_t_1936_);
if (v_isSharedCheck_1956_ == 0)
{
v___x_1943_ = v_t_1936_;
v_isShared_1944_ = v_isSharedCheck_1956_;
goto v_resetjp_1942_;
}
else
{
lean_inc(v_r_1941_);
lean_inc(v_l_1940_);
lean_inc(v_v_1939_);
lean_inc(v_k_1938_);
lean_inc(v_size_1937_);
lean_dec(v_t_1936_);
v___x_1943_ = lean_box(0);
v_isShared_1944_ = v_isSharedCheck_1956_;
goto v_resetjp_1942_;
}
v_resetjp_1942_:
{
uint8_t v___x_1945_; 
v___x_1945_ = l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0(v_k_1935_, v_k_1938_);
switch(v___x_1945_)
{
case 0:
{
lean_object* v_impl_1946_; lean_object* v___x_1947_; 
lean_del_object(v___x_1943_);
lean_dec(v_size_1937_);
v_impl_1946_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg(v_k_1934_, v_k_1935_, v_l_1940_);
v___x_1947_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_1938_, v_v_1939_, v_impl_1946_, v_r_1941_);
return v___x_1947_;
}
case 1:
{
lean_object* v___x_1948_; lean_object* v___x_1949_; lean_object* v_val_1950_; lean_object* v___x_1952_; 
lean_dec(v_k_1938_);
v___x_1948_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1948_, 0, v_v_1939_);
v___x_1949_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg___lam__0(v_k_1934_, v___x_1948_);
v_val_1950_ = lean_ctor_get(v___x_1949_, 0);
lean_inc(v_val_1950_);
lean_dec(v___x_1949_);
if (v_isShared_1944_ == 0)
{
lean_ctor_set(v___x_1943_, 2, v_val_1950_);
lean_ctor_set(v___x_1943_, 1, v_k_1935_);
v___x_1952_ = v___x_1943_;
goto v_reusejp_1951_;
}
else
{
lean_object* v_reuseFailAlloc_1953_; 
v_reuseFailAlloc_1953_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1953_, 0, v_size_1937_);
lean_ctor_set(v_reuseFailAlloc_1953_, 1, v_k_1935_);
lean_ctor_set(v_reuseFailAlloc_1953_, 2, v_val_1950_);
lean_ctor_set(v_reuseFailAlloc_1953_, 3, v_l_1940_);
lean_ctor_set(v_reuseFailAlloc_1953_, 4, v_r_1941_);
v___x_1952_ = v_reuseFailAlloc_1953_;
goto v_reusejp_1951_;
}
v_reusejp_1951_:
{
return v___x_1952_;
}
}
default: 
{
lean_object* v_impl_1954_; lean_object* v___x_1955_; 
lean_del_object(v___x_1943_);
lean_dec(v_size_1937_);
v_impl_1954_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg(v_k_1934_, v_k_1935_, v_r_1941_);
v___x_1955_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_1938_, v_v_1939_, v_l_1940_, v_impl_1954_);
return v___x_1955_;
}
}
}
}
else
{
lean_object* v___x_1957_; lean_object* v___x_1958_; lean_object* v_val_1959_; lean_object* v___x_1960_; lean_object* v___x_1961_; 
v___x_1957_ = lean_box(0);
v___x_1958_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg___lam__0(v_k_1934_, v___x_1957_);
v_val_1959_ = lean_ctor_get(v___x_1958_, 0);
lean_inc(v_val_1959_);
lean_dec(v___x_1958_);
v___x_1960_ = lean_unsigned_to_nat(1u);
v___x_1961_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1961_, 0, v___x_1960_);
lean_ctor_set(v___x_1961_, 1, v_k_1935_);
lean_ctor_set(v___x_1961_, 2, v_val_1959_);
lean_ctor_set(v___x_1961_, 3, v_t_1936_);
lean_ctor_set(v___x_1961_, 4, v_t_1936_);
return v___x_1961_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_NormLevel_addConst(lean_object* v_k_1962_, lean_object* v_path_1963_, lean_object* v_acc_1964_){
_start:
{
lean_object* v___x_1965_; uint8_t v___x_1966_; 
v___x_1965_ = lean_unsigned_to_nat(0u);
v___x_1966_ = lean_nat_dec_eq(v_k_1962_, v___x_1965_);
if (v___x_1966_ == 0)
{
lean_object* v___x_1967_; uint8_t v___x_1968_; 
v___x_1967_ = lean_unsigned_to_nat(1u);
v___x_1968_ = lean_nat_dec_eq(v_k_1962_, v___x_1967_);
if (v___x_1968_ == 0)
{
lean_object* v___x_1969_; 
v___x_1969_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg(v_k_1962_, v_path_1963_, v_acc_1964_);
return v___x_1969_;
}
else
{
uint8_t v___x_1970_; 
v___x_1970_ = l_List_isEmpty___redArg(v_path_1963_);
if (v___x_1970_ == 0)
{
lean_dec(v_path_1963_);
lean_dec(v_k_1962_);
return v_acc_1964_;
}
else
{
lean_object* v___x_1971_; 
v___x_1971_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg(v_k_1962_, v_path_1963_, v_acc_1964_);
return v___x_1971_;
}
}
}
else
{
lean_dec(v_path_1963_);
lean_dec(v_k_1962_);
return v_acc_1964_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0(lean_object* v_k_1972_, lean_object* v_k_1973_, lean_object* v_t_1974_, lean_object* v_hl_1975_){
_start:
{
lean_object* v___x_1976_; 
v___x_1976_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg(v_k_1972_, v_k_1973_, v_t_1974_);
return v___x_1976_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_normalizeAux(lean_object* v_l_1977_, lean_object* v_path_1978_, lean_object* v_k_1979_, lean_object* v_acc_1980_){
_start:
{
lean_object* v_v_1982_; 
switch(lean_obj_tag(v_l_1977_))
{
case 0:
{
lean_object* v___x_1991_; 
v___x_1991_ = l_Lean_Level_Canonical_NormLevel_addConst(v_k_1979_, v_path_1978_, v_acc_1980_);
return v___x_1991_;
}
case 1:
{
lean_object* v_a_1992_; lean_object* v___x_1993_; lean_object* v___x_1994_; 
v_a_1992_ = lean_ctor_get(v_l_1977_, 0);
lean_inc(v_a_1992_);
lean_dec_ref_known(v_l_1977_, 1);
v___x_1993_ = lean_unsigned_to_nat(1u);
v___x_1994_ = lean_nat_add(v_k_1979_, v___x_1993_);
lean_dec(v_k_1979_);
v_l_1977_ = v_a_1992_;
v_k_1979_ = v___x_1994_;
goto _start;
}
case 2:
{
lean_object* v_a_1996_; lean_object* v_a_1997_; lean_object* v___x_1998_; 
v_a_1996_ = lean_ctor_get(v_l_1977_, 0);
lean_inc(v_a_1996_);
v_a_1997_ = lean_ctor_get(v_l_1977_, 1);
lean_inc(v_a_1997_);
lean_dec_ref_known(v_l_1977_, 2);
lean_inc(v_k_1979_);
lean_inc(v_path_1978_);
v___x_1998_ = l_Lean_Level_Canonical_normalizeAux(v_a_1996_, v_path_1978_, v_k_1979_, v_acc_1980_);
v_l_1977_ = v_a_1997_;
v_acc_1980_ = v___x_1998_;
goto _start;
}
case 3:
{
lean_object* v_a_2000_; lean_object* v_a_2001_; lean_object* v_v_2003_; 
v_a_2000_ = lean_ctor_get(v_l_1977_, 0);
lean_inc(v_a_2000_);
v_a_2001_ = lean_ctor_get(v_l_1977_, 1);
lean_inc(v_a_2001_);
lean_dec_ref_known(v_l_1977_, 2);
switch(lean_obj_tag(v_a_2001_))
{
case 0:
{
lean_object* v___x_2015_; 
lean_dec(v_a_2000_);
v___x_2015_ = l_Lean_Level_Canonical_NormLevel_addConst(v_k_1979_, v_path_1978_, v_acc_1980_);
return v___x_2015_;
}
case 1:
{
lean_object* v_a_2016_; lean_object* v___x_2017_; lean_object* v___x_2018_; lean_object* v___x_2019_; 
v_a_2016_ = lean_ctor_get(v_a_2001_, 0);
lean_inc(v_a_2016_);
lean_dec_ref_known(v_a_2001_, 1);
v___x_2017_ = lean_unsigned_to_nat(1u);
v___x_2018_ = lean_nat_add(v_k_1979_, v___x_2017_);
lean_inc(v_path_1978_);
v___x_2019_ = l_Lean_Level_Canonical_normalizeAux(v_a_2000_, v_path_1978_, v_k_1979_, v_acc_1980_);
v_l_1977_ = v_a_2016_;
v_k_1979_ = v___x_2018_;
v_acc_1980_ = v___x_2019_;
goto _start;
}
case 2:
{
lean_object* v_a_2021_; lean_object* v_a_2022_; lean_object* v___x_2023_; lean_object* v___x_2024_; lean_object* v___x_2025_; 
v_a_2021_ = lean_ctor_get(v_a_2001_, 0);
lean_inc(v_a_2021_);
v_a_2022_ = lean_ctor_get(v_a_2001_, 1);
lean_inc(v_a_2022_);
lean_dec_ref_known(v_a_2001_, 2);
lean_inc(v_a_2000_);
v___x_2023_ = l_Lean_Level_imax___override(v_a_2000_, v_a_2022_);
v___x_2024_ = l_Lean_Level_imax___override(v_a_2000_, v_a_2021_);
lean_inc(v_k_1979_);
lean_inc(v_path_1978_);
v___x_2025_ = l_Lean_Level_Canonical_normalizeAux(v___x_2024_, v_path_1978_, v_k_1979_, v_acc_1980_);
v_l_1977_ = v___x_2023_;
v_acc_1980_ = v___x_2025_;
goto _start;
}
case 3:
{
lean_object* v_a_2027_; lean_object* v___x_2028_; lean_object* v___x_2029_; 
v_a_2027_ = lean_ctor_get(v_a_2001_, 1);
lean_inc(v_a_2027_);
v___x_2028_ = l_Lean_Level_imax___override(v_a_2000_, v_a_2027_);
lean_inc(v_k_1979_);
lean_inc(v_path_1978_);
v___x_2029_ = l_Lean_Level_Canonical_normalizeAux(v___x_2028_, v_path_1978_, v_k_1979_, v_acc_1980_);
v_l_1977_ = v_a_2001_;
v_acc_1980_ = v___x_2029_;
goto _start;
}
default: 
{
lean_object* v_a_2031_; 
v_a_2031_ = lean_ctor_get(v_a_2001_, 0);
lean_inc(v_a_2031_);
lean_dec(v_a_2001_);
v_v_2003_ = v_a_2031_;
goto v___jp_2002_;
}
}
v___jp_2002_:
{
lean_object* v___x_2004_; lean_object* v___x_2005_; 
v___x_2004_ = ((lean_object*)(l_Lean_Level_Canonical_instOrdName___closed__0));
lean_inc(v_path_1978_);
lean_inc(v_v_2003_);
v___x_2005_ = l_Lean_Level_Canonical_orderedInsert___redArg(v___x_2004_, v_v_2003_, v_path_1978_);
if (lean_obj_tag(v___x_2005_) == 0)
{
lean_object* v___x_2006_; uint8_t v___x_2007_; 
v___x_2006_ = lean_unsigned_to_nat(0u);
v___x_2007_ = lean_nat_dec_eq(v_k_1979_, v___x_2006_);
if (v___x_2007_ == 0)
{
lean_object* v___x_2008_; 
lean_inc(v_path_1978_);
lean_inc(v_k_1979_);
v___x_2008_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Lean_Level_Canonical_NormLevel_addVar_spec__1(v_v_2003_, v_k_1979_, v_path_1978_, v_acc_1980_);
v_l_1977_ = v_a_2000_;
v_acc_1980_ = v___x_2008_;
goto _start;
}
else
{
lean_dec(v_v_2003_);
v_l_1977_ = v_a_2000_;
goto _start;
}
}
else
{
lean_object* v_val_2011_; lean_object* v___x_2012_; lean_object* v___x_2013_; 
v_val_2011_ = lean_ctor_get(v___x_2005_, 0);
lean_inc_n(v_val_2011_, 2);
lean_dec_ref_known(v___x_2005_, 1);
lean_inc_n(v_k_1979_, 2);
v___x_2012_ = l_Lean_Level_Canonical_NormLevel_addConst(v_k_1979_, v_path_1978_, v_acc_1980_);
v___x_2013_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg(v_v_2003_, v_k_1979_, v_val_2011_, v___x_2012_);
v_l_1977_ = v_a_2000_;
v_path_1978_ = v_val_2011_;
v_acc_1980_ = v___x_2013_;
goto _start;
}
}
}
default: 
{
lean_object* v_a_2032_; 
v_a_2032_ = lean_ctor_get(v_l_1977_, 0);
lean_inc(v_a_2032_);
lean_dec(v_l_1977_);
v_v_1982_ = v_a_2032_;
goto v___jp_1981_;
}
}
v___jp_1981_:
{
lean_object* v___x_1983_; lean_object* v___x_1984_; 
v___x_1983_ = ((lean_object*)(l_Lean_Level_Canonical_instOrdName___closed__0));
lean_inc(v_path_1978_);
lean_inc(v_v_1982_);
v___x_1984_ = l_Lean_Level_Canonical_orderedInsert___redArg(v___x_1983_, v_v_1982_, v_path_1978_);
if (lean_obj_tag(v___x_1984_) == 0)
{
lean_object* v___x_1985_; uint8_t v___x_1986_; 
v___x_1985_ = lean_unsigned_to_nat(0u);
v___x_1986_ = lean_nat_dec_eq(v_k_1979_, v___x_1985_);
if (v___x_1986_ == 0)
{
lean_object* v___x_1987_; 
v___x_1987_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Lean_Level_Canonical_NormLevel_addVar_spec__1(v_v_1982_, v_k_1979_, v_path_1978_, v_acc_1980_);
return v___x_1987_;
}
else
{
lean_dec(v_v_1982_);
lean_dec(v_k_1979_);
lean_dec(v_path_1978_);
return v_acc_1980_;
}
}
else
{
lean_object* v_val_1988_; lean_object* v___x_1989_; lean_object* v___x_1990_; 
v_val_1988_ = lean_ctor_get(v___x_1984_, 0);
lean_inc(v_val_1988_);
lean_dec_ref_known(v___x_1984_, 1);
lean_inc(v_k_1979_);
v___x_1989_ = l_Lean_Level_Canonical_NormLevel_addConst(v_k_1979_, v_path_1978_, v_acc_1980_);
v___x_1990_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg(v_v_1982_, v_k_1979_, v_val_1988_, v___x_1989_);
return v___x_1990_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_subsumeVars(lean_object* v_x_2033_, lean_object* v_x_2034_){
_start:
{
if (lean_obj_tag(v_x_2033_) == 0)
{
lean_dec(v_x_2034_);
return v_x_2033_;
}
else
{
if (lean_obj_tag(v_x_2034_) == 0)
{
return v_x_2033_;
}
else
{
lean_object* v_head_2035_; lean_object* v_head_2036_; lean_object* v_tail_2037_; lean_object* v_tail_2038_; lean_object* v_var_2039_; lean_object* v_offset_2040_; lean_object* v_var_2041_; lean_object* v_offset_2042_; uint8_t v___x_2043_; 
v_head_2035_ = lean_ctor_get(v_x_2033_, 0);
v_head_2036_ = lean_ctor_get(v_x_2034_, 0);
v_tail_2037_ = lean_ctor_get(v_x_2033_, 1);
v_tail_2038_ = lean_ctor_get(v_x_2034_, 1);
v_var_2039_ = lean_ctor_get(v_head_2035_, 0);
v_offset_2040_ = lean_ctor_get(v_head_2035_, 1);
v_var_2041_ = lean_ctor_get(v_head_2036_, 0);
v_offset_2042_ = lean_ctor_get(v_head_2036_, 1);
v___x_2043_ = l_Lean_Name_cmp(v_var_2039_, v_var_2041_);
switch(v___x_2043_)
{
case 0:
{
lean_object* v___x_2045_; uint8_t v_isShared_2046_; uint8_t v_isSharedCheck_2051_; 
lean_inc(v_tail_2037_);
lean_inc(v_head_2035_);
v_isSharedCheck_2051_ = !lean_is_exclusive(v_x_2033_);
if (v_isSharedCheck_2051_ == 0)
{
lean_object* v_unused_2052_; lean_object* v_unused_2053_; 
v_unused_2052_ = lean_ctor_get(v_x_2033_, 1);
lean_dec(v_unused_2052_);
v_unused_2053_ = lean_ctor_get(v_x_2033_, 0);
lean_dec(v_unused_2053_);
v___x_2045_ = v_x_2033_;
v_isShared_2046_ = v_isSharedCheck_2051_;
goto v_resetjp_2044_;
}
else
{
lean_dec(v_x_2033_);
v___x_2045_ = lean_box(0);
v_isShared_2046_ = v_isSharedCheck_2051_;
goto v_resetjp_2044_;
}
v_resetjp_2044_:
{
lean_object* v___x_2047_; lean_object* v___x_2049_; 
v___x_2047_ = l_Lean_Level_Canonical_subsumeVars(v_tail_2037_, v_x_2034_);
if (v_isShared_2046_ == 0)
{
lean_ctor_set(v___x_2045_, 1, v___x_2047_);
v___x_2049_ = v___x_2045_;
goto v_reusejp_2048_;
}
else
{
lean_object* v_reuseFailAlloc_2050_; 
v_reuseFailAlloc_2050_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2050_, 0, v_head_2035_);
lean_ctor_set(v_reuseFailAlloc_2050_, 1, v___x_2047_);
v___x_2049_ = v_reuseFailAlloc_2050_;
goto v_reusejp_2048_;
}
v_reusejp_2048_:
{
return v___x_2049_;
}
}
}
case 1:
{
lean_object* v___x_2055_; uint8_t v_isShared_2056_; uint8_t v_isSharedCheck_2063_; 
lean_inc(v_offset_2042_);
lean_inc(v_tail_2038_);
lean_inc(v_tail_2037_);
lean_inc(v_head_2035_);
lean_dec_ref_known(v_x_2033_, 2);
v_isSharedCheck_2063_ = !lean_is_exclusive(v_x_2034_);
if (v_isSharedCheck_2063_ == 0)
{
lean_object* v_unused_2064_; lean_object* v_unused_2065_; 
v_unused_2064_ = lean_ctor_get(v_x_2034_, 1);
lean_dec(v_unused_2064_);
v_unused_2065_ = lean_ctor_get(v_x_2034_, 0);
lean_dec(v_unused_2065_);
v___x_2055_ = v_x_2034_;
v_isShared_2056_ = v_isSharedCheck_2063_;
goto v_resetjp_2054_;
}
else
{
lean_dec(v_x_2034_);
v___x_2055_ = lean_box(0);
v_isShared_2056_ = v_isSharedCheck_2063_;
goto v_resetjp_2054_;
}
v_resetjp_2054_:
{
uint8_t v___x_2057_; 
v___x_2057_ = lean_nat_dec_le(v_offset_2040_, v_offset_2042_);
lean_dec(v_offset_2042_);
if (v___x_2057_ == 0)
{
lean_object* v___x_2058_; lean_object* v___x_2060_; 
v___x_2058_ = l_Lean_Level_Canonical_subsumeVars(v_tail_2037_, v_tail_2038_);
if (v_isShared_2056_ == 0)
{
lean_ctor_set(v___x_2055_, 1, v___x_2058_);
lean_ctor_set(v___x_2055_, 0, v_head_2035_);
v___x_2060_ = v___x_2055_;
goto v_reusejp_2059_;
}
else
{
lean_object* v_reuseFailAlloc_2061_; 
v_reuseFailAlloc_2061_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2061_, 0, v_head_2035_);
lean_ctor_set(v_reuseFailAlloc_2061_, 1, v___x_2058_);
v___x_2060_ = v_reuseFailAlloc_2061_;
goto v_reusejp_2059_;
}
v_reusejp_2059_:
{
return v___x_2060_;
}
}
else
{
lean_del_object(v___x_2055_);
lean_dec(v_head_2035_);
v_x_2033_ = v_tail_2037_;
v_x_2034_ = v_tail_2038_;
goto _start;
}
}
}
default: 
{
lean_inc(v_tail_2038_);
lean_dec_ref_known(v_x_2034_, 2);
v_x_2034_ = v_tail_2038_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Level_Canonical_Node_subsumeBy_spec__0(lean_object* v_x_2067_, lean_object* v_x_2068_){
_start:
{
if (lean_obj_tag(v_x_2068_) == 0)
{
lean_inc(v_x_2067_);
return v_x_2067_;
}
else
{
lean_object* v_head_2069_; lean_object* v_tail_2070_; lean_object* v_offset_2071_; uint8_t v___x_2072_; 
v_head_2069_ = lean_ctor_get(v_x_2068_, 0);
v_tail_2070_ = lean_ctor_get(v_x_2068_, 1);
v_offset_2071_ = lean_ctor_get(v_head_2069_, 1);
v___x_2072_ = lean_nat_dec_le(v_x_2067_, v_offset_2071_);
if (v___x_2072_ == 0)
{
v_x_2068_ = v_tail_2070_;
goto _start;
}
else
{
v_x_2067_ = v_offset_2071_;
v_x_2068_ = v_tail_2070_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Level_Canonical_Node_subsumeBy_spec__0___boxed(lean_object* v_x_2075_, lean_object* v_x_2076_){
_start:
{
lean_object* v_res_2077_; 
v_res_2077_ = l_List_foldl___at___00Lean_Level_Canonical_Node_subsumeBy_spec__0(v_x_2075_, v_x_2076_);
lean_dec(v_x_2076_);
lean_dec(v_x_2075_);
return v_res_2077_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_Node_subsumeBy(uint8_t v_same_2078_, lean_object* v_n_u2081_2079_, lean_object* v_n_u2082_2080_){
_start:
{
lean_object* v___y_2082_; lean_object* v_const_2095_; lean_object* v_var_2096_; lean_object* v___x_2097_; uint8_t v___x_2107_; 
v_const_2095_ = lean_ctor_get(v_n_u2081_2079_, 0);
v_var_2096_ = lean_ctor_get(v_n_u2081_2079_, 1);
v___x_2097_ = lean_unsigned_to_nat(0u);
v___x_2107_ = lean_nat_dec_eq(v_const_2095_, v___x_2097_);
if (v___x_2107_ == 0)
{
if (v_same_2078_ == 0)
{
lean_object* v_const_2108_; uint8_t v___x_2109_; 
v_const_2108_ = lean_ctor_get(v_n_u2082_2080_, 0);
v___x_2109_ = lean_nat_dec_lt(v_const_2108_, v_const_2095_);
if (v___x_2109_ == 0)
{
lean_inc(v_var_2096_);
lean_dec_ref(v_n_u2081_2079_);
goto v___jp_2098_;
}
else
{
goto v___jp_2100_;
}
}
else
{
goto v___jp_2100_;
}
}
else
{
v___y_2082_ = v_n_u2081_2079_;
goto v___jp_2081_;
}
v___jp_2081_:
{
if (v_same_2078_ == 0)
{
lean_object* v_var_2083_; uint8_t v___x_2084_; 
v_var_2083_ = lean_ctor_get(v_n_u2082_2080_, 1);
lean_inc(v_var_2083_);
lean_dec_ref(v_n_u2082_2080_);
v___x_2084_ = l_List_isEmpty___redArg(v_var_2083_);
if (v___x_2084_ == 0)
{
lean_object* v_const_2085_; lean_object* v_var_2086_; lean_object* v___x_2088_; uint8_t v_isShared_2089_; uint8_t v_isSharedCheck_2094_; 
v_const_2085_ = lean_ctor_get(v___y_2082_, 0);
v_var_2086_ = lean_ctor_get(v___y_2082_, 1);
v_isSharedCheck_2094_ = !lean_is_exclusive(v___y_2082_);
if (v_isSharedCheck_2094_ == 0)
{
v___x_2088_ = v___y_2082_;
v_isShared_2089_ = v_isSharedCheck_2094_;
goto v_resetjp_2087_;
}
else
{
lean_inc(v_var_2086_);
lean_inc(v_const_2085_);
lean_dec(v___y_2082_);
v___x_2088_ = lean_box(0);
v_isShared_2089_ = v_isSharedCheck_2094_;
goto v_resetjp_2087_;
}
v_resetjp_2087_:
{
lean_object* v___x_2090_; lean_object* v___x_2092_; 
v___x_2090_ = l_Lean_Level_Canonical_subsumeVars(v_var_2086_, v_var_2083_);
if (v_isShared_2089_ == 0)
{
lean_ctor_set(v___x_2088_, 1, v___x_2090_);
v___x_2092_ = v___x_2088_;
goto v_reusejp_2091_;
}
else
{
lean_object* v_reuseFailAlloc_2093_; 
v_reuseFailAlloc_2093_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2093_, 0, v_const_2085_);
lean_ctor_set(v_reuseFailAlloc_2093_, 1, v___x_2090_);
v___x_2092_ = v_reuseFailAlloc_2093_;
goto v_reusejp_2091_;
}
v_reusejp_2091_:
{
return v___x_2092_;
}
}
}
else
{
lean_dec(v_var_2083_);
return v___y_2082_;
}
}
else
{
lean_dec_ref(v_n_u2082_2080_);
return v___y_2082_;
}
}
v___jp_2098_:
{
lean_object* v___x_2099_; 
v___x_2099_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2099_, 0, v___x_2097_);
lean_ctor_set(v___x_2099_, 1, v_var_2096_);
v___y_2082_ = v___x_2099_;
goto v___jp_2081_;
}
v___jp_2100_:
{
lean_object* v_var_2101_; uint8_t v___x_2102_; 
v_var_2101_ = lean_ctor_get(v_n_u2082_2080_, 1);
v___x_2102_ = l_List_isEmpty___redArg(v_var_2101_);
if (v___x_2102_ == 0)
{
lean_object* v___x_2103_; lean_object* v___x_2104_; lean_object* v___x_2105_; uint8_t v___x_2106_; 
v___x_2103_ = l_List_foldl___at___00Lean_Level_Canonical_Node_subsumeBy_spec__0(v___x_2097_, v_var_2101_);
v___x_2104_ = lean_unsigned_to_nat(1u);
v___x_2105_ = lean_nat_add(v___x_2103_, v___x_2104_);
lean_dec(v___x_2103_);
v___x_2106_ = lean_nat_dec_lt(v___x_2105_, v_const_2095_);
lean_dec(v___x_2105_);
if (v___x_2106_ == 0)
{
lean_inc(v_var_2096_);
lean_dec_ref(v_n_u2081_2079_);
goto v___jp_2098_;
}
else
{
v___y_2082_ = v_n_u2081_2079_;
goto v___jp_2081_;
}
}
else
{
v___y_2082_ = v_n_u2081_2079_;
goto v___jp_2081_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_Node_subsumeBy___boxed(lean_object* v_same_2110_, lean_object* v_n_u2081_2111_, lean_object* v_n_u2082_2112_){
_start:
{
uint8_t v_same_boxed_2113_; lean_object* v_res_2114_; 
v_same_boxed_2113_ = lean_unbox(v_same_2110_);
v_res_2114_ = l_Lean_Level_Canonical_Node_subsumeBy(v_same_boxed_2113_, v_n_u2081_2111_, v_n_u2082_2112_);
return v_res_2114_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_Node_subsume(lean_object* v_p_u2081_2115_, lean_object* v_n_u2081_2116_, lean_object* v_p_u2082_2117_, lean_object* v_n_u2082_2118_){
_start:
{
lean_object* v___x_2119_; uint8_t v___x_2120_; 
v___x_2119_ = ((lean_object*)(l_Lean_Level_Canonical_instOrdName___closed__0));
lean_inc(v_p_u2081_2115_);
lean_inc(v_p_u2082_2117_);
v___x_2120_ = l_Lean_Level_Canonical_subset___redArg(v___x_2119_, v_p_u2082_2117_, v_p_u2081_2115_);
if (v___x_2120_ == 0)
{
lean_dec_ref(v_n_u2082_2118_);
lean_dec(v_p_u2082_2117_);
lean_dec(v_p_u2081_2115_);
return v_n_u2081_2116_;
}
else
{
lean_object* v___x_2121_; lean_object* v___x_2122_; uint8_t v___x_2123_; lean_object* v___x_2124_; 
v___x_2121_ = l_List_lengthTR___redArg(v_p_u2081_2115_);
lean_dec(v_p_u2081_2115_);
v___x_2122_ = l_List_lengthTR___redArg(v_p_u2082_2117_);
lean_dec(v_p_u2082_2117_);
v___x_2123_ = lean_nat_dec_eq(v___x_2121_, v___x_2122_);
lean_dec(v___x_2122_);
lean_dec(v___x_2121_);
v___x_2124_ = l_Lean_Level_Canonical_Node_subsumeBy(v___x_2123_, v_n_u2081_2116_, v_n_u2082_2118_);
return v___x_2124_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_minimize_spec__0_spec__0(lean_object* v_p_u2081_2125_, lean_object* v_init_2126_, lean_object* v_x_2127_){
_start:
{
if (lean_obj_tag(v_x_2127_) == 0)
{
lean_object* v_k_2128_; lean_object* v_v_2129_; lean_object* v_l_2130_; lean_object* v_r_2131_; lean_object* v___x_2132_; lean_object* v___x_2133_; 
v_k_2128_ = lean_ctor_get(v_x_2127_, 1);
lean_inc(v_k_2128_);
v_v_2129_ = lean_ctor_get(v_x_2127_, 2);
lean_inc(v_v_2129_);
v_l_2130_ = lean_ctor_get(v_x_2127_, 3);
lean_inc(v_l_2130_);
v_r_2131_ = lean_ctor_get(v_x_2127_, 4);
lean_inc(v_r_2131_);
lean_dec_ref_known(v_x_2127_, 5);
lean_inc_n(v_p_u2081_2125_, 2);
v___x_2132_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_minimize_spec__0_spec__0(v_p_u2081_2125_, v_init_2126_, v_l_2130_);
v___x_2133_ = l_Lean_Level_Canonical_Node_subsume(v_p_u2081_2125_, v___x_2132_, v_k_2128_, v_v_2129_);
v_init_2126_ = v___x_2133_;
v_x_2127_ = v_r_2131_;
goto _start;
}
else
{
lean_dec(v_p_u2081_2125_);
return v_init_2126_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_NormLevel_minimize(lean_object* v_acc_2135_, lean_object* v_p_u2081_2136_, lean_object* v_n_u2081_2137_){
_start:
{
lean_object* v___x_2138_; 
v___x_2138_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_minimize_spec__0_spec__0(v_p_u2081_2136_, v_n_u2081_2137_, v_acc_2135_);
return v___x_2138_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_minimize_spec__0(lean_object* v_p_u2081_2139_, lean_object* v_init_2140_, lean_object* v_t_2141_){
_start:
{
lean_object* v___x_2142_; 
v___x_2142_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_minimize_spec__0_spec__0(v_p_u2081_2139_, v_init_2140_, v_t_2141_);
return v___x_2142_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__0___redArg(lean_object* v_k_2143_, lean_object* v_v_2144_, lean_object* v_t_2145_){
_start:
{
if (lean_obj_tag(v_t_2145_) == 0)
{
lean_object* v_size_2146_; lean_object* v_k_2147_; lean_object* v_v_2148_; lean_object* v_l_2149_; lean_object* v_r_2150_; lean_object* v___x_2152_; uint8_t v_isShared_2153_; uint8_t v_isSharedCheck_2430_; 
v_size_2146_ = lean_ctor_get(v_t_2145_, 0);
v_k_2147_ = lean_ctor_get(v_t_2145_, 1);
v_v_2148_ = lean_ctor_get(v_t_2145_, 2);
v_l_2149_ = lean_ctor_get(v_t_2145_, 3);
v_r_2150_ = lean_ctor_get(v_t_2145_, 4);
v_isSharedCheck_2430_ = !lean_is_exclusive(v_t_2145_);
if (v_isSharedCheck_2430_ == 0)
{
v___x_2152_ = v_t_2145_;
v_isShared_2153_ = v_isSharedCheck_2430_;
goto v_resetjp_2151_;
}
else
{
lean_inc(v_r_2150_);
lean_inc(v_l_2149_);
lean_inc(v_v_2148_);
lean_inc(v_k_2147_);
lean_inc(v_size_2146_);
lean_dec(v_t_2145_);
v___x_2152_ = lean_box(0);
v_isShared_2153_ = v_isSharedCheck_2430_;
goto v_resetjp_2151_;
}
v_resetjp_2151_:
{
uint8_t v___x_2154_; 
v___x_2154_ = l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0(v_k_2143_, v_k_2147_);
switch(v___x_2154_)
{
case 0:
{
lean_object* v_impl_2155_; lean_object* v___x_2156_; 
lean_dec(v_size_2146_);
v_impl_2155_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__0___redArg(v_k_2143_, v_v_2144_, v_l_2149_);
v___x_2156_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_r_2150_) == 0)
{
lean_object* v_size_2157_; lean_object* v_size_2158_; lean_object* v_k_2159_; lean_object* v_v_2160_; lean_object* v_l_2161_; lean_object* v_r_2162_; lean_object* v___x_2163_; lean_object* v___x_2164_; uint8_t v___x_2165_; 
v_size_2157_ = lean_ctor_get(v_r_2150_, 0);
v_size_2158_ = lean_ctor_get(v_impl_2155_, 0);
v_k_2159_ = lean_ctor_get(v_impl_2155_, 1);
v_v_2160_ = lean_ctor_get(v_impl_2155_, 2);
v_l_2161_ = lean_ctor_get(v_impl_2155_, 3);
v_r_2162_ = lean_ctor_get(v_impl_2155_, 4);
lean_inc(v_r_2162_);
v___x_2163_ = lean_unsigned_to_nat(3u);
v___x_2164_ = lean_nat_mul(v___x_2163_, v_size_2157_);
v___x_2165_ = lean_nat_dec_lt(v___x_2164_, v_size_2158_);
lean_dec(v___x_2164_);
if (v___x_2165_ == 0)
{
lean_object* v___x_2166_; lean_object* v___x_2167_; lean_object* v___x_2169_; 
lean_dec(v_r_2162_);
v___x_2166_ = lean_nat_add(v___x_2156_, v_size_2158_);
v___x_2167_ = lean_nat_add(v___x_2166_, v_size_2157_);
lean_dec(v___x_2166_);
if (v_isShared_2153_ == 0)
{
lean_ctor_set(v___x_2152_, 3, v_impl_2155_);
lean_ctor_set(v___x_2152_, 0, v___x_2167_);
v___x_2169_ = v___x_2152_;
goto v_reusejp_2168_;
}
else
{
lean_object* v_reuseFailAlloc_2170_; 
v_reuseFailAlloc_2170_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2170_, 0, v___x_2167_);
lean_ctor_set(v_reuseFailAlloc_2170_, 1, v_k_2147_);
lean_ctor_set(v_reuseFailAlloc_2170_, 2, v_v_2148_);
lean_ctor_set(v_reuseFailAlloc_2170_, 3, v_impl_2155_);
lean_ctor_set(v_reuseFailAlloc_2170_, 4, v_r_2150_);
v___x_2169_ = v_reuseFailAlloc_2170_;
goto v_reusejp_2168_;
}
v_reusejp_2168_:
{
return v___x_2169_;
}
}
else
{
lean_object* v___x_2172_; uint8_t v_isShared_2173_; uint8_t v_isSharedCheck_2236_; 
lean_inc(v_l_2161_);
lean_inc(v_v_2160_);
lean_inc(v_k_2159_);
lean_inc(v_size_2158_);
v_isSharedCheck_2236_ = !lean_is_exclusive(v_impl_2155_);
if (v_isSharedCheck_2236_ == 0)
{
lean_object* v_unused_2237_; lean_object* v_unused_2238_; lean_object* v_unused_2239_; lean_object* v_unused_2240_; lean_object* v_unused_2241_; 
v_unused_2237_ = lean_ctor_get(v_impl_2155_, 4);
lean_dec(v_unused_2237_);
v_unused_2238_ = lean_ctor_get(v_impl_2155_, 3);
lean_dec(v_unused_2238_);
v_unused_2239_ = lean_ctor_get(v_impl_2155_, 2);
lean_dec(v_unused_2239_);
v_unused_2240_ = lean_ctor_get(v_impl_2155_, 1);
lean_dec(v_unused_2240_);
v_unused_2241_ = lean_ctor_get(v_impl_2155_, 0);
lean_dec(v_unused_2241_);
v___x_2172_ = v_impl_2155_;
v_isShared_2173_ = v_isSharedCheck_2236_;
goto v_resetjp_2171_;
}
else
{
lean_dec(v_impl_2155_);
v___x_2172_ = lean_box(0);
v_isShared_2173_ = v_isSharedCheck_2236_;
goto v_resetjp_2171_;
}
v_resetjp_2171_:
{
lean_object* v_size_2174_; lean_object* v_size_2175_; lean_object* v_k_2176_; lean_object* v_v_2177_; lean_object* v_l_2178_; lean_object* v_r_2179_; lean_object* v___x_2180_; lean_object* v___x_2181_; uint8_t v___x_2182_; 
v_size_2174_ = lean_ctor_get(v_l_2161_, 0);
v_size_2175_ = lean_ctor_get(v_r_2162_, 0);
v_k_2176_ = lean_ctor_get(v_r_2162_, 1);
v_v_2177_ = lean_ctor_get(v_r_2162_, 2);
v_l_2178_ = lean_ctor_get(v_r_2162_, 3);
v_r_2179_ = lean_ctor_get(v_r_2162_, 4);
v___x_2180_ = lean_unsigned_to_nat(2u);
v___x_2181_ = lean_nat_mul(v___x_2180_, v_size_2174_);
v___x_2182_ = lean_nat_dec_lt(v_size_2175_, v___x_2181_);
lean_dec(v___x_2181_);
if (v___x_2182_ == 0)
{
lean_object* v___x_2184_; uint8_t v_isShared_2185_; uint8_t v_isSharedCheck_2211_; 
lean_inc(v_r_2179_);
lean_inc(v_l_2178_);
lean_inc(v_v_2177_);
lean_inc(v_k_2176_);
v_isSharedCheck_2211_ = !lean_is_exclusive(v_r_2162_);
if (v_isSharedCheck_2211_ == 0)
{
lean_object* v_unused_2212_; lean_object* v_unused_2213_; lean_object* v_unused_2214_; lean_object* v_unused_2215_; lean_object* v_unused_2216_; 
v_unused_2212_ = lean_ctor_get(v_r_2162_, 4);
lean_dec(v_unused_2212_);
v_unused_2213_ = lean_ctor_get(v_r_2162_, 3);
lean_dec(v_unused_2213_);
v_unused_2214_ = lean_ctor_get(v_r_2162_, 2);
lean_dec(v_unused_2214_);
v_unused_2215_ = lean_ctor_get(v_r_2162_, 1);
lean_dec(v_unused_2215_);
v_unused_2216_ = lean_ctor_get(v_r_2162_, 0);
lean_dec(v_unused_2216_);
v___x_2184_ = v_r_2162_;
v_isShared_2185_ = v_isSharedCheck_2211_;
goto v_resetjp_2183_;
}
else
{
lean_dec(v_r_2162_);
v___x_2184_ = lean_box(0);
v_isShared_2185_ = v_isSharedCheck_2211_;
goto v_resetjp_2183_;
}
v_resetjp_2183_:
{
lean_object* v___x_2186_; lean_object* v___x_2187_; lean_object* v___y_2189_; lean_object* v___y_2190_; lean_object* v___y_2191_; lean_object* v___x_2199_; lean_object* v___y_2201_; 
v___x_2186_ = lean_nat_add(v___x_2156_, v_size_2158_);
lean_dec(v_size_2158_);
v___x_2187_ = lean_nat_add(v___x_2186_, v_size_2157_);
lean_dec(v___x_2186_);
v___x_2199_ = lean_nat_add(v___x_2156_, v_size_2174_);
if (lean_obj_tag(v_l_2178_) == 0)
{
lean_object* v_size_2209_; 
v_size_2209_ = lean_ctor_get(v_l_2178_, 0);
lean_inc(v_size_2209_);
v___y_2201_ = v_size_2209_;
goto v___jp_2200_;
}
else
{
lean_object* v___x_2210_; 
v___x_2210_ = lean_unsigned_to_nat(0u);
v___y_2201_ = v___x_2210_;
goto v___jp_2200_;
}
v___jp_2188_:
{
lean_object* v___x_2192_; lean_object* v___x_2194_; 
v___x_2192_ = lean_nat_add(v___y_2190_, v___y_2191_);
lean_dec(v___y_2191_);
lean_dec(v___y_2190_);
if (v_isShared_2185_ == 0)
{
lean_ctor_set(v___x_2184_, 4, v_r_2150_);
lean_ctor_set(v___x_2184_, 3, v_r_2179_);
lean_ctor_set(v___x_2184_, 2, v_v_2148_);
lean_ctor_set(v___x_2184_, 1, v_k_2147_);
lean_ctor_set(v___x_2184_, 0, v___x_2192_);
v___x_2194_ = v___x_2184_;
goto v_reusejp_2193_;
}
else
{
lean_object* v_reuseFailAlloc_2198_; 
v_reuseFailAlloc_2198_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2198_, 0, v___x_2192_);
lean_ctor_set(v_reuseFailAlloc_2198_, 1, v_k_2147_);
lean_ctor_set(v_reuseFailAlloc_2198_, 2, v_v_2148_);
lean_ctor_set(v_reuseFailAlloc_2198_, 3, v_r_2179_);
lean_ctor_set(v_reuseFailAlloc_2198_, 4, v_r_2150_);
v___x_2194_ = v_reuseFailAlloc_2198_;
goto v_reusejp_2193_;
}
v_reusejp_2193_:
{
lean_object* v___x_2196_; 
if (v_isShared_2173_ == 0)
{
lean_ctor_set(v___x_2172_, 4, v___x_2194_);
lean_ctor_set(v___x_2172_, 3, v___y_2189_);
lean_ctor_set(v___x_2172_, 2, v_v_2177_);
lean_ctor_set(v___x_2172_, 1, v_k_2176_);
lean_ctor_set(v___x_2172_, 0, v___x_2187_);
v___x_2196_ = v___x_2172_;
goto v_reusejp_2195_;
}
else
{
lean_object* v_reuseFailAlloc_2197_; 
v_reuseFailAlloc_2197_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2197_, 0, v___x_2187_);
lean_ctor_set(v_reuseFailAlloc_2197_, 1, v_k_2176_);
lean_ctor_set(v_reuseFailAlloc_2197_, 2, v_v_2177_);
lean_ctor_set(v_reuseFailAlloc_2197_, 3, v___y_2189_);
lean_ctor_set(v_reuseFailAlloc_2197_, 4, v___x_2194_);
v___x_2196_ = v_reuseFailAlloc_2197_;
goto v_reusejp_2195_;
}
v_reusejp_2195_:
{
return v___x_2196_;
}
}
}
v___jp_2200_:
{
lean_object* v___x_2202_; lean_object* v___x_2204_; 
v___x_2202_ = lean_nat_add(v___x_2199_, v___y_2201_);
lean_dec(v___y_2201_);
lean_dec(v___x_2199_);
if (v_isShared_2153_ == 0)
{
lean_ctor_set(v___x_2152_, 4, v_l_2178_);
lean_ctor_set(v___x_2152_, 3, v_l_2161_);
lean_ctor_set(v___x_2152_, 2, v_v_2160_);
lean_ctor_set(v___x_2152_, 1, v_k_2159_);
lean_ctor_set(v___x_2152_, 0, v___x_2202_);
v___x_2204_ = v___x_2152_;
goto v_reusejp_2203_;
}
else
{
lean_object* v_reuseFailAlloc_2208_; 
v_reuseFailAlloc_2208_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2208_, 0, v___x_2202_);
lean_ctor_set(v_reuseFailAlloc_2208_, 1, v_k_2159_);
lean_ctor_set(v_reuseFailAlloc_2208_, 2, v_v_2160_);
lean_ctor_set(v_reuseFailAlloc_2208_, 3, v_l_2161_);
lean_ctor_set(v_reuseFailAlloc_2208_, 4, v_l_2178_);
v___x_2204_ = v_reuseFailAlloc_2208_;
goto v_reusejp_2203_;
}
v_reusejp_2203_:
{
lean_object* v___x_2205_; 
v___x_2205_ = lean_nat_add(v___x_2156_, v_size_2157_);
if (lean_obj_tag(v_r_2179_) == 0)
{
lean_object* v_size_2206_; 
v_size_2206_ = lean_ctor_get(v_r_2179_, 0);
lean_inc(v_size_2206_);
v___y_2189_ = v___x_2204_;
v___y_2190_ = v___x_2205_;
v___y_2191_ = v_size_2206_;
goto v___jp_2188_;
}
else
{
lean_object* v___x_2207_; 
v___x_2207_ = lean_unsigned_to_nat(0u);
v___y_2189_ = v___x_2204_;
v___y_2190_ = v___x_2205_;
v___y_2191_ = v___x_2207_;
goto v___jp_2188_;
}
}
}
}
}
else
{
lean_object* v___x_2217_; lean_object* v___x_2218_; lean_object* v___x_2219_; lean_object* v___x_2220_; lean_object* v___x_2222_; 
lean_del_object(v___x_2152_);
v___x_2217_ = lean_nat_add(v___x_2156_, v_size_2158_);
lean_dec(v_size_2158_);
v___x_2218_ = lean_nat_add(v___x_2217_, v_size_2157_);
lean_dec(v___x_2217_);
v___x_2219_ = lean_nat_add(v___x_2156_, v_size_2157_);
v___x_2220_ = lean_nat_add(v___x_2219_, v_size_2175_);
lean_dec(v___x_2219_);
lean_inc_ref(v_r_2150_);
if (v_isShared_2173_ == 0)
{
lean_ctor_set(v___x_2172_, 4, v_r_2150_);
lean_ctor_set(v___x_2172_, 3, v_r_2162_);
lean_ctor_set(v___x_2172_, 2, v_v_2148_);
lean_ctor_set(v___x_2172_, 1, v_k_2147_);
lean_ctor_set(v___x_2172_, 0, v___x_2220_);
v___x_2222_ = v___x_2172_;
goto v_reusejp_2221_;
}
else
{
lean_object* v_reuseFailAlloc_2235_; 
v_reuseFailAlloc_2235_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2235_, 0, v___x_2220_);
lean_ctor_set(v_reuseFailAlloc_2235_, 1, v_k_2147_);
lean_ctor_set(v_reuseFailAlloc_2235_, 2, v_v_2148_);
lean_ctor_set(v_reuseFailAlloc_2235_, 3, v_r_2162_);
lean_ctor_set(v_reuseFailAlloc_2235_, 4, v_r_2150_);
v___x_2222_ = v_reuseFailAlloc_2235_;
goto v_reusejp_2221_;
}
v_reusejp_2221_:
{
lean_object* v___x_2224_; uint8_t v_isShared_2225_; uint8_t v_isSharedCheck_2229_; 
v_isSharedCheck_2229_ = !lean_is_exclusive(v_r_2150_);
if (v_isSharedCheck_2229_ == 0)
{
lean_object* v_unused_2230_; lean_object* v_unused_2231_; lean_object* v_unused_2232_; lean_object* v_unused_2233_; lean_object* v_unused_2234_; 
v_unused_2230_ = lean_ctor_get(v_r_2150_, 4);
lean_dec(v_unused_2230_);
v_unused_2231_ = lean_ctor_get(v_r_2150_, 3);
lean_dec(v_unused_2231_);
v_unused_2232_ = lean_ctor_get(v_r_2150_, 2);
lean_dec(v_unused_2232_);
v_unused_2233_ = lean_ctor_get(v_r_2150_, 1);
lean_dec(v_unused_2233_);
v_unused_2234_ = lean_ctor_get(v_r_2150_, 0);
lean_dec(v_unused_2234_);
v___x_2224_ = v_r_2150_;
v_isShared_2225_ = v_isSharedCheck_2229_;
goto v_resetjp_2223_;
}
else
{
lean_dec(v_r_2150_);
v___x_2224_ = lean_box(0);
v_isShared_2225_ = v_isSharedCheck_2229_;
goto v_resetjp_2223_;
}
v_resetjp_2223_:
{
lean_object* v___x_2227_; 
if (v_isShared_2225_ == 0)
{
lean_ctor_set(v___x_2224_, 4, v___x_2222_);
lean_ctor_set(v___x_2224_, 3, v_l_2161_);
lean_ctor_set(v___x_2224_, 2, v_v_2160_);
lean_ctor_set(v___x_2224_, 1, v_k_2159_);
lean_ctor_set(v___x_2224_, 0, v___x_2218_);
v___x_2227_ = v___x_2224_;
goto v_reusejp_2226_;
}
else
{
lean_object* v_reuseFailAlloc_2228_; 
v_reuseFailAlloc_2228_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2228_, 0, v___x_2218_);
lean_ctor_set(v_reuseFailAlloc_2228_, 1, v_k_2159_);
lean_ctor_set(v_reuseFailAlloc_2228_, 2, v_v_2160_);
lean_ctor_set(v_reuseFailAlloc_2228_, 3, v_l_2161_);
lean_ctor_set(v_reuseFailAlloc_2228_, 4, v___x_2222_);
v___x_2227_ = v_reuseFailAlloc_2228_;
goto v_reusejp_2226_;
}
v_reusejp_2226_:
{
return v___x_2227_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_2242_; 
v_l_2242_ = lean_ctor_get(v_impl_2155_, 3);
if (lean_obj_tag(v_l_2242_) == 0)
{
lean_object* v_r_2243_; lean_object* v_k_2244_; lean_object* v_v_2245_; lean_object* v___x_2247_; uint8_t v_isShared_2248_; uint8_t v_isSharedCheck_2256_; 
lean_inc_ref(v_l_2242_);
v_r_2243_ = lean_ctor_get(v_impl_2155_, 4);
v_k_2244_ = lean_ctor_get(v_impl_2155_, 1);
v_v_2245_ = lean_ctor_get(v_impl_2155_, 2);
v_isSharedCheck_2256_ = !lean_is_exclusive(v_impl_2155_);
if (v_isSharedCheck_2256_ == 0)
{
lean_object* v_unused_2257_; lean_object* v_unused_2258_; 
v_unused_2257_ = lean_ctor_get(v_impl_2155_, 3);
lean_dec(v_unused_2257_);
v_unused_2258_ = lean_ctor_get(v_impl_2155_, 0);
lean_dec(v_unused_2258_);
v___x_2247_ = v_impl_2155_;
v_isShared_2248_ = v_isSharedCheck_2256_;
goto v_resetjp_2246_;
}
else
{
lean_inc(v_r_2243_);
lean_inc(v_v_2245_);
lean_inc(v_k_2244_);
lean_dec(v_impl_2155_);
v___x_2247_ = lean_box(0);
v_isShared_2248_ = v_isSharedCheck_2256_;
goto v_resetjp_2246_;
}
v_resetjp_2246_:
{
lean_object* v___x_2249_; lean_object* v___x_2251_; 
v___x_2249_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_2243_);
if (v_isShared_2248_ == 0)
{
lean_ctor_set(v___x_2247_, 3, v_r_2243_);
lean_ctor_set(v___x_2247_, 2, v_v_2148_);
lean_ctor_set(v___x_2247_, 1, v_k_2147_);
lean_ctor_set(v___x_2247_, 0, v___x_2156_);
v___x_2251_ = v___x_2247_;
goto v_reusejp_2250_;
}
else
{
lean_object* v_reuseFailAlloc_2255_; 
v_reuseFailAlloc_2255_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2255_, 0, v___x_2156_);
lean_ctor_set(v_reuseFailAlloc_2255_, 1, v_k_2147_);
lean_ctor_set(v_reuseFailAlloc_2255_, 2, v_v_2148_);
lean_ctor_set(v_reuseFailAlloc_2255_, 3, v_r_2243_);
lean_ctor_set(v_reuseFailAlloc_2255_, 4, v_r_2243_);
v___x_2251_ = v_reuseFailAlloc_2255_;
goto v_reusejp_2250_;
}
v_reusejp_2250_:
{
lean_object* v___x_2253_; 
if (v_isShared_2153_ == 0)
{
lean_ctor_set(v___x_2152_, 4, v___x_2251_);
lean_ctor_set(v___x_2152_, 3, v_l_2242_);
lean_ctor_set(v___x_2152_, 2, v_v_2245_);
lean_ctor_set(v___x_2152_, 1, v_k_2244_);
lean_ctor_set(v___x_2152_, 0, v___x_2249_);
v___x_2253_ = v___x_2152_;
goto v_reusejp_2252_;
}
else
{
lean_object* v_reuseFailAlloc_2254_; 
v_reuseFailAlloc_2254_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2254_, 0, v___x_2249_);
lean_ctor_set(v_reuseFailAlloc_2254_, 1, v_k_2244_);
lean_ctor_set(v_reuseFailAlloc_2254_, 2, v_v_2245_);
lean_ctor_set(v_reuseFailAlloc_2254_, 3, v_l_2242_);
lean_ctor_set(v_reuseFailAlloc_2254_, 4, v___x_2251_);
v___x_2253_ = v_reuseFailAlloc_2254_;
goto v_reusejp_2252_;
}
v_reusejp_2252_:
{
return v___x_2253_;
}
}
}
}
else
{
lean_object* v_r_2259_; 
v_r_2259_ = lean_ctor_get(v_impl_2155_, 4);
lean_inc(v_r_2259_);
if (lean_obj_tag(v_r_2259_) == 0)
{
lean_object* v_k_2260_; lean_object* v_v_2261_; lean_object* v___x_2263_; uint8_t v_isShared_2264_; uint8_t v_isSharedCheck_2284_; 
lean_inc(v_l_2242_);
v_k_2260_ = lean_ctor_get(v_impl_2155_, 1);
v_v_2261_ = lean_ctor_get(v_impl_2155_, 2);
v_isSharedCheck_2284_ = !lean_is_exclusive(v_impl_2155_);
if (v_isSharedCheck_2284_ == 0)
{
lean_object* v_unused_2285_; lean_object* v_unused_2286_; lean_object* v_unused_2287_; 
v_unused_2285_ = lean_ctor_get(v_impl_2155_, 4);
lean_dec(v_unused_2285_);
v_unused_2286_ = lean_ctor_get(v_impl_2155_, 3);
lean_dec(v_unused_2286_);
v_unused_2287_ = lean_ctor_get(v_impl_2155_, 0);
lean_dec(v_unused_2287_);
v___x_2263_ = v_impl_2155_;
v_isShared_2264_ = v_isSharedCheck_2284_;
goto v_resetjp_2262_;
}
else
{
lean_inc(v_v_2261_);
lean_inc(v_k_2260_);
lean_dec(v_impl_2155_);
v___x_2263_ = lean_box(0);
v_isShared_2264_ = v_isSharedCheck_2284_;
goto v_resetjp_2262_;
}
v_resetjp_2262_:
{
lean_object* v_k_2265_; lean_object* v_v_2266_; lean_object* v___x_2268_; uint8_t v_isShared_2269_; uint8_t v_isSharedCheck_2280_; 
v_k_2265_ = lean_ctor_get(v_r_2259_, 1);
v_v_2266_ = lean_ctor_get(v_r_2259_, 2);
v_isSharedCheck_2280_ = !lean_is_exclusive(v_r_2259_);
if (v_isSharedCheck_2280_ == 0)
{
lean_object* v_unused_2281_; lean_object* v_unused_2282_; lean_object* v_unused_2283_; 
v_unused_2281_ = lean_ctor_get(v_r_2259_, 4);
lean_dec(v_unused_2281_);
v_unused_2282_ = lean_ctor_get(v_r_2259_, 3);
lean_dec(v_unused_2282_);
v_unused_2283_ = lean_ctor_get(v_r_2259_, 0);
lean_dec(v_unused_2283_);
v___x_2268_ = v_r_2259_;
v_isShared_2269_ = v_isSharedCheck_2280_;
goto v_resetjp_2267_;
}
else
{
lean_inc(v_v_2266_);
lean_inc(v_k_2265_);
lean_dec(v_r_2259_);
v___x_2268_ = lean_box(0);
v_isShared_2269_ = v_isSharedCheck_2280_;
goto v_resetjp_2267_;
}
v_resetjp_2267_:
{
lean_object* v___x_2270_; lean_object* v___x_2272_; 
v___x_2270_ = lean_unsigned_to_nat(3u);
if (v_isShared_2269_ == 0)
{
lean_ctor_set(v___x_2268_, 4, v_l_2242_);
lean_ctor_set(v___x_2268_, 3, v_l_2242_);
lean_ctor_set(v___x_2268_, 2, v_v_2261_);
lean_ctor_set(v___x_2268_, 1, v_k_2260_);
lean_ctor_set(v___x_2268_, 0, v___x_2156_);
v___x_2272_ = v___x_2268_;
goto v_reusejp_2271_;
}
else
{
lean_object* v_reuseFailAlloc_2279_; 
v_reuseFailAlloc_2279_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2279_, 0, v___x_2156_);
lean_ctor_set(v_reuseFailAlloc_2279_, 1, v_k_2260_);
lean_ctor_set(v_reuseFailAlloc_2279_, 2, v_v_2261_);
lean_ctor_set(v_reuseFailAlloc_2279_, 3, v_l_2242_);
lean_ctor_set(v_reuseFailAlloc_2279_, 4, v_l_2242_);
v___x_2272_ = v_reuseFailAlloc_2279_;
goto v_reusejp_2271_;
}
v_reusejp_2271_:
{
lean_object* v___x_2274_; 
if (v_isShared_2264_ == 0)
{
lean_ctor_set(v___x_2263_, 4, v_l_2242_);
lean_ctor_set(v___x_2263_, 2, v_v_2148_);
lean_ctor_set(v___x_2263_, 1, v_k_2147_);
lean_ctor_set(v___x_2263_, 0, v___x_2156_);
v___x_2274_ = v___x_2263_;
goto v_reusejp_2273_;
}
else
{
lean_object* v_reuseFailAlloc_2278_; 
v_reuseFailAlloc_2278_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2278_, 0, v___x_2156_);
lean_ctor_set(v_reuseFailAlloc_2278_, 1, v_k_2147_);
lean_ctor_set(v_reuseFailAlloc_2278_, 2, v_v_2148_);
lean_ctor_set(v_reuseFailAlloc_2278_, 3, v_l_2242_);
lean_ctor_set(v_reuseFailAlloc_2278_, 4, v_l_2242_);
v___x_2274_ = v_reuseFailAlloc_2278_;
goto v_reusejp_2273_;
}
v_reusejp_2273_:
{
lean_object* v___x_2276_; 
if (v_isShared_2153_ == 0)
{
lean_ctor_set(v___x_2152_, 4, v___x_2274_);
lean_ctor_set(v___x_2152_, 3, v___x_2272_);
lean_ctor_set(v___x_2152_, 2, v_v_2266_);
lean_ctor_set(v___x_2152_, 1, v_k_2265_);
lean_ctor_set(v___x_2152_, 0, v___x_2270_);
v___x_2276_ = v___x_2152_;
goto v_reusejp_2275_;
}
else
{
lean_object* v_reuseFailAlloc_2277_; 
v_reuseFailAlloc_2277_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2277_, 0, v___x_2270_);
lean_ctor_set(v_reuseFailAlloc_2277_, 1, v_k_2265_);
lean_ctor_set(v_reuseFailAlloc_2277_, 2, v_v_2266_);
lean_ctor_set(v_reuseFailAlloc_2277_, 3, v___x_2272_);
lean_ctor_set(v_reuseFailAlloc_2277_, 4, v___x_2274_);
v___x_2276_ = v_reuseFailAlloc_2277_;
goto v_reusejp_2275_;
}
v_reusejp_2275_:
{
return v___x_2276_;
}
}
}
}
}
}
else
{
lean_object* v___x_2288_; lean_object* v___x_2290_; 
v___x_2288_ = lean_unsigned_to_nat(2u);
if (v_isShared_2153_ == 0)
{
lean_ctor_set(v___x_2152_, 4, v_r_2259_);
lean_ctor_set(v___x_2152_, 3, v_impl_2155_);
lean_ctor_set(v___x_2152_, 0, v___x_2288_);
v___x_2290_ = v___x_2152_;
goto v_reusejp_2289_;
}
else
{
lean_object* v_reuseFailAlloc_2291_; 
v_reuseFailAlloc_2291_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2291_, 0, v___x_2288_);
lean_ctor_set(v_reuseFailAlloc_2291_, 1, v_k_2147_);
lean_ctor_set(v_reuseFailAlloc_2291_, 2, v_v_2148_);
lean_ctor_set(v_reuseFailAlloc_2291_, 3, v_impl_2155_);
lean_ctor_set(v_reuseFailAlloc_2291_, 4, v_r_2259_);
v___x_2290_ = v_reuseFailAlloc_2291_;
goto v_reusejp_2289_;
}
v_reusejp_2289_:
{
return v___x_2290_;
}
}
}
}
}
case 1:
{
lean_object* v___x_2293_; 
lean_dec(v_v_2148_);
lean_dec(v_k_2147_);
if (v_isShared_2153_ == 0)
{
lean_ctor_set(v___x_2152_, 2, v_v_2144_);
lean_ctor_set(v___x_2152_, 1, v_k_2143_);
v___x_2293_ = v___x_2152_;
goto v_reusejp_2292_;
}
else
{
lean_object* v_reuseFailAlloc_2294_; 
v_reuseFailAlloc_2294_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2294_, 0, v_size_2146_);
lean_ctor_set(v_reuseFailAlloc_2294_, 1, v_k_2143_);
lean_ctor_set(v_reuseFailAlloc_2294_, 2, v_v_2144_);
lean_ctor_set(v_reuseFailAlloc_2294_, 3, v_l_2149_);
lean_ctor_set(v_reuseFailAlloc_2294_, 4, v_r_2150_);
v___x_2293_ = v_reuseFailAlloc_2294_;
goto v_reusejp_2292_;
}
v_reusejp_2292_:
{
return v___x_2293_;
}
}
default: 
{
lean_object* v_impl_2295_; lean_object* v___x_2296_; 
lean_dec(v_size_2146_);
v_impl_2295_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__0___redArg(v_k_2143_, v_v_2144_, v_r_2150_);
v___x_2296_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_l_2149_) == 0)
{
lean_object* v_size_2297_; lean_object* v_size_2298_; lean_object* v_k_2299_; lean_object* v_v_2300_; lean_object* v_l_2301_; lean_object* v_r_2302_; lean_object* v___x_2303_; lean_object* v___x_2304_; uint8_t v___x_2305_; 
v_size_2297_ = lean_ctor_get(v_l_2149_, 0);
v_size_2298_ = lean_ctor_get(v_impl_2295_, 0);
v_k_2299_ = lean_ctor_get(v_impl_2295_, 1);
v_v_2300_ = lean_ctor_get(v_impl_2295_, 2);
v_l_2301_ = lean_ctor_get(v_impl_2295_, 3);
lean_inc(v_l_2301_);
v_r_2302_ = lean_ctor_get(v_impl_2295_, 4);
v___x_2303_ = lean_unsigned_to_nat(3u);
v___x_2304_ = lean_nat_mul(v___x_2303_, v_size_2297_);
v___x_2305_ = lean_nat_dec_lt(v___x_2304_, v_size_2298_);
lean_dec(v___x_2304_);
if (v___x_2305_ == 0)
{
lean_object* v___x_2306_; lean_object* v___x_2307_; lean_object* v___x_2309_; 
lean_dec(v_l_2301_);
v___x_2306_ = lean_nat_add(v___x_2296_, v_size_2297_);
v___x_2307_ = lean_nat_add(v___x_2306_, v_size_2298_);
lean_dec(v___x_2306_);
if (v_isShared_2153_ == 0)
{
lean_ctor_set(v___x_2152_, 4, v_impl_2295_);
lean_ctor_set(v___x_2152_, 0, v___x_2307_);
v___x_2309_ = v___x_2152_;
goto v_reusejp_2308_;
}
else
{
lean_object* v_reuseFailAlloc_2310_; 
v_reuseFailAlloc_2310_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2310_, 0, v___x_2307_);
lean_ctor_set(v_reuseFailAlloc_2310_, 1, v_k_2147_);
lean_ctor_set(v_reuseFailAlloc_2310_, 2, v_v_2148_);
lean_ctor_set(v_reuseFailAlloc_2310_, 3, v_l_2149_);
lean_ctor_set(v_reuseFailAlloc_2310_, 4, v_impl_2295_);
v___x_2309_ = v_reuseFailAlloc_2310_;
goto v_reusejp_2308_;
}
v_reusejp_2308_:
{
return v___x_2309_;
}
}
else
{
lean_object* v___x_2312_; uint8_t v_isShared_2313_; uint8_t v_isSharedCheck_2374_; 
lean_inc(v_r_2302_);
lean_inc(v_v_2300_);
lean_inc(v_k_2299_);
lean_inc(v_size_2298_);
v_isSharedCheck_2374_ = !lean_is_exclusive(v_impl_2295_);
if (v_isSharedCheck_2374_ == 0)
{
lean_object* v_unused_2375_; lean_object* v_unused_2376_; lean_object* v_unused_2377_; lean_object* v_unused_2378_; lean_object* v_unused_2379_; 
v_unused_2375_ = lean_ctor_get(v_impl_2295_, 4);
lean_dec(v_unused_2375_);
v_unused_2376_ = lean_ctor_get(v_impl_2295_, 3);
lean_dec(v_unused_2376_);
v_unused_2377_ = lean_ctor_get(v_impl_2295_, 2);
lean_dec(v_unused_2377_);
v_unused_2378_ = lean_ctor_get(v_impl_2295_, 1);
lean_dec(v_unused_2378_);
v_unused_2379_ = lean_ctor_get(v_impl_2295_, 0);
lean_dec(v_unused_2379_);
v___x_2312_ = v_impl_2295_;
v_isShared_2313_ = v_isSharedCheck_2374_;
goto v_resetjp_2311_;
}
else
{
lean_dec(v_impl_2295_);
v___x_2312_ = lean_box(0);
v_isShared_2313_ = v_isSharedCheck_2374_;
goto v_resetjp_2311_;
}
v_resetjp_2311_:
{
lean_object* v_size_2314_; lean_object* v_k_2315_; lean_object* v_v_2316_; lean_object* v_l_2317_; lean_object* v_r_2318_; lean_object* v_size_2319_; lean_object* v___x_2320_; lean_object* v___x_2321_; uint8_t v___x_2322_; 
v_size_2314_ = lean_ctor_get(v_l_2301_, 0);
v_k_2315_ = lean_ctor_get(v_l_2301_, 1);
v_v_2316_ = lean_ctor_get(v_l_2301_, 2);
v_l_2317_ = lean_ctor_get(v_l_2301_, 3);
v_r_2318_ = lean_ctor_get(v_l_2301_, 4);
v_size_2319_ = lean_ctor_get(v_r_2302_, 0);
v___x_2320_ = lean_unsigned_to_nat(2u);
v___x_2321_ = lean_nat_mul(v___x_2320_, v_size_2319_);
v___x_2322_ = lean_nat_dec_lt(v_size_2314_, v___x_2321_);
lean_dec(v___x_2321_);
if (v___x_2322_ == 0)
{
lean_object* v___x_2324_; uint8_t v_isShared_2325_; uint8_t v_isSharedCheck_2350_; 
lean_inc(v_r_2318_);
lean_inc(v_l_2317_);
lean_inc(v_v_2316_);
lean_inc(v_k_2315_);
v_isSharedCheck_2350_ = !lean_is_exclusive(v_l_2301_);
if (v_isSharedCheck_2350_ == 0)
{
lean_object* v_unused_2351_; lean_object* v_unused_2352_; lean_object* v_unused_2353_; lean_object* v_unused_2354_; lean_object* v_unused_2355_; 
v_unused_2351_ = lean_ctor_get(v_l_2301_, 4);
lean_dec(v_unused_2351_);
v_unused_2352_ = lean_ctor_get(v_l_2301_, 3);
lean_dec(v_unused_2352_);
v_unused_2353_ = lean_ctor_get(v_l_2301_, 2);
lean_dec(v_unused_2353_);
v_unused_2354_ = lean_ctor_get(v_l_2301_, 1);
lean_dec(v_unused_2354_);
v_unused_2355_ = lean_ctor_get(v_l_2301_, 0);
lean_dec(v_unused_2355_);
v___x_2324_ = v_l_2301_;
v_isShared_2325_ = v_isSharedCheck_2350_;
goto v_resetjp_2323_;
}
else
{
lean_dec(v_l_2301_);
v___x_2324_ = lean_box(0);
v_isShared_2325_ = v_isSharedCheck_2350_;
goto v_resetjp_2323_;
}
v_resetjp_2323_:
{
lean_object* v___x_2326_; lean_object* v___x_2327_; lean_object* v___y_2329_; lean_object* v___y_2330_; lean_object* v___y_2331_; lean_object* v___y_2340_; 
v___x_2326_ = lean_nat_add(v___x_2296_, v_size_2297_);
v___x_2327_ = lean_nat_add(v___x_2326_, v_size_2298_);
lean_dec(v_size_2298_);
if (lean_obj_tag(v_l_2317_) == 0)
{
lean_object* v_size_2348_; 
v_size_2348_ = lean_ctor_get(v_l_2317_, 0);
lean_inc(v_size_2348_);
v___y_2340_ = v_size_2348_;
goto v___jp_2339_;
}
else
{
lean_object* v___x_2349_; 
v___x_2349_ = lean_unsigned_to_nat(0u);
v___y_2340_ = v___x_2349_;
goto v___jp_2339_;
}
v___jp_2328_:
{
lean_object* v___x_2332_; lean_object* v___x_2334_; 
v___x_2332_ = lean_nat_add(v___y_2329_, v___y_2331_);
lean_dec(v___y_2331_);
lean_dec(v___y_2329_);
if (v_isShared_2325_ == 0)
{
lean_ctor_set(v___x_2324_, 4, v_r_2302_);
lean_ctor_set(v___x_2324_, 3, v_r_2318_);
lean_ctor_set(v___x_2324_, 2, v_v_2300_);
lean_ctor_set(v___x_2324_, 1, v_k_2299_);
lean_ctor_set(v___x_2324_, 0, v___x_2332_);
v___x_2334_ = v___x_2324_;
goto v_reusejp_2333_;
}
else
{
lean_object* v_reuseFailAlloc_2338_; 
v_reuseFailAlloc_2338_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2338_, 0, v___x_2332_);
lean_ctor_set(v_reuseFailAlloc_2338_, 1, v_k_2299_);
lean_ctor_set(v_reuseFailAlloc_2338_, 2, v_v_2300_);
lean_ctor_set(v_reuseFailAlloc_2338_, 3, v_r_2318_);
lean_ctor_set(v_reuseFailAlloc_2338_, 4, v_r_2302_);
v___x_2334_ = v_reuseFailAlloc_2338_;
goto v_reusejp_2333_;
}
v_reusejp_2333_:
{
lean_object* v___x_2336_; 
if (v_isShared_2313_ == 0)
{
lean_ctor_set(v___x_2312_, 4, v___x_2334_);
lean_ctor_set(v___x_2312_, 3, v___y_2330_);
lean_ctor_set(v___x_2312_, 2, v_v_2316_);
lean_ctor_set(v___x_2312_, 1, v_k_2315_);
lean_ctor_set(v___x_2312_, 0, v___x_2327_);
v___x_2336_ = v___x_2312_;
goto v_reusejp_2335_;
}
else
{
lean_object* v_reuseFailAlloc_2337_; 
v_reuseFailAlloc_2337_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2337_, 0, v___x_2327_);
lean_ctor_set(v_reuseFailAlloc_2337_, 1, v_k_2315_);
lean_ctor_set(v_reuseFailAlloc_2337_, 2, v_v_2316_);
lean_ctor_set(v_reuseFailAlloc_2337_, 3, v___y_2330_);
lean_ctor_set(v_reuseFailAlloc_2337_, 4, v___x_2334_);
v___x_2336_ = v_reuseFailAlloc_2337_;
goto v_reusejp_2335_;
}
v_reusejp_2335_:
{
return v___x_2336_;
}
}
}
v___jp_2339_:
{
lean_object* v___x_2341_; lean_object* v___x_2343_; 
v___x_2341_ = lean_nat_add(v___x_2326_, v___y_2340_);
lean_dec(v___y_2340_);
lean_dec(v___x_2326_);
if (v_isShared_2153_ == 0)
{
lean_ctor_set(v___x_2152_, 4, v_l_2317_);
lean_ctor_set(v___x_2152_, 0, v___x_2341_);
v___x_2343_ = v___x_2152_;
goto v_reusejp_2342_;
}
else
{
lean_object* v_reuseFailAlloc_2347_; 
v_reuseFailAlloc_2347_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2347_, 0, v___x_2341_);
lean_ctor_set(v_reuseFailAlloc_2347_, 1, v_k_2147_);
lean_ctor_set(v_reuseFailAlloc_2347_, 2, v_v_2148_);
lean_ctor_set(v_reuseFailAlloc_2347_, 3, v_l_2149_);
lean_ctor_set(v_reuseFailAlloc_2347_, 4, v_l_2317_);
v___x_2343_ = v_reuseFailAlloc_2347_;
goto v_reusejp_2342_;
}
v_reusejp_2342_:
{
lean_object* v___x_2344_; 
v___x_2344_ = lean_nat_add(v___x_2296_, v_size_2319_);
if (lean_obj_tag(v_r_2318_) == 0)
{
lean_object* v_size_2345_; 
v_size_2345_ = lean_ctor_get(v_r_2318_, 0);
lean_inc(v_size_2345_);
v___y_2329_ = v___x_2344_;
v___y_2330_ = v___x_2343_;
v___y_2331_ = v_size_2345_;
goto v___jp_2328_;
}
else
{
lean_object* v___x_2346_; 
v___x_2346_ = lean_unsigned_to_nat(0u);
v___y_2329_ = v___x_2344_;
v___y_2330_ = v___x_2343_;
v___y_2331_ = v___x_2346_;
goto v___jp_2328_;
}
}
}
}
}
else
{
lean_object* v___x_2356_; lean_object* v___x_2357_; lean_object* v___x_2358_; lean_object* v___x_2360_; 
lean_del_object(v___x_2152_);
v___x_2356_ = lean_nat_add(v___x_2296_, v_size_2297_);
v___x_2357_ = lean_nat_add(v___x_2356_, v_size_2298_);
lean_dec(v_size_2298_);
v___x_2358_ = lean_nat_add(v___x_2356_, v_size_2314_);
lean_dec(v___x_2356_);
lean_inc_ref(v_l_2149_);
if (v_isShared_2313_ == 0)
{
lean_ctor_set(v___x_2312_, 4, v_l_2301_);
lean_ctor_set(v___x_2312_, 3, v_l_2149_);
lean_ctor_set(v___x_2312_, 2, v_v_2148_);
lean_ctor_set(v___x_2312_, 1, v_k_2147_);
lean_ctor_set(v___x_2312_, 0, v___x_2358_);
v___x_2360_ = v___x_2312_;
goto v_reusejp_2359_;
}
else
{
lean_object* v_reuseFailAlloc_2373_; 
v_reuseFailAlloc_2373_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2373_, 0, v___x_2358_);
lean_ctor_set(v_reuseFailAlloc_2373_, 1, v_k_2147_);
lean_ctor_set(v_reuseFailAlloc_2373_, 2, v_v_2148_);
lean_ctor_set(v_reuseFailAlloc_2373_, 3, v_l_2149_);
lean_ctor_set(v_reuseFailAlloc_2373_, 4, v_l_2301_);
v___x_2360_ = v_reuseFailAlloc_2373_;
goto v_reusejp_2359_;
}
v_reusejp_2359_:
{
lean_object* v___x_2362_; uint8_t v_isShared_2363_; uint8_t v_isSharedCheck_2367_; 
v_isSharedCheck_2367_ = !lean_is_exclusive(v_l_2149_);
if (v_isSharedCheck_2367_ == 0)
{
lean_object* v_unused_2368_; lean_object* v_unused_2369_; lean_object* v_unused_2370_; lean_object* v_unused_2371_; lean_object* v_unused_2372_; 
v_unused_2368_ = lean_ctor_get(v_l_2149_, 4);
lean_dec(v_unused_2368_);
v_unused_2369_ = lean_ctor_get(v_l_2149_, 3);
lean_dec(v_unused_2369_);
v_unused_2370_ = lean_ctor_get(v_l_2149_, 2);
lean_dec(v_unused_2370_);
v_unused_2371_ = lean_ctor_get(v_l_2149_, 1);
lean_dec(v_unused_2371_);
v_unused_2372_ = lean_ctor_get(v_l_2149_, 0);
lean_dec(v_unused_2372_);
v___x_2362_ = v_l_2149_;
v_isShared_2363_ = v_isSharedCheck_2367_;
goto v_resetjp_2361_;
}
else
{
lean_dec(v_l_2149_);
v___x_2362_ = lean_box(0);
v_isShared_2363_ = v_isSharedCheck_2367_;
goto v_resetjp_2361_;
}
v_resetjp_2361_:
{
lean_object* v___x_2365_; 
if (v_isShared_2363_ == 0)
{
lean_ctor_set(v___x_2362_, 4, v_r_2302_);
lean_ctor_set(v___x_2362_, 3, v___x_2360_);
lean_ctor_set(v___x_2362_, 2, v_v_2300_);
lean_ctor_set(v___x_2362_, 1, v_k_2299_);
lean_ctor_set(v___x_2362_, 0, v___x_2357_);
v___x_2365_ = v___x_2362_;
goto v_reusejp_2364_;
}
else
{
lean_object* v_reuseFailAlloc_2366_; 
v_reuseFailAlloc_2366_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2366_, 0, v___x_2357_);
lean_ctor_set(v_reuseFailAlloc_2366_, 1, v_k_2299_);
lean_ctor_set(v_reuseFailAlloc_2366_, 2, v_v_2300_);
lean_ctor_set(v_reuseFailAlloc_2366_, 3, v___x_2360_);
lean_ctor_set(v_reuseFailAlloc_2366_, 4, v_r_2302_);
v___x_2365_ = v_reuseFailAlloc_2366_;
goto v_reusejp_2364_;
}
v_reusejp_2364_:
{
return v___x_2365_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_2380_; 
v_l_2380_ = lean_ctor_get(v_impl_2295_, 3);
lean_inc(v_l_2380_);
if (lean_obj_tag(v_l_2380_) == 0)
{
lean_object* v_r_2381_; lean_object* v_k_2382_; lean_object* v_v_2383_; lean_object* v___x_2385_; uint8_t v_isShared_2386_; uint8_t v_isSharedCheck_2406_; 
v_r_2381_ = lean_ctor_get(v_impl_2295_, 4);
v_k_2382_ = lean_ctor_get(v_impl_2295_, 1);
v_v_2383_ = lean_ctor_get(v_impl_2295_, 2);
v_isSharedCheck_2406_ = !lean_is_exclusive(v_impl_2295_);
if (v_isSharedCheck_2406_ == 0)
{
lean_object* v_unused_2407_; lean_object* v_unused_2408_; 
v_unused_2407_ = lean_ctor_get(v_impl_2295_, 3);
lean_dec(v_unused_2407_);
v_unused_2408_ = lean_ctor_get(v_impl_2295_, 0);
lean_dec(v_unused_2408_);
v___x_2385_ = v_impl_2295_;
v_isShared_2386_ = v_isSharedCheck_2406_;
goto v_resetjp_2384_;
}
else
{
lean_inc(v_r_2381_);
lean_inc(v_v_2383_);
lean_inc(v_k_2382_);
lean_dec(v_impl_2295_);
v___x_2385_ = lean_box(0);
v_isShared_2386_ = v_isSharedCheck_2406_;
goto v_resetjp_2384_;
}
v_resetjp_2384_:
{
lean_object* v_k_2387_; lean_object* v_v_2388_; lean_object* v___x_2390_; uint8_t v_isShared_2391_; uint8_t v_isSharedCheck_2402_; 
v_k_2387_ = lean_ctor_get(v_l_2380_, 1);
v_v_2388_ = lean_ctor_get(v_l_2380_, 2);
v_isSharedCheck_2402_ = !lean_is_exclusive(v_l_2380_);
if (v_isSharedCheck_2402_ == 0)
{
lean_object* v_unused_2403_; lean_object* v_unused_2404_; lean_object* v_unused_2405_; 
v_unused_2403_ = lean_ctor_get(v_l_2380_, 4);
lean_dec(v_unused_2403_);
v_unused_2404_ = lean_ctor_get(v_l_2380_, 3);
lean_dec(v_unused_2404_);
v_unused_2405_ = lean_ctor_get(v_l_2380_, 0);
lean_dec(v_unused_2405_);
v___x_2390_ = v_l_2380_;
v_isShared_2391_ = v_isSharedCheck_2402_;
goto v_resetjp_2389_;
}
else
{
lean_inc(v_v_2388_);
lean_inc(v_k_2387_);
lean_dec(v_l_2380_);
v___x_2390_ = lean_box(0);
v_isShared_2391_ = v_isSharedCheck_2402_;
goto v_resetjp_2389_;
}
v_resetjp_2389_:
{
lean_object* v___x_2392_; lean_object* v___x_2394_; 
v___x_2392_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_2381_, 2);
if (v_isShared_2391_ == 0)
{
lean_ctor_set(v___x_2390_, 4, v_r_2381_);
lean_ctor_set(v___x_2390_, 3, v_r_2381_);
lean_ctor_set(v___x_2390_, 2, v_v_2148_);
lean_ctor_set(v___x_2390_, 1, v_k_2147_);
lean_ctor_set(v___x_2390_, 0, v___x_2296_);
v___x_2394_ = v___x_2390_;
goto v_reusejp_2393_;
}
else
{
lean_object* v_reuseFailAlloc_2401_; 
v_reuseFailAlloc_2401_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2401_, 0, v___x_2296_);
lean_ctor_set(v_reuseFailAlloc_2401_, 1, v_k_2147_);
lean_ctor_set(v_reuseFailAlloc_2401_, 2, v_v_2148_);
lean_ctor_set(v_reuseFailAlloc_2401_, 3, v_r_2381_);
lean_ctor_set(v_reuseFailAlloc_2401_, 4, v_r_2381_);
v___x_2394_ = v_reuseFailAlloc_2401_;
goto v_reusejp_2393_;
}
v_reusejp_2393_:
{
lean_object* v___x_2396_; 
lean_inc(v_r_2381_);
if (v_isShared_2386_ == 0)
{
lean_ctor_set(v___x_2385_, 3, v_r_2381_);
lean_ctor_set(v___x_2385_, 0, v___x_2296_);
v___x_2396_ = v___x_2385_;
goto v_reusejp_2395_;
}
else
{
lean_object* v_reuseFailAlloc_2400_; 
v_reuseFailAlloc_2400_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2400_, 0, v___x_2296_);
lean_ctor_set(v_reuseFailAlloc_2400_, 1, v_k_2382_);
lean_ctor_set(v_reuseFailAlloc_2400_, 2, v_v_2383_);
lean_ctor_set(v_reuseFailAlloc_2400_, 3, v_r_2381_);
lean_ctor_set(v_reuseFailAlloc_2400_, 4, v_r_2381_);
v___x_2396_ = v_reuseFailAlloc_2400_;
goto v_reusejp_2395_;
}
v_reusejp_2395_:
{
lean_object* v___x_2398_; 
if (v_isShared_2153_ == 0)
{
lean_ctor_set(v___x_2152_, 4, v___x_2396_);
lean_ctor_set(v___x_2152_, 3, v___x_2394_);
lean_ctor_set(v___x_2152_, 2, v_v_2388_);
lean_ctor_set(v___x_2152_, 1, v_k_2387_);
lean_ctor_set(v___x_2152_, 0, v___x_2392_);
v___x_2398_ = v___x_2152_;
goto v_reusejp_2397_;
}
else
{
lean_object* v_reuseFailAlloc_2399_; 
v_reuseFailAlloc_2399_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2399_, 0, v___x_2392_);
lean_ctor_set(v_reuseFailAlloc_2399_, 1, v_k_2387_);
lean_ctor_set(v_reuseFailAlloc_2399_, 2, v_v_2388_);
lean_ctor_set(v_reuseFailAlloc_2399_, 3, v___x_2394_);
lean_ctor_set(v_reuseFailAlloc_2399_, 4, v___x_2396_);
v___x_2398_ = v_reuseFailAlloc_2399_;
goto v_reusejp_2397_;
}
v_reusejp_2397_:
{
return v___x_2398_;
}
}
}
}
}
}
else
{
lean_object* v_r_2409_; 
v_r_2409_ = lean_ctor_get(v_impl_2295_, 4);
lean_inc(v_r_2409_);
if (lean_obj_tag(v_r_2409_) == 0)
{
lean_object* v_k_2410_; lean_object* v_v_2411_; lean_object* v___x_2413_; uint8_t v_isShared_2414_; uint8_t v_isSharedCheck_2422_; 
v_k_2410_ = lean_ctor_get(v_impl_2295_, 1);
v_v_2411_ = lean_ctor_get(v_impl_2295_, 2);
v_isSharedCheck_2422_ = !lean_is_exclusive(v_impl_2295_);
if (v_isSharedCheck_2422_ == 0)
{
lean_object* v_unused_2423_; lean_object* v_unused_2424_; lean_object* v_unused_2425_; 
v_unused_2423_ = lean_ctor_get(v_impl_2295_, 4);
lean_dec(v_unused_2423_);
v_unused_2424_ = lean_ctor_get(v_impl_2295_, 3);
lean_dec(v_unused_2424_);
v_unused_2425_ = lean_ctor_get(v_impl_2295_, 0);
lean_dec(v_unused_2425_);
v___x_2413_ = v_impl_2295_;
v_isShared_2414_ = v_isSharedCheck_2422_;
goto v_resetjp_2412_;
}
else
{
lean_inc(v_v_2411_);
lean_inc(v_k_2410_);
lean_dec(v_impl_2295_);
v___x_2413_ = lean_box(0);
v_isShared_2414_ = v_isSharedCheck_2422_;
goto v_resetjp_2412_;
}
v_resetjp_2412_:
{
lean_object* v___x_2415_; lean_object* v___x_2417_; 
v___x_2415_ = lean_unsigned_to_nat(3u);
if (v_isShared_2414_ == 0)
{
lean_ctor_set(v___x_2413_, 4, v_l_2380_);
lean_ctor_set(v___x_2413_, 2, v_v_2148_);
lean_ctor_set(v___x_2413_, 1, v_k_2147_);
lean_ctor_set(v___x_2413_, 0, v___x_2296_);
v___x_2417_ = v___x_2413_;
goto v_reusejp_2416_;
}
else
{
lean_object* v_reuseFailAlloc_2421_; 
v_reuseFailAlloc_2421_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2421_, 0, v___x_2296_);
lean_ctor_set(v_reuseFailAlloc_2421_, 1, v_k_2147_);
lean_ctor_set(v_reuseFailAlloc_2421_, 2, v_v_2148_);
lean_ctor_set(v_reuseFailAlloc_2421_, 3, v_l_2380_);
lean_ctor_set(v_reuseFailAlloc_2421_, 4, v_l_2380_);
v___x_2417_ = v_reuseFailAlloc_2421_;
goto v_reusejp_2416_;
}
v_reusejp_2416_:
{
lean_object* v___x_2419_; 
if (v_isShared_2153_ == 0)
{
lean_ctor_set(v___x_2152_, 4, v_r_2409_);
lean_ctor_set(v___x_2152_, 3, v___x_2417_);
lean_ctor_set(v___x_2152_, 2, v_v_2411_);
lean_ctor_set(v___x_2152_, 1, v_k_2410_);
lean_ctor_set(v___x_2152_, 0, v___x_2415_);
v___x_2419_ = v___x_2152_;
goto v_reusejp_2418_;
}
else
{
lean_object* v_reuseFailAlloc_2420_; 
v_reuseFailAlloc_2420_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2420_, 0, v___x_2415_);
lean_ctor_set(v_reuseFailAlloc_2420_, 1, v_k_2410_);
lean_ctor_set(v_reuseFailAlloc_2420_, 2, v_v_2411_);
lean_ctor_set(v_reuseFailAlloc_2420_, 3, v___x_2417_);
lean_ctor_set(v_reuseFailAlloc_2420_, 4, v_r_2409_);
v___x_2419_ = v_reuseFailAlloc_2420_;
goto v_reusejp_2418_;
}
v_reusejp_2418_:
{
return v___x_2419_;
}
}
}
}
else
{
lean_object* v___x_2426_; lean_object* v___x_2428_; 
v___x_2426_ = lean_unsigned_to_nat(2u);
if (v_isShared_2153_ == 0)
{
lean_ctor_set(v___x_2152_, 4, v_impl_2295_);
lean_ctor_set(v___x_2152_, 3, v_r_2409_);
lean_ctor_set(v___x_2152_, 0, v___x_2426_);
v___x_2428_ = v___x_2152_;
goto v_reusejp_2427_;
}
else
{
lean_object* v_reuseFailAlloc_2429_; 
v_reuseFailAlloc_2429_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2429_, 0, v___x_2426_);
lean_ctor_set(v_reuseFailAlloc_2429_, 1, v_k_2147_);
lean_ctor_set(v_reuseFailAlloc_2429_, 2, v_v_2148_);
lean_ctor_set(v_reuseFailAlloc_2429_, 3, v_r_2409_);
lean_ctor_set(v_reuseFailAlloc_2429_, 4, v_impl_2295_);
v___x_2428_ = v_reuseFailAlloc_2429_;
goto v_reusejp_2427_;
}
v_reusejp_2427_:
{
return v___x_2428_;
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
lean_object* v___x_2431_; lean_object* v___x_2432_; 
v___x_2431_ = lean_unsigned_to_nat(1u);
v___x_2432_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2432_, 0, v___x_2431_);
lean_ctor_set(v___x_2432_, 1, v_k_2143_);
lean_ctor_set(v___x_2432_, 2, v_v_2144_);
lean_ctor_set(v___x_2432_, 3, v_t_2145_);
lean_ctor_set(v___x_2432_, 4, v_t_2145_);
return v___x_2432_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1___redArg(lean_object* v_k_2433_, lean_object* v_t_2434_){
_start:
{
if (lean_obj_tag(v_t_2434_) == 0)
{
lean_object* v_k_2435_; lean_object* v_v_2436_; lean_object* v_l_2437_; lean_object* v_r_2438_; lean_object* v___x_2440_; uint8_t v_isShared_2441_; uint8_t v_isSharedCheck_3092_; 
v_k_2435_ = lean_ctor_get(v_t_2434_, 1);
v_v_2436_ = lean_ctor_get(v_t_2434_, 2);
v_l_2437_ = lean_ctor_get(v_t_2434_, 3);
v_r_2438_ = lean_ctor_get(v_t_2434_, 4);
v_isSharedCheck_3092_ = !lean_is_exclusive(v_t_2434_);
if (v_isSharedCheck_3092_ == 0)
{
lean_object* v_unused_3093_; 
v_unused_3093_ = lean_ctor_get(v_t_2434_, 0);
lean_dec(v_unused_3093_);
v___x_2440_ = v_t_2434_;
v_isShared_2441_ = v_isSharedCheck_3092_;
goto v_resetjp_2439_;
}
else
{
lean_inc(v_r_2438_);
lean_inc(v_l_2437_);
lean_inc(v_v_2436_);
lean_inc(v_k_2435_);
lean_dec(v_t_2434_);
v___x_2440_ = lean_box(0);
v_isShared_2441_ = v_isSharedCheck_3092_;
goto v_resetjp_2439_;
}
v_resetjp_2439_:
{
uint8_t v___x_2442_; 
v___x_2442_ = l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0(v_k_2433_, v_k_2435_);
switch(v___x_2442_)
{
case 0:
{
lean_object* v_impl_2443_; lean_object* v___x_2444_; 
v_impl_2443_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1___redArg(v_k_2433_, v_l_2437_);
v___x_2444_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_impl_2443_) == 0)
{
if (lean_obj_tag(v_r_2438_) == 0)
{
lean_object* v_size_2445_; lean_object* v_size_2446_; lean_object* v_k_2447_; lean_object* v_v_2448_; lean_object* v_l_2449_; lean_object* v_r_2450_; lean_object* v___x_2451_; lean_object* v___x_2452_; uint8_t v___x_2453_; 
v_size_2445_ = lean_ctor_get(v_impl_2443_, 0);
v_size_2446_ = lean_ctor_get(v_r_2438_, 0);
v_k_2447_ = lean_ctor_get(v_r_2438_, 1);
v_v_2448_ = lean_ctor_get(v_r_2438_, 2);
v_l_2449_ = lean_ctor_get(v_r_2438_, 3);
lean_inc(v_l_2449_);
v_r_2450_ = lean_ctor_get(v_r_2438_, 4);
v___x_2451_ = lean_unsigned_to_nat(3u);
v___x_2452_ = lean_nat_mul(v___x_2451_, v_size_2445_);
v___x_2453_ = lean_nat_dec_lt(v___x_2452_, v_size_2446_);
lean_dec(v___x_2452_);
if (v___x_2453_ == 0)
{
lean_object* v___x_2454_; lean_object* v___x_2455_; lean_object* v___x_2457_; 
lean_dec(v_l_2449_);
v___x_2454_ = lean_nat_add(v___x_2444_, v_size_2445_);
v___x_2455_ = lean_nat_add(v___x_2454_, v_size_2446_);
lean_dec(v___x_2454_);
if (v_isShared_2441_ == 0)
{
lean_ctor_set(v___x_2440_, 3, v_impl_2443_);
lean_ctor_set(v___x_2440_, 0, v___x_2455_);
v___x_2457_ = v___x_2440_;
goto v_reusejp_2456_;
}
else
{
lean_object* v_reuseFailAlloc_2458_; 
v_reuseFailAlloc_2458_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2458_, 0, v___x_2455_);
lean_ctor_set(v_reuseFailAlloc_2458_, 1, v_k_2435_);
lean_ctor_set(v_reuseFailAlloc_2458_, 2, v_v_2436_);
lean_ctor_set(v_reuseFailAlloc_2458_, 3, v_impl_2443_);
lean_ctor_set(v_reuseFailAlloc_2458_, 4, v_r_2438_);
v___x_2457_ = v_reuseFailAlloc_2458_;
goto v_reusejp_2456_;
}
v_reusejp_2456_:
{
return v___x_2457_;
}
}
else
{
lean_object* v___x_2460_; uint8_t v_isShared_2461_; uint8_t v_isSharedCheck_2522_; 
lean_inc(v_r_2450_);
lean_inc(v_v_2448_);
lean_inc(v_k_2447_);
lean_inc(v_size_2446_);
v_isSharedCheck_2522_ = !lean_is_exclusive(v_r_2438_);
if (v_isSharedCheck_2522_ == 0)
{
lean_object* v_unused_2523_; lean_object* v_unused_2524_; lean_object* v_unused_2525_; lean_object* v_unused_2526_; lean_object* v_unused_2527_; 
v_unused_2523_ = lean_ctor_get(v_r_2438_, 4);
lean_dec(v_unused_2523_);
v_unused_2524_ = lean_ctor_get(v_r_2438_, 3);
lean_dec(v_unused_2524_);
v_unused_2525_ = lean_ctor_get(v_r_2438_, 2);
lean_dec(v_unused_2525_);
v_unused_2526_ = lean_ctor_get(v_r_2438_, 1);
lean_dec(v_unused_2526_);
v_unused_2527_ = lean_ctor_get(v_r_2438_, 0);
lean_dec(v_unused_2527_);
v___x_2460_ = v_r_2438_;
v_isShared_2461_ = v_isSharedCheck_2522_;
goto v_resetjp_2459_;
}
else
{
lean_dec(v_r_2438_);
v___x_2460_ = lean_box(0);
v_isShared_2461_ = v_isSharedCheck_2522_;
goto v_resetjp_2459_;
}
v_resetjp_2459_:
{
lean_object* v_size_2462_; lean_object* v_k_2463_; lean_object* v_v_2464_; lean_object* v_l_2465_; lean_object* v_r_2466_; lean_object* v_size_2467_; lean_object* v___x_2468_; lean_object* v___x_2469_; uint8_t v___x_2470_; 
v_size_2462_ = lean_ctor_get(v_l_2449_, 0);
v_k_2463_ = lean_ctor_get(v_l_2449_, 1);
v_v_2464_ = lean_ctor_get(v_l_2449_, 2);
v_l_2465_ = lean_ctor_get(v_l_2449_, 3);
v_r_2466_ = lean_ctor_get(v_l_2449_, 4);
v_size_2467_ = lean_ctor_get(v_r_2450_, 0);
v___x_2468_ = lean_unsigned_to_nat(2u);
v___x_2469_ = lean_nat_mul(v___x_2468_, v_size_2467_);
v___x_2470_ = lean_nat_dec_lt(v_size_2462_, v___x_2469_);
lean_dec(v___x_2469_);
if (v___x_2470_ == 0)
{
lean_object* v___x_2472_; uint8_t v_isShared_2473_; uint8_t v_isSharedCheck_2498_; 
lean_inc(v_r_2466_);
lean_inc(v_l_2465_);
lean_inc(v_v_2464_);
lean_inc(v_k_2463_);
v_isSharedCheck_2498_ = !lean_is_exclusive(v_l_2449_);
if (v_isSharedCheck_2498_ == 0)
{
lean_object* v_unused_2499_; lean_object* v_unused_2500_; lean_object* v_unused_2501_; lean_object* v_unused_2502_; lean_object* v_unused_2503_; 
v_unused_2499_ = lean_ctor_get(v_l_2449_, 4);
lean_dec(v_unused_2499_);
v_unused_2500_ = lean_ctor_get(v_l_2449_, 3);
lean_dec(v_unused_2500_);
v_unused_2501_ = lean_ctor_get(v_l_2449_, 2);
lean_dec(v_unused_2501_);
v_unused_2502_ = lean_ctor_get(v_l_2449_, 1);
lean_dec(v_unused_2502_);
v_unused_2503_ = lean_ctor_get(v_l_2449_, 0);
lean_dec(v_unused_2503_);
v___x_2472_ = v_l_2449_;
v_isShared_2473_ = v_isSharedCheck_2498_;
goto v_resetjp_2471_;
}
else
{
lean_dec(v_l_2449_);
v___x_2472_ = lean_box(0);
v_isShared_2473_ = v_isSharedCheck_2498_;
goto v_resetjp_2471_;
}
v_resetjp_2471_:
{
lean_object* v___x_2474_; lean_object* v___x_2475_; lean_object* v___y_2477_; lean_object* v___y_2478_; lean_object* v___y_2479_; lean_object* v___y_2488_; 
v___x_2474_ = lean_nat_add(v___x_2444_, v_size_2445_);
v___x_2475_ = lean_nat_add(v___x_2474_, v_size_2446_);
lean_dec(v_size_2446_);
if (lean_obj_tag(v_l_2465_) == 0)
{
lean_object* v_size_2496_; 
v_size_2496_ = lean_ctor_get(v_l_2465_, 0);
lean_inc(v_size_2496_);
v___y_2488_ = v_size_2496_;
goto v___jp_2487_;
}
else
{
lean_object* v___x_2497_; 
v___x_2497_ = lean_unsigned_to_nat(0u);
v___y_2488_ = v___x_2497_;
goto v___jp_2487_;
}
v___jp_2476_:
{
lean_object* v___x_2480_; lean_object* v___x_2482_; 
v___x_2480_ = lean_nat_add(v___y_2478_, v___y_2479_);
lean_dec(v___y_2479_);
lean_dec(v___y_2478_);
if (v_isShared_2473_ == 0)
{
lean_ctor_set(v___x_2472_, 4, v_r_2450_);
lean_ctor_set(v___x_2472_, 3, v_r_2466_);
lean_ctor_set(v___x_2472_, 2, v_v_2448_);
lean_ctor_set(v___x_2472_, 1, v_k_2447_);
lean_ctor_set(v___x_2472_, 0, v___x_2480_);
v___x_2482_ = v___x_2472_;
goto v_reusejp_2481_;
}
else
{
lean_object* v_reuseFailAlloc_2486_; 
v_reuseFailAlloc_2486_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2486_, 0, v___x_2480_);
lean_ctor_set(v_reuseFailAlloc_2486_, 1, v_k_2447_);
lean_ctor_set(v_reuseFailAlloc_2486_, 2, v_v_2448_);
lean_ctor_set(v_reuseFailAlloc_2486_, 3, v_r_2466_);
lean_ctor_set(v_reuseFailAlloc_2486_, 4, v_r_2450_);
v___x_2482_ = v_reuseFailAlloc_2486_;
goto v_reusejp_2481_;
}
v_reusejp_2481_:
{
lean_object* v___x_2484_; 
if (v_isShared_2461_ == 0)
{
lean_ctor_set(v___x_2460_, 4, v___x_2482_);
lean_ctor_set(v___x_2460_, 3, v___y_2477_);
lean_ctor_set(v___x_2460_, 2, v_v_2464_);
lean_ctor_set(v___x_2460_, 1, v_k_2463_);
lean_ctor_set(v___x_2460_, 0, v___x_2475_);
v___x_2484_ = v___x_2460_;
goto v_reusejp_2483_;
}
else
{
lean_object* v_reuseFailAlloc_2485_; 
v_reuseFailAlloc_2485_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2485_, 0, v___x_2475_);
lean_ctor_set(v_reuseFailAlloc_2485_, 1, v_k_2463_);
lean_ctor_set(v_reuseFailAlloc_2485_, 2, v_v_2464_);
lean_ctor_set(v_reuseFailAlloc_2485_, 3, v___y_2477_);
lean_ctor_set(v_reuseFailAlloc_2485_, 4, v___x_2482_);
v___x_2484_ = v_reuseFailAlloc_2485_;
goto v_reusejp_2483_;
}
v_reusejp_2483_:
{
return v___x_2484_;
}
}
}
v___jp_2487_:
{
lean_object* v___x_2489_; lean_object* v___x_2491_; 
v___x_2489_ = lean_nat_add(v___x_2474_, v___y_2488_);
lean_dec(v___y_2488_);
lean_dec(v___x_2474_);
if (v_isShared_2441_ == 0)
{
lean_ctor_set(v___x_2440_, 4, v_l_2465_);
lean_ctor_set(v___x_2440_, 3, v_impl_2443_);
lean_ctor_set(v___x_2440_, 0, v___x_2489_);
v___x_2491_ = v___x_2440_;
goto v_reusejp_2490_;
}
else
{
lean_object* v_reuseFailAlloc_2495_; 
v_reuseFailAlloc_2495_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2495_, 0, v___x_2489_);
lean_ctor_set(v_reuseFailAlloc_2495_, 1, v_k_2435_);
lean_ctor_set(v_reuseFailAlloc_2495_, 2, v_v_2436_);
lean_ctor_set(v_reuseFailAlloc_2495_, 3, v_impl_2443_);
lean_ctor_set(v_reuseFailAlloc_2495_, 4, v_l_2465_);
v___x_2491_ = v_reuseFailAlloc_2495_;
goto v_reusejp_2490_;
}
v_reusejp_2490_:
{
lean_object* v___x_2492_; 
v___x_2492_ = lean_nat_add(v___x_2444_, v_size_2467_);
if (lean_obj_tag(v_r_2466_) == 0)
{
lean_object* v_size_2493_; 
v_size_2493_ = lean_ctor_get(v_r_2466_, 0);
lean_inc(v_size_2493_);
v___y_2477_ = v___x_2491_;
v___y_2478_ = v___x_2492_;
v___y_2479_ = v_size_2493_;
goto v___jp_2476_;
}
else
{
lean_object* v___x_2494_; 
v___x_2494_ = lean_unsigned_to_nat(0u);
v___y_2477_ = v___x_2491_;
v___y_2478_ = v___x_2492_;
v___y_2479_ = v___x_2494_;
goto v___jp_2476_;
}
}
}
}
}
else
{
lean_object* v___x_2504_; lean_object* v___x_2505_; lean_object* v___x_2506_; lean_object* v___x_2508_; 
lean_del_object(v___x_2440_);
v___x_2504_ = lean_nat_add(v___x_2444_, v_size_2445_);
v___x_2505_ = lean_nat_add(v___x_2504_, v_size_2446_);
lean_dec(v_size_2446_);
v___x_2506_ = lean_nat_add(v___x_2504_, v_size_2462_);
lean_dec(v___x_2504_);
lean_inc_ref(v_impl_2443_);
if (v_isShared_2461_ == 0)
{
lean_ctor_set(v___x_2460_, 4, v_l_2449_);
lean_ctor_set(v___x_2460_, 3, v_impl_2443_);
lean_ctor_set(v___x_2460_, 2, v_v_2436_);
lean_ctor_set(v___x_2460_, 1, v_k_2435_);
lean_ctor_set(v___x_2460_, 0, v___x_2506_);
v___x_2508_ = v___x_2460_;
goto v_reusejp_2507_;
}
else
{
lean_object* v_reuseFailAlloc_2521_; 
v_reuseFailAlloc_2521_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2521_, 0, v___x_2506_);
lean_ctor_set(v_reuseFailAlloc_2521_, 1, v_k_2435_);
lean_ctor_set(v_reuseFailAlloc_2521_, 2, v_v_2436_);
lean_ctor_set(v_reuseFailAlloc_2521_, 3, v_impl_2443_);
lean_ctor_set(v_reuseFailAlloc_2521_, 4, v_l_2449_);
v___x_2508_ = v_reuseFailAlloc_2521_;
goto v_reusejp_2507_;
}
v_reusejp_2507_:
{
lean_object* v___x_2510_; uint8_t v_isShared_2511_; uint8_t v_isSharedCheck_2515_; 
v_isSharedCheck_2515_ = !lean_is_exclusive(v_impl_2443_);
if (v_isSharedCheck_2515_ == 0)
{
lean_object* v_unused_2516_; lean_object* v_unused_2517_; lean_object* v_unused_2518_; lean_object* v_unused_2519_; lean_object* v_unused_2520_; 
v_unused_2516_ = lean_ctor_get(v_impl_2443_, 4);
lean_dec(v_unused_2516_);
v_unused_2517_ = lean_ctor_get(v_impl_2443_, 3);
lean_dec(v_unused_2517_);
v_unused_2518_ = lean_ctor_get(v_impl_2443_, 2);
lean_dec(v_unused_2518_);
v_unused_2519_ = lean_ctor_get(v_impl_2443_, 1);
lean_dec(v_unused_2519_);
v_unused_2520_ = lean_ctor_get(v_impl_2443_, 0);
lean_dec(v_unused_2520_);
v___x_2510_ = v_impl_2443_;
v_isShared_2511_ = v_isSharedCheck_2515_;
goto v_resetjp_2509_;
}
else
{
lean_dec(v_impl_2443_);
v___x_2510_ = lean_box(0);
v_isShared_2511_ = v_isSharedCheck_2515_;
goto v_resetjp_2509_;
}
v_resetjp_2509_:
{
lean_object* v___x_2513_; 
if (v_isShared_2511_ == 0)
{
lean_ctor_set(v___x_2510_, 4, v_r_2450_);
lean_ctor_set(v___x_2510_, 3, v___x_2508_);
lean_ctor_set(v___x_2510_, 2, v_v_2448_);
lean_ctor_set(v___x_2510_, 1, v_k_2447_);
lean_ctor_set(v___x_2510_, 0, v___x_2505_);
v___x_2513_ = v___x_2510_;
goto v_reusejp_2512_;
}
else
{
lean_object* v_reuseFailAlloc_2514_; 
v_reuseFailAlloc_2514_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2514_, 0, v___x_2505_);
lean_ctor_set(v_reuseFailAlloc_2514_, 1, v_k_2447_);
lean_ctor_set(v_reuseFailAlloc_2514_, 2, v_v_2448_);
lean_ctor_set(v_reuseFailAlloc_2514_, 3, v___x_2508_);
lean_ctor_set(v_reuseFailAlloc_2514_, 4, v_r_2450_);
v___x_2513_ = v_reuseFailAlloc_2514_;
goto v_reusejp_2512_;
}
v_reusejp_2512_:
{
return v___x_2513_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_2528_; lean_object* v___x_2529_; lean_object* v___x_2531_; 
v_size_2528_ = lean_ctor_get(v_impl_2443_, 0);
v___x_2529_ = lean_nat_add(v___x_2444_, v_size_2528_);
if (v_isShared_2441_ == 0)
{
lean_ctor_set(v___x_2440_, 3, v_impl_2443_);
lean_ctor_set(v___x_2440_, 0, v___x_2529_);
v___x_2531_ = v___x_2440_;
goto v_reusejp_2530_;
}
else
{
lean_object* v_reuseFailAlloc_2532_; 
v_reuseFailAlloc_2532_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2532_, 0, v___x_2529_);
lean_ctor_set(v_reuseFailAlloc_2532_, 1, v_k_2435_);
lean_ctor_set(v_reuseFailAlloc_2532_, 2, v_v_2436_);
lean_ctor_set(v_reuseFailAlloc_2532_, 3, v_impl_2443_);
lean_ctor_set(v_reuseFailAlloc_2532_, 4, v_r_2438_);
v___x_2531_ = v_reuseFailAlloc_2532_;
goto v_reusejp_2530_;
}
v_reusejp_2530_:
{
return v___x_2531_;
}
}
}
else
{
if (lean_obj_tag(v_r_2438_) == 0)
{
lean_object* v_l_2533_; 
v_l_2533_ = lean_ctor_get(v_r_2438_, 3);
lean_inc(v_l_2533_);
if (lean_obj_tag(v_l_2533_) == 0)
{
lean_object* v_r_2534_; 
v_r_2534_ = lean_ctor_get(v_r_2438_, 4);
lean_inc(v_r_2534_);
if (lean_obj_tag(v_r_2534_) == 0)
{
lean_object* v_size_2535_; lean_object* v_k_2536_; lean_object* v_v_2537_; lean_object* v___x_2539_; uint8_t v_isShared_2540_; uint8_t v_isSharedCheck_2550_; 
v_size_2535_ = lean_ctor_get(v_r_2438_, 0);
v_k_2536_ = lean_ctor_get(v_r_2438_, 1);
v_v_2537_ = lean_ctor_get(v_r_2438_, 2);
v_isSharedCheck_2550_ = !lean_is_exclusive(v_r_2438_);
if (v_isSharedCheck_2550_ == 0)
{
lean_object* v_unused_2551_; lean_object* v_unused_2552_; 
v_unused_2551_ = lean_ctor_get(v_r_2438_, 4);
lean_dec(v_unused_2551_);
v_unused_2552_ = lean_ctor_get(v_r_2438_, 3);
lean_dec(v_unused_2552_);
v___x_2539_ = v_r_2438_;
v_isShared_2540_ = v_isSharedCheck_2550_;
goto v_resetjp_2538_;
}
else
{
lean_inc(v_v_2537_);
lean_inc(v_k_2536_);
lean_inc(v_size_2535_);
lean_dec(v_r_2438_);
v___x_2539_ = lean_box(0);
v_isShared_2540_ = v_isSharedCheck_2550_;
goto v_resetjp_2538_;
}
v_resetjp_2538_:
{
lean_object* v_size_2541_; lean_object* v___x_2542_; lean_object* v___x_2543_; lean_object* v___x_2545_; 
v_size_2541_ = lean_ctor_get(v_l_2533_, 0);
v___x_2542_ = lean_nat_add(v___x_2444_, v_size_2535_);
lean_dec(v_size_2535_);
v___x_2543_ = lean_nat_add(v___x_2444_, v_size_2541_);
if (v_isShared_2540_ == 0)
{
lean_ctor_set(v___x_2539_, 4, v_l_2533_);
lean_ctor_set(v___x_2539_, 3, v_impl_2443_);
lean_ctor_set(v___x_2539_, 2, v_v_2436_);
lean_ctor_set(v___x_2539_, 1, v_k_2435_);
lean_ctor_set(v___x_2539_, 0, v___x_2543_);
v___x_2545_ = v___x_2539_;
goto v_reusejp_2544_;
}
else
{
lean_object* v_reuseFailAlloc_2549_; 
v_reuseFailAlloc_2549_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2549_, 0, v___x_2543_);
lean_ctor_set(v_reuseFailAlloc_2549_, 1, v_k_2435_);
lean_ctor_set(v_reuseFailAlloc_2549_, 2, v_v_2436_);
lean_ctor_set(v_reuseFailAlloc_2549_, 3, v_impl_2443_);
lean_ctor_set(v_reuseFailAlloc_2549_, 4, v_l_2533_);
v___x_2545_ = v_reuseFailAlloc_2549_;
goto v_reusejp_2544_;
}
v_reusejp_2544_:
{
lean_object* v___x_2547_; 
if (v_isShared_2441_ == 0)
{
lean_ctor_set(v___x_2440_, 4, v_r_2534_);
lean_ctor_set(v___x_2440_, 3, v___x_2545_);
lean_ctor_set(v___x_2440_, 2, v_v_2537_);
lean_ctor_set(v___x_2440_, 1, v_k_2536_);
lean_ctor_set(v___x_2440_, 0, v___x_2542_);
v___x_2547_ = v___x_2440_;
goto v_reusejp_2546_;
}
else
{
lean_object* v_reuseFailAlloc_2548_; 
v_reuseFailAlloc_2548_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2548_, 0, v___x_2542_);
lean_ctor_set(v_reuseFailAlloc_2548_, 1, v_k_2536_);
lean_ctor_set(v_reuseFailAlloc_2548_, 2, v_v_2537_);
lean_ctor_set(v_reuseFailAlloc_2548_, 3, v___x_2545_);
lean_ctor_set(v_reuseFailAlloc_2548_, 4, v_r_2534_);
v___x_2547_ = v_reuseFailAlloc_2548_;
goto v_reusejp_2546_;
}
v_reusejp_2546_:
{
return v___x_2547_;
}
}
}
}
else
{
lean_object* v_k_2553_; lean_object* v_v_2554_; lean_object* v___x_2556_; uint8_t v_isShared_2557_; uint8_t v_isSharedCheck_2577_; 
v_k_2553_ = lean_ctor_get(v_r_2438_, 1);
v_v_2554_ = lean_ctor_get(v_r_2438_, 2);
v_isSharedCheck_2577_ = !lean_is_exclusive(v_r_2438_);
if (v_isSharedCheck_2577_ == 0)
{
lean_object* v_unused_2578_; lean_object* v_unused_2579_; lean_object* v_unused_2580_; 
v_unused_2578_ = lean_ctor_get(v_r_2438_, 4);
lean_dec(v_unused_2578_);
v_unused_2579_ = lean_ctor_get(v_r_2438_, 3);
lean_dec(v_unused_2579_);
v_unused_2580_ = lean_ctor_get(v_r_2438_, 0);
lean_dec(v_unused_2580_);
v___x_2556_ = v_r_2438_;
v_isShared_2557_ = v_isSharedCheck_2577_;
goto v_resetjp_2555_;
}
else
{
lean_inc(v_v_2554_);
lean_inc(v_k_2553_);
lean_dec(v_r_2438_);
v___x_2556_ = lean_box(0);
v_isShared_2557_ = v_isSharedCheck_2577_;
goto v_resetjp_2555_;
}
v_resetjp_2555_:
{
lean_object* v_k_2558_; lean_object* v_v_2559_; lean_object* v___x_2561_; uint8_t v_isShared_2562_; uint8_t v_isSharedCheck_2573_; 
v_k_2558_ = lean_ctor_get(v_l_2533_, 1);
v_v_2559_ = lean_ctor_get(v_l_2533_, 2);
v_isSharedCheck_2573_ = !lean_is_exclusive(v_l_2533_);
if (v_isSharedCheck_2573_ == 0)
{
lean_object* v_unused_2574_; lean_object* v_unused_2575_; lean_object* v_unused_2576_; 
v_unused_2574_ = lean_ctor_get(v_l_2533_, 4);
lean_dec(v_unused_2574_);
v_unused_2575_ = lean_ctor_get(v_l_2533_, 3);
lean_dec(v_unused_2575_);
v_unused_2576_ = lean_ctor_get(v_l_2533_, 0);
lean_dec(v_unused_2576_);
v___x_2561_ = v_l_2533_;
v_isShared_2562_ = v_isSharedCheck_2573_;
goto v_resetjp_2560_;
}
else
{
lean_inc(v_v_2559_);
lean_inc(v_k_2558_);
lean_dec(v_l_2533_);
v___x_2561_ = lean_box(0);
v_isShared_2562_ = v_isSharedCheck_2573_;
goto v_resetjp_2560_;
}
v_resetjp_2560_:
{
lean_object* v___x_2563_; lean_object* v___x_2565_; 
v___x_2563_ = lean_unsigned_to_nat(3u);
if (v_isShared_2562_ == 0)
{
lean_ctor_set(v___x_2561_, 4, v_r_2534_);
lean_ctor_set(v___x_2561_, 3, v_r_2534_);
lean_ctor_set(v___x_2561_, 2, v_v_2436_);
lean_ctor_set(v___x_2561_, 1, v_k_2435_);
lean_ctor_set(v___x_2561_, 0, v___x_2444_);
v___x_2565_ = v___x_2561_;
goto v_reusejp_2564_;
}
else
{
lean_object* v_reuseFailAlloc_2572_; 
v_reuseFailAlloc_2572_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2572_, 0, v___x_2444_);
lean_ctor_set(v_reuseFailAlloc_2572_, 1, v_k_2435_);
lean_ctor_set(v_reuseFailAlloc_2572_, 2, v_v_2436_);
lean_ctor_set(v_reuseFailAlloc_2572_, 3, v_r_2534_);
lean_ctor_set(v_reuseFailAlloc_2572_, 4, v_r_2534_);
v___x_2565_ = v_reuseFailAlloc_2572_;
goto v_reusejp_2564_;
}
v_reusejp_2564_:
{
lean_object* v___x_2567_; 
if (v_isShared_2557_ == 0)
{
lean_ctor_set(v___x_2556_, 3, v_r_2534_);
lean_ctor_set(v___x_2556_, 0, v___x_2444_);
v___x_2567_ = v___x_2556_;
goto v_reusejp_2566_;
}
else
{
lean_object* v_reuseFailAlloc_2571_; 
v_reuseFailAlloc_2571_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2571_, 0, v___x_2444_);
lean_ctor_set(v_reuseFailAlloc_2571_, 1, v_k_2553_);
lean_ctor_set(v_reuseFailAlloc_2571_, 2, v_v_2554_);
lean_ctor_set(v_reuseFailAlloc_2571_, 3, v_r_2534_);
lean_ctor_set(v_reuseFailAlloc_2571_, 4, v_r_2534_);
v___x_2567_ = v_reuseFailAlloc_2571_;
goto v_reusejp_2566_;
}
v_reusejp_2566_:
{
lean_object* v___x_2569_; 
if (v_isShared_2441_ == 0)
{
lean_ctor_set(v___x_2440_, 4, v___x_2567_);
lean_ctor_set(v___x_2440_, 3, v___x_2565_);
lean_ctor_set(v___x_2440_, 2, v_v_2559_);
lean_ctor_set(v___x_2440_, 1, v_k_2558_);
lean_ctor_set(v___x_2440_, 0, v___x_2563_);
v___x_2569_ = v___x_2440_;
goto v_reusejp_2568_;
}
else
{
lean_object* v_reuseFailAlloc_2570_; 
v_reuseFailAlloc_2570_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2570_, 0, v___x_2563_);
lean_ctor_set(v_reuseFailAlloc_2570_, 1, v_k_2558_);
lean_ctor_set(v_reuseFailAlloc_2570_, 2, v_v_2559_);
lean_ctor_set(v_reuseFailAlloc_2570_, 3, v___x_2565_);
lean_ctor_set(v_reuseFailAlloc_2570_, 4, v___x_2567_);
v___x_2569_ = v_reuseFailAlloc_2570_;
goto v_reusejp_2568_;
}
v_reusejp_2568_:
{
return v___x_2569_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_2581_; 
v_r_2581_ = lean_ctor_get(v_r_2438_, 4);
lean_inc(v_r_2581_);
if (lean_obj_tag(v_r_2581_) == 0)
{
lean_object* v_k_2582_; lean_object* v_v_2583_; lean_object* v___x_2585_; uint8_t v_isShared_2586_; uint8_t v_isSharedCheck_2594_; 
v_k_2582_ = lean_ctor_get(v_r_2438_, 1);
v_v_2583_ = lean_ctor_get(v_r_2438_, 2);
v_isSharedCheck_2594_ = !lean_is_exclusive(v_r_2438_);
if (v_isSharedCheck_2594_ == 0)
{
lean_object* v_unused_2595_; lean_object* v_unused_2596_; lean_object* v_unused_2597_; 
v_unused_2595_ = lean_ctor_get(v_r_2438_, 4);
lean_dec(v_unused_2595_);
v_unused_2596_ = lean_ctor_get(v_r_2438_, 3);
lean_dec(v_unused_2596_);
v_unused_2597_ = lean_ctor_get(v_r_2438_, 0);
lean_dec(v_unused_2597_);
v___x_2585_ = v_r_2438_;
v_isShared_2586_ = v_isSharedCheck_2594_;
goto v_resetjp_2584_;
}
else
{
lean_inc(v_v_2583_);
lean_inc(v_k_2582_);
lean_dec(v_r_2438_);
v___x_2585_ = lean_box(0);
v_isShared_2586_ = v_isSharedCheck_2594_;
goto v_resetjp_2584_;
}
v_resetjp_2584_:
{
lean_object* v___x_2587_; lean_object* v___x_2589_; 
v___x_2587_ = lean_unsigned_to_nat(3u);
if (v_isShared_2586_ == 0)
{
lean_ctor_set(v___x_2585_, 4, v_l_2533_);
lean_ctor_set(v___x_2585_, 2, v_v_2436_);
lean_ctor_set(v___x_2585_, 1, v_k_2435_);
lean_ctor_set(v___x_2585_, 0, v___x_2444_);
v___x_2589_ = v___x_2585_;
goto v_reusejp_2588_;
}
else
{
lean_object* v_reuseFailAlloc_2593_; 
v_reuseFailAlloc_2593_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2593_, 0, v___x_2444_);
lean_ctor_set(v_reuseFailAlloc_2593_, 1, v_k_2435_);
lean_ctor_set(v_reuseFailAlloc_2593_, 2, v_v_2436_);
lean_ctor_set(v_reuseFailAlloc_2593_, 3, v_l_2533_);
lean_ctor_set(v_reuseFailAlloc_2593_, 4, v_l_2533_);
v___x_2589_ = v_reuseFailAlloc_2593_;
goto v_reusejp_2588_;
}
v_reusejp_2588_:
{
lean_object* v___x_2591_; 
if (v_isShared_2441_ == 0)
{
lean_ctor_set(v___x_2440_, 4, v_r_2581_);
lean_ctor_set(v___x_2440_, 3, v___x_2589_);
lean_ctor_set(v___x_2440_, 2, v_v_2583_);
lean_ctor_set(v___x_2440_, 1, v_k_2582_);
lean_ctor_set(v___x_2440_, 0, v___x_2587_);
v___x_2591_ = v___x_2440_;
goto v_reusejp_2590_;
}
else
{
lean_object* v_reuseFailAlloc_2592_; 
v_reuseFailAlloc_2592_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2592_, 0, v___x_2587_);
lean_ctor_set(v_reuseFailAlloc_2592_, 1, v_k_2582_);
lean_ctor_set(v_reuseFailAlloc_2592_, 2, v_v_2583_);
lean_ctor_set(v_reuseFailAlloc_2592_, 3, v___x_2589_);
lean_ctor_set(v_reuseFailAlloc_2592_, 4, v_r_2581_);
v___x_2591_ = v_reuseFailAlloc_2592_;
goto v_reusejp_2590_;
}
v_reusejp_2590_:
{
return v___x_2591_;
}
}
}
}
else
{
lean_object* v_size_2598_; lean_object* v_k_2599_; lean_object* v_v_2600_; lean_object* v___x_2602_; uint8_t v_isShared_2603_; uint8_t v_isSharedCheck_2611_; 
v_size_2598_ = lean_ctor_get(v_r_2438_, 0);
v_k_2599_ = lean_ctor_get(v_r_2438_, 1);
v_v_2600_ = lean_ctor_get(v_r_2438_, 2);
v_isSharedCheck_2611_ = !lean_is_exclusive(v_r_2438_);
if (v_isSharedCheck_2611_ == 0)
{
lean_object* v_unused_2612_; lean_object* v_unused_2613_; 
v_unused_2612_ = lean_ctor_get(v_r_2438_, 4);
lean_dec(v_unused_2612_);
v_unused_2613_ = lean_ctor_get(v_r_2438_, 3);
lean_dec(v_unused_2613_);
v___x_2602_ = v_r_2438_;
v_isShared_2603_ = v_isSharedCheck_2611_;
goto v_resetjp_2601_;
}
else
{
lean_inc(v_v_2600_);
lean_inc(v_k_2599_);
lean_inc(v_size_2598_);
lean_dec(v_r_2438_);
v___x_2602_ = lean_box(0);
v_isShared_2603_ = v_isSharedCheck_2611_;
goto v_resetjp_2601_;
}
v_resetjp_2601_:
{
lean_object* v___x_2605_; 
if (v_isShared_2603_ == 0)
{
lean_ctor_set(v___x_2602_, 3, v_r_2581_);
v___x_2605_ = v___x_2602_;
goto v_reusejp_2604_;
}
else
{
lean_object* v_reuseFailAlloc_2610_; 
v_reuseFailAlloc_2610_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2610_, 0, v_size_2598_);
lean_ctor_set(v_reuseFailAlloc_2610_, 1, v_k_2599_);
lean_ctor_set(v_reuseFailAlloc_2610_, 2, v_v_2600_);
lean_ctor_set(v_reuseFailAlloc_2610_, 3, v_r_2581_);
lean_ctor_set(v_reuseFailAlloc_2610_, 4, v_r_2581_);
v___x_2605_ = v_reuseFailAlloc_2610_;
goto v_reusejp_2604_;
}
v_reusejp_2604_:
{
lean_object* v___x_2606_; lean_object* v___x_2608_; 
v___x_2606_ = lean_unsigned_to_nat(2u);
if (v_isShared_2441_ == 0)
{
lean_ctor_set(v___x_2440_, 4, v___x_2605_);
lean_ctor_set(v___x_2440_, 3, v_r_2581_);
lean_ctor_set(v___x_2440_, 0, v___x_2606_);
v___x_2608_ = v___x_2440_;
goto v_reusejp_2607_;
}
else
{
lean_object* v_reuseFailAlloc_2609_; 
v_reuseFailAlloc_2609_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2609_, 0, v___x_2606_);
lean_ctor_set(v_reuseFailAlloc_2609_, 1, v_k_2435_);
lean_ctor_set(v_reuseFailAlloc_2609_, 2, v_v_2436_);
lean_ctor_set(v_reuseFailAlloc_2609_, 3, v_r_2581_);
lean_ctor_set(v_reuseFailAlloc_2609_, 4, v___x_2605_);
v___x_2608_ = v_reuseFailAlloc_2609_;
goto v_reusejp_2607_;
}
v_reusejp_2607_:
{
return v___x_2608_;
}
}
}
}
}
}
else
{
lean_object* v___x_2615_; 
if (v_isShared_2441_ == 0)
{
lean_ctor_set(v___x_2440_, 3, v_r_2438_);
lean_ctor_set(v___x_2440_, 0, v___x_2444_);
v___x_2615_ = v___x_2440_;
goto v_reusejp_2614_;
}
else
{
lean_object* v_reuseFailAlloc_2616_; 
v_reuseFailAlloc_2616_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2616_, 0, v___x_2444_);
lean_ctor_set(v_reuseFailAlloc_2616_, 1, v_k_2435_);
lean_ctor_set(v_reuseFailAlloc_2616_, 2, v_v_2436_);
lean_ctor_set(v_reuseFailAlloc_2616_, 3, v_r_2438_);
lean_ctor_set(v_reuseFailAlloc_2616_, 4, v_r_2438_);
v___x_2615_ = v_reuseFailAlloc_2616_;
goto v_reusejp_2614_;
}
v_reusejp_2614_:
{
return v___x_2615_;
}
}
}
}
case 1:
{
lean_del_object(v___x_2440_);
lean_dec(v_v_2436_);
lean_dec(v_k_2435_);
if (lean_obj_tag(v_l_2437_) == 0)
{
if (lean_obj_tag(v_r_2438_) == 0)
{
lean_object* v_size_2617_; lean_object* v_k_2618_; lean_object* v_v_2619_; lean_object* v_l_2620_; lean_object* v_r_2621_; lean_object* v_size_2622_; lean_object* v_k_2623_; lean_object* v_v_2624_; lean_object* v_l_2625_; lean_object* v_r_2626_; lean_object* v___x_2627_; uint8_t v___x_2628_; 
v_size_2617_ = lean_ctor_get(v_l_2437_, 0);
v_k_2618_ = lean_ctor_get(v_l_2437_, 1);
v_v_2619_ = lean_ctor_get(v_l_2437_, 2);
v_l_2620_ = lean_ctor_get(v_l_2437_, 3);
v_r_2621_ = lean_ctor_get(v_l_2437_, 4);
lean_inc(v_r_2621_);
v_size_2622_ = lean_ctor_get(v_r_2438_, 0);
v_k_2623_ = lean_ctor_get(v_r_2438_, 1);
v_v_2624_ = lean_ctor_get(v_r_2438_, 2);
v_l_2625_ = lean_ctor_get(v_r_2438_, 3);
lean_inc(v_l_2625_);
v_r_2626_ = lean_ctor_get(v_r_2438_, 4);
v___x_2627_ = lean_unsigned_to_nat(1u);
v___x_2628_ = lean_nat_dec_lt(v_size_2617_, v_size_2622_);
if (v___x_2628_ == 0)
{
lean_object* v___x_2630_; uint8_t v_isShared_2631_; uint8_t v_isSharedCheck_2764_; 
lean_inc(v_l_2620_);
lean_inc(v_v_2619_);
lean_inc(v_k_2618_);
v_isSharedCheck_2764_ = !lean_is_exclusive(v_l_2437_);
if (v_isSharedCheck_2764_ == 0)
{
lean_object* v_unused_2765_; lean_object* v_unused_2766_; lean_object* v_unused_2767_; lean_object* v_unused_2768_; lean_object* v_unused_2769_; 
v_unused_2765_ = lean_ctor_get(v_l_2437_, 4);
lean_dec(v_unused_2765_);
v_unused_2766_ = lean_ctor_get(v_l_2437_, 3);
lean_dec(v_unused_2766_);
v_unused_2767_ = lean_ctor_get(v_l_2437_, 2);
lean_dec(v_unused_2767_);
v_unused_2768_ = lean_ctor_get(v_l_2437_, 1);
lean_dec(v_unused_2768_);
v_unused_2769_ = lean_ctor_get(v_l_2437_, 0);
lean_dec(v_unused_2769_);
v___x_2630_ = v_l_2437_;
v_isShared_2631_ = v_isSharedCheck_2764_;
goto v_resetjp_2629_;
}
else
{
lean_dec(v_l_2437_);
v___x_2630_ = lean_box(0);
v_isShared_2631_ = v_isSharedCheck_2764_;
goto v_resetjp_2629_;
}
v_resetjp_2629_:
{
lean_object* v___x_2632_; lean_object* v_tree_2633_; 
v___x_2632_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_2618_, v_v_2619_, v_l_2620_, v_r_2621_);
v_tree_2633_ = lean_ctor_get(v___x_2632_, 2);
if (lean_obj_tag(v_tree_2633_) == 0)
{
lean_object* v_k_2634_; lean_object* v_v_2635_; lean_object* v_size_2636_; lean_object* v___x_2637_; lean_object* v___x_2638_; uint8_t v___x_2639_; 
lean_inc_ref(v_tree_2633_);
v_k_2634_ = lean_ctor_get(v___x_2632_, 0);
lean_inc(v_k_2634_);
v_v_2635_ = lean_ctor_get(v___x_2632_, 1);
lean_inc(v_v_2635_);
lean_dec_ref(v___x_2632_);
v_size_2636_ = lean_ctor_get(v_tree_2633_, 0);
v___x_2637_ = lean_unsigned_to_nat(3u);
v___x_2638_ = lean_nat_mul(v___x_2637_, v_size_2636_);
v___x_2639_ = lean_nat_dec_lt(v___x_2638_, v_size_2622_);
lean_dec(v___x_2638_);
if (v___x_2639_ == 0)
{
lean_object* v___x_2640_; lean_object* v___x_2641_; lean_object* v___x_2643_; 
lean_dec(v_l_2625_);
v___x_2640_ = lean_nat_add(v___x_2627_, v_size_2636_);
v___x_2641_ = lean_nat_add(v___x_2640_, v_size_2622_);
lean_dec(v___x_2640_);
if (v_isShared_2631_ == 0)
{
lean_ctor_set(v___x_2630_, 4, v_r_2438_);
lean_ctor_set(v___x_2630_, 3, v_tree_2633_);
lean_ctor_set(v___x_2630_, 2, v_v_2635_);
lean_ctor_set(v___x_2630_, 1, v_k_2634_);
lean_ctor_set(v___x_2630_, 0, v___x_2641_);
v___x_2643_ = v___x_2630_;
goto v_reusejp_2642_;
}
else
{
lean_object* v_reuseFailAlloc_2644_; 
v_reuseFailAlloc_2644_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2644_, 0, v___x_2641_);
lean_ctor_set(v_reuseFailAlloc_2644_, 1, v_k_2634_);
lean_ctor_set(v_reuseFailAlloc_2644_, 2, v_v_2635_);
lean_ctor_set(v_reuseFailAlloc_2644_, 3, v_tree_2633_);
lean_ctor_set(v_reuseFailAlloc_2644_, 4, v_r_2438_);
v___x_2643_ = v_reuseFailAlloc_2644_;
goto v_reusejp_2642_;
}
v_reusejp_2642_:
{
return v___x_2643_;
}
}
else
{
lean_object* v___x_2646_; uint8_t v_isShared_2647_; uint8_t v_isSharedCheck_2699_; 
lean_inc(v_r_2626_);
lean_inc(v_v_2624_);
lean_inc(v_k_2623_);
lean_inc(v_size_2622_);
v_isSharedCheck_2699_ = !lean_is_exclusive(v_r_2438_);
if (v_isSharedCheck_2699_ == 0)
{
lean_object* v_unused_2700_; lean_object* v_unused_2701_; lean_object* v_unused_2702_; lean_object* v_unused_2703_; lean_object* v_unused_2704_; 
v_unused_2700_ = lean_ctor_get(v_r_2438_, 4);
lean_dec(v_unused_2700_);
v_unused_2701_ = lean_ctor_get(v_r_2438_, 3);
lean_dec(v_unused_2701_);
v_unused_2702_ = lean_ctor_get(v_r_2438_, 2);
lean_dec(v_unused_2702_);
v_unused_2703_ = lean_ctor_get(v_r_2438_, 1);
lean_dec(v_unused_2703_);
v_unused_2704_ = lean_ctor_get(v_r_2438_, 0);
lean_dec(v_unused_2704_);
v___x_2646_ = v_r_2438_;
v_isShared_2647_ = v_isSharedCheck_2699_;
goto v_resetjp_2645_;
}
else
{
lean_dec(v_r_2438_);
v___x_2646_ = lean_box(0);
v_isShared_2647_ = v_isSharedCheck_2699_;
goto v_resetjp_2645_;
}
v_resetjp_2645_:
{
lean_object* v_size_2648_; lean_object* v_k_2649_; lean_object* v_v_2650_; lean_object* v_l_2651_; lean_object* v_r_2652_; lean_object* v_size_2653_; lean_object* v___x_2654_; lean_object* v___x_2655_; uint8_t v___x_2656_; 
v_size_2648_ = lean_ctor_get(v_l_2625_, 0);
v_k_2649_ = lean_ctor_get(v_l_2625_, 1);
v_v_2650_ = lean_ctor_get(v_l_2625_, 2);
v_l_2651_ = lean_ctor_get(v_l_2625_, 3);
v_r_2652_ = lean_ctor_get(v_l_2625_, 4);
v_size_2653_ = lean_ctor_get(v_r_2626_, 0);
v___x_2654_ = lean_unsigned_to_nat(2u);
v___x_2655_ = lean_nat_mul(v___x_2654_, v_size_2653_);
v___x_2656_ = lean_nat_dec_lt(v_size_2648_, v___x_2655_);
lean_dec(v___x_2655_);
if (v___x_2656_ == 0)
{
lean_object* v___x_2658_; uint8_t v_isShared_2659_; uint8_t v_isSharedCheck_2684_; 
lean_inc(v_r_2652_);
lean_inc(v_l_2651_);
lean_inc(v_v_2650_);
lean_inc(v_k_2649_);
v_isSharedCheck_2684_ = !lean_is_exclusive(v_l_2625_);
if (v_isSharedCheck_2684_ == 0)
{
lean_object* v_unused_2685_; lean_object* v_unused_2686_; lean_object* v_unused_2687_; lean_object* v_unused_2688_; lean_object* v_unused_2689_; 
v_unused_2685_ = lean_ctor_get(v_l_2625_, 4);
lean_dec(v_unused_2685_);
v_unused_2686_ = lean_ctor_get(v_l_2625_, 3);
lean_dec(v_unused_2686_);
v_unused_2687_ = lean_ctor_get(v_l_2625_, 2);
lean_dec(v_unused_2687_);
v_unused_2688_ = lean_ctor_get(v_l_2625_, 1);
lean_dec(v_unused_2688_);
v_unused_2689_ = lean_ctor_get(v_l_2625_, 0);
lean_dec(v_unused_2689_);
v___x_2658_ = v_l_2625_;
v_isShared_2659_ = v_isSharedCheck_2684_;
goto v_resetjp_2657_;
}
else
{
lean_dec(v_l_2625_);
v___x_2658_ = lean_box(0);
v_isShared_2659_ = v_isSharedCheck_2684_;
goto v_resetjp_2657_;
}
v_resetjp_2657_:
{
lean_object* v___x_2660_; lean_object* v___x_2661_; lean_object* v___y_2663_; lean_object* v___y_2664_; lean_object* v___y_2665_; lean_object* v___y_2674_; 
v___x_2660_ = lean_nat_add(v___x_2627_, v_size_2636_);
v___x_2661_ = lean_nat_add(v___x_2660_, v_size_2622_);
lean_dec(v_size_2622_);
if (lean_obj_tag(v_l_2651_) == 0)
{
lean_object* v_size_2682_; 
v_size_2682_ = lean_ctor_get(v_l_2651_, 0);
lean_inc(v_size_2682_);
v___y_2674_ = v_size_2682_;
goto v___jp_2673_;
}
else
{
lean_object* v___x_2683_; 
v___x_2683_ = lean_unsigned_to_nat(0u);
v___y_2674_ = v___x_2683_;
goto v___jp_2673_;
}
v___jp_2662_:
{
lean_object* v___x_2666_; lean_object* v___x_2668_; 
v___x_2666_ = lean_nat_add(v___y_2664_, v___y_2665_);
lean_dec(v___y_2665_);
lean_dec(v___y_2664_);
if (v_isShared_2659_ == 0)
{
lean_ctor_set(v___x_2658_, 4, v_r_2626_);
lean_ctor_set(v___x_2658_, 3, v_r_2652_);
lean_ctor_set(v___x_2658_, 2, v_v_2624_);
lean_ctor_set(v___x_2658_, 1, v_k_2623_);
lean_ctor_set(v___x_2658_, 0, v___x_2666_);
v___x_2668_ = v___x_2658_;
goto v_reusejp_2667_;
}
else
{
lean_object* v_reuseFailAlloc_2672_; 
v_reuseFailAlloc_2672_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2672_, 0, v___x_2666_);
lean_ctor_set(v_reuseFailAlloc_2672_, 1, v_k_2623_);
lean_ctor_set(v_reuseFailAlloc_2672_, 2, v_v_2624_);
lean_ctor_set(v_reuseFailAlloc_2672_, 3, v_r_2652_);
lean_ctor_set(v_reuseFailAlloc_2672_, 4, v_r_2626_);
v___x_2668_ = v_reuseFailAlloc_2672_;
goto v_reusejp_2667_;
}
v_reusejp_2667_:
{
lean_object* v___x_2670_; 
if (v_isShared_2647_ == 0)
{
lean_ctor_set(v___x_2646_, 4, v___x_2668_);
lean_ctor_set(v___x_2646_, 3, v___y_2663_);
lean_ctor_set(v___x_2646_, 2, v_v_2650_);
lean_ctor_set(v___x_2646_, 1, v_k_2649_);
lean_ctor_set(v___x_2646_, 0, v___x_2661_);
v___x_2670_ = v___x_2646_;
goto v_reusejp_2669_;
}
else
{
lean_object* v_reuseFailAlloc_2671_; 
v_reuseFailAlloc_2671_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2671_, 0, v___x_2661_);
lean_ctor_set(v_reuseFailAlloc_2671_, 1, v_k_2649_);
lean_ctor_set(v_reuseFailAlloc_2671_, 2, v_v_2650_);
lean_ctor_set(v_reuseFailAlloc_2671_, 3, v___y_2663_);
lean_ctor_set(v_reuseFailAlloc_2671_, 4, v___x_2668_);
v___x_2670_ = v_reuseFailAlloc_2671_;
goto v_reusejp_2669_;
}
v_reusejp_2669_:
{
return v___x_2670_;
}
}
}
v___jp_2673_:
{
lean_object* v___x_2675_; lean_object* v___x_2677_; 
v___x_2675_ = lean_nat_add(v___x_2660_, v___y_2674_);
lean_dec(v___y_2674_);
lean_dec(v___x_2660_);
if (v_isShared_2631_ == 0)
{
lean_ctor_set(v___x_2630_, 4, v_l_2651_);
lean_ctor_set(v___x_2630_, 3, v_tree_2633_);
lean_ctor_set(v___x_2630_, 2, v_v_2635_);
lean_ctor_set(v___x_2630_, 1, v_k_2634_);
lean_ctor_set(v___x_2630_, 0, v___x_2675_);
v___x_2677_ = v___x_2630_;
goto v_reusejp_2676_;
}
else
{
lean_object* v_reuseFailAlloc_2681_; 
v_reuseFailAlloc_2681_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2681_, 0, v___x_2675_);
lean_ctor_set(v_reuseFailAlloc_2681_, 1, v_k_2634_);
lean_ctor_set(v_reuseFailAlloc_2681_, 2, v_v_2635_);
lean_ctor_set(v_reuseFailAlloc_2681_, 3, v_tree_2633_);
lean_ctor_set(v_reuseFailAlloc_2681_, 4, v_l_2651_);
v___x_2677_ = v_reuseFailAlloc_2681_;
goto v_reusejp_2676_;
}
v_reusejp_2676_:
{
lean_object* v___x_2678_; 
v___x_2678_ = lean_nat_add(v___x_2627_, v_size_2653_);
if (lean_obj_tag(v_r_2652_) == 0)
{
lean_object* v_size_2679_; 
v_size_2679_ = lean_ctor_get(v_r_2652_, 0);
lean_inc(v_size_2679_);
v___y_2663_ = v___x_2677_;
v___y_2664_ = v___x_2678_;
v___y_2665_ = v_size_2679_;
goto v___jp_2662_;
}
else
{
lean_object* v___x_2680_; 
v___x_2680_ = lean_unsigned_to_nat(0u);
v___y_2663_ = v___x_2677_;
v___y_2664_ = v___x_2678_;
v___y_2665_ = v___x_2680_;
goto v___jp_2662_;
}
}
}
}
}
else
{
lean_object* v___x_2690_; lean_object* v___x_2691_; lean_object* v___x_2692_; lean_object* v___x_2694_; 
v___x_2690_ = lean_nat_add(v___x_2627_, v_size_2636_);
v___x_2691_ = lean_nat_add(v___x_2690_, v_size_2622_);
lean_dec(v_size_2622_);
v___x_2692_ = lean_nat_add(v___x_2690_, v_size_2648_);
lean_dec(v___x_2690_);
if (v_isShared_2647_ == 0)
{
lean_ctor_set(v___x_2646_, 4, v_l_2625_);
lean_ctor_set(v___x_2646_, 3, v_tree_2633_);
lean_ctor_set(v___x_2646_, 2, v_v_2635_);
lean_ctor_set(v___x_2646_, 1, v_k_2634_);
lean_ctor_set(v___x_2646_, 0, v___x_2692_);
v___x_2694_ = v___x_2646_;
goto v_reusejp_2693_;
}
else
{
lean_object* v_reuseFailAlloc_2698_; 
v_reuseFailAlloc_2698_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2698_, 0, v___x_2692_);
lean_ctor_set(v_reuseFailAlloc_2698_, 1, v_k_2634_);
lean_ctor_set(v_reuseFailAlloc_2698_, 2, v_v_2635_);
lean_ctor_set(v_reuseFailAlloc_2698_, 3, v_tree_2633_);
lean_ctor_set(v_reuseFailAlloc_2698_, 4, v_l_2625_);
v___x_2694_ = v_reuseFailAlloc_2698_;
goto v_reusejp_2693_;
}
v_reusejp_2693_:
{
lean_object* v___x_2696_; 
if (v_isShared_2631_ == 0)
{
lean_ctor_set(v___x_2630_, 4, v_r_2626_);
lean_ctor_set(v___x_2630_, 3, v___x_2694_);
lean_ctor_set(v___x_2630_, 2, v_v_2624_);
lean_ctor_set(v___x_2630_, 1, v_k_2623_);
lean_ctor_set(v___x_2630_, 0, v___x_2691_);
v___x_2696_ = v___x_2630_;
goto v_reusejp_2695_;
}
else
{
lean_object* v_reuseFailAlloc_2697_; 
v_reuseFailAlloc_2697_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2697_, 0, v___x_2691_);
lean_ctor_set(v_reuseFailAlloc_2697_, 1, v_k_2623_);
lean_ctor_set(v_reuseFailAlloc_2697_, 2, v_v_2624_);
lean_ctor_set(v_reuseFailAlloc_2697_, 3, v___x_2694_);
lean_ctor_set(v_reuseFailAlloc_2697_, 4, v_r_2626_);
v___x_2696_ = v_reuseFailAlloc_2697_;
goto v_reusejp_2695_;
}
v_reusejp_2695_:
{
return v___x_2696_;
}
}
}
}
}
}
else
{
lean_object* v___x_2706_; uint8_t v_isShared_2707_; uint8_t v_isSharedCheck_2758_; 
lean_inc(v_r_2626_);
lean_inc(v_v_2624_);
lean_inc(v_k_2623_);
lean_inc(v_size_2622_);
v_isSharedCheck_2758_ = !lean_is_exclusive(v_r_2438_);
if (v_isSharedCheck_2758_ == 0)
{
lean_object* v_unused_2759_; lean_object* v_unused_2760_; lean_object* v_unused_2761_; lean_object* v_unused_2762_; lean_object* v_unused_2763_; 
v_unused_2759_ = lean_ctor_get(v_r_2438_, 4);
lean_dec(v_unused_2759_);
v_unused_2760_ = lean_ctor_get(v_r_2438_, 3);
lean_dec(v_unused_2760_);
v_unused_2761_ = lean_ctor_get(v_r_2438_, 2);
lean_dec(v_unused_2761_);
v_unused_2762_ = lean_ctor_get(v_r_2438_, 1);
lean_dec(v_unused_2762_);
v_unused_2763_ = lean_ctor_get(v_r_2438_, 0);
lean_dec(v_unused_2763_);
v___x_2706_ = v_r_2438_;
v_isShared_2707_ = v_isSharedCheck_2758_;
goto v_resetjp_2705_;
}
else
{
lean_dec(v_r_2438_);
v___x_2706_ = lean_box(0);
v_isShared_2707_ = v_isSharedCheck_2758_;
goto v_resetjp_2705_;
}
v_resetjp_2705_:
{
if (lean_obj_tag(v_l_2625_) == 0)
{
if (lean_obj_tag(v_r_2626_) == 0)
{
lean_object* v_k_2708_; lean_object* v_v_2709_; lean_object* v_size_2710_; lean_object* v___x_2711_; lean_object* v___x_2712_; lean_object* v___x_2714_; 
lean_inc(v_tree_2633_);
v_k_2708_ = lean_ctor_get(v___x_2632_, 0);
lean_inc(v_k_2708_);
v_v_2709_ = lean_ctor_get(v___x_2632_, 1);
lean_inc(v_v_2709_);
lean_dec_ref(v___x_2632_);
v_size_2710_ = lean_ctor_get(v_l_2625_, 0);
v___x_2711_ = lean_nat_add(v___x_2627_, v_size_2622_);
lean_dec(v_size_2622_);
v___x_2712_ = lean_nat_add(v___x_2627_, v_size_2710_);
if (v_isShared_2707_ == 0)
{
lean_ctor_set(v___x_2706_, 4, v_l_2625_);
lean_ctor_set(v___x_2706_, 3, v_tree_2633_);
lean_ctor_set(v___x_2706_, 2, v_v_2709_);
lean_ctor_set(v___x_2706_, 1, v_k_2708_);
lean_ctor_set(v___x_2706_, 0, v___x_2712_);
v___x_2714_ = v___x_2706_;
goto v_reusejp_2713_;
}
else
{
lean_object* v_reuseFailAlloc_2718_; 
v_reuseFailAlloc_2718_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2718_, 0, v___x_2712_);
lean_ctor_set(v_reuseFailAlloc_2718_, 1, v_k_2708_);
lean_ctor_set(v_reuseFailAlloc_2718_, 2, v_v_2709_);
lean_ctor_set(v_reuseFailAlloc_2718_, 3, v_tree_2633_);
lean_ctor_set(v_reuseFailAlloc_2718_, 4, v_l_2625_);
v___x_2714_ = v_reuseFailAlloc_2718_;
goto v_reusejp_2713_;
}
v_reusejp_2713_:
{
lean_object* v___x_2716_; 
if (v_isShared_2631_ == 0)
{
lean_ctor_set(v___x_2630_, 4, v_r_2626_);
lean_ctor_set(v___x_2630_, 3, v___x_2714_);
lean_ctor_set(v___x_2630_, 2, v_v_2624_);
lean_ctor_set(v___x_2630_, 1, v_k_2623_);
lean_ctor_set(v___x_2630_, 0, v___x_2711_);
v___x_2716_ = v___x_2630_;
goto v_reusejp_2715_;
}
else
{
lean_object* v_reuseFailAlloc_2717_; 
v_reuseFailAlloc_2717_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2717_, 0, v___x_2711_);
lean_ctor_set(v_reuseFailAlloc_2717_, 1, v_k_2623_);
lean_ctor_set(v_reuseFailAlloc_2717_, 2, v_v_2624_);
lean_ctor_set(v_reuseFailAlloc_2717_, 3, v___x_2714_);
lean_ctor_set(v_reuseFailAlloc_2717_, 4, v_r_2626_);
v___x_2716_ = v_reuseFailAlloc_2717_;
goto v_reusejp_2715_;
}
v_reusejp_2715_:
{
return v___x_2716_;
}
}
}
else
{
lean_object* v_k_2719_; lean_object* v_v_2720_; lean_object* v_k_2721_; lean_object* v_v_2722_; lean_object* v___x_2724_; uint8_t v_isShared_2725_; uint8_t v_isSharedCheck_2736_; 
lean_dec(v_size_2622_);
v_k_2719_ = lean_ctor_get(v___x_2632_, 0);
lean_inc(v_k_2719_);
v_v_2720_ = lean_ctor_get(v___x_2632_, 1);
lean_inc(v_v_2720_);
lean_dec_ref(v___x_2632_);
v_k_2721_ = lean_ctor_get(v_l_2625_, 1);
v_v_2722_ = lean_ctor_get(v_l_2625_, 2);
v_isSharedCheck_2736_ = !lean_is_exclusive(v_l_2625_);
if (v_isSharedCheck_2736_ == 0)
{
lean_object* v_unused_2737_; lean_object* v_unused_2738_; lean_object* v_unused_2739_; 
v_unused_2737_ = lean_ctor_get(v_l_2625_, 4);
lean_dec(v_unused_2737_);
v_unused_2738_ = lean_ctor_get(v_l_2625_, 3);
lean_dec(v_unused_2738_);
v_unused_2739_ = lean_ctor_get(v_l_2625_, 0);
lean_dec(v_unused_2739_);
v___x_2724_ = v_l_2625_;
v_isShared_2725_ = v_isSharedCheck_2736_;
goto v_resetjp_2723_;
}
else
{
lean_inc(v_v_2722_);
lean_inc(v_k_2721_);
lean_dec(v_l_2625_);
v___x_2724_ = lean_box(0);
v_isShared_2725_ = v_isSharedCheck_2736_;
goto v_resetjp_2723_;
}
v_resetjp_2723_:
{
lean_object* v___x_2726_; lean_object* v___x_2728_; 
v___x_2726_ = lean_unsigned_to_nat(3u);
if (v_isShared_2725_ == 0)
{
lean_ctor_set(v___x_2724_, 4, v_r_2626_);
lean_ctor_set(v___x_2724_, 3, v_r_2626_);
lean_ctor_set(v___x_2724_, 2, v_v_2720_);
lean_ctor_set(v___x_2724_, 1, v_k_2719_);
lean_ctor_set(v___x_2724_, 0, v___x_2627_);
v___x_2728_ = v___x_2724_;
goto v_reusejp_2727_;
}
else
{
lean_object* v_reuseFailAlloc_2735_; 
v_reuseFailAlloc_2735_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2735_, 0, v___x_2627_);
lean_ctor_set(v_reuseFailAlloc_2735_, 1, v_k_2719_);
lean_ctor_set(v_reuseFailAlloc_2735_, 2, v_v_2720_);
lean_ctor_set(v_reuseFailAlloc_2735_, 3, v_r_2626_);
lean_ctor_set(v_reuseFailAlloc_2735_, 4, v_r_2626_);
v___x_2728_ = v_reuseFailAlloc_2735_;
goto v_reusejp_2727_;
}
v_reusejp_2727_:
{
lean_object* v___x_2730_; 
if (v_isShared_2707_ == 0)
{
lean_ctor_set(v___x_2706_, 3, v_r_2626_);
lean_ctor_set(v___x_2706_, 0, v___x_2627_);
v___x_2730_ = v___x_2706_;
goto v_reusejp_2729_;
}
else
{
lean_object* v_reuseFailAlloc_2734_; 
v_reuseFailAlloc_2734_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2734_, 0, v___x_2627_);
lean_ctor_set(v_reuseFailAlloc_2734_, 1, v_k_2623_);
lean_ctor_set(v_reuseFailAlloc_2734_, 2, v_v_2624_);
lean_ctor_set(v_reuseFailAlloc_2734_, 3, v_r_2626_);
lean_ctor_set(v_reuseFailAlloc_2734_, 4, v_r_2626_);
v___x_2730_ = v_reuseFailAlloc_2734_;
goto v_reusejp_2729_;
}
v_reusejp_2729_:
{
lean_object* v___x_2732_; 
if (v_isShared_2631_ == 0)
{
lean_ctor_set(v___x_2630_, 4, v___x_2730_);
lean_ctor_set(v___x_2630_, 3, v___x_2728_);
lean_ctor_set(v___x_2630_, 2, v_v_2722_);
lean_ctor_set(v___x_2630_, 1, v_k_2721_);
lean_ctor_set(v___x_2630_, 0, v___x_2726_);
v___x_2732_ = v___x_2630_;
goto v_reusejp_2731_;
}
else
{
lean_object* v_reuseFailAlloc_2733_; 
v_reuseFailAlloc_2733_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2733_, 0, v___x_2726_);
lean_ctor_set(v_reuseFailAlloc_2733_, 1, v_k_2721_);
lean_ctor_set(v_reuseFailAlloc_2733_, 2, v_v_2722_);
lean_ctor_set(v_reuseFailAlloc_2733_, 3, v___x_2728_);
lean_ctor_set(v_reuseFailAlloc_2733_, 4, v___x_2730_);
v___x_2732_ = v_reuseFailAlloc_2733_;
goto v_reusejp_2731_;
}
v_reusejp_2731_:
{
return v___x_2732_;
}
}
}
}
}
}
else
{
if (lean_obj_tag(v_r_2626_) == 0)
{
lean_object* v_k_2740_; lean_object* v_v_2741_; lean_object* v___x_2742_; lean_object* v___x_2744_; 
lean_dec(v_size_2622_);
v_k_2740_ = lean_ctor_get(v___x_2632_, 0);
lean_inc(v_k_2740_);
v_v_2741_ = lean_ctor_get(v___x_2632_, 1);
lean_inc(v_v_2741_);
lean_dec_ref(v___x_2632_);
v___x_2742_ = lean_unsigned_to_nat(3u);
if (v_isShared_2707_ == 0)
{
lean_ctor_set(v___x_2706_, 4, v_l_2625_);
lean_ctor_set(v___x_2706_, 2, v_v_2741_);
lean_ctor_set(v___x_2706_, 1, v_k_2740_);
lean_ctor_set(v___x_2706_, 0, v___x_2627_);
v___x_2744_ = v___x_2706_;
goto v_reusejp_2743_;
}
else
{
lean_object* v_reuseFailAlloc_2748_; 
v_reuseFailAlloc_2748_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2748_, 0, v___x_2627_);
lean_ctor_set(v_reuseFailAlloc_2748_, 1, v_k_2740_);
lean_ctor_set(v_reuseFailAlloc_2748_, 2, v_v_2741_);
lean_ctor_set(v_reuseFailAlloc_2748_, 3, v_l_2625_);
lean_ctor_set(v_reuseFailAlloc_2748_, 4, v_l_2625_);
v___x_2744_ = v_reuseFailAlloc_2748_;
goto v_reusejp_2743_;
}
v_reusejp_2743_:
{
lean_object* v___x_2746_; 
if (v_isShared_2631_ == 0)
{
lean_ctor_set(v___x_2630_, 4, v_r_2626_);
lean_ctor_set(v___x_2630_, 3, v___x_2744_);
lean_ctor_set(v___x_2630_, 2, v_v_2624_);
lean_ctor_set(v___x_2630_, 1, v_k_2623_);
lean_ctor_set(v___x_2630_, 0, v___x_2742_);
v___x_2746_ = v___x_2630_;
goto v_reusejp_2745_;
}
else
{
lean_object* v_reuseFailAlloc_2747_; 
v_reuseFailAlloc_2747_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2747_, 0, v___x_2742_);
lean_ctor_set(v_reuseFailAlloc_2747_, 1, v_k_2623_);
lean_ctor_set(v_reuseFailAlloc_2747_, 2, v_v_2624_);
lean_ctor_set(v_reuseFailAlloc_2747_, 3, v___x_2744_);
lean_ctor_set(v_reuseFailAlloc_2747_, 4, v_r_2626_);
v___x_2746_ = v_reuseFailAlloc_2747_;
goto v_reusejp_2745_;
}
v_reusejp_2745_:
{
return v___x_2746_;
}
}
}
else
{
lean_object* v_k_2749_; lean_object* v_v_2750_; lean_object* v___x_2752_; 
v_k_2749_ = lean_ctor_get(v___x_2632_, 0);
lean_inc(v_k_2749_);
v_v_2750_ = lean_ctor_get(v___x_2632_, 1);
lean_inc(v_v_2750_);
lean_dec_ref(v___x_2632_);
if (v_isShared_2707_ == 0)
{
lean_ctor_set(v___x_2706_, 3, v_r_2626_);
v___x_2752_ = v___x_2706_;
goto v_reusejp_2751_;
}
else
{
lean_object* v_reuseFailAlloc_2757_; 
v_reuseFailAlloc_2757_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2757_, 0, v_size_2622_);
lean_ctor_set(v_reuseFailAlloc_2757_, 1, v_k_2623_);
lean_ctor_set(v_reuseFailAlloc_2757_, 2, v_v_2624_);
lean_ctor_set(v_reuseFailAlloc_2757_, 3, v_r_2626_);
lean_ctor_set(v_reuseFailAlloc_2757_, 4, v_r_2626_);
v___x_2752_ = v_reuseFailAlloc_2757_;
goto v_reusejp_2751_;
}
v_reusejp_2751_:
{
lean_object* v___x_2753_; lean_object* v___x_2755_; 
v___x_2753_ = lean_unsigned_to_nat(2u);
if (v_isShared_2631_ == 0)
{
lean_ctor_set(v___x_2630_, 4, v___x_2752_);
lean_ctor_set(v___x_2630_, 3, v_r_2626_);
lean_ctor_set(v___x_2630_, 2, v_v_2750_);
lean_ctor_set(v___x_2630_, 1, v_k_2749_);
lean_ctor_set(v___x_2630_, 0, v___x_2753_);
v___x_2755_ = v___x_2630_;
goto v_reusejp_2754_;
}
else
{
lean_object* v_reuseFailAlloc_2756_; 
v_reuseFailAlloc_2756_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2756_, 0, v___x_2753_);
lean_ctor_set(v_reuseFailAlloc_2756_, 1, v_k_2749_);
lean_ctor_set(v_reuseFailAlloc_2756_, 2, v_v_2750_);
lean_ctor_set(v_reuseFailAlloc_2756_, 3, v_r_2626_);
lean_ctor_set(v_reuseFailAlloc_2756_, 4, v___x_2752_);
v___x_2755_ = v_reuseFailAlloc_2756_;
goto v_reusejp_2754_;
}
v_reusejp_2754_:
{
return v___x_2755_;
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
lean_object* v___x_2771_; uint8_t v_isShared_2772_; uint8_t v_isSharedCheck_2922_; 
lean_inc(v_r_2626_);
lean_inc(v_v_2624_);
lean_inc(v_k_2623_);
v_isSharedCheck_2922_ = !lean_is_exclusive(v_r_2438_);
if (v_isSharedCheck_2922_ == 0)
{
lean_object* v_unused_2923_; lean_object* v_unused_2924_; lean_object* v_unused_2925_; lean_object* v_unused_2926_; lean_object* v_unused_2927_; 
v_unused_2923_ = lean_ctor_get(v_r_2438_, 4);
lean_dec(v_unused_2923_);
v_unused_2924_ = lean_ctor_get(v_r_2438_, 3);
lean_dec(v_unused_2924_);
v_unused_2925_ = lean_ctor_get(v_r_2438_, 2);
lean_dec(v_unused_2925_);
v_unused_2926_ = lean_ctor_get(v_r_2438_, 1);
lean_dec(v_unused_2926_);
v_unused_2927_ = lean_ctor_get(v_r_2438_, 0);
lean_dec(v_unused_2927_);
v___x_2771_ = v_r_2438_;
v_isShared_2772_ = v_isSharedCheck_2922_;
goto v_resetjp_2770_;
}
else
{
lean_dec(v_r_2438_);
v___x_2771_ = lean_box(0);
v_isShared_2772_ = v_isSharedCheck_2922_;
goto v_resetjp_2770_;
}
v_resetjp_2770_:
{
lean_object* v___x_2773_; lean_object* v_tree_2774_; 
v___x_2773_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_2623_, v_v_2624_, v_l_2625_, v_r_2626_);
v_tree_2774_ = lean_ctor_get(v___x_2773_, 2);
lean_inc(v_tree_2774_);
if (lean_obj_tag(v_tree_2774_) == 0)
{
lean_object* v_k_2775_; lean_object* v_v_2776_; lean_object* v_size_2777_; lean_object* v___x_2778_; lean_object* v___x_2779_; uint8_t v___x_2780_; 
v_k_2775_ = lean_ctor_get(v___x_2773_, 0);
lean_inc(v_k_2775_);
v_v_2776_ = lean_ctor_get(v___x_2773_, 1);
lean_inc(v_v_2776_);
lean_dec_ref(v___x_2773_);
v_size_2777_ = lean_ctor_get(v_tree_2774_, 0);
v___x_2778_ = lean_unsigned_to_nat(3u);
v___x_2779_ = lean_nat_mul(v___x_2778_, v_size_2777_);
v___x_2780_ = lean_nat_dec_lt(v___x_2779_, v_size_2617_);
lean_dec(v___x_2779_);
if (v___x_2780_ == 0)
{
lean_object* v___x_2781_; lean_object* v___x_2782_; lean_object* v___x_2784_; 
lean_dec(v_r_2621_);
v___x_2781_ = lean_nat_add(v___x_2627_, v_size_2617_);
v___x_2782_ = lean_nat_add(v___x_2781_, v_size_2777_);
lean_dec(v___x_2781_);
if (v_isShared_2772_ == 0)
{
lean_ctor_set(v___x_2771_, 4, v_tree_2774_);
lean_ctor_set(v___x_2771_, 3, v_l_2437_);
lean_ctor_set(v___x_2771_, 2, v_v_2776_);
lean_ctor_set(v___x_2771_, 1, v_k_2775_);
lean_ctor_set(v___x_2771_, 0, v___x_2782_);
v___x_2784_ = v___x_2771_;
goto v_reusejp_2783_;
}
else
{
lean_object* v_reuseFailAlloc_2785_; 
v_reuseFailAlloc_2785_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2785_, 0, v___x_2782_);
lean_ctor_set(v_reuseFailAlloc_2785_, 1, v_k_2775_);
lean_ctor_set(v_reuseFailAlloc_2785_, 2, v_v_2776_);
lean_ctor_set(v_reuseFailAlloc_2785_, 3, v_l_2437_);
lean_ctor_set(v_reuseFailAlloc_2785_, 4, v_tree_2774_);
v___x_2784_ = v_reuseFailAlloc_2785_;
goto v_reusejp_2783_;
}
v_reusejp_2783_:
{
return v___x_2784_;
}
}
else
{
lean_object* v___x_2787_; uint8_t v_isShared_2788_; uint8_t v_isSharedCheck_2851_; 
lean_inc(v_l_2620_);
lean_inc(v_v_2619_);
lean_inc(v_k_2618_);
lean_inc(v_size_2617_);
v_isSharedCheck_2851_ = !lean_is_exclusive(v_l_2437_);
if (v_isSharedCheck_2851_ == 0)
{
lean_object* v_unused_2852_; lean_object* v_unused_2853_; lean_object* v_unused_2854_; lean_object* v_unused_2855_; lean_object* v_unused_2856_; 
v_unused_2852_ = lean_ctor_get(v_l_2437_, 4);
lean_dec(v_unused_2852_);
v_unused_2853_ = lean_ctor_get(v_l_2437_, 3);
lean_dec(v_unused_2853_);
v_unused_2854_ = lean_ctor_get(v_l_2437_, 2);
lean_dec(v_unused_2854_);
v_unused_2855_ = lean_ctor_get(v_l_2437_, 1);
lean_dec(v_unused_2855_);
v_unused_2856_ = lean_ctor_get(v_l_2437_, 0);
lean_dec(v_unused_2856_);
v___x_2787_ = v_l_2437_;
v_isShared_2788_ = v_isSharedCheck_2851_;
goto v_resetjp_2786_;
}
else
{
lean_dec(v_l_2437_);
v___x_2787_ = lean_box(0);
v_isShared_2788_ = v_isSharedCheck_2851_;
goto v_resetjp_2786_;
}
v_resetjp_2786_:
{
lean_object* v_size_2789_; lean_object* v_size_2790_; lean_object* v_k_2791_; lean_object* v_v_2792_; lean_object* v_l_2793_; lean_object* v_r_2794_; lean_object* v___x_2795_; lean_object* v___x_2796_; uint8_t v___x_2797_; 
v_size_2789_ = lean_ctor_get(v_l_2620_, 0);
v_size_2790_ = lean_ctor_get(v_r_2621_, 0);
v_k_2791_ = lean_ctor_get(v_r_2621_, 1);
v_v_2792_ = lean_ctor_get(v_r_2621_, 2);
v_l_2793_ = lean_ctor_get(v_r_2621_, 3);
v_r_2794_ = lean_ctor_get(v_r_2621_, 4);
v___x_2795_ = lean_unsigned_to_nat(2u);
v___x_2796_ = lean_nat_mul(v___x_2795_, v_size_2789_);
v___x_2797_ = lean_nat_dec_lt(v_size_2790_, v___x_2796_);
lean_dec(v___x_2796_);
if (v___x_2797_ == 0)
{
lean_object* v___x_2799_; uint8_t v_isShared_2800_; uint8_t v_isSharedCheck_2835_; 
lean_inc(v_r_2794_);
lean_inc(v_l_2793_);
lean_inc(v_v_2792_);
lean_inc(v_k_2791_);
lean_del_object(v___x_2787_);
v_isSharedCheck_2835_ = !lean_is_exclusive(v_r_2621_);
if (v_isSharedCheck_2835_ == 0)
{
lean_object* v_unused_2836_; lean_object* v_unused_2837_; lean_object* v_unused_2838_; lean_object* v_unused_2839_; lean_object* v_unused_2840_; 
v_unused_2836_ = lean_ctor_get(v_r_2621_, 4);
lean_dec(v_unused_2836_);
v_unused_2837_ = lean_ctor_get(v_r_2621_, 3);
lean_dec(v_unused_2837_);
v_unused_2838_ = lean_ctor_get(v_r_2621_, 2);
lean_dec(v_unused_2838_);
v_unused_2839_ = lean_ctor_get(v_r_2621_, 1);
lean_dec(v_unused_2839_);
v_unused_2840_ = lean_ctor_get(v_r_2621_, 0);
lean_dec(v_unused_2840_);
v___x_2799_ = v_r_2621_;
v_isShared_2800_ = v_isSharedCheck_2835_;
goto v_resetjp_2798_;
}
else
{
lean_dec(v_r_2621_);
v___x_2799_ = lean_box(0);
v_isShared_2800_ = v_isSharedCheck_2835_;
goto v_resetjp_2798_;
}
v_resetjp_2798_:
{
lean_object* v___x_2801_; lean_object* v___x_2802_; lean_object* v___y_2804_; lean_object* v___y_2805_; lean_object* v___y_2806_; lean_object* v___x_2823_; lean_object* v___y_2825_; 
v___x_2801_ = lean_nat_add(v___x_2627_, v_size_2617_);
lean_dec(v_size_2617_);
v___x_2802_ = lean_nat_add(v___x_2801_, v_size_2777_);
lean_dec(v___x_2801_);
v___x_2823_ = lean_nat_add(v___x_2627_, v_size_2789_);
if (lean_obj_tag(v_l_2793_) == 0)
{
lean_object* v_size_2833_; 
v_size_2833_ = lean_ctor_get(v_l_2793_, 0);
lean_inc(v_size_2833_);
v___y_2825_ = v_size_2833_;
goto v___jp_2824_;
}
else
{
lean_object* v___x_2834_; 
v___x_2834_ = lean_unsigned_to_nat(0u);
v___y_2825_ = v___x_2834_;
goto v___jp_2824_;
}
v___jp_2803_:
{
lean_object* v___x_2807_; lean_object* v___x_2809_; 
v___x_2807_ = lean_nat_add(v___y_2804_, v___y_2806_);
lean_dec(v___y_2806_);
lean_dec(v___y_2804_);
lean_inc_ref(v_tree_2774_);
if (v_isShared_2800_ == 0)
{
lean_ctor_set(v___x_2799_, 4, v_tree_2774_);
lean_ctor_set(v___x_2799_, 3, v_r_2794_);
lean_ctor_set(v___x_2799_, 2, v_v_2776_);
lean_ctor_set(v___x_2799_, 1, v_k_2775_);
lean_ctor_set(v___x_2799_, 0, v___x_2807_);
v___x_2809_ = v___x_2799_;
goto v_reusejp_2808_;
}
else
{
lean_object* v_reuseFailAlloc_2822_; 
v_reuseFailAlloc_2822_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2822_, 0, v___x_2807_);
lean_ctor_set(v_reuseFailAlloc_2822_, 1, v_k_2775_);
lean_ctor_set(v_reuseFailAlloc_2822_, 2, v_v_2776_);
lean_ctor_set(v_reuseFailAlloc_2822_, 3, v_r_2794_);
lean_ctor_set(v_reuseFailAlloc_2822_, 4, v_tree_2774_);
v___x_2809_ = v_reuseFailAlloc_2822_;
goto v_reusejp_2808_;
}
v_reusejp_2808_:
{
lean_object* v___x_2811_; uint8_t v_isShared_2812_; uint8_t v_isSharedCheck_2816_; 
v_isSharedCheck_2816_ = !lean_is_exclusive(v_tree_2774_);
if (v_isSharedCheck_2816_ == 0)
{
lean_object* v_unused_2817_; lean_object* v_unused_2818_; lean_object* v_unused_2819_; lean_object* v_unused_2820_; lean_object* v_unused_2821_; 
v_unused_2817_ = lean_ctor_get(v_tree_2774_, 4);
lean_dec(v_unused_2817_);
v_unused_2818_ = lean_ctor_get(v_tree_2774_, 3);
lean_dec(v_unused_2818_);
v_unused_2819_ = lean_ctor_get(v_tree_2774_, 2);
lean_dec(v_unused_2819_);
v_unused_2820_ = lean_ctor_get(v_tree_2774_, 1);
lean_dec(v_unused_2820_);
v_unused_2821_ = lean_ctor_get(v_tree_2774_, 0);
lean_dec(v_unused_2821_);
v___x_2811_ = v_tree_2774_;
v_isShared_2812_ = v_isSharedCheck_2816_;
goto v_resetjp_2810_;
}
else
{
lean_dec(v_tree_2774_);
v___x_2811_ = lean_box(0);
v_isShared_2812_ = v_isSharedCheck_2816_;
goto v_resetjp_2810_;
}
v_resetjp_2810_:
{
lean_object* v___x_2814_; 
if (v_isShared_2812_ == 0)
{
lean_ctor_set(v___x_2811_, 4, v___x_2809_);
lean_ctor_set(v___x_2811_, 3, v___y_2805_);
lean_ctor_set(v___x_2811_, 2, v_v_2792_);
lean_ctor_set(v___x_2811_, 1, v_k_2791_);
lean_ctor_set(v___x_2811_, 0, v___x_2802_);
v___x_2814_ = v___x_2811_;
goto v_reusejp_2813_;
}
else
{
lean_object* v_reuseFailAlloc_2815_; 
v_reuseFailAlloc_2815_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2815_, 0, v___x_2802_);
lean_ctor_set(v_reuseFailAlloc_2815_, 1, v_k_2791_);
lean_ctor_set(v_reuseFailAlloc_2815_, 2, v_v_2792_);
lean_ctor_set(v_reuseFailAlloc_2815_, 3, v___y_2805_);
lean_ctor_set(v_reuseFailAlloc_2815_, 4, v___x_2809_);
v___x_2814_ = v_reuseFailAlloc_2815_;
goto v_reusejp_2813_;
}
v_reusejp_2813_:
{
return v___x_2814_;
}
}
}
}
v___jp_2824_:
{
lean_object* v___x_2826_; lean_object* v___x_2828_; 
v___x_2826_ = lean_nat_add(v___x_2823_, v___y_2825_);
lean_dec(v___y_2825_);
lean_dec(v___x_2823_);
if (v_isShared_2772_ == 0)
{
lean_ctor_set(v___x_2771_, 4, v_l_2793_);
lean_ctor_set(v___x_2771_, 3, v_l_2620_);
lean_ctor_set(v___x_2771_, 2, v_v_2619_);
lean_ctor_set(v___x_2771_, 1, v_k_2618_);
lean_ctor_set(v___x_2771_, 0, v___x_2826_);
v___x_2828_ = v___x_2771_;
goto v_reusejp_2827_;
}
else
{
lean_object* v_reuseFailAlloc_2832_; 
v_reuseFailAlloc_2832_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2832_, 0, v___x_2826_);
lean_ctor_set(v_reuseFailAlloc_2832_, 1, v_k_2618_);
lean_ctor_set(v_reuseFailAlloc_2832_, 2, v_v_2619_);
lean_ctor_set(v_reuseFailAlloc_2832_, 3, v_l_2620_);
lean_ctor_set(v_reuseFailAlloc_2832_, 4, v_l_2793_);
v___x_2828_ = v_reuseFailAlloc_2832_;
goto v_reusejp_2827_;
}
v_reusejp_2827_:
{
lean_object* v___x_2829_; 
v___x_2829_ = lean_nat_add(v___x_2627_, v_size_2777_);
if (lean_obj_tag(v_r_2794_) == 0)
{
lean_object* v_size_2830_; 
v_size_2830_ = lean_ctor_get(v_r_2794_, 0);
lean_inc(v_size_2830_);
v___y_2804_ = v___x_2829_;
v___y_2805_ = v___x_2828_;
v___y_2806_ = v_size_2830_;
goto v___jp_2803_;
}
else
{
lean_object* v___x_2831_; 
v___x_2831_ = lean_unsigned_to_nat(0u);
v___y_2804_ = v___x_2829_;
v___y_2805_ = v___x_2828_;
v___y_2806_ = v___x_2831_;
goto v___jp_2803_;
}
}
}
}
}
else
{
lean_object* v___x_2841_; lean_object* v___x_2842_; lean_object* v___x_2843_; lean_object* v___x_2844_; lean_object* v___x_2846_; 
v___x_2841_ = lean_nat_add(v___x_2627_, v_size_2617_);
lean_dec(v_size_2617_);
v___x_2842_ = lean_nat_add(v___x_2841_, v_size_2777_);
lean_dec(v___x_2841_);
v___x_2843_ = lean_nat_add(v___x_2627_, v_size_2777_);
v___x_2844_ = lean_nat_add(v___x_2843_, v_size_2790_);
lean_dec(v___x_2843_);
if (v_isShared_2772_ == 0)
{
lean_ctor_set(v___x_2771_, 4, v_tree_2774_);
lean_ctor_set(v___x_2771_, 3, v_r_2621_);
lean_ctor_set(v___x_2771_, 2, v_v_2776_);
lean_ctor_set(v___x_2771_, 1, v_k_2775_);
lean_ctor_set(v___x_2771_, 0, v___x_2844_);
v___x_2846_ = v___x_2771_;
goto v_reusejp_2845_;
}
else
{
lean_object* v_reuseFailAlloc_2850_; 
v_reuseFailAlloc_2850_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2850_, 0, v___x_2844_);
lean_ctor_set(v_reuseFailAlloc_2850_, 1, v_k_2775_);
lean_ctor_set(v_reuseFailAlloc_2850_, 2, v_v_2776_);
lean_ctor_set(v_reuseFailAlloc_2850_, 3, v_r_2621_);
lean_ctor_set(v_reuseFailAlloc_2850_, 4, v_tree_2774_);
v___x_2846_ = v_reuseFailAlloc_2850_;
goto v_reusejp_2845_;
}
v_reusejp_2845_:
{
lean_object* v___x_2848_; 
if (v_isShared_2788_ == 0)
{
lean_ctor_set(v___x_2787_, 4, v___x_2846_);
lean_ctor_set(v___x_2787_, 0, v___x_2842_);
v___x_2848_ = v___x_2787_;
goto v_reusejp_2847_;
}
else
{
lean_object* v_reuseFailAlloc_2849_; 
v_reuseFailAlloc_2849_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2849_, 0, v___x_2842_);
lean_ctor_set(v_reuseFailAlloc_2849_, 1, v_k_2618_);
lean_ctor_set(v_reuseFailAlloc_2849_, 2, v_v_2619_);
lean_ctor_set(v_reuseFailAlloc_2849_, 3, v_l_2620_);
lean_ctor_set(v_reuseFailAlloc_2849_, 4, v___x_2846_);
v___x_2848_ = v_reuseFailAlloc_2849_;
goto v_reusejp_2847_;
}
v_reusejp_2847_:
{
return v___x_2848_;
}
}
}
}
}
}
else
{
if (lean_obj_tag(v_l_2620_) == 0)
{
lean_object* v___x_2858_; uint8_t v_isShared_2859_; uint8_t v_isSharedCheck_2880_; 
lean_inc_ref(v_l_2620_);
lean_inc(v_v_2619_);
lean_inc(v_k_2618_);
lean_inc(v_size_2617_);
v_isSharedCheck_2880_ = !lean_is_exclusive(v_l_2437_);
if (v_isSharedCheck_2880_ == 0)
{
lean_object* v_unused_2881_; lean_object* v_unused_2882_; lean_object* v_unused_2883_; lean_object* v_unused_2884_; lean_object* v_unused_2885_; 
v_unused_2881_ = lean_ctor_get(v_l_2437_, 4);
lean_dec(v_unused_2881_);
v_unused_2882_ = lean_ctor_get(v_l_2437_, 3);
lean_dec(v_unused_2882_);
v_unused_2883_ = lean_ctor_get(v_l_2437_, 2);
lean_dec(v_unused_2883_);
v_unused_2884_ = lean_ctor_get(v_l_2437_, 1);
lean_dec(v_unused_2884_);
v_unused_2885_ = lean_ctor_get(v_l_2437_, 0);
lean_dec(v_unused_2885_);
v___x_2858_ = v_l_2437_;
v_isShared_2859_ = v_isSharedCheck_2880_;
goto v_resetjp_2857_;
}
else
{
lean_dec(v_l_2437_);
v___x_2858_ = lean_box(0);
v_isShared_2859_ = v_isSharedCheck_2880_;
goto v_resetjp_2857_;
}
v_resetjp_2857_:
{
if (lean_obj_tag(v_r_2621_) == 0)
{
lean_object* v_k_2860_; lean_object* v_v_2861_; lean_object* v_size_2862_; lean_object* v___x_2863_; lean_object* v___x_2864_; lean_object* v___x_2866_; 
v_k_2860_ = lean_ctor_get(v___x_2773_, 0);
lean_inc(v_k_2860_);
v_v_2861_ = lean_ctor_get(v___x_2773_, 1);
lean_inc(v_v_2861_);
lean_dec_ref(v___x_2773_);
v_size_2862_ = lean_ctor_get(v_r_2621_, 0);
v___x_2863_ = lean_nat_add(v___x_2627_, v_size_2617_);
lean_dec(v_size_2617_);
v___x_2864_ = lean_nat_add(v___x_2627_, v_size_2862_);
if (v_isShared_2772_ == 0)
{
lean_ctor_set(v___x_2771_, 4, v_tree_2774_);
lean_ctor_set(v___x_2771_, 3, v_r_2621_);
lean_ctor_set(v___x_2771_, 2, v_v_2861_);
lean_ctor_set(v___x_2771_, 1, v_k_2860_);
lean_ctor_set(v___x_2771_, 0, v___x_2864_);
v___x_2866_ = v___x_2771_;
goto v_reusejp_2865_;
}
else
{
lean_object* v_reuseFailAlloc_2870_; 
v_reuseFailAlloc_2870_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2870_, 0, v___x_2864_);
lean_ctor_set(v_reuseFailAlloc_2870_, 1, v_k_2860_);
lean_ctor_set(v_reuseFailAlloc_2870_, 2, v_v_2861_);
lean_ctor_set(v_reuseFailAlloc_2870_, 3, v_r_2621_);
lean_ctor_set(v_reuseFailAlloc_2870_, 4, v_tree_2774_);
v___x_2866_ = v_reuseFailAlloc_2870_;
goto v_reusejp_2865_;
}
v_reusejp_2865_:
{
lean_object* v___x_2868_; 
if (v_isShared_2859_ == 0)
{
lean_ctor_set(v___x_2858_, 4, v___x_2866_);
lean_ctor_set(v___x_2858_, 0, v___x_2863_);
v___x_2868_ = v___x_2858_;
goto v_reusejp_2867_;
}
else
{
lean_object* v_reuseFailAlloc_2869_; 
v_reuseFailAlloc_2869_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2869_, 0, v___x_2863_);
lean_ctor_set(v_reuseFailAlloc_2869_, 1, v_k_2618_);
lean_ctor_set(v_reuseFailAlloc_2869_, 2, v_v_2619_);
lean_ctor_set(v_reuseFailAlloc_2869_, 3, v_l_2620_);
lean_ctor_set(v_reuseFailAlloc_2869_, 4, v___x_2866_);
v___x_2868_ = v_reuseFailAlloc_2869_;
goto v_reusejp_2867_;
}
v_reusejp_2867_:
{
return v___x_2868_;
}
}
}
else
{
lean_object* v_k_2871_; lean_object* v_v_2872_; lean_object* v___x_2873_; lean_object* v___x_2875_; 
lean_dec(v_size_2617_);
v_k_2871_ = lean_ctor_get(v___x_2773_, 0);
lean_inc(v_k_2871_);
v_v_2872_ = lean_ctor_get(v___x_2773_, 1);
lean_inc(v_v_2872_);
lean_dec_ref(v___x_2773_);
v___x_2873_ = lean_unsigned_to_nat(3u);
if (v_isShared_2772_ == 0)
{
lean_ctor_set(v___x_2771_, 4, v_r_2621_);
lean_ctor_set(v___x_2771_, 3, v_r_2621_);
lean_ctor_set(v___x_2771_, 2, v_v_2872_);
lean_ctor_set(v___x_2771_, 1, v_k_2871_);
lean_ctor_set(v___x_2771_, 0, v___x_2627_);
v___x_2875_ = v___x_2771_;
goto v_reusejp_2874_;
}
else
{
lean_object* v_reuseFailAlloc_2879_; 
v_reuseFailAlloc_2879_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2879_, 0, v___x_2627_);
lean_ctor_set(v_reuseFailAlloc_2879_, 1, v_k_2871_);
lean_ctor_set(v_reuseFailAlloc_2879_, 2, v_v_2872_);
lean_ctor_set(v_reuseFailAlloc_2879_, 3, v_r_2621_);
lean_ctor_set(v_reuseFailAlloc_2879_, 4, v_r_2621_);
v___x_2875_ = v_reuseFailAlloc_2879_;
goto v_reusejp_2874_;
}
v_reusejp_2874_:
{
lean_object* v___x_2877_; 
if (v_isShared_2859_ == 0)
{
lean_ctor_set(v___x_2858_, 4, v___x_2875_);
lean_ctor_set(v___x_2858_, 0, v___x_2873_);
v___x_2877_ = v___x_2858_;
goto v_reusejp_2876_;
}
else
{
lean_object* v_reuseFailAlloc_2878_; 
v_reuseFailAlloc_2878_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2878_, 0, v___x_2873_);
lean_ctor_set(v_reuseFailAlloc_2878_, 1, v_k_2618_);
lean_ctor_set(v_reuseFailAlloc_2878_, 2, v_v_2619_);
lean_ctor_set(v_reuseFailAlloc_2878_, 3, v_l_2620_);
lean_ctor_set(v_reuseFailAlloc_2878_, 4, v___x_2875_);
v___x_2877_ = v_reuseFailAlloc_2878_;
goto v_reusejp_2876_;
}
v_reusejp_2876_:
{
return v___x_2877_;
}
}
}
}
}
else
{
if (lean_obj_tag(v_r_2621_) == 0)
{
lean_object* v___x_2887_; uint8_t v_isShared_2888_; uint8_t v_isSharedCheck_2910_; 
lean_inc(v_l_2620_);
lean_inc(v_v_2619_);
lean_inc(v_k_2618_);
v_isSharedCheck_2910_ = !lean_is_exclusive(v_l_2437_);
if (v_isSharedCheck_2910_ == 0)
{
lean_object* v_unused_2911_; lean_object* v_unused_2912_; lean_object* v_unused_2913_; lean_object* v_unused_2914_; lean_object* v_unused_2915_; 
v_unused_2911_ = lean_ctor_get(v_l_2437_, 4);
lean_dec(v_unused_2911_);
v_unused_2912_ = lean_ctor_get(v_l_2437_, 3);
lean_dec(v_unused_2912_);
v_unused_2913_ = lean_ctor_get(v_l_2437_, 2);
lean_dec(v_unused_2913_);
v_unused_2914_ = lean_ctor_get(v_l_2437_, 1);
lean_dec(v_unused_2914_);
v_unused_2915_ = lean_ctor_get(v_l_2437_, 0);
lean_dec(v_unused_2915_);
v___x_2887_ = v_l_2437_;
v_isShared_2888_ = v_isSharedCheck_2910_;
goto v_resetjp_2886_;
}
else
{
lean_dec(v_l_2437_);
v___x_2887_ = lean_box(0);
v_isShared_2888_ = v_isSharedCheck_2910_;
goto v_resetjp_2886_;
}
v_resetjp_2886_:
{
lean_object* v_k_2889_; lean_object* v_v_2890_; lean_object* v_k_2891_; lean_object* v_v_2892_; lean_object* v___x_2894_; uint8_t v_isShared_2895_; uint8_t v_isSharedCheck_2906_; 
v_k_2889_ = lean_ctor_get(v___x_2773_, 0);
lean_inc(v_k_2889_);
v_v_2890_ = lean_ctor_get(v___x_2773_, 1);
lean_inc(v_v_2890_);
lean_dec_ref(v___x_2773_);
v_k_2891_ = lean_ctor_get(v_r_2621_, 1);
v_v_2892_ = lean_ctor_get(v_r_2621_, 2);
v_isSharedCheck_2906_ = !lean_is_exclusive(v_r_2621_);
if (v_isSharedCheck_2906_ == 0)
{
lean_object* v_unused_2907_; lean_object* v_unused_2908_; lean_object* v_unused_2909_; 
v_unused_2907_ = lean_ctor_get(v_r_2621_, 4);
lean_dec(v_unused_2907_);
v_unused_2908_ = lean_ctor_get(v_r_2621_, 3);
lean_dec(v_unused_2908_);
v_unused_2909_ = lean_ctor_get(v_r_2621_, 0);
lean_dec(v_unused_2909_);
v___x_2894_ = v_r_2621_;
v_isShared_2895_ = v_isSharedCheck_2906_;
goto v_resetjp_2893_;
}
else
{
lean_inc(v_v_2892_);
lean_inc(v_k_2891_);
lean_dec(v_r_2621_);
v___x_2894_ = lean_box(0);
v_isShared_2895_ = v_isSharedCheck_2906_;
goto v_resetjp_2893_;
}
v_resetjp_2893_:
{
lean_object* v___x_2896_; lean_object* v___x_2898_; 
v___x_2896_ = lean_unsigned_to_nat(3u);
if (v_isShared_2895_ == 0)
{
lean_ctor_set(v___x_2894_, 4, v_l_2620_);
lean_ctor_set(v___x_2894_, 3, v_l_2620_);
lean_ctor_set(v___x_2894_, 2, v_v_2619_);
lean_ctor_set(v___x_2894_, 1, v_k_2618_);
lean_ctor_set(v___x_2894_, 0, v___x_2627_);
v___x_2898_ = v___x_2894_;
goto v_reusejp_2897_;
}
else
{
lean_object* v_reuseFailAlloc_2905_; 
v_reuseFailAlloc_2905_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2905_, 0, v___x_2627_);
lean_ctor_set(v_reuseFailAlloc_2905_, 1, v_k_2618_);
lean_ctor_set(v_reuseFailAlloc_2905_, 2, v_v_2619_);
lean_ctor_set(v_reuseFailAlloc_2905_, 3, v_l_2620_);
lean_ctor_set(v_reuseFailAlloc_2905_, 4, v_l_2620_);
v___x_2898_ = v_reuseFailAlloc_2905_;
goto v_reusejp_2897_;
}
v_reusejp_2897_:
{
lean_object* v___x_2900_; 
if (v_isShared_2772_ == 0)
{
lean_ctor_set(v___x_2771_, 4, v_l_2620_);
lean_ctor_set(v___x_2771_, 3, v_l_2620_);
lean_ctor_set(v___x_2771_, 2, v_v_2890_);
lean_ctor_set(v___x_2771_, 1, v_k_2889_);
lean_ctor_set(v___x_2771_, 0, v___x_2627_);
v___x_2900_ = v___x_2771_;
goto v_reusejp_2899_;
}
else
{
lean_object* v_reuseFailAlloc_2904_; 
v_reuseFailAlloc_2904_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2904_, 0, v___x_2627_);
lean_ctor_set(v_reuseFailAlloc_2904_, 1, v_k_2889_);
lean_ctor_set(v_reuseFailAlloc_2904_, 2, v_v_2890_);
lean_ctor_set(v_reuseFailAlloc_2904_, 3, v_l_2620_);
lean_ctor_set(v_reuseFailAlloc_2904_, 4, v_l_2620_);
v___x_2900_ = v_reuseFailAlloc_2904_;
goto v_reusejp_2899_;
}
v_reusejp_2899_:
{
lean_object* v___x_2902_; 
if (v_isShared_2888_ == 0)
{
lean_ctor_set(v___x_2887_, 4, v___x_2900_);
lean_ctor_set(v___x_2887_, 3, v___x_2898_);
lean_ctor_set(v___x_2887_, 2, v_v_2892_);
lean_ctor_set(v___x_2887_, 1, v_k_2891_);
lean_ctor_set(v___x_2887_, 0, v___x_2896_);
v___x_2902_ = v___x_2887_;
goto v_reusejp_2901_;
}
else
{
lean_object* v_reuseFailAlloc_2903_; 
v_reuseFailAlloc_2903_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2903_, 0, v___x_2896_);
lean_ctor_set(v_reuseFailAlloc_2903_, 1, v_k_2891_);
lean_ctor_set(v_reuseFailAlloc_2903_, 2, v_v_2892_);
lean_ctor_set(v_reuseFailAlloc_2903_, 3, v___x_2898_);
lean_ctor_set(v_reuseFailAlloc_2903_, 4, v___x_2900_);
v___x_2902_ = v_reuseFailAlloc_2903_;
goto v_reusejp_2901_;
}
v_reusejp_2901_:
{
return v___x_2902_;
}
}
}
}
}
}
else
{
lean_object* v_k_2916_; lean_object* v_v_2917_; lean_object* v___x_2918_; lean_object* v___x_2920_; 
v_k_2916_ = lean_ctor_get(v___x_2773_, 0);
lean_inc(v_k_2916_);
v_v_2917_ = lean_ctor_get(v___x_2773_, 1);
lean_inc(v_v_2917_);
lean_dec_ref(v___x_2773_);
v___x_2918_ = lean_unsigned_to_nat(2u);
if (v_isShared_2772_ == 0)
{
lean_ctor_set(v___x_2771_, 4, v_r_2621_);
lean_ctor_set(v___x_2771_, 3, v_l_2437_);
lean_ctor_set(v___x_2771_, 2, v_v_2917_);
lean_ctor_set(v___x_2771_, 1, v_k_2916_);
lean_ctor_set(v___x_2771_, 0, v___x_2918_);
v___x_2920_ = v___x_2771_;
goto v_reusejp_2919_;
}
else
{
lean_object* v_reuseFailAlloc_2921_; 
v_reuseFailAlloc_2921_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2921_, 0, v___x_2918_);
lean_ctor_set(v_reuseFailAlloc_2921_, 1, v_k_2916_);
lean_ctor_set(v_reuseFailAlloc_2921_, 2, v_v_2917_);
lean_ctor_set(v_reuseFailAlloc_2921_, 3, v_l_2437_);
lean_ctor_set(v_reuseFailAlloc_2921_, 4, v_r_2621_);
v___x_2920_ = v_reuseFailAlloc_2921_;
goto v_reusejp_2919_;
}
v_reusejp_2919_:
{
return v___x_2920_;
}
}
}
}
}
}
}
else
{
return v_l_2437_;
}
}
else
{
return v_r_2438_;
}
}
default: 
{
lean_object* v_impl_2928_; lean_object* v___x_2929_; 
v_impl_2928_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1___redArg(v_k_2433_, v_r_2438_);
v___x_2929_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_impl_2928_) == 0)
{
if (lean_obj_tag(v_l_2437_) == 0)
{
lean_object* v_size_2930_; lean_object* v_size_2931_; lean_object* v_k_2932_; lean_object* v_v_2933_; lean_object* v_l_2934_; lean_object* v_r_2935_; lean_object* v___x_2936_; lean_object* v___x_2937_; uint8_t v___x_2938_; 
v_size_2930_ = lean_ctor_get(v_impl_2928_, 0);
v_size_2931_ = lean_ctor_get(v_l_2437_, 0);
v_k_2932_ = lean_ctor_get(v_l_2437_, 1);
v_v_2933_ = lean_ctor_get(v_l_2437_, 2);
v_l_2934_ = lean_ctor_get(v_l_2437_, 3);
v_r_2935_ = lean_ctor_get(v_l_2437_, 4);
lean_inc(v_r_2935_);
v___x_2936_ = lean_unsigned_to_nat(3u);
v___x_2937_ = lean_nat_mul(v___x_2936_, v_size_2930_);
v___x_2938_ = lean_nat_dec_lt(v___x_2937_, v_size_2931_);
lean_dec(v___x_2937_);
if (v___x_2938_ == 0)
{
lean_object* v___x_2939_; lean_object* v___x_2940_; lean_object* v___x_2942_; 
lean_dec(v_r_2935_);
v___x_2939_ = lean_nat_add(v___x_2929_, v_size_2931_);
v___x_2940_ = lean_nat_add(v___x_2939_, v_size_2930_);
lean_dec(v___x_2939_);
if (v_isShared_2441_ == 0)
{
lean_ctor_set(v___x_2440_, 4, v_impl_2928_);
lean_ctor_set(v___x_2440_, 0, v___x_2940_);
v___x_2942_ = v___x_2440_;
goto v_reusejp_2941_;
}
else
{
lean_object* v_reuseFailAlloc_2943_; 
v_reuseFailAlloc_2943_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2943_, 0, v___x_2940_);
lean_ctor_set(v_reuseFailAlloc_2943_, 1, v_k_2435_);
lean_ctor_set(v_reuseFailAlloc_2943_, 2, v_v_2436_);
lean_ctor_set(v_reuseFailAlloc_2943_, 3, v_l_2437_);
lean_ctor_set(v_reuseFailAlloc_2943_, 4, v_impl_2928_);
v___x_2942_ = v_reuseFailAlloc_2943_;
goto v_reusejp_2941_;
}
v_reusejp_2941_:
{
return v___x_2942_;
}
}
else
{
lean_object* v___x_2945_; uint8_t v_isShared_2946_; uint8_t v_isSharedCheck_3009_; 
lean_inc(v_l_2934_);
lean_inc(v_v_2933_);
lean_inc(v_k_2932_);
lean_inc(v_size_2931_);
v_isSharedCheck_3009_ = !lean_is_exclusive(v_l_2437_);
if (v_isSharedCheck_3009_ == 0)
{
lean_object* v_unused_3010_; lean_object* v_unused_3011_; lean_object* v_unused_3012_; lean_object* v_unused_3013_; lean_object* v_unused_3014_; 
v_unused_3010_ = lean_ctor_get(v_l_2437_, 4);
lean_dec(v_unused_3010_);
v_unused_3011_ = lean_ctor_get(v_l_2437_, 3);
lean_dec(v_unused_3011_);
v_unused_3012_ = lean_ctor_get(v_l_2437_, 2);
lean_dec(v_unused_3012_);
v_unused_3013_ = lean_ctor_get(v_l_2437_, 1);
lean_dec(v_unused_3013_);
v_unused_3014_ = lean_ctor_get(v_l_2437_, 0);
lean_dec(v_unused_3014_);
v___x_2945_ = v_l_2437_;
v_isShared_2946_ = v_isSharedCheck_3009_;
goto v_resetjp_2944_;
}
else
{
lean_dec(v_l_2437_);
v___x_2945_ = lean_box(0);
v_isShared_2946_ = v_isSharedCheck_3009_;
goto v_resetjp_2944_;
}
v_resetjp_2944_:
{
lean_object* v_size_2947_; lean_object* v_size_2948_; lean_object* v_k_2949_; lean_object* v_v_2950_; lean_object* v_l_2951_; lean_object* v_r_2952_; lean_object* v___x_2953_; lean_object* v___x_2954_; uint8_t v___x_2955_; 
v_size_2947_ = lean_ctor_get(v_l_2934_, 0);
v_size_2948_ = lean_ctor_get(v_r_2935_, 0);
v_k_2949_ = lean_ctor_get(v_r_2935_, 1);
v_v_2950_ = lean_ctor_get(v_r_2935_, 2);
v_l_2951_ = lean_ctor_get(v_r_2935_, 3);
v_r_2952_ = lean_ctor_get(v_r_2935_, 4);
v___x_2953_ = lean_unsigned_to_nat(2u);
v___x_2954_ = lean_nat_mul(v___x_2953_, v_size_2947_);
v___x_2955_ = lean_nat_dec_lt(v_size_2948_, v___x_2954_);
lean_dec(v___x_2954_);
if (v___x_2955_ == 0)
{
lean_object* v___x_2957_; uint8_t v_isShared_2958_; uint8_t v_isSharedCheck_2984_; 
lean_inc(v_r_2952_);
lean_inc(v_l_2951_);
lean_inc(v_v_2950_);
lean_inc(v_k_2949_);
v_isSharedCheck_2984_ = !lean_is_exclusive(v_r_2935_);
if (v_isSharedCheck_2984_ == 0)
{
lean_object* v_unused_2985_; lean_object* v_unused_2986_; lean_object* v_unused_2987_; lean_object* v_unused_2988_; lean_object* v_unused_2989_; 
v_unused_2985_ = lean_ctor_get(v_r_2935_, 4);
lean_dec(v_unused_2985_);
v_unused_2986_ = lean_ctor_get(v_r_2935_, 3);
lean_dec(v_unused_2986_);
v_unused_2987_ = lean_ctor_get(v_r_2935_, 2);
lean_dec(v_unused_2987_);
v_unused_2988_ = lean_ctor_get(v_r_2935_, 1);
lean_dec(v_unused_2988_);
v_unused_2989_ = lean_ctor_get(v_r_2935_, 0);
lean_dec(v_unused_2989_);
v___x_2957_ = v_r_2935_;
v_isShared_2958_ = v_isSharedCheck_2984_;
goto v_resetjp_2956_;
}
else
{
lean_dec(v_r_2935_);
v___x_2957_ = lean_box(0);
v_isShared_2958_ = v_isSharedCheck_2984_;
goto v_resetjp_2956_;
}
v_resetjp_2956_:
{
lean_object* v___x_2959_; lean_object* v___x_2960_; lean_object* v___y_2962_; lean_object* v___y_2963_; lean_object* v___y_2964_; lean_object* v___x_2972_; lean_object* v___y_2974_; 
v___x_2959_ = lean_nat_add(v___x_2929_, v_size_2931_);
lean_dec(v_size_2931_);
v___x_2960_ = lean_nat_add(v___x_2959_, v_size_2930_);
lean_dec(v___x_2959_);
v___x_2972_ = lean_nat_add(v___x_2929_, v_size_2947_);
if (lean_obj_tag(v_l_2951_) == 0)
{
lean_object* v_size_2982_; 
v_size_2982_ = lean_ctor_get(v_l_2951_, 0);
lean_inc(v_size_2982_);
v___y_2974_ = v_size_2982_;
goto v___jp_2973_;
}
else
{
lean_object* v___x_2983_; 
v___x_2983_ = lean_unsigned_to_nat(0u);
v___y_2974_ = v___x_2983_;
goto v___jp_2973_;
}
v___jp_2961_:
{
lean_object* v___x_2965_; lean_object* v___x_2967_; 
v___x_2965_ = lean_nat_add(v___y_2962_, v___y_2964_);
lean_dec(v___y_2964_);
lean_dec(v___y_2962_);
if (v_isShared_2958_ == 0)
{
lean_ctor_set(v___x_2957_, 4, v_impl_2928_);
lean_ctor_set(v___x_2957_, 3, v_r_2952_);
lean_ctor_set(v___x_2957_, 2, v_v_2436_);
lean_ctor_set(v___x_2957_, 1, v_k_2435_);
lean_ctor_set(v___x_2957_, 0, v___x_2965_);
v___x_2967_ = v___x_2957_;
goto v_reusejp_2966_;
}
else
{
lean_object* v_reuseFailAlloc_2971_; 
v_reuseFailAlloc_2971_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2971_, 0, v___x_2965_);
lean_ctor_set(v_reuseFailAlloc_2971_, 1, v_k_2435_);
lean_ctor_set(v_reuseFailAlloc_2971_, 2, v_v_2436_);
lean_ctor_set(v_reuseFailAlloc_2971_, 3, v_r_2952_);
lean_ctor_set(v_reuseFailAlloc_2971_, 4, v_impl_2928_);
v___x_2967_ = v_reuseFailAlloc_2971_;
goto v_reusejp_2966_;
}
v_reusejp_2966_:
{
lean_object* v___x_2969_; 
if (v_isShared_2946_ == 0)
{
lean_ctor_set(v___x_2945_, 4, v___x_2967_);
lean_ctor_set(v___x_2945_, 3, v___y_2963_);
lean_ctor_set(v___x_2945_, 2, v_v_2950_);
lean_ctor_set(v___x_2945_, 1, v_k_2949_);
lean_ctor_set(v___x_2945_, 0, v___x_2960_);
v___x_2969_ = v___x_2945_;
goto v_reusejp_2968_;
}
else
{
lean_object* v_reuseFailAlloc_2970_; 
v_reuseFailAlloc_2970_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2970_, 0, v___x_2960_);
lean_ctor_set(v_reuseFailAlloc_2970_, 1, v_k_2949_);
lean_ctor_set(v_reuseFailAlloc_2970_, 2, v_v_2950_);
lean_ctor_set(v_reuseFailAlloc_2970_, 3, v___y_2963_);
lean_ctor_set(v_reuseFailAlloc_2970_, 4, v___x_2967_);
v___x_2969_ = v_reuseFailAlloc_2970_;
goto v_reusejp_2968_;
}
v_reusejp_2968_:
{
return v___x_2969_;
}
}
}
v___jp_2973_:
{
lean_object* v___x_2975_; lean_object* v___x_2977_; 
v___x_2975_ = lean_nat_add(v___x_2972_, v___y_2974_);
lean_dec(v___y_2974_);
lean_dec(v___x_2972_);
if (v_isShared_2441_ == 0)
{
lean_ctor_set(v___x_2440_, 4, v_l_2951_);
lean_ctor_set(v___x_2440_, 3, v_l_2934_);
lean_ctor_set(v___x_2440_, 2, v_v_2933_);
lean_ctor_set(v___x_2440_, 1, v_k_2932_);
lean_ctor_set(v___x_2440_, 0, v___x_2975_);
v___x_2977_ = v___x_2440_;
goto v_reusejp_2976_;
}
else
{
lean_object* v_reuseFailAlloc_2981_; 
v_reuseFailAlloc_2981_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2981_, 0, v___x_2975_);
lean_ctor_set(v_reuseFailAlloc_2981_, 1, v_k_2932_);
lean_ctor_set(v_reuseFailAlloc_2981_, 2, v_v_2933_);
lean_ctor_set(v_reuseFailAlloc_2981_, 3, v_l_2934_);
lean_ctor_set(v_reuseFailAlloc_2981_, 4, v_l_2951_);
v___x_2977_ = v_reuseFailAlloc_2981_;
goto v_reusejp_2976_;
}
v_reusejp_2976_:
{
lean_object* v___x_2978_; 
v___x_2978_ = lean_nat_add(v___x_2929_, v_size_2930_);
if (lean_obj_tag(v_r_2952_) == 0)
{
lean_object* v_size_2979_; 
v_size_2979_ = lean_ctor_get(v_r_2952_, 0);
lean_inc(v_size_2979_);
v___y_2962_ = v___x_2978_;
v___y_2963_ = v___x_2977_;
v___y_2964_ = v_size_2979_;
goto v___jp_2961_;
}
else
{
lean_object* v___x_2980_; 
v___x_2980_ = lean_unsigned_to_nat(0u);
v___y_2962_ = v___x_2978_;
v___y_2963_ = v___x_2977_;
v___y_2964_ = v___x_2980_;
goto v___jp_2961_;
}
}
}
}
}
else
{
lean_object* v___x_2990_; lean_object* v___x_2991_; lean_object* v___x_2992_; lean_object* v___x_2993_; lean_object* v___x_2995_; 
lean_del_object(v___x_2440_);
v___x_2990_ = lean_nat_add(v___x_2929_, v_size_2931_);
lean_dec(v_size_2931_);
v___x_2991_ = lean_nat_add(v___x_2990_, v_size_2930_);
lean_dec(v___x_2990_);
v___x_2992_ = lean_nat_add(v___x_2929_, v_size_2930_);
v___x_2993_ = lean_nat_add(v___x_2992_, v_size_2948_);
lean_dec(v___x_2992_);
lean_inc_ref(v_impl_2928_);
if (v_isShared_2946_ == 0)
{
lean_ctor_set(v___x_2945_, 4, v_impl_2928_);
lean_ctor_set(v___x_2945_, 3, v_r_2935_);
lean_ctor_set(v___x_2945_, 2, v_v_2436_);
lean_ctor_set(v___x_2945_, 1, v_k_2435_);
lean_ctor_set(v___x_2945_, 0, v___x_2993_);
v___x_2995_ = v___x_2945_;
goto v_reusejp_2994_;
}
else
{
lean_object* v_reuseFailAlloc_3008_; 
v_reuseFailAlloc_3008_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3008_, 0, v___x_2993_);
lean_ctor_set(v_reuseFailAlloc_3008_, 1, v_k_2435_);
lean_ctor_set(v_reuseFailAlloc_3008_, 2, v_v_2436_);
lean_ctor_set(v_reuseFailAlloc_3008_, 3, v_r_2935_);
lean_ctor_set(v_reuseFailAlloc_3008_, 4, v_impl_2928_);
v___x_2995_ = v_reuseFailAlloc_3008_;
goto v_reusejp_2994_;
}
v_reusejp_2994_:
{
lean_object* v___x_2997_; uint8_t v_isShared_2998_; uint8_t v_isSharedCheck_3002_; 
v_isSharedCheck_3002_ = !lean_is_exclusive(v_impl_2928_);
if (v_isSharedCheck_3002_ == 0)
{
lean_object* v_unused_3003_; lean_object* v_unused_3004_; lean_object* v_unused_3005_; lean_object* v_unused_3006_; lean_object* v_unused_3007_; 
v_unused_3003_ = lean_ctor_get(v_impl_2928_, 4);
lean_dec(v_unused_3003_);
v_unused_3004_ = lean_ctor_get(v_impl_2928_, 3);
lean_dec(v_unused_3004_);
v_unused_3005_ = lean_ctor_get(v_impl_2928_, 2);
lean_dec(v_unused_3005_);
v_unused_3006_ = lean_ctor_get(v_impl_2928_, 1);
lean_dec(v_unused_3006_);
v_unused_3007_ = lean_ctor_get(v_impl_2928_, 0);
lean_dec(v_unused_3007_);
v___x_2997_ = v_impl_2928_;
v_isShared_2998_ = v_isSharedCheck_3002_;
goto v_resetjp_2996_;
}
else
{
lean_dec(v_impl_2928_);
v___x_2997_ = lean_box(0);
v_isShared_2998_ = v_isSharedCheck_3002_;
goto v_resetjp_2996_;
}
v_resetjp_2996_:
{
lean_object* v___x_3000_; 
if (v_isShared_2998_ == 0)
{
lean_ctor_set(v___x_2997_, 4, v___x_2995_);
lean_ctor_set(v___x_2997_, 3, v_l_2934_);
lean_ctor_set(v___x_2997_, 2, v_v_2933_);
lean_ctor_set(v___x_2997_, 1, v_k_2932_);
lean_ctor_set(v___x_2997_, 0, v___x_2991_);
v___x_3000_ = v___x_2997_;
goto v_reusejp_2999_;
}
else
{
lean_object* v_reuseFailAlloc_3001_; 
v_reuseFailAlloc_3001_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3001_, 0, v___x_2991_);
lean_ctor_set(v_reuseFailAlloc_3001_, 1, v_k_2932_);
lean_ctor_set(v_reuseFailAlloc_3001_, 2, v_v_2933_);
lean_ctor_set(v_reuseFailAlloc_3001_, 3, v_l_2934_);
lean_ctor_set(v_reuseFailAlloc_3001_, 4, v___x_2995_);
v___x_3000_ = v_reuseFailAlloc_3001_;
goto v_reusejp_2999_;
}
v_reusejp_2999_:
{
return v___x_3000_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_3015_; lean_object* v___x_3016_; lean_object* v___x_3018_; 
v_size_3015_ = lean_ctor_get(v_impl_2928_, 0);
v___x_3016_ = lean_nat_add(v___x_2929_, v_size_3015_);
if (v_isShared_2441_ == 0)
{
lean_ctor_set(v___x_2440_, 4, v_impl_2928_);
lean_ctor_set(v___x_2440_, 0, v___x_3016_);
v___x_3018_ = v___x_2440_;
goto v_reusejp_3017_;
}
else
{
lean_object* v_reuseFailAlloc_3019_; 
v_reuseFailAlloc_3019_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3019_, 0, v___x_3016_);
lean_ctor_set(v_reuseFailAlloc_3019_, 1, v_k_2435_);
lean_ctor_set(v_reuseFailAlloc_3019_, 2, v_v_2436_);
lean_ctor_set(v_reuseFailAlloc_3019_, 3, v_l_2437_);
lean_ctor_set(v_reuseFailAlloc_3019_, 4, v_impl_2928_);
v___x_3018_ = v_reuseFailAlloc_3019_;
goto v_reusejp_3017_;
}
v_reusejp_3017_:
{
return v___x_3018_;
}
}
}
else
{
if (lean_obj_tag(v_l_2437_) == 0)
{
lean_object* v_l_3020_; 
v_l_3020_ = lean_ctor_get(v_l_2437_, 3);
if (lean_obj_tag(v_l_3020_) == 0)
{
lean_object* v_r_3021_; 
lean_inc_ref(v_l_3020_);
v_r_3021_ = lean_ctor_get(v_l_2437_, 4);
lean_inc(v_r_3021_);
if (lean_obj_tag(v_r_3021_) == 0)
{
lean_object* v_size_3022_; lean_object* v_k_3023_; lean_object* v_v_3024_; lean_object* v___x_3026_; uint8_t v_isShared_3027_; uint8_t v_isSharedCheck_3037_; 
v_size_3022_ = lean_ctor_get(v_l_2437_, 0);
v_k_3023_ = lean_ctor_get(v_l_2437_, 1);
v_v_3024_ = lean_ctor_get(v_l_2437_, 2);
v_isSharedCheck_3037_ = !lean_is_exclusive(v_l_2437_);
if (v_isSharedCheck_3037_ == 0)
{
lean_object* v_unused_3038_; lean_object* v_unused_3039_; 
v_unused_3038_ = lean_ctor_get(v_l_2437_, 4);
lean_dec(v_unused_3038_);
v_unused_3039_ = lean_ctor_get(v_l_2437_, 3);
lean_dec(v_unused_3039_);
v___x_3026_ = v_l_2437_;
v_isShared_3027_ = v_isSharedCheck_3037_;
goto v_resetjp_3025_;
}
else
{
lean_inc(v_v_3024_);
lean_inc(v_k_3023_);
lean_inc(v_size_3022_);
lean_dec(v_l_2437_);
v___x_3026_ = lean_box(0);
v_isShared_3027_ = v_isSharedCheck_3037_;
goto v_resetjp_3025_;
}
v_resetjp_3025_:
{
lean_object* v_size_3028_; lean_object* v___x_3029_; lean_object* v___x_3030_; lean_object* v___x_3032_; 
v_size_3028_ = lean_ctor_get(v_r_3021_, 0);
v___x_3029_ = lean_nat_add(v___x_2929_, v_size_3022_);
lean_dec(v_size_3022_);
v___x_3030_ = lean_nat_add(v___x_2929_, v_size_3028_);
if (v_isShared_3027_ == 0)
{
lean_ctor_set(v___x_3026_, 4, v_impl_2928_);
lean_ctor_set(v___x_3026_, 3, v_r_3021_);
lean_ctor_set(v___x_3026_, 2, v_v_2436_);
lean_ctor_set(v___x_3026_, 1, v_k_2435_);
lean_ctor_set(v___x_3026_, 0, v___x_3030_);
v___x_3032_ = v___x_3026_;
goto v_reusejp_3031_;
}
else
{
lean_object* v_reuseFailAlloc_3036_; 
v_reuseFailAlloc_3036_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3036_, 0, v___x_3030_);
lean_ctor_set(v_reuseFailAlloc_3036_, 1, v_k_2435_);
lean_ctor_set(v_reuseFailAlloc_3036_, 2, v_v_2436_);
lean_ctor_set(v_reuseFailAlloc_3036_, 3, v_r_3021_);
lean_ctor_set(v_reuseFailAlloc_3036_, 4, v_impl_2928_);
v___x_3032_ = v_reuseFailAlloc_3036_;
goto v_reusejp_3031_;
}
v_reusejp_3031_:
{
lean_object* v___x_3034_; 
if (v_isShared_2441_ == 0)
{
lean_ctor_set(v___x_2440_, 4, v___x_3032_);
lean_ctor_set(v___x_2440_, 3, v_l_3020_);
lean_ctor_set(v___x_2440_, 2, v_v_3024_);
lean_ctor_set(v___x_2440_, 1, v_k_3023_);
lean_ctor_set(v___x_2440_, 0, v___x_3029_);
v___x_3034_ = v___x_2440_;
goto v_reusejp_3033_;
}
else
{
lean_object* v_reuseFailAlloc_3035_; 
v_reuseFailAlloc_3035_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3035_, 0, v___x_3029_);
lean_ctor_set(v_reuseFailAlloc_3035_, 1, v_k_3023_);
lean_ctor_set(v_reuseFailAlloc_3035_, 2, v_v_3024_);
lean_ctor_set(v_reuseFailAlloc_3035_, 3, v_l_3020_);
lean_ctor_set(v_reuseFailAlloc_3035_, 4, v___x_3032_);
v___x_3034_ = v_reuseFailAlloc_3035_;
goto v_reusejp_3033_;
}
v_reusejp_3033_:
{
return v___x_3034_;
}
}
}
}
else
{
lean_object* v_k_3040_; lean_object* v_v_3041_; lean_object* v___x_3043_; uint8_t v_isShared_3044_; uint8_t v_isSharedCheck_3052_; 
v_k_3040_ = lean_ctor_get(v_l_2437_, 1);
v_v_3041_ = lean_ctor_get(v_l_2437_, 2);
v_isSharedCheck_3052_ = !lean_is_exclusive(v_l_2437_);
if (v_isSharedCheck_3052_ == 0)
{
lean_object* v_unused_3053_; lean_object* v_unused_3054_; lean_object* v_unused_3055_; 
v_unused_3053_ = lean_ctor_get(v_l_2437_, 4);
lean_dec(v_unused_3053_);
v_unused_3054_ = lean_ctor_get(v_l_2437_, 3);
lean_dec(v_unused_3054_);
v_unused_3055_ = lean_ctor_get(v_l_2437_, 0);
lean_dec(v_unused_3055_);
v___x_3043_ = v_l_2437_;
v_isShared_3044_ = v_isSharedCheck_3052_;
goto v_resetjp_3042_;
}
else
{
lean_inc(v_v_3041_);
lean_inc(v_k_3040_);
lean_dec(v_l_2437_);
v___x_3043_ = lean_box(0);
v_isShared_3044_ = v_isSharedCheck_3052_;
goto v_resetjp_3042_;
}
v_resetjp_3042_:
{
lean_object* v___x_3045_; lean_object* v___x_3047_; 
v___x_3045_ = lean_unsigned_to_nat(3u);
if (v_isShared_3044_ == 0)
{
lean_ctor_set(v___x_3043_, 3, v_r_3021_);
lean_ctor_set(v___x_3043_, 2, v_v_2436_);
lean_ctor_set(v___x_3043_, 1, v_k_2435_);
lean_ctor_set(v___x_3043_, 0, v___x_2929_);
v___x_3047_ = v___x_3043_;
goto v_reusejp_3046_;
}
else
{
lean_object* v_reuseFailAlloc_3051_; 
v_reuseFailAlloc_3051_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3051_, 0, v___x_2929_);
lean_ctor_set(v_reuseFailAlloc_3051_, 1, v_k_2435_);
lean_ctor_set(v_reuseFailAlloc_3051_, 2, v_v_2436_);
lean_ctor_set(v_reuseFailAlloc_3051_, 3, v_r_3021_);
lean_ctor_set(v_reuseFailAlloc_3051_, 4, v_r_3021_);
v___x_3047_ = v_reuseFailAlloc_3051_;
goto v_reusejp_3046_;
}
v_reusejp_3046_:
{
lean_object* v___x_3049_; 
if (v_isShared_2441_ == 0)
{
lean_ctor_set(v___x_2440_, 4, v___x_3047_);
lean_ctor_set(v___x_2440_, 3, v_l_3020_);
lean_ctor_set(v___x_2440_, 2, v_v_3041_);
lean_ctor_set(v___x_2440_, 1, v_k_3040_);
lean_ctor_set(v___x_2440_, 0, v___x_3045_);
v___x_3049_ = v___x_2440_;
goto v_reusejp_3048_;
}
else
{
lean_object* v_reuseFailAlloc_3050_; 
v_reuseFailAlloc_3050_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3050_, 0, v___x_3045_);
lean_ctor_set(v_reuseFailAlloc_3050_, 1, v_k_3040_);
lean_ctor_set(v_reuseFailAlloc_3050_, 2, v_v_3041_);
lean_ctor_set(v_reuseFailAlloc_3050_, 3, v_l_3020_);
lean_ctor_set(v_reuseFailAlloc_3050_, 4, v___x_3047_);
v___x_3049_ = v_reuseFailAlloc_3050_;
goto v_reusejp_3048_;
}
v_reusejp_3048_:
{
return v___x_3049_;
}
}
}
}
}
else
{
lean_object* v_r_3056_; 
v_r_3056_ = lean_ctor_get(v_l_2437_, 4);
lean_inc(v_r_3056_);
if (lean_obj_tag(v_r_3056_) == 0)
{
lean_object* v_k_3057_; lean_object* v_v_3058_; lean_object* v___x_3060_; uint8_t v_isShared_3061_; uint8_t v_isSharedCheck_3081_; 
lean_inc(v_l_3020_);
v_k_3057_ = lean_ctor_get(v_l_2437_, 1);
v_v_3058_ = lean_ctor_get(v_l_2437_, 2);
v_isSharedCheck_3081_ = !lean_is_exclusive(v_l_2437_);
if (v_isSharedCheck_3081_ == 0)
{
lean_object* v_unused_3082_; lean_object* v_unused_3083_; lean_object* v_unused_3084_; 
v_unused_3082_ = lean_ctor_get(v_l_2437_, 4);
lean_dec(v_unused_3082_);
v_unused_3083_ = lean_ctor_get(v_l_2437_, 3);
lean_dec(v_unused_3083_);
v_unused_3084_ = lean_ctor_get(v_l_2437_, 0);
lean_dec(v_unused_3084_);
v___x_3060_ = v_l_2437_;
v_isShared_3061_ = v_isSharedCheck_3081_;
goto v_resetjp_3059_;
}
else
{
lean_inc(v_v_3058_);
lean_inc(v_k_3057_);
lean_dec(v_l_2437_);
v___x_3060_ = lean_box(0);
v_isShared_3061_ = v_isSharedCheck_3081_;
goto v_resetjp_3059_;
}
v_resetjp_3059_:
{
lean_object* v_k_3062_; lean_object* v_v_3063_; lean_object* v___x_3065_; uint8_t v_isShared_3066_; uint8_t v_isSharedCheck_3077_; 
v_k_3062_ = lean_ctor_get(v_r_3056_, 1);
v_v_3063_ = lean_ctor_get(v_r_3056_, 2);
v_isSharedCheck_3077_ = !lean_is_exclusive(v_r_3056_);
if (v_isSharedCheck_3077_ == 0)
{
lean_object* v_unused_3078_; lean_object* v_unused_3079_; lean_object* v_unused_3080_; 
v_unused_3078_ = lean_ctor_get(v_r_3056_, 4);
lean_dec(v_unused_3078_);
v_unused_3079_ = lean_ctor_get(v_r_3056_, 3);
lean_dec(v_unused_3079_);
v_unused_3080_ = lean_ctor_get(v_r_3056_, 0);
lean_dec(v_unused_3080_);
v___x_3065_ = v_r_3056_;
v_isShared_3066_ = v_isSharedCheck_3077_;
goto v_resetjp_3064_;
}
else
{
lean_inc(v_v_3063_);
lean_inc(v_k_3062_);
lean_dec(v_r_3056_);
v___x_3065_ = lean_box(0);
v_isShared_3066_ = v_isSharedCheck_3077_;
goto v_resetjp_3064_;
}
v_resetjp_3064_:
{
lean_object* v___x_3067_; lean_object* v___x_3069_; 
v___x_3067_ = lean_unsigned_to_nat(3u);
if (v_isShared_3066_ == 0)
{
lean_ctor_set(v___x_3065_, 4, v_l_3020_);
lean_ctor_set(v___x_3065_, 3, v_l_3020_);
lean_ctor_set(v___x_3065_, 2, v_v_3058_);
lean_ctor_set(v___x_3065_, 1, v_k_3057_);
lean_ctor_set(v___x_3065_, 0, v___x_2929_);
v___x_3069_ = v___x_3065_;
goto v_reusejp_3068_;
}
else
{
lean_object* v_reuseFailAlloc_3076_; 
v_reuseFailAlloc_3076_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3076_, 0, v___x_2929_);
lean_ctor_set(v_reuseFailAlloc_3076_, 1, v_k_3057_);
lean_ctor_set(v_reuseFailAlloc_3076_, 2, v_v_3058_);
lean_ctor_set(v_reuseFailAlloc_3076_, 3, v_l_3020_);
lean_ctor_set(v_reuseFailAlloc_3076_, 4, v_l_3020_);
v___x_3069_ = v_reuseFailAlloc_3076_;
goto v_reusejp_3068_;
}
v_reusejp_3068_:
{
lean_object* v___x_3071_; 
if (v_isShared_3061_ == 0)
{
lean_ctor_set(v___x_3060_, 4, v_l_3020_);
lean_ctor_set(v___x_3060_, 2, v_v_2436_);
lean_ctor_set(v___x_3060_, 1, v_k_2435_);
lean_ctor_set(v___x_3060_, 0, v___x_2929_);
v___x_3071_ = v___x_3060_;
goto v_reusejp_3070_;
}
else
{
lean_object* v_reuseFailAlloc_3075_; 
v_reuseFailAlloc_3075_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3075_, 0, v___x_2929_);
lean_ctor_set(v_reuseFailAlloc_3075_, 1, v_k_2435_);
lean_ctor_set(v_reuseFailAlloc_3075_, 2, v_v_2436_);
lean_ctor_set(v_reuseFailAlloc_3075_, 3, v_l_3020_);
lean_ctor_set(v_reuseFailAlloc_3075_, 4, v_l_3020_);
v___x_3071_ = v_reuseFailAlloc_3075_;
goto v_reusejp_3070_;
}
v_reusejp_3070_:
{
lean_object* v___x_3073_; 
if (v_isShared_2441_ == 0)
{
lean_ctor_set(v___x_2440_, 4, v___x_3071_);
lean_ctor_set(v___x_2440_, 3, v___x_3069_);
lean_ctor_set(v___x_2440_, 2, v_v_3063_);
lean_ctor_set(v___x_2440_, 1, v_k_3062_);
lean_ctor_set(v___x_2440_, 0, v___x_3067_);
v___x_3073_ = v___x_2440_;
goto v_reusejp_3072_;
}
else
{
lean_object* v_reuseFailAlloc_3074_; 
v_reuseFailAlloc_3074_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3074_, 0, v___x_3067_);
lean_ctor_set(v_reuseFailAlloc_3074_, 1, v_k_3062_);
lean_ctor_set(v_reuseFailAlloc_3074_, 2, v_v_3063_);
lean_ctor_set(v_reuseFailAlloc_3074_, 3, v___x_3069_);
lean_ctor_set(v_reuseFailAlloc_3074_, 4, v___x_3071_);
v___x_3073_ = v_reuseFailAlloc_3074_;
goto v_reusejp_3072_;
}
v_reusejp_3072_:
{
return v___x_3073_;
}
}
}
}
}
}
else
{
lean_object* v___x_3085_; lean_object* v___x_3087_; 
v___x_3085_ = lean_unsigned_to_nat(2u);
if (v_isShared_2441_ == 0)
{
lean_ctor_set(v___x_2440_, 4, v_r_3056_);
lean_ctor_set(v___x_2440_, 0, v___x_3085_);
v___x_3087_ = v___x_2440_;
goto v_reusejp_3086_;
}
else
{
lean_object* v_reuseFailAlloc_3088_; 
v_reuseFailAlloc_3088_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3088_, 0, v___x_3085_);
lean_ctor_set(v_reuseFailAlloc_3088_, 1, v_k_2435_);
lean_ctor_set(v_reuseFailAlloc_3088_, 2, v_v_2436_);
lean_ctor_set(v_reuseFailAlloc_3088_, 3, v_l_2437_);
lean_ctor_set(v_reuseFailAlloc_3088_, 4, v_r_3056_);
v___x_3087_ = v_reuseFailAlloc_3088_;
goto v_reusejp_3086_;
}
v_reusejp_3086_:
{
return v___x_3087_;
}
}
}
}
else
{
lean_object* v___x_3090_; 
if (v_isShared_2441_ == 0)
{
lean_ctor_set(v___x_2440_, 4, v_l_2437_);
lean_ctor_set(v___x_2440_, 0, v___x_2929_);
v___x_3090_ = v___x_2440_;
goto v_reusejp_3089_;
}
else
{
lean_object* v_reuseFailAlloc_3091_; 
v_reuseFailAlloc_3091_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3091_, 0, v___x_2929_);
lean_ctor_set(v_reuseFailAlloc_3091_, 1, v_k_2435_);
lean_ctor_set(v_reuseFailAlloc_3091_, 2, v_v_2436_);
lean_ctor_set(v_reuseFailAlloc_3091_, 3, v_l_2437_);
lean_ctor_set(v_reuseFailAlloc_3091_, 4, v_l_2437_);
v___x_3090_ = v_reuseFailAlloc_3091_;
goto v_reusejp_3089_;
}
v_reusejp_3089_:
{
return v___x_3090_;
}
}
}
}
}
}
}
else
{
return v_t_2434_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1___redArg___boxed(lean_object* v_k_3094_, lean_object* v_t_3095_){
_start:
{
lean_object* v_res_3096_; 
v_res_3096_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1___redArg(v_k_3094_, v_t_3095_);
lean_dec(v_k_3094_);
return v_res_3096_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__2_spec__2(lean_object* v_init_3097_, lean_object* v_x_3098_){
_start:
{
if (lean_obj_tag(v_x_3098_) == 0)
{
lean_object* v_k_3099_; lean_object* v_v_3100_; lean_object* v_l_3101_; lean_object* v_r_3102_; lean_object* v___x_3103_; lean_object* v_n_3104_; uint8_t v___x_3105_; 
v_k_3099_ = lean_ctor_get(v_x_3098_, 1);
lean_inc_n(v_k_3099_, 2);
v_v_3100_ = lean_ctor_get(v_x_3098_, 2);
lean_inc(v_v_3100_);
v_l_3101_ = lean_ctor_get(v_x_3098_, 3);
lean_inc(v_l_3101_);
v_r_3102_ = lean_ctor_get(v_x_3098_, 4);
lean_inc(v_r_3102_);
lean_dec_ref_known(v_x_3098_, 5);
v___x_3103_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__2_spec__2(v_init_3097_, v_l_3101_);
lean_inc(v___x_3103_);
v_n_3104_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_minimize_spec__0_spec__0(v_k_3099_, v_v_3100_, v___x_3103_);
v___x_3105_ = l_Lean_Level_Canonical_Node_isEmpty(v_n_3104_);
if (v___x_3105_ == 0)
{
lean_object* v___x_3106_; 
v___x_3106_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__0___redArg(v_k_3099_, v_n_3104_, v___x_3103_);
v_init_3097_ = v___x_3106_;
v_x_3098_ = v_r_3102_;
goto _start;
}
else
{
lean_object* v___x_3108_; 
lean_dec_ref(v_n_3104_);
v___x_3108_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1___redArg(v_k_3099_, v___x_3103_);
lean_dec(v_k_3099_);
v_init_3097_ = v___x_3108_;
v_x_3098_ = v_r_3102_;
goto _start;
}
}
else
{
return v_init_3097_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_NormLevel_subsumption(lean_object* v_acc_3110_){
_start:
{
lean_object* v___x_3111_; 
lean_inc(v_acc_3110_);
v___x_3111_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__2_spec__2(v_acc_3110_, v_acc_3110_);
return v___x_3111_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__0(lean_object* v_00_u03b2_3112_, lean_object* v_k_3113_, lean_object* v_v_3114_, lean_object* v_t_3115_, lean_object* v_hl_3116_){
_start:
{
lean_object* v___x_3117_; 
v___x_3117_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__0___redArg(v_k_3113_, v_v_3114_, v_t_3115_);
return v___x_3117_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1(lean_object* v_00_u03b2_3118_, lean_object* v_k_3119_, lean_object* v_t_3120_, lean_object* v_h_3121_){
_start:
{
lean_object* v___x_3122_; 
v___x_3122_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1___redArg(v_k_3119_, v_t_3120_);
return v___x_3122_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1___boxed(lean_object* v_00_u03b2_3123_, lean_object* v_k_3124_, lean_object* v_t_3125_, lean_object* v_h_3126_){
_start:
{
lean_object* v_res_3127_; 
v_res_3127_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1(v_00_u03b2_3123_, v_k_3124_, v_t_3125_, v_h_3126_);
lean_dec(v_k_3124_);
return v_res_3127_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__2(lean_object* v_init_3128_, lean_object* v_t_3129_){
_start:
{
lean_object* v___x_3130_; 
v___x_3130_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__2_spec__2(v_init_3128_, v_t_3129_);
return v___x_3130_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_normalize(lean_object* v_l_3131_){
_start:
{
lean_object* v___x_3132_; lean_object* v___x_3133_; lean_object* v___x_3134_; lean_object* v___x_3135_; lean_object* v___x_3136_; 
v___x_3132_ = lean_box(0);
v___x_3133_ = lean_unsigned_to_nat(0u);
v___x_3134_ = lean_box(1);
v___x_3135_ = l_Lean_Level_Canonical_normalizeAux(v_l_3131_, v___x_3132_, v___x_3133_, v___x_3134_);
lean_inc(v___x_3135_);
v___x_3136_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__2_spec__2(v___x_3135_, v___x_3135_);
return v___x_3136_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Level_Canonical_NormLevel_le_spec__0(lean_object* v_a_3137_, lean_object* v_init_3138_, lean_object* v_x_3139_){
_start:
{
if (lean_obj_tag(v_x_3139_) == 0)
{
lean_object* v_k_3140_; lean_object* v_v_3141_; lean_object* v_l_3142_; lean_object* v_r_3143_; lean_object* v___x_3144_; 
v_k_3140_ = lean_ctor_get(v_x_3139_, 1);
lean_inc(v_k_3140_);
v_v_3141_ = lean_ctor_get(v_x_3139_, 2);
lean_inc(v_v_3141_);
v_l_3142_ = lean_ctor_get(v_x_3139_, 3);
lean_inc(v_l_3142_);
v_r_3143_ = lean_ctor_get(v_x_3139_, 4);
lean_inc(v_r_3143_);
lean_dec_ref_known(v_x_3139_, 5);
lean_inc(v_a_3137_);
v___x_3144_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Level_Canonical_NormLevel_le_spec__0(v_a_3137_, v_init_3138_, v_l_3142_);
if (lean_obj_tag(v___x_3144_) == 0)
{
lean_dec(v_r_3143_);
lean_dec(v_v_3141_);
lean_dec(v_k_3140_);
lean_dec(v_a_3137_);
return v___x_3144_;
}
else
{
lean_object* v_val_3145_; lean_object* v___x_3146_; uint8_t v___x_3147_; 
v_val_3145_ = lean_ctor_get(v___x_3144_, 0);
lean_inc(v_val_3145_);
lean_dec_ref_known(v___x_3144_, 1);
v___x_3146_ = ((lean_object*)(l_Lean_Level_Canonical_instOrdName___closed__0));
lean_inc(v_a_3137_);
v___x_3147_ = l_Lean_Level_Canonical_subset___redArg(v___x_3146_, v_k_3140_, v_a_3137_);
if (v___x_3147_ == 0)
{
lean_dec(v_v_3141_);
v_init_3138_ = v_val_3145_;
v_x_3139_ = v_r_3143_;
goto _start;
}
else
{
uint8_t v___x_3149_; lean_object* v_n_3150_; uint8_t v___x_3151_; 
v___x_3149_ = 0;
v_n_3150_ = l_Lean_Level_Canonical_Node_subsumeBy(v___x_3149_, v_val_3145_, v_v_3141_);
v___x_3151_ = l_Lean_Level_Canonical_Node_isEmpty(v_n_3150_);
if (v___x_3151_ == 0)
{
v_init_3138_ = v_n_3150_;
v_x_3139_ = v_r_3143_;
goto _start;
}
else
{
lean_object* v___x_3153_; 
lean_dec_ref(v_n_3150_);
lean_dec(v_r_3143_);
lean_dec(v_a_3137_);
v___x_3153_ = lean_box(0);
return v___x_3153_;
}
}
}
}
else
{
lean_object* v___x_3154_; 
lean_dec(v_a_3137_);
v___x_3154_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3154_, 0, v_init_3138_);
return v___x_3154_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_Canonical_NormLevel_le_spec__1(lean_object* v_l_u2082_3163_, lean_object* v_init_3164_, lean_object* v_x_3165_){
_start:
{
if (lean_obj_tag(v_x_3165_) == 0)
{
lean_object* v_k_3166_; lean_object* v_v_3167_; lean_object* v_l_3168_; lean_object* v_r_3169_; lean_object* v___x_3170_; 
v_k_3166_ = lean_ctor_get(v_x_3165_, 1);
lean_inc(v_k_3166_);
v_v_3167_ = lean_ctor_get(v_x_3165_, 2);
lean_inc(v_v_3167_);
v_l_3168_ = lean_ctor_get(v_x_3165_, 3);
lean_inc(v_l_3168_);
v_r_3169_ = lean_ctor_get(v_x_3165_, 4);
lean_inc(v_r_3169_);
lean_dec_ref_known(v_x_3165_, 5);
lean_inc(v_l_u2082_3163_);
v___x_3170_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_Canonical_NormLevel_le_spec__1(v_l_u2082_3163_, v_init_3164_, v_l_3168_);
if (lean_obj_tag(v___x_3170_) == 0)
{
lean_dec(v_r_3169_);
lean_dec(v_v_3167_);
lean_dec(v_k_3166_);
lean_dec(v_l_u2082_3163_);
return v___x_3170_;
}
else
{
lean_object* v___x_3171_; 
lean_dec_ref_known(v___x_3170_, 1);
lean_inc(v_l_u2082_3163_);
v___x_3171_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Level_Canonical_NormLevel_le_spec__0(v_k_3166_, v_v_3167_, v_l_u2082_3163_);
if (lean_obj_tag(v___x_3171_) == 0)
{
lean_object* v___x_3172_; 
v___x_3172_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__11));
v_init_3164_ = v___x_3172_;
v_x_3165_ = v_r_3169_;
goto _start;
}
else
{
lean_object* v___x_3174_; 
lean_dec_ref_known(v___x_3171_, 1);
lean_dec(v_r_3169_);
lean_dec(v_l_u2082_3163_);
v___x_3174_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_Canonical_NormLevel_le_spec__1___closed__2));
return v___x_3174_;
}
}
}
else
{
lean_object* v___x_3175_; 
lean_dec(v_l_u2082_3163_);
v___x_3175_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3175_, 0, v_init_3164_);
return v___x_3175_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_NormLevel_le(lean_object* v_l_u2081_3176_, lean_object* v_l_u2082_3177_){
_start:
{
lean_object* v___y_3179_; lean_object* v___x_3184_; lean_object* v___x_3185_; lean_object* v_a_3186_; 
v___x_3184_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__11));
v___x_3185_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_Canonical_NormLevel_le_spec__1(v_l_u2082_3177_, v___x_3184_, v_l_u2081_3176_);
v_a_3186_ = lean_ctor_get(v___x_3185_, 0);
lean_inc(v_a_3186_);
lean_dec_ref(v___x_3185_);
v___y_3179_ = v_a_3186_;
goto v___jp_3178_;
v___jp_3178_:
{
lean_object* v_fst_3180_; 
v_fst_3180_ = lean_ctor_get(v___y_3179_, 0);
lean_inc(v_fst_3180_);
lean_dec_ref(v___y_3179_);
if (lean_obj_tag(v_fst_3180_) == 0)
{
uint8_t v___x_3181_; 
v___x_3181_ = 1;
return v___x_3181_;
}
else
{
lean_object* v_val_3182_; uint8_t v___x_3183_; 
v_val_3182_ = lean_ctor_get(v_fst_3180_, 0);
lean_inc(v_val_3182_);
lean_dec_ref_known(v_fst_3180_, 1);
v___x_3183_ = lean_unbox(v_val_3182_);
lean_dec(v_val_3182_);
return v___x_3183_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_NormLevel_le___boxed(lean_object* v_l_u2081_3187_, lean_object* v_l_u2082_3188_){
_start:
{
uint8_t v_res_3189_; lean_object* v_r_3190_; 
v_res_3189_ = l_Lean_Level_Canonical_NormLevel_le(v_l_u2081_3187_, v_l_u2082_3188_);
v_r_3190_ = lean_box(v_res_3189_);
return v_r_3190_;
}
}
LEAN_EXPORT uint8_t l_List_beq___at___00instBEqOption_beq___at___00Lean_Level_isEquiv_spec__1_spec__1(lean_object* v_x_3191_, lean_object* v_x_3192_){
_start:
{
if (lean_obj_tag(v_x_3191_) == 0)
{
if (lean_obj_tag(v_x_3192_) == 0)
{
uint8_t v___x_3193_; 
v___x_3193_ = 1;
return v___x_3193_;
}
else
{
uint8_t v___x_3194_; 
v___x_3194_ = 0;
return v___x_3194_;
}
}
else
{
if (lean_obj_tag(v_x_3192_) == 0)
{
uint8_t v___x_3195_; 
v___x_3195_ = 0;
return v___x_3195_;
}
else
{
lean_object* v_head_3196_; lean_object* v_tail_3197_; lean_object* v_head_3198_; lean_object* v_tail_3199_; uint8_t v___x_3200_; 
v_head_3196_ = lean_ctor_get(v_x_3191_, 0);
v_tail_3197_ = lean_ctor_get(v_x_3191_, 1);
v_head_3198_ = lean_ctor_get(v_x_3192_, 0);
v_tail_3199_ = lean_ctor_get(v_x_3192_, 1);
v___x_3200_ = l_Lean_Level_Canonical_instBEqVarNode_beq(v_head_3196_, v_head_3198_);
if (v___x_3200_ == 0)
{
return v___x_3200_;
}
else
{
v_x_3191_ = v_tail_3197_;
v_x_3192_ = v_tail_3199_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_beq___at___00instBEqOption_beq___at___00Lean_Level_isEquiv_spec__1_spec__1___boxed(lean_object* v_x_3202_, lean_object* v_x_3203_){
_start:
{
uint8_t v_res_3204_; lean_object* v_r_3205_; 
v_res_3204_ = l_List_beq___at___00instBEqOption_beq___at___00Lean_Level_isEquiv_spec__1_spec__1(v_x_3202_, v_x_3203_);
lean_dec(v_x_3203_);
lean_dec(v_x_3202_);
v_r_3205_ = lean_box(v_res_3204_);
return v_r_3205_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Level_isEquiv_spec__1(lean_object* v_x_3206_, lean_object* v_x_3207_){
_start:
{
if (lean_obj_tag(v_x_3206_) == 0)
{
if (lean_obj_tag(v_x_3207_) == 0)
{
uint8_t v___x_3208_; 
v___x_3208_ = 1;
return v___x_3208_;
}
else
{
uint8_t v___x_3209_; 
v___x_3209_ = 0;
return v___x_3209_;
}
}
else
{
if (lean_obj_tag(v_x_3207_) == 0)
{
uint8_t v___x_3210_; 
v___x_3210_ = 0;
return v___x_3210_;
}
else
{
lean_object* v_val_3211_; lean_object* v_val_3212_; lean_object* v_const_3213_; lean_object* v_var_3214_; lean_object* v_const_3215_; lean_object* v_var_3216_; uint8_t v___x_3217_; 
v_val_3211_ = lean_ctor_get(v_x_3206_, 0);
v_val_3212_ = lean_ctor_get(v_x_3207_, 0);
v_const_3213_ = lean_ctor_get(v_val_3211_, 0);
v_var_3214_ = lean_ctor_get(v_val_3211_, 1);
v_const_3215_ = lean_ctor_get(v_val_3212_, 0);
v_var_3216_ = lean_ctor_get(v_val_3212_, 1);
v___x_3217_ = lean_nat_dec_eq(v_const_3213_, v_const_3215_);
if (v___x_3217_ == 0)
{
return v___x_3217_;
}
else
{
uint8_t v___x_3218_; 
v___x_3218_ = l_List_beq___at___00instBEqOption_beq___at___00Lean_Level_isEquiv_spec__1_spec__1(v_var_3214_, v_var_3216_);
return v___x_3218_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Level_isEquiv_spec__1___boxed(lean_object* v_x_3219_, lean_object* v_x_3220_){
_start:
{
uint8_t v_res_3221_; lean_object* v_r_3222_; 
v_res_3221_ = l_instBEqOption_beq___at___00Lean_Level_isEquiv_spec__1(v_x_3219_, v_x_3220_);
lean_dec(v_x_3220_);
lean_dec(v_x_3219_);
v_r_3222_ = lean_box(v_res_3221_);
return v_r_3222_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Level_isEquiv_spec__0___redArg(lean_object* v_t_3223_, lean_object* v_k_3224_){
_start:
{
if (lean_obj_tag(v_t_3223_) == 0)
{
lean_object* v_k_3225_; lean_object* v_v_3226_; lean_object* v_l_3227_; lean_object* v_r_3228_; uint8_t v___x_3229_; 
v_k_3225_ = lean_ctor_get(v_t_3223_, 1);
v_v_3226_ = lean_ctor_get(v_t_3223_, 2);
v_l_3227_ = lean_ctor_get(v_t_3223_, 3);
v_r_3228_ = lean_ctor_get(v_t_3223_, 4);
v___x_3229_ = l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0(v_k_3224_, v_k_3225_);
switch(v___x_3229_)
{
case 0:
{
v_t_3223_ = v_l_3227_;
goto _start;
}
case 1:
{
lean_object* v___x_3231_; 
lean_inc(v_v_3226_);
v___x_3231_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3231_, 0, v_v_3226_);
return v___x_3231_;
}
default: 
{
v_t_3223_ = v_r_3228_;
goto _start;
}
}
}
else
{
lean_object* v___x_3233_; 
v___x_3233_ = lean_box(0);
return v___x_3233_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Level_isEquiv_spec__0___redArg___boxed(lean_object* v_t_3234_, lean_object* v_k_3235_){
_start:
{
lean_object* v_res_3236_; 
v_res_3236_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Level_isEquiv_spec__0___redArg(v_t_3234_, v_k_3235_);
lean_dec(v_k_3235_);
lean_dec(v_t_3234_);
return v_res_3236_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_isEquiv_spec__2(uint8_t v___x_3237_, lean_object* v___x_3238_, lean_object* v_init_3239_, lean_object* v_x_3240_){
_start:
{
if (lean_obj_tag(v_x_3240_) == 0)
{
lean_object* v_k_3241_; lean_object* v_v_3242_; lean_object* v_l_3243_; lean_object* v_r_3244_; lean_object* v___x_3245_; 
v_k_3241_ = lean_ctor_get(v_x_3240_, 1);
v_v_3242_ = lean_ctor_get(v_x_3240_, 2);
v_l_3243_ = lean_ctor_get(v_x_3240_, 3);
v_r_3244_ = lean_ctor_get(v_x_3240_, 4);
v___x_3245_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_isEquiv_spec__2(v___x_3237_, v___x_3238_, v_init_3239_, v_l_3243_);
if (lean_obj_tag(v___x_3245_) == 0)
{
return v___x_3245_;
}
else
{
lean_object* v___x_3247_; uint8_t v_isShared_3248_; uint8_t v_isSharedCheck_3262_; 
v_isSharedCheck_3262_ = !lean_is_exclusive(v___x_3245_);
if (v_isSharedCheck_3262_ == 0)
{
lean_object* v_unused_3263_; 
v_unused_3263_ = lean_ctor_get(v___x_3245_, 0);
lean_dec(v_unused_3263_);
v___x_3247_ = v___x_3245_;
v_isShared_3248_ = v_isSharedCheck_3262_;
goto v_resetjp_3246_;
}
else
{
lean_dec(v___x_3245_);
v___x_3247_ = lean_box(0);
v_isShared_3248_ = v_isSharedCheck_3262_;
goto v_resetjp_3246_;
}
v_resetjp_3246_:
{
lean_object* v___x_3249_; lean_object* v___x_3257_; lean_object* v___x_3258_; uint8_t v___x_3259_; 
v___x_3249_ = lean_box(0);
v___x_3257_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Level_isEquiv_spec__0___redArg(v___x_3238_, v_k_3241_);
lean_inc(v_v_3242_);
v___x_3258_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3258_, 0, v_v_3242_);
v___x_3259_ = l_instBEqOption_beq___at___00Lean_Level_isEquiv_spec__1(v___x_3257_, v___x_3258_);
lean_dec_ref_known(v___x_3258_, 1);
lean_dec(v___x_3257_);
if (v___x_3259_ == 0)
{
goto v___jp_3250_;
}
else
{
if (v___x_3237_ == 0)
{
lean_object* v___x_3260_; 
lean_del_object(v___x_3247_);
v___x_3260_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__11));
v_init_3239_ = v___x_3260_;
v_x_3240_ = v_r_3244_;
goto _start;
}
else
{
goto v___jp_3250_;
}
}
v___jp_3250_:
{
lean_object* v___x_3251_; lean_object* v___x_3252_; lean_object* v___x_3253_; lean_object* v___x_3255_; 
v___x_3251_ = lean_box(v___x_3237_);
v___x_3252_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3252_, 0, v___x_3251_);
v___x_3253_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3253_, 0, v___x_3252_);
lean_ctor_set(v___x_3253_, 1, v___x_3249_);
if (v_isShared_3248_ == 0)
{
lean_ctor_set_tag(v___x_3247_, 0);
lean_ctor_set(v___x_3247_, 0, v___x_3253_);
v___x_3255_ = v___x_3247_;
goto v_reusejp_3254_;
}
else
{
lean_object* v_reuseFailAlloc_3256_; 
v_reuseFailAlloc_3256_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3256_, 0, v___x_3253_);
v___x_3255_ = v_reuseFailAlloc_3256_;
goto v_reusejp_3254_;
}
v_reusejp_3254_:
{
return v___x_3255_;
}
}
}
}
}
else
{
lean_object* v___x_3264_; 
v___x_3264_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3264_, 0, v_init_3239_);
return v___x_3264_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_isEquiv_spec__2___boxed(lean_object* v___x_3265_, lean_object* v___x_3266_, lean_object* v_init_3267_, lean_object* v_x_3268_){
_start:
{
uint8_t v___x_589__boxed_3269_; lean_object* v_res_3270_; 
v___x_589__boxed_3269_ = lean_unbox(v___x_3265_);
v_res_3270_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_isEquiv_spec__2(v___x_589__boxed_3269_, v___x_3266_, v_init_3267_, v_x_3268_);
lean_dec(v_x_3268_);
lean_dec(v___x_3266_);
return v_res_3270_;
}
}
LEAN_EXPORT uint8_t lean_level_is_equiv(lean_object* v_u_3271_, lean_object* v_v_3272_){
_start:
{
lean_object* v___y_3274_; uint8_t v___x_3279_; uint8_t v___x_3280_; 
v___x_3279_ = lean_level_eq(v_u_3271_, v_v_3272_);
v___x_3280_ = 1;
if (v___x_3279_ == 0)
{
lean_object* v_un_3281_; lean_object* v_vn_3282_; uint8_t v___x_3283_; 
v_un_3281_ = l_Lean_Level_normalize(v_u_3271_);
v_vn_3282_ = l_Lean_Level_normalize(v_v_3272_);
v___x_3283_ = lean_level_eq(v_un_3281_, v_vn_3282_);
if (v___x_3283_ == 0)
{
lean_object* v___x_3284_; lean_object* v___x_3285_; lean_object* v___y_3291_; lean_object* v___x_3296_; lean_object* v___x_3297_; lean_object* v_a_3298_; 
v___x_3284_ = l_Lean_Level_Canonical_normalize(v_un_3281_);
v___x_3285_ = l_Lean_Level_Canonical_normalize(v_vn_3282_);
v___x_3296_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__11));
v___x_3297_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_isEquiv_spec__2(v___x_3283_, v___x_3285_, v___x_3296_, v___x_3284_);
v_a_3298_ = lean_ctor_get(v___x_3297_, 0);
lean_inc(v_a_3298_);
lean_dec_ref(v___x_3297_);
v___y_3291_ = v_a_3298_;
goto v___jp_3290_;
v___jp_3286_:
{
lean_object* v___x_3287_; lean_object* v___x_3288_; lean_object* v_a_3289_; 
v___x_3287_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__11));
v___x_3288_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_isEquiv_spec__2(v___x_3283_, v___x_3284_, v___x_3287_, v___x_3285_);
lean_dec(v___x_3285_);
lean_dec(v___x_3284_);
v_a_3289_ = lean_ctor_get(v___x_3288_, 0);
lean_inc(v_a_3289_);
lean_dec_ref(v___x_3288_);
v___y_3274_ = v_a_3289_;
goto v___jp_3273_;
}
v___jp_3290_:
{
lean_object* v_fst_3292_; 
v_fst_3292_ = lean_ctor_get(v___y_3291_, 0);
lean_inc(v_fst_3292_);
lean_dec_ref(v___y_3291_);
if (lean_obj_tag(v_fst_3292_) == 0)
{
goto v___jp_3286_;
}
else
{
lean_object* v_val_3293_; uint8_t v___x_3294_; 
v_val_3293_ = lean_ctor_get(v_fst_3292_, 0);
lean_inc(v_val_3293_);
lean_dec_ref_known(v_fst_3292_, 1);
v___x_3294_ = lean_unbox(v_val_3293_);
if (v___x_3294_ == 0)
{
uint8_t v___x_3295_; 
lean_dec(v___x_3285_);
lean_dec(v___x_3284_);
v___x_3295_ = lean_unbox(v_val_3293_);
lean_dec(v_val_3293_);
return v___x_3295_;
}
else
{
lean_dec(v_val_3293_);
goto v___jp_3286_;
}
}
}
}
else
{
lean_dec(v_vn_3282_);
lean_dec(v_un_3281_);
return v___x_3280_;
}
}
else
{
return v___x_3280_;
}
v___jp_3273_:
{
lean_object* v_fst_3275_; 
v_fst_3275_ = lean_ctor_get(v___y_3274_, 0);
lean_inc(v_fst_3275_);
lean_dec_ref(v___y_3274_);
if (lean_obj_tag(v_fst_3275_) == 0)
{
uint8_t v___x_3276_; 
v___x_3276_ = 1;
return v___x_3276_;
}
else
{
lean_object* v_val_3277_; uint8_t v___x_3278_; 
v_val_3277_ = lean_ctor_get(v_fst_3275_, 0);
lean_inc(v_val_3277_);
lean_dec_ref_known(v_fst_3275_, 1);
v___x_3278_ = lean_unbox(v_val_3277_);
lean_dec(v_val_3277_);
return v___x_3278_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_isEquiv___boxed(lean_object* v_u_3299_, lean_object* v_v_3300_){
_start:
{
uint8_t v_res_3301_; lean_object* v_r_3302_; 
v_res_3301_ = lean_level_is_equiv(v_u_3299_, v_v_3300_);
lean_dec(v_v_3300_);
lean_dec(v_u_3299_);
v_r_3302_ = lean_box(v_res_3301_);
return v_r_3302_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Level_isEquiv_spec__0(lean_object* v_00_u03b4_3303_, lean_object* v_t_3304_, lean_object* v_k_3305_){
_start:
{
lean_object* v___x_3306_; 
v___x_3306_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Level_isEquiv_spec__0___redArg(v_t_3304_, v_k_3305_);
return v___x_3306_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Level_isEquiv_spec__0___boxed(lean_object* v_00_u03b4_3307_, lean_object* v_t_3308_, lean_object* v_k_3309_){
_start:
{
lean_object* v_res_3310_; 
v_res_3310_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Level_isEquiv_spec__0(v_00_u03b4_3307_, v_t_3308_, v_k_3309_);
lean_dec(v_k_3309_);
lean_dec(v_t_3308_);
return v_res_3310_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_dec(lean_object* v_x_3311_){
_start:
{
lean_object* v_l_u2081_3313_; lean_object* v_l_u2082_3314_; 
switch(lean_obj_tag(v_x_3311_))
{
case 1:
{
lean_object* v_a_3327_; lean_object* v___x_3328_; 
v_a_3327_ = lean_ctor_get(v_x_3311_, 0);
lean_inc(v_a_3327_);
v___x_3328_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3328_, 0, v_a_3327_);
return v___x_3328_;
}
case 2:
{
lean_object* v_a_3329_; lean_object* v_a_3330_; 
v_a_3329_ = lean_ctor_get(v_x_3311_, 0);
v_a_3330_ = lean_ctor_get(v_x_3311_, 1);
v_l_u2081_3313_ = v_a_3329_;
v_l_u2082_3314_ = v_a_3330_;
goto v___jp_3312_;
}
case 3:
{
lean_object* v_a_3331_; lean_object* v_a_3332_; 
v_a_3331_ = lean_ctor_get(v_x_3311_, 0);
v_a_3332_ = lean_ctor_get(v_x_3311_, 1);
v_l_u2081_3313_ = v_a_3331_;
v_l_u2082_3314_ = v_a_3332_;
goto v___jp_3312_;
}
default: 
{
lean_object* v___x_3333_; 
v___x_3333_ = lean_box(0);
return v___x_3333_;
}
}
v___jp_3312_:
{
lean_object* v___x_3315_; 
v___x_3315_ = l_Lean_Level_dec(v_l_u2081_3313_);
if (lean_obj_tag(v___x_3315_) == 0)
{
return v___x_3315_;
}
else
{
lean_object* v_val_3316_; lean_object* v___x_3317_; 
v_val_3316_ = lean_ctor_get(v___x_3315_, 0);
lean_inc(v_val_3316_);
lean_dec_ref_known(v___x_3315_, 1);
v___x_3317_ = l_Lean_Level_dec(v_l_u2082_3314_);
if (lean_obj_tag(v___x_3317_) == 0)
{
lean_dec(v_val_3316_);
return v___x_3317_;
}
else
{
lean_object* v_val_3318_; lean_object* v___x_3320_; uint8_t v_isShared_3321_; uint8_t v_isSharedCheck_3326_; 
v_val_3318_ = lean_ctor_get(v___x_3317_, 0);
v_isSharedCheck_3326_ = !lean_is_exclusive(v___x_3317_);
if (v_isSharedCheck_3326_ == 0)
{
v___x_3320_ = v___x_3317_;
v_isShared_3321_ = v_isSharedCheck_3326_;
goto v_resetjp_3319_;
}
else
{
lean_inc(v_val_3318_);
lean_dec(v___x_3317_);
v___x_3320_ = lean_box(0);
v_isShared_3321_ = v_isSharedCheck_3326_;
goto v_resetjp_3319_;
}
v_resetjp_3319_:
{
lean_object* v___x_3322_; lean_object* v___x_3324_; 
v___x_3322_ = l_Lean_Level_max___override(v_val_3316_, v_val_3318_);
if (v_isShared_3321_ == 0)
{
lean_ctor_set(v___x_3320_, 0, v___x_3322_);
v___x_3324_ = v___x_3320_;
goto v_reusejp_3323_;
}
else
{
lean_object* v_reuseFailAlloc_3325_; 
v_reuseFailAlloc_3325_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3325_, 0, v___x_3322_);
v___x_3324_ = v_reuseFailAlloc_3325_;
goto v_reusejp_3323_;
}
v_reusejp_3323_:
{
return v___x_3324_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_dec___boxed(lean_object* v_x_3334_){
_start:
{
lean_object* v_res_3335_; 
v_res_3335_ = l_Lean_Level_dec(v_x_3334_);
lean_dec(v_x_3334_);
return v_res_3335_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_ctorIdx___impl(lean_object* v_x_3336_){
_start:
{
lean_object* v___x_3337_; 
v___x_3337_ = lean_obj_tag_nat(v_x_3336_);
return v___x_3337_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_ctorIdx___impl___boxed(lean_object* v_x_3338_){
_start:
{
lean_object* v_res_3339_; 
v_res_3339_ = l_Lean_Level_PP_Result_ctorIdx___impl(v_x_3338_);
lean_dec_ref(v_x_3338_);
return v_res_3339_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_ctorElim___redArg(lean_object* v_t_3340_, lean_object* v_k_3341_){
_start:
{
if (lean_obj_tag(v_t_3340_) == 2)
{
lean_object* v_a_3342_; lean_object* v_a_3343_; lean_object* v___x_3344_; 
v_a_3342_ = lean_ctor_get(v_t_3340_, 0);
lean_inc_ref(v_a_3342_);
v_a_3343_ = lean_ctor_get(v_t_3340_, 1);
lean_inc(v_a_3343_);
lean_dec_ref_known(v_t_3340_, 2);
v___x_3344_ = lean_apply_2(v_k_3341_, v_a_3342_, v_a_3343_);
return v___x_3344_;
}
else
{
lean_object* v_a_3345_; lean_object* v___x_3346_; 
v_a_3345_ = lean_ctor_get(v_t_3340_, 0);
lean_inc(v_a_3345_);
lean_dec_ref(v_t_3340_);
v___x_3346_ = lean_apply_1(v_k_3341_, v_a_3345_);
return v___x_3346_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_ctorElim(lean_object* v_motive__1_3347_, lean_object* v_ctorIdx_3348_, lean_object* v_t_3349_, lean_object* v_h_3350_, lean_object* v_k_3351_){
_start:
{
lean_object* v___x_3352_; 
v___x_3352_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3349_, v_k_3351_);
return v___x_3352_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_ctorElim___boxed(lean_object* v_motive__1_3353_, lean_object* v_ctorIdx_3354_, lean_object* v_t_3355_, lean_object* v_h_3356_, lean_object* v_k_3357_){
_start:
{
lean_object* v_res_3358_; 
v_res_3358_ = l_Lean_Level_PP_Result_ctorElim(v_motive__1_3353_, v_ctorIdx_3354_, v_t_3355_, v_h_3356_, v_k_3357_);
lean_dec(v_ctorIdx_3354_);
return v_res_3358_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_leaf_elim___redArg(lean_object* v_t_3359_, lean_object* v_leaf_3360_){
_start:
{
lean_object* v___x_3361_; 
v___x_3361_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3359_, v_leaf_3360_);
return v___x_3361_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_leaf_elim(lean_object* v_motive__1_3362_, lean_object* v_t_3363_, lean_object* v_h_3364_, lean_object* v_leaf_3365_){
_start:
{
lean_object* v___x_3366_; 
v___x_3366_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3363_, v_leaf_3365_);
return v___x_3366_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_num_elim___redArg(lean_object* v_t_3367_, lean_object* v_num_3368_){
_start:
{
lean_object* v___x_3369_; 
v___x_3369_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3367_, v_num_3368_);
return v___x_3369_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_num_elim(lean_object* v_motive__1_3370_, lean_object* v_t_3371_, lean_object* v_h_3372_, lean_object* v_num_3373_){
_start:
{
lean_object* v___x_3374_; 
v___x_3374_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3371_, v_num_3373_);
return v___x_3374_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_offset_elim___redArg(lean_object* v_t_3375_, lean_object* v_offset_3376_){
_start:
{
lean_object* v___x_3377_; 
v___x_3377_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3375_, v_offset_3376_);
return v___x_3377_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_offset_elim(lean_object* v_motive__1_3378_, lean_object* v_t_3379_, lean_object* v_h_3380_, lean_object* v_offset_3381_){
_start:
{
lean_object* v___x_3382_; 
v___x_3382_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3379_, v_offset_3381_);
return v___x_3382_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_maxNode_elim___redArg(lean_object* v_t_3383_, lean_object* v_maxNode_3384_){
_start:
{
lean_object* v___x_3385_; 
v___x_3385_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3383_, v_maxNode_3384_);
return v___x_3385_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_maxNode_elim(lean_object* v_motive__1_3386_, lean_object* v_t_3387_, lean_object* v_h_3388_, lean_object* v_maxNode_3389_){
_start:
{
lean_object* v___x_3390_; 
v___x_3390_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3387_, v_maxNode_3389_);
return v___x_3390_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_imaxNode_elim___redArg(lean_object* v_t_3391_, lean_object* v_imaxNode_3392_){
_start:
{
lean_object* v___x_3393_; 
v___x_3393_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3391_, v_imaxNode_3392_);
return v___x_3393_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_imaxNode_elim(lean_object* v_motive__1_3394_, lean_object* v_t_3395_, lean_object* v_h_3396_, lean_object* v_imaxNode_3397_){
_start:
{
lean_object* v___x_3398_; 
v___x_3398_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3395_, v_imaxNode_3397_);
return v___x_3398_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_succ(lean_object* v_x_3399_){
_start:
{
switch(lean_obj_tag(v_x_3399_))
{
case 2:
{
lean_object* v_a_3400_; lean_object* v_a_3401_; lean_object* v___x_3403_; uint8_t v_isShared_3404_; uint8_t v_isSharedCheck_3410_; 
v_a_3400_ = lean_ctor_get(v_x_3399_, 0);
v_a_3401_ = lean_ctor_get(v_x_3399_, 1);
v_isSharedCheck_3410_ = !lean_is_exclusive(v_x_3399_);
if (v_isSharedCheck_3410_ == 0)
{
v___x_3403_ = v_x_3399_;
v_isShared_3404_ = v_isSharedCheck_3410_;
goto v_resetjp_3402_;
}
else
{
lean_inc(v_a_3401_);
lean_inc(v_a_3400_);
lean_dec(v_x_3399_);
v___x_3403_ = lean_box(0);
v_isShared_3404_ = v_isSharedCheck_3410_;
goto v_resetjp_3402_;
}
v_resetjp_3402_:
{
lean_object* v___x_3405_; lean_object* v___x_3406_; lean_object* v___x_3408_; 
v___x_3405_ = lean_unsigned_to_nat(1u);
v___x_3406_ = lean_nat_add(v_a_3401_, v___x_3405_);
lean_dec(v_a_3401_);
if (v_isShared_3404_ == 0)
{
lean_ctor_set(v___x_3403_, 1, v___x_3406_);
v___x_3408_ = v___x_3403_;
goto v_reusejp_3407_;
}
else
{
lean_object* v_reuseFailAlloc_3409_; 
v_reuseFailAlloc_3409_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3409_, 0, v_a_3400_);
lean_ctor_set(v_reuseFailAlloc_3409_, 1, v___x_3406_);
v___x_3408_ = v_reuseFailAlloc_3409_;
goto v_reusejp_3407_;
}
v_reusejp_3407_:
{
return v___x_3408_;
}
}
}
case 1:
{
lean_object* v_a_3411_; lean_object* v___x_3413_; uint8_t v_isShared_3414_; uint8_t v_isSharedCheck_3420_; 
v_a_3411_ = lean_ctor_get(v_x_3399_, 0);
v_isSharedCheck_3420_ = !lean_is_exclusive(v_x_3399_);
if (v_isSharedCheck_3420_ == 0)
{
v___x_3413_ = v_x_3399_;
v_isShared_3414_ = v_isSharedCheck_3420_;
goto v_resetjp_3412_;
}
else
{
lean_inc(v_a_3411_);
lean_dec(v_x_3399_);
v___x_3413_ = lean_box(0);
v_isShared_3414_ = v_isSharedCheck_3420_;
goto v_resetjp_3412_;
}
v_resetjp_3412_:
{
lean_object* v___x_3415_; lean_object* v___x_3416_; lean_object* v___x_3418_; 
v___x_3415_ = lean_unsigned_to_nat(1u);
v___x_3416_ = lean_nat_add(v_a_3411_, v___x_3415_);
lean_dec(v_a_3411_);
if (v_isShared_3414_ == 0)
{
lean_ctor_set(v___x_3413_, 0, v___x_3416_);
v___x_3418_ = v___x_3413_;
goto v_reusejp_3417_;
}
else
{
lean_object* v_reuseFailAlloc_3419_; 
v_reuseFailAlloc_3419_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3419_, 0, v___x_3416_);
v___x_3418_ = v_reuseFailAlloc_3419_;
goto v_reusejp_3417_;
}
v_reusejp_3417_:
{
return v___x_3418_;
}
}
}
default: 
{
lean_object* v___x_3421_; lean_object* v___x_3422_; 
v___x_3421_ = lean_unsigned_to_nat(1u);
v___x_3422_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3422_, 0, v_x_3399_);
lean_ctor_set(v___x_3422_, 1, v___x_3421_);
return v___x_3422_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_max(lean_object* v_x_3423_, lean_object* v_x_3424_){
_start:
{
if (lean_obj_tag(v_x_3424_) == 3)
{
lean_object* v_a_3425_; lean_object* v___x_3427_; uint8_t v_isShared_3428_; uint8_t v_isSharedCheck_3433_; 
v_a_3425_ = lean_ctor_get(v_x_3424_, 0);
v_isSharedCheck_3433_ = !lean_is_exclusive(v_x_3424_);
if (v_isSharedCheck_3433_ == 0)
{
v___x_3427_ = v_x_3424_;
v_isShared_3428_ = v_isSharedCheck_3433_;
goto v_resetjp_3426_;
}
else
{
lean_inc(v_a_3425_);
lean_dec(v_x_3424_);
v___x_3427_ = lean_box(0);
v_isShared_3428_ = v_isSharedCheck_3433_;
goto v_resetjp_3426_;
}
v_resetjp_3426_:
{
lean_object* v___x_3429_; lean_object* v___x_3431_; 
v___x_3429_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3429_, 0, v_x_3423_);
lean_ctor_set(v___x_3429_, 1, v_a_3425_);
if (v_isShared_3428_ == 0)
{
lean_ctor_set(v___x_3427_, 0, v___x_3429_);
v___x_3431_ = v___x_3427_;
goto v_reusejp_3430_;
}
else
{
lean_object* v_reuseFailAlloc_3432_; 
v_reuseFailAlloc_3432_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3432_, 0, v___x_3429_);
v___x_3431_ = v_reuseFailAlloc_3432_;
goto v_reusejp_3430_;
}
v_reusejp_3430_:
{
return v___x_3431_;
}
}
}
else
{
lean_object* v___x_3434_; lean_object* v___x_3435_; lean_object* v___x_3436_; lean_object* v___x_3437_; 
v___x_3434_ = lean_box(0);
v___x_3435_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3435_, 0, v_x_3424_);
lean_ctor_set(v___x_3435_, 1, v___x_3434_);
v___x_3436_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3436_, 0, v_x_3423_);
lean_ctor_set(v___x_3436_, 1, v___x_3435_);
v___x_3437_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3437_, 0, v___x_3436_);
return v___x_3437_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_imax(lean_object* v_x_3438_, lean_object* v_x_3439_){
_start:
{
if (lean_obj_tag(v_x_3439_) == 4)
{
lean_object* v_a_3440_; lean_object* v___x_3442_; uint8_t v_isShared_3443_; uint8_t v_isSharedCheck_3448_; 
v_a_3440_ = lean_ctor_get(v_x_3439_, 0);
v_isSharedCheck_3448_ = !lean_is_exclusive(v_x_3439_);
if (v_isSharedCheck_3448_ == 0)
{
v___x_3442_ = v_x_3439_;
v_isShared_3443_ = v_isSharedCheck_3448_;
goto v_resetjp_3441_;
}
else
{
lean_inc(v_a_3440_);
lean_dec(v_x_3439_);
v___x_3442_ = lean_box(0);
v_isShared_3443_ = v_isSharedCheck_3448_;
goto v_resetjp_3441_;
}
v_resetjp_3441_:
{
lean_object* v___x_3444_; lean_object* v___x_3446_; 
v___x_3444_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3444_, 0, v_x_3438_);
lean_ctor_set(v___x_3444_, 1, v_a_3440_);
if (v_isShared_3443_ == 0)
{
lean_ctor_set(v___x_3442_, 0, v___x_3444_);
v___x_3446_ = v___x_3442_;
goto v_reusejp_3445_;
}
else
{
lean_object* v_reuseFailAlloc_3447_; 
v_reuseFailAlloc_3447_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3447_, 0, v___x_3444_);
v___x_3446_ = v_reuseFailAlloc_3447_;
goto v_reusejp_3445_;
}
v_reusejp_3445_:
{
return v___x_3446_;
}
}
}
else
{
lean_object* v___x_3449_; lean_object* v___x_3450_; lean_object* v___x_3451_; lean_object* v___x_3452_; 
v___x_3449_ = lean_box(0);
v___x_3450_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3450_, 0, v_x_3439_);
lean_ctor_set(v___x_3450_, 1, v___x_3449_);
v___x_3451_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3451_, 0, v_x_3438_);
lean_ctor_set(v___x_3451_, 1, v___x_3450_);
v___x_3452_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_3452_, 0, v___x_3451_);
return v___x_3452_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_toResult(lean_object* v_l_3471_, lean_object* v_a_3472_){
_start:
{
switch(lean_obj_tag(v_l_3471_))
{
case 0:
{
lean_object* v___x_3473_; 
v___x_3473_ = ((lean_object*)(l_Lean_Level_PP_toResult___closed__0));
return v___x_3473_;
}
case 1:
{
lean_object* v_a_3474_; lean_object* v___x_3475_; lean_object* v___x_3476_; 
v_a_3474_ = lean_ctor_get(v_l_3471_, 0);
lean_inc(v_a_3474_);
lean_dec_ref_known(v_l_3471_, 1);
v___x_3475_ = l_Lean_Level_PP_toResult(v_a_3474_, v_a_3472_);
v___x_3476_ = l_Lean_Level_PP_Result_succ(v___x_3475_);
return v___x_3476_;
}
case 2:
{
lean_object* v_a_3477_; lean_object* v_a_3478_; lean_object* v___x_3479_; lean_object* v___x_3480_; lean_object* v___x_3481_; 
v_a_3477_ = lean_ctor_get(v_l_3471_, 0);
lean_inc(v_a_3477_);
v_a_3478_ = lean_ctor_get(v_l_3471_, 1);
lean_inc(v_a_3478_);
lean_dec_ref_known(v_l_3471_, 2);
v___x_3479_ = l_Lean_Level_PP_toResult(v_a_3477_, v_a_3472_);
v___x_3480_ = l_Lean_Level_PP_toResult(v_a_3478_, v_a_3472_);
v___x_3481_ = l_Lean_Level_PP_Result_max(v___x_3479_, v___x_3480_);
return v___x_3481_;
}
case 3:
{
lean_object* v_a_3482_; lean_object* v_a_3483_; lean_object* v___x_3484_; lean_object* v___x_3485_; lean_object* v___x_3486_; 
v_a_3482_ = lean_ctor_get(v_l_3471_, 0);
lean_inc(v_a_3482_);
v_a_3483_ = lean_ctor_get(v_l_3471_, 1);
lean_inc(v_a_3483_);
lean_dec_ref_known(v_l_3471_, 2);
v___x_3484_ = l_Lean_Level_PP_toResult(v_a_3482_, v_a_3472_);
v___x_3485_ = l_Lean_Level_PP_toResult(v_a_3483_, v_a_3472_);
v___x_3486_ = l_Lean_Level_PP_Result_imax(v___x_3484_, v___x_3485_);
return v___x_3486_;
}
case 4:
{
lean_object* v_a_3487_; lean_object* v___x_3488_; 
v_a_3487_ = lean_ctor_get(v_l_3471_, 0);
lean_inc(v_a_3487_);
lean_dec_ref_known(v_l_3471_, 1);
v___x_3488_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3488_, 0, v_a_3487_);
return v___x_3488_;
}
default: 
{
uint8_t v_mvars_3489_; 
v_mvars_3489_ = lean_ctor_get_uint8(v_a_3472_, sizeof(void*)*1);
if (v_mvars_3489_ == 0)
{
lean_object* v___x_3490_; 
lean_dec_ref_known(v_l_3471_, 1);
v___x_3490_ = ((lean_object*)(l_Lean_Level_PP_toResult___closed__3));
return v___x_3490_;
}
else
{
lean_object* v_a_3491_; lean_object* v_lIndex_x3f_3492_; lean_object* v___x_3493_; 
v_a_3491_ = lean_ctor_get(v_l_3471_, 0);
lean_inc_n(v_a_3491_, 2);
lean_dec_ref_known(v_l_3471_, 1);
v_lIndex_x3f_3492_ = lean_ctor_get(v_a_3472_, 0);
lean_inc_ref(v_lIndex_x3f_3492_);
v___x_3493_ = lean_apply_1(v_lIndex_x3f_3492_, v_a_3491_);
if (lean_obj_tag(v___x_3493_) == 1)
{
lean_object* v_val_3494_; lean_object* v___x_3496_; uint8_t v_isShared_3497_; uint8_t v_isSharedCheck_3505_; 
lean_dec(v_a_3491_);
v_val_3494_ = lean_ctor_get(v___x_3493_, 0);
v_isSharedCheck_3505_ = !lean_is_exclusive(v___x_3493_);
if (v_isSharedCheck_3505_ == 0)
{
v___x_3496_ = v___x_3493_;
v_isShared_3497_ = v_isSharedCheck_3505_;
goto v_resetjp_3495_;
}
else
{
lean_inc(v_val_3494_);
lean_dec(v___x_3493_);
v___x_3496_ = lean_box(0);
v_isShared_3497_ = v_isSharedCheck_3505_;
goto v_resetjp_3495_;
}
v_resetjp_3495_:
{
lean_object* v___x_3498_; lean_object* v___x_3499_; lean_object* v___x_3500_; lean_object* v___x_3501_; lean_object* v___x_3503_; 
v___x_3498_ = ((lean_object*)(l_Lean_Level_PP_toResult___closed__5));
v___x_3499_ = lean_unsigned_to_nat(1u);
v___x_3500_ = lean_nat_add(v_val_3494_, v___x_3499_);
lean_dec(v_val_3494_);
v___x_3501_ = l_Lean_Name_num___override(v___x_3498_, v___x_3500_);
if (v_isShared_3497_ == 0)
{
lean_ctor_set_tag(v___x_3496_, 0);
lean_ctor_set(v___x_3496_, 0, v___x_3501_);
v___x_3503_ = v___x_3496_;
goto v_reusejp_3502_;
}
else
{
lean_object* v_reuseFailAlloc_3504_; 
v_reuseFailAlloc_3504_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3504_, 0, v___x_3501_);
v___x_3503_ = v_reuseFailAlloc_3504_;
goto v_reusejp_3502_;
}
v_reusejp_3502_:
{
return v___x_3503_;
}
}
}
else
{
lean_object* v___x_3506_; lean_object* v___x_3507_; lean_object* v___x_3508_; lean_object* v___x_3509_; 
lean_dec(v___x_3493_);
v___x_3506_ = ((lean_object*)(l_Lean_Level_PP_toResult___closed__7));
v___x_3507_ = ((lean_object*)(l_Lean_Level_PP_toResult___closed__9));
v___x_3508_ = l_Lean_Name_replacePrefix(v_a_3491_, v___x_3506_, v___x_3507_);
v___x_3509_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3509_, 0, v___x_3508_);
return v___x_3509_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_toResult___boxed(lean_object* v_l_3510_, lean_object* v_a_3511_){
_start:
{
lean_object* v_res_3512_; 
v_res_3512_ = l_Lean_Level_PP_toResult(v_l_3510_, v_a_3511_);
lean_dec_ref(v_a_3511_);
return v_res_3512_;
}
}
static lean_object* _init_l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__1(void){
_start:
{
lean_object* v___x_3514_; lean_object* v___x_3515_; 
v___x_3514_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__0));
v___x_3515_ = lean_string_length(v___x_3514_);
return v___x_3515_;
}
}
static lean_object* _init_l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__2(void){
_start:
{
lean_object* v___x_3516_; lean_object* v___x_3517_; 
v___x_3516_ = lean_obj_once(&l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__1, &l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__1_once, _init_l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__1);
v___x_3517_ = lean_nat_to_int(v___x_3516_);
return v___x_3517_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse(lean_object* v_x_3522_, uint8_t v_x_3523_){
_start:
{
if (v_x_3523_ == 0)
{
lean_object* v___x_3524_; lean_object* v___x_3525_; lean_object* v___x_3526_; lean_object* v___x_3527_; lean_object* v___x_3528_; lean_object* v___x_3529_; uint8_t v___x_3530_; lean_object* v___x_3531_; 
v___x_3524_ = lean_obj_once(&l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__2, &l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__2_once, _init_l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__2);
v___x_3525_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__3));
v___x_3526_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3526_, 0, v___x_3525_);
lean_ctor_set(v___x_3526_, 1, v_x_3522_);
v___x_3527_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__4));
v___x_3528_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3528_, 0, v___x_3526_);
lean_ctor_set(v___x_3528_, 1, v___x_3527_);
v___x_3529_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3529_, 0, v___x_3524_);
lean_ctor_set(v___x_3529_, 1, v___x_3528_);
v___x_3530_ = 0;
v___x_3531_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3531_, 0, v___x_3529_);
lean_ctor_set_uint8(v___x_3531_, sizeof(void*)*1, v___x_3530_);
return v___x_3531_;
}
else
{
return v_x_3522_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___boxed(lean_object* v_x_3532_, lean_object* v_x_3533_){
_start:
{
uint8_t v_x_57__boxed_3534_; lean_object* v_res_3535_; 
v_x_57__boxed_3534_ = lean_unbox(v_x_3533_);
v_res_3535_ = l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse(v_x_3532_, v_x_57__boxed_3534_);
return v_res_3535_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_format(lean_object* v_x_3545_, uint8_t v_x_3546_){
_start:
{
switch(lean_obj_tag(v_x_3545_))
{
case 0:
{
lean_object* v_a_3547_; lean_object* v___x_3549_; uint8_t v_isShared_3550_; uint8_t v_isSharedCheck_3556_; 
v_a_3547_ = lean_ctor_get(v_x_3545_, 0);
v_isSharedCheck_3556_ = !lean_is_exclusive(v_x_3545_);
if (v_isSharedCheck_3556_ == 0)
{
v___x_3549_ = v_x_3545_;
v_isShared_3550_ = v_isSharedCheck_3556_;
goto v_resetjp_3548_;
}
else
{
lean_inc(v_a_3547_);
lean_dec(v_x_3545_);
v___x_3549_ = lean_box(0);
v_isShared_3550_ = v_isSharedCheck_3556_;
goto v_resetjp_3548_;
}
v_resetjp_3548_:
{
uint8_t v___x_3551_; lean_object* v___x_3552_; lean_object* v___x_3554_; 
v___x_3551_ = 1;
v___x_3552_ = l_Lean_Name_toString(v_a_3547_, v___x_3551_);
if (v_isShared_3550_ == 0)
{
lean_ctor_set_tag(v___x_3549_, 3);
lean_ctor_set(v___x_3549_, 0, v___x_3552_);
v___x_3554_ = v___x_3549_;
goto v_reusejp_3553_;
}
else
{
lean_object* v_reuseFailAlloc_3555_; 
v_reuseFailAlloc_3555_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3555_, 0, v___x_3552_);
v___x_3554_ = v_reuseFailAlloc_3555_;
goto v_reusejp_3553_;
}
v_reusejp_3553_:
{
return v___x_3554_;
}
}
}
case 1:
{
lean_object* v_a_3557_; lean_object* v___x_3559_; uint8_t v_isShared_3560_; uint8_t v_isSharedCheck_3565_; 
v_a_3557_ = lean_ctor_get(v_x_3545_, 0);
v_isSharedCheck_3565_ = !lean_is_exclusive(v_x_3545_);
if (v_isSharedCheck_3565_ == 0)
{
v___x_3559_ = v_x_3545_;
v_isShared_3560_ = v_isSharedCheck_3565_;
goto v_resetjp_3558_;
}
else
{
lean_inc(v_a_3557_);
lean_dec(v_x_3545_);
v___x_3559_ = lean_box(0);
v_isShared_3560_ = v_isSharedCheck_3565_;
goto v_resetjp_3558_;
}
v_resetjp_3558_:
{
lean_object* v___x_3561_; lean_object* v___x_3563_; 
v___x_3561_ = l_Nat_reprFast(v_a_3557_);
lean_dec(v_a_3557_);
if (v_isShared_3560_ == 0)
{
lean_ctor_set_tag(v___x_3559_, 3);
lean_ctor_set(v___x_3559_, 0, v___x_3561_);
v___x_3563_ = v___x_3559_;
goto v_reusejp_3562_;
}
else
{
lean_object* v_reuseFailAlloc_3564_; 
v_reuseFailAlloc_3564_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3564_, 0, v___x_3561_);
v___x_3563_ = v_reuseFailAlloc_3564_;
goto v_reusejp_3562_;
}
v_reusejp_3562_:
{
return v___x_3563_;
}
}
}
case 2:
{
lean_object* v_a_3566_; lean_object* v_a_3567_; lean_object* v___x_3569_; uint8_t v_isShared_3570_; uint8_t v_isSharedCheck_3586_; 
v_a_3566_ = lean_ctor_get(v_x_3545_, 0);
v_a_3567_ = lean_ctor_get(v_x_3545_, 1);
v_isSharedCheck_3586_ = !lean_is_exclusive(v_x_3545_);
if (v_isSharedCheck_3586_ == 0)
{
v___x_3569_ = v_x_3545_;
v_isShared_3570_ = v_isSharedCheck_3586_;
goto v_resetjp_3568_;
}
else
{
lean_inc(v_a_3567_);
lean_inc(v_a_3566_);
lean_dec(v_x_3545_);
v___x_3569_ = lean_box(0);
v_isShared_3570_ = v_isSharedCheck_3586_;
goto v_resetjp_3568_;
}
v_resetjp_3568_:
{
lean_object* v_zero_3571_; uint8_t v_isZero_3572_; 
v_zero_3571_ = lean_unsigned_to_nat(0u);
v_isZero_3572_ = lean_nat_dec_eq(v_a_3567_, v_zero_3571_);
if (v_isZero_3572_ == 1)
{
lean_del_object(v___x_3569_);
lean_dec(v_a_3567_);
v_x_3545_ = v_a_3566_;
goto _start;
}
else
{
lean_object* v_one_3574_; lean_object* v_n_3575_; lean_object* v_f_x27_3576_; lean_object* v___x_3577_; lean_object* v___x_3579_; 
v_one_3574_ = lean_unsigned_to_nat(1u);
v_n_3575_ = lean_nat_sub(v_a_3567_, v_one_3574_);
lean_dec(v_a_3567_);
v_f_x27_3576_ = l_Lean_Level_PP_Result_format(v_a_3566_, v_isZero_3572_);
v___x_3577_ = ((lean_object*)(l_Lean_Level_PP_Result_format___closed__1));
if (v_isShared_3570_ == 0)
{
lean_ctor_set_tag(v___x_3569_, 5);
lean_ctor_set(v___x_3569_, 1, v___x_3577_);
lean_ctor_set(v___x_3569_, 0, v_f_x27_3576_);
v___x_3579_ = v___x_3569_;
goto v_reusejp_3578_;
}
else
{
lean_object* v_reuseFailAlloc_3585_; 
v_reuseFailAlloc_3585_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3585_, 0, v_f_x27_3576_);
lean_ctor_set(v_reuseFailAlloc_3585_, 1, v___x_3577_);
v___x_3579_ = v_reuseFailAlloc_3585_;
goto v_reusejp_3578_;
}
v_reusejp_3578_:
{
lean_object* v___x_3580_; lean_object* v___x_3581_; lean_object* v___x_3582_; lean_object* v___x_3583_; lean_object* v___x_3584_; 
v___x_3580_ = lean_nat_add(v_n_3575_, v_one_3574_);
lean_dec(v_n_3575_);
v___x_3581_ = l_Nat_reprFast(v___x_3580_);
lean_dec(v___x_3580_);
v___x_3582_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3582_, 0, v___x_3581_);
v___x_3583_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3583_, 0, v___x_3579_);
lean_ctor_set(v___x_3583_, 1, v___x_3582_);
v___x_3584_ = l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse(v___x_3583_, v_x_3546_);
return v___x_3584_;
}
}
}
}
case 3:
{
lean_object* v_a_3587_; lean_object* v___x_3588_; lean_object* v___x_3589_; lean_object* v___x_3590_; uint8_t v___x_3591_; lean_object* v___x_3592_; lean_object* v___x_3593_; 
v_a_3587_ = lean_ctor_get(v_x_3545_, 0);
lean_inc(v_a_3587_);
lean_dec_ref_known(v_x_3545_, 1);
v___x_3588_ = ((lean_object*)(l_Lean_Level_PP_Result_format___closed__3));
v___x_3589_ = l___private_Lean_Level_0__Lean_Level_PP_Result_formatLst(v_a_3587_);
v___x_3590_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3590_, 0, v___x_3588_);
lean_ctor_set(v___x_3590_, 1, v___x_3589_);
v___x_3591_ = 0;
v___x_3592_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3592_, 0, v___x_3590_);
lean_ctor_set_uint8(v___x_3592_, sizeof(void*)*1, v___x_3591_);
v___x_3593_ = l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse(v___x_3592_, v_x_3546_);
return v___x_3593_;
}
default: 
{
lean_object* v_a_3594_; lean_object* v___x_3595_; lean_object* v___x_3596_; lean_object* v___x_3597_; uint8_t v___x_3598_; lean_object* v___x_3599_; lean_object* v___x_3600_; 
v_a_3594_ = lean_ctor_get(v_x_3545_, 0);
lean_inc(v_a_3594_);
lean_dec_ref_known(v_x_3545_, 1);
v___x_3595_ = ((lean_object*)(l_Lean_Level_PP_Result_format___closed__5));
v___x_3596_ = l___private_Lean_Level_0__Lean_Level_PP_Result_formatLst(v_a_3594_);
v___x_3597_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3597_, 0, v___x_3595_);
lean_ctor_set(v___x_3597_, 1, v___x_3596_);
v___x_3598_ = 0;
v___x_3599_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3599_, 0, v___x_3597_);
lean_ctor_set_uint8(v___x_3599_, sizeof(void*)*1, v___x_3598_);
v___x_3600_ = l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse(v___x_3599_, v_x_3546_);
return v___x_3600_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_PP_Result_formatLst(lean_object* v_x_3601_){
_start:
{
if (lean_obj_tag(v_x_3601_) == 0)
{
lean_object* v___x_3602_; 
v___x_3602_ = lean_box(0);
return v___x_3602_;
}
else
{
lean_object* v_head_3603_; lean_object* v_tail_3604_; lean_object* v___x_3606_; uint8_t v_isShared_3607_; uint8_t v_isSharedCheck_3616_; 
v_head_3603_ = lean_ctor_get(v_x_3601_, 0);
v_tail_3604_ = lean_ctor_get(v_x_3601_, 1);
v_isSharedCheck_3616_ = !lean_is_exclusive(v_x_3601_);
if (v_isSharedCheck_3616_ == 0)
{
v___x_3606_ = v_x_3601_;
v_isShared_3607_ = v_isSharedCheck_3616_;
goto v_resetjp_3605_;
}
else
{
lean_inc(v_tail_3604_);
lean_inc(v_head_3603_);
lean_dec(v_x_3601_);
v___x_3606_ = lean_box(0);
v_isShared_3607_ = v_isSharedCheck_3616_;
goto v_resetjp_3605_;
}
v_resetjp_3605_:
{
lean_object* v___x_3608_; uint8_t v___x_3609_; lean_object* v___x_3610_; lean_object* v___x_3612_; 
v___x_3608_ = lean_box(1);
v___x_3609_ = 0;
v___x_3610_ = l_Lean_Level_PP_Result_format(v_head_3603_, v___x_3609_);
if (v_isShared_3607_ == 0)
{
lean_ctor_set_tag(v___x_3606_, 5);
lean_ctor_set(v___x_3606_, 1, v___x_3610_);
lean_ctor_set(v___x_3606_, 0, v___x_3608_);
v___x_3612_ = v___x_3606_;
goto v_reusejp_3611_;
}
else
{
lean_object* v_reuseFailAlloc_3615_; 
v_reuseFailAlloc_3615_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3615_, 0, v___x_3608_);
lean_ctor_set(v_reuseFailAlloc_3615_, 1, v___x_3610_);
v___x_3612_ = v_reuseFailAlloc_3615_;
goto v_reusejp_3611_;
}
v_reusejp_3611_:
{
lean_object* v___x_3613_; lean_object* v___x_3614_; 
v___x_3613_ = l___private_Lean_Level_0__Lean_Level_PP_Result_formatLst(v_tail_3604_);
v___x_3614_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3614_, 0, v___x_3612_);
lean_ctor_set(v___x_3614_, 1, v___x_3613_);
return v___x_3614_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_format___boxed(lean_object* v_x_3617_, lean_object* v_x_3618_){
_start:
{
uint8_t v_x_270__boxed_3619_; lean_object* v_res_3620_; 
v_x_270__boxed_3619_ = lean_unbox(v_x_3618_);
v_res_3620_ = l_Lean_Level_PP_Result_format(v_x_3617_, v_x_270__boxed_3619_);
return v_res_3620_;
}
}
static lean_object* _init_l_Lean_Level_PP_Result_quote___closed__0(void){
_start:
{
uint8_t v___x_3621_; lean_object* v___x_3622_; lean_object* v___x_3623_; 
v___x_3621_ = 0;
v___x_3622_ = lean_box(0);
v___x_3623_ = l_Lean_SourceInfo_fromRef(v___x_3622_, v___x_3621_);
return v___x_3623_;
}
}
static lean_object* _init_l_Lean_Level_PP_Result_quote___closed__6(void){
_start:
{
lean_object* v___x_3633_; lean_object* v___x_3634_; lean_object* v___x_3635_; 
v___x_3633_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__0));
v___x_3634_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__0, &l_Lean_Level_PP_Result_quote___closed__0_once, _init_l_Lean_Level_PP_Result_quote___closed__0);
v___x_3635_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3635_, 0, v___x_3634_);
lean_ctor_set(v___x_3635_, 1, v___x_3633_);
return v___x_3635_;
}
}
static lean_object* _init_l_Lean_Level_PP_Result_quote___closed__7(void){
_start:
{
lean_object* v___x_3636_; lean_object* v___x_3637_; lean_object* v___x_3638_; 
v___x_3636_ = ((lean_object*)(l_Lean_instReprData___lam__0___closed__2));
v___x_3637_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__0, &l_Lean_Level_PP_Result_quote___closed__0_once, _init_l_Lean_Level_PP_Result_quote___closed__0);
v___x_3638_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3638_, 0, v___x_3637_);
lean_ctor_set(v___x_3638_, 1, v___x_3636_);
return v___x_3638_;
}
}
static lean_object* _init_l_Lean_Level_PP_Result_quote___closed__12(void){
_start:
{
lean_object* v___x_3651_; lean_object* v___x_3652_; lean_object* v___x_3653_; 
v___x_3651_ = ((lean_object*)(l_Lean_Level_PP_Result_format___closed__2));
v___x_3652_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__0, &l_Lean_Level_PP_Result_quote___closed__0_once, _init_l_Lean_Level_PP_Result_quote___closed__0);
v___x_3653_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3653_, 0, v___x_3652_);
lean_ctor_set(v___x_3653_, 1, v___x_3651_);
return v___x_3653_;
}
}
static lean_object* _init_l_Lean_Level_PP_Result_quote___closed__15(void){
_start:
{
lean_object* v___x_3657_; 
v___x_3657_ = l_Array_mkArray0___redArg();
return v___x_3657_;
}
}
static lean_object* _init_l_Lean_Level_PP_Result_quote___closed__17(void){
_start:
{
lean_object* v___x_3663_; lean_object* v___x_3664_; lean_object* v___x_3665_; 
v___x_3663_ = ((lean_object*)(l_Lean_Level_PP_Result_format___closed__4));
v___x_3664_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__0, &l_Lean_Level_PP_Result_quote___closed__0_once, _init_l_Lean_Level_PP_Result_quote___closed__0);
v___x_3665_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3665_, 0, v___x_3664_);
lean_ctor_set(v___x_3665_, 1, v___x_3663_);
return v___x_3665_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_quote(lean_object* v_r_3666_, lean_object* v_prec_3667_){
_start:
{
lean_object* v_s_3669_; 
switch(lean_obj_tag(v_r_3666_))
{
case 0:
{
lean_object* v_a_3677_; lean_object* v___x_3678_; 
v_a_3677_ = lean_ctor_get(v_r_3666_, 0);
lean_inc(v_a_3677_);
lean_dec_ref_known(v_r_3666_, 1);
v___x_3678_ = l_Lean_mkIdent(v_a_3677_);
return v___x_3678_;
}
case 1:
{
lean_object* v_a_3679_; lean_object* v___x_3680_; lean_object* v___x_3681_; lean_object* v___x_3682_; 
v_a_3679_ = lean_ctor_get(v_r_3666_, 0);
lean_inc(v_a_3679_);
lean_dec_ref_known(v_r_3666_, 1);
v___x_3680_ = l_Nat_reprFast(v_a_3679_);
lean_dec(v_a_3679_);
v___x_3681_ = lean_box(2);
v___x_3682_ = l_Lean_Syntax_mkNumLit(v___x_3680_, v___x_3681_);
return v___x_3682_;
}
case 2:
{
lean_object* v_a_3683_; lean_object* v_a_3684_; lean_object* v___x_3686_; uint8_t v_isShared_3687_; uint8_t v_isSharedCheck_3707_; 
v_a_3683_ = lean_ctor_get(v_r_3666_, 0);
v_a_3684_ = lean_ctor_get(v_r_3666_, 1);
v_isSharedCheck_3707_ = !lean_is_exclusive(v_r_3666_);
if (v_isSharedCheck_3707_ == 0)
{
v___x_3686_ = v_r_3666_;
v_isShared_3687_ = v_isSharedCheck_3707_;
goto v_resetjp_3685_;
}
else
{
lean_inc(v_a_3684_);
lean_inc(v_a_3683_);
lean_dec(v_r_3666_);
v___x_3686_ = lean_box(0);
v_isShared_3687_ = v_isSharedCheck_3707_;
goto v_resetjp_3685_;
}
v_resetjp_3685_:
{
lean_object* v_zero_3688_; uint8_t v_isZero_3689_; 
v_zero_3688_ = lean_unsigned_to_nat(0u);
v_isZero_3689_ = lean_nat_dec_eq(v_a_3684_, v_zero_3688_);
if (v_isZero_3689_ == 1)
{
lean_del_object(v___x_3686_);
lean_dec(v_a_3684_);
v_r_3666_ = v_a_3683_;
goto _start;
}
else
{
lean_object* v_one_3691_; lean_object* v_n_3692_; lean_object* v___x_3693_; lean_object* v___x_3694_; lean_object* v___x_3695_; lean_object* v___x_3696_; lean_object* v___x_3697_; lean_object* v___x_3698_; lean_object* v___x_3700_; 
v_one_3691_ = lean_unsigned_to_nat(1u);
v_n_3692_ = lean_nat_sub(v_a_3684_, v_one_3691_);
lean_dec(v_a_3684_);
v___x_3693_ = lean_box(0);
v___x_3694_ = l_Lean_SourceInfo_fromRef(v___x_3693_, v_isZero_3689_);
v___x_3695_ = ((lean_object*)(l_Lean_Level_PP_Result_quote___closed__9));
v___x_3696_ = lean_unsigned_to_nat(65u);
v___x_3697_ = l_Lean_Level_PP_Result_quote(v_a_3683_, v___x_3696_);
v___x_3698_ = ((lean_object*)(l_Lean_Level_PP_Result_quote___closed__10));
lean_inc(v___x_3694_);
if (v_isShared_3687_ == 0)
{
lean_ctor_set(v___x_3686_, 1, v___x_3698_);
lean_ctor_set(v___x_3686_, 0, v___x_3694_);
v___x_3700_ = v___x_3686_;
goto v_reusejp_3699_;
}
else
{
lean_object* v_reuseFailAlloc_3706_; 
v_reuseFailAlloc_3706_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3706_, 0, v___x_3694_);
lean_ctor_set(v_reuseFailAlloc_3706_, 1, v___x_3698_);
v___x_3700_ = v_reuseFailAlloc_3706_;
goto v_reusejp_3699_;
}
v_reusejp_3699_:
{
lean_object* v___x_3701_; lean_object* v___x_3702_; lean_object* v___x_3703_; lean_object* v___x_3704_; lean_object* v___x_3705_; 
v___x_3701_ = lean_nat_add(v_n_3692_, v_one_3691_);
lean_dec(v_n_3692_);
v___x_3702_ = l_Nat_reprFast(v___x_3701_);
lean_dec(v___x_3701_);
v___x_3703_ = lean_box(2);
v___x_3704_ = l_Lean_Syntax_mkNumLit(v___x_3702_, v___x_3703_);
v___x_3705_ = l_Lean_Syntax_node3(v___x_3694_, v___x_3695_, v___x_3697_, v___x_3700_, v___x_3704_);
v_s_3669_ = v___x_3705_;
goto v___jp_3668_;
}
}
}
}
case 3:
{
lean_object* v_a_3708_; lean_object* v___x_3709_; lean_object* v___x_3710_; lean_object* v___x_3711_; lean_object* v___x_3712_; lean_object* v___x_3713_; lean_object* v___x_3714_; size_t v_sz_3715_; size_t v___x_3716_; lean_object* v___x_3717_; lean_object* v___x_3718_; lean_object* v___x_3719_; lean_object* v___x_3720_; 
v_a_3708_ = lean_ctor_get(v_r_3666_, 0);
lean_inc(v_a_3708_);
lean_dec_ref_known(v_r_3666_, 1);
v___x_3709_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__0, &l_Lean_Level_PP_Result_quote___closed__0_once, _init_l_Lean_Level_PP_Result_quote___closed__0);
v___x_3710_ = ((lean_object*)(l_Lean_Level_PP_Result_quote___closed__11));
v___x_3711_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__12, &l_Lean_Level_PP_Result_quote___closed__12_once, _init_l_Lean_Level_PP_Result_quote___closed__12);
v___x_3712_ = ((lean_object*)(l_Lean_Level_PP_Result_quote___closed__14));
v___x_3713_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__15, &l_Lean_Level_PP_Result_quote___closed__15_once, _init_l_Lean_Level_PP_Result_quote___closed__15);
v___x_3714_ = lean_array_mk(v_a_3708_);
v_sz_3715_ = lean_array_size(v___x_3714_);
v___x_3716_ = ((size_t)0ULL);
v___x_3717_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Level_PP_Result_quote_spec__0(v_sz_3715_, v___x_3716_, v___x_3714_);
v___x_3718_ = l_Array_append___redArg(v___x_3713_, v___x_3717_);
lean_dec_ref(v___x_3717_);
v___x_3719_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3719_, 0, v___x_3709_);
lean_ctor_set(v___x_3719_, 1, v___x_3712_);
lean_ctor_set(v___x_3719_, 2, v___x_3718_);
v___x_3720_ = l_Lean_Syntax_node2(v___x_3709_, v___x_3710_, v___x_3711_, v___x_3719_);
v_s_3669_ = v___x_3720_;
goto v___jp_3668_;
}
default: 
{
lean_object* v_a_3721_; lean_object* v___x_3722_; lean_object* v___x_3723_; lean_object* v___x_3724_; lean_object* v___x_3725_; lean_object* v___x_3726_; lean_object* v___x_3727_; size_t v_sz_3728_; size_t v___x_3729_; lean_object* v___x_3730_; lean_object* v___x_3731_; lean_object* v___x_3732_; lean_object* v___x_3733_; 
v_a_3721_ = lean_ctor_get(v_r_3666_, 0);
lean_inc(v_a_3721_);
lean_dec_ref_known(v_r_3666_, 1);
v___x_3722_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__0, &l_Lean_Level_PP_Result_quote___closed__0_once, _init_l_Lean_Level_PP_Result_quote___closed__0);
v___x_3723_ = ((lean_object*)(l_Lean_Level_PP_Result_quote___closed__16));
v___x_3724_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__17, &l_Lean_Level_PP_Result_quote___closed__17_once, _init_l_Lean_Level_PP_Result_quote___closed__17);
v___x_3725_ = ((lean_object*)(l_Lean_Level_PP_Result_quote___closed__14));
v___x_3726_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__15, &l_Lean_Level_PP_Result_quote___closed__15_once, _init_l_Lean_Level_PP_Result_quote___closed__15);
v___x_3727_ = lean_array_mk(v_a_3721_);
v_sz_3728_ = lean_array_size(v___x_3727_);
v___x_3729_ = ((size_t)0ULL);
v___x_3730_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Level_PP_Result_quote_spec__0(v_sz_3728_, v___x_3729_, v___x_3727_);
v___x_3731_ = l_Array_append___redArg(v___x_3726_, v___x_3730_);
lean_dec_ref(v___x_3730_);
v___x_3732_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3732_, 0, v___x_3722_);
lean_ctor_set(v___x_3732_, 1, v___x_3725_);
lean_ctor_set(v___x_3732_, 2, v___x_3731_);
v___x_3733_ = l_Lean_Syntax_node2(v___x_3722_, v___x_3723_, v___x_3724_, v___x_3732_);
v_s_3669_ = v___x_3733_;
goto v___jp_3668_;
}
}
v___jp_3668_:
{
lean_object* v___x_3670_; uint8_t v___x_3671_; 
v___x_3670_ = lean_unsigned_to_nat(0u);
v___x_3671_ = lean_nat_dec_lt(v___x_3670_, v_prec_3667_);
if (v___x_3671_ == 0)
{
return v_s_3669_;
}
else
{
lean_object* v___x_3672_; lean_object* v___x_3673_; lean_object* v___x_3674_; lean_object* v___x_3675_; lean_object* v___x_3676_; 
v___x_3672_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__0, &l_Lean_Level_PP_Result_quote___closed__0_once, _init_l_Lean_Level_PP_Result_quote___closed__0);
v___x_3673_ = ((lean_object*)(l_Lean_Level_PP_Result_quote___closed__5));
v___x_3674_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__6, &l_Lean_Level_PP_Result_quote___closed__6_once, _init_l_Lean_Level_PP_Result_quote___closed__6);
v___x_3675_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__7, &l_Lean_Level_PP_Result_quote___closed__7_once, _init_l_Lean_Level_PP_Result_quote___closed__7);
v___x_3676_ = l_Lean_Syntax_node3(v___x_3672_, v___x_3673_, v___x_3674_, v_s_3669_, v___x_3675_);
return v___x_3676_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Level_PP_Result_quote_spec__0(size_t v_sz_3734_, size_t v_i_3735_, lean_object* v_bs_3736_){
_start:
{
uint8_t v___x_3737_; 
v___x_3737_ = lean_usize_dec_lt(v_i_3735_, v_sz_3734_);
if (v___x_3737_ == 0)
{
return v_bs_3736_;
}
else
{
lean_object* v_v_3738_; lean_object* v___x_3739_; lean_object* v_bs_x27_3740_; lean_object* v___x_3741_; lean_object* v___x_3742_; size_t v___x_3743_; size_t v___x_3744_; lean_object* v___x_3745_; 
v_v_3738_ = lean_array_uget(v_bs_3736_, v_i_3735_);
v___x_3739_ = lean_unsigned_to_nat(0u);
v_bs_x27_3740_ = lean_array_uset(v_bs_3736_, v_i_3735_, v___x_3739_);
v___x_3741_ = lean_unsigned_to_nat(1024u);
v___x_3742_ = l_Lean_Level_PP_Result_quote(v_v_3738_, v___x_3741_);
v___x_3743_ = ((size_t)1ULL);
v___x_3744_ = lean_usize_add(v_i_3735_, v___x_3743_);
v___x_3745_ = lean_array_uset(v_bs_x27_3740_, v_i_3735_, v___x_3742_);
v_i_3735_ = v___x_3744_;
v_bs_3736_ = v___x_3745_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Level_PP_Result_quote_spec__0___boxed(lean_object* v_sz_3747_, lean_object* v_i_3748_, lean_object* v_bs_3749_){
_start:
{
size_t v_sz_boxed_3750_; size_t v_i_boxed_3751_; lean_object* v_res_3752_; 
v_sz_boxed_3750_ = lean_unbox_usize(v_sz_3747_);
lean_dec(v_sz_3747_);
v_i_boxed_3751_ = lean_unbox_usize(v_i_3748_);
lean_dec(v_i_3748_);
v_res_3752_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Level_PP_Result_quote_spec__0(v_sz_boxed_3750_, v_i_boxed_3751_, v_bs_3749_);
return v_res_3752_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_quote___boxed(lean_object* v_r_3753_, lean_object* v_prec_3754_){
_start:
{
lean_object* v_res_3755_; 
v_res_3755_ = l_Lean_Level_PP_Result_quote(v_r_3753_, v_prec_3754_);
lean_dec(v_prec_3754_);
return v_res_3755_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_format(lean_object* v_u_3756_, uint8_t v_mvars_3757_, lean_object* v_lIndex_x3f_3758_){
_start:
{
lean_object* v___x_3759_; lean_object* v___x_3760_; uint8_t v___x_3761_; lean_object* v___x_3762_; 
v___x_3759_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3759_, 0, v_lIndex_x3f_3758_);
lean_ctor_set_uint8(v___x_3759_, sizeof(void*)*1, v_mvars_3757_);
v___x_3760_ = l_Lean_Level_PP_toResult(v_u_3756_, v___x_3759_);
lean_dec_ref_known(v___x_3759_, 1);
v___x_3761_ = 1;
v___x_3762_ = l_Lean_Level_PP_Result_format(v___x_3760_, v___x_3761_);
return v___x_3762_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_format___boxed(lean_object* v_u_3763_, lean_object* v_mvars_3764_, lean_object* v_lIndex_x3f_3765_){
_start:
{
uint8_t v_mvars_boxed_3766_; lean_object* v_res_3767_; 
v_mvars_boxed_3766_ = lean_unbox(v_mvars_3764_);
v_res_3767_ = l_Lean_Level_format(v_u_3763_, v_mvars_boxed_3766_, v_lIndex_x3f_3765_);
return v_res_3767_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_instToFormat___lam__0(lean_object* v_x_3768_){
_start:
{
lean_object* v___x_3769_; 
v___x_3769_ = lean_box(0);
return v___x_3769_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_instToFormat___lam__0___boxed(lean_object* v_x_3770_){
_start:
{
lean_object* v_res_3771_; 
v_res_3771_ = l_Lean_Level_instToFormat___lam__0(v_x_3770_);
lean_dec(v_x_3770_);
return v_res_3771_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_instToFormat___lam__1(lean_object* v___f_3772_, lean_object* v_u_3773_){
_start:
{
uint8_t v___x_3774_; lean_object* v___x_3775_; 
v___x_3774_ = 1;
v___x_3775_ = l_Lean_Level_format(v_u_3773_, v___x_3774_, v___f_3772_);
return v___x_3775_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_instToString___lam__1(lean_object* v___f_3780_, lean_object* v_u_3781_){
_start:
{
uint8_t v___x_3782_; lean_object* v___x_3783_; lean_object* v___x_3784_; lean_object* v___x_3785_; lean_object* v___x_3786_; 
v___x_3782_ = 1;
v___x_3783_ = l_Lean_Level_format(v_u_3781_, v___x_3782_, v___f_3780_);
v___x_3784_ = l_Std_Format_defWidth;
v___x_3785_ = lean_unsigned_to_nat(0u);
v___x_3786_ = l_Std_Format_pretty(v___x_3783_, v___x_3784_, v___x_3785_, v___x_3785_);
return v___x_3786_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_quote(lean_object* v_u_3790_, lean_object* v_prec_3791_, uint8_t v_mvars_3792_, lean_object* v_lIndex_x3f_3793_){
_start:
{
lean_object* v___x_3794_; lean_object* v___x_3795_; lean_object* v___x_3796_; 
v___x_3794_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3794_, 0, v_lIndex_x3f_3793_);
lean_ctor_set_uint8(v___x_3794_, sizeof(void*)*1, v_mvars_3792_);
v___x_3795_ = l_Lean_Level_PP_toResult(v_u_3790_, v___x_3794_);
lean_dec_ref_known(v___x_3794_, 1);
v___x_3796_ = l_Lean_Level_PP_Result_quote(v___x_3795_, v_prec_3791_);
return v___x_3796_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_quote___boxed(lean_object* v_u_3797_, lean_object* v_prec_3798_, lean_object* v_mvars_3799_, lean_object* v_lIndex_x3f_3800_){
_start:
{
uint8_t v_mvars_boxed_3801_; lean_object* v_res_3802_; 
v_mvars_boxed_3801_ = lean_unbox(v_mvars_3799_);
v_res_3802_ = l_Lean_Level_quote(v_u_3797_, v_prec_3798_, v_mvars_boxed_3801_, v_lIndex_x3f_3800_);
lean_dec(v_prec_3798_);
return v_res_3802_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_instQuoteMkStr1___lam__1(lean_object* v___f_3803_, lean_object* v_u_3804_){
_start:
{
lean_object* v___x_3805_; uint8_t v___x_3806_; lean_object* v___x_3807_; 
v___x_3805_ = lean_unsigned_to_nat(0u);
v___x_3806_ = 1;
v___x_3807_ = l_Lean_Level_quote(v_u_3804_, v___x_3805_, v___x_3806_, v___f_3803_);
return v___x_3807_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0(lean_object* v_u_3811_, lean_object* v_v_3812_){
_start:
{
uint8_t v___y_3814_; uint8_t v___x_3819_; 
v___x_3819_ = l_Lean_Level_isExplicit(v_v_3812_);
if (v___x_3819_ == 0)
{
v___y_3814_ = v___x_3819_;
goto v___jp_3813_;
}
else
{
lean_object* v___x_3820_; lean_object* v___x_3821_; uint8_t v___x_3822_; 
v___x_3820_ = l_Lean_Level_getOffset(v_v_3812_);
v___x_3821_ = l_Lean_Level_getOffset(v_u_3811_);
v___x_3822_ = lean_nat_dec_le(v___x_3820_, v___x_3821_);
lean_dec(v___x_3821_);
lean_dec(v___x_3820_);
if (v___x_3822_ == 0)
{
v___y_3814_ = v___x_3822_;
goto v___jp_3813_;
}
else
{
return v___x_3819_;
}
}
v___jp_3813_:
{
if (lean_obj_tag(v_u_3811_) == 2)
{
lean_object* v_a_3815_; lean_object* v_a_3816_; uint8_t v___x_3817_; 
v_a_3815_ = lean_ctor_get(v_u_3811_, 0);
v_a_3816_ = lean_ctor_get(v_u_3811_, 1);
v___x_3817_ = lean_level_eq(v_v_3812_, v_a_3815_);
if (v___x_3817_ == 0)
{
uint8_t v___x_3818_; 
v___x_3818_ = lean_level_eq(v_v_3812_, v_a_3816_);
return v___x_3818_;
}
else
{
return v___x_3817_;
}
}
else
{
return v___y_3814_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0___boxed(lean_object* v_u_3823_, lean_object* v_v_3824_){
_start:
{
uint8_t v_res_3825_; lean_object* v_r_3826_; 
v_res_3825_ = l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0(v_u_3823_, v_v_3824_);
lean_dec(v_v_3824_);
lean_dec(v_u_3823_);
v_r_3826_ = lean_box(v_res_3825_);
return v_r_3826_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_mkLevelMaxCore(lean_object* v_u_3827_, lean_object* v_v_3828_, lean_object* v_elseK_3829_){
_start:
{
uint8_t v___x_3830_; 
v___x_3830_ = lean_level_eq(v_u_3827_, v_v_3828_);
if (v___x_3830_ == 0)
{
uint8_t v___x_3831_; 
v___x_3831_ = l_Lean_Level_isZero(v_u_3827_);
if (v___x_3831_ == 0)
{
uint8_t v___x_3832_; 
v___x_3832_ = l_Lean_Level_isZero(v_v_3828_);
if (v___x_3832_ == 0)
{
uint8_t v___x_3833_; 
v___x_3833_ = l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0(v_u_3827_, v_v_3828_);
if (v___x_3833_ == 0)
{
uint8_t v___x_3834_; 
v___x_3834_ = l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0(v_v_3828_, v_u_3827_);
if (v___x_3834_ == 0)
{
lean_object* v___x_3835_; lean_object* v___x_3836_; uint8_t v___x_3837_; 
v___x_3835_ = l_Lean_Level_getLevelOffset(v_u_3827_);
v___x_3836_ = l_Lean_Level_getLevelOffset(v_v_3828_);
v___x_3837_ = lean_level_eq(v___x_3835_, v___x_3836_);
lean_dec(v___x_3836_);
lean_dec(v___x_3835_);
if (v___x_3837_ == 0)
{
lean_object* v___x_3838_; lean_object* v___x_3839_; 
v___x_3838_ = lean_box(0);
v___x_3839_ = lean_apply_1(v_elseK_3829_, v___x_3838_);
return v___x_3839_;
}
else
{
lean_object* v___x_3840_; lean_object* v___x_3841_; uint8_t v___x_3842_; 
lean_dec_ref(v_elseK_3829_);
v___x_3840_ = l_Lean_Level_getOffset(v_v_3828_);
v___x_3841_ = l_Lean_Level_getOffset(v_u_3827_);
v___x_3842_ = lean_nat_dec_le(v___x_3840_, v___x_3841_);
lean_dec(v___x_3841_);
lean_dec(v___x_3840_);
if (v___x_3842_ == 0)
{
lean_inc(v_v_3828_);
return v_v_3828_;
}
else
{
lean_inc(v_u_3827_);
return v_u_3827_;
}
}
}
else
{
lean_dec_ref(v_elseK_3829_);
lean_inc(v_v_3828_);
return v_v_3828_;
}
}
else
{
lean_dec_ref(v_elseK_3829_);
lean_inc(v_u_3827_);
return v_u_3827_;
}
}
else
{
lean_dec_ref(v_elseK_3829_);
lean_inc(v_u_3827_);
return v_u_3827_;
}
}
else
{
lean_dec_ref(v_elseK_3829_);
lean_inc(v_v_3828_);
return v_v_3828_;
}
}
else
{
lean_dec_ref(v_elseK_3829_);
lean_inc(v_u_3827_);
return v_u_3827_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_mkLevelMaxCore___boxed(lean_object* v_u_3843_, lean_object* v_v_3844_, lean_object* v_elseK_3845_){
_start:
{
lean_object* v_res_3846_; 
v_res_3846_ = l___private_Lean_Level_0__Lean_mkLevelMaxCore(v_u_3843_, v_v_3844_, v_elseK_3845_);
lean_dec(v_v_3844_);
lean_dec(v_u_3843_);
return v_res_3846_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLevelMax_x27(lean_object* v_u_3847_, lean_object* v_v_3848_){
_start:
{
uint8_t v___x_3849_; 
v___x_3849_ = lean_level_eq(v_u_3847_, v_v_3848_);
if (v___x_3849_ == 0)
{
uint8_t v___x_3850_; 
v___x_3850_ = l_Lean_Level_isZero(v_u_3847_);
if (v___x_3850_ == 0)
{
uint8_t v___x_3851_; 
v___x_3851_ = l_Lean_Level_isZero(v_v_3848_);
if (v___x_3851_ == 0)
{
uint8_t v___x_3852_; 
v___x_3852_ = l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0(v_u_3847_, v_v_3848_);
if (v___x_3852_ == 0)
{
uint8_t v___x_3853_; 
v___x_3853_ = l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0(v_v_3848_, v_u_3847_);
if (v___x_3853_ == 0)
{
lean_object* v___x_3854_; lean_object* v___x_3855_; uint8_t v___x_3856_; 
v___x_3854_ = l_Lean_Level_getLevelOffset(v_u_3847_);
v___x_3855_ = l_Lean_Level_getLevelOffset(v_v_3848_);
v___x_3856_ = lean_level_eq(v___x_3854_, v___x_3855_);
lean_dec(v___x_3855_);
lean_dec(v___x_3854_);
if (v___x_3856_ == 0)
{
lean_object* v___x_3857_; 
v___x_3857_ = l_Lean_Level_max___override(v_u_3847_, v_v_3848_);
return v___x_3857_;
}
else
{
lean_object* v___x_3858_; lean_object* v___x_3859_; uint8_t v___x_3860_; 
v___x_3858_ = l_Lean_Level_getOffset(v_v_3848_);
v___x_3859_ = l_Lean_Level_getOffset(v_u_3847_);
v___x_3860_ = lean_nat_dec_le(v___x_3858_, v___x_3859_);
lean_dec(v___x_3859_);
lean_dec(v___x_3858_);
if (v___x_3860_ == 0)
{
lean_dec(v_u_3847_);
return v_v_3848_;
}
else
{
lean_dec(v_v_3848_);
return v_u_3847_;
}
}
}
else
{
lean_dec(v_u_3847_);
return v_v_3848_;
}
}
else
{
lean_dec(v_v_3848_);
return v_u_3847_;
}
}
else
{
lean_dec(v_v_3848_);
return v_u_3847_;
}
}
else
{
lean_dec(v_u_3847_);
return v_v_3848_;
}
}
else
{
lean_dec(v_v_3848_);
return v_u_3847_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_simpLevelMax_x27(lean_object* v_u_3861_, lean_object* v_v_3862_, lean_object* v_d_3863_){
_start:
{
uint8_t v___x_3864_; 
v___x_3864_ = lean_level_eq(v_u_3861_, v_v_3862_);
if (v___x_3864_ == 0)
{
uint8_t v___x_3865_; 
v___x_3865_ = l_Lean_Level_isZero(v_u_3861_);
if (v___x_3865_ == 0)
{
uint8_t v___x_3866_; 
v___x_3866_ = l_Lean_Level_isZero(v_v_3862_);
if (v___x_3866_ == 0)
{
uint8_t v___x_3867_; 
v___x_3867_ = l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0(v_u_3861_, v_v_3862_);
if (v___x_3867_ == 0)
{
uint8_t v___x_3868_; 
v___x_3868_ = l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0(v_v_3862_, v_u_3861_);
if (v___x_3868_ == 0)
{
lean_object* v___x_3869_; lean_object* v___x_3870_; uint8_t v___x_3871_; 
v___x_3869_ = l_Lean_Level_getLevelOffset(v_u_3861_);
v___x_3870_ = l_Lean_Level_getLevelOffset(v_v_3862_);
v___x_3871_ = lean_level_eq(v___x_3869_, v___x_3870_);
lean_dec(v___x_3870_);
lean_dec(v___x_3869_);
if (v___x_3871_ == 0)
{
lean_inc(v_d_3863_);
return v_d_3863_;
}
else
{
lean_object* v___x_3872_; lean_object* v___x_3873_; uint8_t v___x_3874_; 
v___x_3872_ = l_Lean_Level_getOffset(v_v_3862_);
v___x_3873_ = l_Lean_Level_getOffset(v_u_3861_);
v___x_3874_ = lean_nat_dec_le(v___x_3872_, v___x_3873_);
lean_dec(v___x_3873_);
lean_dec(v___x_3872_);
if (v___x_3874_ == 0)
{
lean_inc(v_v_3862_);
return v_v_3862_;
}
else
{
lean_inc(v_u_3861_);
return v_u_3861_;
}
}
}
else
{
lean_inc(v_v_3862_);
return v_v_3862_;
}
}
else
{
lean_inc(v_u_3861_);
return v_u_3861_;
}
}
else
{
lean_inc(v_u_3861_);
return v_u_3861_;
}
}
else
{
lean_inc(v_v_3862_);
return v_v_3862_;
}
}
else
{
lean_inc(v_u_3861_);
return v_u_3861_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_simpLevelMax_x27___boxed(lean_object* v_u_3875_, lean_object* v_v_3876_, lean_object* v_d_3877_){
_start:
{
lean_object* v_res_3878_; 
v_res_3878_ = l_Lean_simpLevelMax_x27(v_u_3875_, v_v_3876_, v_d_3877_);
lean_dec(v_d_3877_);
lean_dec(v_v_3876_);
lean_dec(v_u_3875_);
return v_res_3878_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_mkLevelIMaxCore(lean_object* v_u_3879_, lean_object* v_v_3880_, lean_object* v_elseK_3881_){
_start:
{
uint8_t v___x_3882_; 
v___x_3882_ = l_Lean_Level_isNeverZero(v_v_3880_);
if (v___x_3882_ == 0)
{
uint8_t v___x_3883_; 
v___x_3883_ = l_Lean_Level_isZero(v_v_3880_);
if (v___x_3883_ == 0)
{
uint8_t v___x_3884_; 
v___x_3884_ = l_Lean_Level_isZero(v_u_3879_);
if (v___x_3884_ == 0)
{
uint8_t v___x_3885_; 
v___x_3885_ = lean_level_eq(v_u_3879_, v_v_3880_);
lean_dec(v_v_3880_);
if (v___x_3885_ == 0)
{
lean_object* v___x_3886_; lean_object* v___x_3887_; 
lean_dec(v_u_3879_);
v___x_3886_ = lean_box(0);
v___x_3887_ = lean_apply_1(v_elseK_3881_, v___x_3886_);
return v___x_3887_;
}
else
{
lean_dec_ref(v_elseK_3881_);
return v_u_3879_;
}
}
else
{
lean_dec_ref(v_elseK_3881_);
lean_dec(v_u_3879_);
return v_v_3880_;
}
}
else
{
lean_dec_ref(v_elseK_3881_);
lean_dec(v_u_3879_);
return v_v_3880_;
}
}
else
{
lean_object* v___x_3888_; 
lean_dec_ref(v_elseK_3881_);
v___x_3888_ = l_Lean_mkLevelMax_x27(v_u_3879_, v_v_3880_);
return v___x_3888_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkLevelIMax_x27(lean_object* v_u_3889_, lean_object* v_v_3890_){
_start:
{
uint8_t v___x_3891_; 
v___x_3891_ = l_Lean_Level_isNeverZero(v_v_3890_);
if (v___x_3891_ == 0)
{
uint8_t v___x_3892_; 
v___x_3892_ = l_Lean_Level_isZero(v_v_3890_);
if (v___x_3892_ == 0)
{
uint8_t v___x_3893_; 
v___x_3893_ = l_Lean_Level_isZero(v_u_3889_);
if (v___x_3893_ == 0)
{
uint8_t v___x_3894_; 
v___x_3894_ = lean_level_eq(v_u_3889_, v_v_3890_);
if (v___x_3894_ == 0)
{
lean_object* v___x_3895_; 
v___x_3895_ = l_Lean_Level_imax___override(v_u_3889_, v_v_3890_);
return v___x_3895_;
}
else
{
lean_dec(v_v_3890_);
return v_u_3889_;
}
}
else
{
lean_dec(v_u_3889_);
return v_v_3890_;
}
}
else
{
lean_dec(v_u_3889_);
return v_v_3890_;
}
}
else
{
lean_object* v___x_3896_; 
v___x_3896_ = l_Lean_mkLevelMax_x27(v_u_3889_, v_v_3890_);
return v___x_3896_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_simpLevelIMax_x27(lean_object* v_u_3897_, lean_object* v_v_3898_, lean_object* v_d_3899_){
_start:
{
uint8_t v___x_3900_; 
v___x_3900_ = l_Lean_Level_isNeverZero(v_v_3898_);
if (v___x_3900_ == 0)
{
uint8_t v___x_3901_; 
v___x_3901_ = l_Lean_Level_isZero(v_v_3898_);
if (v___x_3901_ == 0)
{
uint8_t v___x_3902_; 
v___x_3902_ = l_Lean_Level_isZero(v_u_3897_);
if (v___x_3902_ == 0)
{
uint8_t v___x_3903_; 
v___x_3903_ = lean_level_eq(v_u_3897_, v_v_3898_);
lean_dec(v_v_3898_);
if (v___x_3903_ == 0)
{
lean_dec(v_u_3897_);
lean_inc(v_d_3899_);
return v_d_3899_;
}
else
{
return v_u_3897_;
}
}
else
{
lean_dec(v_u_3897_);
return v_v_3898_;
}
}
else
{
lean_dec(v_u_3897_);
return v_v_3898_;
}
}
else
{
lean_object* v___x_3904_; 
v___x_3904_ = l_Lean_mkLevelMax_x27(v_u_3897_, v_v_3898_);
return v___x_3904_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_simpLevelIMax_x27___boxed(lean_object* v_u_3905_, lean_object* v_v_3906_, lean_object* v_d_3907_){
_start:
{
lean_object* v_res_3908_; 
v_res_3908_ = l_Lean_simpLevelIMax_x27(v_u_3905_, v_v_3906_, v_d_3907_);
lean_dec(v_d_3907_);
return v_res_3908_;
}
}
static lean_object* _init_l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl___closed__2(void){
_start:
{
lean_object* v___x_3911_; lean_object* v___x_3912_; lean_object* v___x_3913_; lean_object* v___x_3914_; lean_object* v___x_3915_; lean_object* v___x_3916_; 
v___x_3911_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl___closed__1));
v___x_3912_ = lean_unsigned_to_nat(14u);
v___x_3913_ = lean_unsigned_to_nat(738u);
v___x_3914_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl___closed__0));
v___x_3915_ = ((lean_object*)(l_Lean_Level_mvarId_x21___closed__0));
v___x_3916_ = l_mkPanicMessageWithDecl(v___x_3915_, v___x_3914_, v___x_3913_, v___x_3912_, v___x_3911_);
return v___x_3916_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl(lean_object* v_lvl_3917_, lean_object* v_newLvl_3918_){
_start:
{
if (lean_obj_tag(v_lvl_3917_) == 1)
{
lean_object* v_a_3919_; size_t v___x_3920_; size_t v___x_3921_; uint8_t v___x_3922_; 
v_a_3919_ = lean_ctor_get(v_lvl_3917_, 0);
v___x_3920_ = lean_ptr_addr(v_a_3919_);
v___x_3921_ = lean_ptr_addr(v_newLvl_3918_);
v___x_3922_ = lean_usize_dec_eq(v___x_3920_, v___x_3921_);
if (v___x_3922_ == 0)
{
lean_object* v___x_3923_; 
v___x_3923_ = l_Lean_Level_succ___override(v_newLvl_3918_);
return v___x_3923_;
}
else
{
lean_dec(v_newLvl_3918_);
lean_inc_ref(v_lvl_3917_);
return v_lvl_3917_;
}
}
else
{
lean_object* v___x_3924_; lean_object* v___x_3925_; lean_object* v___x_3926_; 
lean_dec(v_newLvl_3918_);
v___x_3924_ = lean_box(0);
v___x_3925_ = lean_obj_once(&l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl___closed__2, &l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl___closed__2_once, _init_l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl___closed__2);
v___x_3926_ = l_panic___redArg(v___x_3924_, v___x_3925_);
return v___x_3926_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl___boxed(lean_object* v_lvl_3927_, lean_object* v_newLvl_3928_){
_start:
{
lean_object* v_res_3929_; 
v_res_3929_ = l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl(v_lvl_3927_, v_newLvl_3928_);
lean_dec(v_lvl_3927_);
return v_res_3929_;
}
}
static lean_object* _init_l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl___closed__2(void){
_start:
{
lean_object* v___x_3932_; lean_object* v___x_3933_; lean_object* v___x_3934_; lean_object* v___x_3935_; lean_object* v___x_3936_; lean_object* v___x_3937_; 
v___x_3932_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl___closed__1));
v___x_3933_ = lean_unsigned_to_nat(19u);
v___x_3934_ = lean_unsigned_to_nat(749u);
v___x_3935_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl___closed__0));
v___x_3936_ = ((lean_object*)(l_Lean_Level_mvarId_x21___closed__0));
v___x_3937_ = l_mkPanicMessageWithDecl(v___x_3936_, v___x_3935_, v___x_3934_, v___x_3933_, v___x_3932_);
return v___x_3937_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl(lean_object* v_lvl_3938_, lean_object* v_newLhs_3939_, lean_object* v_newRhs_3940_){
_start:
{
if (lean_obj_tag(v_lvl_3938_) == 2)
{
lean_object* v_a_3941_; lean_object* v_a_3942_; size_t v___x_3943_; size_t v___x_3944_; uint8_t v___x_3945_; 
v_a_3941_ = lean_ctor_get(v_lvl_3938_, 0);
v_a_3942_ = lean_ctor_get(v_lvl_3938_, 1);
v___x_3943_ = lean_ptr_addr(v_a_3941_);
v___x_3944_ = lean_ptr_addr(v_newLhs_3939_);
v___x_3945_ = lean_usize_dec_eq(v___x_3943_, v___x_3944_);
if (v___x_3945_ == 0)
{
lean_object* v___x_3946_; 
v___x_3946_ = l_Lean_mkLevelMax_x27(v_newLhs_3939_, v_newRhs_3940_);
return v___x_3946_;
}
else
{
size_t v___x_3947_; size_t v___x_3948_; uint8_t v___x_3949_; 
v___x_3947_ = lean_ptr_addr(v_a_3942_);
v___x_3948_ = lean_ptr_addr(v_newRhs_3940_);
v___x_3949_ = lean_usize_dec_eq(v___x_3947_, v___x_3948_);
if (v___x_3949_ == 0)
{
lean_object* v___x_3950_; 
v___x_3950_ = l_Lean_mkLevelMax_x27(v_newLhs_3939_, v_newRhs_3940_);
return v___x_3950_;
}
else
{
lean_object* v___x_3951_; 
v___x_3951_ = l_Lean_simpLevelMax_x27(v_newLhs_3939_, v_newRhs_3940_, v_lvl_3938_);
lean_dec(v_newRhs_3940_);
lean_dec(v_newLhs_3939_);
return v___x_3951_;
}
}
}
else
{
lean_object* v___x_3952_; lean_object* v___x_3953_; lean_object* v___x_3954_; 
lean_dec(v_newRhs_3940_);
lean_dec(v_newLhs_3939_);
v___x_3952_ = lean_box(0);
v___x_3953_ = lean_obj_once(&l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl___closed__2, &l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl___closed__2_once, _init_l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl___closed__2);
v___x_3954_ = l_panic___redArg(v___x_3952_, v___x_3953_);
return v___x_3954_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl___boxed(lean_object* v_lvl_3955_, lean_object* v_newLhs_3956_, lean_object* v_newRhs_3957_){
_start:
{
lean_object* v_res_3958_; 
v_res_3958_ = l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl(v_lvl_3955_, v_newLhs_3956_, v_newRhs_3957_);
lean_dec(v_lvl_3955_);
return v_res_3958_;
}
}
static lean_object* _init_l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl___closed__2(void){
_start:
{
lean_object* v___x_3961_; lean_object* v___x_3962_; lean_object* v___x_3963_; lean_object* v___x_3964_; lean_object* v___x_3965_; lean_object* v___x_3966_; 
v___x_3961_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl___closed__1));
v___x_3962_ = lean_unsigned_to_nat(20u);
v___x_3963_ = lean_unsigned_to_nat(760u);
v___x_3964_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl___closed__0));
v___x_3965_ = ((lean_object*)(l_Lean_Level_mvarId_x21___closed__0));
v___x_3966_ = l_mkPanicMessageWithDecl(v___x_3965_, v___x_3964_, v___x_3963_, v___x_3962_, v___x_3961_);
return v___x_3966_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl(lean_object* v_lvl_3967_, lean_object* v_newLhs_3968_, lean_object* v_newRhs_3969_){
_start:
{
if (lean_obj_tag(v_lvl_3967_) == 3)
{
lean_object* v_a_3970_; lean_object* v_a_3971_; size_t v___x_3972_; size_t v___x_3973_; uint8_t v___x_3974_; 
v_a_3970_ = lean_ctor_get(v_lvl_3967_, 0);
v_a_3971_ = lean_ctor_get(v_lvl_3967_, 1);
v___x_3972_ = lean_ptr_addr(v_a_3970_);
v___x_3973_ = lean_ptr_addr(v_newLhs_3968_);
v___x_3974_ = lean_usize_dec_eq(v___x_3972_, v___x_3973_);
if (v___x_3974_ == 0)
{
lean_object* v___x_3975_; 
v___x_3975_ = l_Lean_mkLevelIMax_x27(v_newLhs_3968_, v_newRhs_3969_);
return v___x_3975_;
}
else
{
size_t v___x_3976_; size_t v___x_3977_; uint8_t v___x_3978_; 
v___x_3976_ = lean_ptr_addr(v_a_3971_);
v___x_3977_ = lean_ptr_addr(v_newRhs_3969_);
v___x_3978_ = lean_usize_dec_eq(v___x_3976_, v___x_3977_);
if (v___x_3978_ == 0)
{
lean_object* v___x_3979_; 
v___x_3979_ = l_Lean_mkLevelIMax_x27(v_newLhs_3968_, v_newRhs_3969_);
return v___x_3979_;
}
else
{
lean_object* v___x_3980_; 
v___x_3980_ = l_Lean_simpLevelIMax_x27(v_newLhs_3968_, v_newRhs_3969_, v_lvl_3967_);
return v___x_3980_;
}
}
}
else
{
lean_object* v___x_3981_; lean_object* v___x_3982_; lean_object* v___x_3983_; 
lean_dec(v_newRhs_3969_);
lean_dec(v_newLhs_3968_);
v___x_3981_ = lean_box(0);
v___x_3982_ = lean_obj_once(&l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl___closed__2, &l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl___closed__2_once, _init_l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl___closed__2);
v___x_3983_ = l_panic___redArg(v___x_3981_, v___x_3982_);
return v___x_3983_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl___boxed(lean_object* v_lvl_3984_, lean_object* v_newLhs_3985_, lean_object* v_newRhs_3986_){
_start:
{
lean_object* v_res_3987_; 
v_res_3987_ = l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl(v_lvl_3984_, v_newLhs_3985_, v_newRhs_3986_);
lean_dec(v_lvl_3984_);
return v_res_3987_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_mkNaryMax(lean_object* v_x_3988_){
_start:
{
if (lean_obj_tag(v_x_3988_) == 0)
{
lean_object* v___x_3989_; 
v___x_3989_ = lean_box(0);
return v___x_3989_;
}
else
{
lean_object* v_tail_3990_; 
v_tail_3990_ = lean_ctor_get(v_x_3988_, 1);
if (lean_obj_tag(v_tail_3990_) == 0)
{
lean_object* v_head_3991_; 
v_head_3991_ = lean_ctor_get(v_x_3988_, 0);
lean_inc(v_head_3991_);
lean_dec_ref_known(v_x_3988_, 2);
return v_head_3991_;
}
else
{
lean_object* v_head_3992_; lean_object* v___x_3993_; lean_object* v___x_3994_; 
lean_inc(v_tail_3990_);
v_head_3992_ = lean_ctor_get(v_x_3988_, 0);
lean_inc(v_head_3992_);
lean_dec_ref_known(v_x_3988_, 2);
v___x_3993_ = l_Lean_Level_mkNaryMax(v_tail_3990_);
v___x_3994_ = l_Lean_mkLevelMax_x27(v_head_3992_, v___x_3993_);
return v___x_3994_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_substParams_go(lean_object* v_s_3995_, lean_object* v_u_3996_){
_start:
{
switch(lean_obj_tag(v_u_3996_))
{
case 1:
{
lean_object* v_a_3997_; uint8_t v___x_3998_; 
v_a_3997_ = lean_ctor_get(v_u_3996_, 0);
v___x_3998_ = l_Lean_Level_hasParam(v_u_3996_);
if (v___x_3998_ == 0)
{
lean_dec_ref(v_s_3995_);
return v_u_3996_;
}
else
{
lean_object* v___x_3999_; size_t v___x_4000_; size_t v___x_4001_; uint8_t v___x_4002_; 
lean_inc(v_a_3997_);
v___x_3999_ = l___private_Lean_Level_0__Lean_Level_substParams_go(v_s_3995_, v_a_3997_);
v___x_4000_ = lean_ptr_addr(v_a_3997_);
v___x_4001_ = lean_ptr_addr(v___x_3999_);
v___x_4002_ = lean_usize_dec_eq(v___x_4000_, v___x_4001_);
if (v___x_4002_ == 0)
{
lean_object* v___x_4003_; 
lean_dec_ref_known(v_u_3996_, 1);
v___x_4003_ = l_Lean_Level_succ___override(v___x_3999_);
return v___x_4003_;
}
else
{
lean_dec(v___x_3999_);
return v_u_3996_;
}
}
}
case 2:
{
lean_object* v_a_4004_; lean_object* v_a_4005_; uint8_t v___x_4006_; 
v_a_4004_ = lean_ctor_get(v_u_3996_, 0);
v_a_4005_ = lean_ctor_get(v_u_3996_, 1);
v___x_4006_ = l_Lean_Level_hasParam(v_u_3996_);
if (v___x_4006_ == 0)
{
lean_dec_ref(v_s_3995_);
return v_u_3996_;
}
else
{
lean_object* v___x_4007_; lean_object* v___x_4008_; size_t v___x_4009_; size_t v___x_4010_; uint8_t v___x_4011_; 
lean_inc(v_a_4004_);
lean_inc_ref(v_s_3995_);
v___x_4007_ = l___private_Lean_Level_0__Lean_Level_substParams_go(v_s_3995_, v_a_4004_);
lean_inc(v_a_4005_);
v___x_4008_ = l___private_Lean_Level_0__Lean_Level_substParams_go(v_s_3995_, v_a_4005_);
v___x_4009_ = lean_ptr_addr(v_a_4004_);
v___x_4010_ = lean_ptr_addr(v___x_4007_);
v___x_4011_ = lean_usize_dec_eq(v___x_4009_, v___x_4010_);
if (v___x_4011_ == 0)
{
lean_object* v___x_4012_; 
lean_dec_ref_known(v_u_3996_, 2);
v___x_4012_ = l_Lean_mkLevelMax_x27(v___x_4007_, v___x_4008_);
return v___x_4012_;
}
else
{
size_t v___x_4013_; size_t v___x_4014_; uint8_t v___x_4015_; 
v___x_4013_ = lean_ptr_addr(v_a_4005_);
v___x_4014_ = lean_ptr_addr(v___x_4008_);
v___x_4015_ = lean_usize_dec_eq(v___x_4013_, v___x_4014_);
if (v___x_4015_ == 0)
{
lean_object* v___x_4016_; 
lean_dec_ref_known(v_u_3996_, 2);
v___x_4016_ = l_Lean_mkLevelMax_x27(v___x_4007_, v___x_4008_);
return v___x_4016_;
}
else
{
lean_object* v___x_4017_; 
v___x_4017_ = l_Lean_simpLevelMax_x27(v___x_4007_, v___x_4008_, v_u_3996_);
lean_dec_ref_known(v_u_3996_, 2);
lean_dec(v___x_4008_);
lean_dec(v___x_4007_);
return v___x_4017_;
}
}
}
}
case 3:
{
lean_object* v_a_4018_; lean_object* v_a_4019_; uint8_t v___x_4020_; 
v_a_4018_ = lean_ctor_get(v_u_3996_, 0);
v_a_4019_ = lean_ctor_get(v_u_3996_, 1);
v___x_4020_ = l_Lean_Level_hasParam(v_u_3996_);
if (v___x_4020_ == 0)
{
lean_dec_ref(v_s_3995_);
return v_u_3996_;
}
else
{
lean_object* v___x_4021_; lean_object* v___x_4022_; size_t v___x_4023_; size_t v___x_4024_; uint8_t v___x_4025_; 
lean_inc(v_a_4018_);
lean_inc_ref(v_s_3995_);
v___x_4021_ = l___private_Lean_Level_0__Lean_Level_substParams_go(v_s_3995_, v_a_4018_);
lean_inc(v_a_4019_);
v___x_4022_ = l___private_Lean_Level_0__Lean_Level_substParams_go(v_s_3995_, v_a_4019_);
v___x_4023_ = lean_ptr_addr(v_a_4018_);
v___x_4024_ = lean_ptr_addr(v___x_4021_);
v___x_4025_ = lean_usize_dec_eq(v___x_4023_, v___x_4024_);
if (v___x_4025_ == 0)
{
lean_object* v___x_4026_; 
lean_dec_ref_known(v_u_3996_, 2);
v___x_4026_ = l_Lean_mkLevelIMax_x27(v___x_4021_, v___x_4022_);
return v___x_4026_;
}
else
{
size_t v___x_4027_; size_t v___x_4028_; uint8_t v___x_4029_; 
v___x_4027_ = lean_ptr_addr(v_a_4019_);
v___x_4028_ = lean_ptr_addr(v___x_4022_);
v___x_4029_ = lean_usize_dec_eq(v___x_4027_, v___x_4028_);
if (v___x_4029_ == 0)
{
lean_object* v___x_4030_; 
lean_dec_ref_known(v_u_3996_, 2);
v___x_4030_ = l_Lean_mkLevelIMax_x27(v___x_4021_, v___x_4022_);
return v___x_4030_;
}
else
{
lean_object* v___x_4031_; 
v___x_4031_ = l_Lean_simpLevelIMax_x27(v___x_4021_, v___x_4022_, v_u_3996_);
lean_dec_ref_known(v_u_3996_, 2);
return v___x_4031_;
}
}
}
}
case 4:
{
lean_object* v_a_4032_; lean_object* v___x_4033_; 
v_a_4032_ = lean_ctor_get(v_u_3996_, 0);
lean_inc(v_a_4032_);
v___x_4033_ = lean_apply_1(v_s_3995_, v_a_4032_);
if (lean_obj_tag(v___x_4033_) == 0)
{
return v_u_3996_;
}
else
{
lean_object* v_val_4034_; 
lean_dec_ref_known(v_u_3996_, 1);
v_val_4034_ = lean_ctor_get(v___x_4033_, 0);
lean_inc(v_val_4034_);
lean_dec_ref_known(v___x_4033_, 1);
return v_val_4034_;
}
}
default: 
{
lean_dec_ref(v_s_3995_);
return v_u_3996_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_substParams(lean_object* v_u_4035_, lean_object* v_s_4036_){
_start:
{
lean_object* v___x_4037_; 
v___x_4037_ = l___private_Lean_Level_0__Lean_Level_substParams_go(v_s_4036_, v_u_4035_);
return v___x_4037_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_getParamSubst(lean_object* v_x_4038_, lean_object* v_x_4039_, lean_object* v_x_4040_){
_start:
{
if (lean_obj_tag(v_x_4038_) == 1)
{
if (lean_obj_tag(v_x_4039_) == 1)
{
lean_object* v_head_4041_; lean_object* v_tail_4042_; lean_object* v_head_4043_; lean_object* v_tail_4044_; uint8_t v___x_4045_; 
v_head_4041_ = lean_ctor_get(v_x_4038_, 0);
v_tail_4042_ = lean_ctor_get(v_x_4038_, 1);
v_head_4043_ = lean_ctor_get(v_x_4039_, 0);
v_tail_4044_ = lean_ctor_get(v_x_4039_, 1);
v___x_4045_ = lean_name_eq(v_head_4041_, v_x_4040_);
if (v___x_4045_ == 0)
{
v_x_4038_ = v_tail_4042_;
v_x_4039_ = v_tail_4044_;
goto _start;
}
else
{
lean_object* v___x_4047_; 
lean_inc(v_head_4043_);
v___x_4047_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4047_, 0, v_head_4043_);
return v___x_4047_;
}
}
else
{
lean_object* v___x_4048_; 
v___x_4048_ = lean_box(0);
return v___x_4048_;
}
}
else
{
lean_object* v___x_4049_; 
v___x_4049_ = lean_box(0);
return v___x_4049_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_getParamSubst___boxed(lean_object* v_x_4050_, lean_object* v_x_4051_, lean_object* v_x_4052_){
_start:
{
lean_object* v_res_4053_; 
v_res_4053_ = l_Lean_Level_getParamSubst(v_x_4050_, v_x_4051_, v_x_4052_);
lean_dec(v_x_4052_);
lean_dec(v_x_4051_);
lean_dec(v_x_4050_);
return v_res_4053_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_instantiateParams(lean_object* v_u_4054_, lean_object* v_paramNames_4055_, lean_object* v_vs_4056_){
_start:
{
lean_object* v___x_4057_; lean_object* v___x_4058_; 
v___x_4057_ = lean_alloc_closure((void*)(l_Lean_Level_getParamSubst___boxed), 3, 2);
lean_closure_set(v___x_4057_, 0, v_paramNames_4055_);
lean_closure_set(v___x_4057_, 1, v_vs_4056_);
v___x_4058_ = l___private_Lean_Level_0__Lean_Level_substParams_go(v___x_4057_, v_u_4054_);
return v___x_4058_;
}
}
LEAN_EXPORT lean_object* lean_level_instantiate_params(lean_object* v_u_4059_, lean_object* v_paramNames_4060_, lean_object* v_vs_4061_){
_start:
{
lean_object* v___x_4062_; 
lean_inc(v_vs_4061_);
lean_inc(v_paramNames_4060_);
v___x_4062_ = l_Lean_Level_instantiateParams(v_u_4059_, v_paramNames_4060_, v_vs_4061_);
return v___x_4062_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_instantiateParamsEx___boxed(lean_object* v_u_4063_, lean_object* v_paramNames_4064_, lean_object* v_vs_4065_){
_start:
{
lean_object* v_res_4066_; 
v_res_4066_ = lean_level_instantiate_params(v_u_4063_, v_paramNames_4064_, v_vs_4065_);
lean_dec(v_vs_4065_);
lean_dec(v_paramNames_4064_);
return v_res_4066_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Level_0__Lean_Level_geq_go(lean_object* v_u_4067_, lean_object* v_v_4068_){
_start:
{
lean_object* v_u_u2081_4083_; lean_object* v_u_u2082_4084_; lean_object* v_v_4085_; uint8_t v___x_4088_; 
v___x_4088_ = lean_level_eq(v_u_4067_, v_v_4068_);
if (v___x_4088_ == 0)
{
switch(lean_obj_tag(v_v_4068_))
{
case 0:
{
uint8_t v___x_4089_; 
v___x_4089_ = 1;
return v___x_4089_;
}
case 2:
{
lean_object* v_a_4090_; lean_object* v_a_4091_; uint8_t v___x_4092_; 
v_a_4090_ = lean_ctor_get(v_v_4068_, 0);
v_a_4091_ = lean_ctor_get(v_v_4068_, 1);
v___x_4092_ = l___private_Lean_Level_0__Lean_Level_geq_go(v_u_4067_, v_a_4090_);
if (v___x_4092_ == 0)
{
return v___x_4092_;
}
else
{
v_v_4068_ = v_a_4091_;
goto _start;
}
}
case 1:
{
switch(lean_obj_tag(v_u_4067_))
{
case 2:
{
lean_object* v_a_4094_; lean_object* v_a_4095_; 
v_a_4094_ = lean_ctor_get(v_u_4067_, 0);
v_a_4095_ = lean_ctor_get(v_u_4067_, 1);
v_u_u2081_4083_ = v_a_4094_;
v_u_u2082_4084_ = v_a_4095_;
v_v_4085_ = v_v_4068_;
goto v___jp_4082_;
}
case 3:
{
lean_object* v_a_4096_; 
v_a_4096_ = lean_ctor_get(v_u_4067_, 1);
v_u_4067_ = v_a_4096_;
goto _start;
}
case 1:
{
lean_object* v_a_4098_; lean_object* v_a_4099_; 
v_a_4098_ = lean_ctor_get(v_v_4068_, 0);
v_a_4099_ = lean_ctor_get(v_u_4067_, 0);
v_u_4067_ = v_a_4099_;
v_v_4068_ = v_a_4098_;
goto _start;
}
default: 
{
goto v___jp_4073_;
}
}
}
default: 
{
switch(lean_obj_tag(v_u_4067_))
{
case 2:
{
lean_object* v_a_4101_; lean_object* v_a_4102_; 
v_a_4101_ = lean_ctor_get(v_u_4067_, 0);
v_a_4102_ = lean_ctor_get(v_u_4067_, 1);
v_u_u2081_4083_ = v_a_4101_;
v_u_u2082_4084_ = v_a_4102_;
v_v_4085_ = v_v_4068_;
goto v___jp_4082_;
}
case 3:
{
lean_object* v_a_4103_; 
v_a_4103_ = lean_ctor_get(v_u_4067_, 1);
v_u_4067_ = v_a_4103_;
goto _start;
}
default: 
{
goto v___jp_4073_;
}
}
}
}
}
else
{
return v___x_4088_;
}
v___jp_4069_:
{
lean_object* v___x_4070_; lean_object* v___x_4071_; uint8_t v___x_4072_; 
v___x_4070_ = l_Lean_Level_getOffset(v_v_4068_);
v___x_4071_ = l_Lean_Level_getOffset(v_u_4067_);
v___x_4072_ = lean_nat_dec_le(v___x_4070_, v___x_4071_);
lean_dec(v___x_4071_);
lean_dec(v___x_4070_);
return v___x_4072_;
}
v___jp_4073_:
{
if (lean_obj_tag(v_v_4068_) == 3)
{
lean_object* v_a_4074_; lean_object* v_a_4075_; uint8_t v___x_4076_; 
v_a_4074_ = lean_ctor_get(v_v_4068_, 0);
v_a_4075_ = lean_ctor_get(v_v_4068_, 1);
v___x_4076_ = l___private_Lean_Level_0__Lean_Level_geq_go(v_u_4067_, v_a_4074_);
if (v___x_4076_ == 0)
{
return v___x_4076_;
}
else
{
v_v_4068_ = v_a_4075_;
goto _start;
}
}
else
{
lean_object* v_v_x27_4078_; lean_object* v___x_4079_; uint8_t v___x_4080_; 
v_v_x27_4078_ = l_Lean_Level_getLevelOffset(v_v_4068_);
v___x_4079_ = l_Lean_Level_getLevelOffset(v_u_4067_);
v___x_4080_ = lean_level_eq(v___x_4079_, v_v_x27_4078_);
lean_dec(v___x_4079_);
if (v___x_4080_ == 0)
{
uint8_t v___x_4081_; 
v___x_4081_ = l_Lean_Level_isZero(v_v_x27_4078_);
lean_dec(v_v_x27_4078_);
if (v___x_4081_ == 0)
{
return v___x_4081_;
}
else
{
goto v___jp_4069_;
}
}
else
{
lean_dec(v_v_x27_4078_);
goto v___jp_4069_;
}
}
}
v___jp_4082_:
{
uint8_t v___x_4086_; 
v___x_4086_ = l___private_Lean_Level_0__Lean_Level_geq_go(v_u_u2081_4083_, v_v_4085_);
if (v___x_4086_ == 0)
{
uint8_t v___x_4087_; 
v___x_4087_ = l___private_Lean_Level_0__Lean_Level_geq_go(v_u_u2082_4084_, v_v_4085_);
if (v___x_4087_ == 0)
{
goto v___jp_4073_;
}
else
{
return v___x_4087_;
}
}
else
{
return v___x_4086_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_geq_go___boxed(lean_object* v_u_4105_, lean_object* v_v_4106_){
_start:
{
uint8_t v_res_4107_; lean_object* v_r_4108_; 
v_res_4107_ = l___private_Lean_Level_0__Lean_Level_geq_go(v_u_4105_, v_v_4106_);
lean_dec(v_v_4106_);
lean_dec(v_u_4105_);
v_r_4108_ = lean_box(v_res_4107_);
return v_r_4108_;
}
}
LEAN_EXPORT uint8_t lean_level_geq(lean_object* v_u_4109_, lean_object* v_v_4110_){
_start:
{
uint8_t v___x_4111_; 
v___x_4111_ = lean_level_eq(v_u_4109_, v_v_4110_);
if (v___x_4111_ == 0)
{
lean_object* v___x_4112_; lean_object* v___x_4113_; uint8_t v___x_4114_; 
v___x_4112_ = l_Lean_Level_normalize(v_u_4109_);
v___x_4113_ = l_Lean_Level_normalize(v_v_4110_);
v___x_4114_ = l___private_Lean_Level_0__Lean_Level_geq_go(v___x_4112_, v___x_4113_);
lean_dec(v___x_4113_);
lean_dec(v___x_4112_);
if (v___x_4114_ == 0)
{
lean_object* v___x_4115_; lean_object* v___x_4116_; uint8_t v___x_4117_; 
lean_inc(v_v_4110_);
v___x_4115_ = l_Lean_Level_Canonical_normalize(v_v_4110_);
lean_inc(v_u_4109_);
v___x_4116_ = l_Lean_Level_Canonical_normalize(v_u_4109_);
v___x_4117_ = l_Lean_Level_Canonical_NormLevel_le(v___x_4115_, v___x_4116_);
return v___x_4117_;
}
else
{
return v___x_4114_;
}
}
else
{
return v___x_4111_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_geq___boxed(lean_object* v_u_4118_, lean_object* v_v_4119_){
_start:
{
uint8_t v_res_4120_; lean_object* v_r_4121_; 
v_res_4120_ = lean_level_geq(v_u_4118_, v_v_4119_);
lean_dec(v_v_4119_);
lean_dec(v_u_4118_);
v_r_4121_ = lean_box(v_res_4120_);
return v_r_4121_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_collectMVars_spec__1___redArg(lean_object* v_k_4122_, lean_object* v_v_4123_, lean_object* v_t_4124_){
_start:
{
if (lean_obj_tag(v_t_4124_) == 0)
{
lean_object* v_size_4125_; lean_object* v_k_4126_; lean_object* v_v_4127_; lean_object* v_l_4128_; lean_object* v_r_4129_; lean_object* v___x_4131_; uint8_t v_isShared_4132_; uint8_t v_isSharedCheck_4409_; 
v_size_4125_ = lean_ctor_get(v_t_4124_, 0);
v_k_4126_ = lean_ctor_get(v_t_4124_, 1);
v_v_4127_ = lean_ctor_get(v_t_4124_, 2);
v_l_4128_ = lean_ctor_get(v_t_4124_, 3);
v_r_4129_ = lean_ctor_get(v_t_4124_, 4);
v_isSharedCheck_4409_ = !lean_is_exclusive(v_t_4124_);
if (v_isSharedCheck_4409_ == 0)
{
v___x_4131_ = v_t_4124_;
v_isShared_4132_ = v_isSharedCheck_4409_;
goto v_resetjp_4130_;
}
else
{
lean_inc(v_r_4129_);
lean_inc(v_l_4128_);
lean_inc(v_v_4127_);
lean_inc(v_k_4126_);
lean_inc(v_size_4125_);
lean_dec(v_t_4124_);
v___x_4131_ = lean_box(0);
v_isShared_4132_ = v_isSharedCheck_4409_;
goto v_resetjp_4130_;
}
v_resetjp_4130_:
{
uint8_t v___x_4133_; 
v___x_4133_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_4122_, v_k_4126_);
switch(v___x_4133_)
{
case 0:
{
lean_object* v_impl_4134_; lean_object* v___x_4135_; 
lean_dec(v_size_4125_);
v_impl_4134_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_collectMVars_spec__1___redArg(v_k_4122_, v_v_4123_, v_l_4128_);
v___x_4135_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_r_4129_) == 0)
{
lean_object* v_size_4136_; lean_object* v_size_4137_; lean_object* v_k_4138_; lean_object* v_v_4139_; lean_object* v_l_4140_; lean_object* v_r_4141_; lean_object* v___x_4142_; lean_object* v___x_4143_; uint8_t v___x_4144_; 
v_size_4136_ = lean_ctor_get(v_r_4129_, 0);
v_size_4137_ = lean_ctor_get(v_impl_4134_, 0);
v_k_4138_ = lean_ctor_get(v_impl_4134_, 1);
v_v_4139_ = lean_ctor_get(v_impl_4134_, 2);
v_l_4140_ = lean_ctor_get(v_impl_4134_, 3);
v_r_4141_ = lean_ctor_get(v_impl_4134_, 4);
lean_inc(v_r_4141_);
v___x_4142_ = lean_unsigned_to_nat(3u);
v___x_4143_ = lean_nat_mul(v___x_4142_, v_size_4136_);
v___x_4144_ = lean_nat_dec_lt(v___x_4143_, v_size_4137_);
lean_dec(v___x_4143_);
if (v___x_4144_ == 0)
{
lean_object* v___x_4145_; lean_object* v___x_4146_; lean_object* v___x_4148_; 
lean_dec(v_r_4141_);
v___x_4145_ = lean_nat_add(v___x_4135_, v_size_4137_);
v___x_4146_ = lean_nat_add(v___x_4145_, v_size_4136_);
lean_dec(v___x_4145_);
if (v_isShared_4132_ == 0)
{
lean_ctor_set(v___x_4131_, 3, v_impl_4134_);
lean_ctor_set(v___x_4131_, 0, v___x_4146_);
v___x_4148_ = v___x_4131_;
goto v_reusejp_4147_;
}
else
{
lean_object* v_reuseFailAlloc_4149_; 
v_reuseFailAlloc_4149_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4149_, 0, v___x_4146_);
lean_ctor_set(v_reuseFailAlloc_4149_, 1, v_k_4126_);
lean_ctor_set(v_reuseFailAlloc_4149_, 2, v_v_4127_);
lean_ctor_set(v_reuseFailAlloc_4149_, 3, v_impl_4134_);
lean_ctor_set(v_reuseFailAlloc_4149_, 4, v_r_4129_);
v___x_4148_ = v_reuseFailAlloc_4149_;
goto v_reusejp_4147_;
}
v_reusejp_4147_:
{
return v___x_4148_;
}
}
else
{
lean_object* v___x_4151_; uint8_t v_isShared_4152_; uint8_t v_isSharedCheck_4215_; 
lean_inc(v_l_4140_);
lean_inc(v_v_4139_);
lean_inc(v_k_4138_);
lean_inc(v_size_4137_);
v_isSharedCheck_4215_ = !lean_is_exclusive(v_impl_4134_);
if (v_isSharedCheck_4215_ == 0)
{
lean_object* v_unused_4216_; lean_object* v_unused_4217_; lean_object* v_unused_4218_; lean_object* v_unused_4219_; lean_object* v_unused_4220_; 
v_unused_4216_ = lean_ctor_get(v_impl_4134_, 4);
lean_dec(v_unused_4216_);
v_unused_4217_ = lean_ctor_get(v_impl_4134_, 3);
lean_dec(v_unused_4217_);
v_unused_4218_ = lean_ctor_get(v_impl_4134_, 2);
lean_dec(v_unused_4218_);
v_unused_4219_ = lean_ctor_get(v_impl_4134_, 1);
lean_dec(v_unused_4219_);
v_unused_4220_ = lean_ctor_get(v_impl_4134_, 0);
lean_dec(v_unused_4220_);
v___x_4151_ = v_impl_4134_;
v_isShared_4152_ = v_isSharedCheck_4215_;
goto v_resetjp_4150_;
}
else
{
lean_dec(v_impl_4134_);
v___x_4151_ = lean_box(0);
v_isShared_4152_ = v_isSharedCheck_4215_;
goto v_resetjp_4150_;
}
v_resetjp_4150_:
{
lean_object* v_size_4153_; lean_object* v_size_4154_; lean_object* v_k_4155_; lean_object* v_v_4156_; lean_object* v_l_4157_; lean_object* v_r_4158_; lean_object* v___x_4159_; lean_object* v___x_4160_; uint8_t v___x_4161_; 
v_size_4153_ = lean_ctor_get(v_l_4140_, 0);
v_size_4154_ = lean_ctor_get(v_r_4141_, 0);
v_k_4155_ = lean_ctor_get(v_r_4141_, 1);
v_v_4156_ = lean_ctor_get(v_r_4141_, 2);
v_l_4157_ = lean_ctor_get(v_r_4141_, 3);
v_r_4158_ = lean_ctor_get(v_r_4141_, 4);
v___x_4159_ = lean_unsigned_to_nat(2u);
v___x_4160_ = lean_nat_mul(v___x_4159_, v_size_4153_);
v___x_4161_ = lean_nat_dec_lt(v_size_4154_, v___x_4160_);
lean_dec(v___x_4160_);
if (v___x_4161_ == 0)
{
lean_object* v___x_4163_; uint8_t v_isShared_4164_; uint8_t v_isSharedCheck_4190_; 
lean_inc(v_r_4158_);
lean_inc(v_l_4157_);
lean_inc(v_v_4156_);
lean_inc(v_k_4155_);
v_isSharedCheck_4190_ = !lean_is_exclusive(v_r_4141_);
if (v_isSharedCheck_4190_ == 0)
{
lean_object* v_unused_4191_; lean_object* v_unused_4192_; lean_object* v_unused_4193_; lean_object* v_unused_4194_; lean_object* v_unused_4195_; 
v_unused_4191_ = lean_ctor_get(v_r_4141_, 4);
lean_dec(v_unused_4191_);
v_unused_4192_ = lean_ctor_get(v_r_4141_, 3);
lean_dec(v_unused_4192_);
v_unused_4193_ = lean_ctor_get(v_r_4141_, 2);
lean_dec(v_unused_4193_);
v_unused_4194_ = lean_ctor_get(v_r_4141_, 1);
lean_dec(v_unused_4194_);
v_unused_4195_ = lean_ctor_get(v_r_4141_, 0);
lean_dec(v_unused_4195_);
v___x_4163_ = v_r_4141_;
v_isShared_4164_ = v_isSharedCheck_4190_;
goto v_resetjp_4162_;
}
else
{
lean_dec(v_r_4141_);
v___x_4163_ = lean_box(0);
v_isShared_4164_ = v_isSharedCheck_4190_;
goto v_resetjp_4162_;
}
v_resetjp_4162_:
{
lean_object* v___x_4165_; lean_object* v___x_4166_; lean_object* v___y_4168_; lean_object* v___y_4169_; lean_object* v___y_4170_; lean_object* v___x_4178_; lean_object* v___y_4180_; 
v___x_4165_ = lean_nat_add(v___x_4135_, v_size_4137_);
lean_dec(v_size_4137_);
v___x_4166_ = lean_nat_add(v___x_4165_, v_size_4136_);
lean_dec(v___x_4165_);
v___x_4178_ = lean_nat_add(v___x_4135_, v_size_4153_);
if (lean_obj_tag(v_l_4157_) == 0)
{
lean_object* v_size_4188_; 
v_size_4188_ = lean_ctor_get(v_l_4157_, 0);
lean_inc(v_size_4188_);
v___y_4180_ = v_size_4188_;
goto v___jp_4179_;
}
else
{
lean_object* v___x_4189_; 
v___x_4189_ = lean_unsigned_to_nat(0u);
v___y_4180_ = v___x_4189_;
goto v___jp_4179_;
}
v___jp_4167_:
{
lean_object* v___x_4171_; lean_object* v___x_4173_; 
v___x_4171_ = lean_nat_add(v___y_4169_, v___y_4170_);
lean_dec(v___y_4170_);
lean_dec(v___y_4169_);
if (v_isShared_4164_ == 0)
{
lean_ctor_set(v___x_4163_, 4, v_r_4129_);
lean_ctor_set(v___x_4163_, 3, v_r_4158_);
lean_ctor_set(v___x_4163_, 2, v_v_4127_);
lean_ctor_set(v___x_4163_, 1, v_k_4126_);
lean_ctor_set(v___x_4163_, 0, v___x_4171_);
v___x_4173_ = v___x_4163_;
goto v_reusejp_4172_;
}
else
{
lean_object* v_reuseFailAlloc_4177_; 
v_reuseFailAlloc_4177_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4177_, 0, v___x_4171_);
lean_ctor_set(v_reuseFailAlloc_4177_, 1, v_k_4126_);
lean_ctor_set(v_reuseFailAlloc_4177_, 2, v_v_4127_);
lean_ctor_set(v_reuseFailAlloc_4177_, 3, v_r_4158_);
lean_ctor_set(v_reuseFailAlloc_4177_, 4, v_r_4129_);
v___x_4173_ = v_reuseFailAlloc_4177_;
goto v_reusejp_4172_;
}
v_reusejp_4172_:
{
lean_object* v___x_4175_; 
if (v_isShared_4152_ == 0)
{
lean_ctor_set(v___x_4151_, 4, v___x_4173_);
lean_ctor_set(v___x_4151_, 3, v___y_4168_);
lean_ctor_set(v___x_4151_, 2, v_v_4156_);
lean_ctor_set(v___x_4151_, 1, v_k_4155_);
lean_ctor_set(v___x_4151_, 0, v___x_4166_);
v___x_4175_ = v___x_4151_;
goto v_reusejp_4174_;
}
else
{
lean_object* v_reuseFailAlloc_4176_; 
v_reuseFailAlloc_4176_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4176_, 0, v___x_4166_);
lean_ctor_set(v_reuseFailAlloc_4176_, 1, v_k_4155_);
lean_ctor_set(v_reuseFailAlloc_4176_, 2, v_v_4156_);
lean_ctor_set(v_reuseFailAlloc_4176_, 3, v___y_4168_);
lean_ctor_set(v_reuseFailAlloc_4176_, 4, v___x_4173_);
v___x_4175_ = v_reuseFailAlloc_4176_;
goto v_reusejp_4174_;
}
v_reusejp_4174_:
{
return v___x_4175_;
}
}
}
v___jp_4179_:
{
lean_object* v___x_4181_; lean_object* v___x_4183_; 
v___x_4181_ = lean_nat_add(v___x_4178_, v___y_4180_);
lean_dec(v___y_4180_);
lean_dec(v___x_4178_);
if (v_isShared_4132_ == 0)
{
lean_ctor_set(v___x_4131_, 4, v_l_4157_);
lean_ctor_set(v___x_4131_, 3, v_l_4140_);
lean_ctor_set(v___x_4131_, 2, v_v_4139_);
lean_ctor_set(v___x_4131_, 1, v_k_4138_);
lean_ctor_set(v___x_4131_, 0, v___x_4181_);
v___x_4183_ = v___x_4131_;
goto v_reusejp_4182_;
}
else
{
lean_object* v_reuseFailAlloc_4187_; 
v_reuseFailAlloc_4187_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4187_, 0, v___x_4181_);
lean_ctor_set(v_reuseFailAlloc_4187_, 1, v_k_4138_);
lean_ctor_set(v_reuseFailAlloc_4187_, 2, v_v_4139_);
lean_ctor_set(v_reuseFailAlloc_4187_, 3, v_l_4140_);
lean_ctor_set(v_reuseFailAlloc_4187_, 4, v_l_4157_);
v___x_4183_ = v_reuseFailAlloc_4187_;
goto v_reusejp_4182_;
}
v_reusejp_4182_:
{
lean_object* v___x_4184_; 
v___x_4184_ = lean_nat_add(v___x_4135_, v_size_4136_);
if (lean_obj_tag(v_r_4158_) == 0)
{
lean_object* v_size_4185_; 
v_size_4185_ = lean_ctor_get(v_r_4158_, 0);
lean_inc(v_size_4185_);
v___y_4168_ = v___x_4183_;
v___y_4169_ = v___x_4184_;
v___y_4170_ = v_size_4185_;
goto v___jp_4167_;
}
else
{
lean_object* v___x_4186_; 
v___x_4186_ = lean_unsigned_to_nat(0u);
v___y_4168_ = v___x_4183_;
v___y_4169_ = v___x_4184_;
v___y_4170_ = v___x_4186_;
goto v___jp_4167_;
}
}
}
}
}
else
{
lean_object* v___x_4196_; lean_object* v___x_4197_; lean_object* v___x_4198_; lean_object* v___x_4199_; lean_object* v___x_4201_; 
lean_del_object(v___x_4131_);
v___x_4196_ = lean_nat_add(v___x_4135_, v_size_4137_);
lean_dec(v_size_4137_);
v___x_4197_ = lean_nat_add(v___x_4196_, v_size_4136_);
lean_dec(v___x_4196_);
v___x_4198_ = lean_nat_add(v___x_4135_, v_size_4136_);
v___x_4199_ = lean_nat_add(v___x_4198_, v_size_4154_);
lean_dec(v___x_4198_);
lean_inc_ref(v_r_4129_);
if (v_isShared_4152_ == 0)
{
lean_ctor_set(v___x_4151_, 4, v_r_4129_);
lean_ctor_set(v___x_4151_, 3, v_r_4141_);
lean_ctor_set(v___x_4151_, 2, v_v_4127_);
lean_ctor_set(v___x_4151_, 1, v_k_4126_);
lean_ctor_set(v___x_4151_, 0, v___x_4199_);
v___x_4201_ = v___x_4151_;
goto v_reusejp_4200_;
}
else
{
lean_object* v_reuseFailAlloc_4214_; 
v_reuseFailAlloc_4214_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4214_, 0, v___x_4199_);
lean_ctor_set(v_reuseFailAlloc_4214_, 1, v_k_4126_);
lean_ctor_set(v_reuseFailAlloc_4214_, 2, v_v_4127_);
lean_ctor_set(v_reuseFailAlloc_4214_, 3, v_r_4141_);
lean_ctor_set(v_reuseFailAlloc_4214_, 4, v_r_4129_);
v___x_4201_ = v_reuseFailAlloc_4214_;
goto v_reusejp_4200_;
}
v_reusejp_4200_:
{
lean_object* v___x_4203_; uint8_t v_isShared_4204_; uint8_t v_isSharedCheck_4208_; 
v_isSharedCheck_4208_ = !lean_is_exclusive(v_r_4129_);
if (v_isSharedCheck_4208_ == 0)
{
lean_object* v_unused_4209_; lean_object* v_unused_4210_; lean_object* v_unused_4211_; lean_object* v_unused_4212_; lean_object* v_unused_4213_; 
v_unused_4209_ = lean_ctor_get(v_r_4129_, 4);
lean_dec(v_unused_4209_);
v_unused_4210_ = lean_ctor_get(v_r_4129_, 3);
lean_dec(v_unused_4210_);
v_unused_4211_ = lean_ctor_get(v_r_4129_, 2);
lean_dec(v_unused_4211_);
v_unused_4212_ = lean_ctor_get(v_r_4129_, 1);
lean_dec(v_unused_4212_);
v_unused_4213_ = lean_ctor_get(v_r_4129_, 0);
lean_dec(v_unused_4213_);
v___x_4203_ = v_r_4129_;
v_isShared_4204_ = v_isSharedCheck_4208_;
goto v_resetjp_4202_;
}
else
{
lean_dec(v_r_4129_);
v___x_4203_ = lean_box(0);
v_isShared_4204_ = v_isSharedCheck_4208_;
goto v_resetjp_4202_;
}
v_resetjp_4202_:
{
lean_object* v___x_4206_; 
if (v_isShared_4204_ == 0)
{
lean_ctor_set(v___x_4203_, 4, v___x_4201_);
lean_ctor_set(v___x_4203_, 3, v_l_4140_);
lean_ctor_set(v___x_4203_, 2, v_v_4139_);
lean_ctor_set(v___x_4203_, 1, v_k_4138_);
lean_ctor_set(v___x_4203_, 0, v___x_4197_);
v___x_4206_ = v___x_4203_;
goto v_reusejp_4205_;
}
else
{
lean_object* v_reuseFailAlloc_4207_; 
v_reuseFailAlloc_4207_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4207_, 0, v___x_4197_);
lean_ctor_set(v_reuseFailAlloc_4207_, 1, v_k_4138_);
lean_ctor_set(v_reuseFailAlloc_4207_, 2, v_v_4139_);
lean_ctor_set(v_reuseFailAlloc_4207_, 3, v_l_4140_);
lean_ctor_set(v_reuseFailAlloc_4207_, 4, v___x_4201_);
v___x_4206_ = v_reuseFailAlloc_4207_;
goto v_reusejp_4205_;
}
v_reusejp_4205_:
{
return v___x_4206_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_4221_; 
v_l_4221_ = lean_ctor_get(v_impl_4134_, 3);
if (lean_obj_tag(v_l_4221_) == 0)
{
lean_object* v_r_4222_; lean_object* v_k_4223_; lean_object* v_v_4224_; lean_object* v___x_4226_; uint8_t v_isShared_4227_; uint8_t v_isSharedCheck_4235_; 
lean_inc_ref(v_l_4221_);
v_r_4222_ = lean_ctor_get(v_impl_4134_, 4);
v_k_4223_ = lean_ctor_get(v_impl_4134_, 1);
v_v_4224_ = lean_ctor_get(v_impl_4134_, 2);
v_isSharedCheck_4235_ = !lean_is_exclusive(v_impl_4134_);
if (v_isSharedCheck_4235_ == 0)
{
lean_object* v_unused_4236_; lean_object* v_unused_4237_; 
v_unused_4236_ = lean_ctor_get(v_impl_4134_, 3);
lean_dec(v_unused_4236_);
v_unused_4237_ = lean_ctor_get(v_impl_4134_, 0);
lean_dec(v_unused_4237_);
v___x_4226_ = v_impl_4134_;
v_isShared_4227_ = v_isSharedCheck_4235_;
goto v_resetjp_4225_;
}
else
{
lean_inc(v_r_4222_);
lean_inc(v_v_4224_);
lean_inc(v_k_4223_);
lean_dec(v_impl_4134_);
v___x_4226_ = lean_box(0);
v_isShared_4227_ = v_isSharedCheck_4235_;
goto v_resetjp_4225_;
}
v_resetjp_4225_:
{
lean_object* v___x_4228_; lean_object* v___x_4230_; 
v___x_4228_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_4222_);
if (v_isShared_4227_ == 0)
{
lean_ctor_set(v___x_4226_, 3, v_r_4222_);
lean_ctor_set(v___x_4226_, 2, v_v_4127_);
lean_ctor_set(v___x_4226_, 1, v_k_4126_);
lean_ctor_set(v___x_4226_, 0, v___x_4135_);
v___x_4230_ = v___x_4226_;
goto v_reusejp_4229_;
}
else
{
lean_object* v_reuseFailAlloc_4234_; 
v_reuseFailAlloc_4234_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4234_, 0, v___x_4135_);
lean_ctor_set(v_reuseFailAlloc_4234_, 1, v_k_4126_);
lean_ctor_set(v_reuseFailAlloc_4234_, 2, v_v_4127_);
lean_ctor_set(v_reuseFailAlloc_4234_, 3, v_r_4222_);
lean_ctor_set(v_reuseFailAlloc_4234_, 4, v_r_4222_);
v___x_4230_ = v_reuseFailAlloc_4234_;
goto v_reusejp_4229_;
}
v_reusejp_4229_:
{
lean_object* v___x_4232_; 
if (v_isShared_4132_ == 0)
{
lean_ctor_set(v___x_4131_, 4, v___x_4230_);
lean_ctor_set(v___x_4131_, 3, v_l_4221_);
lean_ctor_set(v___x_4131_, 2, v_v_4224_);
lean_ctor_set(v___x_4131_, 1, v_k_4223_);
lean_ctor_set(v___x_4131_, 0, v___x_4228_);
v___x_4232_ = v___x_4131_;
goto v_reusejp_4231_;
}
else
{
lean_object* v_reuseFailAlloc_4233_; 
v_reuseFailAlloc_4233_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4233_, 0, v___x_4228_);
lean_ctor_set(v_reuseFailAlloc_4233_, 1, v_k_4223_);
lean_ctor_set(v_reuseFailAlloc_4233_, 2, v_v_4224_);
lean_ctor_set(v_reuseFailAlloc_4233_, 3, v_l_4221_);
lean_ctor_set(v_reuseFailAlloc_4233_, 4, v___x_4230_);
v___x_4232_ = v_reuseFailAlloc_4233_;
goto v_reusejp_4231_;
}
v_reusejp_4231_:
{
return v___x_4232_;
}
}
}
}
else
{
lean_object* v_r_4238_; 
v_r_4238_ = lean_ctor_get(v_impl_4134_, 4);
lean_inc(v_r_4238_);
if (lean_obj_tag(v_r_4238_) == 0)
{
lean_object* v_k_4239_; lean_object* v_v_4240_; lean_object* v___x_4242_; uint8_t v_isShared_4243_; uint8_t v_isSharedCheck_4263_; 
lean_inc(v_l_4221_);
v_k_4239_ = lean_ctor_get(v_impl_4134_, 1);
v_v_4240_ = lean_ctor_get(v_impl_4134_, 2);
v_isSharedCheck_4263_ = !lean_is_exclusive(v_impl_4134_);
if (v_isSharedCheck_4263_ == 0)
{
lean_object* v_unused_4264_; lean_object* v_unused_4265_; lean_object* v_unused_4266_; 
v_unused_4264_ = lean_ctor_get(v_impl_4134_, 4);
lean_dec(v_unused_4264_);
v_unused_4265_ = lean_ctor_get(v_impl_4134_, 3);
lean_dec(v_unused_4265_);
v_unused_4266_ = lean_ctor_get(v_impl_4134_, 0);
lean_dec(v_unused_4266_);
v___x_4242_ = v_impl_4134_;
v_isShared_4243_ = v_isSharedCheck_4263_;
goto v_resetjp_4241_;
}
else
{
lean_inc(v_v_4240_);
lean_inc(v_k_4239_);
lean_dec(v_impl_4134_);
v___x_4242_ = lean_box(0);
v_isShared_4243_ = v_isSharedCheck_4263_;
goto v_resetjp_4241_;
}
v_resetjp_4241_:
{
lean_object* v_k_4244_; lean_object* v_v_4245_; lean_object* v___x_4247_; uint8_t v_isShared_4248_; uint8_t v_isSharedCheck_4259_; 
v_k_4244_ = lean_ctor_get(v_r_4238_, 1);
v_v_4245_ = lean_ctor_get(v_r_4238_, 2);
v_isSharedCheck_4259_ = !lean_is_exclusive(v_r_4238_);
if (v_isSharedCheck_4259_ == 0)
{
lean_object* v_unused_4260_; lean_object* v_unused_4261_; lean_object* v_unused_4262_; 
v_unused_4260_ = lean_ctor_get(v_r_4238_, 4);
lean_dec(v_unused_4260_);
v_unused_4261_ = lean_ctor_get(v_r_4238_, 3);
lean_dec(v_unused_4261_);
v_unused_4262_ = lean_ctor_get(v_r_4238_, 0);
lean_dec(v_unused_4262_);
v___x_4247_ = v_r_4238_;
v_isShared_4248_ = v_isSharedCheck_4259_;
goto v_resetjp_4246_;
}
else
{
lean_inc(v_v_4245_);
lean_inc(v_k_4244_);
lean_dec(v_r_4238_);
v___x_4247_ = lean_box(0);
v_isShared_4248_ = v_isSharedCheck_4259_;
goto v_resetjp_4246_;
}
v_resetjp_4246_:
{
lean_object* v___x_4249_; lean_object* v___x_4251_; 
v___x_4249_ = lean_unsigned_to_nat(3u);
if (v_isShared_4248_ == 0)
{
lean_ctor_set(v___x_4247_, 4, v_l_4221_);
lean_ctor_set(v___x_4247_, 3, v_l_4221_);
lean_ctor_set(v___x_4247_, 2, v_v_4240_);
lean_ctor_set(v___x_4247_, 1, v_k_4239_);
lean_ctor_set(v___x_4247_, 0, v___x_4135_);
v___x_4251_ = v___x_4247_;
goto v_reusejp_4250_;
}
else
{
lean_object* v_reuseFailAlloc_4258_; 
v_reuseFailAlloc_4258_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4258_, 0, v___x_4135_);
lean_ctor_set(v_reuseFailAlloc_4258_, 1, v_k_4239_);
lean_ctor_set(v_reuseFailAlloc_4258_, 2, v_v_4240_);
lean_ctor_set(v_reuseFailAlloc_4258_, 3, v_l_4221_);
lean_ctor_set(v_reuseFailAlloc_4258_, 4, v_l_4221_);
v___x_4251_ = v_reuseFailAlloc_4258_;
goto v_reusejp_4250_;
}
v_reusejp_4250_:
{
lean_object* v___x_4253_; 
if (v_isShared_4243_ == 0)
{
lean_ctor_set(v___x_4242_, 4, v_l_4221_);
lean_ctor_set(v___x_4242_, 2, v_v_4127_);
lean_ctor_set(v___x_4242_, 1, v_k_4126_);
lean_ctor_set(v___x_4242_, 0, v___x_4135_);
v___x_4253_ = v___x_4242_;
goto v_reusejp_4252_;
}
else
{
lean_object* v_reuseFailAlloc_4257_; 
v_reuseFailAlloc_4257_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4257_, 0, v___x_4135_);
lean_ctor_set(v_reuseFailAlloc_4257_, 1, v_k_4126_);
lean_ctor_set(v_reuseFailAlloc_4257_, 2, v_v_4127_);
lean_ctor_set(v_reuseFailAlloc_4257_, 3, v_l_4221_);
lean_ctor_set(v_reuseFailAlloc_4257_, 4, v_l_4221_);
v___x_4253_ = v_reuseFailAlloc_4257_;
goto v_reusejp_4252_;
}
v_reusejp_4252_:
{
lean_object* v___x_4255_; 
if (v_isShared_4132_ == 0)
{
lean_ctor_set(v___x_4131_, 4, v___x_4253_);
lean_ctor_set(v___x_4131_, 3, v___x_4251_);
lean_ctor_set(v___x_4131_, 2, v_v_4245_);
lean_ctor_set(v___x_4131_, 1, v_k_4244_);
lean_ctor_set(v___x_4131_, 0, v___x_4249_);
v___x_4255_ = v___x_4131_;
goto v_reusejp_4254_;
}
else
{
lean_object* v_reuseFailAlloc_4256_; 
v_reuseFailAlloc_4256_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4256_, 0, v___x_4249_);
lean_ctor_set(v_reuseFailAlloc_4256_, 1, v_k_4244_);
lean_ctor_set(v_reuseFailAlloc_4256_, 2, v_v_4245_);
lean_ctor_set(v_reuseFailAlloc_4256_, 3, v___x_4251_);
lean_ctor_set(v_reuseFailAlloc_4256_, 4, v___x_4253_);
v___x_4255_ = v_reuseFailAlloc_4256_;
goto v_reusejp_4254_;
}
v_reusejp_4254_:
{
return v___x_4255_;
}
}
}
}
}
}
else
{
lean_object* v___x_4267_; lean_object* v___x_4269_; 
v___x_4267_ = lean_unsigned_to_nat(2u);
if (v_isShared_4132_ == 0)
{
lean_ctor_set(v___x_4131_, 4, v_r_4238_);
lean_ctor_set(v___x_4131_, 3, v_impl_4134_);
lean_ctor_set(v___x_4131_, 0, v___x_4267_);
v___x_4269_ = v___x_4131_;
goto v_reusejp_4268_;
}
else
{
lean_object* v_reuseFailAlloc_4270_; 
v_reuseFailAlloc_4270_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4270_, 0, v___x_4267_);
lean_ctor_set(v_reuseFailAlloc_4270_, 1, v_k_4126_);
lean_ctor_set(v_reuseFailAlloc_4270_, 2, v_v_4127_);
lean_ctor_set(v_reuseFailAlloc_4270_, 3, v_impl_4134_);
lean_ctor_set(v_reuseFailAlloc_4270_, 4, v_r_4238_);
v___x_4269_ = v_reuseFailAlloc_4270_;
goto v_reusejp_4268_;
}
v_reusejp_4268_:
{
return v___x_4269_;
}
}
}
}
}
case 1:
{
lean_object* v___x_4272_; 
lean_dec(v_v_4127_);
lean_dec(v_k_4126_);
if (v_isShared_4132_ == 0)
{
lean_ctor_set(v___x_4131_, 2, v_v_4123_);
lean_ctor_set(v___x_4131_, 1, v_k_4122_);
v___x_4272_ = v___x_4131_;
goto v_reusejp_4271_;
}
else
{
lean_object* v_reuseFailAlloc_4273_; 
v_reuseFailAlloc_4273_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4273_, 0, v_size_4125_);
lean_ctor_set(v_reuseFailAlloc_4273_, 1, v_k_4122_);
lean_ctor_set(v_reuseFailAlloc_4273_, 2, v_v_4123_);
lean_ctor_set(v_reuseFailAlloc_4273_, 3, v_l_4128_);
lean_ctor_set(v_reuseFailAlloc_4273_, 4, v_r_4129_);
v___x_4272_ = v_reuseFailAlloc_4273_;
goto v_reusejp_4271_;
}
v_reusejp_4271_:
{
return v___x_4272_;
}
}
default: 
{
lean_object* v_impl_4274_; lean_object* v___x_4275_; 
lean_dec(v_size_4125_);
v_impl_4274_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_collectMVars_spec__1___redArg(v_k_4122_, v_v_4123_, v_r_4129_);
v___x_4275_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_l_4128_) == 0)
{
lean_object* v_size_4276_; lean_object* v_size_4277_; lean_object* v_k_4278_; lean_object* v_v_4279_; lean_object* v_l_4280_; lean_object* v_r_4281_; lean_object* v___x_4282_; lean_object* v___x_4283_; uint8_t v___x_4284_; 
v_size_4276_ = lean_ctor_get(v_l_4128_, 0);
v_size_4277_ = lean_ctor_get(v_impl_4274_, 0);
v_k_4278_ = lean_ctor_get(v_impl_4274_, 1);
v_v_4279_ = lean_ctor_get(v_impl_4274_, 2);
v_l_4280_ = lean_ctor_get(v_impl_4274_, 3);
lean_inc(v_l_4280_);
v_r_4281_ = lean_ctor_get(v_impl_4274_, 4);
v___x_4282_ = lean_unsigned_to_nat(3u);
v___x_4283_ = lean_nat_mul(v___x_4282_, v_size_4276_);
v___x_4284_ = lean_nat_dec_lt(v___x_4283_, v_size_4277_);
lean_dec(v___x_4283_);
if (v___x_4284_ == 0)
{
lean_object* v___x_4285_; lean_object* v___x_4286_; lean_object* v___x_4288_; 
lean_dec(v_l_4280_);
v___x_4285_ = lean_nat_add(v___x_4275_, v_size_4276_);
v___x_4286_ = lean_nat_add(v___x_4285_, v_size_4277_);
lean_dec(v___x_4285_);
if (v_isShared_4132_ == 0)
{
lean_ctor_set(v___x_4131_, 4, v_impl_4274_);
lean_ctor_set(v___x_4131_, 0, v___x_4286_);
v___x_4288_ = v___x_4131_;
goto v_reusejp_4287_;
}
else
{
lean_object* v_reuseFailAlloc_4289_; 
v_reuseFailAlloc_4289_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4289_, 0, v___x_4286_);
lean_ctor_set(v_reuseFailAlloc_4289_, 1, v_k_4126_);
lean_ctor_set(v_reuseFailAlloc_4289_, 2, v_v_4127_);
lean_ctor_set(v_reuseFailAlloc_4289_, 3, v_l_4128_);
lean_ctor_set(v_reuseFailAlloc_4289_, 4, v_impl_4274_);
v___x_4288_ = v_reuseFailAlloc_4289_;
goto v_reusejp_4287_;
}
v_reusejp_4287_:
{
return v___x_4288_;
}
}
else
{
lean_object* v___x_4291_; uint8_t v_isShared_4292_; uint8_t v_isSharedCheck_4353_; 
lean_inc(v_r_4281_);
lean_inc(v_v_4279_);
lean_inc(v_k_4278_);
lean_inc(v_size_4277_);
v_isSharedCheck_4353_ = !lean_is_exclusive(v_impl_4274_);
if (v_isSharedCheck_4353_ == 0)
{
lean_object* v_unused_4354_; lean_object* v_unused_4355_; lean_object* v_unused_4356_; lean_object* v_unused_4357_; lean_object* v_unused_4358_; 
v_unused_4354_ = lean_ctor_get(v_impl_4274_, 4);
lean_dec(v_unused_4354_);
v_unused_4355_ = lean_ctor_get(v_impl_4274_, 3);
lean_dec(v_unused_4355_);
v_unused_4356_ = lean_ctor_get(v_impl_4274_, 2);
lean_dec(v_unused_4356_);
v_unused_4357_ = lean_ctor_get(v_impl_4274_, 1);
lean_dec(v_unused_4357_);
v_unused_4358_ = lean_ctor_get(v_impl_4274_, 0);
lean_dec(v_unused_4358_);
v___x_4291_ = v_impl_4274_;
v_isShared_4292_ = v_isSharedCheck_4353_;
goto v_resetjp_4290_;
}
else
{
lean_dec(v_impl_4274_);
v___x_4291_ = lean_box(0);
v_isShared_4292_ = v_isSharedCheck_4353_;
goto v_resetjp_4290_;
}
v_resetjp_4290_:
{
lean_object* v_size_4293_; lean_object* v_k_4294_; lean_object* v_v_4295_; lean_object* v_l_4296_; lean_object* v_r_4297_; lean_object* v_size_4298_; lean_object* v___x_4299_; lean_object* v___x_4300_; uint8_t v___x_4301_; 
v_size_4293_ = lean_ctor_get(v_l_4280_, 0);
v_k_4294_ = lean_ctor_get(v_l_4280_, 1);
v_v_4295_ = lean_ctor_get(v_l_4280_, 2);
v_l_4296_ = lean_ctor_get(v_l_4280_, 3);
v_r_4297_ = lean_ctor_get(v_l_4280_, 4);
v_size_4298_ = lean_ctor_get(v_r_4281_, 0);
v___x_4299_ = lean_unsigned_to_nat(2u);
v___x_4300_ = lean_nat_mul(v___x_4299_, v_size_4298_);
v___x_4301_ = lean_nat_dec_lt(v_size_4293_, v___x_4300_);
lean_dec(v___x_4300_);
if (v___x_4301_ == 0)
{
lean_object* v___x_4303_; uint8_t v_isShared_4304_; uint8_t v_isSharedCheck_4329_; 
lean_inc(v_r_4297_);
lean_inc(v_l_4296_);
lean_inc(v_v_4295_);
lean_inc(v_k_4294_);
v_isSharedCheck_4329_ = !lean_is_exclusive(v_l_4280_);
if (v_isSharedCheck_4329_ == 0)
{
lean_object* v_unused_4330_; lean_object* v_unused_4331_; lean_object* v_unused_4332_; lean_object* v_unused_4333_; lean_object* v_unused_4334_; 
v_unused_4330_ = lean_ctor_get(v_l_4280_, 4);
lean_dec(v_unused_4330_);
v_unused_4331_ = lean_ctor_get(v_l_4280_, 3);
lean_dec(v_unused_4331_);
v_unused_4332_ = lean_ctor_get(v_l_4280_, 2);
lean_dec(v_unused_4332_);
v_unused_4333_ = lean_ctor_get(v_l_4280_, 1);
lean_dec(v_unused_4333_);
v_unused_4334_ = lean_ctor_get(v_l_4280_, 0);
lean_dec(v_unused_4334_);
v___x_4303_ = v_l_4280_;
v_isShared_4304_ = v_isSharedCheck_4329_;
goto v_resetjp_4302_;
}
else
{
lean_dec(v_l_4280_);
v___x_4303_ = lean_box(0);
v_isShared_4304_ = v_isSharedCheck_4329_;
goto v_resetjp_4302_;
}
v_resetjp_4302_:
{
lean_object* v___x_4305_; lean_object* v___x_4306_; lean_object* v___y_4308_; lean_object* v___y_4309_; lean_object* v___y_4310_; lean_object* v___y_4319_; 
v___x_4305_ = lean_nat_add(v___x_4275_, v_size_4276_);
v___x_4306_ = lean_nat_add(v___x_4305_, v_size_4277_);
lean_dec(v_size_4277_);
if (lean_obj_tag(v_l_4296_) == 0)
{
lean_object* v_size_4327_; 
v_size_4327_ = lean_ctor_get(v_l_4296_, 0);
lean_inc(v_size_4327_);
v___y_4319_ = v_size_4327_;
goto v___jp_4318_;
}
else
{
lean_object* v___x_4328_; 
v___x_4328_ = lean_unsigned_to_nat(0u);
v___y_4319_ = v___x_4328_;
goto v___jp_4318_;
}
v___jp_4307_:
{
lean_object* v___x_4311_; lean_object* v___x_4313_; 
v___x_4311_ = lean_nat_add(v___y_4308_, v___y_4310_);
lean_dec(v___y_4310_);
lean_dec(v___y_4308_);
if (v_isShared_4304_ == 0)
{
lean_ctor_set(v___x_4303_, 4, v_r_4281_);
lean_ctor_set(v___x_4303_, 3, v_r_4297_);
lean_ctor_set(v___x_4303_, 2, v_v_4279_);
lean_ctor_set(v___x_4303_, 1, v_k_4278_);
lean_ctor_set(v___x_4303_, 0, v___x_4311_);
v___x_4313_ = v___x_4303_;
goto v_reusejp_4312_;
}
else
{
lean_object* v_reuseFailAlloc_4317_; 
v_reuseFailAlloc_4317_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4317_, 0, v___x_4311_);
lean_ctor_set(v_reuseFailAlloc_4317_, 1, v_k_4278_);
lean_ctor_set(v_reuseFailAlloc_4317_, 2, v_v_4279_);
lean_ctor_set(v_reuseFailAlloc_4317_, 3, v_r_4297_);
lean_ctor_set(v_reuseFailAlloc_4317_, 4, v_r_4281_);
v___x_4313_ = v_reuseFailAlloc_4317_;
goto v_reusejp_4312_;
}
v_reusejp_4312_:
{
lean_object* v___x_4315_; 
if (v_isShared_4292_ == 0)
{
lean_ctor_set(v___x_4291_, 4, v___x_4313_);
lean_ctor_set(v___x_4291_, 3, v___y_4309_);
lean_ctor_set(v___x_4291_, 2, v_v_4295_);
lean_ctor_set(v___x_4291_, 1, v_k_4294_);
lean_ctor_set(v___x_4291_, 0, v___x_4306_);
v___x_4315_ = v___x_4291_;
goto v_reusejp_4314_;
}
else
{
lean_object* v_reuseFailAlloc_4316_; 
v_reuseFailAlloc_4316_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4316_, 0, v___x_4306_);
lean_ctor_set(v_reuseFailAlloc_4316_, 1, v_k_4294_);
lean_ctor_set(v_reuseFailAlloc_4316_, 2, v_v_4295_);
lean_ctor_set(v_reuseFailAlloc_4316_, 3, v___y_4309_);
lean_ctor_set(v_reuseFailAlloc_4316_, 4, v___x_4313_);
v___x_4315_ = v_reuseFailAlloc_4316_;
goto v_reusejp_4314_;
}
v_reusejp_4314_:
{
return v___x_4315_;
}
}
}
v___jp_4318_:
{
lean_object* v___x_4320_; lean_object* v___x_4322_; 
v___x_4320_ = lean_nat_add(v___x_4305_, v___y_4319_);
lean_dec(v___y_4319_);
lean_dec(v___x_4305_);
if (v_isShared_4132_ == 0)
{
lean_ctor_set(v___x_4131_, 4, v_l_4296_);
lean_ctor_set(v___x_4131_, 0, v___x_4320_);
v___x_4322_ = v___x_4131_;
goto v_reusejp_4321_;
}
else
{
lean_object* v_reuseFailAlloc_4326_; 
v_reuseFailAlloc_4326_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4326_, 0, v___x_4320_);
lean_ctor_set(v_reuseFailAlloc_4326_, 1, v_k_4126_);
lean_ctor_set(v_reuseFailAlloc_4326_, 2, v_v_4127_);
lean_ctor_set(v_reuseFailAlloc_4326_, 3, v_l_4128_);
lean_ctor_set(v_reuseFailAlloc_4326_, 4, v_l_4296_);
v___x_4322_ = v_reuseFailAlloc_4326_;
goto v_reusejp_4321_;
}
v_reusejp_4321_:
{
lean_object* v___x_4323_; 
v___x_4323_ = lean_nat_add(v___x_4275_, v_size_4298_);
if (lean_obj_tag(v_r_4297_) == 0)
{
lean_object* v_size_4324_; 
v_size_4324_ = lean_ctor_get(v_r_4297_, 0);
lean_inc(v_size_4324_);
v___y_4308_ = v___x_4323_;
v___y_4309_ = v___x_4322_;
v___y_4310_ = v_size_4324_;
goto v___jp_4307_;
}
else
{
lean_object* v___x_4325_; 
v___x_4325_ = lean_unsigned_to_nat(0u);
v___y_4308_ = v___x_4323_;
v___y_4309_ = v___x_4322_;
v___y_4310_ = v___x_4325_;
goto v___jp_4307_;
}
}
}
}
}
else
{
lean_object* v___x_4335_; lean_object* v___x_4336_; lean_object* v___x_4337_; lean_object* v___x_4339_; 
lean_del_object(v___x_4131_);
v___x_4335_ = lean_nat_add(v___x_4275_, v_size_4276_);
v___x_4336_ = lean_nat_add(v___x_4335_, v_size_4277_);
lean_dec(v_size_4277_);
v___x_4337_ = lean_nat_add(v___x_4335_, v_size_4293_);
lean_dec(v___x_4335_);
lean_inc_ref(v_l_4128_);
if (v_isShared_4292_ == 0)
{
lean_ctor_set(v___x_4291_, 4, v_l_4280_);
lean_ctor_set(v___x_4291_, 3, v_l_4128_);
lean_ctor_set(v___x_4291_, 2, v_v_4127_);
lean_ctor_set(v___x_4291_, 1, v_k_4126_);
lean_ctor_set(v___x_4291_, 0, v___x_4337_);
v___x_4339_ = v___x_4291_;
goto v_reusejp_4338_;
}
else
{
lean_object* v_reuseFailAlloc_4352_; 
v_reuseFailAlloc_4352_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4352_, 0, v___x_4337_);
lean_ctor_set(v_reuseFailAlloc_4352_, 1, v_k_4126_);
lean_ctor_set(v_reuseFailAlloc_4352_, 2, v_v_4127_);
lean_ctor_set(v_reuseFailAlloc_4352_, 3, v_l_4128_);
lean_ctor_set(v_reuseFailAlloc_4352_, 4, v_l_4280_);
v___x_4339_ = v_reuseFailAlloc_4352_;
goto v_reusejp_4338_;
}
v_reusejp_4338_:
{
lean_object* v___x_4341_; uint8_t v_isShared_4342_; uint8_t v_isSharedCheck_4346_; 
v_isSharedCheck_4346_ = !lean_is_exclusive(v_l_4128_);
if (v_isSharedCheck_4346_ == 0)
{
lean_object* v_unused_4347_; lean_object* v_unused_4348_; lean_object* v_unused_4349_; lean_object* v_unused_4350_; lean_object* v_unused_4351_; 
v_unused_4347_ = lean_ctor_get(v_l_4128_, 4);
lean_dec(v_unused_4347_);
v_unused_4348_ = lean_ctor_get(v_l_4128_, 3);
lean_dec(v_unused_4348_);
v_unused_4349_ = lean_ctor_get(v_l_4128_, 2);
lean_dec(v_unused_4349_);
v_unused_4350_ = lean_ctor_get(v_l_4128_, 1);
lean_dec(v_unused_4350_);
v_unused_4351_ = lean_ctor_get(v_l_4128_, 0);
lean_dec(v_unused_4351_);
v___x_4341_ = v_l_4128_;
v_isShared_4342_ = v_isSharedCheck_4346_;
goto v_resetjp_4340_;
}
else
{
lean_dec(v_l_4128_);
v___x_4341_ = lean_box(0);
v_isShared_4342_ = v_isSharedCheck_4346_;
goto v_resetjp_4340_;
}
v_resetjp_4340_:
{
lean_object* v___x_4344_; 
if (v_isShared_4342_ == 0)
{
lean_ctor_set(v___x_4341_, 4, v_r_4281_);
lean_ctor_set(v___x_4341_, 3, v___x_4339_);
lean_ctor_set(v___x_4341_, 2, v_v_4279_);
lean_ctor_set(v___x_4341_, 1, v_k_4278_);
lean_ctor_set(v___x_4341_, 0, v___x_4336_);
v___x_4344_ = v___x_4341_;
goto v_reusejp_4343_;
}
else
{
lean_object* v_reuseFailAlloc_4345_; 
v_reuseFailAlloc_4345_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4345_, 0, v___x_4336_);
lean_ctor_set(v_reuseFailAlloc_4345_, 1, v_k_4278_);
lean_ctor_set(v_reuseFailAlloc_4345_, 2, v_v_4279_);
lean_ctor_set(v_reuseFailAlloc_4345_, 3, v___x_4339_);
lean_ctor_set(v_reuseFailAlloc_4345_, 4, v_r_4281_);
v___x_4344_ = v_reuseFailAlloc_4345_;
goto v_reusejp_4343_;
}
v_reusejp_4343_:
{
return v___x_4344_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_4359_; 
v_l_4359_ = lean_ctor_get(v_impl_4274_, 3);
lean_inc(v_l_4359_);
if (lean_obj_tag(v_l_4359_) == 0)
{
lean_object* v_r_4360_; lean_object* v_k_4361_; lean_object* v_v_4362_; lean_object* v___x_4364_; uint8_t v_isShared_4365_; uint8_t v_isSharedCheck_4385_; 
v_r_4360_ = lean_ctor_get(v_impl_4274_, 4);
v_k_4361_ = lean_ctor_get(v_impl_4274_, 1);
v_v_4362_ = lean_ctor_get(v_impl_4274_, 2);
v_isSharedCheck_4385_ = !lean_is_exclusive(v_impl_4274_);
if (v_isSharedCheck_4385_ == 0)
{
lean_object* v_unused_4386_; lean_object* v_unused_4387_; 
v_unused_4386_ = lean_ctor_get(v_impl_4274_, 3);
lean_dec(v_unused_4386_);
v_unused_4387_ = lean_ctor_get(v_impl_4274_, 0);
lean_dec(v_unused_4387_);
v___x_4364_ = v_impl_4274_;
v_isShared_4365_ = v_isSharedCheck_4385_;
goto v_resetjp_4363_;
}
else
{
lean_inc(v_r_4360_);
lean_inc(v_v_4362_);
lean_inc(v_k_4361_);
lean_dec(v_impl_4274_);
v___x_4364_ = lean_box(0);
v_isShared_4365_ = v_isSharedCheck_4385_;
goto v_resetjp_4363_;
}
v_resetjp_4363_:
{
lean_object* v_k_4366_; lean_object* v_v_4367_; lean_object* v___x_4369_; uint8_t v_isShared_4370_; uint8_t v_isSharedCheck_4381_; 
v_k_4366_ = lean_ctor_get(v_l_4359_, 1);
v_v_4367_ = lean_ctor_get(v_l_4359_, 2);
v_isSharedCheck_4381_ = !lean_is_exclusive(v_l_4359_);
if (v_isSharedCheck_4381_ == 0)
{
lean_object* v_unused_4382_; lean_object* v_unused_4383_; lean_object* v_unused_4384_; 
v_unused_4382_ = lean_ctor_get(v_l_4359_, 4);
lean_dec(v_unused_4382_);
v_unused_4383_ = lean_ctor_get(v_l_4359_, 3);
lean_dec(v_unused_4383_);
v_unused_4384_ = lean_ctor_get(v_l_4359_, 0);
lean_dec(v_unused_4384_);
v___x_4369_ = v_l_4359_;
v_isShared_4370_ = v_isSharedCheck_4381_;
goto v_resetjp_4368_;
}
else
{
lean_inc(v_v_4367_);
lean_inc(v_k_4366_);
lean_dec(v_l_4359_);
v___x_4369_ = lean_box(0);
v_isShared_4370_ = v_isSharedCheck_4381_;
goto v_resetjp_4368_;
}
v_resetjp_4368_:
{
lean_object* v___x_4371_; lean_object* v___x_4373_; 
v___x_4371_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_4360_, 2);
if (v_isShared_4370_ == 0)
{
lean_ctor_set(v___x_4369_, 4, v_r_4360_);
lean_ctor_set(v___x_4369_, 3, v_r_4360_);
lean_ctor_set(v___x_4369_, 2, v_v_4127_);
lean_ctor_set(v___x_4369_, 1, v_k_4126_);
lean_ctor_set(v___x_4369_, 0, v___x_4275_);
v___x_4373_ = v___x_4369_;
goto v_reusejp_4372_;
}
else
{
lean_object* v_reuseFailAlloc_4380_; 
v_reuseFailAlloc_4380_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4380_, 0, v___x_4275_);
lean_ctor_set(v_reuseFailAlloc_4380_, 1, v_k_4126_);
lean_ctor_set(v_reuseFailAlloc_4380_, 2, v_v_4127_);
lean_ctor_set(v_reuseFailAlloc_4380_, 3, v_r_4360_);
lean_ctor_set(v_reuseFailAlloc_4380_, 4, v_r_4360_);
v___x_4373_ = v_reuseFailAlloc_4380_;
goto v_reusejp_4372_;
}
v_reusejp_4372_:
{
lean_object* v___x_4375_; 
lean_inc(v_r_4360_);
if (v_isShared_4365_ == 0)
{
lean_ctor_set(v___x_4364_, 3, v_r_4360_);
lean_ctor_set(v___x_4364_, 0, v___x_4275_);
v___x_4375_ = v___x_4364_;
goto v_reusejp_4374_;
}
else
{
lean_object* v_reuseFailAlloc_4379_; 
v_reuseFailAlloc_4379_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4379_, 0, v___x_4275_);
lean_ctor_set(v_reuseFailAlloc_4379_, 1, v_k_4361_);
lean_ctor_set(v_reuseFailAlloc_4379_, 2, v_v_4362_);
lean_ctor_set(v_reuseFailAlloc_4379_, 3, v_r_4360_);
lean_ctor_set(v_reuseFailAlloc_4379_, 4, v_r_4360_);
v___x_4375_ = v_reuseFailAlloc_4379_;
goto v_reusejp_4374_;
}
v_reusejp_4374_:
{
lean_object* v___x_4377_; 
if (v_isShared_4132_ == 0)
{
lean_ctor_set(v___x_4131_, 4, v___x_4375_);
lean_ctor_set(v___x_4131_, 3, v___x_4373_);
lean_ctor_set(v___x_4131_, 2, v_v_4367_);
lean_ctor_set(v___x_4131_, 1, v_k_4366_);
lean_ctor_set(v___x_4131_, 0, v___x_4371_);
v___x_4377_ = v___x_4131_;
goto v_reusejp_4376_;
}
else
{
lean_object* v_reuseFailAlloc_4378_; 
v_reuseFailAlloc_4378_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4378_, 0, v___x_4371_);
lean_ctor_set(v_reuseFailAlloc_4378_, 1, v_k_4366_);
lean_ctor_set(v_reuseFailAlloc_4378_, 2, v_v_4367_);
lean_ctor_set(v_reuseFailAlloc_4378_, 3, v___x_4373_);
lean_ctor_set(v_reuseFailAlloc_4378_, 4, v___x_4375_);
v___x_4377_ = v_reuseFailAlloc_4378_;
goto v_reusejp_4376_;
}
v_reusejp_4376_:
{
return v___x_4377_;
}
}
}
}
}
}
else
{
lean_object* v_r_4388_; 
v_r_4388_ = lean_ctor_get(v_impl_4274_, 4);
lean_inc(v_r_4388_);
if (lean_obj_tag(v_r_4388_) == 0)
{
lean_object* v_k_4389_; lean_object* v_v_4390_; lean_object* v___x_4392_; uint8_t v_isShared_4393_; uint8_t v_isSharedCheck_4401_; 
v_k_4389_ = lean_ctor_get(v_impl_4274_, 1);
v_v_4390_ = lean_ctor_get(v_impl_4274_, 2);
v_isSharedCheck_4401_ = !lean_is_exclusive(v_impl_4274_);
if (v_isSharedCheck_4401_ == 0)
{
lean_object* v_unused_4402_; lean_object* v_unused_4403_; lean_object* v_unused_4404_; 
v_unused_4402_ = lean_ctor_get(v_impl_4274_, 4);
lean_dec(v_unused_4402_);
v_unused_4403_ = lean_ctor_get(v_impl_4274_, 3);
lean_dec(v_unused_4403_);
v_unused_4404_ = lean_ctor_get(v_impl_4274_, 0);
lean_dec(v_unused_4404_);
v___x_4392_ = v_impl_4274_;
v_isShared_4393_ = v_isSharedCheck_4401_;
goto v_resetjp_4391_;
}
else
{
lean_inc(v_v_4390_);
lean_inc(v_k_4389_);
lean_dec(v_impl_4274_);
v___x_4392_ = lean_box(0);
v_isShared_4393_ = v_isSharedCheck_4401_;
goto v_resetjp_4391_;
}
v_resetjp_4391_:
{
lean_object* v___x_4394_; lean_object* v___x_4396_; 
v___x_4394_ = lean_unsigned_to_nat(3u);
if (v_isShared_4393_ == 0)
{
lean_ctor_set(v___x_4392_, 4, v_l_4359_);
lean_ctor_set(v___x_4392_, 2, v_v_4127_);
lean_ctor_set(v___x_4392_, 1, v_k_4126_);
lean_ctor_set(v___x_4392_, 0, v___x_4275_);
v___x_4396_ = v___x_4392_;
goto v_reusejp_4395_;
}
else
{
lean_object* v_reuseFailAlloc_4400_; 
v_reuseFailAlloc_4400_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4400_, 0, v___x_4275_);
lean_ctor_set(v_reuseFailAlloc_4400_, 1, v_k_4126_);
lean_ctor_set(v_reuseFailAlloc_4400_, 2, v_v_4127_);
lean_ctor_set(v_reuseFailAlloc_4400_, 3, v_l_4359_);
lean_ctor_set(v_reuseFailAlloc_4400_, 4, v_l_4359_);
v___x_4396_ = v_reuseFailAlloc_4400_;
goto v_reusejp_4395_;
}
v_reusejp_4395_:
{
lean_object* v___x_4398_; 
if (v_isShared_4132_ == 0)
{
lean_ctor_set(v___x_4131_, 4, v_r_4388_);
lean_ctor_set(v___x_4131_, 3, v___x_4396_);
lean_ctor_set(v___x_4131_, 2, v_v_4390_);
lean_ctor_set(v___x_4131_, 1, v_k_4389_);
lean_ctor_set(v___x_4131_, 0, v___x_4394_);
v___x_4398_ = v___x_4131_;
goto v_reusejp_4397_;
}
else
{
lean_object* v_reuseFailAlloc_4399_; 
v_reuseFailAlloc_4399_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4399_, 0, v___x_4394_);
lean_ctor_set(v_reuseFailAlloc_4399_, 1, v_k_4389_);
lean_ctor_set(v_reuseFailAlloc_4399_, 2, v_v_4390_);
lean_ctor_set(v_reuseFailAlloc_4399_, 3, v___x_4396_);
lean_ctor_set(v_reuseFailAlloc_4399_, 4, v_r_4388_);
v___x_4398_ = v_reuseFailAlloc_4399_;
goto v_reusejp_4397_;
}
v_reusejp_4397_:
{
return v___x_4398_;
}
}
}
}
else
{
lean_object* v___x_4405_; lean_object* v___x_4407_; 
v___x_4405_ = lean_unsigned_to_nat(2u);
if (v_isShared_4132_ == 0)
{
lean_ctor_set(v___x_4131_, 4, v_impl_4274_);
lean_ctor_set(v___x_4131_, 3, v_r_4388_);
lean_ctor_set(v___x_4131_, 0, v___x_4405_);
v___x_4407_ = v___x_4131_;
goto v_reusejp_4406_;
}
else
{
lean_object* v_reuseFailAlloc_4408_; 
v_reuseFailAlloc_4408_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4408_, 0, v___x_4405_);
lean_ctor_set(v_reuseFailAlloc_4408_, 1, v_k_4126_);
lean_ctor_set(v_reuseFailAlloc_4408_, 2, v_v_4127_);
lean_ctor_set(v_reuseFailAlloc_4408_, 3, v_r_4388_);
lean_ctor_set(v_reuseFailAlloc_4408_, 4, v_impl_4274_);
v___x_4407_ = v_reuseFailAlloc_4408_;
goto v_reusejp_4406_;
}
v_reusejp_4406_:
{
return v___x_4407_;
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
lean_object* v___x_4410_; lean_object* v___x_4411_; 
v___x_4410_ = lean_unsigned_to_nat(1u);
v___x_4411_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4411_, 0, v___x_4410_);
lean_ctor_set(v___x_4411_, 1, v_k_4122_);
lean_ctor_set(v___x_4411_, 2, v_v_4123_);
lean_ctor_set(v___x_4411_, 3, v_t_4124_);
lean_ctor_set(v___x_4411_, 4, v_t_4124_);
return v___x_4411_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Level_collectMVars_spec__0___redArg(lean_object* v_k_4412_, lean_object* v_t_4413_){
_start:
{
if (lean_obj_tag(v_t_4413_) == 0)
{
lean_object* v_k_4414_; lean_object* v_l_4415_; lean_object* v_r_4416_; uint8_t v___x_4417_; 
v_k_4414_ = lean_ctor_get(v_t_4413_, 1);
v_l_4415_ = lean_ctor_get(v_t_4413_, 3);
v_r_4416_ = lean_ctor_get(v_t_4413_, 4);
v___x_4417_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_4412_, v_k_4414_);
switch(v___x_4417_)
{
case 0:
{
v_t_4413_ = v_l_4415_;
goto _start;
}
case 1:
{
uint8_t v___x_4419_; 
v___x_4419_ = 1;
return v___x_4419_;
}
default: 
{
v_t_4413_ = v_r_4416_;
goto _start;
}
}
}
else
{
uint8_t v___x_4421_; 
v___x_4421_ = 0;
return v___x_4421_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Level_collectMVars_spec__0___redArg___boxed(lean_object* v_k_4422_, lean_object* v_t_4423_){
_start:
{
uint8_t v_res_4424_; lean_object* v_r_4425_; 
v_res_4424_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Level_collectMVars_spec__0___redArg(v_k_4422_, v_t_4423_);
lean_dec(v_t_4423_);
lean_dec(v_k_4422_);
v_r_4425_ = lean_box(v_res_4424_);
return v_r_4425_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_collectMVars(lean_object* v_u_4426_, lean_object* v_s_4427_){
_start:
{
lean_object* v_u_4429_; lean_object* v_v_4430_; 
switch(lean_obj_tag(v_u_4426_))
{
case 1:
{
lean_object* v_a_4433_; 
v_a_4433_ = lean_ctor_get(v_u_4426_, 0);
lean_inc(v_a_4433_);
lean_dec_ref_known(v_u_4426_, 1);
v_u_4426_ = v_a_4433_;
goto _start;
}
case 2:
{
lean_object* v_a_4435_; lean_object* v_a_4436_; 
v_a_4435_ = lean_ctor_get(v_u_4426_, 0);
lean_inc(v_a_4435_);
v_a_4436_ = lean_ctor_get(v_u_4426_, 1);
lean_inc(v_a_4436_);
lean_dec_ref_known(v_u_4426_, 2);
v_u_4429_ = v_a_4435_;
v_v_4430_ = v_a_4436_;
goto v___jp_4428_;
}
case 3:
{
lean_object* v_a_4437_; lean_object* v_a_4438_; 
v_a_4437_ = lean_ctor_get(v_u_4426_, 0);
lean_inc(v_a_4437_);
v_a_4438_ = lean_ctor_get(v_u_4426_, 1);
lean_inc(v_a_4438_);
lean_dec_ref_known(v_u_4426_, 2);
v_u_4429_ = v_a_4437_;
v_v_4430_ = v_a_4438_;
goto v___jp_4428_;
}
case 5:
{
lean_object* v_a_4439_; uint8_t v___x_4440_; 
v_a_4439_ = lean_ctor_get(v_u_4426_, 0);
lean_inc(v_a_4439_);
lean_dec_ref_known(v_u_4426_, 1);
v___x_4440_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Level_collectMVars_spec__0___redArg(v_a_4439_, v_s_4427_);
if (v___x_4440_ == 0)
{
lean_object* v___x_4441_; lean_object* v___x_4442_; 
v___x_4441_ = lean_box(0);
v___x_4442_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_collectMVars_spec__1___redArg(v_a_4439_, v___x_4441_, v_s_4427_);
return v___x_4442_;
}
else
{
lean_dec(v_a_4439_);
return v_s_4427_;
}
}
default: 
{
lean_dec(v_u_4426_);
return v_s_4427_;
}
}
v___jp_4428_:
{
lean_object* v___x_4431_; 
v___x_4431_ = l_Lean_Level_collectMVars(v_v_4430_, v_s_4427_);
v_u_4426_ = v_u_4429_;
v_s_4427_ = v___x_4431_;
goto _start;
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Level_collectMVars_spec__0(lean_object* v_00_u03b2_4443_, lean_object* v_k_4444_, lean_object* v_t_4445_){
_start:
{
uint8_t v___x_4446_; 
v___x_4446_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Level_collectMVars_spec__0___redArg(v_k_4444_, v_t_4445_);
return v___x_4446_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Level_collectMVars_spec__0___boxed(lean_object* v_00_u03b2_4447_, lean_object* v_k_4448_, lean_object* v_t_4449_){
_start:
{
uint8_t v_res_4450_; lean_object* v_r_4451_; 
v_res_4450_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Level_collectMVars_spec__0(v_00_u03b2_4447_, v_k_4448_, v_t_4449_);
lean_dec(v_t_4449_);
lean_dec(v_k_4448_);
v_r_4451_ = lean_box(v_res_4450_);
return v_r_4451_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_collectMVars_spec__1(lean_object* v_00_u03b2_4452_, lean_object* v_k_4453_, lean_object* v_v_4454_, lean_object* v_t_4455_, lean_object* v_hl_4456_){
_start:
{
lean_object* v___x_4457_; 
v___x_4457_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_collectMVars_spec__1___redArg(v_k_4453_, v_v_4454_, v_t_4455_);
return v___x_4457_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_find_x3f_visit(lean_object* v_p_4458_, lean_object* v_u_4459_){
_start:
{
lean_object* v_u_4461_; lean_object* v_v_4462_; lean_object* v___x_4465_; uint8_t v___x_4466_; 
lean_inc_ref(v_p_4458_);
lean_inc(v_u_4459_);
v___x_4465_ = lean_apply_1(v_p_4458_, v_u_4459_);
v___x_4466_ = lean_unbox(v___x_4465_);
if (v___x_4466_ == 0)
{
switch(lean_obj_tag(v_u_4459_))
{
case 1:
{
lean_object* v_a_4467_; 
v_a_4467_ = lean_ctor_get(v_u_4459_, 0);
lean_inc(v_a_4467_);
lean_dec_ref_known(v_u_4459_, 1);
v_u_4459_ = v_a_4467_;
goto _start;
}
case 2:
{
lean_object* v_a_4469_; lean_object* v_a_4470_; 
v_a_4469_ = lean_ctor_get(v_u_4459_, 0);
lean_inc(v_a_4469_);
v_a_4470_ = lean_ctor_get(v_u_4459_, 1);
lean_inc(v_a_4470_);
lean_dec_ref_known(v_u_4459_, 2);
v_u_4461_ = v_a_4469_;
v_v_4462_ = v_a_4470_;
goto v___jp_4460_;
}
case 3:
{
lean_object* v_a_4471_; lean_object* v_a_4472_; 
v_a_4471_ = lean_ctor_get(v_u_4459_, 0);
lean_inc(v_a_4471_);
v_a_4472_ = lean_ctor_get(v_u_4459_, 1);
lean_inc(v_a_4472_);
lean_dec_ref_known(v_u_4459_, 2);
v_u_4461_ = v_a_4471_;
v_v_4462_ = v_a_4472_;
goto v___jp_4460_;
}
default: 
{
lean_object* v___x_4473_; 
lean_dec(v_u_4459_);
lean_dec_ref(v_p_4458_);
v___x_4473_ = lean_box(0);
return v___x_4473_;
}
}
}
else
{
lean_object* v___x_4474_; 
lean_dec_ref(v_p_4458_);
v___x_4474_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4474_, 0, v_u_4459_);
return v___x_4474_;
}
v___jp_4460_:
{
lean_object* v___x_4463_; 
lean_inc_ref(v_p_4458_);
v___x_4463_ = l___private_Lean_Level_0__Lean_Level_find_x3f_visit(v_p_4458_, v_u_4461_);
if (lean_obj_tag(v___x_4463_) == 0)
{
v_u_4459_ = v_v_4462_;
goto _start;
}
else
{
lean_dec(v_v_4462_);
lean_dec_ref(v_p_4458_);
return v___x_4463_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_find_x3f(lean_object* v_u_4475_, lean_object* v_p_4476_){
_start:
{
lean_object* v___x_4477_; 
v___x_4477_ = l___private_Lean_Level_0__Lean_Level_find_x3f_visit(v_p_4476_, v_u_4475_);
return v___x_4477_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_any(lean_object* v_u_4478_, lean_object* v_p_4479_){
_start:
{
lean_object* v___x_4480_; 
v___x_4480_ = l___private_Lean_Level_0__Lean_Level_find_x3f_visit(v_p_4479_, v_u_4478_);
if (lean_obj_tag(v___x_4480_) == 0)
{
uint8_t v___x_4481_; 
v___x_4481_ = 0;
return v___x_4481_;
}
else
{
uint8_t v___x_4482_; 
lean_dec_ref_known(v___x_4480_, 1);
v___x_4482_ = 1;
return v___x_4482_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_any___boxed(lean_object* v_u_4483_, lean_object* v_p_4484_){
_start:
{
uint8_t v_res_4485_; lean_object* v_r_4486_; 
v_res_4485_ = l_Lean_Level_any(v_u_4483_, v_p_4484_);
v_r_4486_ = lean_box(v_res_4485_);
return v_r_4486_;
}
}
LEAN_EXPORT lean_object* l_Lean_Nat_toLevel(lean_object* v_n_4487_){
_start:
{
lean_object* v___x_4488_; 
v___x_4488_ = l_Lean_Level_ofNat(v_n_4487_);
return v___x_4488_;
}
}
LEAN_EXPORT lean_object* l_Lean_Nat_toLevel___boxed(lean_object* v_n_4489_){
_start:
{
lean_object* v_res_4490_; 
v_res_4490_ = l_Lean_Nat_toLevel(v_n_4489_);
lean_dec(v_n_4489_);
return v_res_4490_;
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
