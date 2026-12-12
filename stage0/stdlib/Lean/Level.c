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
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_normLtAux_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_normLtAux_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_Canonical_normalizeAux_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_Canonical_normalizeAux_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_Canonical_normalizeAux_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_Canonical_normalizeAux_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_subsumeVars(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_Canonical_subsumeVars_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_Canonical_subsumeVars_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_Canonical_subset_match__1_splitter___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_Canonical_subset_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_Canonical_subset_match__1_splitter(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_Canonical_subset_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_geq_go_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_geq_go_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_isIMax_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_isIMax_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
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
uint64_t v___x_438_; uint64_t v___x_439_; uint64_t v___x_440_; uint64_t v___x_441_; uint64_t v___x_442_; uint64_t v___x_443_; uint64_t v___x_444_; uint8_t v___y_446_; lean_object* v___y_447_; uint8_t v___y_448_; lean_object* v___y_452_; uint8_t v___y_453_; lean_object* v___y_457_; uint32_t v___x_462_; lean_object* v___x_463_; uint32_t v___x_464_; lean_object* v___x_465_; uint8_t v___x_466_; 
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
v___x_449_ = lean_level_mk_data(v___x_444_, v___y_447_, v___y_446_, v___y_448_);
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
v___y_446_ = v___y_453_;
v___y_447_ = v___y_452_;
v___y_448_ = v___x_455_;
goto v___jp_445_;
}
else
{
v___y_446_ = v___y_453_;
v___y_447_ = v___y_452_;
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
uint64_t v___x_469_; uint64_t v___x_470_; uint64_t v___x_471_; uint64_t v___x_472_; uint64_t v___x_473_; uint64_t v___x_474_; uint64_t v___x_475_; uint8_t v___y_477_; lean_object* v___y_478_; uint8_t v___y_479_; lean_object* v___y_483_; uint8_t v___y_484_; lean_object* v___y_488_; uint32_t v___x_493_; lean_object* v___x_494_; uint32_t v___x_495_; lean_object* v___x_496_; uint8_t v___x_497_; 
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
v___x_480_ = lean_level_mk_data(v___x_475_, v___y_478_, v___y_477_, v___y_479_);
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
v___y_477_ = v___y_484_;
v___y_478_ = v___y_483_;
v___y_479_ = v___x_486_;
goto v___jp_476_;
}
else
{
v___y_477_ = v___y_484_;
v___y_478_ = v___y_483_;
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
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_normLtAux_match__1_splitter___redArg(lean_object* v_x_992_, lean_object* v_x_993_, lean_object* v_x_994_, lean_object* v_x_995_, lean_object* v_h__1_996_, lean_object* v_h__2_997_, lean_object* v_h__3_998_, lean_object* v_h__4_999_, lean_object* v_h__5_1000_, lean_object* v_h__6_1001_, lean_object* v_h__7_1002_){
_start:
{
switch(lean_obj_tag(v_x_992_))
{
case 1:
{
lean_object* v_a_1003_; lean_object* v___x_1004_; 
lean_dec(v_h__7_1002_);
lean_dec(v_h__6_1001_);
lean_dec(v_h__5_1000_);
lean_dec(v_h__4_999_);
lean_dec(v_h__3_998_);
lean_dec(v_h__2_997_);
v_a_1003_ = lean_ctor_get(v_x_992_, 0);
lean_inc(v_a_1003_);
lean_dec_ref_known(v_x_992_, 1);
v___x_1004_ = lean_apply_4(v_h__1_996_, v_a_1003_, v_x_993_, v_x_994_, v_x_995_);
return v___x_1004_;
}
case 2:
{
lean_dec(v_h__6_1001_);
lean_dec(v_h__5_1000_);
lean_dec(v_h__4_999_);
lean_dec(v_h__1_996_);
switch(lean_obj_tag(v_x_994_))
{
case 1:
{
lean_object* v_a_1005_; lean_object* v___x_1006_; 
lean_dec(v_h__7_1002_);
lean_dec(v_h__3_998_);
v_a_1005_ = lean_ctor_get(v_x_994_, 0);
lean_inc(v_a_1005_);
lean_dec_ref_known(v_x_994_, 1);
v___x_1006_ = lean_apply_5(v_h__2_997_, v_x_992_, v_x_993_, v_a_1005_, v_x_995_, lean_box(0));
return v___x_1006_;
}
case 2:
{
lean_object* v_a_1007_; lean_object* v_a_1008_; lean_object* v_a_1009_; lean_object* v_a_1010_; lean_object* v___x_1011_; 
lean_dec(v_h__7_1002_);
lean_dec(v_h__2_997_);
v_a_1007_ = lean_ctor_get(v_x_992_, 0);
lean_inc(v_a_1007_);
v_a_1008_ = lean_ctor_get(v_x_992_, 1);
lean_inc(v_a_1008_);
lean_dec_ref_known(v_x_992_, 2);
v_a_1009_ = lean_ctor_get(v_x_994_, 0);
lean_inc(v_a_1009_);
v_a_1010_ = lean_ctor_get(v_x_994_, 1);
lean_inc(v_a_1010_);
lean_dec_ref_known(v_x_994_, 2);
v___x_1011_ = lean_apply_6(v_h__3_998_, v_a_1007_, v_a_1008_, v_x_993_, v_a_1009_, v_a_1010_, v_x_995_);
return v___x_1011_;
}
default: 
{
lean_object* v___x_1012_; 
lean_dec(v_h__3_998_);
lean_dec(v_h__2_997_);
v___x_1012_ = lean_apply_10(v_h__7_1002_, v_x_992_, v_x_993_, v_x_994_, v_x_995_, lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_1012_;
}
}
}
case 3:
{
lean_dec(v_h__6_1001_);
lean_dec(v_h__5_1000_);
lean_dec(v_h__3_998_);
lean_dec(v_h__1_996_);
switch(lean_obj_tag(v_x_994_))
{
case 1:
{
lean_object* v_a_1013_; lean_object* v___x_1014_; 
lean_dec(v_h__7_1002_);
lean_dec(v_h__4_999_);
v_a_1013_ = lean_ctor_get(v_x_994_, 0);
lean_inc(v_a_1013_);
lean_dec_ref_known(v_x_994_, 1);
v___x_1014_ = lean_apply_5(v_h__2_997_, v_x_992_, v_x_993_, v_a_1013_, v_x_995_, lean_box(0));
return v___x_1014_;
}
case 3:
{
lean_object* v_a_1015_; lean_object* v_a_1016_; lean_object* v_a_1017_; lean_object* v_a_1018_; lean_object* v___x_1019_; 
lean_dec(v_h__7_1002_);
lean_dec(v_h__2_997_);
v_a_1015_ = lean_ctor_get(v_x_992_, 0);
lean_inc(v_a_1015_);
v_a_1016_ = lean_ctor_get(v_x_992_, 1);
lean_inc(v_a_1016_);
lean_dec_ref_known(v_x_992_, 2);
v_a_1017_ = lean_ctor_get(v_x_994_, 0);
lean_inc(v_a_1017_);
v_a_1018_ = lean_ctor_get(v_x_994_, 1);
lean_inc(v_a_1018_);
lean_dec_ref_known(v_x_994_, 2);
v___x_1019_ = lean_apply_6(v_h__4_999_, v_a_1015_, v_a_1016_, v_x_993_, v_a_1017_, v_a_1018_, v_x_995_);
return v___x_1019_;
}
default: 
{
lean_object* v___x_1020_; 
lean_dec(v_h__4_999_);
lean_dec(v_h__2_997_);
v___x_1020_ = lean_apply_10(v_h__7_1002_, v_x_992_, v_x_993_, v_x_994_, v_x_995_, lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_1020_;
}
}
}
case 4:
{
lean_dec(v_h__6_1001_);
lean_dec(v_h__4_999_);
lean_dec(v_h__3_998_);
lean_dec(v_h__1_996_);
switch(lean_obj_tag(v_x_994_))
{
case 1:
{
lean_object* v_a_1021_; lean_object* v___x_1022_; 
lean_dec(v_h__7_1002_);
lean_dec(v_h__5_1000_);
v_a_1021_ = lean_ctor_get(v_x_994_, 0);
lean_inc(v_a_1021_);
lean_dec_ref_known(v_x_994_, 1);
v___x_1022_ = lean_apply_5(v_h__2_997_, v_x_992_, v_x_993_, v_a_1021_, v_x_995_, lean_box(0));
return v___x_1022_;
}
case 4:
{
lean_object* v_a_1023_; lean_object* v_a_1024_; lean_object* v___x_1025_; 
lean_dec(v_h__7_1002_);
lean_dec(v_h__2_997_);
v_a_1023_ = lean_ctor_get(v_x_992_, 0);
lean_inc(v_a_1023_);
lean_dec_ref_known(v_x_992_, 1);
v_a_1024_ = lean_ctor_get(v_x_994_, 0);
lean_inc(v_a_1024_);
lean_dec_ref_known(v_x_994_, 1);
v___x_1025_ = lean_apply_4(v_h__5_1000_, v_a_1023_, v_x_993_, v_a_1024_, v_x_995_);
return v___x_1025_;
}
default: 
{
lean_object* v___x_1026_; 
lean_dec(v_h__5_1000_);
lean_dec(v_h__2_997_);
v___x_1026_ = lean_apply_10(v_h__7_1002_, v_x_992_, v_x_993_, v_x_994_, v_x_995_, lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_1026_;
}
}
}
case 5:
{
lean_dec(v_h__5_1000_);
lean_dec(v_h__4_999_);
lean_dec(v_h__3_998_);
lean_dec(v_h__1_996_);
switch(lean_obj_tag(v_x_994_))
{
case 1:
{
lean_object* v_a_1027_; lean_object* v___x_1028_; 
lean_dec(v_h__7_1002_);
lean_dec(v_h__6_1001_);
v_a_1027_ = lean_ctor_get(v_x_994_, 0);
lean_inc(v_a_1027_);
lean_dec_ref_known(v_x_994_, 1);
v___x_1028_ = lean_apply_5(v_h__2_997_, v_x_992_, v_x_993_, v_a_1027_, v_x_995_, lean_box(0));
return v___x_1028_;
}
case 5:
{
lean_object* v_a_1029_; lean_object* v_a_1030_; lean_object* v___x_1031_; 
lean_dec(v_h__7_1002_);
lean_dec(v_h__2_997_);
v_a_1029_ = lean_ctor_get(v_x_992_, 0);
lean_inc(v_a_1029_);
lean_dec_ref_known(v_x_992_, 1);
v_a_1030_ = lean_ctor_get(v_x_994_, 0);
lean_inc(v_a_1030_);
lean_dec_ref_known(v_x_994_, 1);
v___x_1031_ = lean_apply_4(v_h__6_1001_, v_a_1029_, v_x_993_, v_a_1030_, v_x_995_);
return v___x_1031_;
}
default: 
{
lean_object* v___x_1032_; 
lean_dec(v_h__6_1001_);
lean_dec(v_h__2_997_);
v___x_1032_ = lean_apply_10(v_h__7_1002_, v_x_992_, v_x_993_, v_x_994_, v_x_995_, lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_1032_;
}
}
}
default: 
{
lean_dec(v_h__6_1001_);
lean_dec(v_h__5_1000_);
lean_dec(v_h__4_999_);
lean_dec(v_h__3_998_);
lean_dec(v_h__1_996_);
if (lean_obj_tag(v_x_994_) == 1)
{
lean_object* v_a_1033_; lean_object* v___x_1034_; 
lean_dec(v_h__7_1002_);
v_a_1033_ = lean_ctor_get(v_x_994_, 0);
lean_inc(v_a_1033_);
lean_dec_ref_known(v_x_994_, 1);
v___x_1034_ = lean_apply_5(v_h__2_997_, v_x_992_, v_x_993_, v_a_1033_, v_x_995_, lean_box(0));
return v___x_1034_;
}
else
{
lean_object* v___x_1035_; 
lean_dec(v_h__2_997_);
v___x_1035_ = lean_apply_10(v_h__7_1002_, v_x_992_, v_x_993_, v_x_994_, v_x_995_, lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_1035_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_normLtAux_match__1_splitter(lean_object* v_motive_1036_, lean_object* v_x_1037_, lean_object* v_x_1038_, lean_object* v_x_1039_, lean_object* v_x_1040_, lean_object* v_h__1_1041_, lean_object* v_h__2_1042_, lean_object* v_h__3_1043_, lean_object* v_h__4_1044_, lean_object* v_h__5_1045_, lean_object* v_h__6_1046_, lean_object* v_h__7_1047_){
_start:
{
switch(lean_obj_tag(v_x_1037_))
{
case 1:
{
lean_object* v_a_1048_; lean_object* v___x_1049_; 
lean_dec(v_h__7_1047_);
lean_dec(v_h__6_1046_);
lean_dec(v_h__5_1045_);
lean_dec(v_h__4_1044_);
lean_dec(v_h__3_1043_);
lean_dec(v_h__2_1042_);
v_a_1048_ = lean_ctor_get(v_x_1037_, 0);
lean_inc(v_a_1048_);
lean_dec_ref_known(v_x_1037_, 1);
v___x_1049_ = lean_apply_4(v_h__1_1041_, v_a_1048_, v_x_1038_, v_x_1039_, v_x_1040_);
return v___x_1049_;
}
case 2:
{
lean_dec(v_h__6_1046_);
lean_dec(v_h__5_1045_);
lean_dec(v_h__4_1044_);
lean_dec(v_h__1_1041_);
switch(lean_obj_tag(v_x_1039_))
{
case 1:
{
lean_object* v_a_1050_; lean_object* v___x_1051_; 
lean_dec(v_h__7_1047_);
lean_dec(v_h__3_1043_);
v_a_1050_ = lean_ctor_get(v_x_1039_, 0);
lean_inc(v_a_1050_);
lean_dec_ref_known(v_x_1039_, 1);
v___x_1051_ = lean_apply_5(v_h__2_1042_, v_x_1037_, v_x_1038_, v_a_1050_, v_x_1040_, lean_box(0));
return v___x_1051_;
}
case 2:
{
lean_object* v_a_1052_; lean_object* v_a_1053_; lean_object* v_a_1054_; lean_object* v_a_1055_; lean_object* v___x_1056_; 
lean_dec(v_h__7_1047_);
lean_dec(v_h__2_1042_);
v_a_1052_ = lean_ctor_get(v_x_1037_, 0);
lean_inc(v_a_1052_);
v_a_1053_ = lean_ctor_get(v_x_1037_, 1);
lean_inc(v_a_1053_);
lean_dec_ref_known(v_x_1037_, 2);
v_a_1054_ = lean_ctor_get(v_x_1039_, 0);
lean_inc(v_a_1054_);
v_a_1055_ = lean_ctor_get(v_x_1039_, 1);
lean_inc(v_a_1055_);
lean_dec_ref_known(v_x_1039_, 2);
v___x_1056_ = lean_apply_6(v_h__3_1043_, v_a_1052_, v_a_1053_, v_x_1038_, v_a_1054_, v_a_1055_, v_x_1040_);
return v___x_1056_;
}
default: 
{
lean_object* v___x_1057_; 
lean_dec(v_h__3_1043_);
lean_dec(v_h__2_1042_);
v___x_1057_ = lean_apply_10(v_h__7_1047_, v_x_1037_, v_x_1038_, v_x_1039_, v_x_1040_, lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_1057_;
}
}
}
case 3:
{
lean_dec(v_h__6_1046_);
lean_dec(v_h__5_1045_);
lean_dec(v_h__3_1043_);
lean_dec(v_h__1_1041_);
switch(lean_obj_tag(v_x_1039_))
{
case 1:
{
lean_object* v_a_1058_; lean_object* v___x_1059_; 
lean_dec(v_h__7_1047_);
lean_dec(v_h__4_1044_);
v_a_1058_ = lean_ctor_get(v_x_1039_, 0);
lean_inc(v_a_1058_);
lean_dec_ref_known(v_x_1039_, 1);
v___x_1059_ = lean_apply_5(v_h__2_1042_, v_x_1037_, v_x_1038_, v_a_1058_, v_x_1040_, lean_box(0));
return v___x_1059_;
}
case 3:
{
lean_object* v_a_1060_; lean_object* v_a_1061_; lean_object* v_a_1062_; lean_object* v_a_1063_; lean_object* v___x_1064_; 
lean_dec(v_h__7_1047_);
lean_dec(v_h__2_1042_);
v_a_1060_ = lean_ctor_get(v_x_1037_, 0);
lean_inc(v_a_1060_);
v_a_1061_ = lean_ctor_get(v_x_1037_, 1);
lean_inc(v_a_1061_);
lean_dec_ref_known(v_x_1037_, 2);
v_a_1062_ = lean_ctor_get(v_x_1039_, 0);
lean_inc(v_a_1062_);
v_a_1063_ = lean_ctor_get(v_x_1039_, 1);
lean_inc(v_a_1063_);
lean_dec_ref_known(v_x_1039_, 2);
v___x_1064_ = lean_apply_6(v_h__4_1044_, v_a_1060_, v_a_1061_, v_x_1038_, v_a_1062_, v_a_1063_, v_x_1040_);
return v___x_1064_;
}
default: 
{
lean_object* v___x_1065_; 
lean_dec(v_h__4_1044_);
lean_dec(v_h__2_1042_);
v___x_1065_ = lean_apply_10(v_h__7_1047_, v_x_1037_, v_x_1038_, v_x_1039_, v_x_1040_, lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_1065_;
}
}
}
case 4:
{
lean_dec(v_h__6_1046_);
lean_dec(v_h__4_1044_);
lean_dec(v_h__3_1043_);
lean_dec(v_h__1_1041_);
switch(lean_obj_tag(v_x_1039_))
{
case 1:
{
lean_object* v_a_1066_; lean_object* v___x_1067_; 
lean_dec(v_h__7_1047_);
lean_dec(v_h__5_1045_);
v_a_1066_ = lean_ctor_get(v_x_1039_, 0);
lean_inc(v_a_1066_);
lean_dec_ref_known(v_x_1039_, 1);
v___x_1067_ = lean_apply_5(v_h__2_1042_, v_x_1037_, v_x_1038_, v_a_1066_, v_x_1040_, lean_box(0));
return v___x_1067_;
}
case 4:
{
lean_object* v_a_1068_; lean_object* v_a_1069_; lean_object* v___x_1070_; 
lean_dec(v_h__7_1047_);
lean_dec(v_h__2_1042_);
v_a_1068_ = lean_ctor_get(v_x_1037_, 0);
lean_inc(v_a_1068_);
lean_dec_ref_known(v_x_1037_, 1);
v_a_1069_ = lean_ctor_get(v_x_1039_, 0);
lean_inc(v_a_1069_);
lean_dec_ref_known(v_x_1039_, 1);
v___x_1070_ = lean_apply_4(v_h__5_1045_, v_a_1068_, v_x_1038_, v_a_1069_, v_x_1040_);
return v___x_1070_;
}
default: 
{
lean_object* v___x_1071_; 
lean_dec(v_h__5_1045_);
lean_dec(v_h__2_1042_);
v___x_1071_ = lean_apply_10(v_h__7_1047_, v_x_1037_, v_x_1038_, v_x_1039_, v_x_1040_, lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_1071_;
}
}
}
case 5:
{
lean_dec(v_h__5_1045_);
lean_dec(v_h__4_1044_);
lean_dec(v_h__3_1043_);
lean_dec(v_h__1_1041_);
switch(lean_obj_tag(v_x_1039_))
{
case 1:
{
lean_object* v_a_1072_; lean_object* v___x_1073_; 
lean_dec(v_h__7_1047_);
lean_dec(v_h__6_1046_);
v_a_1072_ = lean_ctor_get(v_x_1039_, 0);
lean_inc(v_a_1072_);
lean_dec_ref_known(v_x_1039_, 1);
v___x_1073_ = lean_apply_5(v_h__2_1042_, v_x_1037_, v_x_1038_, v_a_1072_, v_x_1040_, lean_box(0));
return v___x_1073_;
}
case 5:
{
lean_object* v_a_1074_; lean_object* v_a_1075_; lean_object* v___x_1076_; 
lean_dec(v_h__7_1047_);
lean_dec(v_h__2_1042_);
v_a_1074_ = lean_ctor_get(v_x_1037_, 0);
lean_inc(v_a_1074_);
lean_dec_ref_known(v_x_1037_, 1);
v_a_1075_ = lean_ctor_get(v_x_1039_, 0);
lean_inc(v_a_1075_);
lean_dec_ref_known(v_x_1039_, 1);
v___x_1076_ = lean_apply_4(v_h__6_1046_, v_a_1074_, v_x_1038_, v_a_1075_, v_x_1040_);
return v___x_1076_;
}
default: 
{
lean_object* v___x_1077_; 
lean_dec(v_h__6_1046_);
lean_dec(v_h__2_1042_);
v___x_1077_ = lean_apply_10(v_h__7_1047_, v_x_1037_, v_x_1038_, v_x_1039_, v_x_1040_, lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_1077_;
}
}
}
default: 
{
lean_dec(v_h__6_1046_);
lean_dec(v_h__5_1045_);
lean_dec(v_h__4_1044_);
lean_dec(v_h__3_1043_);
lean_dec(v_h__1_1041_);
if (lean_obj_tag(v_x_1039_) == 1)
{
lean_object* v_a_1078_; lean_object* v___x_1079_; 
lean_dec(v_h__7_1047_);
v_a_1078_ = lean_ctor_get(v_x_1039_, 0);
lean_inc(v_a_1078_);
lean_dec_ref_known(v_x_1039_, 1);
v___x_1079_ = lean_apply_5(v_h__2_1042_, v_x_1037_, v_x_1038_, v_a_1078_, v_x_1040_, lean_box(0));
return v___x_1079_;
}
else
{
lean_object* v___x_1080_; 
lean_dec(v_h__2_1042_);
v___x_1080_ = lean_apply_10(v_h__7_1047_, v_x_1037_, v_x_1038_, v_x_1039_, v_x_1040_, lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_1080_;
}
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_Level_normLt(lean_object* v_l_u2081_1081_, lean_object* v_l_u2082_1082_){
_start:
{
lean_object* v___x_1083_; uint8_t v___x_1084_; 
v___x_1083_ = lean_unsigned_to_nat(0u);
v___x_1084_ = l_Lean_Level_normLtAux(v_l_u2081_1081_, v___x_1083_, v_l_u2082_1082_, v___x_1083_);
return v___x_1084_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_normLt___boxed(lean_object* v_l_u2081_1085_, lean_object* v_l_u2082_1086_){
_start:
{
uint8_t v_res_1087_; lean_object* v_r_1088_; 
v_res_1087_ = l_Lean_Level_normLt(v_l_u2081_1085_, v_l_u2082_1086_);
lean_dec(v_l_u2082_1086_);
lean_dec(v_l_u2081_1085_);
v_r_1088_ = lean_box(v_res_1087_);
return v_r_1088_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_isAlreadyNormalizedCheap(lean_object* v_x_1089_){
_start:
{
switch(lean_obj_tag(v_x_1089_))
{
case 0:
{
uint8_t v___x_1090_; 
v___x_1090_ = 1;
return v___x_1090_;
}
case 4:
{
uint8_t v___x_1091_; 
v___x_1091_ = 1;
return v___x_1091_;
}
case 5:
{
uint8_t v___x_1092_; 
v___x_1092_ = 1;
return v___x_1092_;
}
case 1:
{
lean_object* v_a_1093_; 
v_a_1093_ = lean_ctor_get(v_x_1089_, 0);
v_x_1089_ = v_a_1093_;
goto _start;
}
default: 
{
uint8_t v___x_1095_; 
v___x_1095_ = 0;
return v___x_1095_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_isAlreadyNormalizedCheap___boxed(lean_object* v_x_1096_){
_start:
{
uint8_t v_res_1097_; lean_object* v_r_1098_; 
v_res_1097_ = l_Lean_Level_isAlreadyNormalizedCheap(v_x_1096_);
lean_dec(v_x_1096_);
v_r_1098_ = lean_box(v_res_1097_);
return v_r_1098_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_mkIMaxAux(lean_object* v_x_1099_, lean_object* v_x_1100_){
_start:
{
lean_object* v_u_u2081_1102_; lean_object* v_u_u2082_1103_; 
if (lean_obj_tag(v_x_1100_) == 0)
{
lean_dec(v_x_1099_);
return v_x_1100_;
}
else
{
switch(lean_obj_tag(v_x_1099_))
{
case 0:
{
return v_x_1100_;
}
case 1:
{
lean_object* v_a_1106_; 
v_a_1106_ = lean_ctor_get(v_x_1099_, 0);
if (lean_obj_tag(v_a_1106_) == 0)
{
lean_dec_ref_known(v_x_1099_, 1);
return v_x_1100_;
}
else
{
v_u_u2081_1102_ = v_x_1099_;
v_u_u2082_1103_ = v_x_1100_;
goto v___jp_1101_;
}
}
default: 
{
v_u_u2081_1102_ = v_x_1099_;
v_u_u2082_1103_ = v_x_1100_;
goto v___jp_1101_;
}
}
}
v___jp_1101_:
{
uint8_t v___x_1104_; 
v___x_1104_ = lean_level_eq(v_u_u2081_1102_, v_u_u2082_1103_);
if (v___x_1104_ == 0)
{
lean_object* v___x_1105_; 
v___x_1105_ = l_Lean_Level_imax___override(v_u_u2081_1102_, v_u_u2082_1103_);
return v___x_1105_;
}
else
{
lean_dec(v_u_u2082_1103_);
return v_u_u2081_1102_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_getMaxArgsAux(lean_object* v_normalize_1107_, lean_object* v_x_1108_, uint8_t v_x_1109_, lean_object* v_x_1110_){
_start:
{
if (lean_obj_tag(v_x_1108_) == 2)
{
lean_object* v_a_1111_; lean_object* v_a_1112_; lean_object* v___x_1113_; 
v_a_1111_ = lean_ctor_get(v_x_1108_, 0);
lean_inc(v_a_1111_);
v_a_1112_ = lean_ctor_get(v_x_1108_, 1);
lean_inc(v_a_1112_);
lean_dec_ref_known(v_x_1108_, 2);
lean_inc_ref(v_normalize_1107_);
v___x_1113_ = l___private_Lean_Level_0__Lean_Level_getMaxArgsAux(v_normalize_1107_, v_a_1111_, v_x_1109_, v_x_1110_);
v_x_1108_ = v_a_1112_;
v_x_1110_ = v___x_1113_;
goto _start;
}
else
{
if (v_x_1109_ == 0)
{
lean_object* v___x_1115_; uint8_t v___x_1116_; 
lean_inc_ref(v_normalize_1107_);
v___x_1115_ = lean_apply_1(v_normalize_1107_, v_x_1108_);
v___x_1116_ = 1;
v_x_1108_ = v___x_1115_;
v_x_1109_ = v___x_1116_;
goto _start;
}
else
{
lean_object* v___x_1118_; 
lean_dec_ref(v_normalize_1107_);
v___x_1118_ = lean_array_push(v_x_1110_, v_x_1108_);
return v___x_1118_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_getMaxArgsAux___boxed(lean_object* v_normalize_1119_, lean_object* v_x_1120_, lean_object* v_x_1121_, lean_object* v_x_1122_){
_start:
{
uint8_t v_x_31__boxed_1123_; lean_object* v_res_1124_; 
v_x_31__boxed_1123_ = lean_unbox(v_x_1121_);
v_res_1124_ = l___private_Lean_Level_0__Lean_Level_getMaxArgsAux(v_normalize_1119_, v_x_1120_, v_x_31__boxed_1123_, v_x_1122_);
return v_res_1124_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_accMax(lean_object* v_result_1125_, lean_object* v_prev_1126_, lean_object* v_offset_1127_){
_start:
{
uint8_t v___x_1128_; 
v___x_1128_ = l_Lean_Level_isZero(v_result_1125_);
if (v___x_1128_ == 0)
{
lean_object* v___x_1129_; lean_object* v___x_1130_; 
v___x_1129_ = l_Lean_Level_addOffsetAux(v_offset_1127_, v_prev_1126_);
v___x_1130_ = l_Lean_Level_max___override(v_result_1125_, v___x_1129_);
return v___x_1130_;
}
else
{
lean_object* v___x_1131_; 
lean_dec(v_result_1125_);
v___x_1131_ = l_Lean_Level_addOffsetAux(v_offset_1127_, v_prev_1126_);
return v___x_1131_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_mkMaxAux(lean_object* v_lvls_1132_, lean_object* v_extraK_1133_, lean_object* v_i_1134_, lean_object* v_prev_1135_, lean_object* v_prevK_1136_, lean_object* v_result_1137_){
_start:
{
lean_object* v___x_1138_; uint8_t v___x_1139_; 
v___x_1138_ = lean_array_get_size(v_lvls_1132_);
v___x_1139_ = lean_nat_dec_lt(v_i_1134_, v___x_1138_);
if (v___x_1139_ == 0)
{
lean_object* v___x_1140_; lean_object* v___x_1141_; 
lean_dec(v_i_1134_);
v___x_1140_ = lean_nat_add(v_extraK_1133_, v_prevK_1136_);
lean_dec(v_prevK_1136_);
v___x_1141_ = l___private_Lean_Level_0__Lean_Level_accMax(v_result_1137_, v_prev_1135_, v___x_1140_);
return v___x_1141_;
}
else
{
lean_object* v_lvl_1142_; lean_object* v_curr_1143_; lean_object* v_currK_1144_; uint8_t v___x_1145_; 
v_lvl_1142_ = lean_array_fget_borrowed(v_lvls_1132_, v_i_1134_);
v_curr_1143_ = l_Lean_Level_getLevelOffset(v_lvl_1142_);
v_currK_1144_ = l_Lean_Level_getOffset(v_lvl_1142_);
v___x_1145_ = lean_level_eq(v_curr_1143_, v_prev_1135_);
if (v___x_1145_ == 0)
{
lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; 
v___x_1146_ = lean_unsigned_to_nat(1u);
v___x_1147_ = lean_nat_add(v_i_1134_, v___x_1146_);
lean_dec(v_i_1134_);
v___x_1148_ = lean_nat_add(v_extraK_1133_, v_prevK_1136_);
lean_dec(v_prevK_1136_);
v___x_1149_ = l___private_Lean_Level_0__Lean_Level_accMax(v_result_1137_, v_prev_1135_, v___x_1148_);
v_i_1134_ = v___x_1147_;
v_prev_1135_ = v_curr_1143_;
v_prevK_1136_ = v_currK_1144_;
v_result_1137_ = v___x_1149_;
goto _start;
}
else
{
lean_object* v___x_1151_; lean_object* v___x_1152_; 
lean_dec(v_prevK_1136_);
lean_dec(v_prev_1135_);
v___x_1151_ = lean_unsigned_to_nat(1u);
v___x_1152_ = lean_nat_add(v_i_1134_, v___x_1151_);
lean_dec(v_i_1134_);
v_i_1134_ = v___x_1152_;
v_prev_1135_ = v_curr_1143_;
v_prevK_1136_ = v_currK_1144_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_mkMaxAux___boxed(lean_object* v_lvls_1154_, lean_object* v_extraK_1155_, lean_object* v_i_1156_, lean_object* v_prev_1157_, lean_object* v_prevK_1158_, lean_object* v_result_1159_){
_start:
{
lean_object* v_res_1160_; 
v_res_1160_ = l___private_Lean_Level_0__Lean_Level_mkMaxAux(v_lvls_1154_, v_extraK_1155_, v_i_1156_, v_prev_1157_, v_prevK_1158_, v_result_1159_);
lean_dec(v_extraK_1155_);
lean_dec_ref(v_lvls_1154_);
return v_res_1160_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_skipExplicit(lean_object* v_lvls_1161_, lean_object* v_i_1162_){
_start:
{
lean_object* v___x_1163_; uint8_t v___x_1164_; 
v___x_1163_ = lean_array_get_size(v_lvls_1161_);
v___x_1164_ = lean_nat_dec_lt(v_i_1162_, v___x_1163_);
if (v___x_1164_ == 0)
{
return v_i_1162_;
}
else
{
lean_object* v_lvl_1165_; lean_object* v___x_1166_; uint8_t v___x_1167_; 
v_lvl_1165_ = lean_array_fget_borrowed(v_lvls_1161_, v_i_1162_);
v___x_1166_ = l_Lean_Level_getLevelOffset(v_lvl_1165_);
v___x_1167_ = l_Lean_Level_isZero(v___x_1166_);
lean_dec(v___x_1166_);
if (v___x_1167_ == 0)
{
return v_i_1162_;
}
else
{
lean_object* v___x_1168_; lean_object* v___x_1169_; 
v___x_1168_ = lean_unsigned_to_nat(1u);
v___x_1169_ = lean_nat_add(v_i_1162_, v___x_1168_);
lean_dec(v_i_1162_);
v_i_1162_ = v___x_1169_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_skipExplicit___boxed(lean_object* v_lvls_1171_, lean_object* v_i_1172_){
_start:
{
lean_object* v_res_1173_; 
v_res_1173_ = l___private_Lean_Level_0__Lean_Level_skipExplicit(v_lvls_1171_, v_i_1172_);
lean_dec_ref(v_lvls_1171_);
return v_res_1173_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Level_0__Lean_Level_isExplicitSubsumedAux(lean_object* v_lvls_1174_, lean_object* v_maxExplicit_1175_, lean_object* v_i_1176_){
_start:
{
lean_object* v___x_1177_; uint8_t v___x_1178_; 
v___x_1177_ = lean_array_get_size(v_lvls_1174_);
v___x_1178_ = lean_nat_dec_lt(v_i_1176_, v___x_1177_);
if (v___x_1178_ == 0)
{
lean_dec(v_i_1176_);
return v___x_1178_;
}
else
{
lean_object* v_lvl_1179_; lean_object* v___x_1180_; uint8_t v___x_1181_; 
v_lvl_1179_ = lean_array_fget_borrowed(v_lvls_1174_, v_i_1176_);
v___x_1180_ = l_Lean_Level_getOffset(v_lvl_1179_);
v___x_1181_ = lean_nat_dec_le(v_maxExplicit_1175_, v___x_1180_);
lean_dec(v___x_1180_);
if (v___x_1181_ == 0)
{
lean_object* v___x_1182_; lean_object* v___x_1183_; 
v___x_1182_ = lean_unsigned_to_nat(1u);
v___x_1183_ = lean_nat_add(v_i_1176_, v___x_1182_);
lean_dec(v_i_1176_);
v_i_1176_ = v___x_1183_;
goto _start;
}
else
{
lean_dec(v_i_1176_);
return v___x_1181_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_isExplicitSubsumedAux___boxed(lean_object* v_lvls_1185_, lean_object* v_maxExplicit_1186_, lean_object* v_i_1187_){
_start:
{
uint8_t v_res_1188_; lean_object* v_r_1189_; 
v_res_1188_ = l___private_Lean_Level_0__Lean_Level_isExplicitSubsumedAux(v_lvls_1185_, v_maxExplicit_1186_, v_i_1187_);
lean_dec(v_maxExplicit_1186_);
lean_dec_ref(v_lvls_1185_);
v_r_1189_ = lean_box(v_res_1188_);
return v_r_1189_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Level_0__Lean_Level_isExplicitSubsumed(lean_object* v_lvls_1190_, lean_object* v_firstNonExplicit_1191_){
_start:
{
lean_object* v___x_1192_; uint8_t v___x_1193_; 
v___x_1192_ = lean_unsigned_to_nat(0u);
v___x_1193_ = lean_nat_dec_eq(v_firstNonExplicit_1191_, v___x_1192_);
if (v___x_1193_ == 0)
{
lean_object* v___x_1194_; lean_object* v___x_1195_; lean_object* v___x_1196_; lean_object* v___x_1197_; lean_object* v_max_1198_; uint8_t v___x_1199_; 
v___x_1194_ = lean_box(0);
v___x_1195_ = lean_unsigned_to_nat(1u);
v___x_1196_ = lean_nat_sub(v_firstNonExplicit_1191_, v___x_1195_);
v___x_1197_ = lean_array_get_borrowed(v___x_1194_, v_lvls_1190_, v___x_1196_);
lean_dec(v___x_1196_);
v_max_1198_ = l_Lean_Level_getOffset(v___x_1197_);
v___x_1199_ = l___private_Lean_Level_0__Lean_Level_isExplicitSubsumedAux(v_lvls_1190_, v_max_1198_, v_firstNonExplicit_1191_);
lean_dec(v_max_1198_);
return v___x_1199_;
}
else
{
uint8_t v___x_1200_; 
lean_dec(v_firstNonExplicit_1191_);
v___x_1200_ = 0;
return v___x_1200_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_isExplicitSubsumed___boxed(lean_object* v_lvls_1201_, lean_object* v_firstNonExplicit_1202_){
_start:
{
uint8_t v_res_1203_; lean_object* v_r_1204_; 
v_res_1203_ = l___private_Lean_Level_0__Lean_Level_isExplicitSubsumed(v_lvls_1201_, v_firstNonExplicit_1202_);
lean_dec_ref(v_lvls_1201_);
v_r_1204_ = lean_box(v_res_1203_);
return v_r_1204_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Level_normalize_spec__2(lean_object* v_msg_1205_){
_start:
{
lean_object* v___x_1206_; lean_object* v___x_1207_; 
v___x_1206_ = lean_box(0);
v___x_1207_ = lean_panic_fn_borrowed(v___x_1206_, v_msg_1205_);
return v___x_1207_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1_spec__1___redArg(lean_object* v_hi_1208_, lean_object* v_pivot_1209_, lean_object* v_as_1210_, lean_object* v_i_1211_, lean_object* v_k_1212_){
_start:
{
uint8_t v___x_1213_; 
v___x_1213_ = lean_nat_dec_lt(v_k_1212_, v_hi_1208_);
if (v___x_1213_ == 0)
{
lean_object* v___x_1214_; lean_object* v___x_1215_; 
lean_dec(v_k_1212_);
v___x_1214_ = lean_array_fswap(v_as_1210_, v_i_1211_, v_hi_1208_);
v___x_1215_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1215_, 0, v_i_1211_);
lean_ctor_set(v___x_1215_, 1, v___x_1214_);
return v___x_1215_;
}
else
{
lean_object* v___x_1216_; uint8_t v___x_1217_; 
v___x_1216_ = lean_array_fget_borrowed(v_as_1210_, v_k_1212_);
v___x_1217_ = l_Lean_Level_normLt(v___x_1216_, v_pivot_1209_);
if (v___x_1217_ == 0)
{
lean_object* v___x_1218_; lean_object* v___x_1219_; 
v___x_1218_ = lean_unsigned_to_nat(1u);
v___x_1219_ = lean_nat_add(v_k_1212_, v___x_1218_);
lean_dec(v_k_1212_);
v_k_1212_ = v___x_1219_;
goto _start;
}
else
{
lean_object* v___x_1221_; lean_object* v___x_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; 
v___x_1221_ = lean_array_fswap(v_as_1210_, v_i_1211_, v_k_1212_);
v___x_1222_ = lean_unsigned_to_nat(1u);
v___x_1223_ = lean_nat_add(v_i_1211_, v___x_1222_);
lean_dec(v_i_1211_);
v___x_1224_ = lean_nat_add(v_k_1212_, v___x_1222_);
lean_dec(v_k_1212_);
v_as_1210_ = v___x_1221_;
v_i_1211_ = v___x_1223_;
v_k_1212_ = v___x_1224_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1_spec__1___redArg___boxed(lean_object* v_hi_1226_, lean_object* v_pivot_1227_, lean_object* v_as_1228_, lean_object* v_i_1229_, lean_object* v_k_1230_){
_start:
{
lean_object* v_res_1231_; 
v_res_1231_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1_spec__1___redArg(v_hi_1226_, v_pivot_1227_, v_as_1228_, v_i_1229_, v_k_1230_);
lean_dec(v_pivot_1227_);
lean_dec(v_hi_1226_);
return v_res_1231_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1___redArg(lean_object* v_n_1232_, lean_object* v_as_1233_, lean_object* v_lo_1234_, lean_object* v_hi_1235_){
_start:
{
lean_object* v___y_1237_; uint8_t v___x_1247_; 
v___x_1247_ = lean_nat_dec_lt(v_lo_1234_, v_hi_1235_);
if (v___x_1247_ == 0)
{
lean_dec(v_lo_1234_);
return v_as_1233_;
}
else
{
lean_object* v___x_1248_; lean_object* v___x_1249_; lean_object* v_mid_1250_; lean_object* v___y_1252_; lean_object* v___y_1258_; lean_object* v___x_1263_; lean_object* v___x_1264_; uint8_t v___x_1265_; 
v___x_1248_ = lean_nat_add(v_lo_1234_, v_hi_1235_);
v___x_1249_ = lean_unsigned_to_nat(1u);
v_mid_1250_ = lean_nat_shiftr(v___x_1248_, v___x_1249_);
lean_dec(v___x_1248_);
v___x_1263_ = lean_array_fget_borrowed(v_as_1233_, v_mid_1250_);
v___x_1264_ = lean_array_fget_borrowed(v_as_1233_, v_lo_1234_);
v___x_1265_ = l_Lean_Level_normLt(v___x_1263_, v___x_1264_);
if (v___x_1265_ == 0)
{
v___y_1258_ = v_as_1233_;
goto v___jp_1257_;
}
else
{
lean_object* v___x_1266_; 
v___x_1266_ = lean_array_fswap(v_as_1233_, v_lo_1234_, v_mid_1250_);
v___y_1258_ = v___x_1266_;
goto v___jp_1257_;
}
v___jp_1251_:
{
lean_object* v___x_1253_; lean_object* v___x_1254_; uint8_t v___x_1255_; 
v___x_1253_ = lean_array_fget_borrowed(v___y_1252_, v_mid_1250_);
v___x_1254_ = lean_array_fget_borrowed(v___y_1252_, v_hi_1235_);
v___x_1255_ = l_Lean_Level_normLt(v___x_1253_, v___x_1254_);
if (v___x_1255_ == 0)
{
lean_dec(v_mid_1250_);
v___y_1237_ = v___y_1252_;
goto v___jp_1236_;
}
else
{
lean_object* v___x_1256_; 
v___x_1256_ = lean_array_fswap(v___y_1252_, v_mid_1250_, v_hi_1235_);
lean_dec(v_mid_1250_);
v___y_1237_ = v___x_1256_;
goto v___jp_1236_;
}
}
v___jp_1257_:
{
lean_object* v___x_1259_; lean_object* v___x_1260_; uint8_t v___x_1261_; 
v___x_1259_ = lean_array_fget_borrowed(v___y_1258_, v_hi_1235_);
v___x_1260_ = lean_array_fget_borrowed(v___y_1258_, v_lo_1234_);
v___x_1261_ = l_Lean_Level_normLt(v___x_1259_, v___x_1260_);
if (v___x_1261_ == 0)
{
v___y_1252_ = v___y_1258_;
goto v___jp_1251_;
}
else
{
lean_object* v___x_1262_; 
v___x_1262_ = lean_array_fswap(v___y_1258_, v_lo_1234_, v_hi_1235_);
v___y_1252_ = v___x_1262_;
goto v___jp_1251_;
}
}
}
v___jp_1236_:
{
lean_object* v_pivot_1238_; lean_object* v___x_1239_; lean_object* v_fst_1240_; lean_object* v_snd_1241_; uint8_t v___x_1242_; 
v_pivot_1238_ = lean_array_fget(v___y_1237_, v_hi_1235_);
lean_inc_n(v_lo_1234_, 2);
v___x_1239_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1_spec__1___redArg(v_hi_1235_, v_pivot_1238_, v___y_1237_, v_lo_1234_, v_lo_1234_);
lean_dec(v_pivot_1238_);
v_fst_1240_ = lean_ctor_get(v___x_1239_, 0);
lean_inc(v_fst_1240_);
v_snd_1241_ = lean_ctor_get(v___x_1239_, 1);
lean_inc(v_snd_1241_);
lean_dec_ref(v___x_1239_);
v___x_1242_ = lean_nat_dec_le(v_hi_1235_, v_fst_1240_);
if (v___x_1242_ == 0)
{
lean_object* v___x_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; 
v___x_1243_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1___redArg(v_n_1232_, v_snd_1241_, v_lo_1234_, v_fst_1240_);
v___x_1244_ = lean_unsigned_to_nat(1u);
v___x_1245_ = lean_nat_add(v_fst_1240_, v___x_1244_);
lean_dec(v_fst_1240_);
v_as_1233_ = v___x_1243_;
v_lo_1234_ = v___x_1245_;
goto _start;
}
else
{
lean_dec(v_fst_1240_);
lean_dec(v_lo_1234_);
return v_snd_1241_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1___redArg___boxed(lean_object* v_n_1267_, lean_object* v_as_1268_, lean_object* v_lo_1269_, lean_object* v_hi_1270_){
_start:
{
lean_object* v_res_1271_; 
v_res_1271_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1___redArg(v_n_1267_, v_as_1268_, v_lo_1269_, v_hi_1270_);
lean_dec(v_hi_1270_);
lean_dec(v_n_1267_);
return v_res_1271_;
}
}
static lean_object* _init_l_Lean_Level_normalize___closed__3(void){
_start:
{
lean_object* v___x_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; 
v___x_1276_ = ((lean_object*)(l_Lean_Level_normalize___closed__2));
v___x_1277_ = lean_unsigned_to_nat(11u);
v___x_1278_ = lean_unsigned_to_nat(403u);
v___x_1279_ = ((lean_object*)(l_Lean_Level_normalize___closed__1));
v___x_1280_ = ((lean_object*)(l_Lean_Level_mvarId_x21___closed__0));
v___x_1281_ = l_mkPanicMessageWithDecl(v___x_1280_, v___x_1279_, v___x_1278_, v___x_1277_, v___x_1276_);
return v___x_1281_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_normalize(lean_object* v_l_1282_){
_start:
{
uint8_t v___x_1283_; 
v___x_1283_ = l_Lean_Level_isAlreadyNormalizedCheap(v_l_1282_);
if (v___x_1283_ == 0)
{
lean_object* v_k_1284_; lean_object* v_u_1285_; 
v_k_1284_ = l_Lean_Level_getOffset(v_l_1282_);
v_u_1285_ = l_Lean_Level_getLevelOffset(v_l_1282_);
switch(lean_obj_tag(v_u_1285_))
{
case 2:
{
lean_object* v_a_1286_; lean_object* v_a_1287_; lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; lean_object* v_lvls_1291_; lean_object* v_lvls_1292_; lean_object* v___x_1293_; lean_object* v___y_1295_; lean_object* v___y_1296_; lean_object* v___y_1303_; lean_object* v___x_1307_; lean_object* v___y_1309_; lean_object* v___y_1310_; uint8_t v___x_1312_; 
v_a_1286_ = lean_ctor_get(v_u_1285_, 0);
lean_inc(v_a_1286_);
v_a_1287_ = lean_ctor_get(v_u_1285_, 1);
lean_inc(v_a_1287_);
lean_dec_ref_known(v_u_1285_, 2);
v___x_1288_ = lean_box(0);
v___x_1289_ = lean_unsigned_to_nat(0u);
v___x_1290_ = ((lean_object*)(l_Lean_Level_normalize___closed__0));
v_lvls_1291_ = l___private_Lean_Level_0__Lean_Level_getMaxArgsAux___at___00Lean_Level_normalize_spec__0(v_a_1286_, v___x_1283_, v___x_1290_);
v_lvls_1292_ = l___private_Lean_Level_0__Lean_Level_getMaxArgsAux___at___00Lean_Level_normalize_spec__0(v_a_1287_, v___x_1283_, v_lvls_1291_);
v___x_1293_ = lean_unsigned_to_nat(1u);
v___x_1307_ = lean_array_get_size(v_lvls_1292_);
v___x_1312_ = lean_nat_dec_eq(v___x_1307_, v___x_1289_);
if (v___x_1312_ == 0)
{
lean_object* v___x_1313_; lean_object* v___y_1315_; uint8_t v___x_1317_; 
v___x_1313_ = lean_nat_sub(v___x_1307_, v___x_1293_);
v___x_1317_ = lean_nat_dec_le(v___x_1289_, v___x_1313_);
if (v___x_1317_ == 0)
{
lean_inc(v___x_1313_);
v___y_1315_ = v___x_1313_;
goto v___jp_1314_;
}
else
{
v___y_1315_ = v___x_1289_;
goto v___jp_1314_;
}
v___jp_1314_:
{
uint8_t v___x_1316_; 
v___x_1316_ = lean_nat_dec_le(v___y_1315_, v___x_1313_);
if (v___x_1316_ == 0)
{
lean_dec(v___x_1313_);
lean_inc(v___y_1315_);
v___y_1309_ = v___y_1315_;
v___y_1310_ = v___y_1315_;
goto v___jp_1308_;
}
else
{
v___y_1309_ = v___y_1315_;
v___y_1310_ = v___x_1313_;
goto v___jp_1308_;
}
}
}
else
{
v___y_1303_ = v_lvls_1292_;
goto v___jp_1302_;
}
v___jp_1294_:
{
lean_object* v_lvl_u2081_1297_; lean_object* v_prev_1298_; lean_object* v_prevK_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; 
v_lvl_u2081_1297_ = lean_array_get_borrowed(v___x_1288_, v___y_1295_, v___y_1296_);
v_prev_1298_ = l_Lean_Level_getLevelOffset(v_lvl_u2081_1297_);
v_prevK_1299_ = l_Lean_Level_getOffset(v_lvl_u2081_1297_);
v___x_1300_ = lean_nat_add(v___y_1296_, v___x_1293_);
lean_dec(v___y_1296_);
v___x_1301_ = l___private_Lean_Level_0__Lean_Level_mkMaxAux(v___y_1295_, v_k_1284_, v___x_1300_, v_prev_1298_, v_prevK_1299_, v___x_1288_);
lean_dec(v_k_1284_);
lean_dec_ref(v___y_1295_);
return v___x_1301_;
}
v___jp_1302_:
{
lean_object* v_firstNonExplicit_1304_; uint8_t v___x_1305_; 
v_firstNonExplicit_1304_ = l___private_Lean_Level_0__Lean_Level_skipExplicit(v___y_1303_, v___x_1289_);
lean_inc(v_firstNonExplicit_1304_);
v___x_1305_ = l___private_Lean_Level_0__Lean_Level_isExplicitSubsumed(v___y_1303_, v_firstNonExplicit_1304_);
if (v___x_1305_ == 0)
{
lean_object* v___x_1306_; 
v___x_1306_ = lean_nat_sub(v_firstNonExplicit_1304_, v___x_1293_);
lean_dec(v_firstNonExplicit_1304_);
v___y_1295_ = v___y_1303_;
v___y_1296_ = v___x_1306_;
goto v___jp_1294_;
}
else
{
v___y_1295_ = v___y_1303_;
v___y_1296_ = v_firstNonExplicit_1304_;
goto v___jp_1294_;
}
}
v___jp_1308_:
{
lean_object* v___x_1311_; 
v___x_1311_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1___redArg(v___x_1307_, v_lvls_1292_, v___y_1309_, v___y_1310_);
lean_dec(v___y_1310_);
v___y_1303_ = v___x_1311_;
goto v___jp_1302_;
}
}
case 3:
{
lean_object* v_a_1318_; lean_object* v_a_1319_; uint8_t v___x_1320_; 
v_a_1318_ = lean_ctor_get(v_u_1285_, 0);
lean_inc(v_a_1318_);
v_a_1319_ = lean_ctor_get(v_u_1285_, 1);
lean_inc(v_a_1319_);
lean_dec_ref_known(v_u_1285_, 2);
v___x_1320_ = l_Lean_Level_isNeverZero(v_a_1319_);
if (v___x_1320_ == 0)
{
lean_object* v_l_u2081_1321_; lean_object* v_l_u2082_1322_; lean_object* v___x_1323_; lean_object* v___x_1324_; 
v_l_u2081_1321_ = l_Lean_Level_normalize(v_a_1318_);
lean_dec(v_a_1318_);
v_l_u2082_1322_ = l_Lean_Level_normalize(v_a_1319_);
lean_dec(v_a_1319_);
v___x_1323_ = l___private_Lean_Level_0__Lean_Level_mkIMaxAux(v_l_u2081_1321_, v_l_u2082_1322_);
v___x_1324_ = l_Lean_Level_addOffsetAux(v_k_1284_, v___x_1323_);
return v___x_1324_;
}
else
{
lean_object* v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; 
v___x_1325_ = l_Lean_Level_max___override(v_a_1318_, v_a_1319_);
v___x_1326_ = l_Lean_Level_normalize(v___x_1325_);
lean_dec(v___x_1325_);
v___x_1327_ = l_Lean_Level_addOffsetAux(v_k_1284_, v___x_1326_);
return v___x_1327_;
}
}
default: 
{
lean_object* v___x_1328_; lean_object* v___x_1329_; 
lean_dec(v_u_1285_);
lean_dec(v_k_1284_);
v___x_1328_ = lean_obj_once(&l_Lean_Level_normalize___closed__3, &l_Lean_Level_normalize___closed__3_once, _init_l_Lean_Level_normalize___closed__3);
v___x_1329_ = l_panic___at___00Lean_Level_normalize_spec__2(v___x_1328_);
return v___x_1329_;
}
}
}
else
{
lean_inc(v_l_1282_);
return v_l_1282_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_getMaxArgsAux___at___00Lean_Level_normalize_spec__0(lean_object* v_x_1330_, uint8_t v_x_1331_, lean_object* v_x_1332_){
_start:
{
if (lean_obj_tag(v_x_1330_) == 2)
{
lean_object* v_a_1333_; lean_object* v_a_1334_; lean_object* v___x_1335_; 
v_a_1333_ = lean_ctor_get(v_x_1330_, 0);
lean_inc(v_a_1333_);
v_a_1334_ = lean_ctor_get(v_x_1330_, 1);
lean_inc(v_a_1334_);
lean_dec_ref_known(v_x_1330_, 2);
v___x_1335_ = l___private_Lean_Level_0__Lean_Level_getMaxArgsAux___at___00Lean_Level_normalize_spec__0(v_a_1333_, v_x_1331_, v_x_1332_);
v_x_1330_ = v_a_1334_;
v_x_1332_ = v___x_1335_;
goto _start;
}
else
{
if (v_x_1331_ == 0)
{
lean_object* v___x_1337_; uint8_t v___x_1338_; 
v___x_1337_ = l_Lean_Level_normalize(v_x_1330_);
lean_dec(v_x_1330_);
v___x_1338_ = 1;
v_x_1330_ = v___x_1337_;
v_x_1331_ = v___x_1338_;
goto _start;
}
else
{
lean_object* v___x_1340_; 
v___x_1340_ = lean_array_push(v_x_1332_, v_x_1330_);
return v___x_1340_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_getMaxArgsAux___at___00Lean_Level_normalize_spec__0___boxed(lean_object* v_x_1341_, lean_object* v_x_1342_, lean_object* v_x_1343_){
_start:
{
uint8_t v_x_483__boxed_1344_; lean_object* v_res_1345_; 
v_x_483__boxed_1344_ = lean_unbox(v_x_1342_);
v_res_1345_ = l___private_Lean_Level_0__Lean_Level_getMaxArgsAux___at___00Lean_Level_normalize_spec__0(v_x_1341_, v_x_483__boxed_1344_, v_x_1343_);
return v_res_1345_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_normalize___boxed(lean_object* v_l_1346_){
_start:
{
lean_object* v_res_1347_; 
v_res_1347_ = l_Lean_Level_normalize(v_l_1346_);
lean_dec(v_l_1346_);
return v_res_1347_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1(lean_object* v_n_1348_, lean_object* v_as_1349_, lean_object* v_lo_1350_, lean_object* v_hi_1351_, lean_object* v_w_1352_, lean_object* v_hlo_1353_, lean_object* v_hhi_1354_){
_start:
{
lean_object* v___x_1355_; 
v___x_1355_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1___redArg(v_n_1348_, v_as_1349_, v_lo_1350_, v_hi_1351_);
return v___x_1355_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1___boxed(lean_object* v_n_1356_, lean_object* v_as_1357_, lean_object* v_lo_1358_, lean_object* v_hi_1359_, lean_object* v_w_1360_, lean_object* v_hlo_1361_, lean_object* v_hhi_1362_){
_start:
{
lean_object* v_res_1363_; 
v_res_1363_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1(v_n_1356_, v_as_1357_, v_lo_1358_, v_hi_1359_, v_w_1360_, v_hlo_1361_, v_hhi_1362_);
lean_dec(v_hi_1359_);
lean_dec(v_n_1356_);
return v_res_1363_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1_spec__1(lean_object* v_n_1364_, lean_object* v_lo_1365_, lean_object* v_hi_1366_, lean_object* v_hhi_1367_, lean_object* v_pivot_1368_, lean_object* v_as_1369_, lean_object* v_i_1370_, lean_object* v_k_1371_, lean_object* v_ilo_1372_, lean_object* v_ik_1373_, lean_object* v_w_1374_){
_start:
{
lean_object* v___x_1375_; 
v___x_1375_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1_spec__1___redArg(v_hi_1366_, v_pivot_1368_, v_as_1369_, v_i_1370_, v_k_1371_);
return v___x_1375_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1_spec__1___boxed(lean_object* v_n_1376_, lean_object* v_lo_1377_, lean_object* v_hi_1378_, lean_object* v_hhi_1379_, lean_object* v_pivot_1380_, lean_object* v_as_1381_, lean_object* v_i_1382_, lean_object* v_k_1383_, lean_object* v_ilo_1384_, lean_object* v_ik_1385_, lean_object* v_w_1386_){
_start:
{
lean_object* v_res_1387_; 
v_res_1387_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1_spec__1(v_n_1376_, v_lo_1377_, v_hi_1378_, v_hhi_1379_, v_pivot_1380_, v_as_1381_, v_i_1382_, v_k_1383_, v_ilo_1384_, v_ik_1385_, v_w_1386_);
lean_dec(v_pivot_1380_);
lean_dec(v_hi_1378_);
lean_dec(v_lo_1377_);
lean_dec(v_n_1376_);
return v_res_1387_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_instBEqVarNode_beq(lean_object* v_x_1390_, lean_object* v_x_1391_){
_start:
{
lean_object* v_var_1392_; lean_object* v_offset_1393_; lean_object* v_var_1394_; lean_object* v_offset_1395_; uint8_t v___x_1396_; 
v_var_1392_ = lean_ctor_get(v_x_1390_, 0);
v_offset_1393_ = lean_ctor_get(v_x_1390_, 1);
v_var_1394_ = lean_ctor_get(v_x_1391_, 0);
v_offset_1395_ = lean_ctor_get(v_x_1391_, 1);
v___x_1396_ = lean_name_eq(v_var_1392_, v_var_1394_);
if (v___x_1396_ == 0)
{
return v___x_1396_;
}
else
{
uint8_t v___x_1397_; 
v___x_1397_ = lean_nat_dec_eq(v_offset_1393_, v_offset_1395_);
return v___x_1397_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instBEqVarNode_beq___boxed(lean_object* v_x_1398_, lean_object* v_x_1399_){
_start:
{
uint8_t v_res_1400_; lean_object* v_r_1401_; 
v_res_1400_ = l_Lean_Level_Canonical_instBEqVarNode_beq(v_x_1398_, v_x_1399_);
lean_dec_ref(v_x_1399_);
lean_dec_ref(v_x_1398_);
v_r_1401_ = lean_box(v_res_1400_);
return v_r_1401_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_instOrdVarNode_ord(lean_object* v_x_1404_, lean_object* v_x_1405_){
_start:
{
lean_object* v_var_1406_; lean_object* v_offset_1407_; lean_object* v_var_1408_; lean_object* v_offset_1409_; uint8_t v___x_1410_; 
v_var_1406_ = lean_ctor_get(v_x_1404_, 0);
v_offset_1407_ = lean_ctor_get(v_x_1404_, 1);
v_var_1408_ = lean_ctor_get(v_x_1405_, 0);
v_offset_1409_ = lean_ctor_get(v_x_1405_, 1);
v___x_1410_ = l_Lean_Name_cmp(v_var_1406_, v_var_1408_);
if (v___x_1410_ == 1)
{
uint8_t v___x_1411_; 
v___x_1411_ = lean_nat_dec_lt(v_offset_1407_, v_offset_1409_);
if (v___x_1411_ == 0)
{
uint8_t v___x_1412_; 
v___x_1412_ = lean_nat_dec_eq(v_offset_1407_, v_offset_1409_);
if (v___x_1412_ == 0)
{
uint8_t v___x_1413_; 
v___x_1413_ = 2;
return v___x_1413_;
}
else
{
return v___x_1410_;
}
}
else
{
uint8_t v___x_1414_; 
v___x_1414_ = 0;
return v___x_1414_;
}
}
else
{
return v___x_1410_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instOrdVarNode_ord___boxed(lean_object* v_x_1415_, lean_object* v_x_1416_){
_start:
{
uint8_t v_res_1417_; lean_object* v_r_1418_; 
v_res_1417_ = l_Lean_Level_Canonical_instOrdVarNode_ord(v_x_1415_, v_x_1416_);
lean_dec_ref(v_x_1416_);
lean_dec_ref(v_x_1415_);
v_r_1418_ = lean_box(v_res_1417_);
return v_r_1418_;
}
}
static lean_object* _init_l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__4(void){
_start:
{
lean_object* v___x_1430_; lean_object* v___x_1431_; 
v___x_1430_ = lean_unsigned_to_nat(7u);
v___x_1431_ = lean_nat_to_int(v___x_1430_);
return v___x_1431_;
}
}
static lean_object* _init_l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__9(void){
_start:
{
lean_object* v___x_1438_; lean_object* v___x_1439_; 
v___x_1438_ = lean_unsigned_to_nat(10u);
v___x_1439_ = lean_nat_to_int(v___x_1438_);
return v___x_1439_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instReprVarNode_repr___redArg(lean_object* v_x_1440_){
_start:
{
lean_object* v_var_1441_; lean_object* v_offset_1442_; lean_object* v___x_1444_; uint8_t v_isShared_1445_; uint8_t v_isSharedCheck_1477_; 
v_var_1441_ = lean_ctor_get(v_x_1440_, 0);
v_offset_1442_ = lean_ctor_get(v_x_1440_, 1);
v_isSharedCheck_1477_ = !lean_is_exclusive(v_x_1440_);
if (v_isSharedCheck_1477_ == 0)
{
v___x_1444_ = v_x_1440_;
v_isShared_1445_ = v_isSharedCheck_1477_;
goto v_resetjp_1443_;
}
else
{
lean_inc(v_offset_1442_);
lean_inc(v_var_1441_);
lean_dec(v_x_1440_);
v___x_1444_ = lean_box(0);
v_isShared_1445_ = v_isSharedCheck_1477_;
goto v_resetjp_1443_;
}
v_resetjp_1443_:
{
lean_object* v___x_1446_; lean_object* v___x_1447_; lean_object* v___x_1448_; lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v___x_1452_; 
v___x_1446_ = ((lean_object*)(l_Lean_instReprLevelMVarId_repr___redArg___closed__5));
v___x_1447_ = ((lean_object*)(l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__3));
v___x_1448_ = lean_obj_once(&l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__4, &l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__4_once, _init_l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__4);
v___x_1449_ = lean_unsigned_to_nat(0u);
v___x_1450_ = l_Lean_Name_reprPrec(v_var_1441_, v___x_1449_);
if (v_isShared_1445_ == 0)
{
lean_ctor_set_tag(v___x_1444_, 4);
lean_ctor_set(v___x_1444_, 1, v___x_1450_);
lean_ctor_set(v___x_1444_, 0, v___x_1448_);
v___x_1452_ = v___x_1444_;
goto v_reusejp_1451_;
}
else
{
lean_object* v_reuseFailAlloc_1476_; 
v_reuseFailAlloc_1476_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1476_, 0, v___x_1448_);
lean_ctor_set(v_reuseFailAlloc_1476_, 1, v___x_1450_);
v___x_1452_ = v_reuseFailAlloc_1476_;
goto v_reusejp_1451_;
}
v_reusejp_1451_:
{
uint8_t v___x_1453_; lean_object* v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; lean_object* v___x_1459_; lean_object* v___x_1460_; lean_object* v___x_1461_; lean_object* v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; lean_object* v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; 
v___x_1453_ = 0;
v___x_1454_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1454_, 0, v___x_1452_);
lean_ctor_set_uint8(v___x_1454_, sizeof(void*)*1, v___x_1453_);
v___x_1455_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1455_, 0, v___x_1447_);
lean_ctor_set(v___x_1455_, 1, v___x_1454_);
v___x_1456_ = ((lean_object*)(l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__6));
v___x_1457_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1457_, 0, v___x_1455_);
lean_ctor_set(v___x_1457_, 1, v___x_1456_);
v___x_1458_ = lean_box(1);
v___x_1459_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1459_, 0, v___x_1457_);
lean_ctor_set(v___x_1459_, 1, v___x_1458_);
v___x_1460_ = ((lean_object*)(l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__8));
v___x_1461_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1461_, 0, v___x_1459_);
lean_ctor_set(v___x_1461_, 1, v___x_1460_);
v___x_1462_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1462_, 0, v___x_1461_);
lean_ctor_set(v___x_1462_, 1, v___x_1446_);
v___x_1463_ = lean_obj_once(&l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__9, &l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__9_once, _init_l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__9);
v___x_1464_ = l_Nat_reprFast(v_offset_1442_);
lean_dec(v_offset_1442_);
v___x_1465_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1465_, 0, v___x_1464_);
v___x_1466_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1466_, 0, v___x_1463_);
lean_ctor_set(v___x_1466_, 1, v___x_1465_);
v___x_1467_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1467_, 0, v___x_1466_);
lean_ctor_set_uint8(v___x_1467_, sizeof(void*)*1, v___x_1453_);
v___x_1468_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1468_, 0, v___x_1462_);
lean_ctor_set(v___x_1468_, 1, v___x_1467_);
v___x_1469_ = lean_obj_once(&l_Lean_instReprLevelMVarId_repr___redArg___closed__10, &l_Lean_instReprLevelMVarId_repr___redArg___closed__10_once, _init_l_Lean_instReprLevelMVarId_repr___redArg___closed__10);
v___x_1470_ = ((lean_object*)(l_Lean_instReprLevelMVarId_repr___redArg___closed__11));
v___x_1471_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1471_, 0, v___x_1470_);
lean_ctor_set(v___x_1471_, 1, v___x_1468_);
v___x_1472_ = ((lean_object*)(l_Lean_instReprLevelMVarId_repr___redArg___closed__12));
v___x_1473_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1473_, 0, v___x_1471_);
lean_ctor_set(v___x_1473_, 1, v___x_1472_);
v___x_1474_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1474_, 0, v___x_1469_);
lean_ctor_set(v___x_1474_, 1, v___x_1473_);
v___x_1475_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1475_, 0, v___x_1474_);
lean_ctor_set_uint8(v___x_1475_, sizeof(void*)*1, v___x_1453_);
return v___x_1475_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instReprVarNode_repr(lean_object* v_x_1478_, lean_object* v_prec_1479_){
_start:
{
lean_object* v___x_1480_; 
v___x_1480_ = l_Lean_Level_Canonical_instReprVarNode_repr___redArg(v_x_1478_);
return v___x_1480_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instReprVarNode_repr___boxed(lean_object* v_x_1481_, lean_object* v_prec_1482_){
_start:
{
lean_object* v_res_1483_; 
v_res_1483_ = l_Lean_Level_Canonical_instReprVarNode_repr(v_x_1481_, v_prec_1482_);
lean_dec(v_prec_1482_);
return v_res_1483_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0_spec__0_spec__1_spec__2(lean_object* v_x_1486_, lean_object* v_x_1487_, lean_object* v_x_1488_){
_start:
{
if (lean_obj_tag(v_x_1488_) == 0)
{
lean_dec(v_x_1486_);
return v_x_1487_;
}
else
{
lean_object* v_head_1489_; lean_object* v_tail_1490_; lean_object* v___x_1492_; uint8_t v_isShared_1493_; uint8_t v_isSharedCheck_1500_; 
v_head_1489_ = lean_ctor_get(v_x_1488_, 0);
v_tail_1490_ = lean_ctor_get(v_x_1488_, 1);
v_isSharedCheck_1500_ = !lean_is_exclusive(v_x_1488_);
if (v_isSharedCheck_1500_ == 0)
{
v___x_1492_ = v_x_1488_;
v_isShared_1493_ = v_isSharedCheck_1500_;
goto v_resetjp_1491_;
}
else
{
lean_inc(v_tail_1490_);
lean_inc(v_head_1489_);
lean_dec(v_x_1488_);
v___x_1492_ = lean_box(0);
v_isShared_1493_ = v_isSharedCheck_1500_;
goto v_resetjp_1491_;
}
v_resetjp_1491_:
{
lean_object* v___x_1495_; 
lean_inc(v_x_1486_);
if (v_isShared_1493_ == 0)
{
lean_ctor_set_tag(v___x_1492_, 5);
lean_ctor_set(v___x_1492_, 1, v_x_1486_);
lean_ctor_set(v___x_1492_, 0, v_x_1487_);
v___x_1495_ = v___x_1492_;
goto v_reusejp_1494_;
}
else
{
lean_object* v_reuseFailAlloc_1499_; 
v_reuseFailAlloc_1499_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1499_, 0, v_x_1487_);
lean_ctor_set(v_reuseFailAlloc_1499_, 1, v_x_1486_);
v___x_1495_ = v_reuseFailAlloc_1499_;
goto v_reusejp_1494_;
}
v_reusejp_1494_:
{
lean_object* v___x_1496_; lean_object* v___x_1497_; 
v___x_1496_ = l_Lean_Level_Canonical_instReprVarNode_repr___redArg(v_head_1489_);
v___x_1497_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1497_, 0, v___x_1495_);
lean_ctor_set(v___x_1497_, 1, v___x_1496_);
v_x_1487_ = v___x_1497_;
v_x_1488_ = v_tail_1490_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0_spec__0_spec__1(lean_object* v_x_1501_, lean_object* v_x_1502_, lean_object* v_x_1503_){
_start:
{
if (lean_obj_tag(v_x_1503_) == 0)
{
lean_dec(v_x_1501_);
return v_x_1502_;
}
else
{
lean_object* v_head_1504_; lean_object* v_tail_1505_; lean_object* v___x_1507_; uint8_t v_isShared_1508_; uint8_t v_isSharedCheck_1515_; 
v_head_1504_ = lean_ctor_get(v_x_1503_, 0);
v_tail_1505_ = lean_ctor_get(v_x_1503_, 1);
v_isSharedCheck_1515_ = !lean_is_exclusive(v_x_1503_);
if (v_isSharedCheck_1515_ == 0)
{
v___x_1507_ = v_x_1503_;
v_isShared_1508_ = v_isSharedCheck_1515_;
goto v_resetjp_1506_;
}
else
{
lean_inc(v_tail_1505_);
lean_inc(v_head_1504_);
lean_dec(v_x_1503_);
v___x_1507_ = lean_box(0);
v_isShared_1508_ = v_isSharedCheck_1515_;
goto v_resetjp_1506_;
}
v_resetjp_1506_:
{
lean_object* v___x_1510_; 
lean_inc(v_x_1501_);
if (v_isShared_1508_ == 0)
{
lean_ctor_set_tag(v___x_1507_, 5);
lean_ctor_set(v___x_1507_, 1, v_x_1501_);
lean_ctor_set(v___x_1507_, 0, v_x_1502_);
v___x_1510_ = v___x_1507_;
goto v_reusejp_1509_;
}
else
{
lean_object* v_reuseFailAlloc_1514_; 
v_reuseFailAlloc_1514_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1514_, 0, v_x_1502_);
lean_ctor_set(v_reuseFailAlloc_1514_, 1, v_x_1501_);
v___x_1510_ = v_reuseFailAlloc_1514_;
goto v_reusejp_1509_;
}
v_reusejp_1509_:
{
lean_object* v___x_1511_; lean_object* v___x_1512_; lean_object* v___x_1513_; 
v___x_1511_ = l_Lean_Level_Canonical_instReprVarNode_repr___redArg(v_head_1504_);
v___x_1512_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1512_, 0, v___x_1510_);
lean_ctor_set(v___x_1512_, 1, v___x_1511_);
v___x_1513_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0_spec__0_spec__1_spec__2(v_x_1501_, v___x_1512_, v_tail_1505_);
return v___x_1513_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0_spec__0(lean_object* v_x_1516_, lean_object* v_x_1517_){
_start:
{
if (lean_obj_tag(v_x_1516_) == 0)
{
lean_object* v___x_1518_; 
lean_dec(v_x_1517_);
v___x_1518_ = lean_box(0);
return v___x_1518_;
}
else
{
lean_object* v_tail_1519_; 
v_tail_1519_ = lean_ctor_get(v_x_1516_, 1);
if (lean_obj_tag(v_tail_1519_) == 0)
{
lean_object* v_head_1520_; lean_object* v___x_1521_; 
lean_dec(v_x_1517_);
v_head_1520_ = lean_ctor_get(v_x_1516_, 0);
lean_inc(v_head_1520_);
lean_dec_ref_known(v_x_1516_, 2);
v___x_1521_ = l_Lean_Level_Canonical_instReprVarNode_repr___redArg(v_head_1520_);
return v___x_1521_;
}
else
{
lean_object* v_head_1522_; lean_object* v___x_1523_; lean_object* v___x_1524_; 
lean_inc_ref(v_tail_1519_);
v_head_1522_ = lean_ctor_get(v_x_1516_, 0);
lean_inc(v_head_1522_);
lean_dec_ref_known(v_x_1516_, 2);
v___x_1523_ = l_Lean_Level_Canonical_instReprVarNode_repr___redArg(v_head_1522_);
v___x_1524_ = l_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0_spec__0_spec__1(v_x_1517_, v___x_1523_, v_tail_1519_);
return v___x_1524_;
}
}
}
}
static lean_object* _init_l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__5(void){
_start:
{
lean_object* v___x_1533_; lean_object* v___x_1534_; 
v___x_1533_ = ((lean_object*)(l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__2));
v___x_1534_ = lean_string_length(v___x_1533_);
return v___x_1534_;
}
}
static lean_object* _init_l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__6(void){
_start:
{
lean_object* v___x_1535_; lean_object* v___x_1536_; 
v___x_1535_ = lean_obj_once(&l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__5, &l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__5_once, _init_l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__5);
v___x_1536_ = lean_nat_to_int(v___x_1535_);
return v___x_1536_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg(lean_object* v_a_1541_){
_start:
{
if (lean_obj_tag(v_a_1541_) == 0)
{
lean_object* v___x_1542_; 
v___x_1542_ = ((lean_object*)(l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__1));
return v___x_1542_;
}
else
{
lean_object* v___x_1543_; lean_object* v___x_1544_; lean_object* v___x_1545_; lean_object* v___x_1546_; lean_object* v___x_1547_; lean_object* v___x_1548_; lean_object* v___x_1549_; lean_object* v___x_1550_; uint8_t v___x_1551_; lean_object* v___x_1552_; 
v___x_1543_ = ((lean_object*)(l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__3));
v___x_1544_ = l_Std_Format_joinSep___at___00List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0_spec__0(v_a_1541_, v___x_1543_);
v___x_1545_ = lean_obj_once(&l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__6, &l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__6_once, _init_l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__6);
v___x_1546_ = ((lean_object*)(l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__7));
v___x_1547_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1547_, 0, v___x_1546_);
lean_ctor_set(v___x_1547_, 1, v___x_1544_);
v___x_1548_ = ((lean_object*)(l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__8));
v___x_1549_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1549_, 0, v___x_1547_);
lean_ctor_set(v___x_1549_, 1, v___x_1548_);
v___x_1550_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1550_, 0, v___x_1545_);
lean_ctor_set(v___x_1550_, 1, v___x_1549_);
v___x_1551_ = 0;
v___x_1552_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1552_, 0, v___x_1550_);
lean_ctor_set_uint8(v___x_1552_, sizeof(void*)*1, v___x_1551_);
return v___x_1552_;
}
}
}
static lean_object* _init_l_Lean_Level_Canonical_instReprNode_repr___redArg___closed__4(void){
_start:
{
lean_object* v___x_1562_; lean_object* v___x_1563_; 
v___x_1562_ = lean_unsigned_to_nat(9u);
v___x_1563_ = lean_nat_to_int(v___x_1562_);
return v___x_1563_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instReprNode_repr___redArg(lean_object* v_x_1564_){
_start:
{
lean_object* v_const_1565_; lean_object* v_var_1566_; lean_object* v___x_1568_; uint8_t v_isShared_1569_; uint8_t v_isSharedCheck_1600_; 
v_const_1565_ = lean_ctor_get(v_x_1564_, 0);
v_var_1566_ = lean_ctor_get(v_x_1564_, 1);
v_isSharedCheck_1600_ = !lean_is_exclusive(v_x_1564_);
if (v_isSharedCheck_1600_ == 0)
{
v___x_1568_ = v_x_1564_;
v_isShared_1569_ = v_isSharedCheck_1600_;
goto v_resetjp_1567_;
}
else
{
lean_inc(v_var_1566_);
lean_inc(v_const_1565_);
lean_dec(v_x_1564_);
v___x_1568_ = lean_box(0);
v_isShared_1569_ = v_isSharedCheck_1600_;
goto v_resetjp_1567_;
}
v_resetjp_1567_:
{
lean_object* v___x_1570_; lean_object* v___x_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; lean_object* v___x_1574_; lean_object* v___x_1576_; 
v___x_1570_ = ((lean_object*)(l_Lean_instReprLevelMVarId_repr___redArg___closed__5));
v___x_1571_ = ((lean_object*)(l_Lean_Level_Canonical_instReprNode_repr___redArg___closed__3));
v___x_1572_ = lean_obj_once(&l_Lean_Level_Canonical_instReprNode_repr___redArg___closed__4, &l_Lean_Level_Canonical_instReprNode_repr___redArg___closed__4_once, _init_l_Lean_Level_Canonical_instReprNode_repr___redArg___closed__4);
v___x_1573_ = l_Nat_reprFast(v_const_1565_);
lean_dec(v_const_1565_);
v___x_1574_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1574_, 0, v___x_1573_);
if (v_isShared_1569_ == 0)
{
lean_ctor_set_tag(v___x_1568_, 4);
lean_ctor_set(v___x_1568_, 1, v___x_1574_);
lean_ctor_set(v___x_1568_, 0, v___x_1572_);
v___x_1576_ = v___x_1568_;
goto v_reusejp_1575_;
}
else
{
lean_object* v_reuseFailAlloc_1599_; 
v_reuseFailAlloc_1599_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1599_, 0, v___x_1572_);
lean_ctor_set(v_reuseFailAlloc_1599_, 1, v___x_1574_);
v___x_1576_ = v_reuseFailAlloc_1599_;
goto v_reusejp_1575_;
}
v_reusejp_1575_:
{
uint8_t v___x_1577_; lean_object* v___x_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; lean_object* v___x_1581_; lean_object* v___x_1582_; lean_object* v___x_1583_; lean_object* v___x_1584_; lean_object* v___x_1585_; lean_object* v___x_1586_; lean_object* v___x_1587_; lean_object* v___x_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; lean_object* v___x_1593_; lean_object* v___x_1594_; lean_object* v___x_1595_; lean_object* v___x_1596_; lean_object* v___x_1597_; lean_object* v___x_1598_; 
v___x_1577_ = 0;
v___x_1578_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1578_, 0, v___x_1576_);
lean_ctor_set_uint8(v___x_1578_, sizeof(void*)*1, v___x_1577_);
v___x_1579_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1579_, 0, v___x_1571_);
lean_ctor_set(v___x_1579_, 1, v___x_1578_);
v___x_1580_ = ((lean_object*)(l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__6));
v___x_1581_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1581_, 0, v___x_1579_);
lean_ctor_set(v___x_1581_, 1, v___x_1580_);
v___x_1582_ = lean_box(1);
v___x_1583_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1583_, 0, v___x_1581_);
lean_ctor_set(v___x_1583_, 1, v___x_1582_);
v___x_1584_ = ((lean_object*)(l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__1));
v___x_1585_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1585_, 0, v___x_1583_);
lean_ctor_set(v___x_1585_, 1, v___x_1584_);
v___x_1586_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1586_, 0, v___x_1585_);
lean_ctor_set(v___x_1586_, 1, v___x_1570_);
v___x_1587_ = lean_obj_once(&l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__4, &l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__4_once, _init_l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__4);
v___x_1588_ = l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg(v_var_1566_);
v___x_1589_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1589_, 0, v___x_1587_);
lean_ctor_set(v___x_1589_, 1, v___x_1588_);
v___x_1590_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1590_, 0, v___x_1589_);
lean_ctor_set_uint8(v___x_1590_, sizeof(void*)*1, v___x_1577_);
v___x_1591_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1591_, 0, v___x_1586_);
lean_ctor_set(v___x_1591_, 1, v___x_1590_);
v___x_1592_ = lean_obj_once(&l_Lean_instReprLevelMVarId_repr___redArg___closed__10, &l_Lean_instReprLevelMVarId_repr___redArg___closed__10_once, _init_l_Lean_instReprLevelMVarId_repr___redArg___closed__10);
v___x_1593_ = ((lean_object*)(l_Lean_instReprLevelMVarId_repr___redArg___closed__11));
v___x_1594_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1594_, 0, v___x_1593_);
lean_ctor_set(v___x_1594_, 1, v___x_1591_);
v___x_1595_ = ((lean_object*)(l_Lean_instReprLevelMVarId_repr___redArg___closed__12));
v___x_1596_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1596_, 0, v___x_1594_);
lean_ctor_set(v___x_1596_, 1, v___x_1595_);
v___x_1597_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1597_, 0, v___x_1592_);
lean_ctor_set(v___x_1597_, 1, v___x_1596_);
v___x_1598_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1598_, 0, v___x_1597_);
lean_ctor_set_uint8(v___x_1598_, sizeof(void*)*1, v___x_1577_);
return v___x_1598_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instReprNode_repr(lean_object* v_x_1601_, lean_object* v_prec_1602_){
_start:
{
lean_object* v___x_1603_; 
v___x_1603_ = l_Lean_Level_Canonical_instReprNode_repr___redArg(v_x_1601_);
return v___x_1603_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instReprNode_repr___boxed(lean_object* v_x_1604_, lean_object* v_prec_1605_){
_start:
{
lean_object* v_res_1606_; 
v_res_1606_ = l_Lean_Level_Canonical_instReprNode_repr(v_x_1604_, v_prec_1605_);
lean_dec(v_prec_1605_);
return v_res_1606_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0(lean_object* v_a_1607_, lean_object* v_n_1608_){
_start:
{
lean_object* v___x_1609_; 
v___x_1609_ = l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg(v_a_1607_);
return v___x_1609_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___boxed(lean_object* v_a_1610_, lean_object* v_n_1611_){
_start:
{
lean_object* v_res_1612_; 
v_res_1612_ = l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0(v_a_1610_, v_n_1611_);
lean_dec(v_n_1611_);
return v_res_1612_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_instBEqNode___lam__0(lean_object* v___x_1620_, lean_object* v_n_u2081_1621_, lean_object* v_n_u2082_1622_){
_start:
{
lean_object* v_const_1623_; lean_object* v_var_1624_; lean_object* v_const_1625_; lean_object* v_var_1626_; uint8_t v___x_1627_; 
v_const_1623_ = lean_ctor_get(v_n_u2081_1621_, 0);
lean_inc(v_const_1623_);
v_var_1624_ = lean_ctor_get(v_n_u2081_1621_, 1);
lean_inc(v_var_1624_);
lean_dec_ref(v_n_u2081_1621_);
v_const_1625_ = lean_ctor_get(v_n_u2082_1622_, 0);
lean_inc(v_const_1625_);
v_var_1626_ = lean_ctor_get(v_n_u2082_1622_, 1);
lean_inc(v_var_1626_);
lean_dec_ref(v_n_u2082_1622_);
v___x_1627_ = lean_nat_dec_eq(v_const_1623_, v_const_1625_);
lean_dec(v_const_1625_);
lean_dec(v_const_1623_);
if (v___x_1627_ == 0)
{
lean_dec(v_var_1626_);
lean_dec(v_var_1624_);
lean_dec_ref(v___x_1620_);
return v___x_1627_;
}
else
{
uint8_t v___x_1628_; 
v___x_1628_ = l_List_beq___redArg(v___x_1620_, v_var_1624_, v_var_1626_);
return v___x_1628_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instBEqNode___lam__0___boxed(lean_object* v___x_1629_, lean_object* v_n_u2081_1630_, lean_object* v_n_u2082_1631_){
_start:
{
uint8_t v_res_1632_; lean_object* v_r_1633_; 
v_res_1632_ = l_Lean_Level_Canonical_instBEqNode___lam__0(v___x_1629_, v_n_u2081_1630_, v_n_u2082_1631_);
v_r_1633_ = lean_box(v_res_1632_);
return v_r_1633_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_instOrdNode___lam__0(lean_object* v_n_u2081_1637_, lean_object* v_n_u2082_1638_){
_start:
{
lean_object* v_const_1639_; lean_object* v_var_1640_; lean_object* v_const_1641_; lean_object* v_var_1642_; uint8_t v___x_1643_; 
v_const_1639_ = lean_ctor_get(v_n_u2081_1637_, 0);
lean_inc(v_const_1639_);
v_var_1640_ = lean_ctor_get(v_n_u2081_1637_, 1);
lean_inc(v_var_1640_);
lean_dec_ref(v_n_u2081_1637_);
v_const_1641_ = lean_ctor_get(v_n_u2082_1638_, 0);
lean_inc(v_const_1641_);
v_var_1642_ = lean_ctor_get(v_n_u2082_1638_, 1);
lean_inc(v_var_1642_);
lean_dec_ref(v_n_u2082_1638_);
v___x_1643_ = lean_nat_dec_lt(v_const_1639_, v_const_1641_);
if (v___x_1643_ == 0)
{
uint8_t v___x_1644_; 
v___x_1644_ = lean_nat_dec_eq(v_const_1639_, v_const_1641_);
lean_dec(v_const_1641_);
lean_dec(v_const_1639_);
if (v___x_1644_ == 0)
{
uint8_t v___x_1645_; 
lean_dec(v_var_1642_);
lean_dec(v_var_1640_);
v___x_1645_ = 2;
return v___x_1645_;
}
else
{
lean_object* v___x_1646_; uint8_t v___x_1647_; 
v___x_1646_ = ((lean_object*)(l_Lean_Level_Canonical_instOrdVarNode___closed__0));
v___x_1647_ = l_List_compareLex___redArg(v___x_1646_, v_var_1640_, v_var_1642_);
return v___x_1647_;
}
}
else
{
uint8_t v___x_1648_; 
lean_dec(v_var_1642_);
lean_dec(v_const_1641_);
lean_dec(v_var_1640_);
lean_dec(v_const_1639_);
v___x_1648_ = 0;
return v___x_1648_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instOrdNode___lam__0___boxed(lean_object* v_n_u2081_1649_, lean_object* v_n_u2082_1650_){
_start:
{
uint8_t v_res_1651_; lean_object* v_r_1652_; 
v_res_1651_ = l_Lean_Level_Canonical_instOrdNode___lam__0(v_n_u2081_1649_, v_n_u2082_1650_);
v_r_1652_ = lean_box(v_res_1651_);
return v_r_1652_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_Node_isEmpty(lean_object* v_n_1655_){
_start:
{
lean_object* v_const_1656_; lean_object* v_var_1657_; lean_object* v___x_1658_; uint8_t v___x_1659_; 
v_const_1656_ = lean_ctor_get(v_n_1655_, 0);
v_var_1657_ = lean_ctor_get(v_n_1655_, 1);
v___x_1658_ = lean_unsigned_to_nat(0u);
v___x_1659_ = lean_nat_dec_eq(v_const_1656_, v___x_1658_);
if (v___x_1659_ == 0)
{
return v___x_1659_;
}
else
{
uint8_t v___x_1660_; 
v___x_1660_ = l_List_isEmpty___redArg(v_var_1657_);
return v___x_1660_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_Node_isEmpty___boxed(lean_object* v_n_1661_){
_start:
{
uint8_t v_res_1662_; lean_object* v_r_1663_; 
v_res_1662_ = l_Lean_Level_Canonical_Node_isEmpty(v_n_1661_);
lean_dec_ref(v_n_1661_);
v_r_1663_ = lean_box(v_res_1662_);
return v_r_1663_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_subset___redArg(lean_object* v_cmp_1664_, lean_object* v_x_1665_, lean_object* v_x_1666_){
_start:
{
if (lean_obj_tag(v_x_1665_) == 0)
{
uint8_t v___x_1667_; 
lean_dec(v_x_1666_);
lean_dec_ref(v_cmp_1664_);
v___x_1667_ = 1;
return v___x_1667_;
}
else
{
if (lean_obj_tag(v_x_1666_) == 0)
{
uint8_t v___x_1668_; 
lean_dec_ref_known(v_x_1665_, 2);
lean_dec_ref(v_cmp_1664_);
v___x_1668_ = 0;
return v___x_1668_;
}
else
{
lean_object* v_head_1669_; lean_object* v_tail_1670_; lean_object* v_head_1671_; lean_object* v_tail_1672_; lean_object* v___x_1673_; uint8_t v___x_1674_; 
v_head_1669_ = lean_ctor_get(v_x_1665_, 0);
v_tail_1670_ = lean_ctor_get(v_x_1665_, 1);
v_head_1671_ = lean_ctor_get(v_x_1666_, 0);
lean_inc(v_head_1671_);
v_tail_1672_ = lean_ctor_get(v_x_1666_, 1);
lean_inc(v_tail_1672_);
lean_dec_ref_known(v_x_1666_, 2);
lean_inc_ref(v_cmp_1664_);
lean_inc(v_head_1669_);
v___x_1673_ = lean_apply_2(v_cmp_1664_, v_head_1669_, v_head_1671_);
v___x_1674_ = lean_unbox(v___x_1673_);
switch(v___x_1674_)
{
case 0:
{
uint8_t v___x_1675_; 
lean_dec(v_tail_1672_);
lean_dec_ref_known(v_x_1665_, 2);
lean_dec_ref(v_cmp_1664_);
v___x_1675_ = 0;
return v___x_1675_;
}
case 1:
{
lean_inc(v_tail_1670_);
lean_dec_ref_known(v_x_1665_, 2);
v_x_1665_ = v_tail_1670_;
v_x_1666_ = v_tail_1672_;
goto _start;
}
default: 
{
v_x_1666_ = v_tail_1672_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_subset___redArg___boxed(lean_object* v_cmp_1678_, lean_object* v_x_1679_, lean_object* v_x_1680_){
_start:
{
uint8_t v_res_1681_; lean_object* v_r_1682_; 
v_res_1681_ = l_Lean_Level_Canonical_subset___redArg(v_cmp_1678_, v_x_1679_, v_x_1680_);
v_r_1682_ = lean_box(v_res_1681_);
return v_r_1682_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_subset(lean_object* v_00_u03b1_1683_, lean_object* v_cmp_1684_, lean_object* v_x_1685_, lean_object* v_x_1686_){
_start:
{
uint8_t v___x_1687_; 
v___x_1687_ = l_Lean_Level_Canonical_subset___redArg(v_cmp_1684_, v_x_1685_, v_x_1686_);
return v___x_1687_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_subset___boxed(lean_object* v_00_u03b1_1688_, lean_object* v_cmp_1689_, lean_object* v_x_1690_, lean_object* v_x_1691_){
_start:
{
uint8_t v_res_1692_; lean_object* v_r_1693_; 
v_res_1692_ = l_Lean_Level_Canonical_subset(v_00_u03b1_1688_, v_cmp_1689_, v_x_1690_, v_x_1691_);
v_r_1693_ = lean_box(v_res_1692_);
return v_r_1693_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_orderedInsert___redArg(lean_object* v_cmp_1694_, lean_object* v_a_1695_, lean_object* v_x_1696_){
_start:
{
if (lean_obj_tag(v_x_1696_) == 0)
{
lean_object* v___x_1697_; lean_object* v___x_1698_; 
lean_dec_ref(v_cmp_1694_);
v___x_1697_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1697_, 0, v_a_1695_);
lean_ctor_set(v___x_1697_, 1, v_x_1696_);
v___x_1698_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1698_, 0, v___x_1697_);
return v___x_1698_;
}
else
{
lean_object* v_head_1699_; lean_object* v_tail_1700_; lean_object* v___x_1701_; uint8_t v___x_1702_; 
v_head_1699_ = lean_ctor_get(v_x_1696_, 0);
v_tail_1700_ = lean_ctor_get(v_x_1696_, 1);
lean_inc_ref(v_cmp_1694_);
lean_inc(v_head_1699_);
lean_inc(v_a_1695_);
v___x_1701_ = lean_apply_2(v_cmp_1694_, v_a_1695_, v_head_1699_);
v___x_1702_ = lean_unbox(v___x_1701_);
switch(v___x_1702_)
{
case 0:
{
lean_object* v___x_1703_; lean_object* v___x_1704_; 
lean_dec_ref(v_cmp_1694_);
v___x_1703_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1703_, 0, v_a_1695_);
lean_ctor_set(v___x_1703_, 1, v_x_1696_);
v___x_1704_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1704_, 0, v___x_1703_);
return v___x_1704_;
}
case 1:
{
lean_object* v___x_1705_; 
lean_dec_ref_known(v_x_1696_, 2);
lean_dec(v_a_1695_);
lean_dec_ref(v_cmp_1694_);
v___x_1705_ = lean_box(0);
return v___x_1705_;
}
default: 
{
lean_object* v___x_1707_; uint8_t v_isShared_1708_; uint8_t v_isSharedCheck_1721_; 
lean_inc(v_tail_1700_);
lean_inc(v_head_1699_);
v_isSharedCheck_1721_ = !lean_is_exclusive(v_x_1696_);
if (v_isSharedCheck_1721_ == 0)
{
lean_object* v_unused_1722_; lean_object* v_unused_1723_; 
v_unused_1722_ = lean_ctor_get(v_x_1696_, 1);
lean_dec(v_unused_1722_);
v_unused_1723_ = lean_ctor_get(v_x_1696_, 0);
lean_dec(v_unused_1723_);
v___x_1707_ = v_x_1696_;
v_isShared_1708_ = v_isSharedCheck_1721_;
goto v_resetjp_1706_;
}
else
{
lean_dec(v_x_1696_);
v___x_1707_ = lean_box(0);
v_isShared_1708_ = v_isSharedCheck_1721_;
goto v_resetjp_1706_;
}
v_resetjp_1706_:
{
lean_object* v___x_1709_; 
v___x_1709_ = l_Lean_Level_Canonical_orderedInsert___redArg(v_cmp_1694_, v_a_1695_, v_tail_1700_);
if (lean_obj_tag(v___x_1709_) == 0)
{
lean_del_object(v___x_1707_);
lean_dec(v_head_1699_);
return v___x_1709_;
}
else
{
lean_object* v_val_1710_; lean_object* v___x_1712_; uint8_t v_isShared_1713_; uint8_t v_isSharedCheck_1720_; 
v_val_1710_ = lean_ctor_get(v___x_1709_, 0);
v_isSharedCheck_1720_ = !lean_is_exclusive(v___x_1709_);
if (v_isSharedCheck_1720_ == 0)
{
v___x_1712_ = v___x_1709_;
v_isShared_1713_ = v_isSharedCheck_1720_;
goto v_resetjp_1711_;
}
else
{
lean_inc(v_val_1710_);
lean_dec(v___x_1709_);
v___x_1712_ = lean_box(0);
v_isShared_1713_ = v_isSharedCheck_1720_;
goto v_resetjp_1711_;
}
v_resetjp_1711_:
{
lean_object* v___x_1715_; 
if (v_isShared_1708_ == 0)
{
lean_ctor_set(v___x_1707_, 1, v_val_1710_);
v___x_1715_ = v___x_1707_;
goto v_reusejp_1714_;
}
else
{
lean_object* v_reuseFailAlloc_1719_; 
v_reuseFailAlloc_1719_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1719_, 0, v_head_1699_);
lean_ctor_set(v_reuseFailAlloc_1719_, 1, v_val_1710_);
v___x_1715_ = v_reuseFailAlloc_1719_;
goto v_reusejp_1714_;
}
v_reusejp_1714_:
{
lean_object* v___x_1717_; 
if (v_isShared_1713_ == 0)
{
lean_ctor_set(v___x_1712_, 0, v___x_1715_);
v___x_1717_ = v___x_1712_;
goto v_reusejp_1716_;
}
else
{
lean_object* v_reuseFailAlloc_1718_; 
v_reuseFailAlloc_1718_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1718_, 0, v___x_1715_);
v___x_1717_ = v_reuseFailAlloc_1718_;
goto v_reusejp_1716_;
}
v_reusejp_1716_:
{
return v___x_1717_;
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
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_orderedInsert(lean_object* v_00_u03b1_1724_, lean_object* v_cmp_1725_, lean_object* v_a_1726_, lean_object* v_x_1727_){
_start:
{
lean_object* v___x_1728_; 
v___x_1728_ = l_Lean_Level_Canonical_orderedInsert___redArg(v_cmp_1725_, v_a_1726_, v_x_1727_);
return v___x_1728_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instBEqNormLevel___lam__0(lean_object* v___x_1729_, lean_object* v_l_u2081_1730_, lean_object* v___x_1731_, lean_object* v___x_1732_, lean_object* v___x_1733_, lean_object* v_a_1734_, lean_object* v_b_1735_, lean_object* v_acc_1736_){
_start:
{
lean_object* v___x_1737_; lean_object* v___x_1738_; uint8_t v___x_1739_; 
v___x_1737_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(v___x_1729_, v_l_u2081_1730_, v_a_1734_);
v___x_1738_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1738_, 0, v_b_1735_);
v___x_1739_ = l_instBEqOption_beq___redArg(v___x_1731_, v___x_1737_, v___x_1738_);
if (v___x_1739_ == 0)
{
lean_object* v___x_1740_; lean_object* v___x_1741_; lean_object* v___x_1742_; lean_object* v___x_1743_; 
lean_dec_ref(v___x_1733_);
v___x_1740_ = lean_box(v___x_1739_);
v___x_1741_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1741_, 0, v___x_1740_);
v___x_1742_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1742_, 0, v___x_1741_);
lean_ctor_set(v___x_1742_, 1, v___x_1732_);
v___x_1743_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1743_, 0, v___x_1742_);
return v___x_1743_;
}
else
{
lean_object* v___x_1744_; 
v___x_1744_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1744_, 0, v___x_1733_);
return v___x_1744_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instBEqNormLevel___lam__0___boxed(lean_object* v___x_1745_, lean_object* v_l_u2081_1746_, lean_object* v___x_1747_, lean_object* v___x_1748_, lean_object* v___x_1749_, lean_object* v_a_1750_, lean_object* v_b_1751_, lean_object* v_acc_1752_){
_start:
{
lean_object* v_res_1753_; 
v_res_1753_ = l_Lean_Level_Canonical_instBEqNormLevel___lam__0(v___x_1745_, v_l_u2081_1746_, v___x_1747_, v___x_1748_, v___x_1749_, v_a_1750_, v_b_1751_, v_acc_1752_);
lean_dec_ref(v_acc_1752_);
return v_res_1753_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instBEqNormLevel___lam__1(lean_object* v___x_1754_, lean_object* v_l_u2082_1755_, lean_object* v___x_1756_, lean_object* v___x_1757_, lean_object* v___x_1758_, lean_object* v_a_1759_, lean_object* v_b_1760_, lean_object* v_acc_1761_){
_start:
{
lean_object* v___x_1762_; lean_object* v___x_1763_; uint8_t v___x_1764_; 
v___x_1762_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(v___x_1754_, v_l_u2082_1755_, v_a_1759_);
v___x_1763_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1763_, 0, v_b_1760_);
v___x_1764_ = l_instBEqOption_beq___redArg(v___x_1756_, v___x_1762_, v___x_1763_);
if (v___x_1764_ == 0)
{
lean_object* v___x_1765_; lean_object* v___x_1766_; lean_object* v___x_1767_; lean_object* v___x_1768_; 
lean_dec_ref(v___x_1758_);
v___x_1765_ = lean_box(v___x_1764_);
v___x_1766_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1766_, 0, v___x_1765_);
v___x_1767_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1767_, 0, v___x_1766_);
lean_ctor_set(v___x_1767_, 1, v___x_1757_);
v___x_1768_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1768_, 0, v___x_1767_);
return v___x_1768_;
}
else
{
lean_object* v___x_1769_; 
v___x_1769_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1769_, 0, v___x_1758_);
return v___x_1769_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instBEqNormLevel___lam__1___boxed(lean_object* v___x_1770_, lean_object* v_l_u2082_1771_, lean_object* v___x_1772_, lean_object* v___x_1773_, lean_object* v___x_1774_, lean_object* v_a_1775_, lean_object* v_b_1776_, lean_object* v_acc_1777_){
_start:
{
lean_object* v_res_1778_; 
v_res_1778_ = l_Lean_Level_Canonical_instBEqNormLevel___lam__1(v___x_1770_, v_l_u2082_1771_, v___x_1772_, v___x_1773_, v___x_1774_, v_a_1775_, v_b_1776_, v_acc_1777_);
lean_dec_ref(v_acc_1777_);
return v_res_1778_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_instBEqNormLevel___lam__2(lean_object* v___x_1803_, lean_object* v_l_u2081_1804_, lean_object* v_l_u2082_1805_){
_start:
{
lean_object* v___y_1807_; lean_object* v___y_1821_; lean_object* v___x_1826_; lean_object* v___x_1827_; lean_object* v___x_1828_; lean_object* v___x_1829_; lean_object* v___f_1830_; lean_object* v___x_1831_; lean_object* v_a_1832_; 
v___x_1826_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__0));
v___x_1827_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__10));
v___x_1828_ = lean_box(0);
v___x_1829_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__11));
lean_inc_ref(v___x_1803_);
lean_inc(v_l_u2082_1805_);
v___f_1830_ = lean_alloc_closure((void*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__1___boxed), 8, 5);
lean_closure_set(v___f_1830_, 0, v___x_1826_);
lean_closure_set(v___f_1830_, 1, v_l_u2082_1805_);
lean_closure_set(v___f_1830_, 2, v___x_1803_);
lean_closure_set(v___f_1830_, 3, v___x_1828_);
lean_closure_set(v___f_1830_, 4, v___x_1829_);
lean_inc(v_l_u2081_1804_);
v___x_1831_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v___x_1827_, v___f_1830_, v___x_1829_, v_l_u2081_1804_);
v_a_1832_ = lean_ctor_get(v___x_1831_, 0);
lean_inc(v_a_1832_);
lean_dec(v___x_1831_);
v___y_1821_ = v_a_1832_;
goto v___jp_1820_;
v___jp_1806_:
{
lean_object* v_fst_1808_; 
v_fst_1808_ = lean_ctor_get(v___y_1807_, 0);
lean_inc(v_fst_1808_);
lean_dec_ref(v___y_1807_);
if (lean_obj_tag(v_fst_1808_) == 0)
{
uint8_t v___x_1809_; 
v___x_1809_ = 1;
return v___x_1809_;
}
else
{
lean_object* v_val_1810_; uint8_t v___x_1811_; 
v_val_1810_ = lean_ctor_get(v_fst_1808_, 0);
lean_inc(v_val_1810_);
lean_dec_ref_known(v_fst_1808_, 1);
v___x_1811_ = lean_unbox(v_val_1810_);
lean_dec(v_val_1810_);
return v___x_1811_;
}
}
v___jp_1812_:
{
lean_object* v___x_1813_; lean_object* v___x_1814_; lean_object* v___x_1815_; lean_object* v___x_1816_; lean_object* v___f_1817_; lean_object* v___x_1818_; lean_object* v_a_1819_; 
v___x_1813_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__0));
v___x_1814_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__10));
v___x_1815_ = lean_box(0);
v___x_1816_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__11));
v___f_1817_ = lean_alloc_closure((void*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__0___boxed), 8, 5);
lean_closure_set(v___f_1817_, 0, v___x_1813_);
lean_closure_set(v___f_1817_, 1, v_l_u2081_1804_);
lean_closure_set(v___f_1817_, 2, v___x_1803_);
lean_closure_set(v___f_1817_, 3, v___x_1815_);
lean_closure_set(v___f_1817_, 4, v___x_1816_);
v___x_1818_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v___x_1814_, v___f_1817_, v___x_1816_, v_l_u2082_1805_);
v_a_1819_ = lean_ctor_get(v___x_1818_, 0);
lean_inc(v_a_1819_);
lean_dec(v___x_1818_);
v___y_1807_ = v_a_1819_;
goto v___jp_1806_;
}
v___jp_1820_:
{
lean_object* v_fst_1822_; 
v_fst_1822_ = lean_ctor_get(v___y_1821_, 0);
lean_inc(v_fst_1822_);
lean_dec_ref(v___y_1821_);
if (lean_obj_tag(v_fst_1822_) == 0)
{
goto v___jp_1812_;
}
else
{
lean_object* v_val_1823_; uint8_t v___x_1824_; 
v_val_1823_ = lean_ctor_get(v_fst_1822_, 0);
lean_inc(v_val_1823_);
lean_dec_ref_known(v_fst_1822_, 1);
v___x_1824_ = lean_unbox(v_val_1823_);
if (v___x_1824_ == 0)
{
uint8_t v___x_1825_; 
lean_dec(v_l_u2082_1805_);
lean_dec(v_l_u2081_1804_);
lean_dec_ref(v___x_1803_);
v___x_1825_ = lean_unbox(v_val_1823_);
lean_dec(v_val_1823_);
return v___x_1825_;
}
else
{
lean_dec(v_val_1823_);
goto v___jp_1812_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instBEqNormLevel___lam__2___boxed(lean_object* v___x_1833_, lean_object* v_l_u2081_1834_, lean_object* v_l_u2082_1835_){
_start:
{
uint8_t v_res_1836_; lean_object* v_r_1837_; 
v_res_1836_ = l_Lean_Level_Canonical_instBEqNormLevel___lam__2(v___x_1833_, v_l_u2081_1834_, v_l_u2082_1835_);
v_r_1837_ = lean_box(v_res_1836_);
return v_r_1837_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_VarNode_addVar(lean_object* v_v_1841_, lean_object* v_k_1842_, lean_object* v_x_1843_){
_start:
{
if (lean_obj_tag(v_x_1843_) == 0)
{
lean_object* v___x_1844_; lean_object* v___x_1845_; 
v___x_1844_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1844_, 0, v_v_1841_);
lean_ctor_set(v___x_1844_, 1, v_k_1842_);
v___x_1845_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1845_, 0, v___x_1844_);
lean_ctor_set(v___x_1845_, 1, v_x_1843_);
return v___x_1845_;
}
else
{
lean_object* v_head_1846_; lean_object* v_tail_1847_; lean_object* v___y_1849_; lean_object* v_var_1852_; lean_object* v_offset_1853_; uint8_t v___x_1854_; 
v_head_1846_ = lean_ctor_get(v_x_1843_, 0);
lean_inc(v_head_1846_);
v_tail_1847_ = lean_ctor_get(v_x_1843_, 1);
v_var_1852_ = lean_ctor_get(v_head_1846_, 0);
v_offset_1853_ = lean_ctor_get(v_head_1846_, 1);
v___x_1854_ = l_Lean_Name_cmp(v_v_1841_, v_var_1852_);
switch(v___x_1854_)
{
case 0:
{
lean_object* v___x_1856_; uint8_t v_isShared_1857_; uint8_t v_isSharedCheck_1862_; 
v_isSharedCheck_1862_ = !lean_is_exclusive(v_head_1846_);
if (v_isSharedCheck_1862_ == 0)
{
lean_object* v_unused_1863_; lean_object* v_unused_1864_; 
v_unused_1863_ = lean_ctor_get(v_head_1846_, 1);
lean_dec(v_unused_1863_);
v_unused_1864_ = lean_ctor_get(v_head_1846_, 0);
lean_dec(v_unused_1864_);
v___x_1856_ = v_head_1846_;
v_isShared_1857_ = v_isSharedCheck_1862_;
goto v_resetjp_1855_;
}
else
{
lean_dec(v_head_1846_);
v___x_1856_ = lean_box(0);
v_isShared_1857_ = v_isSharedCheck_1862_;
goto v_resetjp_1855_;
}
v_resetjp_1855_:
{
lean_object* v___x_1859_; 
if (v_isShared_1857_ == 0)
{
lean_ctor_set(v___x_1856_, 1, v_k_1842_);
lean_ctor_set(v___x_1856_, 0, v_v_1841_);
v___x_1859_ = v___x_1856_;
goto v_reusejp_1858_;
}
else
{
lean_object* v_reuseFailAlloc_1861_; 
v_reuseFailAlloc_1861_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1861_, 0, v_v_1841_);
lean_ctor_set(v_reuseFailAlloc_1861_, 1, v_k_1842_);
v___x_1859_ = v_reuseFailAlloc_1861_;
goto v_reusejp_1858_;
}
v_reusejp_1858_:
{
lean_object* v___x_1860_; 
v___x_1860_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1860_, 0, v___x_1859_);
lean_ctor_set(v___x_1860_, 1, v_x_1843_);
return v___x_1860_;
}
}
}
case 1:
{
uint8_t v___x_1865_; 
lean_inc(v_offset_1853_);
lean_inc(v_tail_1847_);
lean_dec(v_head_1846_);
lean_dec_ref_known(v_x_1843_, 2);
v___x_1865_ = lean_nat_dec_le(v_offset_1853_, v_k_1842_);
if (v___x_1865_ == 0)
{
lean_dec(v_k_1842_);
v___y_1849_ = v_offset_1853_;
goto v___jp_1848_;
}
else
{
lean_dec(v_offset_1853_);
v___y_1849_ = v_k_1842_;
goto v___jp_1848_;
}
}
default: 
{
lean_object* v___x_1867_; uint8_t v_isShared_1868_; uint8_t v_isSharedCheck_1873_; 
lean_inc(v_tail_1847_);
v_isSharedCheck_1873_ = !lean_is_exclusive(v_x_1843_);
if (v_isSharedCheck_1873_ == 0)
{
lean_object* v_unused_1874_; lean_object* v_unused_1875_; 
v_unused_1874_ = lean_ctor_get(v_x_1843_, 1);
lean_dec(v_unused_1874_);
v_unused_1875_ = lean_ctor_get(v_x_1843_, 0);
lean_dec(v_unused_1875_);
v___x_1867_ = v_x_1843_;
v_isShared_1868_ = v_isSharedCheck_1873_;
goto v_resetjp_1866_;
}
else
{
lean_dec(v_x_1843_);
v___x_1867_ = lean_box(0);
v_isShared_1868_ = v_isSharedCheck_1873_;
goto v_resetjp_1866_;
}
v_resetjp_1866_:
{
lean_object* v___x_1869_; lean_object* v___x_1871_; 
v___x_1869_ = l_Lean_Level_Canonical_VarNode_addVar(v_v_1841_, v_k_1842_, v_tail_1847_);
if (v_isShared_1868_ == 0)
{
lean_ctor_set(v___x_1867_, 1, v___x_1869_);
v___x_1871_ = v___x_1867_;
goto v_reusejp_1870_;
}
else
{
lean_object* v_reuseFailAlloc_1872_; 
v_reuseFailAlloc_1872_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1872_, 0, v_head_1846_);
lean_ctor_set(v_reuseFailAlloc_1872_, 1, v___x_1869_);
v___x_1871_ = v_reuseFailAlloc_1872_;
goto v_reusejp_1870_;
}
v_reusejp_1870_:
{
return v___x_1871_;
}
}
}
}
v___jp_1848_:
{
lean_object* v___x_1850_; lean_object* v___x_1851_; 
v___x_1850_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1850_, 0, v_v_1841_);
lean_ctor_set(v___x_1850_, 1, v___y_1849_);
v___x_1851_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1851_, 0, v___x_1850_);
lean_ctor_set(v___x_1851_, 1, v_tail_1847_);
return v___x_1851_;
}
}
}
}
LEAN_EXPORT uint8_t l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0(lean_object* v_x_1876_, lean_object* v_x_1877_){
_start:
{
if (lean_obj_tag(v_x_1876_) == 0)
{
if (lean_obj_tag(v_x_1877_) == 0)
{
uint8_t v___x_1878_; 
v___x_1878_ = 1;
return v___x_1878_;
}
else
{
uint8_t v___x_1879_; 
v___x_1879_ = 0;
return v___x_1879_;
}
}
else
{
if (lean_obj_tag(v_x_1877_) == 0)
{
uint8_t v___x_1880_; 
v___x_1880_ = 2;
return v___x_1880_;
}
else
{
lean_object* v_head_1881_; lean_object* v_tail_1882_; lean_object* v_head_1883_; lean_object* v_tail_1884_; uint8_t v___x_1885_; 
v_head_1881_ = lean_ctor_get(v_x_1876_, 0);
v_tail_1882_ = lean_ctor_get(v_x_1876_, 1);
v_head_1883_ = lean_ctor_get(v_x_1877_, 0);
v_tail_1884_ = lean_ctor_get(v_x_1877_, 1);
v___x_1885_ = l_Lean_Name_cmp(v_head_1881_, v_head_1883_);
if (v___x_1885_ == 1)
{
v_x_1876_ = v_tail_1882_;
v_x_1877_ = v_tail_1884_;
goto _start;
}
else
{
return v___x_1885_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0___boxed(lean_object* v_x_1887_, lean_object* v_x_1888_){
_start:
{
uint8_t v_res_1889_; lean_object* v_r_1890_; 
v_res_1889_ = l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0(v_x_1887_, v_x_1888_);
lean_dec(v_x_1888_);
lean_dec(v_x_1887_);
v_r_1890_ = lean_box(v_res_1889_);
return v_r_1890_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Lean_Level_Canonical_NormLevel_addVar_spec__1(lean_object* v_v_1891_, lean_object* v_k_1892_, lean_object* v_k_1893_, lean_object* v_t_1894_){
_start:
{
if (lean_obj_tag(v_t_1894_) == 0)
{
lean_object* v_size_1895_; lean_object* v_k_1896_; lean_object* v_v_1897_; lean_object* v_l_1898_; lean_object* v_r_1899_; lean_object* v___x_1901_; uint8_t v_isShared_1902_; uint8_t v_isSharedCheck_1925_; 
v_size_1895_ = lean_ctor_get(v_t_1894_, 0);
v_k_1896_ = lean_ctor_get(v_t_1894_, 1);
v_v_1897_ = lean_ctor_get(v_t_1894_, 2);
v_l_1898_ = lean_ctor_get(v_t_1894_, 3);
v_r_1899_ = lean_ctor_get(v_t_1894_, 4);
v_isSharedCheck_1925_ = !lean_is_exclusive(v_t_1894_);
if (v_isSharedCheck_1925_ == 0)
{
v___x_1901_ = v_t_1894_;
v_isShared_1902_ = v_isSharedCheck_1925_;
goto v_resetjp_1900_;
}
else
{
lean_inc(v_r_1899_);
lean_inc(v_l_1898_);
lean_inc(v_v_1897_);
lean_inc(v_k_1896_);
lean_inc(v_size_1895_);
lean_dec(v_t_1894_);
v___x_1901_ = lean_box(0);
v_isShared_1902_ = v_isSharedCheck_1925_;
goto v_resetjp_1900_;
}
v_resetjp_1900_:
{
uint8_t v___x_1903_; 
v___x_1903_ = l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0(v_k_1893_, v_k_1896_);
switch(v___x_1903_)
{
case 0:
{
lean_object* v___x_1904_; lean_object* v___x_1906_; 
v___x_1904_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Lean_Level_Canonical_NormLevel_addVar_spec__1(v_v_1891_, v_k_1892_, v_k_1893_, v_l_1898_);
if (v_isShared_1902_ == 0)
{
lean_ctor_set(v___x_1901_, 3, v___x_1904_);
v___x_1906_ = v___x_1901_;
goto v_reusejp_1905_;
}
else
{
lean_object* v_reuseFailAlloc_1907_; 
v_reuseFailAlloc_1907_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1907_, 0, v_size_1895_);
lean_ctor_set(v_reuseFailAlloc_1907_, 1, v_k_1896_);
lean_ctor_set(v_reuseFailAlloc_1907_, 2, v_v_1897_);
lean_ctor_set(v_reuseFailAlloc_1907_, 3, v___x_1904_);
lean_ctor_set(v_reuseFailAlloc_1907_, 4, v_r_1899_);
v___x_1906_ = v_reuseFailAlloc_1907_;
goto v_reusejp_1905_;
}
v_reusejp_1905_:
{
return v___x_1906_;
}
}
case 1:
{
lean_object* v_const_1908_; lean_object* v_var_1909_; lean_object* v___x_1911_; uint8_t v_isShared_1912_; uint8_t v_isSharedCheck_1920_; 
lean_dec(v_k_1896_);
v_const_1908_ = lean_ctor_get(v_v_1897_, 0);
v_var_1909_ = lean_ctor_get(v_v_1897_, 1);
v_isSharedCheck_1920_ = !lean_is_exclusive(v_v_1897_);
if (v_isSharedCheck_1920_ == 0)
{
v___x_1911_ = v_v_1897_;
v_isShared_1912_ = v_isSharedCheck_1920_;
goto v_resetjp_1910_;
}
else
{
lean_inc(v_var_1909_);
lean_inc(v_const_1908_);
lean_dec(v_v_1897_);
v___x_1911_ = lean_box(0);
v_isShared_1912_ = v_isSharedCheck_1920_;
goto v_resetjp_1910_;
}
v_resetjp_1910_:
{
lean_object* v___x_1913_; lean_object* v___x_1915_; 
v___x_1913_ = l_Lean_Level_Canonical_VarNode_addVar(v_v_1891_, v_k_1892_, v_var_1909_);
if (v_isShared_1912_ == 0)
{
lean_ctor_set(v___x_1911_, 1, v___x_1913_);
v___x_1915_ = v___x_1911_;
goto v_reusejp_1914_;
}
else
{
lean_object* v_reuseFailAlloc_1919_; 
v_reuseFailAlloc_1919_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1919_, 0, v_const_1908_);
lean_ctor_set(v_reuseFailAlloc_1919_, 1, v___x_1913_);
v___x_1915_ = v_reuseFailAlloc_1919_;
goto v_reusejp_1914_;
}
v_reusejp_1914_:
{
lean_object* v___x_1917_; 
if (v_isShared_1902_ == 0)
{
lean_ctor_set(v___x_1901_, 2, v___x_1915_);
lean_ctor_set(v___x_1901_, 1, v_k_1893_);
v___x_1917_ = v___x_1901_;
goto v_reusejp_1916_;
}
else
{
lean_object* v_reuseFailAlloc_1918_; 
v_reuseFailAlloc_1918_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1918_, 0, v_size_1895_);
lean_ctor_set(v_reuseFailAlloc_1918_, 1, v_k_1893_);
lean_ctor_set(v_reuseFailAlloc_1918_, 2, v___x_1915_);
lean_ctor_set(v_reuseFailAlloc_1918_, 3, v_l_1898_);
lean_ctor_set(v_reuseFailAlloc_1918_, 4, v_r_1899_);
v___x_1917_ = v_reuseFailAlloc_1918_;
goto v_reusejp_1916_;
}
v_reusejp_1916_:
{
return v___x_1917_;
}
}
}
}
default: 
{
lean_object* v___x_1921_; lean_object* v___x_1923_; 
v___x_1921_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Lean_Level_Canonical_NormLevel_addVar_spec__1(v_v_1891_, v_k_1892_, v_k_1893_, v_r_1899_);
if (v_isShared_1902_ == 0)
{
lean_ctor_set(v___x_1901_, 4, v___x_1921_);
v___x_1923_ = v___x_1901_;
goto v_reusejp_1922_;
}
else
{
lean_object* v_reuseFailAlloc_1924_; 
v_reuseFailAlloc_1924_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1924_, 0, v_size_1895_);
lean_ctor_set(v_reuseFailAlloc_1924_, 1, v_k_1896_);
lean_ctor_set(v_reuseFailAlloc_1924_, 2, v_v_1897_);
lean_ctor_set(v_reuseFailAlloc_1924_, 3, v_l_1898_);
lean_ctor_set(v_reuseFailAlloc_1924_, 4, v___x_1921_);
v___x_1923_ = v_reuseFailAlloc_1924_;
goto v_reusejp_1922_;
}
v_reusejp_1922_:
{
return v___x_1923_;
}
}
}
}
}
else
{
lean_dec(v_k_1893_);
lean_dec(v_k_1892_);
lean_dec(v_v_1891_);
return v_t_1894_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_NormLevel_addVar(lean_object* v_v_1926_, lean_object* v_k_1927_, lean_object* v_path_x27_1928_, lean_object* v_s_1929_){
_start:
{
lean_object* v___x_1930_; 
v___x_1930_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Lean_Level_Canonical_NormLevel_addVar_spec__1(v_v_1926_, v_k_1927_, v_path_x27_1928_, v_s_1929_);
return v___x_1930_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg___lam__0(lean_object* v_v_1931_, lean_object* v_k_1932_, lean_object* v_x_1933_){
_start:
{
if (lean_obj_tag(v_x_1933_) == 0)
{
lean_object* v___x_1934_; lean_object* v___x_1935_; lean_object* v___x_1936_; lean_object* v___x_1937_; lean_object* v___x_1938_; lean_object* v___x_1939_; 
v___x_1934_ = lean_unsigned_to_nat(0u);
v___x_1935_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1935_, 0, v_v_1931_);
lean_ctor_set(v___x_1935_, 1, v_k_1932_);
v___x_1936_ = lean_box(0);
v___x_1937_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1937_, 0, v___x_1935_);
lean_ctor_set(v___x_1937_, 1, v___x_1936_);
v___x_1938_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1938_, 0, v___x_1934_);
lean_ctor_set(v___x_1938_, 1, v___x_1937_);
v___x_1939_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1939_, 0, v___x_1938_);
return v___x_1939_;
}
else
{
lean_object* v_val_1940_; lean_object* v___x_1942_; uint8_t v_isShared_1943_; uint8_t v_isSharedCheck_1957_; 
v_val_1940_ = lean_ctor_get(v_x_1933_, 0);
v_isSharedCheck_1957_ = !lean_is_exclusive(v_x_1933_);
if (v_isSharedCheck_1957_ == 0)
{
v___x_1942_ = v_x_1933_;
v_isShared_1943_ = v_isSharedCheck_1957_;
goto v_resetjp_1941_;
}
else
{
lean_inc(v_val_1940_);
lean_dec(v_x_1933_);
v___x_1942_ = lean_box(0);
v_isShared_1943_ = v_isSharedCheck_1957_;
goto v_resetjp_1941_;
}
v_resetjp_1941_:
{
lean_object* v_const_1944_; lean_object* v_var_1945_; lean_object* v___x_1947_; uint8_t v_isShared_1948_; uint8_t v_isSharedCheck_1956_; 
v_const_1944_ = lean_ctor_get(v_val_1940_, 0);
v_var_1945_ = lean_ctor_get(v_val_1940_, 1);
v_isSharedCheck_1956_ = !lean_is_exclusive(v_val_1940_);
if (v_isSharedCheck_1956_ == 0)
{
v___x_1947_ = v_val_1940_;
v_isShared_1948_ = v_isSharedCheck_1956_;
goto v_resetjp_1946_;
}
else
{
lean_inc(v_var_1945_);
lean_inc(v_const_1944_);
lean_dec(v_val_1940_);
v___x_1947_ = lean_box(0);
v_isShared_1948_ = v_isSharedCheck_1956_;
goto v_resetjp_1946_;
}
v_resetjp_1946_:
{
lean_object* v___x_1949_; lean_object* v___x_1951_; 
v___x_1949_ = l_Lean_Level_Canonical_VarNode_addVar(v_v_1931_, v_k_1932_, v_var_1945_);
if (v_isShared_1948_ == 0)
{
lean_ctor_set(v___x_1947_, 1, v___x_1949_);
v___x_1951_ = v___x_1947_;
goto v_reusejp_1950_;
}
else
{
lean_object* v_reuseFailAlloc_1955_; 
v_reuseFailAlloc_1955_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1955_, 0, v_const_1944_);
lean_ctor_set(v_reuseFailAlloc_1955_, 1, v___x_1949_);
v___x_1951_ = v_reuseFailAlloc_1955_;
goto v_reusejp_1950_;
}
v_reusejp_1950_:
{
lean_object* v___x_1953_; 
if (v_isShared_1943_ == 0)
{
lean_ctor_set(v___x_1942_, 0, v___x_1951_);
v___x_1953_ = v___x_1942_;
goto v_reusejp_1952_;
}
else
{
lean_object* v_reuseFailAlloc_1954_; 
v_reuseFailAlloc_1954_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1954_, 0, v___x_1951_);
v___x_1953_ = v_reuseFailAlloc_1954_;
goto v_reusejp_1952_;
}
v_reusejp_1952_:
{
return v___x_1953_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg(lean_object* v_v_1958_, lean_object* v_k_1959_, lean_object* v_k_1960_, lean_object* v_t_1961_){
_start:
{
if (lean_obj_tag(v_t_1961_) == 0)
{
lean_object* v_size_1962_; lean_object* v_k_1963_; lean_object* v_v_1964_; lean_object* v_l_1965_; lean_object* v_r_1966_; lean_object* v___x_1968_; uint8_t v_isShared_1969_; uint8_t v_isSharedCheck_1981_; 
v_size_1962_ = lean_ctor_get(v_t_1961_, 0);
v_k_1963_ = lean_ctor_get(v_t_1961_, 1);
v_v_1964_ = lean_ctor_get(v_t_1961_, 2);
v_l_1965_ = lean_ctor_get(v_t_1961_, 3);
v_r_1966_ = lean_ctor_get(v_t_1961_, 4);
v_isSharedCheck_1981_ = !lean_is_exclusive(v_t_1961_);
if (v_isSharedCheck_1981_ == 0)
{
v___x_1968_ = v_t_1961_;
v_isShared_1969_ = v_isSharedCheck_1981_;
goto v_resetjp_1967_;
}
else
{
lean_inc(v_r_1966_);
lean_inc(v_l_1965_);
lean_inc(v_v_1964_);
lean_inc(v_k_1963_);
lean_inc(v_size_1962_);
lean_dec(v_t_1961_);
v___x_1968_ = lean_box(0);
v_isShared_1969_ = v_isSharedCheck_1981_;
goto v_resetjp_1967_;
}
v_resetjp_1967_:
{
uint8_t v___x_1970_; 
v___x_1970_ = l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0(v_k_1960_, v_k_1963_);
switch(v___x_1970_)
{
case 0:
{
lean_object* v_impl_1971_; lean_object* v___x_1972_; 
lean_del_object(v___x_1968_);
lean_dec(v_size_1962_);
v_impl_1971_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg(v_v_1958_, v_k_1959_, v_k_1960_, v_l_1965_);
v___x_1972_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_1963_, v_v_1964_, v_impl_1971_, v_r_1966_);
return v___x_1972_;
}
case 1:
{
lean_object* v___x_1973_; lean_object* v___x_1974_; lean_object* v_val_1975_; lean_object* v___x_1977_; 
lean_dec(v_k_1963_);
v___x_1973_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1973_, 0, v_v_1964_);
v___x_1974_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg___lam__0(v_v_1958_, v_k_1959_, v___x_1973_);
v_val_1975_ = lean_ctor_get(v___x_1974_, 0);
lean_inc(v_val_1975_);
lean_dec(v___x_1974_);
if (v_isShared_1969_ == 0)
{
lean_ctor_set(v___x_1968_, 2, v_val_1975_);
lean_ctor_set(v___x_1968_, 1, v_k_1960_);
v___x_1977_ = v___x_1968_;
goto v_reusejp_1976_;
}
else
{
lean_object* v_reuseFailAlloc_1978_; 
v_reuseFailAlloc_1978_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1978_, 0, v_size_1962_);
lean_ctor_set(v_reuseFailAlloc_1978_, 1, v_k_1960_);
lean_ctor_set(v_reuseFailAlloc_1978_, 2, v_val_1975_);
lean_ctor_set(v_reuseFailAlloc_1978_, 3, v_l_1965_);
lean_ctor_set(v_reuseFailAlloc_1978_, 4, v_r_1966_);
v___x_1977_ = v_reuseFailAlloc_1978_;
goto v_reusejp_1976_;
}
v_reusejp_1976_:
{
return v___x_1977_;
}
}
default: 
{
lean_object* v_impl_1979_; lean_object* v___x_1980_; 
lean_del_object(v___x_1968_);
lean_dec(v_size_1962_);
v_impl_1979_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg(v_v_1958_, v_k_1959_, v_k_1960_, v_r_1966_);
v___x_1980_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_1963_, v_v_1964_, v_l_1965_, v_impl_1979_);
return v___x_1980_;
}
}
}
}
else
{
lean_object* v___x_1982_; lean_object* v___x_1983_; lean_object* v_val_1984_; lean_object* v___x_1985_; lean_object* v___x_1986_; 
v___x_1982_ = lean_box(0);
v___x_1983_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg___lam__0(v_v_1958_, v_k_1959_, v___x_1982_);
v_val_1984_ = lean_ctor_get(v___x_1983_, 0);
lean_inc(v_val_1984_);
lean_dec(v___x_1983_);
v___x_1985_ = lean_unsigned_to_nat(1u);
v___x_1986_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1986_, 0, v___x_1985_);
lean_ctor_set(v___x_1986_, 1, v_k_1960_);
lean_ctor_set(v___x_1986_, 2, v_val_1984_);
lean_ctor_set(v___x_1986_, 3, v_t_1961_);
lean_ctor_set(v___x_1986_, 4, v_t_1961_);
return v___x_1986_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_NormLevel_addNode(lean_object* v_v_1987_, lean_object* v_k_1988_, lean_object* v_path_x27_1989_, lean_object* v_s_1990_){
_start:
{
lean_object* v___x_1991_; 
v___x_1991_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg(v_v_1987_, v_k_1988_, v_path_x27_1989_, v_s_1990_);
return v___x_1991_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0(lean_object* v_v_1992_, lean_object* v_k_1993_, lean_object* v_k_1994_, lean_object* v_t_1995_, lean_object* v_hl_1996_){
_start:
{
lean_object* v___x_1997_; 
v___x_1997_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg(v_v_1992_, v_k_1993_, v_k_1994_, v_t_1995_);
return v___x_1997_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg___lam__0(lean_object* v_k_1998_, lean_object* v_x_1999_){
_start:
{
if (lean_obj_tag(v_x_1999_) == 0)
{
lean_object* v___x_2000_; lean_object* v___x_2001_; lean_object* v___x_2002_; 
v___x_2000_ = lean_box(0);
v___x_2001_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2001_, 0, v_k_1998_);
lean_ctor_set(v___x_2001_, 1, v___x_2000_);
v___x_2002_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2002_, 0, v___x_2001_);
return v___x_2002_;
}
else
{
lean_object* v_val_2003_; lean_object* v___x_2005_; uint8_t v_isShared_2006_; uint8_t v_isSharedCheck_2022_; 
v_val_2003_ = lean_ctor_get(v_x_1999_, 0);
v_isSharedCheck_2022_ = !lean_is_exclusive(v_x_1999_);
if (v_isSharedCheck_2022_ == 0)
{
v___x_2005_ = v_x_1999_;
v_isShared_2006_ = v_isSharedCheck_2022_;
goto v_resetjp_2004_;
}
else
{
lean_inc(v_val_2003_);
lean_dec(v_x_1999_);
v___x_2005_ = lean_box(0);
v_isShared_2006_ = v_isSharedCheck_2022_;
goto v_resetjp_2004_;
}
v_resetjp_2004_:
{
lean_object* v_const_2007_; lean_object* v_var_2008_; lean_object* v___x_2010_; uint8_t v_isShared_2011_; uint8_t v_isSharedCheck_2021_; 
v_const_2007_ = lean_ctor_get(v_val_2003_, 0);
v_var_2008_ = lean_ctor_get(v_val_2003_, 1);
v_isSharedCheck_2021_ = !lean_is_exclusive(v_val_2003_);
if (v_isSharedCheck_2021_ == 0)
{
v___x_2010_ = v_val_2003_;
v_isShared_2011_ = v_isSharedCheck_2021_;
goto v_resetjp_2009_;
}
else
{
lean_inc(v_var_2008_);
lean_inc(v_const_2007_);
lean_dec(v_val_2003_);
v___x_2010_ = lean_box(0);
v_isShared_2011_ = v_isSharedCheck_2021_;
goto v_resetjp_2009_;
}
v_resetjp_2009_:
{
lean_object* v___y_2013_; uint8_t v___x_2020_; 
v___x_2020_ = lean_nat_dec_le(v_k_1998_, v_const_2007_);
if (v___x_2020_ == 0)
{
lean_dec(v_const_2007_);
v___y_2013_ = v_k_1998_;
goto v___jp_2012_;
}
else
{
lean_dec(v_k_1998_);
v___y_2013_ = v_const_2007_;
goto v___jp_2012_;
}
v___jp_2012_:
{
lean_object* v___x_2015_; 
if (v_isShared_2011_ == 0)
{
lean_ctor_set(v___x_2010_, 0, v___y_2013_);
v___x_2015_ = v___x_2010_;
goto v_reusejp_2014_;
}
else
{
lean_object* v_reuseFailAlloc_2019_; 
v_reuseFailAlloc_2019_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2019_, 0, v___y_2013_);
lean_ctor_set(v_reuseFailAlloc_2019_, 1, v_var_2008_);
v___x_2015_ = v_reuseFailAlloc_2019_;
goto v_reusejp_2014_;
}
v_reusejp_2014_:
{
lean_object* v___x_2017_; 
if (v_isShared_2006_ == 0)
{
lean_ctor_set(v___x_2005_, 0, v___x_2015_);
v___x_2017_ = v___x_2005_;
goto v_reusejp_2016_;
}
else
{
lean_object* v_reuseFailAlloc_2018_; 
v_reuseFailAlloc_2018_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2018_, 0, v___x_2015_);
v___x_2017_ = v_reuseFailAlloc_2018_;
goto v_reusejp_2016_;
}
v_reusejp_2016_:
{
return v___x_2017_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg(lean_object* v_k_2023_, lean_object* v_k_2024_, lean_object* v_t_2025_){
_start:
{
if (lean_obj_tag(v_t_2025_) == 0)
{
lean_object* v_size_2026_; lean_object* v_k_2027_; lean_object* v_v_2028_; lean_object* v_l_2029_; lean_object* v_r_2030_; lean_object* v___x_2032_; uint8_t v_isShared_2033_; uint8_t v_isSharedCheck_2045_; 
v_size_2026_ = lean_ctor_get(v_t_2025_, 0);
v_k_2027_ = lean_ctor_get(v_t_2025_, 1);
v_v_2028_ = lean_ctor_get(v_t_2025_, 2);
v_l_2029_ = lean_ctor_get(v_t_2025_, 3);
v_r_2030_ = lean_ctor_get(v_t_2025_, 4);
v_isSharedCheck_2045_ = !lean_is_exclusive(v_t_2025_);
if (v_isSharedCheck_2045_ == 0)
{
v___x_2032_ = v_t_2025_;
v_isShared_2033_ = v_isSharedCheck_2045_;
goto v_resetjp_2031_;
}
else
{
lean_inc(v_r_2030_);
lean_inc(v_l_2029_);
lean_inc(v_v_2028_);
lean_inc(v_k_2027_);
lean_inc(v_size_2026_);
lean_dec(v_t_2025_);
v___x_2032_ = lean_box(0);
v_isShared_2033_ = v_isSharedCheck_2045_;
goto v_resetjp_2031_;
}
v_resetjp_2031_:
{
uint8_t v___x_2034_; 
v___x_2034_ = l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0(v_k_2024_, v_k_2027_);
switch(v___x_2034_)
{
case 0:
{
lean_object* v_impl_2035_; lean_object* v___x_2036_; 
lean_del_object(v___x_2032_);
lean_dec(v_size_2026_);
v_impl_2035_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg(v_k_2023_, v_k_2024_, v_l_2029_);
v___x_2036_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_2027_, v_v_2028_, v_impl_2035_, v_r_2030_);
return v___x_2036_;
}
case 1:
{
lean_object* v___x_2037_; lean_object* v___x_2038_; lean_object* v_val_2039_; lean_object* v___x_2041_; 
lean_dec(v_k_2027_);
v___x_2037_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2037_, 0, v_v_2028_);
v___x_2038_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg___lam__0(v_k_2023_, v___x_2037_);
v_val_2039_ = lean_ctor_get(v___x_2038_, 0);
lean_inc(v_val_2039_);
lean_dec(v___x_2038_);
if (v_isShared_2033_ == 0)
{
lean_ctor_set(v___x_2032_, 2, v_val_2039_);
lean_ctor_set(v___x_2032_, 1, v_k_2024_);
v___x_2041_ = v___x_2032_;
goto v_reusejp_2040_;
}
else
{
lean_object* v_reuseFailAlloc_2042_; 
v_reuseFailAlloc_2042_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2042_, 0, v_size_2026_);
lean_ctor_set(v_reuseFailAlloc_2042_, 1, v_k_2024_);
lean_ctor_set(v_reuseFailAlloc_2042_, 2, v_val_2039_);
lean_ctor_set(v_reuseFailAlloc_2042_, 3, v_l_2029_);
lean_ctor_set(v_reuseFailAlloc_2042_, 4, v_r_2030_);
v___x_2041_ = v_reuseFailAlloc_2042_;
goto v_reusejp_2040_;
}
v_reusejp_2040_:
{
return v___x_2041_;
}
}
default: 
{
lean_object* v_impl_2043_; lean_object* v___x_2044_; 
lean_del_object(v___x_2032_);
lean_dec(v_size_2026_);
v_impl_2043_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg(v_k_2023_, v_k_2024_, v_r_2030_);
v___x_2044_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_2027_, v_v_2028_, v_l_2029_, v_impl_2043_);
return v___x_2044_;
}
}
}
}
else
{
lean_object* v___x_2046_; lean_object* v___x_2047_; lean_object* v_val_2048_; lean_object* v___x_2049_; lean_object* v___x_2050_; 
v___x_2046_ = lean_box(0);
v___x_2047_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg___lam__0(v_k_2023_, v___x_2046_);
v_val_2048_ = lean_ctor_get(v___x_2047_, 0);
lean_inc(v_val_2048_);
lean_dec(v___x_2047_);
v___x_2049_ = lean_unsigned_to_nat(1u);
v___x_2050_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2050_, 0, v___x_2049_);
lean_ctor_set(v___x_2050_, 1, v_k_2024_);
lean_ctor_set(v___x_2050_, 2, v_val_2048_);
lean_ctor_set(v___x_2050_, 3, v_t_2025_);
lean_ctor_set(v___x_2050_, 4, v_t_2025_);
return v___x_2050_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_NormLevel_addConst(lean_object* v_k_2051_, lean_object* v_path_2052_, lean_object* v_acc_2053_){
_start:
{
lean_object* v___x_2054_; uint8_t v___x_2055_; 
v___x_2054_ = lean_unsigned_to_nat(0u);
v___x_2055_ = lean_nat_dec_eq(v_k_2051_, v___x_2054_);
if (v___x_2055_ == 0)
{
lean_object* v___x_2056_; uint8_t v___x_2057_; 
v___x_2056_ = lean_unsigned_to_nat(1u);
v___x_2057_ = lean_nat_dec_eq(v_k_2051_, v___x_2056_);
if (v___x_2057_ == 0)
{
lean_object* v___x_2058_; 
v___x_2058_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg(v_k_2051_, v_path_2052_, v_acc_2053_);
return v___x_2058_;
}
else
{
uint8_t v___x_2059_; 
v___x_2059_ = l_List_isEmpty___redArg(v_path_2052_);
if (v___x_2059_ == 0)
{
lean_dec(v_path_2052_);
lean_dec(v_k_2051_);
return v_acc_2053_;
}
else
{
lean_object* v___x_2060_; 
v___x_2060_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg(v_k_2051_, v_path_2052_, v_acc_2053_);
return v___x_2060_;
}
}
}
else
{
lean_dec(v_path_2052_);
lean_dec(v_k_2051_);
return v_acc_2053_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0(lean_object* v_k_2061_, lean_object* v_k_2062_, lean_object* v_t_2063_, lean_object* v_hl_2064_){
_start:
{
lean_object* v___x_2065_; 
v___x_2065_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg(v_k_2061_, v_k_2062_, v_t_2063_);
return v___x_2065_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_normalizeAux(lean_object* v_l_2066_, lean_object* v_path_2067_, lean_object* v_k_2068_, lean_object* v_acc_2069_){
_start:
{
lean_object* v_v_2071_; 
switch(lean_obj_tag(v_l_2066_))
{
case 0:
{
lean_object* v___x_2080_; 
v___x_2080_ = l_Lean_Level_Canonical_NormLevel_addConst(v_k_2068_, v_path_2067_, v_acc_2069_);
return v___x_2080_;
}
case 1:
{
lean_object* v_a_2081_; lean_object* v___x_2082_; lean_object* v___x_2083_; 
v_a_2081_ = lean_ctor_get(v_l_2066_, 0);
lean_inc(v_a_2081_);
lean_dec_ref_known(v_l_2066_, 1);
v___x_2082_ = lean_unsigned_to_nat(1u);
v___x_2083_ = lean_nat_add(v_k_2068_, v___x_2082_);
lean_dec(v_k_2068_);
v_l_2066_ = v_a_2081_;
v_k_2068_ = v___x_2083_;
goto _start;
}
case 2:
{
lean_object* v_a_2085_; lean_object* v_a_2086_; lean_object* v___x_2087_; 
v_a_2085_ = lean_ctor_get(v_l_2066_, 0);
lean_inc(v_a_2085_);
v_a_2086_ = lean_ctor_get(v_l_2066_, 1);
lean_inc(v_a_2086_);
lean_dec_ref_known(v_l_2066_, 2);
lean_inc(v_k_2068_);
lean_inc(v_path_2067_);
v___x_2087_ = l_Lean_Level_Canonical_normalizeAux(v_a_2085_, v_path_2067_, v_k_2068_, v_acc_2069_);
v_l_2066_ = v_a_2086_;
v_acc_2069_ = v___x_2087_;
goto _start;
}
case 3:
{
lean_object* v_a_2089_; lean_object* v_a_2090_; lean_object* v_v_2092_; 
v_a_2089_ = lean_ctor_get(v_l_2066_, 0);
lean_inc(v_a_2089_);
v_a_2090_ = lean_ctor_get(v_l_2066_, 1);
lean_inc(v_a_2090_);
lean_dec_ref_known(v_l_2066_, 2);
switch(lean_obj_tag(v_a_2090_))
{
case 0:
{
lean_object* v___x_2104_; 
lean_dec(v_a_2089_);
v___x_2104_ = l_Lean_Level_Canonical_NormLevel_addConst(v_k_2068_, v_path_2067_, v_acc_2069_);
return v___x_2104_;
}
case 1:
{
lean_object* v_a_2105_; lean_object* v___x_2106_; lean_object* v___x_2107_; lean_object* v___x_2108_; 
v_a_2105_ = lean_ctor_get(v_a_2090_, 0);
lean_inc(v_a_2105_);
lean_dec_ref_known(v_a_2090_, 1);
v___x_2106_ = lean_unsigned_to_nat(1u);
v___x_2107_ = lean_nat_add(v_k_2068_, v___x_2106_);
lean_inc(v_path_2067_);
v___x_2108_ = l_Lean_Level_Canonical_normalizeAux(v_a_2089_, v_path_2067_, v_k_2068_, v_acc_2069_);
v_l_2066_ = v_a_2105_;
v_k_2068_ = v___x_2107_;
v_acc_2069_ = v___x_2108_;
goto _start;
}
case 2:
{
lean_object* v_a_2110_; lean_object* v_a_2111_; lean_object* v___x_2112_; lean_object* v___x_2113_; lean_object* v___x_2114_; 
v_a_2110_ = lean_ctor_get(v_a_2090_, 0);
lean_inc(v_a_2110_);
v_a_2111_ = lean_ctor_get(v_a_2090_, 1);
lean_inc(v_a_2111_);
lean_dec_ref_known(v_a_2090_, 2);
lean_inc(v_a_2089_);
v___x_2112_ = l_Lean_Level_imax___override(v_a_2089_, v_a_2111_);
v___x_2113_ = l_Lean_Level_imax___override(v_a_2089_, v_a_2110_);
lean_inc(v_k_2068_);
lean_inc(v_path_2067_);
v___x_2114_ = l_Lean_Level_Canonical_normalizeAux(v___x_2113_, v_path_2067_, v_k_2068_, v_acc_2069_);
v_l_2066_ = v___x_2112_;
v_acc_2069_ = v___x_2114_;
goto _start;
}
case 3:
{
lean_object* v_a_2116_; lean_object* v___x_2117_; lean_object* v___x_2118_; 
v_a_2116_ = lean_ctor_get(v_a_2090_, 1);
lean_inc(v_a_2116_);
v___x_2117_ = l_Lean_Level_imax___override(v_a_2089_, v_a_2116_);
lean_inc(v_k_2068_);
lean_inc(v_path_2067_);
v___x_2118_ = l_Lean_Level_Canonical_normalizeAux(v___x_2117_, v_path_2067_, v_k_2068_, v_acc_2069_);
v_l_2066_ = v_a_2090_;
v_acc_2069_ = v___x_2118_;
goto _start;
}
default: 
{
lean_object* v_a_2120_; 
v_a_2120_ = lean_ctor_get(v_a_2090_, 0);
lean_inc(v_a_2120_);
lean_dec(v_a_2090_);
v_v_2092_ = v_a_2120_;
goto v___jp_2091_;
}
}
v___jp_2091_:
{
lean_object* v___x_2093_; lean_object* v___x_2094_; 
v___x_2093_ = ((lean_object*)(l_Lean_Level_Canonical_instOrdName___closed__0));
lean_inc(v_path_2067_);
lean_inc(v_v_2092_);
v___x_2094_ = l_Lean_Level_Canonical_orderedInsert___redArg(v___x_2093_, v_v_2092_, v_path_2067_);
if (lean_obj_tag(v___x_2094_) == 0)
{
lean_object* v___x_2095_; uint8_t v___x_2096_; 
v___x_2095_ = lean_unsigned_to_nat(0u);
v___x_2096_ = lean_nat_dec_eq(v_k_2068_, v___x_2095_);
if (v___x_2096_ == 0)
{
lean_object* v___x_2097_; 
lean_inc(v_path_2067_);
lean_inc(v_k_2068_);
v___x_2097_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Lean_Level_Canonical_NormLevel_addVar_spec__1(v_v_2092_, v_k_2068_, v_path_2067_, v_acc_2069_);
v_l_2066_ = v_a_2089_;
v_acc_2069_ = v___x_2097_;
goto _start;
}
else
{
lean_dec(v_v_2092_);
v_l_2066_ = v_a_2089_;
goto _start;
}
}
else
{
lean_object* v_val_2100_; lean_object* v___x_2101_; lean_object* v___x_2102_; 
v_val_2100_ = lean_ctor_get(v___x_2094_, 0);
lean_inc_n(v_val_2100_, 2);
lean_dec_ref_known(v___x_2094_, 1);
lean_inc_n(v_k_2068_, 2);
v___x_2101_ = l_Lean_Level_Canonical_NormLevel_addConst(v_k_2068_, v_path_2067_, v_acc_2069_);
v___x_2102_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg(v_v_2092_, v_k_2068_, v_val_2100_, v___x_2101_);
v_l_2066_ = v_a_2089_;
v_path_2067_ = v_val_2100_;
v_acc_2069_ = v___x_2102_;
goto _start;
}
}
}
default: 
{
lean_object* v_a_2121_; 
v_a_2121_ = lean_ctor_get(v_l_2066_, 0);
lean_inc(v_a_2121_);
lean_dec(v_l_2066_);
v_v_2071_ = v_a_2121_;
goto v___jp_2070_;
}
}
v___jp_2070_:
{
lean_object* v___x_2072_; lean_object* v___x_2073_; 
v___x_2072_ = ((lean_object*)(l_Lean_Level_Canonical_instOrdName___closed__0));
lean_inc(v_path_2067_);
lean_inc(v_v_2071_);
v___x_2073_ = l_Lean_Level_Canonical_orderedInsert___redArg(v___x_2072_, v_v_2071_, v_path_2067_);
if (lean_obj_tag(v___x_2073_) == 0)
{
lean_object* v___x_2074_; uint8_t v___x_2075_; 
v___x_2074_ = lean_unsigned_to_nat(0u);
v___x_2075_ = lean_nat_dec_eq(v_k_2068_, v___x_2074_);
if (v___x_2075_ == 0)
{
lean_object* v___x_2076_; 
v___x_2076_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Lean_Level_Canonical_NormLevel_addVar_spec__1(v_v_2071_, v_k_2068_, v_path_2067_, v_acc_2069_);
return v___x_2076_;
}
else
{
lean_dec(v_v_2071_);
lean_dec(v_k_2068_);
lean_dec(v_path_2067_);
return v_acc_2069_;
}
}
else
{
lean_object* v_val_2077_; lean_object* v___x_2078_; lean_object* v___x_2079_; 
v_val_2077_ = lean_ctor_get(v___x_2073_, 0);
lean_inc(v_val_2077_);
lean_dec_ref_known(v___x_2073_, 1);
lean_inc(v_k_2068_);
v___x_2078_ = l_Lean_Level_Canonical_NormLevel_addConst(v_k_2068_, v_path_2067_, v_acc_2069_);
v___x_2079_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg(v_v_2071_, v_k_2068_, v_val_2077_, v___x_2078_);
return v___x_2079_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_Canonical_normalizeAux_match__3_splitter___redArg(lean_object* v_l_2122_, lean_object* v_h__1_2123_, lean_object* v_h__2_2124_, lean_object* v_h__3_2125_, lean_object* v_h__4_2126_, lean_object* v_h__5_2127_, lean_object* v_h__6_2128_, lean_object* v_h__7_2129_, lean_object* v_h__8_2130_, lean_object* v_h__9_2131_, lean_object* v_h__10_2132_, lean_object* v_h__11_2133_){
_start:
{
switch(lean_obj_tag(v_l_2122_))
{
case 0:
{
lean_object* v___x_2134_; lean_object* v___x_2135_; 
lean_dec(v_h__11_2133_);
lean_dec(v_h__10_2132_);
lean_dec(v_h__9_2131_);
lean_dec(v_h__8_2130_);
lean_dec(v_h__7_2129_);
lean_dec(v_h__6_2128_);
lean_dec(v_h__5_2127_);
lean_dec(v_h__4_2126_);
lean_dec(v_h__3_2125_);
lean_dec(v_h__2_2124_);
v___x_2134_ = lean_box(0);
v___x_2135_ = lean_apply_1(v_h__1_2123_, v___x_2134_);
return v___x_2135_;
}
case 1:
{
lean_object* v_a_2136_; lean_object* v___x_2137_; 
lean_dec(v_h__11_2133_);
lean_dec(v_h__10_2132_);
lean_dec(v_h__9_2131_);
lean_dec(v_h__8_2130_);
lean_dec(v_h__7_2129_);
lean_dec(v_h__6_2128_);
lean_dec(v_h__5_2127_);
lean_dec(v_h__4_2126_);
lean_dec(v_h__2_2124_);
lean_dec(v_h__1_2123_);
v_a_2136_ = lean_ctor_get(v_l_2122_, 0);
lean_inc(v_a_2136_);
lean_dec_ref_known(v_l_2122_, 1);
v___x_2137_ = lean_apply_1(v_h__3_2125_, v_a_2136_);
return v___x_2137_;
}
case 2:
{
lean_object* v_a_2138_; lean_object* v_a_2139_; lean_object* v___x_2140_; 
lean_dec(v_h__11_2133_);
lean_dec(v_h__10_2132_);
lean_dec(v_h__9_2131_);
lean_dec(v_h__8_2130_);
lean_dec(v_h__7_2129_);
lean_dec(v_h__6_2128_);
lean_dec(v_h__5_2127_);
lean_dec(v_h__3_2125_);
lean_dec(v_h__2_2124_);
lean_dec(v_h__1_2123_);
v_a_2138_ = lean_ctor_get(v_l_2122_, 0);
lean_inc(v_a_2138_);
v_a_2139_ = lean_ctor_get(v_l_2122_, 1);
lean_inc(v_a_2139_);
lean_dec_ref_known(v_l_2122_, 2);
v___x_2140_ = lean_apply_2(v_h__4_2126_, v_a_2138_, v_a_2139_);
return v___x_2140_;
}
case 3:
{
lean_object* v_a_2141_; 
lean_dec(v_h__11_2133_);
lean_dec(v_h__10_2132_);
lean_dec(v_h__4_2126_);
lean_dec(v_h__3_2125_);
lean_dec(v_h__1_2123_);
v_a_2141_ = lean_ctor_get(v_l_2122_, 1);
switch(lean_obj_tag(v_a_2141_))
{
case 0:
{
lean_object* v_a_2142_; lean_object* v___x_2143_; 
lean_dec(v_h__9_2131_);
lean_dec(v_h__8_2130_);
lean_dec(v_h__7_2129_);
lean_dec(v_h__6_2128_);
lean_dec(v_h__5_2127_);
v_a_2142_ = lean_ctor_get(v_l_2122_, 0);
lean_inc(v_a_2142_);
lean_dec_ref_known(v_l_2122_, 2);
v___x_2143_ = lean_apply_1(v_h__2_2124_, v_a_2142_);
return v___x_2143_;
}
case 1:
{
lean_object* v_a_2144_; lean_object* v_a_2145_; lean_object* v___x_2146_; 
lean_inc_ref(v_a_2141_);
lean_dec(v_h__9_2131_);
lean_dec(v_h__8_2130_);
lean_dec(v_h__7_2129_);
lean_dec(v_h__6_2128_);
lean_dec(v_h__2_2124_);
v_a_2144_ = lean_ctor_get(v_l_2122_, 0);
lean_inc(v_a_2144_);
lean_dec_ref_known(v_l_2122_, 2);
v_a_2145_ = lean_ctor_get(v_a_2141_, 0);
lean_inc(v_a_2145_);
lean_dec_ref_known(v_a_2141_, 1);
v___x_2146_ = lean_apply_2(v_h__5_2127_, v_a_2144_, v_a_2145_);
return v___x_2146_;
}
case 2:
{
lean_object* v_a_2147_; lean_object* v_a_2148_; lean_object* v_a_2149_; lean_object* v___x_2150_; 
lean_inc_ref(v_a_2141_);
lean_dec(v_h__9_2131_);
lean_dec(v_h__8_2130_);
lean_dec(v_h__7_2129_);
lean_dec(v_h__5_2127_);
lean_dec(v_h__2_2124_);
v_a_2147_ = lean_ctor_get(v_l_2122_, 0);
lean_inc(v_a_2147_);
lean_dec_ref_known(v_l_2122_, 2);
v_a_2148_ = lean_ctor_get(v_a_2141_, 0);
lean_inc(v_a_2148_);
v_a_2149_ = lean_ctor_get(v_a_2141_, 1);
lean_inc(v_a_2149_);
lean_dec_ref_known(v_a_2141_, 2);
v___x_2150_ = lean_apply_3(v_h__6_2128_, v_a_2147_, v_a_2148_, v_a_2149_);
return v___x_2150_;
}
case 3:
{
lean_object* v_a_2151_; lean_object* v_a_2152_; lean_object* v_a_2153_; lean_object* v___x_2154_; 
lean_inc_ref(v_a_2141_);
lean_dec(v_h__9_2131_);
lean_dec(v_h__8_2130_);
lean_dec(v_h__6_2128_);
lean_dec(v_h__5_2127_);
lean_dec(v_h__2_2124_);
v_a_2151_ = lean_ctor_get(v_l_2122_, 0);
lean_inc(v_a_2151_);
lean_dec_ref_known(v_l_2122_, 2);
v_a_2152_ = lean_ctor_get(v_a_2141_, 0);
lean_inc(v_a_2152_);
v_a_2153_ = lean_ctor_get(v_a_2141_, 1);
lean_inc(v_a_2153_);
lean_dec_ref_known(v_a_2141_, 2);
v___x_2154_ = lean_apply_3(v_h__7_2129_, v_a_2151_, v_a_2152_, v_a_2153_);
return v___x_2154_;
}
case 4:
{
lean_object* v_a_2155_; lean_object* v_a_2156_; lean_object* v___x_2157_; 
lean_inc_ref(v_a_2141_);
lean_dec(v_h__9_2131_);
lean_dec(v_h__7_2129_);
lean_dec(v_h__6_2128_);
lean_dec(v_h__5_2127_);
lean_dec(v_h__2_2124_);
v_a_2155_ = lean_ctor_get(v_l_2122_, 0);
lean_inc(v_a_2155_);
lean_dec_ref_known(v_l_2122_, 2);
v_a_2156_ = lean_ctor_get(v_a_2141_, 0);
lean_inc(v_a_2156_);
lean_dec_ref_known(v_a_2141_, 1);
v___x_2157_ = lean_apply_2(v_h__8_2130_, v_a_2155_, v_a_2156_);
return v___x_2157_;
}
default: 
{
lean_object* v_a_2158_; lean_object* v_a_2159_; lean_object* v___x_2160_; 
lean_inc_ref(v_a_2141_);
lean_dec(v_h__8_2130_);
lean_dec(v_h__7_2129_);
lean_dec(v_h__6_2128_);
lean_dec(v_h__5_2127_);
lean_dec(v_h__2_2124_);
v_a_2158_ = lean_ctor_get(v_l_2122_, 0);
lean_inc(v_a_2158_);
lean_dec_ref_known(v_l_2122_, 2);
v_a_2159_ = lean_ctor_get(v_a_2141_, 0);
lean_inc(v_a_2159_);
lean_dec_ref_known(v_a_2141_, 1);
v___x_2160_ = lean_apply_2(v_h__9_2131_, v_a_2158_, v_a_2159_);
return v___x_2160_;
}
}
}
case 4:
{
lean_object* v_a_2161_; lean_object* v___x_2162_; 
lean_dec(v_h__10_2132_);
lean_dec(v_h__9_2131_);
lean_dec(v_h__8_2130_);
lean_dec(v_h__7_2129_);
lean_dec(v_h__6_2128_);
lean_dec(v_h__5_2127_);
lean_dec(v_h__4_2126_);
lean_dec(v_h__3_2125_);
lean_dec(v_h__2_2124_);
lean_dec(v_h__1_2123_);
v_a_2161_ = lean_ctor_get(v_l_2122_, 0);
lean_inc(v_a_2161_);
lean_dec_ref_known(v_l_2122_, 1);
v___x_2162_ = lean_apply_1(v_h__11_2133_, v_a_2161_);
return v___x_2162_;
}
default: 
{
lean_object* v_a_2163_; lean_object* v___x_2164_; 
lean_dec(v_h__11_2133_);
lean_dec(v_h__9_2131_);
lean_dec(v_h__8_2130_);
lean_dec(v_h__7_2129_);
lean_dec(v_h__6_2128_);
lean_dec(v_h__5_2127_);
lean_dec(v_h__4_2126_);
lean_dec(v_h__3_2125_);
lean_dec(v_h__2_2124_);
lean_dec(v_h__1_2123_);
v_a_2163_ = lean_ctor_get(v_l_2122_, 0);
lean_inc(v_a_2163_);
lean_dec_ref_known(v_l_2122_, 1);
v___x_2164_ = lean_apply_1(v_h__10_2132_, v_a_2163_);
return v___x_2164_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_Canonical_normalizeAux_match__3_splitter(lean_object* v_motive_2165_, lean_object* v_l_2166_, lean_object* v_h__1_2167_, lean_object* v_h__2_2168_, lean_object* v_h__3_2169_, lean_object* v_h__4_2170_, lean_object* v_h__5_2171_, lean_object* v_h__6_2172_, lean_object* v_h__7_2173_, lean_object* v_h__8_2174_, lean_object* v_h__9_2175_, lean_object* v_h__10_2176_, lean_object* v_h__11_2177_){
_start:
{
switch(lean_obj_tag(v_l_2166_))
{
case 0:
{
lean_object* v___x_2178_; lean_object* v___x_2179_; 
lean_dec(v_h__11_2177_);
lean_dec(v_h__10_2176_);
lean_dec(v_h__9_2175_);
lean_dec(v_h__8_2174_);
lean_dec(v_h__7_2173_);
lean_dec(v_h__6_2172_);
lean_dec(v_h__5_2171_);
lean_dec(v_h__4_2170_);
lean_dec(v_h__3_2169_);
lean_dec(v_h__2_2168_);
v___x_2178_ = lean_box(0);
v___x_2179_ = lean_apply_1(v_h__1_2167_, v___x_2178_);
return v___x_2179_;
}
case 1:
{
lean_object* v_a_2180_; lean_object* v___x_2181_; 
lean_dec(v_h__11_2177_);
lean_dec(v_h__10_2176_);
lean_dec(v_h__9_2175_);
lean_dec(v_h__8_2174_);
lean_dec(v_h__7_2173_);
lean_dec(v_h__6_2172_);
lean_dec(v_h__5_2171_);
lean_dec(v_h__4_2170_);
lean_dec(v_h__2_2168_);
lean_dec(v_h__1_2167_);
v_a_2180_ = lean_ctor_get(v_l_2166_, 0);
lean_inc(v_a_2180_);
lean_dec_ref_known(v_l_2166_, 1);
v___x_2181_ = lean_apply_1(v_h__3_2169_, v_a_2180_);
return v___x_2181_;
}
case 2:
{
lean_object* v_a_2182_; lean_object* v_a_2183_; lean_object* v___x_2184_; 
lean_dec(v_h__11_2177_);
lean_dec(v_h__10_2176_);
lean_dec(v_h__9_2175_);
lean_dec(v_h__8_2174_);
lean_dec(v_h__7_2173_);
lean_dec(v_h__6_2172_);
lean_dec(v_h__5_2171_);
lean_dec(v_h__3_2169_);
lean_dec(v_h__2_2168_);
lean_dec(v_h__1_2167_);
v_a_2182_ = lean_ctor_get(v_l_2166_, 0);
lean_inc(v_a_2182_);
v_a_2183_ = lean_ctor_get(v_l_2166_, 1);
lean_inc(v_a_2183_);
lean_dec_ref_known(v_l_2166_, 2);
v___x_2184_ = lean_apply_2(v_h__4_2170_, v_a_2182_, v_a_2183_);
return v___x_2184_;
}
case 3:
{
lean_object* v_a_2185_; 
lean_dec(v_h__11_2177_);
lean_dec(v_h__10_2176_);
lean_dec(v_h__4_2170_);
lean_dec(v_h__3_2169_);
lean_dec(v_h__1_2167_);
v_a_2185_ = lean_ctor_get(v_l_2166_, 1);
switch(lean_obj_tag(v_a_2185_))
{
case 0:
{
lean_object* v_a_2186_; lean_object* v___x_2187_; 
lean_dec(v_h__9_2175_);
lean_dec(v_h__8_2174_);
lean_dec(v_h__7_2173_);
lean_dec(v_h__6_2172_);
lean_dec(v_h__5_2171_);
v_a_2186_ = lean_ctor_get(v_l_2166_, 0);
lean_inc(v_a_2186_);
lean_dec_ref_known(v_l_2166_, 2);
v___x_2187_ = lean_apply_1(v_h__2_2168_, v_a_2186_);
return v___x_2187_;
}
case 1:
{
lean_object* v_a_2188_; lean_object* v_a_2189_; lean_object* v___x_2190_; 
lean_inc_ref(v_a_2185_);
lean_dec(v_h__9_2175_);
lean_dec(v_h__8_2174_);
lean_dec(v_h__7_2173_);
lean_dec(v_h__6_2172_);
lean_dec(v_h__2_2168_);
v_a_2188_ = lean_ctor_get(v_l_2166_, 0);
lean_inc(v_a_2188_);
lean_dec_ref_known(v_l_2166_, 2);
v_a_2189_ = lean_ctor_get(v_a_2185_, 0);
lean_inc(v_a_2189_);
lean_dec_ref_known(v_a_2185_, 1);
v___x_2190_ = lean_apply_2(v_h__5_2171_, v_a_2188_, v_a_2189_);
return v___x_2190_;
}
case 2:
{
lean_object* v_a_2191_; lean_object* v_a_2192_; lean_object* v_a_2193_; lean_object* v___x_2194_; 
lean_inc_ref(v_a_2185_);
lean_dec(v_h__9_2175_);
lean_dec(v_h__8_2174_);
lean_dec(v_h__7_2173_);
lean_dec(v_h__5_2171_);
lean_dec(v_h__2_2168_);
v_a_2191_ = lean_ctor_get(v_l_2166_, 0);
lean_inc(v_a_2191_);
lean_dec_ref_known(v_l_2166_, 2);
v_a_2192_ = lean_ctor_get(v_a_2185_, 0);
lean_inc(v_a_2192_);
v_a_2193_ = lean_ctor_get(v_a_2185_, 1);
lean_inc(v_a_2193_);
lean_dec_ref_known(v_a_2185_, 2);
v___x_2194_ = lean_apply_3(v_h__6_2172_, v_a_2191_, v_a_2192_, v_a_2193_);
return v___x_2194_;
}
case 3:
{
lean_object* v_a_2195_; lean_object* v_a_2196_; lean_object* v_a_2197_; lean_object* v___x_2198_; 
lean_inc_ref(v_a_2185_);
lean_dec(v_h__9_2175_);
lean_dec(v_h__8_2174_);
lean_dec(v_h__6_2172_);
lean_dec(v_h__5_2171_);
lean_dec(v_h__2_2168_);
v_a_2195_ = lean_ctor_get(v_l_2166_, 0);
lean_inc(v_a_2195_);
lean_dec_ref_known(v_l_2166_, 2);
v_a_2196_ = lean_ctor_get(v_a_2185_, 0);
lean_inc(v_a_2196_);
v_a_2197_ = lean_ctor_get(v_a_2185_, 1);
lean_inc(v_a_2197_);
lean_dec_ref_known(v_a_2185_, 2);
v___x_2198_ = lean_apply_3(v_h__7_2173_, v_a_2195_, v_a_2196_, v_a_2197_);
return v___x_2198_;
}
case 4:
{
lean_object* v_a_2199_; lean_object* v_a_2200_; lean_object* v___x_2201_; 
lean_inc_ref(v_a_2185_);
lean_dec(v_h__9_2175_);
lean_dec(v_h__7_2173_);
lean_dec(v_h__6_2172_);
lean_dec(v_h__5_2171_);
lean_dec(v_h__2_2168_);
v_a_2199_ = lean_ctor_get(v_l_2166_, 0);
lean_inc(v_a_2199_);
lean_dec_ref_known(v_l_2166_, 2);
v_a_2200_ = lean_ctor_get(v_a_2185_, 0);
lean_inc(v_a_2200_);
lean_dec_ref_known(v_a_2185_, 1);
v___x_2201_ = lean_apply_2(v_h__8_2174_, v_a_2199_, v_a_2200_);
return v___x_2201_;
}
default: 
{
lean_object* v_a_2202_; lean_object* v_a_2203_; lean_object* v___x_2204_; 
lean_inc_ref(v_a_2185_);
lean_dec(v_h__8_2174_);
lean_dec(v_h__7_2173_);
lean_dec(v_h__6_2172_);
lean_dec(v_h__5_2171_);
lean_dec(v_h__2_2168_);
v_a_2202_ = lean_ctor_get(v_l_2166_, 0);
lean_inc(v_a_2202_);
lean_dec_ref_known(v_l_2166_, 2);
v_a_2203_ = lean_ctor_get(v_a_2185_, 0);
lean_inc(v_a_2203_);
lean_dec_ref_known(v_a_2185_, 1);
v___x_2204_ = lean_apply_2(v_h__9_2175_, v_a_2202_, v_a_2203_);
return v___x_2204_;
}
}
}
case 4:
{
lean_object* v_a_2205_; lean_object* v___x_2206_; 
lean_dec(v_h__10_2176_);
lean_dec(v_h__9_2175_);
lean_dec(v_h__8_2174_);
lean_dec(v_h__7_2173_);
lean_dec(v_h__6_2172_);
lean_dec(v_h__5_2171_);
lean_dec(v_h__4_2170_);
lean_dec(v_h__3_2169_);
lean_dec(v_h__2_2168_);
lean_dec(v_h__1_2167_);
v_a_2205_ = lean_ctor_get(v_l_2166_, 0);
lean_inc(v_a_2205_);
lean_dec_ref_known(v_l_2166_, 1);
v___x_2206_ = lean_apply_1(v_h__11_2177_, v_a_2205_);
return v___x_2206_;
}
default: 
{
lean_object* v_a_2207_; lean_object* v___x_2208_; 
lean_dec(v_h__11_2177_);
lean_dec(v_h__9_2175_);
lean_dec(v_h__8_2174_);
lean_dec(v_h__7_2173_);
lean_dec(v_h__6_2172_);
lean_dec(v_h__5_2171_);
lean_dec(v_h__4_2170_);
lean_dec(v_h__3_2169_);
lean_dec(v_h__2_2168_);
lean_dec(v_h__1_2167_);
v_a_2207_ = lean_ctor_get(v_l_2166_, 0);
lean_inc(v_a_2207_);
lean_dec_ref_known(v_l_2166_, 1);
v___x_2208_ = lean_apply_1(v_h__10_2176_, v_a_2207_);
return v___x_2208_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_Canonical_normalizeAux_match__1_splitter___redArg(lean_object* v_x_2209_, lean_object* v_h__1_2210_, lean_object* v_h__2_2211_){
_start:
{
if (lean_obj_tag(v_x_2209_) == 0)
{
lean_object* v___x_2212_; lean_object* v___x_2213_; 
lean_dec(v_h__1_2210_);
v___x_2212_ = lean_box(0);
v___x_2213_ = lean_apply_1(v_h__2_2211_, v___x_2212_);
return v___x_2213_;
}
else
{
lean_object* v_val_2214_; lean_object* v___x_2215_; 
lean_dec(v_h__2_2211_);
v_val_2214_ = lean_ctor_get(v_x_2209_, 0);
lean_inc(v_val_2214_);
lean_dec_ref_known(v_x_2209_, 1);
v___x_2215_ = lean_apply_1(v_h__1_2210_, v_val_2214_);
return v___x_2215_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_Canonical_normalizeAux_match__1_splitter(lean_object* v_motive_2216_, lean_object* v_x_2217_, lean_object* v_h__1_2218_, lean_object* v_h__2_2219_){
_start:
{
if (lean_obj_tag(v_x_2217_) == 0)
{
lean_object* v___x_2220_; lean_object* v___x_2221_; 
lean_dec(v_h__1_2218_);
v___x_2220_ = lean_box(0);
v___x_2221_ = lean_apply_1(v_h__2_2219_, v___x_2220_);
return v___x_2221_;
}
else
{
lean_object* v_val_2222_; lean_object* v___x_2223_; 
lean_dec(v_h__2_2219_);
v_val_2222_ = lean_ctor_get(v_x_2217_, 0);
lean_inc(v_val_2222_);
lean_dec_ref_known(v_x_2217_, 1);
v___x_2223_ = lean_apply_1(v_h__1_2218_, v_val_2222_);
return v___x_2223_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_subsumeVars(lean_object* v_x_2224_, lean_object* v_x_2225_){
_start:
{
if (lean_obj_tag(v_x_2224_) == 0)
{
lean_dec(v_x_2225_);
return v_x_2224_;
}
else
{
if (lean_obj_tag(v_x_2225_) == 0)
{
return v_x_2224_;
}
else
{
lean_object* v_head_2226_; lean_object* v_head_2227_; lean_object* v_tail_2228_; lean_object* v_tail_2229_; lean_object* v_var_2230_; lean_object* v_offset_2231_; lean_object* v_var_2232_; lean_object* v_offset_2233_; uint8_t v___x_2234_; 
v_head_2226_ = lean_ctor_get(v_x_2224_, 0);
v_head_2227_ = lean_ctor_get(v_x_2225_, 0);
v_tail_2228_ = lean_ctor_get(v_x_2224_, 1);
v_tail_2229_ = lean_ctor_get(v_x_2225_, 1);
v_var_2230_ = lean_ctor_get(v_head_2226_, 0);
v_offset_2231_ = lean_ctor_get(v_head_2226_, 1);
v_var_2232_ = lean_ctor_get(v_head_2227_, 0);
v_offset_2233_ = lean_ctor_get(v_head_2227_, 1);
v___x_2234_ = l_Lean_Name_cmp(v_var_2230_, v_var_2232_);
switch(v___x_2234_)
{
case 0:
{
lean_object* v___x_2236_; uint8_t v_isShared_2237_; uint8_t v_isSharedCheck_2242_; 
lean_inc(v_tail_2228_);
lean_inc(v_head_2226_);
v_isSharedCheck_2242_ = !lean_is_exclusive(v_x_2224_);
if (v_isSharedCheck_2242_ == 0)
{
lean_object* v_unused_2243_; lean_object* v_unused_2244_; 
v_unused_2243_ = lean_ctor_get(v_x_2224_, 1);
lean_dec(v_unused_2243_);
v_unused_2244_ = lean_ctor_get(v_x_2224_, 0);
lean_dec(v_unused_2244_);
v___x_2236_ = v_x_2224_;
v_isShared_2237_ = v_isSharedCheck_2242_;
goto v_resetjp_2235_;
}
else
{
lean_dec(v_x_2224_);
v___x_2236_ = lean_box(0);
v_isShared_2237_ = v_isSharedCheck_2242_;
goto v_resetjp_2235_;
}
v_resetjp_2235_:
{
lean_object* v___x_2238_; lean_object* v___x_2240_; 
v___x_2238_ = l_Lean_Level_Canonical_subsumeVars(v_tail_2228_, v_x_2225_);
if (v_isShared_2237_ == 0)
{
lean_ctor_set(v___x_2236_, 1, v___x_2238_);
v___x_2240_ = v___x_2236_;
goto v_reusejp_2239_;
}
else
{
lean_object* v_reuseFailAlloc_2241_; 
v_reuseFailAlloc_2241_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2241_, 0, v_head_2226_);
lean_ctor_set(v_reuseFailAlloc_2241_, 1, v___x_2238_);
v___x_2240_ = v_reuseFailAlloc_2241_;
goto v_reusejp_2239_;
}
v_reusejp_2239_:
{
return v___x_2240_;
}
}
}
case 1:
{
lean_object* v___x_2246_; uint8_t v_isShared_2247_; uint8_t v_isSharedCheck_2254_; 
lean_inc(v_offset_2233_);
lean_inc(v_tail_2229_);
lean_inc(v_tail_2228_);
lean_inc(v_head_2226_);
lean_dec_ref_known(v_x_2224_, 2);
v_isSharedCheck_2254_ = !lean_is_exclusive(v_x_2225_);
if (v_isSharedCheck_2254_ == 0)
{
lean_object* v_unused_2255_; lean_object* v_unused_2256_; 
v_unused_2255_ = lean_ctor_get(v_x_2225_, 1);
lean_dec(v_unused_2255_);
v_unused_2256_ = lean_ctor_get(v_x_2225_, 0);
lean_dec(v_unused_2256_);
v___x_2246_ = v_x_2225_;
v_isShared_2247_ = v_isSharedCheck_2254_;
goto v_resetjp_2245_;
}
else
{
lean_dec(v_x_2225_);
v___x_2246_ = lean_box(0);
v_isShared_2247_ = v_isSharedCheck_2254_;
goto v_resetjp_2245_;
}
v_resetjp_2245_:
{
uint8_t v___x_2248_; 
v___x_2248_ = lean_nat_dec_le(v_offset_2231_, v_offset_2233_);
lean_dec(v_offset_2233_);
if (v___x_2248_ == 0)
{
lean_object* v___x_2249_; lean_object* v___x_2251_; 
v___x_2249_ = l_Lean_Level_Canonical_subsumeVars(v_tail_2228_, v_tail_2229_);
if (v_isShared_2247_ == 0)
{
lean_ctor_set(v___x_2246_, 1, v___x_2249_);
lean_ctor_set(v___x_2246_, 0, v_head_2226_);
v___x_2251_ = v___x_2246_;
goto v_reusejp_2250_;
}
else
{
lean_object* v_reuseFailAlloc_2252_; 
v_reuseFailAlloc_2252_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2252_, 0, v_head_2226_);
lean_ctor_set(v_reuseFailAlloc_2252_, 1, v___x_2249_);
v___x_2251_ = v_reuseFailAlloc_2252_;
goto v_reusejp_2250_;
}
v_reusejp_2250_:
{
return v___x_2251_;
}
}
else
{
lean_del_object(v___x_2246_);
lean_dec(v_head_2226_);
v_x_2224_ = v_tail_2228_;
v_x_2225_ = v_tail_2229_;
goto _start;
}
}
}
default: 
{
lean_inc(v_tail_2229_);
lean_dec_ref_known(v_x_2225_, 2);
v_x_2225_ = v_tail_2229_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_Canonical_subsumeVars_match__1_splitter___redArg(lean_object* v_x_2258_, lean_object* v_x_2259_, lean_object* v_h__1_2260_, lean_object* v_h__2_2261_, lean_object* v_h__3_2262_){
_start:
{
if (lean_obj_tag(v_x_2258_) == 0)
{
lean_object* v___x_2263_; 
lean_dec(v_h__3_2262_);
lean_dec(v_h__2_2261_);
v___x_2263_ = lean_apply_1(v_h__1_2260_, v_x_2259_);
return v___x_2263_;
}
else
{
lean_dec(v_h__1_2260_);
if (lean_obj_tag(v_x_2259_) == 0)
{
lean_object* v___x_2264_; 
lean_dec(v_h__3_2262_);
v___x_2264_ = lean_apply_2(v_h__2_2261_, v_x_2258_, lean_box(0));
return v___x_2264_;
}
else
{
lean_object* v_head_2265_; lean_object* v_tail_2266_; lean_object* v_head_2267_; lean_object* v_tail_2268_; lean_object* v___x_2269_; 
lean_dec(v_h__2_2261_);
v_head_2265_ = lean_ctor_get(v_x_2258_, 0);
lean_inc(v_head_2265_);
v_tail_2266_ = lean_ctor_get(v_x_2258_, 1);
lean_inc(v_tail_2266_);
lean_dec_ref_known(v_x_2258_, 2);
v_head_2267_ = lean_ctor_get(v_x_2259_, 0);
lean_inc(v_head_2267_);
v_tail_2268_ = lean_ctor_get(v_x_2259_, 1);
lean_inc(v_tail_2268_);
lean_dec_ref_known(v_x_2259_, 2);
v___x_2269_ = lean_apply_4(v_h__3_2262_, v_head_2265_, v_tail_2266_, v_head_2267_, v_tail_2268_);
return v___x_2269_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_Canonical_subsumeVars_match__1_splitter(lean_object* v_motive_2270_, lean_object* v_x_2271_, lean_object* v_x_2272_, lean_object* v_h__1_2273_, lean_object* v_h__2_2274_, lean_object* v_h__3_2275_){
_start:
{
if (lean_obj_tag(v_x_2271_) == 0)
{
lean_object* v___x_2276_; 
lean_dec(v_h__3_2275_);
lean_dec(v_h__2_2274_);
v___x_2276_ = lean_apply_1(v_h__1_2273_, v_x_2272_);
return v___x_2276_;
}
else
{
lean_dec(v_h__1_2273_);
if (lean_obj_tag(v_x_2272_) == 0)
{
lean_object* v___x_2277_; 
lean_dec(v_h__3_2275_);
v___x_2277_ = lean_apply_2(v_h__2_2274_, v_x_2271_, lean_box(0));
return v___x_2277_;
}
else
{
lean_object* v_head_2278_; lean_object* v_tail_2279_; lean_object* v_head_2280_; lean_object* v_tail_2281_; lean_object* v___x_2282_; 
lean_dec(v_h__2_2274_);
v_head_2278_ = lean_ctor_get(v_x_2271_, 0);
lean_inc(v_head_2278_);
v_tail_2279_ = lean_ctor_get(v_x_2271_, 1);
lean_inc(v_tail_2279_);
lean_dec_ref_known(v_x_2271_, 2);
v_head_2280_ = lean_ctor_get(v_x_2272_, 0);
lean_inc(v_head_2280_);
v_tail_2281_ = lean_ctor_get(v_x_2272_, 1);
lean_inc(v_tail_2281_);
lean_dec_ref_known(v_x_2272_, 2);
v___x_2282_ = lean_apply_4(v_h__3_2275_, v_head_2278_, v_tail_2279_, v_head_2280_, v_tail_2281_);
return v___x_2282_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_Canonical_subset_match__1_splitter___redArg(uint8_t v_x_2283_, lean_object* v_h__1_2284_, lean_object* v_h__2_2285_, lean_object* v_h__3_2286_){
_start:
{
switch(v_x_2283_)
{
case 0:
{
lean_object* v___x_2287_; lean_object* v___x_2288_; 
lean_dec(v_h__3_2286_);
lean_dec(v_h__2_2285_);
v___x_2287_ = lean_box(0);
v___x_2288_ = lean_apply_1(v_h__1_2284_, v___x_2287_);
return v___x_2288_;
}
case 1:
{
lean_object* v___x_2289_; lean_object* v___x_2290_; 
lean_dec(v_h__3_2286_);
lean_dec(v_h__1_2284_);
v___x_2289_ = lean_box(0);
v___x_2290_ = lean_apply_1(v_h__2_2285_, v___x_2289_);
return v___x_2290_;
}
default: 
{
lean_object* v___x_2291_; lean_object* v___x_2292_; 
lean_dec(v_h__2_2285_);
lean_dec(v_h__1_2284_);
v___x_2291_ = lean_box(0);
v___x_2292_ = lean_apply_1(v_h__3_2286_, v___x_2291_);
return v___x_2292_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_Canonical_subset_match__1_splitter___redArg___boxed(lean_object* v_x_2293_, lean_object* v_h__1_2294_, lean_object* v_h__2_2295_, lean_object* v_h__3_2296_){
_start:
{
uint8_t v_x_33__boxed_2297_; lean_object* v_res_2298_; 
v_x_33__boxed_2297_ = lean_unbox(v_x_2293_);
v_res_2298_ = l___private_Lean_Level_0__Lean_Level_Canonical_subset_match__1_splitter___redArg(v_x_33__boxed_2297_, v_h__1_2294_, v_h__2_2295_, v_h__3_2296_);
return v_res_2298_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_Canonical_subset_match__1_splitter(lean_object* v_motive_2299_, uint8_t v_x_2300_, lean_object* v_h__1_2301_, lean_object* v_h__2_2302_, lean_object* v_h__3_2303_){
_start:
{
switch(v_x_2300_)
{
case 0:
{
lean_object* v___x_2304_; lean_object* v___x_2305_; 
lean_dec(v_h__3_2303_);
lean_dec(v_h__2_2302_);
v___x_2304_ = lean_box(0);
v___x_2305_ = lean_apply_1(v_h__1_2301_, v___x_2304_);
return v___x_2305_;
}
case 1:
{
lean_object* v___x_2306_; lean_object* v___x_2307_; 
lean_dec(v_h__3_2303_);
lean_dec(v_h__1_2301_);
v___x_2306_ = lean_box(0);
v___x_2307_ = lean_apply_1(v_h__2_2302_, v___x_2306_);
return v___x_2307_;
}
default: 
{
lean_object* v___x_2308_; lean_object* v___x_2309_; 
lean_dec(v_h__2_2302_);
lean_dec(v_h__1_2301_);
v___x_2308_ = lean_box(0);
v___x_2309_ = lean_apply_1(v_h__3_2303_, v___x_2308_);
return v___x_2309_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_Canonical_subset_match__1_splitter___boxed(lean_object* v_motive_2310_, lean_object* v_x_2311_, lean_object* v_h__1_2312_, lean_object* v_h__2_2313_, lean_object* v_h__3_2314_){
_start:
{
uint8_t v_x_48__boxed_2315_; lean_object* v_res_2316_; 
v_x_48__boxed_2315_ = lean_unbox(v_x_2311_);
v_res_2316_ = l___private_Lean_Level_0__Lean_Level_Canonical_subset_match__1_splitter(v_motive_2310_, v_x_48__boxed_2315_, v_h__1_2312_, v_h__2_2313_, v_h__3_2314_);
return v_res_2316_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Level_Canonical_Node_subsumeBy_spec__0(lean_object* v_x_2317_, lean_object* v_x_2318_){
_start:
{
if (lean_obj_tag(v_x_2318_) == 0)
{
lean_inc(v_x_2317_);
return v_x_2317_;
}
else
{
lean_object* v_head_2319_; lean_object* v_tail_2320_; lean_object* v_offset_2321_; uint8_t v___x_2322_; 
v_head_2319_ = lean_ctor_get(v_x_2318_, 0);
v_tail_2320_ = lean_ctor_get(v_x_2318_, 1);
v_offset_2321_ = lean_ctor_get(v_head_2319_, 1);
v___x_2322_ = lean_nat_dec_le(v_x_2317_, v_offset_2321_);
if (v___x_2322_ == 0)
{
v_x_2318_ = v_tail_2320_;
goto _start;
}
else
{
v_x_2317_ = v_offset_2321_;
v_x_2318_ = v_tail_2320_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Level_Canonical_Node_subsumeBy_spec__0___boxed(lean_object* v_x_2325_, lean_object* v_x_2326_){
_start:
{
lean_object* v_res_2327_; 
v_res_2327_ = l_List_foldl___at___00Lean_Level_Canonical_Node_subsumeBy_spec__0(v_x_2325_, v_x_2326_);
lean_dec(v_x_2326_);
lean_dec(v_x_2325_);
return v_res_2327_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_Node_subsumeBy(uint8_t v_same_2328_, lean_object* v_n_u2081_2329_, lean_object* v_n_u2082_2330_){
_start:
{
lean_object* v___y_2332_; lean_object* v_const_2345_; lean_object* v_var_2346_; lean_object* v___x_2347_; uint8_t v___x_2357_; 
v_const_2345_ = lean_ctor_get(v_n_u2081_2329_, 0);
v_var_2346_ = lean_ctor_get(v_n_u2081_2329_, 1);
v___x_2347_ = lean_unsigned_to_nat(0u);
v___x_2357_ = lean_nat_dec_eq(v_const_2345_, v___x_2347_);
if (v___x_2357_ == 0)
{
if (v_same_2328_ == 0)
{
lean_object* v_const_2358_; uint8_t v___x_2359_; 
v_const_2358_ = lean_ctor_get(v_n_u2082_2330_, 0);
v___x_2359_ = lean_nat_dec_lt(v_const_2358_, v_const_2345_);
if (v___x_2359_ == 0)
{
lean_inc(v_var_2346_);
lean_dec_ref(v_n_u2081_2329_);
goto v___jp_2348_;
}
else
{
goto v___jp_2350_;
}
}
else
{
goto v___jp_2350_;
}
}
else
{
v___y_2332_ = v_n_u2081_2329_;
goto v___jp_2331_;
}
v___jp_2331_:
{
if (v_same_2328_ == 0)
{
lean_object* v_var_2333_; uint8_t v___x_2334_; 
v_var_2333_ = lean_ctor_get(v_n_u2082_2330_, 1);
lean_inc(v_var_2333_);
lean_dec_ref(v_n_u2082_2330_);
v___x_2334_ = l_List_isEmpty___redArg(v_var_2333_);
if (v___x_2334_ == 0)
{
lean_object* v_const_2335_; lean_object* v_var_2336_; lean_object* v___x_2338_; uint8_t v_isShared_2339_; uint8_t v_isSharedCheck_2344_; 
v_const_2335_ = lean_ctor_get(v___y_2332_, 0);
v_var_2336_ = lean_ctor_get(v___y_2332_, 1);
v_isSharedCheck_2344_ = !lean_is_exclusive(v___y_2332_);
if (v_isSharedCheck_2344_ == 0)
{
v___x_2338_ = v___y_2332_;
v_isShared_2339_ = v_isSharedCheck_2344_;
goto v_resetjp_2337_;
}
else
{
lean_inc(v_var_2336_);
lean_inc(v_const_2335_);
lean_dec(v___y_2332_);
v___x_2338_ = lean_box(0);
v_isShared_2339_ = v_isSharedCheck_2344_;
goto v_resetjp_2337_;
}
v_resetjp_2337_:
{
lean_object* v___x_2340_; lean_object* v___x_2342_; 
v___x_2340_ = l_Lean_Level_Canonical_subsumeVars(v_var_2336_, v_var_2333_);
if (v_isShared_2339_ == 0)
{
lean_ctor_set(v___x_2338_, 1, v___x_2340_);
v___x_2342_ = v___x_2338_;
goto v_reusejp_2341_;
}
else
{
lean_object* v_reuseFailAlloc_2343_; 
v_reuseFailAlloc_2343_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2343_, 0, v_const_2335_);
lean_ctor_set(v_reuseFailAlloc_2343_, 1, v___x_2340_);
v___x_2342_ = v_reuseFailAlloc_2343_;
goto v_reusejp_2341_;
}
v_reusejp_2341_:
{
return v___x_2342_;
}
}
}
else
{
lean_dec(v_var_2333_);
return v___y_2332_;
}
}
else
{
lean_dec_ref(v_n_u2082_2330_);
return v___y_2332_;
}
}
v___jp_2348_:
{
lean_object* v___x_2349_; 
v___x_2349_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2349_, 0, v___x_2347_);
lean_ctor_set(v___x_2349_, 1, v_var_2346_);
v___y_2332_ = v___x_2349_;
goto v___jp_2331_;
}
v___jp_2350_:
{
lean_object* v_var_2351_; uint8_t v___x_2352_; 
v_var_2351_ = lean_ctor_get(v_n_u2082_2330_, 1);
v___x_2352_ = l_List_isEmpty___redArg(v_var_2351_);
if (v___x_2352_ == 0)
{
lean_object* v___x_2353_; lean_object* v___x_2354_; lean_object* v___x_2355_; uint8_t v___x_2356_; 
v___x_2353_ = l_List_foldl___at___00Lean_Level_Canonical_Node_subsumeBy_spec__0(v___x_2347_, v_var_2351_);
v___x_2354_ = lean_unsigned_to_nat(1u);
v___x_2355_ = lean_nat_add(v___x_2353_, v___x_2354_);
lean_dec(v___x_2353_);
v___x_2356_ = lean_nat_dec_lt(v___x_2355_, v_const_2345_);
lean_dec(v___x_2355_);
if (v___x_2356_ == 0)
{
lean_inc(v_var_2346_);
lean_dec_ref(v_n_u2081_2329_);
goto v___jp_2348_;
}
else
{
v___y_2332_ = v_n_u2081_2329_;
goto v___jp_2331_;
}
}
else
{
v___y_2332_ = v_n_u2081_2329_;
goto v___jp_2331_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_Node_subsumeBy___boxed(lean_object* v_same_2360_, lean_object* v_n_u2081_2361_, lean_object* v_n_u2082_2362_){
_start:
{
uint8_t v_same_boxed_2363_; lean_object* v_res_2364_; 
v_same_boxed_2363_ = lean_unbox(v_same_2360_);
v_res_2364_ = l_Lean_Level_Canonical_Node_subsumeBy(v_same_boxed_2363_, v_n_u2081_2361_, v_n_u2082_2362_);
return v_res_2364_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_Node_subsume(lean_object* v_p_u2081_2365_, lean_object* v_n_u2081_2366_, lean_object* v_p_u2082_2367_, lean_object* v_n_u2082_2368_){
_start:
{
lean_object* v___x_2369_; uint8_t v___x_2370_; 
v___x_2369_ = ((lean_object*)(l_Lean_Level_Canonical_instOrdName___closed__0));
lean_inc(v_p_u2081_2365_);
lean_inc(v_p_u2082_2367_);
v___x_2370_ = l_Lean_Level_Canonical_subset___redArg(v___x_2369_, v_p_u2082_2367_, v_p_u2081_2365_);
if (v___x_2370_ == 0)
{
lean_dec_ref(v_n_u2082_2368_);
lean_dec(v_p_u2082_2367_);
lean_dec(v_p_u2081_2365_);
return v_n_u2081_2366_;
}
else
{
lean_object* v___x_2371_; lean_object* v___x_2372_; uint8_t v___x_2373_; lean_object* v___x_2374_; 
v___x_2371_ = l_List_lengthTR___redArg(v_p_u2081_2365_);
lean_dec(v_p_u2081_2365_);
v___x_2372_ = l_List_lengthTR___redArg(v_p_u2082_2367_);
lean_dec(v_p_u2082_2367_);
v___x_2373_ = lean_nat_dec_eq(v___x_2371_, v___x_2372_);
lean_dec(v___x_2372_);
lean_dec(v___x_2371_);
v___x_2374_ = l_Lean_Level_Canonical_Node_subsumeBy(v___x_2373_, v_n_u2081_2366_, v_n_u2082_2368_);
return v___x_2374_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_minimize_spec__0_spec__0(lean_object* v_p_u2081_2375_, lean_object* v_init_2376_, lean_object* v_x_2377_){
_start:
{
if (lean_obj_tag(v_x_2377_) == 0)
{
lean_object* v_k_2378_; lean_object* v_v_2379_; lean_object* v_l_2380_; lean_object* v_r_2381_; lean_object* v___x_2382_; lean_object* v___x_2383_; 
v_k_2378_ = lean_ctor_get(v_x_2377_, 1);
lean_inc(v_k_2378_);
v_v_2379_ = lean_ctor_get(v_x_2377_, 2);
lean_inc(v_v_2379_);
v_l_2380_ = lean_ctor_get(v_x_2377_, 3);
lean_inc(v_l_2380_);
v_r_2381_ = lean_ctor_get(v_x_2377_, 4);
lean_inc(v_r_2381_);
lean_dec_ref_known(v_x_2377_, 5);
lean_inc_n(v_p_u2081_2375_, 2);
v___x_2382_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_minimize_spec__0_spec__0(v_p_u2081_2375_, v_init_2376_, v_l_2380_);
v___x_2383_ = l_Lean_Level_Canonical_Node_subsume(v_p_u2081_2375_, v___x_2382_, v_k_2378_, v_v_2379_);
v_init_2376_ = v___x_2383_;
v_x_2377_ = v_r_2381_;
goto _start;
}
else
{
lean_dec(v_p_u2081_2375_);
return v_init_2376_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_NormLevel_minimize(lean_object* v_acc_2385_, lean_object* v_p_u2081_2386_, lean_object* v_n_u2081_2387_){
_start:
{
lean_object* v___x_2388_; 
v___x_2388_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_minimize_spec__0_spec__0(v_p_u2081_2386_, v_n_u2081_2387_, v_acc_2385_);
return v___x_2388_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_minimize_spec__0(lean_object* v_p_u2081_2389_, lean_object* v_init_2390_, lean_object* v_t_2391_){
_start:
{
lean_object* v___x_2392_; 
v___x_2392_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_minimize_spec__0_spec__0(v_p_u2081_2389_, v_init_2390_, v_t_2391_);
return v___x_2392_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__0___redArg(lean_object* v_k_2393_, lean_object* v_v_2394_, lean_object* v_t_2395_){
_start:
{
if (lean_obj_tag(v_t_2395_) == 0)
{
lean_object* v_size_2396_; lean_object* v_k_2397_; lean_object* v_v_2398_; lean_object* v_l_2399_; lean_object* v_r_2400_; lean_object* v___x_2402_; uint8_t v_isShared_2403_; uint8_t v_isSharedCheck_2680_; 
v_size_2396_ = lean_ctor_get(v_t_2395_, 0);
v_k_2397_ = lean_ctor_get(v_t_2395_, 1);
v_v_2398_ = lean_ctor_get(v_t_2395_, 2);
v_l_2399_ = lean_ctor_get(v_t_2395_, 3);
v_r_2400_ = lean_ctor_get(v_t_2395_, 4);
v_isSharedCheck_2680_ = !lean_is_exclusive(v_t_2395_);
if (v_isSharedCheck_2680_ == 0)
{
v___x_2402_ = v_t_2395_;
v_isShared_2403_ = v_isSharedCheck_2680_;
goto v_resetjp_2401_;
}
else
{
lean_inc(v_r_2400_);
lean_inc(v_l_2399_);
lean_inc(v_v_2398_);
lean_inc(v_k_2397_);
lean_inc(v_size_2396_);
lean_dec(v_t_2395_);
v___x_2402_ = lean_box(0);
v_isShared_2403_ = v_isSharedCheck_2680_;
goto v_resetjp_2401_;
}
v_resetjp_2401_:
{
uint8_t v___x_2404_; 
v___x_2404_ = l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0(v_k_2393_, v_k_2397_);
switch(v___x_2404_)
{
case 0:
{
lean_object* v_impl_2405_; lean_object* v___x_2406_; 
lean_dec(v_size_2396_);
v_impl_2405_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__0___redArg(v_k_2393_, v_v_2394_, v_l_2399_);
v___x_2406_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_r_2400_) == 0)
{
lean_object* v_size_2407_; lean_object* v_size_2408_; lean_object* v_k_2409_; lean_object* v_v_2410_; lean_object* v_l_2411_; lean_object* v_r_2412_; lean_object* v___x_2413_; lean_object* v___x_2414_; uint8_t v___x_2415_; 
v_size_2407_ = lean_ctor_get(v_r_2400_, 0);
v_size_2408_ = lean_ctor_get(v_impl_2405_, 0);
v_k_2409_ = lean_ctor_get(v_impl_2405_, 1);
v_v_2410_ = lean_ctor_get(v_impl_2405_, 2);
v_l_2411_ = lean_ctor_get(v_impl_2405_, 3);
v_r_2412_ = lean_ctor_get(v_impl_2405_, 4);
lean_inc(v_r_2412_);
v___x_2413_ = lean_unsigned_to_nat(3u);
v___x_2414_ = lean_nat_mul(v___x_2413_, v_size_2407_);
v___x_2415_ = lean_nat_dec_lt(v___x_2414_, v_size_2408_);
lean_dec(v___x_2414_);
if (v___x_2415_ == 0)
{
lean_object* v___x_2416_; lean_object* v___x_2417_; lean_object* v___x_2419_; 
lean_dec(v_r_2412_);
v___x_2416_ = lean_nat_add(v___x_2406_, v_size_2408_);
v___x_2417_ = lean_nat_add(v___x_2416_, v_size_2407_);
lean_dec(v___x_2416_);
if (v_isShared_2403_ == 0)
{
lean_ctor_set(v___x_2402_, 3, v_impl_2405_);
lean_ctor_set(v___x_2402_, 0, v___x_2417_);
v___x_2419_ = v___x_2402_;
goto v_reusejp_2418_;
}
else
{
lean_object* v_reuseFailAlloc_2420_; 
v_reuseFailAlloc_2420_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2420_, 0, v___x_2417_);
lean_ctor_set(v_reuseFailAlloc_2420_, 1, v_k_2397_);
lean_ctor_set(v_reuseFailAlloc_2420_, 2, v_v_2398_);
lean_ctor_set(v_reuseFailAlloc_2420_, 3, v_impl_2405_);
lean_ctor_set(v_reuseFailAlloc_2420_, 4, v_r_2400_);
v___x_2419_ = v_reuseFailAlloc_2420_;
goto v_reusejp_2418_;
}
v_reusejp_2418_:
{
return v___x_2419_;
}
}
else
{
lean_object* v___x_2422_; uint8_t v_isShared_2423_; uint8_t v_isSharedCheck_2486_; 
lean_inc(v_l_2411_);
lean_inc(v_v_2410_);
lean_inc(v_k_2409_);
lean_inc(v_size_2408_);
v_isSharedCheck_2486_ = !lean_is_exclusive(v_impl_2405_);
if (v_isSharedCheck_2486_ == 0)
{
lean_object* v_unused_2487_; lean_object* v_unused_2488_; lean_object* v_unused_2489_; lean_object* v_unused_2490_; lean_object* v_unused_2491_; 
v_unused_2487_ = lean_ctor_get(v_impl_2405_, 4);
lean_dec(v_unused_2487_);
v_unused_2488_ = lean_ctor_get(v_impl_2405_, 3);
lean_dec(v_unused_2488_);
v_unused_2489_ = lean_ctor_get(v_impl_2405_, 2);
lean_dec(v_unused_2489_);
v_unused_2490_ = lean_ctor_get(v_impl_2405_, 1);
lean_dec(v_unused_2490_);
v_unused_2491_ = lean_ctor_get(v_impl_2405_, 0);
lean_dec(v_unused_2491_);
v___x_2422_ = v_impl_2405_;
v_isShared_2423_ = v_isSharedCheck_2486_;
goto v_resetjp_2421_;
}
else
{
lean_dec(v_impl_2405_);
v___x_2422_ = lean_box(0);
v_isShared_2423_ = v_isSharedCheck_2486_;
goto v_resetjp_2421_;
}
v_resetjp_2421_:
{
lean_object* v_size_2424_; lean_object* v_size_2425_; lean_object* v_k_2426_; lean_object* v_v_2427_; lean_object* v_l_2428_; lean_object* v_r_2429_; lean_object* v___x_2430_; lean_object* v___x_2431_; uint8_t v___x_2432_; 
v_size_2424_ = lean_ctor_get(v_l_2411_, 0);
v_size_2425_ = lean_ctor_get(v_r_2412_, 0);
v_k_2426_ = lean_ctor_get(v_r_2412_, 1);
v_v_2427_ = lean_ctor_get(v_r_2412_, 2);
v_l_2428_ = lean_ctor_get(v_r_2412_, 3);
v_r_2429_ = lean_ctor_get(v_r_2412_, 4);
v___x_2430_ = lean_unsigned_to_nat(2u);
v___x_2431_ = lean_nat_mul(v___x_2430_, v_size_2424_);
v___x_2432_ = lean_nat_dec_lt(v_size_2425_, v___x_2431_);
lean_dec(v___x_2431_);
if (v___x_2432_ == 0)
{
lean_object* v___x_2434_; uint8_t v_isShared_2435_; uint8_t v_isSharedCheck_2461_; 
lean_inc(v_r_2429_);
lean_inc(v_l_2428_);
lean_inc(v_v_2427_);
lean_inc(v_k_2426_);
v_isSharedCheck_2461_ = !lean_is_exclusive(v_r_2412_);
if (v_isSharedCheck_2461_ == 0)
{
lean_object* v_unused_2462_; lean_object* v_unused_2463_; lean_object* v_unused_2464_; lean_object* v_unused_2465_; lean_object* v_unused_2466_; 
v_unused_2462_ = lean_ctor_get(v_r_2412_, 4);
lean_dec(v_unused_2462_);
v_unused_2463_ = lean_ctor_get(v_r_2412_, 3);
lean_dec(v_unused_2463_);
v_unused_2464_ = lean_ctor_get(v_r_2412_, 2);
lean_dec(v_unused_2464_);
v_unused_2465_ = lean_ctor_get(v_r_2412_, 1);
lean_dec(v_unused_2465_);
v_unused_2466_ = lean_ctor_get(v_r_2412_, 0);
lean_dec(v_unused_2466_);
v___x_2434_ = v_r_2412_;
v_isShared_2435_ = v_isSharedCheck_2461_;
goto v_resetjp_2433_;
}
else
{
lean_dec(v_r_2412_);
v___x_2434_ = lean_box(0);
v_isShared_2435_ = v_isSharedCheck_2461_;
goto v_resetjp_2433_;
}
v_resetjp_2433_:
{
lean_object* v___x_2436_; lean_object* v___x_2437_; lean_object* v___y_2439_; lean_object* v___y_2440_; lean_object* v___y_2441_; lean_object* v___x_2449_; lean_object* v___y_2451_; 
v___x_2436_ = lean_nat_add(v___x_2406_, v_size_2408_);
lean_dec(v_size_2408_);
v___x_2437_ = lean_nat_add(v___x_2436_, v_size_2407_);
lean_dec(v___x_2436_);
v___x_2449_ = lean_nat_add(v___x_2406_, v_size_2424_);
if (lean_obj_tag(v_l_2428_) == 0)
{
lean_object* v_size_2459_; 
v_size_2459_ = lean_ctor_get(v_l_2428_, 0);
lean_inc(v_size_2459_);
v___y_2451_ = v_size_2459_;
goto v___jp_2450_;
}
else
{
lean_object* v___x_2460_; 
v___x_2460_ = lean_unsigned_to_nat(0u);
v___y_2451_ = v___x_2460_;
goto v___jp_2450_;
}
v___jp_2438_:
{
lean_object* v___x_2442_; lean_object* v___x_2444_; 
v___x_2442_ = lean_nat_add(v___y_2440_, v___y_2441_);
lean_dec(v___y_2441_);
lean_dec(v___y_2440_);
if (v_isShared_2435_ == 0)
{
lean_ctor_set(v___x_2434_, 4, v_r_2400_);
lean_ctor_set(v___x_2434_, 3, v_r_2429_);
lean_ctor_set(v___x_2434_, 2, v_v_2398_);
lean_ctor_set(v___x_2434_, 1, v_k_2397_);
lean_ctor_set(v___x_2434_, 0, v___x_2442_);
v___x_2444_ = v___x_2434_;
goto v_reusejp_2443_;
}
else
{
lean_object* v_reuseFailAlloc_2448_; 
v_reuseFailAlloc_2448_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2448_, 0, v___x_2442_);
lean_ctor_set(v_reuseFailAlloc_2448_, 1, v_k_2397_);
lean_ctor_set(v_reuseFailAlloc_2448_, 2, v_v_2398_);
lean_ctor_set(v_reuseFailAlloc_2448_, 3, v_r_2429_);
lean_ctor_set(v_reuseFailAlloc_2448_, 4, v_r_2400_);
v___x_2444_ = v_reuseFailAlloc_2448_;
goto v_reusejp_2443_;
}
v_reusejp_2443_:
{
lean_object* v___x_2446_; 
if (v_isShared_2423_ == 0)
{
lean_ctor_set(v___x_2422_, 4, v___x_2444_);
lean_ctor_set(v___x_2422_, 3, v___y_2439_);
lean_ctor_set(v___x_2422_, 2, v_v_2427_);
lean_ctor_set(v___x_2422_, 1, v_k_2426_);
lean_ctor_set(v___x_2422_, 0, v___x_2437_);
v___x_2446_ = v___x_2422_;
goto v_reusejp_2445_;
}
else
{
lean_object* v_reuseFailAlloc_2447_; 
v_reuseFailAlloc_2447_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2447_, 0, v___x_2437_);
lean_ctor_set(v_reuseFailAlloc_2447_, 1, v_k_2426_);
lean_ctor_set(v_reuseFailAlloc_2447_, 2, v_v_2427_);
lean_ctor_set(v_reuseFailAlloc_2447_, 3, v___y_2439_);
lean_ctor_set(v_reuseFailAlloc_2447_, 4, v___x_2444_);
v___x_2446_ = v_reuseFailAlloc_2447_;
goto v_reusejp_2445_;
}
v_reusejp_2445_:
{
return v___x_2446_;
}
}
}
v___jp_2450_:
{
lean_object* v___x_2452_; lean_object* v___x_2454_; 
v___x_2452_ = lean_nat_add(v___x_2449_, v___y_2451_);
lean_dec(v___y_2451_);
lean_dec(v___x_2449_);
if (v_isShared_2403_ == 0)
{
lean_ctor_set(v___x_2402_, 4, v_l_2428_);
lean_ctor_set(v___x_2402_, 3, v_l_2411_);
lean_ctor_set(v___x_2402_, 2, v_v_2410_);
lean_ctor_set(v___x_2402_, 1, v_k_2409_);
lean_ctor_set(v___x_2402_, 0, v___x_2452_);
v___x_2454_ = v___x_2402_;
goto v_reusejp_2453_;
}
else
{
lean_object* v_reuseFailAlloc_2458_; 
v_reuseFailAlloc_2458_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2458_, 0, v___x_2452_);
lean_ctor_set(v_reuseFailAlloc_2458_, 1, v_k_2409_);
lean_ctor_set(v_reuseFailAlloc_2458_, 2, v_v_2410_);
lean_ctor_set(v_reuseFailAlloc_2458_, 3, v_l_2411_);
lean_ctor_set(v_reuseFailAlloc_2458_, 4, v_l_2428_);
v___x_2454_ = v_reuseFailAlloc_2458_;
goto v_reusejp_2453_;
}
v_reusejp_2453_:
{
lean_object* v___x_2455_; 
v___x_2455_ = lean_nat_add(v___x_2406_, v_size_2407_);
if (lean_obj_tag(v_r_2429_) == 0)
{
lean_object* v_size_2456_; 
v_size_2456_ = lean_ctor_get(v_r_2429_, 0);
lean_inc(v_size_2456_);
v___y_2439_ = v___x_2454_;
v___y_2440_ = v___x_2455_;
v___y_2441_ = v_size_2456_;
goto v___jp_2438_;
}
else
{
lean_object* v___x_2457_; 
v___x_2457_ = lean_unsigned_to_nat(0u);
v___y_2439_ = v___x_2454_;
v___y_2440_ = v___x_2455_;
v___y_2441_ = v___x_2457_;
goto v___jp_2438_;
}
}
}
}
}
else
{
lean_object* v___x_2467_; lean_object* v___x_2468_; lean_object* v___x_2469_; lean_object* v___x_2470_; lean_object* v___x_2472_; 
lean_del_object(v___x_2402_);
v___x_2467_ = lean_nat_add(v___x_2406_, v_size_2408_);
lean_dec(v_size_2408_);
v___x_2468_ = lean_nat_add(v___x_2467_, v_size_2407_);
lean_dec(v___x_2467_);
v___x_2469_ = lean_nat_add(v___x_2406_, v_size_2407_);
v___x_2470_ = lean_nat_add(v___x_2469_, v_size_2425_);
lean_dec(v___x_2469_);
lean_inc_ref(v_r_2400_);
if (v_isShared_2423_ == 0)
{
lean_ctor_set(v___x_2422_, 4, v_r_2400_);
lean_ctor_set(v___x_2422_, 3, v_r_2412_);
lean_ctor_set(v___x_2422_, 2, v_v_2398_);
lean_ctor_set(v___x_2422_, 1, v_k_2397_);
lean_ctor_set(v___x_2422_, 0, v___x_2470_);
v___x_2472_ = v___x_2422_;
goto v_reusejp_2471_;
}
else
{
lean_object* v_reuseFailAlloc_2485_; 
v_reuseFailAlloc_2485_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2485_, 0, v___x_2470_);
lean_ctor_set(v_reuseFailAlloc_2485_, 1, v_k_2397_);
lean_ctor_set(v_reuseFailAlloc_2485_, 2, v_v_2398_);
lean_ctor_set(v_reuseFailAlloc_2485_, 3, v_r_2412_);
lean_ctor_set(v_reuseFailAlloc_2485_, 4, v_r_2400_);
v___x_2472_ = v_reuseFailAlloc_2485_;
goto v_reusejp_2471_;
}
v_reusejp_2471_:
{
lean_object* v___x_2474_; uint8_t v_isShared_2475_; uint8_t v_isSharedCheck_2479_; 
v_isSharedCheck_2479_ = !lean_is_exclusive(v_r_2400_);
if (v_isSharedCheck_2479_ == 0)
{
lean_object* v_unused_2480_; lean_object* v_unused_2481_; lean_object* v_unused_2482_; lean_object* v_unused_2483_; lean_object* v_unused_2484_; 
v_unused_2480_ = lean_ctor_get(v_r_2400_, 4);
lean_dec(v_unused_2480_);
v_unused_2481_ = lean_ctor_get(v_r_2400_, 3);
lean_dec(v_unused_2481_);
v_unused_2482_ = lean_ctor_get(v_r_2400_, 2);
lean_dec(v_unused_2482_);
v_unused_2483_ = lean_ctor_get(v_r_2400_, 1);
lean_dec(v_unused_2483_);
v_unused_2484_ = lean_ctor_get(v_r_2400_, 0);
lean_dec(v_unused_2484_);
v___x_2474_ = v_r_2400_;
v_isShared_2475_ = v_isSharedCheck_2479_;
goto v_resetjp_2473_;
}
else
{
lean_dec(v_r_2400_);
v___x_2474_ = lean_box(0);
v_isShared_2475_ = v_isSharedCheck_2479_;
goto v_resetjp_2473_;
}
v_resetjp_2473_:
{
lean_object* v___x_2477_; 
if (v_isShared_2475_ == 0)
{
lean_ctor_set(v___x_2474_, 4, v___x_2472_);
lean_ctor_set(v___x_2474_, 3, v_l_2411_);
lean_ctor_set(v___x_2474_, 2, v_v_2410_);
lean_ctor_set(v___x_2474_, 1, v_k_2409_);
lean_ctor_set(v___x_2474_, 0, v___x_2468_);
v___x_2477_ = v___x_2474_;
goto v_reusejp_2476_;
}
else
{
lean_object* v_reuseFailAlloc_2478_; 
v_reuseFailAlloc_2478_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2478_, 0, v___x_2468_);
lean_ctor_set(v_reuseFailAlloc_2478_, 1, v_k_2409_);
lean_ctor_set(v_reuseFailAlloc_2478_, 2, v_v_2410_);
lean_ctor_set(v_reuseFailAlloc_2478_, 3, v_l_2411_);
lean_ctor_set(v_reuseFailAlloc_2478_, 4, v___x_2472_);
v___x_2477_ = v_reuseFailAlloc_2478_;
goto v_reusejp_2476_;
}
v_reusejp_2476_:
{
return v___x_2477_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_2492_; 
v_l_2492_ = lean_ctor_get(v_impl_2405_, 3);
if (lean_obj_tag(v_l_2492_) == 0)
{
lean_object* v_r_2493_; lean_object* v_k_2494_; lean_object* v_v_2495_; lean_object* v___x_2497_; uint8_t v_isShared_2498_; uint8_t v_isSharedCheck_2506_; 
lean_inc_ref(v_l_2492_);
v_r_2493_ = lean_ctor_get(v_impl_2405_, 4);
v_k_2494_ = lean_ctor_get(v_impl_2405_, 1);
v_v_2495_ = lean_ctor_get(v_impl_2405_, 2);
v_isSharedCheck_2506_ = !lean_is_exclusive(v_impl_2405_);
if (v_isSharedCheck_2506_ == 0)
{
lean_object* v_unused_2507_; lean_object* v_unused_2508_; 
v_unused_2507_ = lean_ctor_get(v_impl_2405_, 3);
lean_dec(v_unused_2507_);
v_unused_2508_ = lean_ctor_get(v_impl_2405_, 0);
lean_dec(v_unused_2508_);
v___x_2497_ = v_impl_2405_;
v_isShared_2498_ = v_isSharedCheck_2506_;
goto v_resetjp_2496_;
}
else
{
lean_inc(v_r_2493_);
lean_inc(v_v_2495_);
lean_inc(v_k_2494_);
lean_dec(v_impl_2405_);
v___x_2497_ = lean_box(0);
v_isShared_2498_ = v_isSharedCheck_2506_;
goto v_resetjp_2496_;
}
v_resetjp_2496_:
{
lean_object* v___x_2499_; lean_object* v___x_2501_; 
v___x_2499_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_2493_);
if (v_isShared_2498_ == 0)
{
lean_ctor_set(v___x_2497_, 3, v_r_2493_);
lean_ctor_set(v___x_2497_, 2, v_v_2398_);
lean_ctor_set(v___x_2497_, 1, v_k_2397_);
lean_ctor_set(v___x_2497_, 0, v___x_2406_);
v___x_2501_ = v___x_2497_;
goto v_reusejp_2500_;
}
else
{
lean_object* v_reuseFailAlloc_2505_; 
v_reuseFailAlloc_2505_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2505_, 0, v___x_2406_);
lean_ctor_set(v_reuseFailAlloc_2505_, 1, v_k_2397_);
lean_ctor_set(v_reuseFailAlloc_2505_, 2, v_v_2398_);
lean_ctor_set(v_reuseFailAlloc_2505_, 3, v_r_2493_);
lean_ctor_set(v_reuseFailAlloc_2505_, 4, v_r_2493_);
v___x_2501_ = v_reuseFailAlloc_2505_;
goto v_reusejp_2500_;
}
v_reusejp_2500_:
{
lean_object* v___x_2503_; 
if (v_isShared_2403_ == 0)
{
lean_ctor_set(v___x_2402_, 4, v___x_2501_);
lean_ctor_set(v___x_2402_, 3, v_l_2492_);
lean_ctor_set(v___x_2402_, 2, v_v_2495_);
lean_ctor_set(v___x_2402_, 1, v_k_2494_);
lean_ctor_set(v___x_2402_, 0, v___x_2499_);
v___x_2503_ = v___x_2402_;
goto v_reusejp_2502_;
}
else
{
lean_object* v_reuseFailAlloc_2504_; 
v_reuseFailAlloc_2504_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2504_, 0, v___x_2499_);
lean_ctor_set(v_reuseFailAlloc_2504_, 1, v_k_2494_);
lean_ctor_set(v_reuseFailAlloc_2504_, 2, v_v_2495_);
lean_ctor_set(v_reuseFailAlloc_2504_, 3, v_l_2492_);
lean_ctor_set(v_reuseFailAlloc_2504_, 4, v___x_2501_);
v___x_2503_ = v_reuseFailAlloc_2504_;
goto v_reusejp_2502_;
}
v_reusejp_2502_:
{
return v___x_2503_;
}
}
}
}
else
{
lean_object* v_r_2509_; 
v_r_2509_ = lean_ctor_get(v_impl_2405_, 4);
lean_inc(v_r_2509_);
if (lean_obj_tag(v_r_2509_) == 0)
{
lean_object* v_k_2510_; lean_object* v_v_2511_; lean_object* v___x_2513_; uint8_t v_isShared_2514_; uint8_t v_isSharedCheck_2534_; 
lean_inc(v_l_2492_);
v_k_2510_ = lean_ctor_get(v_impl_2405_, 1);
v_v_2511_ = lean_ctor_get(v_impl_2405_, 2);
v_isSharedCheck_2534_ = !lean_is_exclusive(v_impl_2405_);
if (v_isSharedCheck_2534_ == 0)
{
lean_object* v_unused_2535_; lean_object* v_unused_2536_; lean_object* v_unused_2537_; 
v_unused_2535_ = lean_ctor_get(v_impl_2405_, 4);
lean_dec(v_unused_2535_);
v_unused_2536_ = lean_ctor_get(v_impl_2405_, 3);
lean_dec(v_unused_2536_);
v_unused_2537_ = lean_ctor_get(v_impl_2405_, 0);
lean_dec(v_unused_2537_);
v___x_2513_ = v_impl_2405_;
v_isShared_2514_ = v_isSharedCheck_2534_;
goto v_resetjp_2512_;
}
else
{
lean_inc(v_v_2511_);
lean_inc(v_k_2510_);
lean_dec(v_impl_2405_);
v___x_2513_ = lean_box(0);
v_isShared_2514_ = v_isSharedCheck_2534_;
goto v_resetjp_2512_;
}
v_resetjp_2512_:
{
lean_object* v_k_2515_; lean_object* v_v_2516_; lean_object* v___x_2518_; uint8_t v_isShared_2519_; uint8_t v_isSharedCheck_2530_; 
v_k_2515_ = lean_ctor_get(v_r_2509_, 1);
v_v_2516_ = lean_ctor_get(v_r_2509_, 2);
v_isSharedCheck_2530_ = !lean_is_exclusive(v_r_2509_);
if (v_isSharedCheck_2530_ == 0)
{
lean_object* v_unused_2531_; lean_object* v_unused_2532_; lean_object* v_unused_2533_; 
v_unused_2531_ = lean_ctor_get(v_r_2509_, 4);
lean_dec(v_unused_2531_);
v_unused_2532_ = lean_ctor_get(v_r_2509_, 3);
lean_dec(v_unused_2532_);
v_unused_2533_ = lean_ctor_get(v_r_2509_, 0);
lean_dec(v_unused_2533_);
v___x_2518_ = v_r_2509_;
v_isShared_2519_ = v_isSharedCheck_2530_;
goto v_resetjp_2517_;
}
else
{
lean_inc(v_v_2516_);
lean_inc(v_k_2515_);
lean_dec(v_r_2509_);
v___x_2518_ = lean_box(0);
v_isShared_2519_ = v_isSharedCheck_2530_;
goto v_resetjp_2517_;
}
v_resetjp_2517_:
{
lean_object* v___x_2520_; lean_object* v___x_2522_; 
v___x_2520_ = lean_unsigned_to_nat(3u);
if (v_isShared_2519_ == 0)
{
lean_ctor_set(v___x_2518_, 4, v_l_2492_);
lean_ctor_set(v___x_2518_, 3, v_l_2492_);
lean_ctor_set(v___x_2518_, 2, v_v_2511_);
lean_ctor_set(v___x_2518_, 1, v_k_2510_);
lean_ctor_set(v___x_2518_, 0, v___x_2406_);
v___x_2522_ = v___x_2518_;
goto v_reusejp_2521_;
}
else
{
lean_object* v_reuseFailAlloc_2529_; 
v_reuseFailAlloc_2529_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2529_, 0, v___x_2406_);
lean_ctor_set(v_reuseFailAlloc_2529_, 1, v_k_2510_);
lean_ctor_set(v_reuseFailAlloc_2529_, 2, v_v_2511_);
lean_ctor_set(v_reuseFailAlloc_2529_, 3, v_l_2492_);
lean_ctor_set(v_reuseFailAlloc_2529_, 4, v_l_2492_);
v___x_2522_ = v_reuseFailAlloc_2529_;
goto v_reusejp_2521_;
}
v_reusejp_2521_:
{
lean_object* v___x_2524_; 
if (v_isShared_2514_ == 0)
{
lean_ctor_set(v___x_2513_, 4, v_l_2492_);
lean_ctor_set(v___x_2513_, 2, v_v_2398_);
lean_ctor_set(v___x_2513_, 1, v_k_2397_);
lean_ctor_set(v___x_2513_, 0, v___x_2406_);
v___x_2524_ = v___x_2513_;
goto v_reusejp_2523_;
}
else
{
lean_object* v_reuseFailAlloc_2528_; 
v_reuseFailAlloc_2528_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2528_, 0, v___x_2406_);
lean_ctor_set(v_reuseFailAlloc_2528_, 1, v_k_2397_);
lean_ctor_set(v_reuseFailAlloc_2528_, 2, v_v_2398_);
lean_ctor_set(v_reuseFailAlloc_2528_, 3, v_l_2492_);
lean_ctor_set(v_reuseFailAlloc_2528_, 4, v_l_2492_);
v___x_2524_ = v_reuseFailAlloc_2528_;
goto v_reusejp_2523_;
}
v_reusejp_2523_:
{
lean_object* v___x_2526_; 
if (v_isShared_2403_ == 0)
{
lean_ctor_set(v___x_2402_, 4, v___x_2524_);
lean_ctor_set(v___x_2402_, 3, v___x_2522_);
lean_ctor_set(v___x_2402_, 2, v_v_2516_);
lean_ctor_set(v___x_2402_, 1, v_k_2515_);
lean_ctor_set(v___x_2402_, 0, v___x_2520_);
v___x_2526_ = v___x_2402_;
goto v_reusejp_2525_;
}
else
{
lean_object* v_reuseFailAlloc_2527_; 
v_reuseFailAlloc_2527_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2527_, 0, v___x_2520_);
lean_ctor_set(v_reuseFailAlloc_2527_, 1, v_k_2515_);
lean_ctor_set(v_reuseFailAlloc_2527_, 2, v_v_2516_);
lean_ctor_set(v_reuseFailAlloc_2527_, 3, v___x_2522_);
lean_ctor_set(v_reuseFailAlloc_2527_, 4, v___x_2524_);
v___x_2526_ = v_reuseFailAlloc_2527_;
goto v_reusejp_2525_;
}
v_reusejp_2525_:
{
return v___x_2526_;
}
}
}
}
}
}
else
{
lean_object* v___x_2538_; lean_object* v___x_2540_; 
v___x_2538_ = lean_unsigned_to_nat(2u);
if (v_isShared_2403_ == 0)
{
lean_ctor_set(v___x_2402_, 4, v_r_2509_);
lean_ctor_set(v___x_2402_, 3, v_impl_2405_);
lean_ctor_set(v___x_2402_, 0, v___x_2538_);
v___x_2540_ = v___x_2402_;
goto v_reusejp_2539_;
}
else
{
lean_object* v_reuseFailAlloc_2541_; 
v_reuseFailAlloc_2541_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2541_, 0, v___x_2538_);
lean_ctor_set(v_reuseFailAlloc_2541_, 1, v_k_2397_);
lean_ctor_set(v_reuseFailAlloc_2541_, 2, v_v_2398_);
lean_ctor_set(v_reuseFailAlloc_2541_, 3, v_impl_2405_);
lean_ctor_set(v_reuseFailAlloc_2541_, 4, v_r_2509_);
v___x_2540_ = v_reuseFailAlloc_2541_;
goto v_reusejp_2539_;
}
v_reusejp_2539_:
{
return v___x_2540_;
}
}
}
}
}
case 1:
{
lean_object* v___x_2543_; 
lean_dec(v_v_2398_);
lean_dec(v_k_2397_);
if (v_isShared_2403_ == 0)
{
lean_ctor_set(v___x_2402_, 2, v_v_2394_);
lean_ctor_set(v___x_2402_, 1, v_k_2393_);
v___x_2543_ = v___x_2402_;
goto v_reusejp_2542_;
}
else
{
lean_object* v_reuseFailAlloc_2544_; 
v_reuseFailAlloc_2544_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2544_, 0, v_size_2396_);
lean_ctor_set(v_reuseFailAlloc_2544_, 1, v_k_2393_);
lean_ctor_set(v_reuseFailAlloc_2544_, 2, v_v_2394_);
lean_ctor_set(v_reuseFailAlloc_2544_, 3, v_l_2399_);
lean_ctor_set(v_reuseFailAlloc_2544_, 4, v_r_2400_);
v___x_2543_ = v_reuseFailAlloc_2544_;
goto v_reusejp_2542_;
}
v_reusejp_2542_:
{
return v___x_2543_;
}
}
default: 
{
lean_object* v_impl_2545_; lean_object* v___x_2546_; 
lean_dec(v_size_2396_);
v_impl_2545_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__0___redArg(v_k_2393_, v_v_2394_, v_r_2400_);
v___x_2546_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_l_2399_) == 0)
{
lean_object* v_size_2547_; lean_object* v_size_2548_; lean_object* v_k_2549_; lean_object* v_v_2550_; lean_object* v_l_2551_; lean_object* v_r_2552_; lean_object* v___x_2553_; lean_object* v___x_2554_; uint8_t v___x_2555_; 
v_size_2547_ = lean_ctor_get(v_l_2399_, 0);
v_size_2548_ = lean_ctor_get(v_impl_2545_, 0);
v_k_2549_ = lean_ctor_get(v_impl_2545_, 1);
v_v_2550_ = lean_ctor_get(v_impl_2545_, 2);
v_l_2551_ = lean_ctor_get(v_impl_2545_, 3);
lean_inc(v_l_2551_);
v_r_2552_ = lean_ctor_get(v_impl_2545_, 4);
v___x_2553_ = lean_unsigned_to_nat(3u);
v___x_2554_ = lean_nat_mul(v___x_2553_, v_size_2547_);
v___x_2555_ = lean_nat_dec_lt(v___x_2554_, v_size_2548_);
lean_dec(v___x_2554_);
if (v___x_2555_ == 0)
{
lean_object* v___x_2556_; lean_object* v___x_2557_; lean_object* v___x_2559_; 
lean_dec(v_l_2551_);
v___x_2556_ = lean_nat_add(v___x_2546_, v_size_2547_);
v___x_2557_ = lean_nat_add(v___x_2556_, v_size_2548_);
lean_dec(v___x_2556_);
if (v_isShared_2403_ == 0)
{
lean_ctor_set(v___x_2402_, 4, v_impl_2545_);
lean_ctor_set(v___x_2402_, 0, v___x_2557_);
v___x_2559_ = v___x_2402_;
goto v_reusejp_2558_;
}
else
{
lean_object* v_reuseFailAlloc_2560_; 
v_reuseFailAlloc_2560_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2560_, 0, v___x_2557_);
lean_ctor_set(v_reuseFailAlloc_2560_, 1, v_k_2397_);
lean_ctor_set(v_reuseFailAlloc_2560_, 2, v_v_2398_);
lean_ctor_set(v_reuseFailAlloc_2560_, 3, v_l_2399_);
lean_ctor_set(v_reuseFailAlloc_2560_, 4, v_impl_2545_);
v___x_2559_ = v_reuseFailAlloc_2560_;
goto v_reusejp_2558_;
}
v_reusejp_2558_:
{
return v___x_2559_;
}
}
else
{
lean_object* v___x_2562_; uint8_t v_isShared_2563_; uint8_t v_isSharedCheck_2624_; 
lean_inc(v_r_2552_);
lean_inc(v_v_2550_);
lean_inc(v_k_2549_);
lean_inc(v_size_2548_);
v_isSharedCheck_2624_ = !lean_is_exclusive(v_impl_2545_);
if (v_isSharedCheck_2624_ == 0)
{
lean_object* v_unused_2625_; lean_object* v_unused_2626_; lean_object* v_unused_2627_; lean_object* v_unused_2628_; lean_object* v_unused_2629_; 
v_unused_2625_ = lean_ctor_get(v_impl_2545_, 4);
lean_dec(v_unused_2625_);
v_unused_2626_ = lean_ctor_get(v_impl_2545_, 3);
lean_dec(v_unused_2626_);
v_unused_2627_ = lean_ctor_get(v_impl_2545_, 2);
lean_dec(v_unused_2627_);
v_unused_2628_ = lean_ctor_get(v_impl_2545_, 1);
lean_dec(v_unused_2628_);
v_unused_2629_ = lean_ctor_get(v_impl_2545_, 0);
lean_dec(v_unused_2629_);
v___x_2562_ = v_impl_2545_;
v_isShared_2563_ = v_isSharedCheck_2624_;
goto v_resetjp_2561_;
}
else
{
lean_dec(v_impl_2545_);
v___x_2562_ = lean_box(0);
v_isShared_2563_ = v_isSharedCheck_2624_;
goto v_resetjp_2561_;
}
v_resetjp_2561_:
{
lean_object* v_size_2564_; lean_object* v_k_2565_; lean_object* v_v_2566_; lean_object* v_l_2567_; lean_object* v_r_2568_; lean_object* v_size_2569_; lean_object* v___x_2570_; lean_object* v___x_2571_; uint8_t v___x_2572_; 
v_size_2564_ = lean_ctor_get(v_l_2551_, 0);
v_k_2565_ = lean_ctor_get(v_l_2551_, 1);
v_v_2566_ = lean_ctor_get(v_l_2551_, 2);
v_l_2567_ = lean_ctor_get(v_l_2551_, 3);
v_r_2568_ = lean_ctor_get(v_l_2551_, 4);
v_size_2569_ = lean_ctor_get(v_r_2552_, 0);
v___x_2570_ = lean_unsigned_to_nat(2u);
v___x_2571_ = lean_nat_mul(v___x_2570_, v_size_2569_);
v___x_2572_ = lean_nat_dec_lt(v_size_2564_, v___x_2571_);
lean_dec(v___x_2571_);
if (v___x_2572_ == 0)
{
lean_object* v___x_2574_; uint8_t v_isShared_2575_; uint8_t v_isSharedCheck_2600_; 
lean_inc(v_r_2568_);
lean_inc(v_l_2567_);
lean_inc(v_v_2566_);
lean_inc(v_k_2565_);
v_isSharedCheck_2600_ = !lean_is_exclusive(v_l_2551_);
if (v_isSharedCheck_2600_ == 0)
{
lean_object* v_unused_2601_; lean_object* v_unused_2602_; lean_object* v_unused_2603_; lean_object* v_unused_2604_; lean_object* v_unused_2605_; 
v_unused_2601_ = lean_ctor_get(v_l_2551_, 4);
lean_dec(v_unused_2601_);
v_unused_2602_ = lean_ctor_get(v_l_2551_, 3);
lean_dec(v_unused_2602_);
v_unused_2603_ = lean_ctor_get(v_l_2551_, 2);
lean_dec(v_unused_2603_);
v_unused_2604_ = lean_ctor_get(v_l_2551_, 1);
lean_dec(v_unused_2604_);
v_unused_2605_ = lean_ctor_get(v_l_2551_, 0);
lean_dec(v_unused_2605_);
v___x_2574_ = v_l_2551_;
v_isShared_2575_ = v_isSharedCheck_2600_;
goto v_resetjp_2573_;
}
else
{
lean_dec(v_l_2551_);
v___x_2574_ = lean_box(0);
v_isShared_2575_ = v_isSharedCheck_2600_;
goto v_resetjp_2573_;
}
v_resetjp_2573_:
{
lean_object* v___x_2576_; lean_object* v___x_2577_; lean_object* v___y_2579_; lean_object* v___y_2580_; lean_object* v___y_2581_; lean_object* v___y_2590_; 
v___x_2576_ = lean_nat_add(v___x_2546_, v_size_2547_);
v___x_2577_ = lean_nat_add(v___x_2576_, v_size_2548_);
lean_dec(v_size_2548_);
if (lean_obj_tag(v_l_2567_) == 0)
{
lean_object* v_size_2598_; 
v_size_2598_ = lean_ctor_get(v_l_2567_, 0);
lean_inc(v_size_2598_);
v___y_2590_ = v_size_2598_;
goto v___jp_2589_;
}
else
{
lean_object* v___x_2599_; 
v___x_2599_ = lean_unsigned_to_nat(0u);
v___y_2590_ = v___x_2599_;
goto v___jp_2589_;
}
v___jp_2578_:
{
lean_object* v___x_2582_; lean_object* v___x_2584_; 
v___x_2582_ = lean_nat_add(v___y_2580_, v___y_2581_);
lean_dec(v___y_2581_);
lean_dec(v___y_2580_);
if (v_isShared_2575_ == 0)
{
lean_ctor_set(v___x_2574_, 4, v_r_2552_);
lean_ctor_set(v___x_2574_, 3, v_r_2568_);
lean_ctor_set(v___x_2574_, 2, v_v_2550_);
lean_ctor_set(v___x_2574_, 1, v_k_2549_);
lean_ctor_set(v___x_2574_, 0, v___x_2582_);
v___x_2584_ = v___x_2574_;
goto v_reusejp_2583_;
}
else
{
lean_object* v_reuseFailAlloc_2588_; 
v_reuseFailAlloc_2588_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2588_, 0, v___x_2582_);
lean_ctor_set(v_reuseFailAlloc_2588_, 1, v_k_2549_);
lean_ctor_set(v_reuseFailAlloc_2588_, 2, v_v_2550_);
lean_ctor_set(v_reuseFailAlloc_2588_, 3, v_r_2568_);
lean_ctor_set(v_reuseFailAlloc_2588_, 4, v_r_2552_);
v___x_2584_ = v_reuseFailAlloc_2588_;
goto v_reusejp_2583_;
}
v_reusejp_2583_:
{
lean_object* v___x_2586_; 
if (v_isShared_2563_ == 0)
{
lean_ctor_set(v___x_2562_, 4, v___x_2584_);
lean_ctor_set(v___x_2562_, 3, v___y_2579_);
lean_ctor_set(v___x_2562_, 2, v_v_2566_);
lean_ctor_set(v___x_2562_, 1, v_k_2565_);
lean_ctor_set(v___x_2562_, 0, v___x_2577_);
v___x_2586_ = v___x_2562_;
goto v_reusejp_2585_;
}
else
{
lean_object* v_reuseFailAlloc_2587_; 
v_reuseFailAlloc_2587_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2587_, 0, v___x_2577_);
lean_ctor_set(v_reuseFailAlloc_2587_, 1, v_k_2565_);
lean_ctor_set(v_reuseFailAlloc_2587_, 2, v_v_2566_);
lean_ctor_set(v_reuseFailAlloc_2587_, 3, v___y_2579_);
lean_ctor_set(v_reuseFailAlloc_2587_, 4, v___x_2584_);
v___x_2586_ = v_reuseFailAlloc_2587_;
goto v_reusejp_2585_;
}
v_reusejp_2585_:
{
return v___x_2586_;
}
}
}
v___jp_2589_:
{
lean_object* v___x_2591_; lean_object* v___x_2593_; 
v___x_2591_ = lean_nat_add(v___x_2576_, v___y_2590_);
lean_dec(v___y_2590_);
lean_dec(v___x_2576_);
if (v_isShared_2403_ == 0)
{
lean_ctor_set(v___x_2402_, 4, v_l_2567_);
lean_ctor_set(v___x_2402_, 0, v___x_2591_);
v___x_2593_ = v___x_2402_;
goto v_reusejp_2592_;
}
else
{
lean_object* v_reuseFailAlloc_2597_; 
v_reuseFailAlloc_2597_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2597_, 0, v___x_2591_);
lean_ctor_set(v_reuseFailAlloc_2597_, 1, v_k_2397_);
lean_ctor_set(v_reuseFailAlloc_2597_, 2, v_v_2398_);
lean_ctor_set(v_reuseFailAlloc_2597_, 3, v_l_2399_);
lean_ctor_set(v_reuseFailAlloc_2597_, 4, v_l_2567_);
v___x_2593_ = v_reuseFailAlloc_2597_;
goto v_reusejp_2592_;
}
v_reusejp_2592_:
{
lean_object* v___x_2594_; 
v___x_2594_ = lean_nat_add(v___x_2546_, v_size_2569_);
if (lean_obj_tag(v_r_2568_) == 0)
{
lean_object* v_size_2595_; 
v_size_2595_ = lean_ctor_get(v_r_2568_, 0);
lean_inc(v_size_2595_);
v___y_2579_ = v___x_2593_;
v___y_2580_ = v___x_2594_;
v___y_2581_ = v_size_2595_;
goto v___jp_2578_;
}
else
{
lean_object* v___x_2596_; 
v___x_2596_ = lean_unsigned_to_nat(0u);
v___y_2579_ = v___x_2593_;
v___y_2580_ = v___x_2594_;
v___y_2581_ = v___x_2596_;
goto v___jp_2578_;
}
}
}
}
}
else
{
lean_object* v___x_2606_; lean_object* v___x_2607_; lean_object* v___x_2608_; lean_object* v___x_2610_; 
lean_del_object(v___x_2402_);
v___x_2606_ = lean_nat_add(v___x_2546_, v_size_2547_);
v___x_2607_ = lean_nat_add(v___x_2606_, v_size_2548_);
lean_dec(v_size_2548_);
v___x_2608_ = lean_nat_add(v___x_2606_, v_size_2564_);
lean_dec(v___x_2606_);
lean_inc_ref(v_l_2399_);
if (v_isShared_2563_ == 0)
{
lean_ctor_set(v___x_2562_, 4, v_l_2551_);
lean_ctor_set(v___x_2562_, 3, v_l_2399_);
lean_ctor_set(v___x_2562_, 2, v_v_2398_);
lean_ctor_set(v___x_2562_, 1, v_k_2397_);
lean_ctor_set(v___x_2562_, 0, v___x_2608_);
v___x_2610_ = v___x_2562_;
goto v_reusejp_2609_;
}
else
{
lean_object* v_reuseFailAlloc_2623_; 
v_reuseFailAlloc_2623_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2623_, 0, v___x_2608_);
lean_ctor_set(v_reuseFailAlloc_2623_, 1, v_k_2397_);
lean_ctor_set(v_reuseFailAlloc_2623_, 2, v_v_2398_);
lean_ctor_set(v_reuseFailAlloc_2623_, 3, v_l_2399_);
lean_ctor_set(v_reuseFailAlloc_2623_, 4, v_l_2551_);
v___x_2610_ = v_reuseFailAlloc_2623_;
goto v_reusejp_2609_;
}
v_reusejp_2609_:
{
lean_object* v___x_2612_; uint8_t v_isShared_2613_; uint8_t v_isSharedCheck_2617_; 
v_isSharedCheck_2617_ = !lean_is_exclusive(v_l_2399_);
if (v_isSharedCheck_2617_ == 0)
{
lean_object* v_unused_2618_; lean_object* v_unused_2619_; lean_object* v_unused_2620_; lean_object* v_unused_2621_; lean_object* v_unused_2622_; 
v_unused_2618_ = lean_ctor_get(v_l_2399_, 4);
lean_dec(v_unused_2618_);
v_unused_2619_ = lean_ctor_get(v_l_2399_, 3);
lean_dec(v_unused_2619_);
v_unused_2620_ = lean_ctor_get(v_l_2399_, 2);
lean_dec(v_unused_2620_);
v_unused_2621_ = lean_ctor_get(v_l_2399_, 1);
lean_dec(v_unused_2621_);
v_unused_2622_ = lean_ctor_get(v_l_2399_, 0);
lean_dec(v_unused_2622_);
v___x_2612_ = v_l_2399_;
v_isShared_2613_ = v_isSharedCheck_2617_;
goto v_resetjp_2611_;
}
else
{
lean_dec(v_l_2399_);
v___x_2612_ = lean_box(0);
v_isShared_2613_ = v_isSharedCheck_2617_;
goto v_resetjp_2611_;
}
v_resetjp_2611_:
{
lean_object* v___x_2615_; 
if (v_isShared_2613_ == 0)
{
lean_ctor_set(v___x_2612_, 4, v_r_2552_);
lean_ctor_set(v___x_2612_, 3, v___x_2610_);
lean_ctor_set(v___x_2612_, 2, v_v_2550_);
lean_ctor_set(v___x_2612_, 1, v_k_2549_);
lean_ctor_set(v___x_2612_, 0, v___x_2607_);
v___x_2615_ = v___x_2612_;
goto v_reusejp_2614_;
}
else
{
lean_object* v_reuseFailAlloc_2616_; 
v_reuseFailAlloc_2616_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2616_, 0, v___x_2607_);
lean_ctor_set(v_reuseFailAlloc_2616_, 1, v_k_2549_);
lean_ctor_set(v_reuseFailAlloc_2616_, 2, v_v_2550_);
lean_ctor_set(v_reuseFailAlloc_2616_, 3, v___x_2610_);
lean_ctor_set(v_reuseFailAlloc_2616_, 4, v_r_2552_);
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
}
}
}
else
{
lean_object* v_l_2630_; 
v_l_2630_ = lean_ctor_get(v_impl_2545_, 3);
lean_inc(v_l_2630_);
if (lean_obj_tag(v_l_2630_) == 0)
{
lean_object* v_r_2631_; lean_object* v_k_2632_; lean_object* v_v_2633_; lean_object* v___x_2635_; uint8_t v_isShared_2636_; uint8_t v_isSharedCheck_2656_; 
v_r_2631_ = lean_ctor_get(v_impl_2545_, 4);
v_k_2632_ = lean_ctor_get(v_impl_2545_, 1);
v_v_2633_ = lean_ctor_get(v_impl_2545_, 2);
v_isSharedCheck_2656_ = !lean_is_exclusive(v_impl_2545_);
if (v_isSharedCheck_2656_ == 0)
{
lean_object* v_unused_2657_; lean_object* v_unused_2658_; 
v_unused_2657_ = lean_ctor_get(v_impl_2545_, 3);
lean_dec(v_unused_2657_);
v_unused_2658_ = lean_ctor_get(v_impl_2545_, 0);
lean_dec(v_unused_2658_);
v___x_2635_ = v_impl_2545_;
v_isShared_2636_ = v_isSharedCheck_2656_;
goto v_resetjp_2634_;
}
else
{
lean_inc(v_r_2631_);
lean_inc(v_v_2633_);
lean_inc(v_k_2632_);
lean_dec(v_impl_2545_);
v___x_2635_ = lean_box(0);
v_isShared_2636_ = v_isSharedCheck_2656_;
goto v_resetjp_2634_;
}
v_resetjp_2634_:
{
lean_object* v_k_2637_; lean_object* v_v_2638_; lean_object* v___x_2640_; uint8_t v_isShared_2641_; uint8_t v_isSharedCheck_2652_; 
v_k_2637_ = lean_ctor_get(v_l_2630_, 1);
v_v_2638_ = lean_ctor_get(v_l_2630_, 2);
v_isSharedCheck_2652_ = !lean_is_exclusive(v_l_2630_);
if (v_isSharedCheck_2652_ == 0)
{
lean_object* v_unused_2653_; lean_object* v_unused_2654_; lean_object* v_unused_2655_; 
v_unused_2653_ = lean_ctor_get(v_l_2630_, 4);
lean_dec(v_unused_2653_);
v_unused_2654_ = lean_ctor_get(v_l_2630_, 3);
lean_dec(v_unused_2654_);
v_unused_2655_ = lean_ctor_get(v_l_2630_, 0);
lean_dec(v_unused_2655_);
v___x_2640_ = v_l_2630_;
v_isShared_2641_ = v_isSharedCheck_2652_;
goto v_resetjp_2639_;
}
else
{
lean_inc(v_v_2638_);
lean_inc(v_k_2637_);
lean_dec(v_l_2630_);
v___x_2640_ = lean_box(0);
v_isShared_2641_ = v_isSharedCheck_2652_;
goto v_resetjp_2639_;
}
v_resetjp_2639_:
{
lean_object* v___x_2642_; lean_object* v___x_2644_; 
v___x_2642_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_2631_, 2);
if (v_isShared_2641_ == 0)
{
lean_ctor_set(v___x_2640_, 4, v_r_2631_);
lean_ctor_set(v___x_2640_, 3, v_r_2631_);
lean_ctor_set(v___x_2640_, 2, v_v_2398_);
lean_ctor_set(v___x_2640_, 1, v_k_2397_);
lean_ctor_set(v___x_2640_, 0, v___x_2546_);
v___x_2644_ = v___x_2640_;
goto v_reusejp_2643_;
}
else
{
lean_object* v_reuseFailAlloc_2651_; 
v_reuseFailAlloc_2651_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2651_, 0, v___x_2546_);
lean_ctor_set(v_reuseFailAlloc_2651_, 1, v_k_2397_);
lean_ctor_set(v_reuseFailAlloc_2651_, 2, v_v_2398_);
lean_ctor_set(v_reuseFailAlloc_2651_, 3, v_r_2631_);
lean_ctor_set(v_reuseFailAlloc_2651_, 4, v_r_2631_);
v___x_2644_ = v_reuseFailAlloc_2651_;
goto v_reusejp_2643_;
}
v_reusejp_2643_:
{
lean_object* v___x_2646_; 
lean_inc(v_r_2631_);
if (v_isShared_2636_ == 0)
{
lean_ctor_set(v___x_2635_, 3, v_r_2631_);
lean_ctor_set(v___x_2635_, 0, v___x_2546_);
v___x_2646_ = v___x_2635_;
goto v_reusejp_2645_;
}
else
{
lean_object* v_reuseFailAlloc_2650_; 
v_reuseFailAlloc_2650_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2650_, 0, v___x_2546_);
lean_ctor_set(v_reuseFailAlloc_2650_, 1, v_k_2632_);
lean_ctor_set(v_reuseFailAlloc_2650_, 2, v_v_2633_);
lean_ctor_set(v_reuseFailAlloc_2650_, 3, v_r_2631_);
lean_ctor_set(v_reuseFailAlloc_2650_, 4, v_r_2631_);
v___x_2646_ = v_reuseFailAlloc_2650_;
goto v_reusejp_2645_;
}
v_reusejp_2645_:
{
lean_object* v___x_2648_; 
if (v_isShared_2403_ == 0)
{
lean_ctor_set(v___x_2402_, 4, v___x_2646_);
lean_ctor_set(v___x_2402_, 3, v___x_2644_);
lean_ctor_set(v___x_2402_, 2, v_v_2638_);
lean_ctor_set(v___x_2402_, 1, v_k_2637_);
lean_ctor_set(v___x_2402_, 0, v___x_2642_);
v___x_2648_ = v___x_2402_;
goto v_reusejp_2647_;
}
else
{
lean_object* v_reuseFailAlloc_2649_; 
v_reuseFailAlloc_2649_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2649_, 0, v___x_2642_);
lean_ctor_set(v_reuseFailAlloc_2649_, 1, v_k_2637_);
lean_ctor_set(v_reuseFailAlloc_2649_, 2, v_v_2638_);
lean_ctor_set(v_reuseFailAlloc_2649_, 3, v___x_2644_);
lean_ctor_set(v_reuseFailAlloc_2649_, 4, v___x_2646_);
v___x_2648_ = v_reuseFailAlloc_2649_;
goto v_reusejp_2647_;
}
v_reusejp_2647_:
{
return v___x_2648_;
}
}
}
}
}
}
else
{
lean_object* v_r_2659_; 
v_r_2659_ = lean_ctor_get(v_impl_2545_, 4);
lean_inc(v_r_2659_);
if (lean_obj_tag(v_r_2659_) == 0)
{
lean_object* v_k_2660_; lean_object* v_v_2661_; lean_object* v___x_2663_; uint8_t v_isShared_2664_; uint8_t v_isSharedCheck_2672_; 
v_k_2660_ = lean_ctor_get(v_impl_2545_, 1);
v_v_2661_ = lean_ctor_get(v_impl_2545_, 2);
v_isSharedCheck_2672_ = !lean_is_exclusive(v_impl_2545_);
if (v_isSharedCheck_2672_ == 0)
{
lean_object* v_unused_2673_; lean_object* v_unused_2674_; lean_object* v_unused_2675_; 
v_unused_2673_ = lean_ctor_get(v_impl_2545_, 4);
lean_dec(v_unused_2673_);
v_unused_2674_ = lean_ctor_get(v_impl_2545_, 3);
lean_dec(v_unused_2674_);
v_unused_2675_ = lean_ctor_get(v_impl_2545_, 0);
lean_dec(v_unused_2675_);
v___x_2663_ = v_impl_2545_;
v_isShared_2664_ = v_isSharedCheck_2672_;
goto v_resetjp_2662_;
}
else
{
lean_inc(v_v_2661_);
lean_inc(v_k_2660_);
lean_dec(v_impl_2545_);
v___x_2663_ = lean_box(0);
v_isShared_2664_ = v_isSharedCheck_2672_;
goto v_resetjp_2662_;
}
v_resetjp_2662_:
{
lean_object* v___x_2665_; lean_object* v___x_2667_; 
v___x_2665_ = lean_unsigned_to_nat(3u);
if (v_isShared_2664_ == 0)
{
lean_ctor_set(v___x_2663_, 4, v_l_2630_);
lean_ctor_set(v___x_2663_, 2, v_v_2398_);
lean_ctor_set(v___x_2663_, 1, v_k_2397_);
lean_ctor_set(v___x_2663_, 0, v___x_2546_);
v___x_2667_ = v___x_2663_;
goto v_reusejp_2666_;
}
else
{
lean_object* v_reuseFailAlloc_2671_; 
v_reuseFailAlloc_2671_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2671_, 0, v___x_2546_);
lean_ctor_set(v_reuseFailAlloc_2671_, 1, v_k_2397_);
lean_ctor_set(v_reuseFailAlloc_2671_, 2, v_v_2398_);
lean_ctor_set(v_reuseFailAlloc_2671_, 3, v_l_2630_);
lean_ctor_set(v_reuseFailAlloc_2671_, 4, v_l_2630_);
v___x_2667_ = v_reuseFailAlloc_2671_;
goto v_reusejp_2666_;
}
v_reusejp_2666_:
{
lean_object* v___x_2669_; 
if (v_isShared_2403_ == 0)
{
lean_ctor_set(v___x_2402_, 4, v_r_2659_);
lean_ctor_set(v___x_2402_, 3, v___x_2667_);
lean_ctor_set(v___x_2402_, 2, v_v_2661_);
lean_ctor_set(v___x_2402_, 1, v_k_2660_);
lean_ctor_set(v___x_2402_, 0, v___x_2665_);
v___x_2669_ = v___x_2402_;
goto v_reusejp_2668_;
}
else
{
lean_object* v_reuseFailAlloc_2670_; 
v_reuseFailAlloc_2670_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2670_, 0, v___x_2665_);
lean_ctor_set(v_reuseFailAlloc_2670_, 1, v_k_2660_);
lean_ctor_set(v_reuseFailAlloc_2670_, 2, v_v_2661_);
lean_ctor_set(v_reuseFailAlloc_2670_, 3, v___x_2667_);
lean_ctor_set(v_reuseFailAlloc_2670_, 4, v_r_2659_);
v___x_2669_ = v_reuseFailAlloc_2670_;
goto v_reusejp_2668_;
}
v_reusejp_2668_:
{
return v___x_2669_;
}
}
}
}
else
{
lean_object* v___x_2676_; lean_object* v___x_2678_; 
v___x_2676_ = lean_unsigned_to_nat(2u);
if (v_isShared_2403_ == 0)
{
lean_ctor_set(v___x_2402_, 4, v_impl_2545_);
lean_ctor_set(v___x_2402_, 3, v_r_2659_);
lean_ctor_set(v___x_2402_, 0, v___x_2676_);
v___x_2678_ = v___x_2402_;
goto v_reusejp_2677_;
}
else
{
lean_object* v_reuseFailAlloc_2679_; 
v_reuseFailAlloc_2679_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2679_, 0, v___x_2676_);
lean_ctor_set(v_reuseFailAlloc_2679_, 1, v_k_2397_);
lean_ctor_set(v_reuseFailAlloc_2679_, 2, v_v_2398_);
lean_ctor_set(v_reuseFailAlloc_2679_, 3, v_r_2659_);
lean_ctor_set(v_reuseFailAlloc_2679_, 4, v_impl_2545_);
v___x_2678_ = v_reuseFailAlloc_2679_;
goto v_reusejp_2677_;
}
v_reusejp_2677_:
{
return v___x_2678_;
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
lean_object* v___x_2681_; lean_object* v___x_2682_; 
v___x_2681_ = lean_unsigned_to_nat(1u);
v___x_2682_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2682_, 0, v___x_2681_);
lean_ctor_set(v___x_2682_, 1, v_k_2393_);
lean_ctor_set(v___x_2682_, 2, v_v_2394_);
lean_ctor_set(v___x_2682_, 3, v_t_2395_);
lean_ctor_set(v___x_2682_, 4, v_t_2395_);
return v___x_2682_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1___redArg(lean_object* v_k_2683_, lean_object* v_t_2684_){
_start:
{
if (lean_obj_tag(v_t_2684_) == 0)
{
lean_object* v_k_2685_; lean_object* v_v_2686_; lean_object* v_l_2687_; lean_object* v_r_2688_; lean_object* v___x_2690_; uint8_t v_isShared_2691_; uint8_t v_isSharedCheck_3342_; 
v_k_2685_ = lean_ctor_get(v_t_2684_, 1);
v_v_2686_ = lean_ctor_get(v_t_2684_, 2);
v_l_2687_ = lean_ctor_get(v_t_2684_, 3);
v_r_2688_ = lean_ctor_get(v_t_2684_, 4);
v_isSharedCheck_3342_ = !lean_is_exclusive(v_t_2684_);
if (v_isSharedCheck_3342_ == 0)
{
lean_object* v_unused_3343_; 
v_unused_3343_ = lean_ctor_get(v_t_2684_, 0);
lean_dec(v_unused_3343_);
v___x_2690_ = v_t_2684_;
v_isShared_2691_ = v_isSharedCheck_3342_;
goto v_resetjp_2689_;
}
else
{
lean_inc(v_r_2688_);
lean_inc(v_l_2687_);
lean_inc(v_v_2686_);
lean_inc(v_k_2685_);
lean_dec(v_t_2684_);
v___x_2690_ = lean_box(0);
v_isShared_2691_ = v_isSharedCheck_3342_;
goto v_resetjp_2689_;
}
v_resetjp_2689_:
{
uint8_t v___x_2692_; 
v___x_2692_ = l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0(v_k_2683_, v_k_2685_);
switch(v___x_2692_)
{
case 0:
{
lean_object* v_impl_2693_; lean_object* v___x_2694_; 
v_impl_2693_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1___redArg(v_k_2683_, v_l_2687_);
v___x_2694_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_impl_2693_) == 0)
{
if (lean_obj_tag(v_r_2688_) == 0)
{
lean_object* v_size_2695_; lean_object* v_size_2696_; lean_object* v_k_2697_; lean_object* v_v_2698_; lean_object* v_l_2699_; lean_object* v_r_2700_; lean_object* v___x_2701_; lean_object* v___x_2702_; uint8_t v___x_2703_; 
v_size_2695_ = lean_ctor_get(v_impl_2693_, 0);
v_size_2696_ = lean_ctor_get(v_r_2688_, 0);
v_k_2697_ = lean_ctor_get(v_r_2688_, 1);
v_v_2698_ = lean_ctor_get(v_r_2688_, 2);
v_l_2699_ = lean_ctor_get(v_r_2688_, 3);
lean_inc(v_l_2699_);
v_r_2700_ = lean_ctor_get(v_r_2688_, 4);
v___x_2701_ = lean_unsigned_to_nat(3u);
v___x_2702_ = lean_nat_mul(v___x_2701_, v_size_2695_);
v___x_2703_ = lean_nat_dec_lt(v___x_2702_, v_size_2696_);
lean_dec(v___x_2702_);
if (v___x_2703_ == 0)
{
lean_object* v___x_2704_; lean_object* v___x_2705_; lean_object* v___x_2707_; 
lean_dec(v_l_2699_);
v___x_2704_ = lean_nat_add(v___x_2694_, v_size_2695_);
v___x_2705_ = lean_nat_add(v___x_2704_, v_size_2696_);
lean_dec(v___x_2704_);
if (v_isShared_2691_ == 0)
{
lean_ctor_set(v___x_2690_, 3, v_impl_2693_);
lean_ctor_set(v___x_2690_, 0, v___x_2705_);
v___x_2707_ = v___x_2690_;
goto v_reusejp_2706_;
}
else
{
lean_object* v_reuseFailAlloc_2708_; 
v_reuseFailAlloc_2708_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2708_, 0, v___x_2705_);
lean_ctor_set(v_reuseFailAlloc_2708_, 1, v_k_2685_);
lean_ctor_set(v_reuseFailAlloc_2708_, 2, v_v_2686_);
lean_ctor_set(v_reuseFailAlloc_2708_, 3, v_impl_2693_);
lean_ctor_set(v_reuseFailAlloc_2708_, 4, v_r_2688_);
v___x_2707_ = v_reuseFailAlloc_2708_;
goto v_reusejp_2706_;
}
v_reusejp_2706_:
{
return v___x_2707_;
}
}
else
{
lean_object* v___x_2710_; uint8_t v_isShared_2711_; uint8_t v_isSharedCheck_2772_; 
lean_inc(v_r_2700_);
lean_inc(v_v_2698_);
lean_inc(v_k_2697_);
lean_inc(v_size_2696_);
v_isSharedCheck_2772_ = !lean_is_exclusive(v_r_2688_);
if (v_isSharedCheck_2772_ == 0)
{
lean_object* v_unused_2773_; lean_object* v_unused_2774_; lean_object* v_unused_2775_; lean_object* v_unused_2776_; lean_object* v_unused_2777_; 
v_unused_2773_ = lean_ctor_get(v_r_2688_, 4);
lean_dec(v_unused_2773_);
v_unused_2774_ = lean_ctor_get(v_r_2688_, 3);
lean_dec(v_unused_2774_);
v_unused_2775_ = lean_ctor_get(v_r_2688_, 2);
lean_dec(v_unused_2775_);
v_unused_2776_ = lean_ctor_get(v_r_2688_, 1);
lean_dec(v_unused_2776_);
v_unused_2777_ = lean_ctor_get(v_r_2688_, 0);
lean_dec(v_unused_2777_);
v___x_2710_ = v_r_2688_;
v_isShared_2711_ = v_isSharedCheck_2772_;
goto v_resetjp_2709_;
}
else
{
lean_dec(v_r_2688_);
v___x_2710_ = lean_box(0);
v_isShared_2711_ = v_isSharedCheck_2772_;
goto v_resetjp_2709_;
}
v_resetjp_2709_:
{
lean_object* v_size_2712_; lean_object* v_k_2713_; lean_object* v_v_2714_; lean_object* v_l_2715_; lean_object* v_r_2716_; lean_object* v_size_2717_; lean_object* v___x_2718_; lean_object* v___x_2719_; uint8_t v___x_2720_; 
v_size_2712_ = lean_ctor_get(v_l_2699_, 0);
v_k_2713_ = lean_ctor_get(v_l_2699_, 1);
v_v_2714_ = lean_ctor_get(v_l_2699_, 2);
v_l_2715_ = lean_ctor_get(v_l_2699_, 3);
v_r_2716_ = lean_ctor_get(v_l_2699_, 4);
v_size_2717_ = lean_ctor_get(v_r_2700_, 0);
v___x_2718_ = lean_unsigned_to_nat(2u);
v___x_2719_ = lean_nat_mul(v___x_2718_, v_size_2717_);
v___x_2720_ = lean_nat_dec_lt(v_size_2712_, v___x_2719_);
lean_dec(v___x_2719_);
if (v___x_2720_ == 0)
{
lean_object* v___x_2722_; uint8_t v_isShared_2723_; uint8_t v_isSharedCheck_2748_; 
lean_inc(v_r_2716_);
lean_inc(v_l_2715_);
lean_inc(v_v_2714_);
lean_inc(v_k_2713_);
v_isSharedCheck_2748_ = !lean_is_exclusive(v_l_2699_);
if (v_isSharedCheck_2748_ == 0)
{
lean_object* v_unused_2749_; lean_object* v_unused_2750_; lean_object* v_unused_2751_; lean_object* v_unused_2752_; lean_object* v_unused_2753_; 
v_unused_2749_ = lean_ctor_get(v_l_2699_, 4);
lean_dec(v_unused_2749_);
v_unused_2750_ = lean_ctor_get(v_l_2699_, 3);
lean_dec(v_unused_2750_);
v_unused_2751_ = lean_ctor_get(v_l_2699_, 2);
lean_dec(v_unused_2751_);
v_unused_2752_ = lean_ctor_get(v_l_2699_, 1);
lean_dec(v_unused_2752_);
v_unused_2753_ = lean_ctor_get(v_l_2699_, 0);
lean_dec(v_unused_2753_);
v___x_2722_ = v_l_2699_;
v_isShared_2723_ = v_isSharedCheck_2748_;
goto v_resetjp_2721_;
}
else
{
lean_dec(v_l_2699_);
v___x_2722_ = lean_box(0);
v_isShared_2723_ = v_isSharedCheck_2748_;
goto v_resetjp_2721_;
}
v_resetjp_2721_:
{
lean_object* v___x_2724_; lean_object* v___x_2725_; lean_object* v___y_2727_; lean_object* v___y_2728_; lean_object* v___y_2729_; lean_object* v___y_2738_; 
v___x_2724_ = lean_nat_add(v___x_2694_, v_size_2695_);
v___x_2725_ = lean_nat_add(v___x_2724_, v_size_2696_);
lean_dec(v_size_2696_);
if (lean_obj_tag(v_l_2715_) == 0)
{
lean_object* v_size_2746_; 
v_size_2746_ = lean_ctor_get(v_l_2715_, 0);
lean_inc(v_size_2746_);
v___y_2738_ = v_size_2746_;
goto v___jp_2737_;
}
else
{
lean_object* v___x_2747_; 
v___x_2747_ = lean_unsigned_to_nat(0u);
v___y_2738_ = v___x_2747_;
goto v___jp_2737_;
}
v___jp_2726_:
{
lean_object* v___x_2730_; lean_object* v___x_2732_; 
v___x_2730_ = lean_nat_add(v___y_2728_, v___y_2729_);
lean_dec(v___y_2729_);
lean_dec(v___y_2728_);
if (v_isShared_2723_ == 0)
{
lean_ctor_set(v___x_2722_, 4, v_r_2700_);
lean_ctor_set(v___x_2722_, 3, v_r_2716_);
lean_ctor_set(v___x_2722_, 2, v_v_2698_);
lean_ctor_set(v___x_2722_, 1, v_k_2697_);
lean_ctor_set(v___x_2722_, 0, v___x_2730_);
v___x_2732_ = v___x_2722_;
goto v_reusejp_2731_;
}
else
{
lean_object* v_reuseFailAlloc_2736_; 
v_reuseFailAlloc_2736_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2736_, 0, v___x_2730_);
lean_ctor_set(v_reuseFailAlloc_2736_, 1, v_k_2697_);
lean_ctor_set(v_reuseFailAlloc_2736_, 2, v_v_2698_);
lean_ctor_set(v_reuseFailAlloc_2736_, 3, v_r_2716_);
lean_ctor_set(v_reuseFailAlloc_2736_, 4, v_r_2700_);
v___x_2732_ = v_reuseFailAlloc_2736_;
goto v_reusejp_2731_;
}
v_reusejp_2731_:
{
lean_object* v___x_2734_; 
if (v_isShared_2711_ == 0)
{
lean_ctor_set(v___x_2710_, 4, v___x_2732_);
lean_ctor_set(v___x_2710_, 3, v___y_2727_);
lean_ctor_set(v___x_2710_, 2, v_v_2714_);
lean_ctor_set(v___x_2710_, 1, v_k_2713_);
lean_ctor_set(v___x_2710_, 0, v___x_2725_);
v___x_2734_ = v___x_2710_;
goto v_reusejp_2733_;
}
else
{
lean_object* v_reuseFailAlloc_2735_; 
v_reuseFailAlloc_2735_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2735_, 0, v___x_2725_);
lean_ctor_set(v_reuseFailAlloc_2735_, 1, v_k_2713_);
lean_ctor_set(v_reuseFailAlloc_2735_, 2, v_v_2714_);
lean_ctor_set(v_reuseFailAlloc_2735_, 3, v___y_2727_);
lean_ctor_set(v_reuseFailAlloc_2735_, 4, v___x_2732_);
v___x_2734_ = v_reuseFailAlloc_2735_;
goto v_reusejp_2733_;
}
v_reusejp_2733_:
{
return v___x_2734_;
}
}
}
v___jp_2737_:
{
lean_object* v___x_2739_; lean_object* v___x_2741_; 
v___x_2739_ = lean_nat_add(v___x_2724_, v___y_2738_);
lean_dec(v___y_2738_);
lean_dec(v___x_2724_);
if (v_isShared_2691_ == 0)
{
lean_ctor_set(v___x_2690_, 4, v_l_2715_);
lean_ctor_set(v___x_2690_, 3, v_impl_2693_);
lean_ctor_set(v___x_2690_, 0, v___x_2739_);
v___x_2741_ = v___x_2690_;
goto v_reusejp_2740_;
}
else
{
lean_object* v_reuseFailAlloc_2745_; 
v_reuseFailAlloc_2745_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2745_, 0, v___x_2739_);
lean_ctor_set(v_reuseFailAlloc_2745_, 1, v_k_2685_);
lean_ctor_set(v_reuseFailAlloc_2745_, 2, v_v_2686_);
lean_ctor_set(v_reuseFailAlloc_2745_, 3, v_impl_2693_);
lean_ctor_set(v_reuseFailAlloc_2745_, 4, v_l_2715_);
v___x_2741_ = v_reuseFailAlloc_2745_;
goto v_reusejp_2740_;
}
v_reusejp_2740_:
{
lean_object* v___x_2742_; 
v___x_2742_ = lean_nat_add(v___x_2694_, v_size_2717_);
if (lean_obj_tag(v_r_2716_) == 0)
{
lean_object* v_size_2743_; 
v_size_2743_ = lean_ctor_get(v_r_2716_, 0);
lean_inc(v_size_2743_);
v___y_2727_ = v___x_2741_;
v___y_2728_ = v___x_2742_;
v___y_2729_ = v_size_2743_;
goto v___jp_2726_;
}
else
{
lean_object* v___x_2744_; 
v___x_2744_ = lean_unsigned_to_nat(0u);
v___y_2727_ = v___x_2741_;
v___y_2728_ = v___x_2742_;
v___y_2729_ = v___x_2744_;
goto v___jp_2726_;
}
}
}
}
}
else
{
lean_object* v___x_2754_; lean_object* v___x_2755_; lean_object* v___x_2756_; lean_object* v___x_2758_; 
lean_del_object(v___x_2690_);
v___x_2754_ = lean_nat_add(v___x_2694_, v_size_2695_);
v___x_2755_ = lean_nat_add(v___x_2754_, v_size_2696_);
lean_dec(v_size_2696_);
v___x_2756_ = lean_nat_add(v___x_2754_, v_size_2712_);
lean_dec(v___x_2754_);
lean_inc_ref(v_impl_2693_);
if (v_isShared_2711_ == 0)
{
lean_ctor_set(v___x_2710_, 4, v_l_2699_);
lean_ctor_set(v___x_2710_, 3, v_impl_2693_);
lean_ctor_set(v___x_2710_, 2, v_v_2686_);
lean_ctor_set(v___x_2710_, 1, v_k_2685_);
lean_ctor_set(v___x_2710_, 0, v___x_2756_);
v___x_2758_ = v___x_2710_;
goto v_reusejp_2757_;
}
else
{
lean_object* v_reuseFailAlloc_2771_; 
v_reuseFailAlloc_2771_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2771_, 0, v___x_2756_);
lean_ctor_set(v_reuseFailAlloc_2771_, 1, v_k_2685_);
lean_ctor_set(v_reuseFailAlloc_2771_, 2, v_v_2686_);
lean_ctor_set(v_reuseFailAlloc_2771_, 3, v_impl_2693_);
lean_ctor_set(v_reuseFailAlloc_2771_, 4, v_l_2699_);
v___x_2758_ = v_reuseFailAlloc_2771_;
goto v_reusejp_2757_;
}
v_reusejp_2757_:
{
lean_object* v___x_2760_; uint8_t v_isShared_2761_; uint8_t v_isSharedCheck_2765_; 
v_isSharedCheck_2765_ = !lean_is_exclusive(v_impl_2693_);
if (v_isSharedCheck_2765_ == 0)
{
lean_object* v_unused_2766_; lean_object* v_unused_2767_; lean_object* v_unused_2768_; lean_object* v_unused_2769_; lean_object* v_unused_2770_; 
v_unused_2766_ = lean_ctor_get(v_impl_2693_, 4);
lean_dec(v_unused_2766_);
v_unused_2767_ = lean_ctor_get(v_impl_2693_, 3);
lean_dec(v_unused_2767_);
v_unused_2768_ = lean_ctor_get(v_impl_2693_, 2);
lean_dec(v_unused_2768_);
v_unused_2769_ = lean_ctor_get(v_impl_2693_, 1);
lean_dec(v_unused_2769_);
v_unused_2770_ = lean_ctor_get(v_impl_2693_, 0);
lean_dec(v_unused_2770_);
v___x_2760_ = v_impl_2693_;
v_isShared_2761_ = v_isSharedCheck_2765_;
goto v_resetjp_2759_;
}
else
{
lean_dec(v_impl_2693_);
v___x_2760_ = lean_box(0);
v_isShared_2761_ = v_isSharedCheck_2765_;
goto v_resetjp_2759_;
}
v_resetjp_2759_:
{
lean_object* v___x_2763_; 
if (v_isShared_2761_ == 0)
{
lean_ctor_set(v___x_2760_, 4, v_r_2700_);
lean_ctor_set(v___x_2760_, 3, v___x_2758_);
lean_ctor_set(v___x_2760_, 2, v_v_2698_);
lean_ctor_set(v___x_2760_, 1, v_k_2697_);
lean_ctor_set(v___x_2760_, 0, v___x_2755_);
v___x_2763_ = v___x_2760_;
goto v_reusejp_2762_;
}
else
{
lean_object* v_reuseFailAlloc_2764_; 
v_reuseFailAlloc_2764_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2764_, 0, v___x_2755_);
lean_ctor_set(v_reuseFailAlloc_2764_, 1, v_k_2697_);
lean_ctor_set(v_reuseFailAlloc_2764_, 2, v_v_2698_);
lean_ctor_set(v_reuseFailAlloc_2764_, 3, v___x_2758_);
lean_ctor_set(v_reuseFailAlloc_2764_, 4, v_r_2700_);
v___x_2763_ = v_reuseFailAlloc_2764_;
goto v_reusejp_2762_;
}
v_reusejp_2762_:
{
return v___x_2763_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_2778_; lean_object* v___x_2779_; lean_object* v___x_2781_; 
v_size_2778_ = lean_ctor_get(v_impl_2693_, 0);
v___x_2779_ = lean_nat_add(v___x_2694_, v_size_2778_);
if (v_isShared_2691_ == 0)
{
lean_ctor_set(v___x_2690_, 3, v_impl_2693_);
lean_ctor_set(v___x_2690_, 0, v___x_2779_);
v___x_2781_ = v___x_2690_;
goto v_reusejp_2780_;
}
else
{
lean_object* v_reuseFailAlloc_2782_; 
v_reuseFailAlloc_2782_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2782_, 0, v___x_2779_);
lean_ctor_set(v_reuseFailAlloc_2782_, 1, v_k_2685_);
lean_ctor_set(v_reuseFailAlloc_2782_, 2, v_v_2686_);
lean_ctor_set(v_reuseFailAlloc_2782_, 3, v_impl_2693_);
lean_ctor_set(v_reuseFailAlloc_2782_, 4, v_r_2688_);
v___x_2781_ = v_reuseFailAlloc_2782_;
goto v_reusejp_2780_;
}
v_reusejp_2780_:
{
return v___x_2781_;
}
}
}
else
{
if (lean_obj_tag(v_r_2688_) == 0)
{
lean_object* v_l_2783_; 
v_l_2783_ = lean_ctor_get(v_r_2688_, 3);
lean_inc(v_l_2783_);
if (lean_obj_tag(v_l_2783_) == 0)
{
lean_object* v_r_2784_; 
v_r_2784_ = lean_ctor_get(v_r_2688_, 4);
lean_inc(v_r_2784_);
if (lean_obj_tag(v_r_2784_) == 0)
{
lean_object* v_size_2785_; lean_object* v_k_2786_; lean_object* v_v_2787_; lean_object* v___x_2789_; uint8_t v_isShared_2790_; uint8_t v_isSharedCheck_2800_; 
v_size_2785_ = lean_ctor_get(v_r_2688_, 0);
v_k_2786_ = lean_ctor_get(v_r_2688_, 1);
v_v_2787_ = lean_ctor_get(v_r_2688_, 2);
v_isSharedCheck_2800_ = !lean_is_exclusive(v_r_2688_);
if (v_isSharedCheck_2800_ == 0)
{
lean_object* v_unused_2801_; lean_object* v_unused_2802_; 
v_unused_2801_ = lean_ctor_get(v_r_2688_, 4);
lean_dec(v_unused_2801_);
v_unused_2802_ = lean_ctor_get(v_r_2688_, 3);
lean_dec(v_unused_2802_);
v___x_2789_ = v_r_2688_;
v_isShared_2790_ = v_isSharedCheck_2800_;
goto v_resetjp_2788_;
}
else
{
lean_inc(v_v_2787_);
lean_inc(v_k_2786_);
lean_inc(v_size_2785_);
lean_dec(v_r_2688_);
v___x_2789_ = lean_box(0);
v_isShared_2790_ = v_isSharedCheck_2800_;
goto v_resetjp_2788_;
}
v_resetjp_2788_:
{
lean_object* v_size_2791_; lean_object* v___x_2792_; lean_object* v___x_2793_; lean_object* v___x_2795_; 
v_size_2791_ = lean_ctor_get(v_l_2783_, 0);
v___x_2792_ = lean_nat_add(v___x_2694_, v_size_2785_);
lean_dec(v_size_2785_);
v___x_2793_ = lean_nat_add(v___x_2694_, v_size_2791_);
if (v_isShared_2790_ == 0)
{
lean_ctor_set(v___x_2789_, 4, v_l_2783_);
lean_ctor_set(v___x_2789_, 3, v_impl_2693_);
lean_ctor_set(v___x_2789_, 2, v_v_2686_);
lean_ctor_set(v___x_2789_, 1, v_k_2685_);
lean_ctor_set(v___x_2789_, 0, v___x_2793_);
v___x_2795_ = v___x_2789_;
goto v_reusejp_2794_;
}
else
{
lean_object* v_reuseFailAlloc_2799_; 
v_reuseFailAlloc_2799_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2799_, 0, v___x_2793_);
lean_ctor_set(v_reuseFailAlloc_2799_, 1, v_k_2685_);
lean_ctor_set(v_reuseFailAlloc_2799_, 2, v_v_2686_);
lean_ctor_set(v_reuseFailAlloc_2799_, 3, v_impl_2693_);
lean_ctor_set(v_reuseFailAlloc_2799_, 4, v_l_2783_);
v___x_2795_ = v_reuseFailAlloc_2799_;
goto v_reusejp_2794_;
}
v_reusejp_2794_:
{
lean_object* v___x_2797_; 
if (v_isShared_2691_ == 0)
{
lean_ctor_set(v___x_2690_, 4, v_r_2784_);
lean_ctor_set(v___x_2690_, 3, v___x_2795_);
lean_ctor_set(v___x_2690_, 2, v_v_2787_);
lean_ctor_set(v___x_2690_, 1, v_k_2786_);
lean_ctor_set(v___x_2690_, 0, v___x_2792_);
v___x_2797_ = v___x_2690_;
goto v_reusejp_2796_;
}
else
{
lean_object* v_reuseFailAlloc_2798_; 
v_reuseFailAlloc_2798_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2798_, 0, v___x_2792_);
lean_ctor_set(v_reuseFailAlloc_2798_, 1, v_k_2786_);
lean_ctor_set(v_reuseFailAlloc_2798_, 2, v_v_2787_);
lean_ctor_set(v_reuseFailAlloc_2798_, 3, v___x_2795_);
lean_ctor_set(v_reuseFailAlloc_2798_, 4, v_r_2784_);
v___x_2797_ = v_reuseFailAlloc_2798_;
goto v_reusejp_2796_;
}
v_reusejp_2796_:
{
return v___x_2797_;
}
}
}
}
else
{
lean_object* v_k_2803_; lean_object* v_v_2804_; lean_object* v___x_2806_; uint8_t v_isShared_2807_; uint8_t v_isSharedCheck_2827_; 
v_k_2803_ = lean_ctor_get(v_r_2688_, 1);
v_v_2804_ = lean_ctor_get(v_r_2688_, 2);
v_isSharedCheck_2827_ = !lean_is_exclusive(v_r_2688_);
if (v_isSharedCheck_2827_ == 0)
{
lean_object* v_unused_2828_; lean_object* v_unused_2829_; lean_object* v_unused_2830_; 
v_unused_2828_ = lean_ctor_get(v_r_2688_, 4);
lean_dec(v_unused_2828_);
v_unused_2829_ = lean_ctor_get(v_r_2688_, 3);
lean_dec(v_unused_2829_);
v_unused_2830_ = lean_ctor_get(v_r_2688_, 0);
lean_dec(v_unused_2830_);
v___x_2806_ = v_r_2688_;
v_isShared_2807_ = v_isSharedCheck_2827_;
goto v_resetjp_2805_;
}
else
{
lean_inc(v_v_2804_);
lean_inc(v_k_2803_);
lean_dec(v_r_2688_);
v___x_2806_ = lean_box(0);
v_isShared_2807_ = v_isSharedCheck_2827_;
goto v_resetjp_2805_;
}
v_resetjp_2805_:
{
lean_object* v_k_2808_; lean_object* v_v_2809_; lean_object* v___x_2811_; uint8_t v_isShared_2812_; uint8_t v_isSharedCheck_2823_; 
v_k_2808_ = lean_ctor_get(v_l_2783_, 1);
v_v_2809_ = lean_ctor_get(v_l_2783_, 2);
v_isSharedCheck_2823_ = !lean_is_exclusive(v_l_2783_);
if (v_isSharedCheck_2823_ == 0)
{
lean_object* v_unused_2824_; lean_object* v_unused_2825_; lean_object* v_unused_2826_; 
v_unused_2824_ = lean_ctor_get(v_l_2783_, 4);
lean_dec(v_unused_2824_);
v_unused_2825_ = lean_ctor_get(v_l_2783_, 3);
lean_dec(v_unused_2825_);
v_unused_2826_ = lean_ctor_get(v_l_2783_, 0);
lean_dec(v_unused_2826_);
v___x_2811_ = v_l_2783_;
v_isShared_2812_ = v_isSharedCheck_2823_;
goto v_resetjp_2810_;
}
else
{
lean_inc(v_v_2809_);
lean_inc(v_k_2808_);
lean_dec(v_l_2783_);
v___x_2811_ = lean_box(0);
v_isShared_2812_ = v_isSharedCheck_2823_;
goto v_resetjp_2810_;
}
v_resetjp_2810_:
{
lean_object* v___x_2813_; lean_object* v___x_2815_; 
v___x_2813_ = lean_unsigned_to_nat(3u);
if (v_isShared_2812_ == 0)
{
lean_ctor_set(v___x_2811_, 4, v_r_2784_);
lean_ctor_set(v___x_2811_, 3, v_r_2784_);
lean_ctor_set(v___x_2811_, 2, v_v_2686_);
lean_ctor_set(v___x_2811_, 1, v_k_2685_);
lean_ctor_set(v___x_2811_, 0, v___x_2694_);
v___x_2815_ = v___x_2811_;
goto v_reusejp_2814_;
}
else
{
lean_object* v_reuseFailAlloc_2822_; 
v_reuseFailAlloc_2822_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2822_, 0, v___x_2694_);
lean_ctor_set(v_reuseFailAlloc_2822_, 1, v_k_2685_);
lean_ctor_set(v_reuseFailAlloc_2822_, 2, v_v_2686_);
lean_ctor_set(v_reuseFailAlloc_2822_, 3, v_r_2784_);
lean_ctor_set(v_reuseFailAlloc_2822_, 4, v_r_2784_);
v___x_2815_ = v_reuseFailAlloc_2822_;
goto v_reusejp_2814_;
}
v_reusejp_2814_:
{
lean_object* v___x_2817_; 
if (v_isShared_2807_ == 0)
{
lean_ctor_set(v___x_2806_, 3, v_r_2784_);
lean_ctor_set(v___x_2806_, 0, v___x_2694_);
v___x_2817_ = v___x_2806_;
goto v_reusejp_2816_;
}
else
{
lean_object* v_reuseFailAlloc_2821_; 
v_reuseFailAlloc_2821_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2821_, 0, v___x_2694_);
lean_ctor_set(v_reuseFailAlloc_2821_, 1, v_k_2803_);
lean_ctor_set(v_reuseFailAlloc_2821_, 2, v_v_2804_);
lean_ctor_set(v_reuseFailAlloc_2821_, 3, v_r_2784_);
lean_ctor_set(v_reuseFailAlloc_2821_, 4, v_r_2784_);
v___x_2817_ = v_reuseFailAlloc_2821_;
goto v_reusejp_2816_;
}
v_reusejp_2816_:
{
lean_object* v___x_2819_; 
if (v_isShared_2691_ == 0)
{
lean_ctor_set(v___x_2690_, 4, v___x_2817_);
lean_ctor_set(v___x_2690_, 3, v___x_2815_);
lean_ctor_set(v___x_2690_, 2, v_v_2809_);
lean_ctor_set(v___x_2690_, 1, v_k_2808_);
lean_ctor_set(v___x_2690_, 0, v___x_2813_);
v___x_2819_ = v___x_2690_;
goto v_reusejp_2818_;
}
else
{
lean_object* v_reuseFailAlloc_2820_; 
v_reuseFailAlloc_2820_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2820_, 0, v___x_2813_);
lean_ctor_set(v_reuseFailAlloc_2820_, 1, v_k_2808_);
lean_ctor_set(v_reuseFailAlloc_2820_, 2, v_v_2809_);
lean_ctor_set(v_reuseFailAlloc_2820_, 3, v___x_2815_);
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
}
}
}
}
else
{
lean_object* v_r_2831_; 
v_r_2831_ = lean_ctor_get(v_r_2688_, 4);
lean_inc(v_r_2831_);
if (lean_obj_tag(v_r_2831_) == 0)
{
lean_object* v_k_2832_; lean_object* v_v_2833_; lean_object* v___x_2835_; uint8_t v_isShared_2836_; uint8_t v_isSharedCheck_2844_; 
v_k_2832_ = lean_ctor_get(v_r_2688_, 1);
v_v_2833_ = lean_ctor_get(v_r_2688_, 2);
v_isSharedCheck_2844_ = !lean_is_exclusive(v_r_2688_);
if (v_isSharedCheck_2844_ == 0)
{
lean_object* v_unused_2845_; lean_object* v_unused_2846_; lean_object* v_unused_2847_; 
v_unused_2845_ = lean_ctor_get(v_r_2688_, 4);
lean_dec(v_unused_2845_);
v_unused_2846_ = lean_ctor_get(v_r_2688_, 3);
lean_dec(v_unused_2846_);
v_unused_2847_ = lean_ctor_get(v_r_2688_, 0);
lean_dec(v_unused_2847_);
v___x_2835_ = v_r_2688_;
v_isShared_2836_ = v_isSharedCheck_2844_;
goto v_resetjp_2834_;
}
else
{
lean_inc(v_v_2833_);
lean_inc(v_k_2832_);
lean_dec(v_r_2688_);
v___x_2835_ = lean_box(0);
v_isShared_2836_ = v_isSharedCheck_2844_;
goto v_resetjp_2834_;
}
v_resetjp_2834_:
{
lean_object* v___x_2837_; lean_object* v___x_2839_; 
v___x_2837_ = lean_unsigned_to_nat(3u);
if (v_isShared_2836_ == 0)
{
lean_ctor_set(v___x_2835_, 4, v_l_2783_);
lean_ctor_set(v___x_2835_, 2, v_v_2686_);
lean_ctor_set(v___x_2835_, 1, v_k_2685_);
lean_ctor_set(v___x_2835_, 0, v___x_2694_);
v___x_2839_ = v___x_2835_;
goto v_reusejp_2838_;
}
else
{
lean_object* v_reuseFailAlloc_2843_; 
v_reuseFailAlloc_2843_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2843_, 0, v___x_2694_);
lean_ctor_set(v_reuseFailAlloc_2843_, 1, v_k_2685_);
lean_ctor_set(v_reuseFailAlloc_2843_, 2, v_v_2686_);
lean_ctor_set(v_reuseFailAlloc_2843_, 3, v_l_2783_);
lean_ctor_set(v_reuseFailAlloc_2843_, 4, v_l_2783_);
v___x_2839_ = v_reuseFailAlloc_2843_;
goto v_reusejp_2838_;
}
v_reusejp_2838_:
{
lean_object* v___x_2841_; 
if (v_isShared_2691_ == 0)
{
lean_ctor_set(v___x_2690_, 4, v_r_2831_);
lean_ctor_set(v___x_2690_, 3, v___x_2839_);
lean_ctor_set(v___x_2690_, 2, v_v_2833_);
lean_ctor_set(v___x_2690_, 1, v_k_2832_);
lean_ctor_set(v___x_2690_, 0, v___x_2837_);
v___x_2841_ = v___x_2690_;
goto v_reusejp_2840_;
}
else
{
lean_object* v_reuseFailAlloc_2842_; 
v_reuseFailAlloc_2842_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2842_, 0, v___x_2837_);
lean_ctor_set(v_reuseFailAlloc_2842_, 1, v_k_2832_);
lean_ctor_set(v_reuseFailAlloc_2842_, 2, v_v_2833_);
lean_ctor_set(v_reuseFailAlloc_2842_, 3, v___x_2839_);
lean_ctor_set(v_reuseFailAlloc_2842_, 4, v_r_2831_);
v___x_2841_ = v_reuseFailAlloc_2842_;
goto v_reusejp_2840_;
}
v_reusejp_2840_:
{
return v___x_2841_;
}
}
}
}
else
{
lean_object* v_size_2848_; lean_object* v_k_2849_; lean_object* v_v_2850_; lean_object* v___x_2852_; uint8_t v_isShared_2853_; uint8_t v_isSharedCheck_2861_; 
v_size_2848_ = lean_ctor_get(v_r_2688_, 0);
v_k_2849_ = lean_ctor_get(v_r_2688_, 1);
v_v_2850_ = lean_ctor_get(v_r_2688_, 2);
v_isSharedCheck_2861_ = !lean_is_exclusive(v_r_2688_);
if (v_isSharedCheck_2861_ == 0)
{
lean_object* v_unused_2862_; lean_object* v_unused_2863_; 
v_unused_2862_ = lean_ctor_get(v_r_2688_, 4);
lean_dec(v_unused_2862_);
v_unused_2863_ = lean_ctor_get(v_r_2688_, 3);
lean_dec(v_unused_2863_);
v___x_2852_ = v_r_2688_;
v_isShared_2853_ = v_isSharedCheck_2861_;
goto v_resetjp_2851_;
}
else
{
lean_inc(v_v_2850_);
lean_inc(v_k_2849_);
lean_inc(v_size_2848_);
lean_dec(v_r_2688_);
v___x_2852_ = lean_box(0);
v_isShared_2853_ = v_isSharedCheck_2861_;
goto v_resetjp_2851_;
}
v_resetjp_2851_:
{
lean_object* v___x_2855_; 
if (v_isShared_2853_ == 0)
{
lean_ctor_set(v___x_2852_, 3, v_r_2831_);
v___x_2855_ = v___x_2852_;
goto v_reusejp_2854_;
}
else
{
lean_object* v_reuseFailAlloc_2860_; 
v_reuseFailAlloc_2860_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2860_, 0, v_size_2848_);
lean_ctor_set(v_reuseFailAlloc_2860_, 1, v_k_2849_);
lean_ctor_set(v_reuseFailAlloc_2860_, 2, v_v_2850_);
lean_ctor_set(v_reuseFailAlloc_2860_, 3, v_r_2831_);
lean_ctor_set(v_reuseFailAlloc_2860_, 4, v_r_2831_);
v___x_2855_ = v_reuseFailAlloc_2860_;
goto v_reusejp_2854_;
}
v_reusejp_2854_:
{
lean_object* v___x_2856_; lean_object* v___x_2858_; 
v___x_2856_ = lean_unsigned_to_nat(2u);
if (v_isShared_2691_ == 0)
{
lean_ctor_set(v___x_2690_, 4, v___x_2855_);
lean_ctor_set(v___x_2690_, 3, v_r_2831_);
lean_ctor_set(v___x_2690_, 0, v___x_2856_);
v___x_2858_ = v___x_2690_;
goto v_reusejp_2857_;
}
else
{
lean_object* v_reuseFailAlloc_2859_; 
v_reuseFailAlloc_2859_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2859_, 0, v___x_2856_);
lean_ctor_set(v_reuseFailAlloc_2859_, 1, v_k_2685_);
lean_ctor_set(v_reuseFailAlloc_2859_, 2, v_v_2686_);
lean_ctor_set(v_reuseFailAlloc_2859_, 3, v_r_2831_);
lean_ctor_set(v_reuseFailAlloc_2859_, 4, v___x_2855_);
v___x_2858_ = v_reuseFailAlloc_2859_;
goto v_reusejp_2857_;
}
v_reusejp_2857_:
{
return v___x_2858_;
}
}
}
}
}
}
else
{
lean_object* v___x_2865_; 
if (v_isShared_2691_ == 0)
{
lean_ctor_set(v___x_2690_, 3, v_r_2688_);
lean_ctor_set(v___x_2690_, 0, v___x_2694_);
v___x_2865_ = v___x_2690_;
goto v_reusejp_2864_;
}
else
{
lean_object* v_reuseFailAlloc_2866_; 
v_reuseFailAlloc_2866_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2866_, 0, v___x_2694_);
lean_ctor_set(v_reuseFailAlloc_2866_, 1, v_k_2685_);
lean_ctor_set(v_reuseFailAlloc_2866_, 2, v_v_2686_);
lean_ctor_set(v_reuseFailAlloc_2866_, 3, v_r_2688_);
lean_ctor_set(v_reuseFailAlloc_2866_, 4, v_r_2688_);
v___x_2865_ = v_reuseFailAlloc_2866_;
goto v_reusejp_2864_;
}
v_reusejp_2864_:
{
return v___x_2865_;
}
}
}
}
case 1:
{
lean_del_object(v___x_2690_);
lean_dec(v_v_2686_);
lean_dec(v_k_2685_);
if (lean_obj_tag(v_l_2687_) == 0)
{
if (lean_obj_tag(v_r_2688_) == 0)
{
lean_object* v_size_2867_; lean_object* v_k_2868_; lean_object* v_v_2869_; lean_object* v_l_2870_; lean_object* v_r_2871_; lean_object* v_size_2872_; lean_object* v_k_2873_; lean_object* v_v_2874_; lean_object* v_l_2875_; lean_object* v_r_2876_; lean_object* v___x_2877_; uint8_t v___x_2878_; 
v_size_2867_ = lean_ctor_get(v_l_2687_, 0);
v_k_2868_ = lean_ctor_get(v_l_2687_, 1);
v_v_2869_ = lean_ctor_get(v_l_2687_, 2);
v_l_2870_ = lean_ctor_get(v_l_2687_, 3);
v_r_2871_ = lean_ctor_get(v_l_2687_, 4);
lean_inc(v_r_2871_);
v_size_2872_ = lean_ctor_get(v_r_2688_, 0);
v_k_2873_ = lean_ctor_get(v_r_2688_, 1);
v_v_2874_ = lean_ctor_get(v_r_2688_, 2);
v_l_2875_ = lean_ctor_get(v_r_2688_, 3);
lean_inc(v_l_2875_);
v_r_2876_ = lean_ctor_get(v_r_2688_, 4);
v___x_2877_ = lean_unsigned_to_nat(1u);
v___x_2878_ = lean_nat_dec_lt(v_size_2867_, v_size_2872_);
if (v___x_2878_ == 0)
{
lean_object* v___x_2880_; uint8_t v_isShared_2881_; uint8_t v_isSharedCheck_3014_; 
lean_inc(v_l_2870_);
lean_inc(v_v_2869_);
lean_inc(v_k_2868_);
v_isSharedCheck_3014_ = !lean_is_exclusive(v_l_2687_);
if (v_isSharedCheck_3014_ == 0)
{
lean_object* v_unused_3015_; lean_object* v_unused_3016_; lean_object* v_unused_3017_; lean_object* v_unused_3018_; lean_object* v_unused_3019_; 
v_unused_3015_ = lean_ctor_get(v_l_2687_, 4);
lean_dec(v_unused_3015_);
v_unused_3016_ = lean_ctor_get(v_l_2687_, 3);
lean_dec(v_unused_3016_);
v_unused_3017_ = lean_ctor_get(v_l_2687_, 2);
lean_dec(v_unused_3017_);
v_unused_3018_ = lean_ctor_get(v_l_2687_, 1);
lean_dec(v_unused_3018_);
v_unused_3019_ = lean_ctor_get(v_l_2687_, 0);
lean_dec(v_unused_3019_);
v___x_2880_ = v_l_2687_;
v_isShared_2881_ = v_isSharedCheck_3014_;
goto v_resetjp_2879_;
}
else
{
lean_dec(v_l_2687_);
v___x_2880_ = lean_box(0);
v_isShared_2881_ = v_isSharedCheck_3014_;
goto v_resetjp_2879_;
}
v_resetjp_2879_:
{
lean_object* v___x_2882_; lean_object* v_tree_2883_; 
v___x_2882_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_2868_, v_v_2869_, v_l_2870_, v_r_2871_);
v_tree_2883_ = lean_ctor_get(v___x_2882_, 2);
if (lean_obj_tag(v_tree_2883_) == 0)
{
lean_object* v_k_2884_; lean_object* v_v_2885_; lean_object* v_size_2886_; lean_object* v___x_2887_; lean_object* v___x_2888_; uint8_t v___x_2889_; 
lean_inc_ref(v_tree_2883_);
v_k_2884_ = lean_ctor_get(v___x_2882_, 0);
lean_inc(v_k_2884_);
v_v_2885_ = lean_ctor_get(v___x_2882_, 1);
lean_inc(v_v_2885_);
lean_dec_ref(v___x_2882_);
v_size_2886_ = lean_ctor_get(v_tree_2883_, 0);
v___x_2887_ = lean_unsigned_to_nat(3u);
v___x_2888_ = lean_nat_mul(v___x_2887_, v_size_2886_);
v___x_2889_ = lean_nat_dec_lt(v___x_2888_, v_size_2872_);
lean_dec(v___x_2888_);
if (v___x_2889_ == 0)
{
lean_object* v___x_2890_; lean_object* v___x_2891_; lean_object* v___x_2893_; 
lean_dec(v_l_2875_);
v___x_2890_ = lean_nat_add(v___x_2877_, v_size_2886_);
v___x_2891_ = lean_nat_add(v___x_2890_, v_size_2872_);
lean_dec(v___x_2890_);
if (v_isShared_2881_ == 0)
{
lean_ctor_set(v___x_2880_, 4, v_r_2688_);
lean_ctor_set(v___x_2880_, 3, v_tree_2883_);
lean_ctor_set(v___x_2880_, 2, v_v_2885_);
lean_ctor_set(v___x_2880_, 1, v_k_2884_);
lean_ctor_set(v___x_2880_, 0, v___x_2891_);
v___x_2893_ = v___x_2880_;
goto v_reusejp_2892_;
}
else
{
lean_object* v_reuseFailAlloc_2894_; 
v_reuseFailAlloc_2894_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2894_, 0, v___x_2891_);
lean_ctor_set(v_reuseFailAlloc_2894_, 1, v_k_2884_);
lean_ctor_set(v_reuseFailAlloc_2894_, 2, v_v_2885_);
lean_ctor_set(v_reuseFailAlloc_2894_, 3, v_tree_2883_);
lean_ctor_set(v_reuseFailAlloc_2894_, 4, v_r_2688_);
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
lean_object* v___x_2896_; uint8_t v_isShared_2897_; uint8_t v_isSharedCheck_2949_; 
lean_inc(v_r_2876_);
lean_inc(v_v_2874_);
lean_inc(v_k_2873_);
lean_inc(v_size_2872_);
v_isSharedCheck_2949_ = !lean_is_exclusive(v_r_2688_);
if (v_isSharedCheck_2949_ == 0)
{
lean_object* v_unused_2950_; lean_object* v_unused_2951_; lean_object* v_unused_2952_; lean_object* v_unused_2953_; lean_object* v_unused_2954_; 
v_unused_2950_ = lean_ctor_get(v_r_2688_, 4);
lean_dec(v_unused_2950_);
v_unused_2951_ = lean_ctor_get(v_r_2688_, 3);
lean_dec(v_unused_2951_);
v_unused_2952_ = lean_ctor_get(v_r_2688_, 2);
lean_dec(v_unused_2952_);
v_unused_2953_ = lean_ctor_get(v_r_2688_, 1);
lean_dec(v_unused_2953_);
v_unused_2954_ = lean_ctor_get(v_r_2688_, 0);
lean_dec(v_unused_2954_);
v___x_2896_ = v_r_2688_;
v_isShared_2897_ = v_isSharedCheck_2949_;
goto v_resetjp_2895_;
}
else
{
lean_dec(v_r_2688_);
v___x_2896_ = lean_box(0);
v_isShared_2897_ = v_isSharedCheck_2949_;
goto v_resetjp_2895_;
}
v_resetjp_2895_:
{
lean_object* v_size_2898_; lean_object* v_k_2899_; lean_object* v_v_2900_; lean_object* v_l_2901_; lean_object* v_r_2902_; lean_object* v_size_2903_; lean_object* v___x_2904_; lean_object* v___x_2905_; uint8_t v___x_2906_; 
v_size_2898_ = lean_ctor_get(v_l_2875_, 0);
v_k_2899_ = lean_ctor_get(v_l_2875_, 1);
v_v_2900_ = lean_ctor_get(v_l_2875_, 2);
v_l_2901_ = lean_ctor_get(v_l_2875_, 3);
v_r_2902_ = lean_ctor_get(v_l_2875_, 4);
v_size_2903_ = lean_ctor_get(v_r_2876_, 0);
v___x_2904_ = lean_unsigned_to_nat(2u);
v___x_2905_ = lean_nat_mul(v___x_2904_, v_size_2903_);
v___x_2906_ = lean_nat_dec_lt(v_size_2898_, v___x_2905_);
lean_dec(v___x_2905_);
if (v___x_2906_ == 0)
{
lean_object* v___x_2908_; uint8_t v_isShared_2909_; uint8_t v_isSharedCheck_2934_; 
lean_inc(v_r_2902_);
lean_inc(v_l_2901_);
lean_inc(v_v_2900_);
lean_inc(v_k_2899_);
v_isSharedCheck_2934_ = !lean_is_exclusive(v_l_2875_);
if (v_isSharedCheck_2934_ == 0)
{
lean_object* v_unused_2935_; lean_object* v_unused_2936_; lean_object* v_unused_2937_; lean_object* v_unused_2938_; lean_object* v_unused_2939_; 
v_unused_2935_ = lean_ctor_get(v_l_2875_, 4);
lean_dec(v_unused_2935_);
v_unused_2936_ = lean_ctor_get(v_l_2875_, 3);
lean_dec(v_unused_2936_);
v_unused_2937_ = lean_ctor_get(v_l_2875_, 2);
lean_dec(v_unused_2937_);
v_unused_2938_ = lean_ctor_get(v_l_2875_, 1);
lean_dec(v_unused_2938_);
v_unused_2939_ = lean_ctor_get(v_l_2875_, 0);
lean_dec(v_unused_2939_);
v___x_2908_ = v_l_2875_;
v_isShared_2909_ = v_isSharedCheck_2934_;
goto v_resetjp_2907_;
}
else
{
lean_dec(v_l_2875_);
v___x_2908_ = lean_box(0);
v_isShared_2909_ = v_isSharedCheck_2934_;
goto v_resetjp_2907_;
}
v_resetjp_2907_:
{
lean_object* v___x_2910_; lean_object* v___x_2911_; lean_object* v___y_2913_; lean_object* v___y_2914_; lean_object* v___y_2915_; lean_object* v___y_2924_; 
v___x_2910_ = lean_nat_add(v___x_2877_, v_size_2886_);
v___x_2911_ = lean_nat_add(v___x_2910_, v_size_2872_);
lean_dec(v_size_2872_);
if (lean_obj_tag(v_l_2901_) == 0)
{
lean_object* v_size_2932_; 
v_size_2932_ = lean_ctor_get(v_l_2901_, 0);
lean_inc(v_size_2932_);
v___y_2924_ = v_size_2932_;
goto v___jp_2923_;
}
else
{
lean_object* v___x_2933_; 
v___x_2933_ = lean_unsigned_to_nat(0u);
v___y_2924_ = v___x_2933_;
goto v___jp_2923_;
}
v___jp_2912_:
{
lean_object* v___x_2916_; lean_object* v___x_2918_; 
v___x_2916_ = lean_nat_add(v___y_2914_, v___y_2915_);
lean_dec(v___y_2915_);
lean_dec(v___y_2914_);
if (v_isShared_2909_ == 0)
{
lean_ctor_set(v___x_2908_, 4, v_r_2876_);
lean_ctor_set(v___x_2908_, 3, v_r_2902_);
lean_ctor_set(v___x_2908_, 2, v_v_2874_);
lean_ctor_set(v___x_2908_, 1, v_k_2873_);
lean_ctor_set(v___x_2908_, 0, v___x_2916_);
v___x_2918_ = v___x_2908_;
goto v_reusejp_2917_;
}
else
{
lean_object* v_reuseFailAlloc_2922_; 
v_reuseFailAlloc_2922_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2922_, 0, v___x_2916_);
lean_ctor_set(v_reuseFailAlloc_2922_, 1, v_k_2873_);
lean_ctor_set(v_reuseFailAlloc_2922_, 2, v_v_2874_);
lean_ctor_set(v_reuseFailAlloc_2922_, 3, v_r_2902_);
lean_ctor_set(v_reuseFailAlloc_2922_, 4, v_r_2876_);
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
lean_ctor_set(v___x_2896_, 2, v_v_2900_);
lean_ctor_set(v___x_2896_, 1, v_k_2899_);
lean_ctor_set(v___x_2896_, 0, v___x_2911_);
v___x_2920_ = v___x_2896_;
goto v_reusejp_2919_;
}
else
{
lean_object* v_reuseFailAlloc_2921_; 
v_reuseFailAlloc_2921_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2921_, 0, v___x_2911_);
lean_ctor_set(v_reuseFailAlloc_2921_, 1, v_k_2899_);
lean_ctor_set(v_reuseFailAlloc_2921_, 2, v_v_2900_);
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
v___jp_2923_:
{
lean_object* v___x_2925_; lean_object* v___x_2927_; 
v___x_2925_ = lean_nat_add(v___x_2910_, v___y_2924_);
lean_dec(v___y_2924_);
lean_dec(v___x_2910_);
if (v_isShared_2881_ == 0)
{
lean_ctor_set(v___x_2880_, 4, v_l_2901_);
lean_ctor_set(v___x_2880_, 3, v_tree_2883_);
lean_ctor_set(v___x_2880_, 2, v_v_2885_);
lean_ctor_set(v___x_2880_, 1, v_k_2884_);
lean_ctor_set(v___x_2880_, 0, v___x_2925_);
v___x_2927_ = v___x_2880_;
goto v_reusejp_2926_;
}
else
{
lean_object* v_reuseFailAlloc_2931_; 
v_reuseFailAlloc_2931_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2931_, 0, v___x_2925_);
lean_ctor_set(v_reuseFailAlloc_2931_, 1, v_k_2884_);
lean_ctor_set(v_reuseFailAlloc_2931_, 2, v_v_2885_);
lean_ctor_set(v_reuseFailAlloc_2931_, 3, v_tree_2883_);
lean_ctor_set(v_reuseFailAlloc_2931_, 4, v_l_2901_);
v___x_2927_ = v_reuseFailAlloc_2931_;
goto v_reusejp_2926_;
}
v_reusejp_2926_:
{
lean_object* v___x_2928_; 
v___x_2928_ = lean_nat_add(v___x_2877_, v_size_2903_);
if (lean_obj_tag(v_r_2902_) == 0)
{
lean_object* v_size_2929_; 
v_size_2929_ = lean_ctor_get(v_r_2902_, 0);
lean_inc(v_size_2929_);
v___y_2913_ = v___x_2927_;
v___y_2914_ = v___x_2928_;
v___y_2915_ = v_size_2929_;
goto v___jp_2912_;
}
else
{
lean_object* v___x_2930_; 
v___x_2930_ = lean_unsigned_to_nat(0u);
v___y_2913_ = v___x_2927_;
v___y_2914_ = v___x_2928_;
v___y_2915_ = v___x_2930_;
goto v___jp_2912_;
}
}
}
}
}
else
{
lean_object* v___x_2940_; lean_object* v___x_2941_; lean_object* v___x_2942_; lean_object* v___x_2944_; 
v___x_2940_ = lean_nat_add(v___x_2877_, v_size_2886_);
v___x_2941_ = lean_nat_add(v___x_2940_, v_size_2872_);
lean_dec(v_size_2872_);
v___x_2942_ = lean_nat_add(v___x_2940_, v_size_2898_);
lean_dec(v___x_2940_);
if (v_isShared_2897_ == 0)
{
lean_ctor_set(v___x_2896_, 4, v_l_2875_);
lean_ctor_set(v___x_2896_, 3, v_tree_2883_);
lean_ctor_set(v___x_2896_, 2, v_v_2885_);
lean_ctor_set(v___x_2896_, 1, v_k_2884_);
lean_ctor_set(v___x_2896_, 0, v___x_2942_);
v___x_2944_ = v___x_2896_;
goto v_reusejp_2943_;
}
else
{
lean_object* v_reuseFailAlloc_2948_; 
v_reuseFailAlloc_2948_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2948_, 0, v___x_2942_);
lean_ctor_set(v_reuseFailAlloc_2948_, 1, v_k_2884_);
lean_ctor_set(v_reuseFailAlloc_2948_, 2, v_v_2885_);
lean_ctor_set(v_reuseFailAlloc_2948_, 3, v_tree_2883_);
lean_ctor_set(v_reuseFailAlloc_2948_, 4, v_l_2875_);
v___x_2944_ = v_reuseFailAlloc_2948_;
goto v_reusejp_2943_;
}
v_reusejp_2943_:
{
lean_object* v___x_2946_; 
if (v_isShared_2881_ == 0)
{
lean_ctor_set(v___x_2880_, 4, v_r_2876_);
lean_ctor_set(v___x_2880_, 3, v___x_2944_);
lean_ctor_set(v___x_2880_, 2, v_v_2874_);
lean_ctor_set(v___x_2880_, 1, v_k_2873_);
lean_ctor_set(v___x_2880_, 0, v___x_2941_);
v___x_2946_ = v___x_2880_;
goto v_reusejp_2945_;
}
else
{
lean_object* v_reuseFailAlloc_2947_; 
v_reuseFailAlloc_2947_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2947_, 0, v___x_2941_);
lean_ctor_set(v_reuseFailAlloc_2947_, 1, v_k_2873_);
lean_ctor_set(v_reuseFailAlloc_2947_, 2, v_v_2874_);
lean_ctor_set(v_reuseFailAlloc_2947_, 3, v___x_2944_);
lean_ctor_set(v_reuseFailAlloc_2947_, 4, v_r_2876_);
v___x_2946_ = v_reuseFailAlloc_2947_;
goto v_reusejp_2945_;
}
v_reusejp_2945_:
{
return v___x_2946_;
}
}
}
}
}
}
else
{
lean_object* v___x_2956_; uint8_t v_isShared_2957_; uint8_t v_isSharedCheck_3008_; 
lean_inc(v_r_2876_);
lean_inc(v_v_2874_);
lean_inc(v_k_2873_);
lean_inc(v_size_2872_);
v_isSharedCheck_3008_ = !lean_is_exclusive(v_r_2688_);
if (v_isSharedCheck_3008_ == 0)
{
lean_object* v_unused_3009_; lean_object* v_unused_3010_; lean_object* v_unused_3011_; lean_object* v_unused_3012_; lean_object* v_unused_3013_; 
v_unused_3009_ = lean_ctor_get(v_r_2688_, 4);
lean_dec(v_unused_3009_);
v_unused_3010_ = lean_ctor_get(v_r_2688_, 3);
lean_dec(v_unused_3010_);
v_unused_3011_ = lean_ctor_get(v_r_2688_, 2);
lean_dec(v_unused_3011_);
v_unused_3012_ = lean_ctor_get(v_r_2688_, 1);
lean_dec(v_unused_3012_);
v_unused_3013_ = lean_ctor_get(v_r_2688_, 0);
lean_dec(v_unused_3013_);
v___x_2956_ = v_r_2688_;
v_isShared_2957_ = v_isSharedCheck_3008_;
goto v_resetjp_2955_;
}
else
{
lean_dec(v_r_2688_);
v___x_2956_ = lean_box(0);
v_isShared_2957_ = v_isSharedCheck_3008_;
goto v_resetjp_2955_;
}
v_resetjp_2955_:
{
if (lean_obj_tag(v_l_2875_) == 0)
{
if (lean_obj_tag(v_r_2876_) == 0)
{
lean_object* v_k_2958_; lean_object* v_v_2959_; lean_object* v_size_2960_; lean_object* v___x_2961_; lean_object* v___x_2962_; lean_object* v___x_2964_; 
lean_inc(v_tree_2883_);
v_k_2958_ = lean_ctor_get(v___x_2882_, 0);
lean_inc(v_k_2958_);
v_v_2959_ = lean_ctor_get(v___x_2882_, 1);
lean_inc(v_v_2959_);
lean_dec_ref(v___x_2882_);
v_size_2960_ = lean_ctor_get(v_l_2875_, 0);
v___x_2961_ = lean_nat_add(v___x_2877_, v_size_2872_);
lean_dec(v_size_2872_);
v___x_2962_ = lean_nat_add(v___x_2877_, v_size_2960_);
if (v_isShared_2957_ == 0)
{
lean_ctor_set(v___x_2956_, 4, v_l_2875_);
lean_ctor_set(v___x_2956_, 3, v_tree_2883_);
lean_ctor_set(v___x_2956_, 2, v_v_2959_);
lean_ctor_set(v___x_2956_, 1, v_k_2958_);
lean_ctor_set(v___x_2956_, 0, v___x_2962_);
v___x_2964_ = v___x_2956_;
goto v_reusejp_2963_;
}
else
{
lean_object* v_reuseFailAlloc_2968_; 
v_reuseFailAlloc_2968_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2968_, 0, v___x_2962_);
lean_ctor_set(v_reuseFailAlloc_2968_, 1, v_k_2958_);
lean_ctor_set(v_reuseFailAlloc_2968_, 2, v_v_2959_);
lean_ctor_set(v_reuseFailAlloc_2968_, 3, v_tree_2883_);
lean_ctor_set(v_reuseFailAlloc_2968_, 4, v_l_2875_);
v___x_2964_ = v_reuseFailAlloc_2968_;
goto v_reusejp_2963_;
}
v_reusejp_2963_:
{
lean_object* v___x_2966_; 
if (v_isShared_2881_ == 0)
{
lean_ctor_set(v___x_2880_, 4, v_r_2876_);
lean_ctor_set(v___x_2880_, 3, v___x_2964_);
lean_ctor_set(v___x_2880_, 2, v_v_2874_);
lean_ctor_set(v___x_2880_, 1, v_k_2873_);
lean_ctor_set(v___x_2880_, 0, v___x_2961_);
v___x_2966_ = v___x_2880_;
goto v_reusejp_2965_;
}
else
{
lean_object* v_reuseFailAlloc_2967_; 
v_reuseFailAlloc_2967_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2967_, 0, v___x_2961_);
lean_ctor_set(v_reuseFailAlloc_2967_, 1, v_k_2873_);
lean_ctor_set(v_reuseFailAlloc_2967_, 2, v_v_2874_);
lean_ctor_set(v_reuseFailAlloc_2967_, 3, v___x_2964_);
lean_ctor_set(v_reuseFailAlloc_2967_, 4, v_r_2876_);
v___x_2966_ = v_reuseFailAlloc_2967_;
goto v_reusejp_2965_;
}
v_reusejp_2965_:
{
return v___x_2966_;
}
}
}
else
{
lean_object* v_k_2969_; lean_object* v_v_2970_; lean_object* v_k_2971_; lean_object* v_v_2972_; lean_object* v___x_2974_; uint8_t v_isShared_2975_; uint8_t v_isSharedCheck_2986_; 
lean_dec(v_size_2872_);
v_k_2969_ = lean_ctor_get(v___x_2882_, 0);
lean_inc(v_k_2969_);
v_v_2970_ = lean_ctor_get(v___x_2882_, 1);
lean_inc(v_v_2970_);
lean_dec_ref(v___x_2882_);
v_k_2971_ = lean_ctor_get(v_l_2875_, 1);
v_v_2972_ = lean_ctor_get(v_l_2875_, 2);
v_isSharedCheck_2986_ = !lean_is_exclusive(v_l_2875_);
if (v_isSharedCheck_2986_ == 0)
{
lean_object* v_unused_2987_; lean_object* v_unused_2988_; lean_object* v_unused_2989_; 
v_unused_2987_ = lean_ctor_get(v_l_2875_, 4);
lean_dec(v_unused_2987_);
v_unused_2988_ = lean_ctor_get(v_l_2875_, 3);
lean_dec(v_unused_2988_);
v_unused_2989_ = lean_ctor_get(v_l_2875_, 0);
lean_dec(v_unused_2989_);
v___x_2974_ = v_l_2875_;
v_isShared_2975_ = v_isSharedCheck_2986_;
goto v_resetjp_2973_;
}
else
{
lean_inc(v_v_2972_);
lean_inc(v_k_2971_);
lean_dec(v_l_2875_);
v___x_2974_ = lean_box(0);
v_isShared_2975_ = v_isSharedCheck_2986_;
goto v_resetjp_2973_;
}
v_resetjp_2973_:
{
lean_object* v___x_2976_; lean_object* v___x_2978_; 
v___x_2976_ = lean_unsigned_to_nat(3u);
if (v_isShared_2975_ == 0)
{
lean_ctor_set(v___x_2974_, 4, v_r_2876_);
lean_ctor_set(v___x_2974_, 3, v_r_2876_);
lean_ctor_set(v___x_2974_, 2, v_v_2970_);
lean_ctor_set(v___x_2974_, 1, v_k_2969_);
lean_ctor_set(v___x_2974_, 0, v___x_2877_);
v___x_2978_ = v___x_2974_;
goto v_reusejp_2977_;
}
else
{
lean_object* v_reuseFailAlloc_2985_; 
v_reuseFailAlloc_2985_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2985_, 0, v___x_2877_);
lean_ctor_set(v_reuseFailAlloc_2985_, 1, v_k_2969_);
lean_ctor_set(v_reuseFailAlloc_2985_, 2, v_v_2970_);
lean_ctor_set(v_reuseFailAlloc_2985_, 3, v_r_2876_);
lean_ctor_set(v_reuseFailAlloc_2985_, 4, v_r_2876_);
v___x_2978_ = v_reuseFailAlloc_2985_;
goto v_reusejp_2977_;
}
v_reusejp_2977_:
{
lean_object* v___x_2980_; 
if (v_isShared_2957_ == 0)
{
lean_ctor_set(v___x_2956_, 3, v_r_2876_);
lean_ctor_set(v___x_2956_, 0, v___x_2877_);
v___x_2980_ = v___x_2956_;
goto v_reusejp_2979_;
}
else
{
lean_object* v_reuseFailAlloc_2984_; 
v_reuseFailAlloc_2984_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2984_, 0, v___x_2877_);
lean_ctor_set(v_reuseFailAlloc_2984_, 1, v_k_2873_);
lean_ctor_set(v_reuseFailAlloc_2984_, 2, v_v_2874_);
lean_ctor_set(v_reuseFailAlloc_2984_, 3, v_r_2876_);
lean_ctor_set(v_reuseFailAlloc_2984_, 4, v_r_2876_);
v___x_2980_ = v_reuseFailAlloc_2984_;
goto v_reusejp_2979_;
}
v_reusejp_2979_:
{
lean_object* v___x_2982_; 
if (v_isShared_2881_ == 0)
{
lean_ctor_set(v___x_2880_, 4, v___x_2980_);
lean_ctor_set(v___x_2880_, 3, v___x_2978_);
lean_ctor_set(v___x_2880_, 2, v_v_2972_);
lean_ctor_set(v___x_2880_, 1, v_k_2971_);
lean_ctor_set(v___x_2880_, 0, v___x_2976_);
v___x_2982_ = v___x_2880_;
goto v_reusejp_2981_;
}
else
{
lean_object* v_reuseFailAlloc_2983_; 
v_reuseFailAlloc_2983_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2983_, 0, v___x_2976_);
lean_ctor_set(v_reuseFailAlloc_2983_, 1, v_k_2971_);
lean_ctor_set(v_reuseFailAlloc_2983_, 2, v_v_2972_);
lean_ctor_set(v_reuseFailAlloc_2983_, 3, v___x_2978_);
lean_ctor_set(v_reuseFailAlloc_2983_, 4, v___x_2980_);
v___x_2982_ = v_reuseFailAlloc_2983_;
goto v_reusejp_2981_;
}
v_reusejp_2981_:
{
return v___x_2982_;
}
}
}
}
}
}
else
{
if (lean_obj_tag(v_r_2876_) == 0)
{
lean_object* v_k_2990_; lean_object* v_v_2991_; lean_object* v___x_2992_; lean_object* v___x_2994_; 
lean_dec(v_size_2872_);
v_k_2990_ = lean_ctor_get(v___x_2882_, 0);
lean_inc(v_k_2990_);
v_v_2991_ = lean_ctor_get(v___x_2882_, 1);
lean_inc(v_v_2991_);
lean_dec_ref(v___x_2882_);
v___x_2992_ = lean_unsigned_to_nat(3u);
if (v_isShared_2957_ == 0)
{
lean_ctor_set(v___x_2956_, 4, v_l_2875_);
lean_ctor_set(v___x_2956_, 2, v_v_2991_);
lean_ctor_set(v___x_2956_, 1, v_k_2990_);
lean_ctor_set(v___x_2956_, 0, v___x_2877_);
v___x_2994_ = v___x_2956_;
goto v_reusejp_2993_;
}
else
{
lean_object* v_reuseFailAlloc_2998_; 
v_reuseFailAlloc_2998_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2998_, 0, v___x_2877_);
lean_ctor_set(v_reuseFailAlloc_2998_, 1, v_k_2990_);
lean_ctor_set(v_reuseFailAlloc_2998_, 2, v_v_2991_);
lean_ctor_set(v_reuseFailAlloc_2998_, 3, v_l_2875_);
lean_ctor_set(v_reuseFailAlloc_2998_, 4, v_l_2875_);
v___x_2994_ = v_reuseFailAlloc_2998_;
goto v_reusejp_2993_;
}
v_reusejp_2993_:
{
lean_object* v___x_2996_; 
if (v_isShared_2881_ == 0)
{
lean_ctor_set(v___x_2880_, 4, v_r_2876_);
lean_ctor_set(v___x_2880_, 3, v___x_2994_);
lean_ctor_set(v___x_2880_, 2, v_v_2874_);
lean_ctor_set(v___x_2880_, 1, v_k_2873_);
lean_ctor_set(v___x_2880_, 0, v___x_2992_);
v___x_2996_ = v___x_2880_;
goto v_reusejp_2995_;
}
else
{
lean_object* v_reuseFailAlloc_2997_; 
v_reuseFailAlloc_2997_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2997_, 0, v___x_2992_);
lean_ctor_set(v_reuseFailAlloc_2997_, 1, v_k_2873_);
lean_ctor_set(v_reuseFailAlloc_2997_, 2, v_v_2874_);
lean_ctor_set(v_reuseFailAlloc_2997_, 3, v___x_2994_);
lean_ctor_set(v_reuseFailAlloc_2997_, 4, v_r_2876_);
v___x_2996_ = v_reuseFailAlloc_2997_;
goto v_reusejp_2995_;
}
v_reusejp_2995_:
{
return v___x_2996_;
}
}
}
else
{
lean_object* v_k_2999_; lean_object* v_v_3000_; lean_object* v___x_3002_; 
v_k_2999_ = lean_ctor_get(v___x_2882_, 0);
lean_inc(v_k_2999_);
v_v_3000_ = lean_ctor_get(v___x_2882_, 1);
lean_inc(v_v_3000_);
lean_dec_ref(v___x_2882_);
if (v_isShared_2957_ == 0)
{
lean_ctor_set(v___x_2956_, 3, v_r_2876_);
v___x_3002_ = v___x_2956_;
goto v_reusejp_3001_;
}
else
{
lean_object* v_reuseFailAlloc_3007_; 
v_reuseFailAlloc_3007_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3007_, 0, v_size_2872_);
lean_ctor_set(v_reuseFailAlloc_3007_, 1, v_k_2873_);
lean_ctor_set(v_reuseFailAlloc_3007_, 2, v_v_2874_);
lean_ctor_set(v_reuseFailAlloc_3007_, 3, v_r_2876_);
lean_ctor_set(v_reuseFailAlloc_3007_, 4, v_r_2876_);
v___x_3002_ = v_reuseFailAlloc_3007_;
goto v_reusejp_3001_;
}
v_reusejp_3001_:
{
lean_object* v___x_3003_; lean_object* v___x_3005_; 
v___x_3003_ = lean_unsigned_to_nat(2u);
if (v_isShared_2881_ == 0)
{
lean_ctor_set(v___x_2880_, 4, v___x_3002_);
lean_ctor_set(v___x_2880_, 3, v_r_2876_);
lean_ctor_set(v___x_2880_, 2, v_v_3000_);
lean_ctor_set(v___x_2880_, 1, v_k_2999_);
lean_ctor_set(v___x_2880_, 0, v___x_3003_);
v___x_3005_ = v___x_2880_;
goto v_reusejp_3004_;
}
else
{
lean_object* v_reuseFailAlloc_3006_; 
v_reuseFailAlloc_3006_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3006_, 0, v___x_3003_);
lean_ctor_set(v_reuseFailAlloc_3006_, 1, v_k_2999_);
lean_ctor_set(v_reuseFailAlloc_3006_, 2, v_v_3000_);
lean_ctor_set(v_reuseFailAlloc_3006_, 3, v_r_2876_);
lean_ctor_set(v_reuseFailAlloc_3006_, 4, v___x_3002_);
v___x_3005_ = v_reuseFailAlloc_3006_;
goto v_reusejp_3004_;
}
v_reusejp_3004_:
{
return v___x_3005_;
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
lean_object* v___x_3021_; uint8_t v_isShared_3022_; uint8_t v_isSharedCheck_3172_; 
lean_inc(v_r_2876_);
lean_inc(v_v_2874_);
lean_inc(v_k_2873_);
v_isSharedCheck_3172_ = !lean_is_exclusive(v_r_2688_);
if (v_isSharedCheck_3172_ == 0)
{
lean_object* v_unused_3173_; lean_object* v_unused_3174_; lean_object* v_unused_3175_; lean_object* v_unused_3176_; lean_object* v_unused_3177_; 
v_unused_3173_ = lean_ctor_get(v_r_2688_, 4);
lean_dec(v_unused_3173_);
v_unused_3174_ = lean_ctor_get(v_r_2688_, 3);
lean_dec(v_unused_3174_);
v_unused_3175_ = lean_ctor_get(v_r_2688_, 2);
lean_dec(v_unused_3175_);
v_unused_3176_ = lean_ctor_get(v_r_2688_, 1);
lean_dec(v_unused_3176_);
v_unused_3177_ = lean_ctor_get(v_r_2688_, 0);
lean_dec(v_unused_3177_);
v___x_3021_ = v_r_2688_;
v_isShared_3022_ = v_isSharedCheck_3172_;
goto v_resetjp_3020_;
}
else
{
lean_dec(v_r_2688_);
v___x_3021_ = lean_box(0);
v_isShared_3022_ = v_isSharedCheck_3172_;
goto v_resetjp_3020_;
}
v_resetjp_3020_:
{
lean_object* v___x_3023_; lean_object* v_tree_3024_; 
v___x_3023_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_2873_, v_v_2874_, v_l_2875_, v_r_2876_);
v_tree_3024_ = lean_ctor_get(v___x_3023_, 2);
lean_inc(v_tree_3024_);
if (lean_obj_tag(v_tree_3024_) == 0)
{
lean_object* v_k_3025_; lean_object* v_v_3026_; lean_object* v_size_3027_; lean_object* v___x_3028_; lean_object* v___x_3029_; uint8_t v___x_3030_; 
v_k_3025_ = lean_ctor_get(v___x_3023_, 0);
lean_inc(v_k_3025_);
v_v_3026_ = lean_ctor_get(v___x_3023_, 1);
lean_inc(v_v_3026_);
lean_dec_ref(v___x_3023_);
v_size_3027_ = lean_ctor_get(v_tree_3024_, 0);
v___x_3028_ = lean_unsigned_to_nat(3u);
v___x_3029_ = lean_nat_mul(v___x_3028_, v_size_3027_);
v___x_3030_ = lean_nat_dec_lt(v___x_3029_, v_size_2867_);
lean_dec(v___x_3029_);
if (v___x_3030_ == 0)
{
lean_object* v___x_3031_; lean_object* v___x_3032_; lean_object* v___x_3034_; 
lean_dec(v_r_2871_);
v___x_3031_ = lean_nat_add(v___x_2877_, v_size_2867_);
v___x_3032_ = lean_nat_add(v___x_3031_, v_size_3027_);
lean_dec(v___x_3031_);
if (v_isShared_3022_ == 0)
{
lean_ctor_set(v___x_3021_, 4, v_tree_3024_);
lean_ctor_set(v___x_3021_, 3, v_l_2687_);
lean_ctor_set(v___x_3021_, 2, v_v_3026_);
lean_ctor_set(v___x_3021_, 1, v_k_3025_);
lean_ctor_set(v___x_3021_, 0, v___x_3032_);
v___x_3034_ = v___x_3021_;
goto v_reusejp_3033_;
}
else
{
lean_object* v_reuseFailAlloc_3035_; 
v_reuseFailAlloc_3035_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3035_, 0, v___x_3032_);
lean_ctor_set(v_reuseFailAlloc_3035_, 1, v_k_3025_);
lean_ctor_set(v_reuseFailAlloc_3035_, 2, v_v_3026_);
lean_ctor_set(v_reuseFailAlloc_3035_, 3, v_l_2687_);
lean_ctor_set(v_reuseFailAlloc_3035_, 4, v_tree_3024_);
v___x_3034_ = v_reuseFailAlloc_3035_;
goto v_reusejp_3033_;
}
v_reusejp_3033_:
{
return v___x_3034_;
}
}
else
{
lean_object* v___x_3037_; uint8_t v_isShared_3038_; uint8_t v_isSharedCheck_3101_; 
lean_inc(v_l_2870_);
lean_inc(v_v_2869_);
lean_inc(v_k_2868_);
lean_inc(v_size_2867_);
v_isSharedCheck_3101_ = !lean_is_exclusive(v_l_2687_);
if (v_isSharedCheck_3101_ == 0)
{
lean_object* v_unused_3102_; lean_object* v_unused_3103_; lean_object* v_unused_3104_; lean_object* v_unused_3105_; lean_object* v_unused_3106_; 
v_unused_3102_ = lean_ctor_get(v_l_2687_, 4);
lean_dec(v_unused_3102_);
v_unused_3103_ = lean_ctor_get(v_l_2687_, 3);
lean_dec(v_unused_3103_);
v_unused_3104_ = lean_ctor_get(v_l_2687_, 2);
lean_dec(v_unused_3104_);
v_unused_3105_ = lean_ctor_get(v_l_2687_, 1);
lean_dec(v_unused_3105_);
v_unused_3106_ = lean_ctor_get(v_l_2687_, 0);
lean_dec(v_unused_3106_);
v___x_3037_ = v_l_2687_;
v_isShared_3038_ = v_isSharedCheck_3101_;
goto v_resetjp_3036_;
}
else
{
lean_dec(v_l_2687_);
v___x_3037_ = lean_box(0);
v_isShared_3038_ = v_isSharedCheck_3101_;
goto v_resetjp_3036_;
}
v_resetjp_3036_:
{
lean_object* v_size_3039_; lean_object* v_size_3040_; lean_object* v_k_3041_; lean_object* v_v_3042_; lean_object* v_l_3043_; lean_object* v_r_3044_; lean_object* v___x_3045_; lean_object* v___x_3046_; uint8_t v___x_3047_; 
v_size_3039_ = lean_ctor_get(v_l_2870_, 0);
v_size_3040_ = lean_ctor_get(v_r_2871_, 0);
v_k_3041_ = lean_ctor_get(v_r_2871_, 1);
v_v_3042_ = lean_ctor_get(v_r_2871_, 2);
v_l_3043_ = lean_ctor_get(v_r_2871_, 3);
v_r_3044_ = lean_ctor_get(v_r_2871_, 4);
v___x_3045_ = lean_unsigned_to_nat(2u);
v___x_3046_ = lean_nat_mul(v___x_3045_, v_size_3039_);
v___x_3047_ = lean_nat_dec_lt(v_size_3040_, v___x_3046_);
lean_dec(v___x_3046_);
if (v___x_3047_ == 0)
{
lean_object* v___x_3049_; uint8_t v_isShared_3050_; uint8_t v_isSharedCheck_3085_; 
lean_inc(v_r_3044_);
lean_inc(v_l_3043_);
lean_inc(v_v_3042_);
lean_inc(v_k_3041_);
lean_del_object(v___x_3037_);
v_isSharedCheck_3085_ = !lean_is_exclusive(v_r_2871_);
if (v_isSharedCheck_3085_ == 0)
{
lean_object* v_unused_3086_; lean_object* v_unused_3087_; lean_object* v_unused_3088_; lean_object* v_unused_3089_; lean_object* v_unused_3090_; 
v_unused_3086_ = lean_ctor_get(v_r_2871_, 4);
lean_dec(v_unused_3086_);
v_unused_3087_ = lean_ctor_get(v_r_2871_, 3);
lean_dec(v_unused_3087_);
v_unused_3088_ = lean_ctor_get(v_r_2871_, 2);
lean_dec(v_unused_3088_);
v_unused_3089_ = lean_ctor_get(v_r_2871_, 1);
lean_dec(v_unused_3089_);
v_unused_3090_ = lean_ctor_get(v_r_2871_, 0);
lean_dec(v_unused_3090_);
v___x_3049_ = v_r_2871_;
v_isShared_3050_ = v_isSharedCheck_3085_;
goto v_resetjp_3048_;
}
else
{
lean_dec(v_r_2871_);
v___x_3049_ = lean_box(0);
v_isShared_3050_ = v_isSharedCheck_3085_;
goto v_resetjp_3048_;
}
v_resetjp_3048_:
{
lean_object* v___x_3051_; lean_object* v___x_3052_; lean_object* v___y_3054_; lean_object* v___y_3055_; lean_object* v___y_3056_; lean_object* v___x_3073_; lean_object* v___y_3075_; 
v___x_3051_ = lean_nat_add(v___x_2877_, v_size_2867_);
lean_dec(v_size_2867_);
v___x_3052_ = lean_nat_add(v___x_3051_, v_size_3027_);
lean_dec(v___x_3051_);
v___x_3073_ = lean_nat_add(v___x_2877_, v_size_3039_);
if (lean_obj_tag(v_l_3043_) == 0)
{
lean_object* v_size_3083_; 
v_size_3083_ = lean_ctor_get(v_l_3043_, 0);
lean_inc(v_size_3083_);
v___y_3075_ = v_size_3083_;
goto v___jp_3074_;
}
else
{
lean_object* v___x_3084_; 
v___x_3084_ = lean_unsigned_to_nat(0u);
v___y_3075_ = v___x_3084_;
goto v___jp_3074_;
}
v___jp_3053_:
{
lean_object* v___x_3057_; lean_object* v___x_3059_; 
v___x_3057_ = lean_nat_add(v___y_3055_, v___y_3056_);
lean_dec(v___y_3056_);
lean_dec(v___y_3055_);
lean_inc_ref(v_tree_3024_);
if (v_isShared_3050_ == 0)
{
lean_ctor_set(v___x_3049_, 4, v_tree_3024_);
lean_ctor_set(v___x_3049_, 3, v_r_3044_);
lean_ctor_set(v___x_3049_, 2, v_v_3026_);
lean_ctor_set(v___x_3049_, 1, v_k_3025_);
lean_ctor_set(v___x_3049_, 0, v___x_3057_);
v___x_3059_ = v___x_3049_;
goto v_reusejp_3058_;
}
else
{
lean_object* v_reuseFailAlloc_3072_; 
v_reuseFailAlloc_3072_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3072_, 0, v___x_3057_);
lean_ctor_set(v_reuseFailAlloc_3072_, 1, v_k_3025_);
lean_ctor_set(v_reuseFailAlloc_3072_, 2, v_v_3026_);
lean_ctor_set(v_reuseFailAlloc_3072_, 3, v_r_3044_);
lean_ctor_set(v_reuseFailAlloc_3072_, 4, v_tree_3024_);
v___x_3059_ = v_reuseFailAlloc_3072_;
goto v_reusejp_3058_;
}
v_reusejp_3058_:
{
lean_object* v___x_3061_; uint8_t v_isShared_3062_; uint8_t v_isSharedCheck_3066_; 
v_isSharedCheck_3066_ = !lean_is_exclusive(v_tree_3024_);
if (v_isSharedCheck_3066_ == 0)
{
lean_object* v_unused_3067_; lean_object* v_unused_3068_; lean_object* v_unused_3069_; lean_object* v_unused_3070_; lean_object* v_unused_3071_; 
v_unused_3067_ = lean_ctor_get(v_tree_3024_, 4);
lean_dec(v_unused_3067_);
v_unused_3068_ = lean_ctor_get(v_tree_3024_, 3);
lean_dec(v_unused_3068_);
v_unused_3069_ = lean_ctor_get(v_tree_3024_, 2);
lean_dec(v_unused_3069_);
v_unused_3070_ = lean_ctor_get(v_tree_3024_, 1);
lean_dec(v_unused_3070_);
v_unused_3071_ = lean_ctor_get(v_tree_3024_, 0);
lean_dec(v_unused_3071_);
v___x_3061_ = v_tree_3024_;
v_isShared_3062_ = v_isSharedCheck_3066_;
goto v_resetjp_3060_;
}
else
{
lean_dec(v_tree_3024_);
v___x_3061_ = lean_box(0);
v_isShared_3062_ = v_isSharedCheck_3066_;
goto v_resetjp_3060_;
}
v_resetjp_3060_:
{
lean_object* v___x_3064_; 
if (v_isShared_3062_ == 0)
{
lean_ctor_set(v___x_3061_, 4, v___x_3059_);
lean_ctor_set(v___x_3061_, 3, v___y_3054_);
lean_ctor_set(v___x_3061_, 2, v_v_3042_);
lean_ctor_set(v___x_3061_, 1, v_k_3041_);
lean_ctor_set(v___x_3061_, 0, v___x_3052_);
v___x_3064_ = v___x_3061_;
goto v_reusejp_3063_;
}
else
{
lean_object* v_reuseFailAlloc_3065_; 
v_reuseFailAlloc_3065_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3065_, 0, v___x_3052_);
lean_ctor_set(v_reuseFailAlloc_3065_, 1, v_k_3041_);
lean_ctor_set(v_reuseFailAlloc_3065_, 2, v_v_3042_);
lean_ctor_set(v_reuseFailAlloc_3065_, 3, v___y_3054_);
lean_ctor_set(v_reuseFailAlloc_3065_, 4, v___x_3059_);
v___x_3064_ = v_reuseFailAlloc_3065_;
goto v_reusejp_3063_;
}
v_reusejp_3063_:
{
return v___x_3064_;
}
}
}
}
v___jp_3074_:
{
lean_object* v___x_3076_; lean_object* v___x_3078_; 
v___x_3076_ = lean_nat_add(v___x_3073_, v___y_3075_);
lean_dec(v___y_3075_);
lean_dec(v___x_3073_);
if (v_isShared_3022_ == 0)
{
lean_ctor_set(v___x_3021_, 4, v_l_3043_);
lean_ctor_set(v___x_3021_, 3, v_l_2870_);
lean_ctor_set(v___x_3021_, 2, v_v_2869_);
lean_ctor_set(v___x_3021_, 1, v_k_2868_);
lean_ctor_set(v___x_3021_, 0, v___x_3076_);
v___x_3078_ = v___x_3021_;
goto v_reusejp_3077_;
}
else
{
lean_object* v_reuseFailAlloc_3082_; 
v_reuseFailAlloc_3082_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3082_, 0, v___x_3076_);
lean_ctor_set(v_reuseFailAlloc_3082_, 1, v_k_2868_);
lean_ctor_set(v_reuseFailAlloc_3082_, 2, v_v_2869_);
lean_ctor_set(v_reuseFailAlloc_3082_, 3, v_l_2870_);
lean_ctor_set(v_reuseFailAlloc_3082_, 4, v_l_3043_);
v___x_3078_ = v_reuseFailAlloc_3082_;
goto v_reusejp_3077_;
}
v_reusejp_3077_:
{
lean_object* v___x_3079_; 
v___x_3079_ = lean_nat_add(v___x_2877_, v_size_3027_);
if (lean_obj_tag(v_r_3044_) == 0)
{
lean_object* v_size_3080_; 
v_size_3080_ = lean_ctor_get(v_r_3044_, 0);
lean_inc(v_size_3080_);
v___y_3054_ = v___x_3078_;
v___y_3055_ = v___x_3079_;
v___y_3056_ = v_size_3080_;
goto v___jp_3053_;
}
else
{
lean_object* v___x_3081_; 
v___x_3081_ = lean_unsigned_to_nat(0u);
v___y_3054_ = v___x_3078_;
v___y_3055_ = v___x_3079_;
v___y_3056_ = v___x_3081_;
goto v___jp_3053_;
}
}
}
}
}
else
{
lean_object* v___x_3091_; lean_object* v___x_3092_; lean_object* v___x_3093_; lean_object* v___x_3094_; lean_object* v___x_3096_; 
v___x_3091_ = lean_nat_add(v___x_2877_, v_size_2867_);
lean_dec(v_size_2867_);
v___x_3092_ = lean_nat_add(v___x_3091_, v_size_3027_);
lean_dec(v___x_3091_);
v___x_3093_ = lean_nat_add(v___x_2877_, v_size_3027_);
v___x_3094_ = lean_nat_add(v___x_3093_, v_size_3040_);
lean_dec(v___x_3093_);
if (v_isShared_3022_ == 0)
{
lean_ctor_set(v___x_3021_, 4, v_tree_3024_);
lean_ctor_set(v___x_3021_, 3, v_r_2871_);
lean_ctor_set(v___x_3021_, 2, v_v_3026_);
lean_ctor_set(v___x_3021_, 1, v_k_3025_);
lean_ctor_set(v___x_3021_, 0, v___x_3094_);
v___x_3096_ = v___x_3021_;
goto v_reusejp_3095_;
}
else
{
lean_object* v_reuseFailAlloc_3100_; 
v_reuseFailAlloc_3100_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3100_, 0, v___x_3094_);
lean_ctor_set(v_reuseFailAlloc_3100_, 1, v_k_3025_);
lean_ctor_set(v_reuseFailAlloc_3100_, 2, v_v_3026_);
lean_ctor_set(v_reuseFailAlloc_3100_, 3, v_r_2871_);
lean_ctor_set(v_reuseFailAlloc_3100_, 4, v_tree_3024_);
v___x_3096_ = v_reuseFailAlloc_3100_;
goto v_reusejp_3095_;
}
v_reusejp_3095_:
{
lean_object* v___x_3098_; 
if (v_isShared_3038_ == 0)
{
lean_ctor_set(v___x_3037_, 4, v___x_3096_);
lean_ctor_set(v___x_3037_, 0, v___x_3092_);
v___x_3098_ = v___x_3037_;
goto v_reusejp_3097_;
}
else
{
lean_object* v_reuseFailAlloc_3099_; 
v_reuseFailAlloc_3099_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3099_, 0, v___x_3092_);
lean_ctor_set(v_reuseFailAlloc_3099_, 1, v_k_2868_);
lean_ctor_set(v_reuseFailAlloc_3099_, 2, v_v_2869_);
lean_ctor_set(v_reuseFailAlloc_3099_, 3, v_l_2870_);
lean_ctor_set(v_reuseFailAlloc_3099_, 4, v___x_3096_);
v___x_3098_ = v_reuseFailAlloc_3099_;
goto v_reusejp_3097_;
}
v_reusejp_3097_:
{
return v___x_3098_;
}
}
}
}
}
}
else
{
if (lean_obj_tag(v_l_2870_) == 0)
{
lean_object* v___x_3108_; uint8_t v_isShared_3109_; uint8_t v_isSharedCheck_3130_; 
lean_inc_ref(v_l_2870_);
lean_inc(v_v_2869_);
lean_inc(v_k_2868_);
lean_inc(v_size_2867_);
v_isSharedCheck_3130_ = !lean_is_exclusive(v_l_2687_);
if (v_isSharedCheck_3130_ == 0)
{
lean_object* v_unused_3131_; lean_object* v_unused_3132_; lean_object* v_unused_3133_; lean_object* v_unused_3134_; lean_object* v_unused_3135_; 
v_unused_3131_ = lean_ctor_get(v_l_2687_, 4);
lean_dec(v_unused_3131_);
v_unused_3132_ = lean_ctor_get(v_l_2687_, 3);
lean_dec(v_unused_3132_);
v_unused_3133_ = lean_ctor_get(v_l_2687_, 2);
lean_dec(v_unused_3133_);
v_unused_3134_ = lean_ctor_get(v_l_2687_, 1);
lean_dec(v_unused_3134_);
v_unused_3135_ = lean_ctor_get(v_l_2687_, 0);
lean_dec(v_unused_3135_);
v___x_3108_ = v_l_2687_;
v_isShared_3109_ = v_isSharedCheck_3130_;
goto v_resetjp_3107_;
}
else
{
lean_dec(v_l_2687_);
v___x_3108_ = lean_box(0);
v_isShared_3109_ = v_isSharedCheck_3130_;
goto v_resetjp_3107_;
}
v_resetjp_3107_:
{
if (lean_obj_tag(v_r_2871_) == 0)
{
lean_object* v_k_3110_; lean_object* v_v_3111_; lean_object* v_size_3112_; lean_object* v___x_3113_; lean_object* v___x_3114_; lean_object* v___x_3116_; 
v_k_3110_ = lean_ctor_get(v___x_3023_, 0);
lean_inc(v_k_3110_);
v_v_3111_ = lean_ctor_get(v___x_3023_, 1);
lean_inc(v_v_3111_);
lean_dec_ref(v___x_3023_);
v_size_3112_ = lean_ctor_get(v_r_2871_, 0);
v___x_3113_ = lean_nat_add(v___x_2877_, v_size_2867_);
lean_dec(v_size_2867_);
v___x_3114_ = lean_nat_add(v___x_2877_, v_size_3112_);
if (v_isShared_3022_ == 0)
{
lean_ctor_set(v___x_3021_, 4, v_tree_3024_);
lean_ctor_set(v___x_3021_, 3, v_r_2871_);
lean_ctor_set(v___x_3021_, 2, v_v_3111_);
lean_ctor_set(v___x_3021_, 1, v_k_3110_);
lean_ctor_set(v___x_3021_, 0, v___x_3114_);
v___x_3116_ = v___x_3021_;
goto v_reusejp_3115_;
}
else
{
lean_object* v_reuseFailAlloc_3120_; 
v_reuseFailAlloc_3120_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3120_, 0, v___x_3114_);
lean_ctor_set(v_reuseFailAlloc_3120_, 1, v_k_3110_);
lean_ctor_set(v_reuseFailAlloc_3120_, 2, v_v_3111_);
lean_ctor_set(v_reuseFailAlloc_3120_, 3, v_r_2871_);
lean_ctor_set(v_reuseFailAlloc_3120_, 4, v_tree_3024_);
v___x_3116_ = v_reuseFailAlloc_3120_;
goto v_reusejp_3115_;
}
v_reusejp_3115_:
{
lean_object* v___x_3118_; 
if (v_isShared_3109_ == 0)
{
lean_ctor_set(v___x_3108_, 4, v___x_3116_);
lean_ctor_set(v___x_3108_, 0, v___x_3113_);
v___x_3118_ = v___x_3108_;
goto v_reusejp_3117_;
}
else
{
lean_object* v_reuseFailAlloc_3119_; 
v_reuseFailAlloc_3119_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3119_, 0, v___x_3113_);
lean_ctor_set(v_reuseFailAlloc_3119_, 1, v_k_2868_);
lean_ctor_set(v_reuseFailAlloc_3119_, 2, v_v_2869_);
lean_ctor_set(v_reuseFailAlloc_3119_, 3, v_l_2870_);
lean_ctor_set(v_reuseFailAlloc_3119_, 4, v___x_3116_);
v___x_3118_ = v_reuseFailAlloc_3119_;
goto v_reusejp_3117_;
}
v_reusejp_3117_:
{
return v___x_3118_;
}
}
}
else
{
lean_object* v_k_3121_; lean_object* v_v_3122_; lean_object* v___x_3123_; lean_object* v___x_3125_; 
lean_dec(v_size_2867_);
v_k_3121_ = lean_ctor_get(v___x_3023_, 0);
lean_inc(v_k_3121_);
v_v_3122_ = lean_ctor_get(v___x_3023_, 1);
lean_inc(v_v_3122_);
lean_dec_ref(v___x_3023_);
v___x_3123_ = lean_unsigned_to_nat(3u);
if (v_isShared_3022_ == 0)
{
lean_ctor_set(v___x_3021_, 4, v_r_2871_);
lean_ctor_set(v___x_3021_, 3, v_r_2871_);
lean_ctor_set(v___x_3021_, 2, v_v_3122_);
lean_ctor_set(v___x_3021_, 1, v_k_3121_);
lean_ctor_set(v___x_3021_, 0, v___x_2877_);
v___x_3125_ = v___x_3021_;
goto v_reusejp_3124_;
}
else
{
lean_object* v_reuseFailAlloc_3129_; 
v_reuseFailAlloc_3129_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3129_, 0, v___x_2877_);
lean_ctor_set(v_reuseFailAlloc_3129_, 1, v_k_3121_);
lean_ctor_set(v_reuseFailAlloc_3129_, 2, v_v_3122_);
lean_ctor_set(v_reuseFailAlloc_3129_, 3, v_r_2871_);
lean_ctor_set(v_reuseFailAlloc_3129_, 4, v_r_2871_);
v___x_3125_ = v_reuseFailAlloc_3129_;
goto v_reusejp_3124_;
}
v_reusejp_3124_:
{
lean_object* v___x_3127_; 
if (v_isShared_3109_ == 0)
{
lean_ctor_set(v___x_3108_, 4, v___x_3125_);
lean_ctor_set(v___x_3108_, 0, v___x_3123_);
v___x_3127_ = v___x_3108_;
goto v_reusejp_3126_;
}
else
{
lean_object* v_reuseFailAlloc_3128_; 
v_reuseFailAlloc_3128_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3128_, 0, v___x_3123_);
lean_ctor_set(v_reuseFailAlloc_3128_, 1, v_k_2868_);
lean_ctor_set(v_reuseFailAlloc_3128_, 2, v_v_2869_);
lean_ctor_set(v_reuseFailAlloc_3128_, 3, v_l_2870_);
lean_ctor_set(v_reuseFailAlloc_3128_, 4, v___x_3125_);
v___x_3127_ = v_reuseFailAlloc_3128_;
goto v_reusejp_3126_;
}
v_reusejp_3126_:
{
return v___x_3127_;
}
}
}
}
}
else
{
if (lean_obj_tag(v_r_2871_) == 0)
{
lean_object* v___x_3137_; uint8_t v_isShared_3138_; uint8_t v_isSharedCheck_3160_; 
lean_inc(v_l_2870_);
lean_inc(v_v_2869_);
lean_inc(v_k_2868_);
v_isSharedCheck_3160_ = !lean_is_exclusive(v_l_2687_);
if (v_isSharedCheck_3160_ == 0)
{
lean_object* v_unused_3161_; lean_object* v_unused_3162_; lean_object* v_unused_3163_; lean_object* v_unused_3164_; lean_object* v_unused_3165_; 
v_unused_3161_ = lean_ctor_get(v_l_2687_, 4);
lean_dec(v_unused_3161_);
v_unused_3162_ = lean_ctor_get(v_l_2687_, 3);
lean_dec(v_unused_3162_);
v_unused_3163_ = lean_ctor_get(v_l_2687_, 2);
lean_dec(v_unused_3163_);
v_unused_3164_ = lean_ctor_get(v_l_2687_, 1);
lean_dec(v_unused_3164_);
v_unused_3165_ = lean_ctor_get(v_l_2687_, 0);
lean_dec(v_unused_3165_);
v___x_3137_ = v_l_2687_;
v_isShared_3138_ = v_isSharedCheck_3160_;
goto v_resetjp_3136_;
}
else
{
lean_dec(v_l_2687_);
v___x_3137_ = lean_box(0);
v_isShared_3138_ = v_isSharedCheck_3160_;
goto v_resetjp_3136_;
}
v_resetjp_3136_:
{
lean_object* v_k_3139_; lean_object* v_v_3140_; lean_object* v_k_3141_; lean_object* v_v_3142_; lean_object* v___x_3144_; uint8_t v_isShared_3145_; uint8_t v_isSharedCheck_3156_; 
v_k_3139_ = lean_ctor_get(v___x_3023_, 0);
lean_inc(v_k_3139_);
v_v_3140_ = lean_ctor_get(v___x_3023_, 1);
lean_inc(v_v_3140_);
lean_dec_ref(v___x_3023_);
v_k_3141_ = lean_ctor_get(v_r_2871_, 1);
v_v_3142_ = lean_ctor_get(v_r_2871_, 2);
v_isSharedCheck_3156_ = !lean_is_exclusive(v_r_2871_);
if (v_isSharedCheck_3156_ == 0)
{
lean_object* v_unused_3157_; lean_object* v_unused_3158_; lean_object* v_unused_3159_; 
v_unused_3157_ = lean_ctor_get(v_r_2871_, 4);
lean_dec(v_unused_3157_);
v_unused_3158_ = lean_ctor_get(v_r_2871_, 3);
lean_dec(v_unused_3158_);
v_unused_3159_ = lean_ctor_get(v_r_2871_, 0);
lean_dec(v_unused_3159_);
v___x_3144_ = v_r_2871_;
v_isShared_3145_ = v_isSharedCheck_3156_;
goto v_resetjp_3143_;
}
else
{
lean_inc(v_v_3142_);
lean_inc(v_k_3141_);
lean_dec(v_r_2871_);
v___x_3144_ = lean_box(0);
v_isShared_3145_ = v_isSharedCheck_3156_;
goto v_resetjp_3143_;
}
v_resetjp_3143_:
{
lean_object* v___x_3146_; lean_object* v___x_3148_; 
v___x_3146_ = lean_unsigned_to_nat(3u);
if (v_isShared_3145_ == 0)
{
lean_ctor_set(v___x_3144_, 4, v_l_2870_);
lean_ctor_set(v___x_3144_, 3, v_l_2870_);
lean_ctor_set(v___x_3144_, 2, v_v_2869_);
lean_ctor_set(v___x_3144_, 1, v_k_2868_);
lean_ctor_set(v___x_3144_, 0, v___x_2877_);
v___x_3148_ = v___x_3144_;
goto v_reusejp_3147_;
}
else
{
lean_object* v_reuseFailAlloc_3155_; 
v_reuseFailAlloc_3155_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3155_, 0, v___x_2877_);
lean_ctor_set(v_reuseFailAlloc_3155_, 1, v_k_2868_);
lean_ctor_set(v_reuseFailAlloc_3155_, 2, v_v_2869_);
lean_ctor_set(v_reuseFailAlloc_3155_, 3, v_l_2870_);
lean_ctor_set(v_reuseFailAlloc_3155_, 4, v_l_2870_);
v___x_3148_ = v_reuseFailAlloc_3155_;
goto v_reusejp_3147_;
}
v_reusejp_3147_:
{
lean_object* v___x_3150_; 
if (v_isShared_3022_ == 0)
{
lean_ctor_set(v___x_3021_, 4, v_l_2870_);
lean_ctor_set(v___x_3021_, 3, v_l_2870_);
lean_ctor_set(v___x_3021_, 2, v_v_3140_);
lean_ctor_set(v___x_3021_, 1, v_k_3139_);
lean_ctor_set(v___x_3021_, 0, v___x_2877_);
v___x_3150_ = v___x_3021_;
goto v_reusejp_3149_;
}
else
{
lean_object* v_reuseFailAlloc_3154_; 
v_reuseFailAlloc_3154_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3154_, 0, v___x_2877_);
lean_ctor_set(v_reuseFailAlloc_3154_, 1, v_k_3139_);
lean_ctor_set(v_reuseFailAlloc_3154_, 2, v_v_3140_);
lean_ctor_set(v_reuseFailAlloc_3154_, 3, v_l_2870_);
lean_ctor_set(v_reuseFailAlloc_3154_, 4, v_l_2870_);
v___x_3150_ = v_reuseFailAlloc_3154_;
goto v_reusejp_3149_;
}
v_reusejp_3149_:
{
lean_object* v___x_3152_; 
if (v_isShared_3138_ == 0)
{
lean_ctor_set(v___x_3137_, 4, v___x_3150_);
lean_ctor_set(v___x_3137_, 3, v___x_3148_);
lean_ctor_set(v___x_3137_, 2, v_v_3142_);
lean_ctor_set(v___x_3137_, 1, v_k_3141_);
lean_ctor_set(v___x_3137_, 0, v___x_3146_);
v___x_3152_ = v___x_3137_;
goto v_reusejp_3151_;
}
else
{
lean_object* v_reuseFailAlloc_3153_; 
v_reuseFailAlloc_3153_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3153_, 0, v___x_3146_);
lean_ctor_set(v_reuseFailAlloc_3153_, 1, v_k_3141_);
lean_ctor_set(v_reuseFailAlloc_3153_, 2, v_v_3142_);
lean_ctor_set(v_reuseFailAlloc_3153_, 3, v___x_3148_);
lean_ctor_set(v_reuseFailAlloc_3153_, 4, v___x_3150_);
v___x_3152_ = v_reuseFailAlloc_3153_;
goto v_reusejp_3151_;
}
v_reusejp_3151_:
{
return v___x_3152_;
}
}
}
}
}
}
else
{
lean_object* v_k_3166_; lean_object* v_v_3167_; lean_object* v___x_3168_; lean_object* v___x_3170_; 
v_k_3166_ = lean_ctor_get(v___x_3023_, 0);
lean_inc(v_k_3166_);
v_v_3167_ = lean_ctor_get(v___x_3023_, 1);
lean_inc(v_v_3167_);
lean_dec_ref(v___x_3023_);
v___x_3168_ = lean_unsigned_to_nat(2u);
if (v_isShared_3022_ == 0)
{
lean_ctor_set(v___x_3021_, 4, v_r_2871_);
lean_ctor_set(v___x_3021_, 3, v_l_2687_);
lean_ctor_set(v___x_3021_, 2, v_v_3167_);
lean_ctor_set(v___x_3021_, 1, v_k_3166_);
lean_ctor_set(v___x_3021_, 0, v___x_3168_);
v___x_3170_ = v___x_3021_;
goto v_reusejp_3169_;
}
else
{
lean_object* v_reuseFailAlloc_3171_; 
v_reuseFailAlloc_3171_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3171_, 0, v___x_3168_);
lean_ctor_set(v_reuseFailAlloc_3171_, 1, v_k_3166_);
lean_ctor_set(v_reuseFailAlloc_3171_, 2, v_v_3167_);
lean_ctor_set(v_reuseFailAlloc_3171_, 3, v_l_2687_);
lean_ctor_set(v_reuseFailAlloc_3171_, 4, v_r_2871_);
v___x_3170_ = v_reuseFailAlloc_3171_;
goto v_reusejp_3169_;
}
v_reusejp_3169_:
{
return v___x_3170_;
}
}
}
}
}
}
}
else
{
return v_l_2687_;
}
}
else
{
return v_r_2688_;
}
}
default: 
{
lean_object* v_impl_3178_; lean_object* v___x_3179_; 
v_impl_3178_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1___redArg(v_k_2683_, v_r_2688_);
v___x_3179_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_impl_3178_) == 0)
{
if (lean_obj_tag(v_l_2687_) == 0)
{
lean_object* v_size_3180_; lean_object* v_size_3181_; lean_object* v_k_3182_; lean_object* v_v_3183_; lean_object* v_l_3184_; lean_object* v_r_3185_; lean_object* v___x_3186_; lean_object* v___x_3187_; uint8_t v___x_3188_; 
v_size_3180_ = lean_ctor_get(v_impl_3178_, 0);
v_size_3181_ = lean_ctor_get(v_l_2687_, 0);
v_k_3182_ = lean_ctor_get(v_l_2687_, 1);
v_v_3183_ = lean_ctor_get(v_l_2687_, 2);
v_l_3184_ = lean_ctor_get(v_l_2687_, 3);
v_r_3185_ = lean_ctor_get(v_l_2687_, 4);
lean_inc(v_r_3185_);
v___x_3186_ = lean_unsigned_to_nat(3u);
v___x_3187_ = lean_nat_mul(v___x_3186_, v_size_3180_);
v___x_3188_ = lean_nat_dec_lt(v___x_3187_, v_size_3181_);
lean_dec(v___x_3187_);
if (v___x_3188_ == 0)
{
lean_object* v___x_3189_; lean_object* v___x_3190_; lean_object* v___x_3192_; 
lean_dec(v_r_3185_);
v___x_3189_ = lean_nat_add(v___x_3179_, v_size_3181_);
v___x_3190_ = lean_nat_add(v___x_3189_, v_size_3180_);
lean_dec(v___x_3189_);
if (v_isShared_2691_ == 0)
{
lean_ctor_set(v___x_2690_, 4, v_impl_3178_);
lean_ctor_set(v___x_2690_, 0, v___x_3190_);
v___x_3192_ = v___x_2690_;
goto v_reusejp_3191_;
}
else
{
lean_object* v_reuseFailAlloc_3193_; 
v_reuseFailAlloc_3193_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3193_, 0, v___x_3190_);
lean_ctor_set(v_reuseFailAlloc_3193_, 1, v_k_2685_);
lean_ctor_set(v_reuseFailAlloc_3193_, 2, v_v_2686_);
lean_ctor_set(v_reuseFailAlloc_3193_, 3, v_l_2687_);
lean_ctor_set(v_reuseFailAlloc_3193_, 4, v_impl_3178_);
v___x_3192_ = v_reuseFailAlloc_3193_;
goto v_reusejp_3191_;
}
v_reusejp_3191_:
{
return v___x_3192_;
}
}
else
{
lean_object* v___x_3195_; uint8_t v_isShared_3196_; uint8_t v_isSharedCheck_3259_; 
lean_inc(v_l_3184_);
lean_inc(v_v_3183_);
lean_inc(v_k_3182_);
lean_inc(v_size_3181_);
v_isSharedCheck_3259_ = !lean_is_exclusive(v_l_2687_);
if (v_isSharedCheck_3259_ == 0)
{
lean_object* v_unused_3260_; lean_object* v_unused_3261_; lean_object* v_unused_3262_; lean_object* v_unused_3263_; lean_object* v_unused_3264_; 
v_unused_3260_ = lean_ctor_get(v_l_2687_, 4);
lean_dec(v_unused_3260_);
v_unused_3261_ = lean_ctor_get(v_l_2687_, 3);
lean_dec(v_unused_3261_);
v_unused_3262_ = lean_ctor_get(v_l_2687_, 2);
lean_dec(v_unused_3262_);
v_unused_3263_ = lean_ctor_get(v_l_2687_, 1);
lean_dec(v_unused_3263_);
v_unused_3264_ = lean_ctor_get(v_l_2687_, 0);
lean_dec(v_unused_3264_);
v___x_3195_ = v_l_2687_;
v_isShared_3196_ = v_isSharedCheck_3259_;
goto v_resetjp_3194_;
}
else
{
lean_dec(v_l_2687_);
v___x_3195_ = lean_box(0);
v_isShared_3196_ = v_isSharedCheck_3259_;
goto v_resetjp_3194_;
}
v_resetjp_3194_:
{
lean_object* v_size_3197_; lean_object* v_size_3198_; lean_object* v_k_3199_; lean_object* v_v_3200_; lean_object* v_l_3201_; lean_object* v_r_3202_; lean_object* v___x_3203_; lean_object* v___x_3204_; uint8_t v___x_3205_; 
v_size_3197_ = lean_ctor_get(v_l_3184_, 0);
v_size_3198_ = lean_ctor_get(v_r_3185_, 0);
v_k_3199_ = lean_ctor_get(v_r_3185_, 1);
v_v_3200_ = lean_ctor_get(v_r_3185_, 2);
v_l_3201_ = lean_ctor_get(v_r_3185_, 3);
v_r_3202_ = lean_ctor_get(v_r_3185_, 4);
v___x_3203_ = lean_unsigned_to_nat(2u);
v___x_3204_ = lean_nat_mul(v___x_3203_, v_size_3197_);
v___x_3205_ = lean_nat_dec_lt(v_size_3198_, v___x_3204_);
lean_dec(v___x_3204_);
if (v___x_3205_ == 0)
{
lean_object* v___x_3207_; uint8_t v_isShared_3208_; uint8_t v_isSharedCheck_3234_; 
lean_inc(v_r_3202_);
lean_inc(v_l_3201_);
lean_inc(v_v_3200_);
lean_inc(v_k_3199_);
v_isSharedCheck_3234_ = !lean_is_exclusive(v_r_3185_);
if (v_isSharedCheck_3234_ == 0)
{
lean_object* v_unused_3235_; lean_object* v_unused_3236_; lean_object* v_unused_3237_; lean_object* v_unused_3238_; lean_object* v_unused_3239_; 
v_unused_3235_ = lean_ctor_get(v_r_3185_, 4);
lean_dec(v_unused_3235_);
v_unused_3236_ = lean_ctor_get(v_r_3185_, 3);
lean_dec(v_unused_3236_);
v_unused_3237_ = lean_ctor_get(v_r_3185_, 2);
lean_dec(v_unused_3237_);
v_unused_3238_ = lean_ctor_get(v_r_3185_, 1);
lean_dec(v_unused_3238_);
v_unused_3239_ = lean_ctor_get(v_r_3185_, 0);
lean_dec(v_unused_3239_);
v___x_3207_ = v_r_3185_;
v_isShared_3208_ = v_isSharedCheck_3234_;
goto v_resetjp_3206_;
}
else
{
lean_dec(v_r_3185_);
v___x_3207_ = lean_box(0);
v_isShared_3208_ = v_isSharedCheck_3234_;
goto v_resetjp_3206_;
}
v_resetjp_3206_:
{
lean_object* v___x_3209_; lean_object* v___x_3210_; lean_object* v___y_3212_; lean_object* v___y_3213_; lean_object* v___y_3214_; lean_object* v___x_3222_; lean_object* v___y_3224_; 
v___x_3209_ = lean_nat_add(v___x_3179_, v_size_3181_);
lean_dec(v_size_3181_);
v___x_3210_ = lean_nat_add(v___x_3209_, v_size_3180_);
lean_dec(v___x_3209_);
v___x_3222_ = lean_nat_add(v___x_3179_, v_size_3197_);
if (lean_obj_tag(v_l_3201_) == 0)
{
lean_object* v_size_3232_; 
v_size_3232_ = lean_ctor_get(v_l_3201_, 0);
lean_inc(v_size_3232_);
v___y_3224_ = v_size_3232_;
goto v___jp_3223_;
}
else
{
lean_object* v___x_3233_; 
v___x_3233_ = lean_unsigned_to_nat(0u);
v___y_3224_ = v___x_3233_;
goto v___jp_3223_;
}
v___jp_3211_:
{
lean_object* v___x_3215_; lean_object* v___x_3217_; 
v___x_3215_ = lean_nat_add(v___y_3213_, v___y_3214_);
lean_dec(v___y_3214_);
lean_dec(v___y_3213_);
if (v_isShared_3208_ == 0)
{
lean_ctor_set(v___x_3207_, 4, v_impl_3178_);
lean_ctor_set(v___x_3207_, 3, v_r_3202_);
lean_ctor_set(v___x_3207_, 2, v_v_2686_);
lean_ctor_set(v___x_3207_, 1, v_k_2685_);
lean_ctor_set(v___x_3207_, 0, v___x_3215_);
v___x_3217_ = v___x_3207_;
goto v_reusejp_3216_;
}
else
{
lean_object* v_reuseFailAlloc_3221_; 
v_reuseFailAlloc_3221_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3221_, 0, v___x_3215_);
lean_ctor_set(v_reuseFailAlloc_3221_, 1, v_k_2685_);
lean_ctor_set(v_reuseFailAlloc_3221_, 2, v_v_2686_);
lean_ctor_set(v_reuseFailAlloc_3221_, 3, v_r_3202_);
lean_ctor_set(v_reuseFailAlloc_3221_, 4, v_impl_3178_);
v___x_3217_ = v_reuseFailAlloc_3221_;
goto v_reusejp_3216_;
}
v_reusejp_3216_:
{
lean_object* v___x_3219_; 
if (v_isShared_3196_ == 0)
{
lean_ctor_set(v___x_3195_, 4, v___x_3217_);
lean_ctor_set(v___x_3195_, 3, v___y_3212_);
lean_ctor_set(v___x_3195_, 2, v_v_3200_);
lean_ctor_set(v___x_3195_, 1, v_k_3199_);
lean_ctor_set(v___x_3195_, 0, v___x_3210_);
v___x_3219_ = v___x_3195_;
goto v_reusejp_3218_;
}
else
{
lean_object* v_reuseFailAlloc_3220_; 
v_reuseFailAlloc_3220_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3220_, 0, v___x_3210_);
lean_ctor_set(v_reuseFailAlloc_3220_, 1, v_k_3199_);
lean_ctor_set(v_reuseFailAlloc_3220_, 2, v_v_3200_);
lean_ctor_set(v_reuseFailAlloc_3220_, 3, v___y_3212_);
lean_ctor_set(v_reuseFailAlloc_3220_, 4, v___x_3217_);
v___x_3219_ = v_reuseFailAlloc_3220_;
goto v_reusejp_3218_;
}
v_reusejp_3218_:
{
return v___x_3219_;
}
}
}
v___jp_3223_:
{
lean_object* v___x_3225_; lean_object* v___x_3227_; 
v___x_3225_ = lean_nat_add(v___x_3222_, v___y_3224_);
lean_dec(v___y_3224_);
lean_dec(v___x_3222_);
if (v_isShared_2691_ == 0)
{
lean_ctor_set(v___x_2690_, 4, v_l_3201_);
lean_ctor_set(v___x_2690_, 3, v_l_3184_);
lean_ctor_set(v___x_2690_, 2, v_v_3183_);
lean_ctor_set(v___x_2690_, 1, v_k_3182_);
lean_ctor_set(v___x_2690_, 0, v___x_3225_);
v___x_3227_ = v___x_2690_;
goto v_reusejp_3226_;
}
else
{
lean_object* v_reuseFailAlloc_3231_; 
v_reuseFailAlloc_3231_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3231_, 0, v___x_3225_);
lean_ctor_set(v_reuseFailAlloc_3231_, 1, v_k_3182_);
lean_ctor_set(v_reuseFailAlloc_3231_, 2, v_v_3183_);
lean_ctor_set(v_reuseFailAlloc_3231_, 3, v_l_3184_);
lean_ctor_set(v_reuseFailAlloc_3231_, 4, v_l_3201_);
v___x_3227_ = v_reuseFailAlloc_3231_;
goto v_reusejp_3226_;
}
v_reusejp_3226_:
{
lean_object* v___x_3228_; 
v___x_3228_ = lean_nat_add(v___x_3179_, v_size_3180_);
if (lean_obj_tag(v_r_3202_) == 0)
{
lean_object* v_size_3229_; 
v_size_3229_ = lean_ctor_get(v_r_3202_, 0);
lean_inc(v_size_3229_);
v___y_3212_ = v___x_3227_;
v___y_3213_ = v___x_3228_;
v___y_3214_ = v_size_3229_;
goto v___jp_3211_;
}
else
{
lean_object* v___x_3230_; 
v___x_3230_ = lean_unsigned_to_nat(0u);
v___y_3212_ = v___x_3227_;
v___y_3213_ = v___x_3228_;
v___y_3214_ = v___x_3230_;
goto v___jp_3211_;
}
}
}
}
}
else
{
lean_object* v___x_3240_; lean_object* v___x_3241_; lean_object* v___x_3242_; lean_object* v___x_3243_; lean_object* v___x_3245_; 
lean_del_object(v___x_2690_);
v___x_3240_ = lean_nat_add(v___x_3179_, v_size_3181_);
lean_dec(v_size_3181_);
v___x_3241_ = lean_nat_add(v___x_3240_, v_size_3180_);
lean_dec(v___x_3240_);
v___x_3242_ = lean_nat_add(v___x_3179_, v_size_3180_);
v___x_3243_ = lean_nat_add(v___x_3242_, v_size_3198_);
lean_dec(v___x_3242_);
lean_inc_ref(v_impl_3178_);
if (v_isShared_3196_ == 0)
{
lean_ctor_set(v___x_3195_, 4, v_impl_3178_);
lean_ctor_set(v___x_3195_, 3, v_r_3185_);
lean_ctor_set(v___x_3195_, 2, v_v_2686_);
lean_ctor_set(v___x_3195_, 1, v_k_2685_);
lean_ctor_set(v___x_3195_, 0, v___x_3243_);
v___x_3245_ = v___x_3195_;
goto v_reusejp_3244_;
}
else
{
lean_object* v_reuseFailAlloc_3258_; 
v_reuseFailAlloc_3258_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3258_, 0, v___x_3243_);
lean_ctor_set(v_reuseFailAlloc_3258_, 1, v_k_2685_);
lean_ctor_set(v_reuseFailAlloc_3258_, 2, v_v_2686_);
lean_ctor_set(v_reuseFailAlloc_3258_, 3, v_r_3185_);
lean_ctor_set(v_reuseFailAlloc_3258_, 4, v_impl_3178_);
v___x_3245_ = v_reuseFailAlloc_3258_;
goto v_reusejp_3244_;
}
v_reusejp_3244_:
{
lean_object* v___x_3247_; uint8_t v_isShared_3248_; uint8_t v_isSharedCheck_3252_; 
v_isSharedCheck_3252_ = !lean_is_exclusive(v_impl_3178_);
if (v_isSharedCheck_3252_ == 0)
{
lean_object* v_unused_3253_; lean_object* v_unused_3254_; lean_object* v_unused_3255_; lean_object* v_unused_3256_; lean_object* v_unused_3257_; 
v_unused_3253_ = lean_ctor_get(v_impl_3178_, 4);
lean_dec(v_unused_3253_);
v_unused_3254_ = lean_ctor_get(v_impl_3178_, 3);
lean_dec(v_unused_3254_);
v_unused_3255_ = lean_ctor_get(v_impl_3178_, 2);
lean_dec(v_unused_3255_);
v_unused_3256_ = lean_ctor_get(v_impl_3178_, 1);
lean_dec(v_unused_3256_);
v_unused_3257_ = lean_ctor_get(v_impl_3178_, 0);
lean_dec(v_unused_3257_);
v___x_3247_ = v_impl_3178_;
v_isShared_3248_ = v_isSharedCheck_3252_;
goto v_resetjp_3246_;
}
else
{
lean_dec(v_impl_3178_);
v___x_3247_ = lean_box(0);
v_isShared_3248_ = v_isSharedCheck_3252_;
goto v_resetjp_3246_;
}
v_resetjp_3246_:
{
lean_object* v___x_3250_; 
if (v_isShared_3248_ == 0)
{
lean_ctor_set(v___x_3247_, 4, v___x_3245_);
lean_ctor_set(v___x_3247_, 3, v_l_3184_);
lean_ctor_set(v___x_3247_, 2, v_v_3183_);
lean_ctor_set(v___x_3247_, 1, v_k_3182_);
lean_ctor_set(v___x_3247_, 0, v___x_3241_);
v___x_3250_ = v___x_3247_;
goto v_reusejp_3249_;
}
else
{
lean_object* v_reuseFailAlloc_3251_; 
v_reuseFailAlloc_3251_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3251_, 0, v___x_3241_);
lean_ctor_set(v_reuseFailAlloc_3251_, 1, v_k_3182_);
lean_ctor_set(v_reuseFailAlloc_3251_, 2, v_v_3183_);
lean_ctor_set(v_reuseFailAlloc_3251_, 3, v_l_3184_);
lean_ctor_set(v_reuseFailAlloc_3251_, 4, v___x_3245_);
v___x_3250_ = v_reuseFailAlloc_3251_;
goto v_reusejp_3249_;
}
v_reusejp_3249_:
{
return v___x_3250_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_3265_; lean_object* v___x_3266_; lean_object* v___x_3268_; 
v_size_3265_ = lean_ctor_get(v_impl_3178_, 0);
v___x_3266_ = lean_nat_add(v___x_3179_, v_size_3265_);
if (v_isShared_2691_ == 0)
{
lean_ctor_set(v___x_2690_, 4, v_impl_3178_);
lean_ctor_set(v___x_2690_, 0, v___x_3266_);
v___x_3268_ = v___x_2690_;
goto v_reusejp_3267_;
}
else
{
lean_object* v_reuseFailAlloc_3269_; 
v_reuseFailAlloc_3269_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3269_, 0, v___x_3266_);
lean_ctor_set(v_reuseFailAlloc_3269_, 1, v_k_2685_);
lean_ctor_set(v_reuseFailAlloc_3269_, 2, v_v_2686_);
lean_ctor_set(v_reuseFailAlloc_3269_, 3, v_l_2687_);
lean_ctor_set(v_reuseFailAlloc_3269_, 4, v_impl_3178_);
v___x_3268_ = v_reuseFailAlloc_3269_;
goto v_reusejp_3267_;
}
v_reusejp_3267_:
{
return v___x_3268_;
}
}
}
else
{
if (lean_obj_tag(v_l_2687_) == 0)
{
lean_object* v_l_3270_; 
v_l_3270_ = lean_ctor_get(v_l_2687_, 3);
if (lean_obj_tag(v_l_3270_) == 0)
{
lean_object* v_r_3271_; 
lean_inc_ref(v_l_3270_);
v_r_3271_ = lean_ctor_get(v_l_2687_, 4);
lean_inc(v_r_3271_);
if (lean_obj_tag(v_r_3271_) == 0)
{
lean_object* v_size_3272_; lean_object* v_k_3273_; lean_object* v_v_3274_; lean_object* v___x_3276_; uint8_t v_isShared_3277_; uint8_t v_isSharedCheck_3287_; 
v_size_3272_ = lean_ctor_get(v_l_2687_, 0);
v_k_3273_ = lean_ctor_get(v_l_2687_, 1);
v_v_3274_ = lean_ctor_get(v_l_2687_, 2);
v_isSharedCheck_3287_ = !lean_is_exclusive(v_l_2687_);
if (v_isSharedCheck_3287_ == 0)
{
lean_object* v_unused_3288_; lean_object* v_unused_3289_; 
v_unused_3288_ = lean_ctor_get(v_l_2687_, 4);
lean_dec(v_unused_3288_);
v_unused_3289_ = lean_ctor_get(v_l_2687_, 3);
lean_dec(v_unused_3289_);
v___x_3276_ = v_l_2687_;
v_isShared_3277_ = v_isSharedCheck_3287_;
goto v_resetjp_3275_;
}
else
{
lean_inc(v_v_3274_);
lean_inc(v_k_3273_);
lean_inc(v_size_3272_);
lean_dec(v_l_2687_);
v___x_3276_ = lean_box(0);
v_isShared_3277_ = v_isSharedCheck_3287_;
goto v_resetjp_3275_;
}
v_resetjp_3275_:
{
lean_object* v_size_3278_; lean_object* v___x_3279_; lean_object* v___x_3280_; lean_object* v___x_3282_; 
v_size_3278_ = lean_ctor_get(v_r_3271_, 0);
v___x_3279_ = lean_nat_add(v___x_3179_, v_size_3272_);
lean_dec(v_size_3272_);
v___x_3280_ = lean_nat_add(v___x_3179_, v_size_3278_);
if (v_isShared_3277_ == 0)
{
lean_ctor_set(v___x_3276_, 4, v_impl_3178_);
lean_ctor_set(v___x_3276_, 3, v_r_3271_);
lean_ctor_set(v___x_3276_, 2, v_v_2686_);
lean_ctor_set(v___x_3276_, 1, v_k_2685_);
lean_ctor_set(v___x_3276_, 0, v___x_3280_);
v___x_3282_ = v___x_3276_;
goto v_reusejp_3281_;
}
else
{
lean_object* v_reuseFailAlloc_3286_; 
v_reuseFailAlloc_3286_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3286_, 0, v___x_3280_);
lean_ctor_set(v_reuseFailAlloc_3286_, 1, v_k_2685_);
lean_ctor_set(v_reuseFailAlloc_3286_, 2, v_v_2686_);
lean_ctor_set(v_reuseFailAlloc_3286_, 3, v_r_3271_);
lean_ctor_set(v_reuseFailAlloc_3286_, 4, v_impl_3178_);
v___x_3282_ = v_reuseFailAlloc_3286_;
goto v_reusejp_3281_;
}
v_reusejp_3281_:
{
lean_object* v___x_3284_; 
if (v_isShared_2691_ == 0)
{
lean_ctor_set(v___x_2690_, 4, v___x_3282_);
lean_ctor_set(v___x_2690_, 3, v_l_3270_);
lean_ctor_set(v___x_2690_, 2, v_v_3274_);
lean_ctor_set(v___x_2690_, 1, v_k_3273_);
lean_ctor_set(v___x_2690_, 0, v___x_3279_);
v___x_3284_ = v___x_2690_;
goto v_reusejp_3283_;
}
else
{
lean_object* v_reuseFailAlloc_3285_; 
v_reuseFailAlloc_3285_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3285_, 0, v___x_3279_);
lean_ctor_set(v_reuseFailAlloc_3285_, 1, v_k_3273_);
lean_ctor_set(v_reuseFailAlloc_3285_, 2, v_v_3274_);
lean_ctor_set(v_reuseFailAlloc_3285_, 3, v_l_3270_);
lean_ctor_set(v_reuseFailAlloc_3285_, 4, v___x_3282_);
v___x_3284_ = v_reuseFailAlloc_3285_;
goto v_reusejp_3283_;
}
v_reusejp_3283_:
{
return v___x_3284_;
}
}
}
}
else
{
lean_object* v_k_3290_; lean_object* v_v_3291_; lean_object* v___x_3293_; uint8_t v_isShared_3294_; uint8_t v_isSharedCheck_3302_; 
v_k_3290_ = lean_ctor_get(v_l_2687_, 1);
v_v_3291_ = lean_ctor_get(v_l_2687_, 2);
v_isSharedCheck_3302_ = !lean_is_exclusive(v_l_2687_);
if (v_isSharedCheck_3302_ == 0)
{
lean_object* v_unused_3303_; lean_object* v_unused_3304_; lean_object* v_unused_3305_; 
v_unused_3303_ = lean_ctor_get(v_l_2687_, 4);
lean_dec(v_unused_3303_);
v_unused_3304_ = lean_ctor_get(v_l_2687_, 3);
lean_dec(v_unused_3304_);
v_unused_3305_ = lean_ctor_get(v_l_2687_, 0);
lean_dec(v_unused_3305_);
v___x_3293_ = v_l_2687_;
v_isShared_3294_ = v_isSharedCheck_3302_;
goto v_resetjp_3292_;
}
else
{
lean_inc(v_v_3291_);
lean_inc(v_k_3290_);
lean_dec(v_l_2687_);
v___x_3293_ = lean_box(0);
v_isShared_3294_ = v_isSharedCheck_3302_;
goto v_resetjp_3292_;
}
v_resetjp_3292_:
{
lean_object* v___x_3295_; lean_object* v___x_3297_; 
v___x_3295_ = lean_unsigned_to_nat(3u);
if (v_isShared_3294_ == 0)
{
lean_ctor_set(v___x_3293_, 3, v_r_3271_);
lean_ctor_set(v___x_3293_, 2, v_v_2686_);
lean_ctor_set(v___x_3293_, 1, v_k_2685_);
lean_ctor_set(v___x_3293_, 0, v___x_3179_);
v___x_3297_ = v___x_3293_;
goto v_reusejp_3296_;
}
else
{
lean_object* v_reuseFailAlloc_3301_; 
v_reuseFailAlloc_3301_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3301_, 0, v___x_3179_);
lean_ctor_set(v_reuseFailAlloc_3301_, 1, v_k_2685_);
lean_ctor_set(v_reuseFailAlloc_3301_, 2, v_v_2686_);
lean_ctor_set(v_reuseFailAlloc_3301_, 3, v_r_3271_);
lean_ctor_set(v_reuseFailAlloc_3301_, 4, v_r_3271_);
v___x_3297_ = v_reuseFailAlloc_3301_;
goto v_reusejp_3296_;
}
v_reusejp_3296_:
{
lean_object* v___x_3299_; 
if (v_isShared_2691_ == 0)
{
lean_ctor_set(v___x_2690_, 4, v___x_3297_);
lean_ctor_set(v___x_2690_, 3, v_l_3270_);
lean_ctor_set(v___x_2690_, 2, v_v_3291_);
lean_ctor_set(v___x_2690_, 1, v_k_3290_);
lean_ctor_set(v___x_2690_, 0, v___x_3295_);
v___x_3299_ = v___x_2690_;
goto v_reusejp_3298_;
}
else
{
lean_object* v_reuseFailAlloc_3300_; 
v_reuseFailAlloc_3300_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3300_, 0, v___x_3295_);
lean_ctor_set(v_reuseFailAlloc_3300_, 1, v_k_3290_);
lean_ctor_set(v_reuseFailAlloc_3300_, 2, v_v_3291_);
lean_ctor_set(v_reuseFailAlloc_3300_, 3, v_l_3270_);
lean_ctor_set(v_reuseFailAlloc_3300_, 4, v___x_3297_);
v___x_3299_ = v_reuseFailAlloc_3300_;
goto v_reusejp_3298_;
}
v_reusejp_3298_:
{
return v___x_3299_;
}
}
}
}
}
else
{
lean_object* v_r_3306_; 
v_r_3306_ = lean_ctor_get(v_l_2687_, 4);
lean_inc(v_r_3306_);
if (lean_obj_tag(v_r_3306_) == 0)
{
lean_object* v_k_3307_; lean_object* v_v_3308_; lean_object* v___x_3310_; uint8_t v_isShared_3311_; uint8_t v_isSharedCheck_3331_; 
lean_inc(v_l_3270_);
v_k_3307_ = lean_ctor_get(v_l_2687_, 1);
v_v_3308_ = lean_ctor_get(v_l_2687_, 2);
v_isSharedCheck_3331_ = !lean_is_exclusive(v_l_2687_);
if (v_isSharedCheck_3331_ == 0)
{
lean_object* v_unused_3332_; lean_object* v_unused_3333_; lean_object* v_unused_3334_; 
v_unused_3332_ = lean_ctor_get(v_l_2687_, 4);
lean_dec(v_unused_3332_);
v_unused_3333_ = lean_ctor_get(v_l_2687_, 3);
lean_dec(v_unused_3333_);
v_unused_3334_ = lean_ctor_get(v_l_2687_, 0);
lean_dec(v_unused_3334_);
v___x_3310_ = v_l_2687_;
v_isShared_3311_ = v_isSharedCheck_3331_;
goto v_resetjp_3309_;
}
else
{
lean_inc(v_v_3308_);
lean_inc(v_k_3307_);
lean_dec(v_l_2687_);
v___x_3310_ = lean_box(0);
v_isShared_3311_ = v_isSharedCheck_3331_;
goto v_resetjp_3309_;
}
v_resetjp_3309_:
{
lean_object* v_k_3312_; lean_object* v_v_3313_; lean_object* v___x_3315_; uint8_t v_isShared_3316_; uint8_t v_isSharedCheck_3327_; 
v_k_3312_ = lean_ctor_get(v_r_3306_, 1);
v_v_3313_ = lean_ctor_get(v_r_3306_, 2);
v_isSharedCheck_3327_ = !lean_is_exclusive(v_r_3306_);
if (v_isSharedCheck_3327_ == 0)
{
lean_object* v_unused_3328_; lean_object* v_unused_3329_; lean_object* v_unused_3330_; 
v_unused_3328_ = lean_ctor_get(v_r_3306_, 4);
lean_dec(v_unused_3328_);
v_unused_3329_ = lean_ctor_get(v_r_3306_, 3);
lean_dec(v_unused_3329_);
v_unused_3330_ = lean_ctor_get(v_r_3306_, 0);
lean_dec(v_unused_3330_);
v___x_3315_ = v_r_3306_;
v_isShared_3316_ = v_isSharedCheck_3327_;
goto v_resetjp_3314_;
}
else
{
lean_inc(v_v_3313_);
lean_inc(v_k_3312_);
lean_dec(v_r_3306_);
v___x_3315_ = lean_box(0);
v_isShared_3316_ = v_isSharedCheck_3327_;
goto v_resetjp_3314_;
}
v_resetjp_3314_:
{
lean_object* v___x_3317_; lean_object* v___x_3319_; 
v___x_3317_ = lean_unsigned_to_nat(3u);
if (v_isShared_3316_ == 0)
{
lean_ctor_set(v___x_3315_, 4, v_l_3270_);
lean_ctor_set(v___x_3315_, 3, v_l_3270_);
lean_ctor_set(v___x_3315_, 2, v_v_3308_);
lean_ctor_set(v___x_3315_, 1, v_k_3307_);
lean_ctor_set(v___x_3315_, 0, v___x_3179_);
v___x_3319_ = v___x_3315_;
goto v_reusejp_3318_;
}
else
{
lean_object* v_reuseFailAlloc_3326_; 
v_reuseFailAlloc_3326_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3326_, 0, v___x_3179_);
lean_ctor_set(v_reuseFailAlloc_3326_, 1, v_k_3307_);
lean_ctor_set(v_reuseFailAlloc_3326_, 2, v_v_3308_);
lean_ctor_set(v_reuseFailAlloc_3326_, 3, v_l_3270_);
lean_ctor_set(v_reuseFailAlloc_3326_, 4, v_l_3270_);
v___x_3319_ = v_reuseFailAlloc_3326_;
goto v_reusejp_3318_;
}
v_reusejp_3318_:
{
lean_object* v___x_3321_; 
if (v_isShared_3311_ == 0)
{
lean_ctor_set(v___x_3310_, 4, v_l_3270_);
lean_ctor_set(v___x_3310_, 2, v_v_2686_);
lean_ctor_set(v___x_3310_, 1, v_k_2685_);
lean_ctor_set(v___x_3310_, 0, v___x_3179_);
v___x_3321_ = v___x_3310_;
goto v_reusejp_3320_;
}
else
{
lean_object* v_reuseFailAlloc_3325_; 
v_reuseFailAlloc_3325_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3325_, 0, v___x_3179_);
lean_ctor_set(v_reuseFailAlloc_3325_, 1, v_k_2685_);
lean_ctor_set(v_reuseFailAlloc_3325_, 2, v_v_2686_);
lean_ctor_set(v_reuseFailAlloc_3325_, 3, v_l_3270_);
lean_ctor_set(v_reuseFailAlloc_3325_, 4, v_l_3270_);
v___x_3321_ = v_reuseFailAlloc_3325_;
goto v_reusejp_3320_;
}
v_reusejp_3320_:
{
lean_object* v___x_3323_; 
if (v_isShared_2691_ == 0)
{
lean_ctor_set(v___x_2690_, 4, v___x_3321_);
lean_ctor_set(v___x_2690_, 3, v___x_3319_);
lean_ctor_set(v___x_2690_, 2, v_v_3313_);
lean_ctor_set(v___x_2690_, 1, v_k_3312_);
lean_ctor_set(v___x_2690_, 0, v___x_3317_);
v___x_3323_ = v___x_2690_;
goto v_reusejp_3322_;
}
else
{
lean_object* v_reuseFailAlloc_3324_; 
v_reuseFailAlloc_3324_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3324_, 0, v___x_3317_);
lean_ctor_set(v_reuseFailAlloc_3324_, 1, v_k_3312_);
lean_ctor_set(v_reuseFailAlloc_3324_, 2, v_v_3313_);
lean_ctor_set(v_reuseFailAlloc_3324_, 3, v___x_3319_);
lean_ctor_set(v_reuseFailAlloc_3324_, 4, v___x_3321_);
v___x_3323_ = v_reuseFailAlloc_3324_;
goto v_reusejp_3322_;
}
v_reusejp_3322_:
{
return v___x_3323_;
}
}
}
}
}
}
else
{
lean_object* v___x_3335_; lean_object* v___x_3337_; 
v___x_3335_ = lean_unsigned_to_nat(2u);
if (v_isShared_2691_ == 0)
{
lean_ctor_set(v___x_2690_, 4, v_r_3306_);
lean_ctor_set(v___x_2690_, 0, v___x_3335_);
v___x_3337_ = v___x_2690_;
goto v_reusejp_3336_;
}
else
{
lean_object* v_reuseFailAlloc_3338_; 
v_reuseFailAlloc_3338_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3338_, 0, v___x_3335_);
lean_ctor_set(v_reuseFailAlloc_3338_, 1, v_k_2685_);
lean_ctor_set(v_reuseFailAlloc_3338_, 2, v_v_2686_);
lean_ctor_set(v_reuseFailAlloc_3338_, 3, v_l_2687_);
lean_ctor_set(v_reuseFailAlloc_3338_, 4, v_r_3306_);
v___x_3337_ = v_reuseFailAlloc_3338_;
goto v_reusejp_3336_;
}
v_reusejp_3336_:
{
return v___x_3337_;
}
}
}
}
else
{
lean_object* v___x_3340_; 
if (v_isShared_2691_ == 0)
{
lean_ctor_set(v___x_2690_, 4, v_l_2687_);
lean_ctor_set(v___x_2690_, 0, v___x_3179_);
v___x_3340_ = v___x_2690_;
goto v_reusejp_3339_;
}
else
{
lean_object* v_reuseFailAlloc_3341_; 
v_reuseFailAlloc_3341_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3341_, 0, v___x_3179_);
lean_ctor_set(v_reuseFailAlloc_3341_, 1, v_k_2685_);
lean_ctor_set(v_reuseFailAlloc_3341_, 2, v_v_2686_);
lean_ctor_set(v_reuseFailAlloc_3341_, 3, v_l_2687_);
lean_ctor_set(v_reuseFailAlloc_3341_, 4, v_l_2687_);
v___x_3340_ = v_reuseFailAlloc_3341_;
goto v_reusejp_3339_;
}
v_reusejp_3339_:
{
return v___x_3340_;
}
}
}
}
}
}
}
else
{
return v_t_2684_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1___redArg___boxed(lean_object* v_k_3344_, lean_object* v_t_3345_){
_start:
{
lean_object* v_res_3346_; 
v_res_3346_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1___redArg(v_k_3344_, v_t_3345_);
lean_dec(v_k_3344_);
return v_res_3346_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__2_spec__2(lean_object* v_init_3347_, lean_object* v_x_3348_){
_start:
{
if (lean_obj_tag(v_x_3348_) == 0)
{
lean_object* v_k_3349_; lean_object* v_v_3350_; lean_object* v_l_3351_; lean_object* v_r_3352_; lean_object* v___x_3353_; lean_object* v_n_3354_; uint8_t v___x_3355_; 
v_k_3349_ = lean_ctor_get(v_x_3348_, 1);
lean_inc_n(v_k_3349_, 2);
v_v_3350_ = lean_ctor_get(v_x_3348_, 2);
lean_inc(v_v_3350_);
v_l_3351_ = lean_ctor_get(v_x_3348_, 3);
lean_inc(v_l_3351_);
v_r_3352_ = lean_ctor_get(v_x_3348_, 4);
lean_inc(v_r_3352_);
lean_dec_ref_known(v_x_3348_, 5);
v___x_3353_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__2_spec__2(v_init_3347_, v_l_3351_);
lean_inc(v___x_3353_);
v_n_3354_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_minimize_spec__0_spec__0(v_k_3349_, v_v_3350_, v___x_3353_);
v___x_3355_ = l_Lean_Level_Canonical_Node_isEmpty(v_n_3354_);
if (v___x_3355_ == 0)
{
lean_object* v___x_3356_; 
v___x_3356_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__0___redArg(v_k_3349_, v_n_3354_, v___x_3353_);
v_init_3347_ = v___x_3356_;
v_x_3348_ = v_r_3352_;
goto _start;
}
else
{
lean_object* v___x_3358_; 
lean_dec_ref(v_n_3354_);
v___x_3358_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1___redArg(v_k_3349_, v___x_3353_);
lean_dec(v_k_3349_);
v_init_3347_ = v___x_3358_;
v_x_3348_ = v_r_3352_;
goto _start;
}
}
else
{
return v_init_3347_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_NormLevel_subsumption(lean_object* v_acc_3360_){
_start:
{
lean_object* v___x_3361_; 
lean_inc(v_acc_3360_);
v___x_3361_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__2_spec__2(v_acc_3360_, v_acc_3360_);
return v___x_3361_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__0(lean_object* v_00_u03b2_3362_, lean_object* v_k_3363_, lean_object* v_v_3364_, lean_object* v_t_3365_, lean_object* v_hl_3366_){
_start:
{
lean_object* v___x_3367_; 
v___x_3367_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__0___redArg(v_k_3363_, v_v_3364_, v_t_3365_);
return v___x_3367_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1(lean_object* v_00_u03b2_3368_, lean_object* v_k_3369_, lean_object* v_t_3370_, lean_object* v_h_3371_){
_start:
{
lean_object* v___x_3372_; 
v___x_3372_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1___redArg(v_k_3369_, v_t_3370_);
return v___x_3372_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1___boxed(lean_object* v_00_u03b2_3373_, lean_object* v_k_3374_, lean_object* v_t_3375_, lean_object* v_h_3376_){
_start:
{
lean_object* v_res_3377_; 
v_res_3377_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1(v_00_u03b2_3373_, v_k_3374_, v_t_3375_, v_h_3376_);
lean_dec(v_k_3374_);
return v_res_3377_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__2(lean_object* v_init_3378_, lean_object* v_t_3379_){
_start:
{
lean_object* v___x_3380_; 
v___x_3380_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__2_spec__2(v_init_3378_, v_t_3379_);
return v___x_3380_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_normalize(lean_object* v_l_3381_){
_start:
{
lean_object* v___x_3382_; lean_object* v___x_3383_; lean_object* v___x_3384_; lean_object* v___x_3385_; lean_object* v___x_3386_; 
v___x_3382_ = lean_box(0);
v___x_3383_ = lean_unsigned_to_nat(0u);
v___x_3384_ = lean_box(1);
v___x_3385_ = l_Lean_Level_Canonical_normalizeAux(v_l_3381_, v___x_3382_, v___x_3383_, v___x_3384_);
lean_inc(v___x_3385_);
v___x_3386_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__2_spec__2(v___x_3385_, v___x_3385_);
return v___x_3386_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Level_Canonical_NormLevel_le_spec__0(lean_object* v_a_3387_, lean_object* v_init_3388_, lean_object* v_x_3389_){
_start:
{
if (lean_obj_tag(v_x_3389_) == 0)
{
lean_object* v_k_3390_; lean_object* v_v_3391_; lean_object* v_l_3392_; lean_object* v_r_3393_; lean_object* v___x_3394_; 
v_k_3390_ = lean_ctor_get(v_x_3389_, 1);
lean_inc(v_k_3390_);
v_v_3391_ = lean_ctor_get(v_x_3389_, 2);
lean_inc(v_v_3391_);
v_l_3392_ = lean_ctor_get(v_x_3389_, 3);
lean_inc(v_l_3392_);
v_r_3393_ = lean_ctor_get(v_x_3389_, 4);
lean_inc(v_r_3393_);
lean_dec_ref_known(v_x_3389_, 5);
lean_inc(v_a_3387_);
v___x_3394_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Level_Canonical_NormLevel_le_spec__0(v_a_3387_, v_init_3388_, v_l_3392_);
if (lean_obj_tag(v___x_3394_) == 0)
{
lean_dec(v_r_3393_);
lean_dec(v_v_3391_);
lean_dec(v_k_3390_);
lean_dec(v_a_3387_);
return v___x_3394_;
}
else
{
lean_object* v_val_3395_; lean_object* v___x_3396_; uint8_t v___x_3397_; 
v_val_3395_ = lean_ctor_get(v___x_3394_, 0);
lean_inc(v_val_3395_);
lean_dec_ref_known(v___x_3394_, 1);
v___x_3396_ = ((lean_object*)(l_Lean_Level_Canonical_instOrdName___closed__0));
lean_inc(v_a_3387_);
v___x_3397_ = l_Lean_Level_Canonical_subset___redArg(v___x_3396_, v_k_3390_, v_a_3387_);
if (v___x_3397_ == 0)
{
lean_dec(v_v_3391_);
v_init_3388_ = v_val_3395_;
v_x_3389_ = v_r_3393_;
goto _start;
}
else
{
uint8_t v___x_3399_; lean_object* v_n_3400_; uint8_t v___x_3401_; 
v___x_3399_ = 0;
v_n_3400_ = l_Lean_Level_Canonical_Node_subsumeBy(v___x_3399_, v_val_3395_, v_v_3391_);
v___x_3401_ = l_Lean_Level_Canonical_Node_isEmpty(v_n_3400_);
if (v___x_3401_ == 0)
{
v_init_3388_ = v_n_3400_;
v_x_3389_ = v_r_3393_;
goto _start;
}
else
{
lean_object* v___x_3403_; 
lean_dec_ref(v_n_3400_);
lean_dec(v_r_3393_);
lean_dec(v_a_3387_);
v___x_3403_ = lean_box(0);
return v___x_3403_;
}
}
}
}
else
{
lean_object* v___x_3404_; 
lean_dec(v_a_3387_);
v___x_3404_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3404_, 0, v_init_3388_);
return v___x_3404_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_Canonical_NormLevel_le_spec__1(lean_object* v_l_u2082_3413_, lean_object* v_init_3414_, lean_object* v_x_3415_){
_start:
{
if (lean_obj_tag(v_x_3415_) == 0)
{
lean_object* v_k_3416_; lean_object* v_v_3417_; lean_object* v_l_3418_; lean_object* v_r_3419_; lean_object* v___x_3420_; 
v_k_3416_ = lean_ctor_get(v_x_3415_, 1);
lean_inc(v_k_3416_);
v_v_3417_ = lean_ctor_get(v_x_3415_, 2);
lean_inc(v_v_3417_);
v_l_3418_ = lean_ctor_get(v_x_3415_, 3);
lean_inc(v_l_3418_);
v_r_3419_ = lean_ctor_get(v_x_3415_, 4);
lean_inc(v_r_3419_);
lean_dec_ref_known(v_x_3415_, 5);
lean_inc(v_l_u2082_3413_);
v___x_3420_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_Canonical_NormLevel_le_spec__1(v_l_u2082_3413_, v_init_3414_, v_l_3418_);
if (lean_obj_tag(v___x_3420_) == 0)
{
lean_dec(v_r_3419_);
lean_dec(v_v_3417_);
lean_dec(v_k_3416_);
lean_dec(v_l_u2082_3413_);
return v___x_3420_;
}
else
{
lean_object* v___x_3421_; 
lean_dec_ref_known(v___x_3420_, 1);
lean_inc(v_l_u2082_3413_);
v___x_3421_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Level_Canonical_NormLevel_le_spec__0(v_k_3416_, v_v_3417_, v_l_u2082_3413_);
if (lean_obj_tag(v___x_3421_) == 0)
{
lean_object* v___x_3422_; 
v___x_3422_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__11));
v_init_3414_ = v___x_3422_;
v_x_3415_ = v_r_3419_;
goto _start;
}
else
{
lean_object* v___x_3424_; 
lean_dec_ref_known(v___x_3421_, 1);
lean_dec(v_r_3419_);
lean_dec(v_l_u2082_3413_);
v___x_3424_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_Canonical_NormLevel_le_spec__1___closed__2));
return v___x_3424_;
}
}
}
else
{
lean_object* v___x_3425_; 
lean_dec(v_l_u2082_3413_);
v___x_3425_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3425_, 0, v_init_3414_);
return v___x_3425_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_NormLevel_le(lean_object* v_l_u2081_3426_, lean_object* v_l_u2082_3427_){
_start:
{
lean_object* v___y_3429_; lean_object* v___x_3434_; lean_object* v___x_3435_; lean_object* v_a_3436_; 
v___x_3434_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__11));
v___x_3435_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_Canonical_NormLevel_le_spec__1(v_l_u2082_3427_, v___x_3434_, v_l_u2081_3426_);
v_a_3436_ = lean_ctor_get(v___x_3435_, 0);
lean_inc(v_a_3436_);
lean_dec_ref(v___x_3435_);
v___y_3429_ = v_a_3436_;
goto v___jp_3428_;
v___jp_3428_:
{
lean_object* v_fst_3430_; 
v_fst_3430_ = lean_ctor_get(v___y_3429_, 0);
lean_inc(v_fst_3430_);
lean_dec_ref(v___y_3429_);
if (lean_obj_tag(v_fst_3430_) == 0)
{
uint8_t v___x_3431_; 
v___x_3431_ = 1;
return v___x_3431_;
}
else
{
lean_object* v_val_3432_; uint8_t v___x_3433_; 
v_val_3432_ = lean_ctor_get(v_fst_3430_, 0);
lean_inc(v_val_3432_);
lean_dec_ref_known(v_fst_3430_, 1);
v___x_3433_ = lean_unbox(v_val_3432_);
lean_dec(v_val_3432_);
return v___x_3433_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_NormLevel_le___boxed(lean_object* v_l_u2081_3437_, lean_object* v_l_u2082_3438_){
_start:
{
uint8_t v_res_3439_; lean_object* v_r_3440_; 
v_res_3439_ = l_Lean_Level_Canonical_NormLevel_le(v_l_u2081_3437_, v_l_u2082_3438_);
v_r_3440_ = lean_box(v_res_3439_);
return v_r_3440_;
}
}
LEAN_EXPORT uint8_t l_List_beq___at___00instBEqOption_beq___at___00Lean_Level_isEquiv_spec__1_spec__1(lean_object* v_x_3441_, lean_object* v_x_3442_){
_start:
{
if (lean_obj_tag(v_x_3441_) == 0)
{
if (lean_obj_tag(v_x_3442_) == 0)
{
uint8_t v___x_3443_; 
v___x_3443_ = 1;
return v___x_3443_;
}
else
{
uint8_t v___x_3444_; 
v___x_3444_ = 0;
return v___x_3444_;
}
}
else
{
if (lean_obj_tag(v_x_3442_) == 0)
{
uint8_t v___x_3445_; 
v___x_3445_ = 0;
return v___x_3445_;
}
else
{
lean_object* v_head_3446_; lean_object* v_tail_3447_; lean_object* v_head_3448_; lean_object* v_tail_3449_; uint8_t v___x_3450_; 
v_head_3446_ = lean_ctor_get(v_x_3441_, 0);
v_tail_3447_ = lean_ctor_get(v_x_3441_, 1);
v_head_3448_ = lean_ctor_get(v_x_3442_, 0);
v_tail_3449_ = lean_ctor_get(v_x_3442_, 1);
v___x_3450_ = l_Lean_Level_Canonical_instBEqVarNode_beq(v_head_3446_, v_head_3448_);
if (v___x_3450_ == 0)
{
return v___x_3450_;
}
else
{
v_x_3441_ = v_tail_3447_;
v_x_3442_ = v_tail_3449_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_beq___at___00instBEqOption_beq___at___00Lean_Level_isEquiv_spec__1_spec__1___boxed(lean_object* v_x_3452_, lean_object* v_x_3453_){
_start:
{
uint8_t v_res_3454_; lean_object* v_r_3455_; 
v_res_3454_ = l_List_beq___at___00instBEqOption_beq___at___00Lean_Level_isEquiv_spec__1_spec__1(v_x_3452_, v_x_3453_);
lean_dec(v_x_3453_);
lean_dec(v_x_3452_);
v_r_3455_ = lean_box(v_res_3454_);
return v_r_3455_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Level_isEquiv_spec__1(lean_object* v_x_3456_, lean_object* v_x_3457_){
_start:
{
if (lean_obj_tag(v_x_3456_) == 0)
{
if (lean_obj_tag(v_x_3457_) == 0)
{
uint8_t v___x_3458_; 
v___x_3458_ = 1;
return v___x_3458_;
}
else
{
uint8_t v___x_3459_; 
v___x_3459_ = 0;
return v___x_3459_;
}
}
else
{
if (lean_obj_tag(v_x_3457_) == 0)
{
uint8_t v___x_3460_; 
v___x_3460_ = 0;
return v___x_3460_;
}
else
{
lean_object* v_val_3461_; lean_object* v_val_3462_; lean_object* v_const_3463_; lean_object* v_var_3464_; lean_object* v_const_3465_; lean_object* v_var_3466_; uint8_t v___x_3467_; 
v_val_3461_ = lean_ctor_get(v_x_3456_, 0);
v_val_3462_ = lean_ctor_get(v_x_3457_, 0);
v_const_3463_ = lean_ctor_get(v_val_3461_, 0);
v_var_3464_ = lean_ctor_get(v_val_3461_, 1);
v_const_3465_ = lean_ctor_get(v_val_3462_, 0);
v_var_3466_ = lean_ctor_get(v_val_3462_, 1);
v___x_3467_ = lean_nat_dec_eq(v_const_3463_, v_const_3465_);
if (v___x_3467_ == 0)
{
return v___x_3467_;
}
else
{
uint8_t v___x_3468_; 
v___x_3468_ = l_List_beq___at___00instBEqOption_beq___at___00Lean_Level_isEquiv_spec__1_spec__1(v_var_3464_, v_var_3466_);
return v___x_3468_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Level_isEquiv_spec__1___boxed(lean_object* v_x_3469_, lean_object* v_x_3470_){
_start:
{
uint8_t v_res_3471_; lean_object* v_r_3472_; 
v_res_3471_ = l_instBEqOption_beq___at___00Lean_Level_isEquiv_spec__1(v_x_3469_, v_x_3470_);
lean_dec(v_x_3470_);
lean_dec(v_x_3469_);
v_r_3472_ = lean_box(v_res_3471_);
return v_r_3472_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Level_isEquiv_spec__0___redArg(lean_object* v_t_3473_, lean_object* v_k_3474_){
_start:
{
if (lean_obj_tag(v_t_3473_) == 0)
{
lean_object* v_k_3475_; lean_object* v_v_3476_; lean_object* v_l_3477_; lean_object* v_r_3478_; uint8_t v___x_3479_; 
v_k_3475_ = lean_ctor_get(v_t_3473_, 1);
v_v_3476_ = lean_ctor_get(v_t_3473_, 2);
v_l_3477_ = lean_ctor_get(v_t_3473_, 3);
v_r_3478_ = lean_ctor_get(v_t_3473_, 4);
v___x_3479_ = l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0(v_k_3474_, v_k_3475_);
switch(v___x_3479_)
{
case 0:
{
v_t_3473_ = v_l_3477_;
goto _start;
}
case 1:
{
lean_object* v___x_3481_; 
lean_inc(v_v_3476_);
v___x_3481_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3481_, 0, v_v_3476_);
return v___x_3481_;
}
default: 
{
v_t_3473_ = v_r_3478_;
goto _start;
}
}
}
else
{
lean_object* v___x_3483_; 
v___x_3483_ = lean_box(0);
return v___x_3483_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Level_isEquiv_spec__0___redArg___boxed(lean_object* v_t_3484_, lean_object* v_k_3485_){
_start:
{
lean_object* v_res_3486_; 
v_res_3486_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Level_isEquiv_spec__0___redArg(v_t_3484_, v_k_3485_);
lean_dec(v_k_3485_);
lean_dec(v_t_3484_);
return v_res_3486_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_isEquiv_spec__2(uint8_t v___x_3487_, lean_object* v___x_3488_, lean_object* v_init_3489_, lean_object* v_x_3490_){
_start:
{
if (lean_obj_tag(v_x_3490_) == 0)
{
lean_object* v_k_3491_; lean_object* v_v_3492_; lean_object* v_l_3493_; lean_object* v_r_3494_; lean_object* v___x_3495_; 
v_k_3491_ = lean_ctor_get(v_x_3490_, 1);
v_v_3492_ = lean_ctor_get(v_x_3490_, 2);
v_l_3493_ = lean_ctor_get(v_x_3490_, 3);
v_r_3494_ = lean_ctor_get(v_x_3490_, 4);
v___x_3495_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_isEquiv_spec__2(v___x_3487_, v___x_3488_, v_init_3489_, v_l_3493_);
if (lean_obj_tag(v___x_3495_) == 0)
{
return v___x_3495_;
}
else
{
lean_object* v___x_3497_; uint8_t v_isShared_3498_; uint8_t v_isSharedCheck_3512_; 
v_isSharedCheck_3512_ = !lean_is_exclusive(v___x_3495_);
if (v_isSharedCheck_3512_ == 0)
{
lean_object* v_unused_3513_; 
v_unused_3513_ = lean_ctor_get(v___x_3495_, 0);
lean_dec(v_unused_3513_);
v___x_3497_ = v___x_3495_;
v_isShared_3498_ = v_isSharedCheck_3512_;
goto v_resetjp_3496_;
}
else
{
lean_dec(v___x_3495_);
v___x_3497_ = lean_box(0);
v_isShared_3498_ = v_isSharedCheck_3512_;
goto v_resetjp_3496_;
}
v_resetjp_3496_:
{
lean_object* v___x_3499_; lean_object* v___x_3507_; lean_object* v___x_3508_; uint8_t v___x_3509_; 
v___x_3499_ = lean_box(0);
v___x_3507_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Level_isEquiv_spec__0___redArg(v___x_3488_, v_k_3491_);
lean_inc(v_v_3492_);
v___x_3508_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3508_, 0, v_v_3492_);
v___x_3509_ = l_instBEqOption_beq___at___00Lean_Level_isEquiv_spec__1(v___x_3507_, v___x_3508_);
lean_dec_ref_known(v___x_3508_, 1);
lean_dec(v___x_3507_);
if (v___x_3509_ == 0)
{
goto v___jp_3500_;
}
else
{
if (v___x_3487_ == 0)
{
lean_object* v___x_3510_; 
lean_del_object(v___x_3497_);
v___x_3510_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__11));
v_init_3489_ = v___x_3510_;
v_x_3490_ = v_r_3494_;
goto _start;
}
else
{
goto v___jp_3500_;
}
}
v___jp_3500_:
{
lean_object* v___x_3501_; lean_object* v___x_3502_; lean_object* v___x_3503_; lean_object* v___x_3505_; 
v___x_3501_ = lean_box(v___x_3487_);
v___x_3502_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3502_, 0, v___x_3501_);
v___x_3503_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3503_, 0, v___x_3502_);
lean_ctor_set(v___x_3503_, 1, v___x_3499_);
if (v_isShared_3498_ == 0)
{
lean_ctor_set_tag(v___x_3497_, 0);
lean_ctor_set(v___x_3497_, 0, v___x_3503_);
v___x_3505_ = v___x_3497_;
goto v_reusejp_3504_;
}
else
{
lean_object* v_reuseFailAlloc_3506_; 
v_reuseFailAlloc_3506_ = lean_alloc_ctor(0, 1, 0);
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
}
}
else
{
lean_object* v___x_3514_; 
v___x_3514_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3514_, 0, v_init_3489_);
return v___x_3514_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_isEquiv_spec__2___boxed(lean_object* v___x_3515_, lean_object* v___x_3516_, lean_object* v_init_3517_, lean_object* v_x_3518_){
_start:
{
uint8_t v___x_589__boxed_3519_; lean_object* v_res_3520_; 
v___x_589__boxed_3519_ = lean_unbox(v___x_3515_);
v_res_3520_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_isEquiv_spec__2(v___x_589__boxed_3519_, v___x_3516_, v_init_3517_, v_x_3518_);
lean_dec(v_x_3518_);
lean_dec(v___x_3516_);
return v_res_3520_;
}
}
LEAN_EXPORT uint8_t lean_level_is_equiv(lean_object* v_u_3521_, lean_object* v_v_3522_){
_start:
{
lean_object* v___y_3524_; uint8_t v___x_3529_; uint8_t v___x_3530_; 
v___x_3529_ = lean_level_eq(v_u_3521_, v_v_3522_);
v___x_3530_ = 1;
if (v___x_3529_ == 0)
{
lean_object* v_un_3531_; lean_object* v_vn_3532_; uint8_t v___x_3533_; 
v_un_3531_ = l_Lean_Level_normalize(v_u_3521_);
v_vn_3532_ = l_Lean_Level_normalize(v_v_3522_);
v___x_3533_ = lean_level_eq(v_un_3531_, v_vn_3532_);
if (v___x_3533_ == 0)
{
lean_object* v___x_3534_; lean_object* v___x_3535_; lean_object* v___y_3541_; lean_object* v___x_3546_; lean_object* v___x_3547_; lean_object* v_a_3548_; 
v___x_3534_ = l_Lean_Level_Canonical_normalize(v_un_3531_);
v___x_3535_ = l_Lean_Level_Canonical_normalize(v_vn_3532_);
v___x_3546_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__11));
v___x_3547_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_isEquiv_spec__2(v___x_3533_, v___x_3535_, v___x_3546_, v___x_3534_);
v_a_3548_ = lean_ctor_get(v___x_3547_, 0);
lean_inc(v_a_3548_);
lean_dec_ref(v___x_3547_);
v___y_3541_ = v_a_3548_;
goto v___jp_3540_;
v___jp_3536_:
{
lean_object* v___x_3537_; lean_object* v___x_3538_; lean_object* v_a_3539_; 
v___x_3537_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__11));
v___x_3538_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_isEquiv_spec__2(v___x_3533_, v___x_3534_, v___x_3537_, v___x_3535_);
lean_dec(v___x_3535_);
lean_dec(v___x_3534_);
v_a_3539_ = lean_ctor_get(v___x_3538_, 0);
lean_inc(v_a_3539_);
lean_dec_ref(v___x_3538_);
v___y_3524_ = v_a_3539_;
goto v___jp_3523_;
}
v___jp_3540_:
{
lean_object* v_fst_3542_; 
v_fst_3542_ = lean_ctor_get(v___y_3541_, 0);
lean_inc(v_fst_3542_);
lean_dec_ref(v___y_3541_);
if (lean_obj_tag(v_fst_3542_) == 0)
{
goto v___jp_3536_;
}
else
{
lean_object* v_val_3543_; uint8_t v___x_3544_; 
v_val_3543_ = lean_ctor_get(v_fst_3542_, 0);
lean_inc(v_val_3543_);
lean_dec_ref_known(v_fst_3542_, 1);
v___x_3544_ = lean_unbox(v_val_3543_);
if (v___x_3544_ == 0)
{
uint8_t v___x_3545_; 
lean_dec(v___x_3535_);
lean_dec(v___x_3534_);
v___x_3545_ = lean_unbox(v_val_3543_);
lean_dec(v_val_3543_);
return v___x_3545_;
}
else
{
lean_dec(v_val_3543_);
goto v___jp_3536_;
}
}
}
}
else
{
lean_dec(v_vn_3532_);
lean_dec(v_un_3531_);
return v___x_3530_;
}
}
else
{
return v___x_3530_;
}
v___jp_3523_:
{
lean_object* v_fst_3525_; 
v_fst_3525_ = lean_ctor_get(v___y_3524_, 0);
lean_inc(v_fst_3525_);
lean_dec_ref(v___y_3524_);
if (lean_obj_tag(v_fst_3525_) == 0)
{
uint8_t v___x_3526_; 
v___x_3526_ = 1;
return v___x_3526_;
}
else
{
lean_object* v_val_3527_; uint8_t v___x_3528_; 
v_val_3527_ = lean_ctor_get(v_fst_3525_, 0);
lean_inc(v_val_3527_);
lean_dec_ref_known(v_fst_3525_, 1);
v___x_3528_ = lean_unbox(v_val_3527_);
lean_dec(v_val_3527_);
return v___x_3528_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_isEquiv___boxed(lean_object* v_u_3549_, lean_object* v_v_3550_){
_start:
{
uint8_t v_res_3551_; lean_object* v_r_3552_; 
v_res_3551_ = lean_level_is_equiv(v_u_3549_, v_v_3550_);
lean_dec(v_v_3550_);
lean_dec(v_u_3549_);
v_r_3552_ = lean_box(v_res_3551_);
return v_r_3552_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Level_isEquiv_spec__0(lean_object* v_00_u03b4_3553_, lean_object* v_t_3554_, lean_object* v_k_3555_){
_start:
{
lean_object* v___x_3556_; 
v___x_3556_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Level_isEquiv_spec__0___redArg(v_t_3554_, v_k_3555_);
return v___x_3556_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Level_isEquiv_spec__0___boxed(lean_object* v_00_u03b4_3557_, lean_object* v_t_3558_, lean_object* v_k_3559_){
_start:
{
lean_object* v_res_3560_; 
v_res_3560_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Level_isEquiv_spec__0(v_00_u03b4_3557_, v_t_3558_, v_k_3559_);
lean_dec(v_k_3559_);
lean_dec(v_t_3558_);
return v_res_3560_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_dec(lean_object* v_x_3561_){
_start:
{
lean_object* v_l_u2081_3563_; lean_object* v_l_u2082_3564_; 
switch(lean_obj_tag(v_x_3561_))
{
case 1:
{
lean_object* v_a_3577_; lean_object* v___x_3578_; 
v_a_3577_ = lean_ctor_get(v_x_3561_, 0);
lean_inc(v_a_3577_);
v___x_3578_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3578_, 0, v_a_3577_);
return v___x_3578_;
}
case 2:
{
lean_object* v_a_3579_; lean_object* v_a_3580_; 
v_a_3579_ = lean_ctor_get(v_x_3561_, 0);
v_a_3580_ = lean_ctor_get(v_x_3561_, 1);
v_l_u2081_3563_ = v_a_3579_;
v_l_u2082_3564_ = v_a_3580_;
goto v___jp_3562_;
}
case 3:
{
lean_object* v_a_3581_; lean_object* v_a_3582_; 
v_a_3581_ = lean_ctor_get(v_x_3561_, 0);
v_a_3582_ = lean_ctor_get(v_x_3561_, 1);
v_l_u2081_3563_ = v_a_3581_;
v_l_u2082_3564_ = v_a_3582_;
goto v___jp_3562_;
}
default: 
{
lean_object* v___x_3583_; 
v___x_3583_ = lean_box(0);
return v___x_3583_;
}
}
v___jp_3562_:
{
lean_object* v___x_3565_; 
v___x_3565_ = l_Lean_Level_dec(v_l_u2081_3563_);
if (lean_obj_tag(v___x_3565_) == 0)
{
return v___x_3565_;
}
else
{
lean_object* v_val_3566_; lean_object* v___x_3567_; 
v_val_3566_ = lean_ctor_get(v___x_3565_, 0);
lean_inc(v_val_3566_);
lean_dec_ref_known(v___x_3565_, 1);
v___x_3567_ = l_Lean_Level_dec(v_l_u2082_3564_);
if (lean_obj_tag(v___x_3567_) == 0)
{
lean_dec(v_val_3566_);
return v___x_3567_;
}
else
{
lean_object* v_val_3568_; lean_object* v___x_3570_; uint8_t v_isShared_3571_; uint8_t v_isSharedCheck_3576_; 
v_val_3568_ = lean_ctor_get(v___x_3567_, 0);
v_isSharedCheck_3576_ = !lean_is_exclusive(v___x_3567_);
if (v_isSharedCheck_3576_ == 0)
{
v___x_3570_ = v___x_3567_;
v_isShared_3571_ = v_isSharedCheck_3576_;
goto v_resetjp_3569_;
}
else
{
lean_inc(v_val_3568_);
lean_dec(v___x_3567_);
v___x_3570_ = lean_box(0);
v_isShared_3571_ = v_isSharedCheck_3576_;
goto v_resetjp_3569_;
}
v_resetjp_3569_:
{
lean_object* v___x_3572_; lean_object* v___x_3574_; 
v___x_3572_ = l_Lean_Level_max___override(v_val_3566_, v_val_3568_);
if (v_isShared_3571_ == 0)
{
lean_ctor_set(v___x_3570_, 0, v___x_3572_);
v___x_3574_ = v___x_3570_;
goto v_reusejp_3573_;
}
else
{
lean_object* v_reuseFailAlloc_3575_; 
v_reuseFailAlloc_3575_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3575_, 0, v___x_3572_);
v___x_3574_ = v_reuseFailAlloc_3575_;
goto v_reusejp_3573_;
}
v_reusejp_3573_:
{
return v___x_3574_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_dec___boxed(lean_object* v_x_3584_){
_start:
{
lean_object* v_res_3585_; 
v_res_3585_ = l_Lean_Level_dec(v_x_3584_);
lean_dec(v_x_3584_);
return v_res_3585_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_ctorIdx___impl(lean_object* v_x_3586_){
_start:
{
lean_object* v___x_3587_; 
v___x_3587_ = lean_obj_tag_nat(v_x_3586_);
return v___x_3587_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_ctorIdx___impl___boxed(lean_object* v_x_3588_){
_start:
{
lean_object* v_res_3589_; 
v_res_3589_ = l_Lean_Level_PP_Result_ctorIdx___impl(v_x_3588_);
lean_dec_ref(v_x_3588_);
return v_res_3589_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_ctorElim___redArg(lean_object* v_t_3590_, lean_object* v_k_3591_){
_start:
{
if (lean_obj_tag(v_t_3590_) == 2)
{
lean_object* v_a_3592_; lean_object* v_a_3593_; lean_object* v___x_3594_; 
v_a_3592_ = lean_ctor_get(v_t_3590_, 0);
lean_inc_ref(v_a_3592_);
v_a_3593_ = lean_ctor_get(v_t_3590_, 1);
lean_inc(v_a_3593_);
lean_dec_ref_known(v_t_3590_, 2);
v___x_3594_ = lean_apply_2(v_k_3591_, v_a_3592_, v_a_3593_);
return v___x_3594_;
}
else
{
lean_object* v_a_3595_; lean_object* v___x_3596_; 
v_a_3595_ = lean_ctor_get(v_t_3590_, 0);
lean_inc(v_a_3595_);
lean_dec_ref(v_t_3590_);
v___x_3596_ = lean_apply_1(v_k_3591_, v_a_3595_);
return v___x_3596_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_ctorElim(lean_object* v_motive__1_3597_, lean_object* v_ctorIdx_3598_, lean_object* v_t_3599_, lean_object* v_h_3600_, lean_object* v_k_3601_){
_start:
{
lean_object* v___x_3602_; 
v___x_3602_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3599_, v_k_3601_);
return v___x_3602_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_ctorElim___boxed(lean_object* v_motive__1_3603_, lean_object* v_ctorIdx_3604_, lean_object* v_t_3605_, lean_object* v_h_3606_, lean_object* v_k_3607_){
_start:
{
lean_object* v_res_3608_; 
v_res_3608_ = l_Lean_Level_PP_Result_ctorElim(v_motive__1_3603_, v_ctorIdx_3604_, v_t_3605_, v_h_3606_, v_k_3607_);
lean_dec(v_ctorIdx_3604_);
return v_res_3608_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_leaf_elim___redArg(lean_object* v_t_3609_, lean_object* v_leaf_3610_){
_start:
{
lean_object* v___x_3611_; 
v___x_3611_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3609_, v_leaf_3610_);
return v___x_3611_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_leaf_elim(lean_object* v_motive__1_3612_, lean_object* v_t_3613_, lean_object* v_h_3614_, lean_object* v_leaf_3615_){
_start:
{
lean_object* v___x_3616_; 
v___x_3616_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3613_, v_leaf_3615_);
return v___x_3616_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_num_elim___redArg(lean_object* v_t_3617_, lean_object* v_num_3618_){
_start:
{
lean_object* v___x_3619_; 
v___x_3619_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3617_, v_num_3618_);
return v___x_3619_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_num_elim(lean_object* v_motive__1_3620_, lean_object* v_t_3621_, lean_object* v_h_3622_, lean_object* v_num_3623_){
_start:
{
lean_object* v___x_3624_; 
v___x_3624_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3621_, v_num_3623_);
return v___x_3624_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_offset_elim___redArg(lean_object* v_t_3625_, lean_object* v_offset_3626_){
_start:
{
lean_object* v___x_3627_; 
v___x_3627_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3625_, v_offset_3626_);
return v___x_3627_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_offset_elim(lean_object* v_motive__1_3628_, lean_object* v_t_3629_, lean_object* v_h_3630_, lean_object* v_offset_3631_){
_start:
{
lean_object* v___x_3632_; 
v___x_3632_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3629_, v_offset_3631_);
return v___x_3632_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_maxNode_elim___redArg(lean_object* v_t_3633_, lean_object* v_maxNode_3634_){
_start:
{
lean_object* v___x_3635_; 
v___x_3635_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3633_, v_maxNode_3634_);
return v___x_3635_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_maxNode_elim(lean_object* v_motive__1_3636_, lean_object* v_t_3637_, lean_object* v_h_3638_, lean_object* v_maxNode_3639_){
_start:
{
lean_object* v___x_3640_; 
v___x_3640_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3637_, v_maxNode_3639_);
return v___x_3640_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_imaxNode_elim___redArg(lean_object* v_t_3641_, lean_object* v_imaxNode_3642_){
_start:
{
lean_object* v___x_3643_; 
v___x_3643_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3641_, v_imaxNode_3642_);
return v___x_3643_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_imaxNode_elim(lean_object* v_motive__1_3644_, lean_object* v_t_3645_, lean_object* v_h_3646_, lean_object* v_imaxNode_3647_){
_start:
{
lean_object* v___x_3648_; 
v___x_3648_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3645_, v_imaxNode_3647_);
return v___x_3648_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_succ(lean_object* v_x_3649_){
_start:
{
switch(lean_obj_tag(v_x_3649_))
{
case 2:
{
lean_object* v_a_3650_; lean_object* v_a_3651_; lean_object* v___x_3653_; uint8_t v_isShared_3654_; uint8_t v_isSharedCheck_3660_; 
v_a_3650_ = lean_ctor_get(v_x_3649_, 0);
v_a_3651_ = lean_ctor_get(v_x_3649_, 1);
v_isSharedCheck_3660_ = !lean_is_exclusive(v_x_3649_);
if (v_isSharedCheck_3660_ == 0)
{
v___x_3653_ = v_x_3649_;
v_isShared_3654_ = v_isSharedCheck_3660_;
goto v_resetjp_3652_;
}
else
{
lean_inc(v_a_3651_);
lean_inc(v_a_3650_);
lean_dec(v_x_3649_);
v___x_3653_ = lean_box(0);
v_isShared_3654_ = v_isSharedCheck_3660_;
goto v_resetjp_3652_;
}
v_resetjp_3652_:
{
lean_object* v___x_3655_; lean_object* v___x_3656_; lean_object* v___x_3658_; 
v___x_3655_ = lean_unsigned_to_nat(1u);
v___x_3656_ = lean_nat_add(v_a_3651_, v___x_3655_);
lean_dec(v_a_3651_);
if (v_isShared_3654_ == 0)
{
lean_ctor_set(v___x_3653_, 1, v___x_3656_);
v___x_3658_ = v___x_3653_;
goto v_reusejp_3657_;
}
else
{
lean_object* v_reuseFailAlloc_3659_; 
v_reuseFailAlloc_3659_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3659_, 0, v_a_3650_);
lean_ctor_set(v_reuseFailAlloc_3659_, 1, v___x_3656_);
v___x_3658_ = v_reuseFailAlloc_3659_;
goto v_reusejp_3657_;
}
v_reusejp_3657_:
{
return v___x_3658_;
}
}
}
case 1:
{
lean_object* v_a_3661_; lean_object* v___x_3663_; uint8_t v_isShared_3664_; uint8_t v_isSharedCheck_3670_; 
v_a_3661_ = lean_ctor_get(v_x_3649_, 0);
v_isSharedCheck_3670_ = !lean_is_exclusive(v_x_3649_);
if (v_isSharedCheck_3670_ == 0)
{
v___x_3663_ = v_x_3649_;
v_isShared_3664_ = v_isSharedCheck_3670_;
goto v_resetjp_3662_;
}
else
{
lean_inc(v_a_3661_);
lean_dec(v_x_3649_);
v___x_3663_ = lean_box(0);
v_isShared_3664_ = v_isSharedCheck_3670_;
goto v_resetjp_3662_;
}
v_resetjp_3662_:
{
lean_object* v___x_3665_; lean_object* v___x_3666_; lean_object* v___x_3668_; 
v___x_3665_ = lean_unsigned_to_nat(1u);
v___x_3666_ = lean_nat_add(v_a_3661_, v___x_3665_);
lean_dec(v_a_3661_);
if (v_isShared_3664_ == 0)
{
lean_ctor_set(v___x_3663_, 0, v___x_3666_);
v___x_3668_ = v___x_3663_;
goto v_reusejp_3667_;
}
else
{
lean_object* v_reuseFailAlloc_3669_; 
v_reuseFailAlloc_3669_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3669_, 0, v___x_3666_);
v___x_3668_ = v_reuseFailAlloc_3669_;
goto v_reusejp_3667_;
}
v_reusejp_3667_:
{
return v___x_3668_;
}
}
}
default: 
{
lean_object* v___x_3671_; lean_object* v___x_3672_; 
v___x_3671_ = lean_unsigned_to_nat(1u);
v___x_3672_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3672_, 0, v_x_3649_);
lean_ctor_set(v___x_3672_, 1, v___x_3671_);
return v___x_3672_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_max(lean_object* v_x_3673_, lean_object* v_x_3674_){
_start:
{
if (lean_obj_tag(v_x_3674_) == 3)
{
lean_object* v_a_3675_; lean_object* v___x_3677_; uint8_t v_isShared_3678_; uint8_t v_isSharedCheck_3683_; 
v_a_3675_ = lean_ctor_get(v_x_3674_, 0);
v_isSharedCheck_3683_ = !lean_is_exclusive(v_x_3674_);
if (v_isSharedCheck_3683_ == 0)
{
v___x_3677_ = v_x_3674_;
v_isShared_3678_ = v_isSharedCheck_3683_;
goto v_resetjp_3676_;
}
else
{
lean_inc(v_a_3675_);
lean_dec(v_x_3674_);
v___x_3677_ = lean_box(0);
v_isShared_3678_ = v_isSharedCheck_3683_;
goto v_resetjp_3676_;
}
v_resetjp_3676_:
{
lean_object* v___x_3679_; lean_object* v___x_3681_; 
v___x_3679_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3679_, 0, v_x_3673_);
lean_ctor_set(v___x_3679_, 1, v_a_3675_);
if (v_isShared_3678_ == 0)
{
lean_ctor_set(v___x_3677_, 0, v___x_3679_);
v___x_3681_ = v___x_3677_;
goto v_reusejp_3680_;
}
else
{
lean_object* v_reuseFailAlloc_3682_; 
v_reuseFailAlloc_3682_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3682_, 0, v___x_3679_);
v___x_3681_ = v_reuseFailAlloc_3682_;
goto v_reusejp_3680_;
}
v_reusejp_3680_:
{
return v___x_3681_;
}
}
}
else
{
lean_object* v___x_3684_; lean_object* v___x_3685_; lean_object* v___x_3686_; lean_object* v___x_3687_; 
v___x_3684_ = lean_box(0);
v___x_3685_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3685_, 0, v_x_3674_);
lean_ctor_set(v___x_3685_, 1, v___x_3684_);
v___x_3686_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3686_, 0, v_x_3673_);
lean_ctor_set(v___x_3686_, 1, v___x_3685_);
v___x_3687_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3687_, 0, v___x_3686_);
return v___x_3687_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_imax(lean_object* v_x_3688_, lean_object* v_x_3689_){
_start:
{
if (lean_obj_tag(v_x_3689_) == 4)
{
lean_object* v_a_3690_; lean_object* v___x_3692_; uint8_t v_isShared_3693_; uint8_t v_isSharedCheck_3698_; 
v_a_3690_ = lean_ctor_get(v_x_3689_, 0);
v_isSharedCheck_3698_ = !lean_is_exclusive(v_x_3689_);
if (v_isSharedCheck_3698_ == 0)
{
v___x_3692_ = v_x_3689_;
v_isShared_3693_ = v_isSharedCheck_3698_;
goto v_resetjp_3691_;
}
else
{
lean_inc(v_a_3690_);
lean_dec(v_x_3689_);
v___x_3692_ = lean_box(0);
v_isShared_3693_ = v_isSharedCheck_3698_;
goto v_resetjp_3691_;
}
v_resetjp_3691_:
{
lean_object* v___x_3694_; lean_object* v___x_3696_; 
v___x_3694_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3694_, 0, v_x_3688_);
lean_ctor_set(v___x_3694_, 1, v_a_3690_);
if (v_isShared_3693_ == 0)
{
lean_ctor_set(v___x_3692_, 0, v___x_3694_);
v___x_3696_ = v___x_3692_;
goto v_reusejp_3695_;
}
else
{
lean_object* v_reuseFailAlloc_3697_; 
v_reuseFailAlloc_3697_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3697_, 0, v___x_3694_);
v___x_3696_ = v_reuseFailAlloc_3697_;
goto v_reusejp_3695_;
}
v_reusejp_3695_:
{
return v___x_3696_;
}
}
}
else
{
lean_object* v___x_3699_; lean_object* v___x_3700_; lean_object* v___x_3701_; lean_object* v___x_3702_; 
v___x_3699_ = lean_box(0);
v___x_3700_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3700_, 0, v_x_3689_);
lean_ctor_set(v___x_3700_, 1, v___x_3699_);
v___x_3701_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3701_, 0, v_x_3688_);
lean_ctor_set(v___x_3701_, 1, v___x_3700_);
v___x_3702_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_3702_, 0, v___x_3701_);
return v___x_3702_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_toResult(lean_object* v_l_3721_, lean_object* v_a_3722_){
_start:
{
switch(lean_obj_tag(v_l_3721_))
{
case 0:
{
lean_object* v___x_3723_; 
v___x_3723_ = ((lean_object*)(l_Lean_Level_PP_toResult___closed__0));
return v___x_3723_;
}
case 1:
{
lean_object* v_a_3724_; lean_object* v___x_3725_; lean_object* v___x_3726_; 
v_a_3724_ = lean_ctor_get(v_l_3721_, 0);
lean_inc(v_a_3724_);
lean_dec_ref_known(v_l_3721_, 1);
v___x_3725_ = l_Lean_Level_PP_toResult(v_a_3724_, v_a_3722_);
v___x_3726_ = l_Lean_Level_PP_Result_succ(v___x_3725_);
return v___x_3726_;
}
case 2:
{
lean_object* v_a_3727_; lean_object* v_a_3728_; lean_object* v___x_3729_; lean_object* v___x_3730_; lean_object* v___x_3731_; 
v_a_3727_ = lean_ctor_get(v_l_3721_, 0);
lean_inc(v_a_3727_);
v_a_3728_ = lean_ctor_get(v_l_3721_, 1);
lean_inc(v_a_3728_);
lean_dec_ref_known(v_l_3721_, 2);
v___x_3729_ = l_Lean_Level_PP_toResult(v_a_3727_, v_a_3722_);
v___x_3730_ = l_Lean_Level_PP_toResult(v_a_3728_, v_a_3722_);
v___x_3731_ = l_Lean_Level_PP_Result_max(v___x_3729_, v___x_3730_);
return v___x_3731_;
}
case 3:
{
lean_object* v_a_3732_; lean_object* v_a_3733_; lean_object* v___x_3734_; lean_object* v___x_3735_; lean_object* v___x_3736_; 
v_a_3732_ = lean_ctor_get(v_l_3721_, 0);
lean_inc(v_a_3732_);
v_a_3733_ = lean_ctor_get(v_l_3721_, 1);
lean_inc(v_a_3733_);
lean_dec_ref_known(v_l_3721_, 2);
v___x_3734_ = l_Lean_Level_PP_toResult(v_a_3732_, v_a_3722_);
v___x_3735_ = l_Lean_Level_PP_toResult(v_a_3733_, v_a_3722_);
v___x_3736_ = l_Lean_Level_PP_Result_imax(v___x_3734_, v___x_3735_);
return v___x_3736_;
}
case 4:
{
lean_object* v_a_3737_; lean_object* v___x_3738_; 
v_a_3737_ = lean_ctor_get(v_l_3721_, 0);
lean_inc(v_a_3737_);
lean_dec_ref_known(v_l_3721_, 1);
v___x_3738_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3738_, 0, v_a_3737_);
return v___x_3738_;
}
default: 
{
uint8_t v_mvars_3739_; 
v_mvars_3739_ = lean_ctor_get_uint8(v_a_3722_, sizeof(void*)*1);
if (v_mvars_3739_ == 0)
{
lean_object* v___x_3740_; 
lean_dec_ref_known(v_l_3721_, 1);
v___x_3740_ = ((lean_object*)(l_Lean_Level_PP_toResult___closed__3));
return v___x_3740_;
}
else
{
lean_object* v_a_3741_; lean_object* v_lIndex_x3f_3742_; lean_object* v___x_3743_; 
v_a_3741_ = lean_ctor_get(v_l_3721_, 0);
lean_inc_n(v_a_3741_, 2);
lean_dec_ref_known(v_l_3721_, 1);
v_lIndex_x3f_3742_ = lean_ctor_get(v_a_3722_, 0);
lean_inc_ref(v_lIndex_x3f_3742_);
v___x_3743_ = lean_apply_1(v_lIndex_x3f_3742_, v_a_3741_);
if (lean_obj_tag(v___x_3743_) == 1)
{
lean_object* v_val_3744_; lean_object* v___x_3746_; uint8_t v_isShared_3747_; uint8_t v_isSharedCheck_3755_; 
lean_dec(v_a_3741_);
v_val_3744_ = lean_ctor_get(v___x_3743_, 0);
v_isSharedCheck_3755_ = !lean_is_exclusive(v___x_3743_);
if (v_isSharedCheck_3755_ == 0)
{
v___x_3746_ = v___x_3743_;
v_isShared_3747_ = v_isSharedCheck_3755_;
goto v_resetjp_3745_;
}
else
{
lean_inc(v_val_3744_);
lean_dec(v___x_3743_);
v___x_3746_ = lean_box(0);
v_isShared_3747_ = v_isSharedCheck_3755_;
goto v_resetjp_3745_;
}
v_resetjp_3745_:
{
lean_object* v___x_3748_; lean_object* v___x_3749_; lean_object* v___x_3750_; lean_object* v___x_3751_; lean_object* v___x_3753_; 
v___x_3748_ = ((lean_object*)(l_Lean_Level_PP_toResult___closed__5));
v___x_3749_ = lean_unsigned_to_nat(1u);
v___x_3750_ = lean_nat_add(v_val_3744_, v___x_3749_);
lean_dec(v_val_3744_);
v___x_3751_ = l_Lean_Name_num___override(v___x_3748_, v___x_3750_);
if (v_isShared_3747_ == 0)
{
lean_ctor_set_tag(v___x_3746_, 0);
lean_ctor_set(v___x_3746_, 0, v___x_3751_);
v___x_3753_ = v___x_3746_;
goto v_reusejp_3752_;
}
else
{
lean_object* v_reuseFailAlloc_3754_; 
v_reuseFailAlloc_3754_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3754_, 0, v___x_3751_);
v___x_3753_ = v_reuseFailAlloc_3754_;
goto v_reusejp_3752_;
}
v_reusejp_3752_:
{
return v___x_3753_;
}
}
}
else
{
lean_object* v___x_3756_; lean_object* v___x_3757_; lean_object* v___x_3758_; lean_object* v___x_3759_; 
lean_dec(v___x_3743_);
v___x_3756_ = ((lean_object*)(l_Lean_Level_PP_toResult___closed__7));
v___x_3757_ = ((lean_object*)(l_Lean_Level_PP_toResult___closed__9));
v___x_3758_ = l_Lean_Name_replacePrefix(v_a_3741_, v___x_3756_, v___x_3757_);
v___x_3759_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3759_, 0, v___x_3758_);
return v___x_3759_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_toResult___boxed(lean_object* v_l_3760_, lean_object* v_a_3761_){
_start:
{
lean_object* v_res_3762_; 
v_res_3762_ = l_Lean_Level_PP_toResult(v_l_3760_, v_a_3761_);
lean_dec_ref(v_a_3761_);
return v_res_3762_;
}
}
static lean_object* _init_l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__1(void){
_start:
{
lean_object* v___x_3764_; lean_object* v___x_3765_; 
v___x_3764_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__0));
v___x_3765_ = lean_string_length(v___x_3764_);
return v___x_3765_;
}
}
static lean_object* _init_l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__2(void){
_start:
{
lean_object* v___x_3766_; lean_object* v___x_3767_; 
v___x_3766_ = lean_obj_once(&l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__1, &l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__1_once, _init_l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__1);
v___x_3767_ = lean_nat_to_int(v___x_3766_);
return v___x_3767_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse(lean_object* v_x_3772_, uint8_t v_x_3773_){
_start:
{
if (v_x_3773_ == 0)
{
lean_object* v___x_3774_; lean_object* v___x_3775_; lean_object* v___x_3776_; lean_object* v___x_3777_; lean_object* v___x_3778_; lean_object* v___x_3779_; uint8_t v___x_3780_; lean_object* v___x_3781_; 
v___x_3774_ = lean_obj_once(&l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__2, &l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__2_once, _init_l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__2);
v___x_3775_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__3));
v___x_3776_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3776_, 0, v___x_3775_);
lean_ctor_set(v___x_3776_, 1, v_x_3772_);
v___x_3777_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__4));
v___x_3778_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3778_, 0, v___x_3776_);
lean_ctor_set(v___x_3778_, 1, v___x_3777_);
v___x_3779_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3779_, 0, v___x_3774_);
lean_ctor_set(v___x_3779_, 1, v___x_3778_);
v___x_3780_ = 0;
v___x_3781_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3781_, 0, v___x_3779_);
lean_ctor_set_uint8(v___x_3781_, sizeof(void*)*1, v___x_3780_);
return v___x_3781_;
}
else
{
return v_x_3772_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___boxed(lean_object* v_x_3782_, lean_object* v_x_3783_){
_start:
{
uint8_t v_x_57__boxed_3784_; lean_object* v_res_3785_; 
v_x_57__boxed_3784_ = lean_unbox(v_x_3783_);
v_res_3785_ = l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse(v_x_3782_, v_x_57__boxed_3784_);
return v_res_3785_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_format(lean_object* v_x_3795_, uint8_t v_x_3796_){
_start:
{
switch(lean_obj_tag(v_x_3795_))
{
case 0:
{
lean_object* v_a_3797_; lean_object* v___x_3799_; uint8_t v_isShared_3800_; uint8_t v_isSharedCheck_3806_; 
v_a_3797_ = lean_ctor_get(v_x_3795_, 0);
v_isSharedCheck_3806_ = !lean_is_exclusive(v_x_3795_);
if (v_isSharedCheck_3806_ == 0)
{
v___x_3799_ = v_x_3795_;
v_isShared_3800_ = v_isSharedCheck_3806_;
goto v_resetjp_3798_;
}
else
{
lean_inc(v_a_3797_);
lean_dec(v_x_3795_);
v___x_3799_ = lean_box(0);
v_isShared_3800_ = v_isSharedCheck_3806_;
goto v_resetjp_3798_;
}
v_resetjp_3798_:
{
uint8_t v___x_3801_; lean_object* v___x_3802_; lean_object* v___x_3804_; 
v___x_3801_ = 1;
v___x_3802_ = l_Lean_Name_toString(v_a_3797_, v___x_3801_);
if (v_isShared_3800_ == 0)
{
lean_ctor_set_tag(v___x_3799_, 3);
lean_ctor_set(v___x_3799_, 0, v___x_3802_);
v___x_3804_ = v___x_3799_;
goto v_reusejp_3803_;
}
else
{
lean_object* v_reuseFailAlloc_3805_; 
v_reuseFailAlloc_3805_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3805_, 0, v___x_3802_);
v___x_3804_ = v_reuseFailAlloc_3805_;
goto v_reusejp_3803_;
}
v_reusejp_3803_:
{
return v___x_3804_;
}
}
}
case 1:
{
lean_object* v_a_3807_; lean_object* v___x_3809_; uint8_t v_isShared_3810_; uint8_t v_isSharedCheck_3815_; 
v_a_3807_ = lean_ctor_get(v_x_3795_, 0);
v_isSharedCheck_3815_ = !lean_is_exclusive(v_x_3795_);
if (v_isSharedCheck_3815_ == 0)
{
v___x_3809_ = v_x_3795_;
v_isShared_3810_ = v_isSharedCheck_3815_;
goto v_resetjp_3808_;
}
else
{
lean_inc(v_a_3807_);
lean_dec(v_x_3795_);
v___x_3809_ = lean_box(0);
v_isShared_3810_ = v_isSharedCheck_3815_;
goto v_resetjp_3808_;
}
v_resetjp_3808_:
{
lean_object* v___x_3811_; lean_object* v___x_3813_; 
v___x_3811_ = l_Nat_reprFast(v_a_3807_);
lean_dec(v_a_3807_);
if (v_isShared_3810_ == 0)
{
lean_ctor_set_tag(v___x_3809_, 3);
lean_ctor_set(v___x_3809_, 0, v___x_3811_);
v___x_3813_ = v___x_3809_;
goto v_reusejp_3812_;
}
else
{
lean_object* v_reuseFailAlloc_3814_; 
v_reuseFailAlloc_3814_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3814_, 0, v___x_3811_);
v___x_3813_ = v_reuseFailAlloc_3814_;
goto v_reusejp_3812_;
}
v_reusejp_3812_:
{
return v___x_3813_;
}
}
}
case 2:
{
lean_object* v_a_3816_; lean_object* v_a_3817_; lean_object* v___x_3819_; uint8_t v_isShared_3820_; uint8_t v_isSharedCheck_3836_; 
v_a_3816_ = lean_ctor_get(v_x_3795_, 0);
v_a_3817_ = lean_ctor_get(v_x_3795_, 1);
v_isSharedCheck_3836_ = !lean_is_exclusive(v_x_3795_);
if (v_isSharedCheck_3836_ == 0)
{
v___x_3819_ = v_x_3795_;
v_isShared_3820_ = v_isSharedCheck_3836_;
goto v_resetjp_3818_;
}
else
{
lean_inc(v_a_3817_);
lean_inc(v_a_3816_);
lean_dec(v_x_3795_);
v___x_3819_ = lean_box(0);
v_isShared_3820_ = v_isSharedCheck_3836_;
goto v_resetjp_3818_;
}
v_resetjp_3818_:
{
lean_object* v_zero_3821_; uint8_t v_isZero_3822_; 
v_zero_3821_ = lean_unsigned_to_nat(0u);
v_isZero_3822_ = lean_nat_dec_eq(v_a_3817_, v_zero_3821_);
if (v_isZero_3822_ == 1)
{
lean_del_object(v___x_3819_);
lean_dec(v_a_3817_);
v_x_3795_ = v_a_3816_;
goto _start;
}
else
{
lean_object* v_one_3824_; lean_object* v_n_3825_; lean_object* v_f_x27_3826_; lean_object* v___x_3827_; lean_object* v___x_3829_; 
v_one_3824_ = lean_unsigned_to_nat(1u);
v_n_3825_ = lean_nat_sub(v_a_3817_, v_one_3824_);
lean_dec(v_a_3817_);
v_f_x27_3826_ = l_Lean_Level_PP_Result_format(v_a_3816_, v_isZero_3822_);
v___x_3827_ = ((lean_object*)(l_Lean_Level_PP_Result_format___closed__1));
if (v_isShared_3820_ == 0)
{
lean_ctor_set_tag(v___x_3819_, 5);
lean_ctor_set(v___x_3819_, 1, v___x_3827_);
lean_ctor_set(v___x_3819_, 0, v_f_x27_3826_);
v___x_3829_ = v___x_3819_;
goto v_reusejp_3828_;
}
else
{
lean_object* v_reuseFailAlloc_3835_; 
v_reuseFailAlloc_3835_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3835_, 0, v_f_x27_3826_);
lean_ctor_set(v_reuseFailAlloc_3835_, 1, v___x_3827_);
v___x_3829_ = v_reuseFailAlloc_3835_;
goto v_reusejp_3828_;
}
v_reusejp_3828_:
{
lean_object* v___x_3830_; lean_object* v___x_3831_; lean_object* v___x_3832_; lean_object* v___x_3833_; lean_object* v___x_3834_; 
v___x_3830_ = lean_nat_add(v_n_3825_, v_one_3824_);
lean_dec(v_n_3825_);
v___x_3831_ = l_Nat_reprFast(v___x_3830_);
lean_dec(v___x_3830_);
v___x_3832_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3832_, 0, v___x_3831_);
v___x_3833_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3833_, 0, v___x_3829_);
lean_ctor_set(v___x_3833_, 1, v___x_3832_);
v___x_3834_ = l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse(v___x_3833_, v_x_3796_);
return v___x_3834_;
}
}
}
}
case 3:
{
lean_object* v_a_3837_; lean_object* v___x_3838_; lean_object* v___x_3839_; lean_object* v___x_3840_; uint8_t v___x_3841_; lean_object* v___x_3842_; lean_object* v___x_3843_; 
v_a_3837_ = lean_ctor_get(v_x_3795_, 0);
lean_inc(v_a_3837_);
lean_dec_ref_known(v_x_3795_, 1);
v___x_3838_ = ((lean_object*)(l_Lean_Level_PP_Result_format___closed__3));
v___x_3839_ = l___private_Lean_Level_0__Lean_Level_PP_Result_formatLst(v_a_3837_);
v___x_3840_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3840_, 0, v___x_3838_);
lean_ctor_set(v___x_3840_, 1, v___x_3839_);
v___x_3841_ = 0;
v___x_3842_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3842_, 0, v___x_3840_);
lean_ctor_set_uint8(v___x_3842_, sizeof(void*)*1, v___x_3841_);
v___x_3843_ = l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse(v___x_3842_, v_x_3796_);
return v___x_3843_;
}
default: 
{
lean_object* v_a_3844_; lean_object* v___x_3845_; lean_object* v___x_3846_; lean_object* v___x_3847_; uint8_t v___x_3848_; lean_object* v___x_3849_; lean_object* v___x_3850_; 
v_a_3844_ = lean_ctor_get(v_x_3795_, 0);
lean_inc(v_a_3844_);
lean_dec_ref_known(v_x_3795_, 1);
v___x_3845_ = ((lean_object*)(l_Lean_Level_PP_Result_format___closed__5));
v___x_3846_ = l___private_Lean_Level_0__Lean_Level_PP_Result_formatLst(v_a_3844_);
v___x_3847_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3847_, 0, v___x_3845_);
lean_ctor_set(v___x_3847_, 1, v___x_3846_);
v___x_3848_ = 0;
v___x_3849_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3849_, 0, v___x_3847_);
lean_ctor_set_uint8(v___x_3849_, sizeof(void*)*1, v___x_3848_);
v___x_3850_ = l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse(v___x_3849_, v_x_3796_);
return v___x_3850_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_PP_Result_formatLst(lean_object* v_x_3851_){
_start:
{
if (lean_obj_tag(v_x_3851_) == 0)
{
lean_object* v___x_3852_; 
v___x_3852_ = lean_box(0);
return v___x_3852_;
}
else
{
lean_object* v_head_3853_; lean_object* v_tail_3854_; lean_object* v___x_3856_; uint8_t v_isShared_3857_; uint8_t v_isSharedCheck_3866_; 
v_head_3853_ = lean_ctor_get(v_x_3851_, 0);
v_tail_3854_ = lean_ctor_get(v_x_3851_, 1);
v_isSharedCheck_3866_ = !lean_is_exclusive(v_x_3851_);
if (v_isSharedCheck_3866_ == 0)
{
v___x_3856_ = v_x_3851_;
v_isShared_3857_ = v_isSharedCheck_3866_;
goto v_resetjp_3855_;
}
else
{
lean_inc(v_tail_3854_);
lean_inc(v_head_3853_);
lean_dec(v_x_3851_);
v___x_3856_ = lean_box(0);
v_isShared_3857_ = v_isSharedCheck_3866_;
goto v_resetjp_3855_;
}
v_resetjp_3855_:
{
lean_object* v___x_3858_; uint8_t v___x_3859_; lean_object* v___x_3860_; lean_object* v___x_3862_; 
v___x_3858_ = lean_box(1);
v___x_3859_ = 0;
v___x_3860_ = l_Lean_Level_PP_Result_format(v_head_3853_, v___x_3859_);
if (v_isShared_3857_ == 0)
{
lean_ctor_set_tag(v___x_3856_, 5);
lean_ctor_set(v___x_3856_, 1, v___x_3860_);
lean_ctor_set(v___x_3856_, 0, v___x_3858_);
v___x_3862_ = v___x_3856_;
goto v_reusejp_3861_;
}
else
{
lean_object* v_reuseFailAlloc_3865_; 
v_reuseFailAlloc_3865_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3865_, 0, v___x_3858_);
lean_ctor_set(v_reuseFailAlloc_3865_, 1, v___x_3860_);
v___x_3862_ = v_reuseFailAlloc_3865_;
goto v_reusejp_3861_;
}
v_reusejp_3861_:
{
lean_object* v___x_3863_; lean_object* v___x_3864_; 
v___x_3863_ = l___private_Lean_Level_0__Lean_Level_PP_Result_formatLst(v_tail_3854_);
v___x_3864_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3864_, 0, v___x_3862_);
lean_ctor_set(v___x_3864_, 1, v___x_3863_);
return v___x_3864_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_format___boxed(lean_object* v_x_3867_, lean_object* v_x_3868_){
_start:
{
uint8_t v_x_270__boxed_3869_; lean_object* v_res_3870_; 
v_x_270__boxed_3869_ = lean_unbox(v_x_3868_);
v_res_3870_ = l_Lean_Level_PP_Result_format(v_x_3867_, v_x_270__boxed_3869_);
return v_res_3870_;
}
}
static lean_object* _init_l_Lean_Level_PP_Result_quote___closed__0(void){
_start:
{
uint8_t v___x_3871_; lean_object* v___x_3872_; lean_object* v___x_3873_; 
v___x_3871_ = 0;
v___x_3872_ = lean_box(0);
v___x_3873_ = l_Lean_SourceInfo_fromRef(v___x_3872_, v___x_3871_);
return v___x_3873_;
}
}
static lean_object* _init_l_Lean_Level_PP_Result_quote___closed__6(void){
_start:
{
lean_object* v___x_3883_; lean_object* v___x_3884_; lean_object* v___x_3885_; 
v___x_3883_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__0));
v___x_3884_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__0, &l_Lean_Level_PP_Result_quote___closed__0_once, _init_l_Lean_Level_PP_Result_quote___closed__0);
v___x_3885_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3885_, 0, v___x_3884_);
lean_ctor_set(v___x_3885_, 1, v___x_3883_);
return v___x_3885_;
}
}
static lean_object* _init_l_Lean_Level_PP_Result_quote___closed__7(void){
_start:
{
lean_object* v___x_3886_; lean_object* v___x_3887_; lean_object* v___x_3888_; 
v___x_3886_ = ((lean_object*)(l_Lean_instReprData___lam__0___closed__2));
v___x_3887_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__0, &l_Lean_Level_PP_Result_quote___closed__0_once, _init_l_Lean_Level_PP_Result_quote___closed__0);
v___x_3888_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3888_, 0, v___x_3887_);
lean_ctor_set(v___x_3888_, 1, v___x_3886_);
return v___x_3888_;
}
}
static lean_object* _init_l_Lean_Level_PP_Result_quote___closed__12(void){
_start:
{
lean_object* v___x_3901_; lean_object* v___x_3902_; lean_object* v___x_3903_; 
v___x_3901_ = ((lean_object*)(l_Lean_Level_PP_Result_format___closed__2));
v___x_3902_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__0, &l_Lean_Level_PP_Result_quote___closed__0_once, _init_l_Lean_Level_PP_Result_quote___closed__0);
v___x_3903_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3903_, 0, v___x_3902_);
lean_ctor_set(v___x_3903_, 1, v___x_3901_);
return v___x_3903_;
}
}
static lean_object* _init_l_Lean_Level_PP_Result_quote___closed__15(void){
_start:
{
lean_object* v___x_3907_; 
v___x_3907_ = l_Array_mkArray0___redArg();
return v___x_3907_;
}
}
static lean_object* _init_l_Lean_Level_PP_Result_quote___closed__17(void){
_start:
{
lean_object* v___x_3913_; lean_object* v___x_3914_; lean_object* v___x_3915_; 
v___x_3913_ = ((lean_object*)(l_Lean_Level_PP_Result_format___closed__4));
v___x_3914_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__0, &l_Lean_Level_PP_Result_quote___closed__0_once, _init_l_Lean_Level_PP_Result_quote___closed__0);
v___x_3915_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3915_, 0, v___x_3914_);
lean_ctor_set(v___x_3915_, 1, v___x_3913_);
return v___x_3915_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_quote(lean_object* v_r_3916_, lean_object* v_prec_3917_){
_start:
{
lean_object* v_s_3919_; 
switch(lean_obj_tag(v_r_3916_))
{
case 0:
{
lean_object* v_a_3927_; lean_object* v___x_3928_; 
v_a_3927_ = lean_ctor_get(v_r_3916_, 0);
lean_inc(v_a_3927_);
lean_dec_ref_known(v_r_3916_, 1);
v___x_3928_ = l_Lean_mkIdent(v_a_3927_);
return v___x_3928_;
}
case 1:
{
lean_object* v_a_3929_; lean_object* v___x_3930_; lean_object* v___x_3931_; lean_object* v___x_3932_; 
v_a_3929_ = lean_ctor_get(v_r_3916_, 0);
lean_inc(v_a_3929_);
lean_dec_ref_known(v_r_3916_, 1);
v___x_3930_ = l_Nat_reprFast(v_a_3929_);
lean_dec(v_a_3929_);
v___x_3931_ = lean_box(2);
v___x_3932_ = l_Lean_Syntax_mkNumLit(v___x_3930_, v___x_3931_);
return v___x_3932_;
}
case 2:
{
lean_object* v_a_3933_; lean_object* v_a_3934_; lean_object* v___x_3936_; uint8_t v_isShared_3937_; uint8_t v_isSharedCheck_3957_; 
v_a_3933_ = lean_ctor_get(v_r_3916_, 0);
v_a_3934_ = lean_ctor_get(v_r_3916_, 1);
v_isSharedCheck_3957_ = !lean_is_exclusive(v_r_3916_);
if (v_isSharedCheck_3957_ == 0)
{
v___x_3936_ = v_r_3916_;
v_isShared_3937_ = v_isSharedCheck_3957_;
goto v_resetjp_3935_;
}
else
{
lean_inc(v_a_3934_);
lean_inc(v_a_3933_);
lean_dec(v_r_3916_);
v___x_3936_ = lean_box(0);
v_isShared_3937_ = v_isSharedCheck_3957_;
goto v_resetjp_3935_;
}
v_resetjp_3935_:
{
lean_object* v_zero_3938_; uint8_t v_isZero_3939_; 
v_zero_3938_ = lean_unsigned_to_nat(0u);
v_isZero_3939_ = lean_nat_dec_eq(v_a_3934_, v_zero_3938_);
if (v_isZero_3939_ == 1)
{
lean_del_object(v___x_3936_);
lean_dec(v_a_3934_);
v_r_3916_ = v_a_3933_;
goto _start;
}
else
{
lean_object* v_one_3941_; lean_object* v_n_3942_; lean_object* v___x_3943_; lean_object* v___x_3944_; lean_object* v___x_3945_; lean_object* v___x_3946_; lean_object* v___x_3947_; lean_object* v___x_3948_; lean_object* v___x_3950_; 
v_one_3941_ = lean_unsigned_to_nat(1u);
v_n_3942_ = lean_nat_sub(v_a_3934_, v_one_3941_);
lean_dec(v_a_3934_);
v___x_3943_ = lean_box(0);
v___x_3944_ = l_Lean_SourceInfo_fromRef(v___x_3943_, v_isZero_3939_);
v___x_3945_ = ((lean_object*)(l_Lean_Level_PP_Result_quote___closed__9));
v___x_3946_ = lean_unsigned_to_nat(65u);
v___x_3947_ = l_Lean_Level_PP_Result_quote(v_a_3933_, v___x_3946_);
v___x_3948_ = ((lean_object*)(l_Lean_Level_PP_Result_quote___closed__10));
lean_inc(v___x_3944_);
if (v_isShared_3937_ == 0)
{
lean_ctor_set(v___x_3936_, 1, v___x_3948_);
lean_ctor_set(v___x_3936_, 0, v___x_3944_);
v___x_3950_ = v___x_3936_;
goto v_reusejp_3949_;
}
else
{
lean_object* v_reuseFailAlloc_3956_; 
v_reuseFailAlloc_3956_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3956_, 0, v___x_3944_);
lean_ctor_set(v_reuseFailAlloc_3956_, 1, v___x_3948_);
v___x_3950_ = v_reuseFailAlloc_3956_;
goto v_reusejp_3949_;
}
v_reusejp_3949_:
{
lean_object* v___x_3951_; lean_object* v___x_3952_; lean_object* v___x_3953_; lean_object* v___x_3954_; lean_object* v___x_3955_; 
v___x_3951_ = lean_nat_add(v_n_3942_, v_one_3941_);
lean_dec(v_n_3942_);
v___x_3952_ = l_Nat_reprFast(v___x_3951_);
lean_dec(v___x_3951_);
v___x_3953_ = lean_box(2);
v___x_3954_ = l_Lean_Syntax_mkNumLit(v___x_3952_, v___x_3953_);
v___x_3955_ = l_Lean_Syntax_node3(v___x_3944_, v___x_3945_, v___x_3947_, v___x_3950_, v___x_3954_);
v_s_3919_ = v___x_3955_;
goto v___jp_3918_;
}
}
}
}
case 3:
{
lean_object* v_a_3958_; lean_object* v___x_3959_; lean_object* v___x_3960_; lean_object* v___x_3961_; lean_object* v___x_3962_; lean_object* v___x_3963_; lean_object* v___x_3964_; size_t v_sz_3965_; size_t v___x_3966_; lean_object* v___x_3967_; lean_object* v___x_3968_; lean_object* v___x_3969_; lean_object* v___x_3970_; 
v_a_3958_ = lean_ctor_get(v_r_3916_, 0);
lean_inc(v_a_3958_);
lean_dec_ref_known(v_r_3916_, 1);
v___x_3959_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__0, &l_Lean_Level_PP_Result_quote___closed__0_once, _init_l_Lean_Level_PP_Result_quote___closed__0);
v___x_3960_ = ((lean_object*)(l_Lean_Level_PP_Result_quote___closed__11));
v___x_3961_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__12, &l_Lean_Level_PP_Result_quote___closed__12_once, _init_l_Lean_Level_PP_Result_quote___closed__12);
v___x_3962_ = ((lean_object*)(l_Lean_Level_PP_Result_quote___closed__14));
v___x_3963_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__15, &l_Lean_Level_PP_Result_quote___closed__15_once, _init_l_Lean_Level_PP_Result_quote___closed__15);
v___x_3964_ = lean_array_mk(v_a_3958_);
v_sz_3965_ = lean_array_size(v___x_3964_);
v___x_3966_ = ((size_t)0ULL);
v___x_3967_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Level_PP_Result_quote_spec__0(v_sz_3965_, v___x_3966_, v___x_3964_);
v___x_3968_ = l_Array_append___redArg(v___x_3963_, v___x_3967_);
lean_dec_ref(v___x_3967_);
v___x_3969_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3969_, 0, v___x_3959_);
lean_ctor_set(v___x_3969_, 1, v___x_3962_);
lean_ctor_set(v___x_3969_, 2, v___x_3968_);
v___x_3970_ = l_Lean_Syntax_node2(v___x_3959_, v___x_3960_, v___x_3961_, v___x_3969_);
v_s_3919_ = v___x_3970_;
goto v___jp_3918_;
}
default: 
{
lean_object* v_a_3971_; lean_object* v___x_3972_; lean_object* v___x_3973_; lean_object* v___x_3974_; lean_object* v___x_3975_; lean_object* v___x_3976_; lean_object* v___x_3977_; size_t v_sz_3978_; size_t v___x_3979_; lean_object* v___x_3980_; lean_object* v___x_3981_; lean_object* v___x_3982_; lean_object* v___x_3983_; 
v_a_3971_ = lean_ctor_get(v_r_3916_, 0);
lean_inc(v_a_3971_);
lean_dec_ref_known(v_r_3916_, 1);
v___x_3972_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__0, &l_Lean_Level_PP_Result_quote___closed__0_once, _init_l_Lean_Level_PP_Result_quote___closed__0);
v___x_3973_ = ((lean_object*)(l_Lean_Level_PP_Result_quote___closed__16));
v___x_3974_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__17, &l_Lean_Level_PP_Result_quote___closed__17_once, _init_l_Lean_Level_PP_Result_quote___closed__17);
v___x_3975_ = ((lean_object*)(l_Lean_Level_PP_Result_quote___closed__14));
v___x_3976_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__15, &l_Lean_Level_PP_Result_quote___closed__15_once, _init_l_Lean_Level_PP_Result_quote___closed__15);
v___x_3977_ = lean_array_mk(v_a_3971_);
v_sz_3978_ = lean_array_size(v___x_3977_);
v___x_3979_ = ((size_t)0ULL);
v___x_3980_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Level_PP_Result_quote_spec__0(v_sz_3978_, v___x_3979_, v___x_3977_);
v___x_3981_ = l_Array_append___redArg(v___x_3976_, v___x_3980_);
lean_dec_ref(v___x_3980_);
v___x_3982_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3982_, 0, v___x_3972_);
lean_ctor_set(v___x_3982_, 1, v___x_3975_);
lean_ctor_set(v___x_3982_, 2, v___x_3981_);
v___x_3983_ = l_Lean_Syntax_node2(v___x_3972_, v___x_3973_, v___x_3974_, v___x_3982_);
v_s_3919_ = v___x_3983_;
goto v___jp_3918_;
}
}
v___jp_3918_:
{
lean_object* v___x_3920_; uint8_t v___x_3921_; 
v___x_3920_ = lean_unsigned_to_nat(0u);
v___x_3921_ = lean_nat_dec_lt(v___x_3920_, v_prec_3917_);
if (v___x_3921_ == 0)
{
return v_s_3919_;
}
else
{
lean_object* v___x_3922_; lean_object* v___x_3923_; lean_object* v___x_3924_; lean_object* v___x_3925_; lean_object* v___x_3926_; 
v___x_3922_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__0, &l_Lean_Level_PP_Result_quote___closed__0_once, _init_l_Lean_Level_PP_Result_quote___closed__0);
v___x_3923_ = ((lean_object*)(l_Lean_Level_PP_Result_quote___closed__5));
v___x_3924_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__6, &l_Lean_Level_PP_Result_quote___closed__6_once, _init_l_Lean_Level_PP_Result_quote___closed__6);
v___x_3925_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__7, &l_Lean_Level_PP_Result_quote___closed__7_once, _init_l_Lean_Level_PP_Result_quote___closed__7);
v___x_3926_ = l_Lean_Syntax_node3(v___x_3922_, v___x_3923_, v___x_3924_, v_s_3919_, v___x_3925_);
return v___x_3926_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Level_PP_Result_quote_spec__0(size_t v_sz_3984_, size_t v_i_3985_, lean_object* v_bs_3986_){
_start:
{
uint8_t v___x_3987_; 
v___x_3987_ = lean_usize_dec_lt(v_i_3985_, v_sz_3984_);
if (v___x_3987_ == 0)
{
return v_bs_3986_;
}
else
{
lean_object* v_v_3988_; lean_object* v___x_3989_; lean_object* v_bs_x27_3990_; lean_object* v___x_3991_; lean_object* v___x_3992_; size_t v___x_3993_; size_t v___x_3994_; lean_object* v___x_3995_; 
v_v_3988_ = lean_array_uget(v_bs_3986_, v_i_3985_);
v___x_3989_ = lean_unsigned_to_nat(0u);
v_bs_x27_3990_ = lean_array_uset(v_bs_3986_, v_i_3985_, v___x_3989_);
v___x_3991_ = lean_unsigned_to_nat(1024u);
v___x_3992_ = l_Lean_Level_PP_Result_quote(v_v_3988_, v___x_3991_);
v___x_3993_ = ((size_t)1ULL);
v___x_3994_ = lean_usize_add(v_i_3985_, v___x_3993_);
v___x_3995_ = lean_array_uset(v_bs_x27_3990_, v_i_3985_, v___x_3992_);
v_i_3985_ = v___x_3994_;
v_bs_3986_ = v___x_3995_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Level_PP_Result_quote_spec__0___boxed(lean_object* v_sz_3997_, lean_object* v_i_3998_, lean_object* v_bs_3999_){
_start:
{
size_t v_sz_boxed_4000_; size_t v_i_boxed_4001_; lean_object* v_res_4002_; 
v_sz_boxed_4000_ = lean_unbox_usize(v_sz_3997_);
lean_dec(v_sz_3997_);
v_i_boxed_4001_ = lean_unbox_usize(v_i_3998_);
lean_dec(v_i_3998_);
v_res_4002_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Level_PP_Result_quote_spec__0(v_sz_boxed_4000_, v_i_boxed_4001_, v_bs_3999_);
return v_res_4002_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_quote___boxed(lean_object* v_r_4003_, lean_object* v_prec_4004_){
_start:
{
lean_object* v_res_4005_; 
v_res_4005_ = l_Lean_Level_PP_Result_quote(v_r_4003_, v_prec_4004_);
lean_dec(v_prec_4004_);
return v_res_4005_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_format(lean_object* v_u_4006_, uint8_t v_mvars_4007_, lean_object* v_lIndex_x3f_4008_){
_start:
{
lean_object* v___x_4009_; lean_object* v___x_4010_; uint8_t v___x_4011_; lean_object* v___x_4012_; 
v___x_4009_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4009_, 0, v_lIndex_x3f_4008_);
lean_ctor_set_uint8(v___x_4009_, sizeof(void*)*1, v_mvars_4007_);
v___x_4010_ = l_Lean_Level_PP_toResult(v_u_4006_, v___x_4009_);
lean_dec_ref_known(v___x_4009_, 1);
v___x_4011_ = 1;
v___x_4012_ = l_Lean_Level_PP_Result_format(v___x_4010_, v___x_4011_);
return v___x_4012_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_format___boxed(lean_object* v_u_4013_, lean_object* v_mvars_4014_, lean_object* v_lIndex_x3f_4015_){
_start:
{
uint8_t v_mvars_boxed_4016_; lean_object* v_res_4017_; 
v_mvars_boxed_4016_ = lean_unbox(v_mvars_4014_);
v_res_4017_ = l_Lean_Level_format(v_u_4013_, v_mvars_boxed_4016_, v_lIndex_x3f_4015_);
return v_res_4017_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_instToFormat___lam__0(lean_object* v_x_4018_){
_start:
{
lean_object* v___x_4019_; 
v___x_4019_ = lean_box(0);
return v___x_4019_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_instToFormat___lam__0___boxed(lean_object* v_x_4020_){
_start:
{
lean_object* v_res_4021_; 
v_res_4021_ = l_Lean_Level_instToFormat___lam__0(v_x_4020_);
lean_dec(v_x_4020_);
return v_res_4021_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_instToFormat___lam__1(lean_object* v___f_4022_, lean_object* v_u_4023_){
_start:
{
uint8_t v___x_4024_; lean_object* v___x_4025_; 
v___x_4024_ = 1;
v___x_4025_ = l_Lean_Level_format(v_u_4023_, v___x_4024_, v___f_4022_);
return v___x_4025_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_instToString___lam__1(lean_object* v___f_4030_, lean_object* v_u_4031_){
_start:
{
uint8_t v___x_4032_; lean_object* v___x_4033_; lean_object* v___x_4034_; lean_object* v___x_4035_; lean_object* v___x_4036_; 
v___x_4032_ = 1;
v___x_4033_ = l_Lean_Level_format(v_u_4031_, v___x_4032_, v___f_4030_);
v___x_4034_ = l_Std_Format_defWidth;
v___x_4035_ = lean_unsigned_to_nat(0u);
v___x_4036_ = l_Std_Format_pretty(v___x_4033_, v___x_4034_, v___x_4035_, v___x_4035_);
return v___x_4036_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_quote(lean_object* v_u_4040_, lean_object* v_prec_4041_, uint8_t v_mvars_4042_, lean_object* v_lIndex_x3f_4043_){
_start:
{
lean_object* v___x_4044_; lean_object* v___x_4045_; lean_object* v___x_4046_; 
v___x_4044_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4044_, 0, v_lIndex_x3f_4043_);
lean_ctor_set_uint8(v___x_4044_, sizeof(void*)*1, v_mvars_4042_);
v___x_4045_ = l_Lean_Level_PP_toResult(v_u_4040_, v___x_4044_);
lean_dec_ref_known(v___x_4044_, 1);
v___x_4046_ = l_Lean_Level_PP_Result_quote(v___x_4045_, v_prec_4041_);
return v___x_4046_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_quote___boxed(lean_object* v_u_4047_, lean_object* v_prec_4048_, lean_object* v_mvars_4049_, lean_object* v_lIndex_x3f_4050_){
_start:
{
uint8_t v_mvars_boxed_4051_; lean_object* v_res_4052_; 
v_mvars_boxed_4051_ = lean_unbox(v_mvars_4049_);
v_res_4052_ = l_Lean_Level_quote(v_u_4047_, v_prec_4048_, v_mvars_boxed_4051_, v_lIndex_x3f_4050_);
lean_dec(v_prec_4048_);
return v_res_4052_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_instQuoteMkStr1___lam__1(lean_object* v___f_4053_, lean_object* v_u_4054_){
_start:
{
lean_object* v___x_4055_; uint8_t v___x_4056_; lean_object* v___x_4057_; 
v___x_4055_ = lean_unsigned_to_nat(0u);
v___x_4056_ = 1;
v___x_4057_ = l_Lean_Level_quote(v_u_4054_, v___x_4055_, v___x_4056_, v___f_4053_);
return v___x_4057_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0(lean_object* v_u_4061_, lean_object* v_v_4062_){
_start:
{
uint8_t v___y_4064_; uint8_t v___x_4069_; 
v___x_4069_ = l_Lean_Level_isExplicit(v_v_4062_);
if (v___x_4069_ == 0)
{
v___y_4064_ = v___x_4069_;
goto v___jp_4063_;
}
else
{
lean_object* v___x_4070_; lean_object* v___x_4071_; uint8_t v___x_4072_; 
v___x_4070_ = l_Lean_Level_getOffset(v_v_4062_);
v___x_4071_ = l_Lean_Level_getOffset(v_u_4061_);
v___x_4072_ = lean_nat_dec_le(v___x_4070_, v___x_4071_);
lean_dec(v___x_4071_);
lean_dec(v___x_4070_);
if (v___x_4072_ == 0)
{
v___y_4064_ = v___x_4072_;
goto v___jp_4063_;
}
else
{
return v___x_4069_;
}
}
v___jp_4063_:
{
if (lean_obj_tag(v_u_4061_) == 2)
{
lean_object* v_a_4065_; lean_object* v_a_4066_; uint8_t v___x_4067_; 
v_a_4065_ = lean_ctor_get(v_u_4061_, 0);
v_a_4066_ = lean_ctor_get(v_u_4061_, 1);
v___x_4067_ = lean_level_eq(v_v_4062_, v_a_4065_);
if (v___x_4067_ == 0)
{
uint8_t v___x_4068_; 
v___x_4068_ = lean_level_eq(v_v_4062_, v_a_4066_);
return v___x_4068_;
}
else
{
return v___x_4067_;
}
}
else
{
return v___y_4064_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0___boxed(lean_object* v_u_4073_, lean_object* v_v_4074_){
_start:
{
uint8_t v_res_4075_; lean_object* v_r_4076_; 
v_res_4075_ = l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0(v_u_4073_, v_v_4074_);
lean_dec(v_v_4074_);
lean_dec(v_u_4073_);
v_r_4076_ = lean_box(v_res_4075_);
return v_r_4076_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_mkLevelMaxCore(lean_object* v_u_4077_, lean_object* v_v_4078_, lean_object* v_elseK_4079_){
_start:
{
uint8_t v___x_4080_; 
v___x_4080_ = lean_level_eq(v_u_4077_, v_v_4078_);
if (v___x_4080_ == 0)
{
uint8_t v___x_4081_; 
v___x_4081_ = l_Lean_Level_isZero(v_u_4077_);
if (v___x_4081_ == 0)
{
uint8_t v___x_4082_; 
v___x_4082_ = l_Lean_Level_isZero(v_v_4078_);
if (v___x_4082_ == 0)
{
uint8_t v___x_4083_; 
v___x_4083_ = l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0(v_u_4077_, v_v_4078_);
if (v___x_4083_ == 0)
{
uint8_t v___x_4084_; 
v___x_4084_ = l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0(v_v_4078_, v_u_4077_);
if (v___x_4084_ == 0)
{
lean_object* v___x_4085_; lean_object* v___x_4086_; uint8_t v___x_4087_; 
v___x_4085_ = l_Lean_Level_getLevelOffset(v_u_4077_);
v___x_4086_ = l_Lean_Level_getLevelOffset(v_v_4078_);
v___x_4087_ = lean_level_eq(v___x_4085_, v___x_4086_);
lean_dec(v___x_4086_);
lean_dec(v___x_4085_);
if (v___x_4087_ == 0)
{
lean_object* v___x_4088_; lean_object* v___x_4089_; 
v___x_4088_ = lean_box(0);
v___x_4089_ = lean_apply_1(v_elseK_4079_, v___x_4088_);
return v___x_4089_;
}
else
{
lean_object* v___x_4090_; lean_object* v___x_4091_; uint8_t v___x_4092_; 
lean_dec_ref(v_elseK_4079_);
v___x_4090_ = l_Lean_Level_getOffset(v_v_4078_);
v___x_4091_ = l_Lean_Level_getOffset(v_u_4077_);
v___x_4092_ = lean_nat_dec_le(v___x_4090_, v___x_4091_);
lean_dec(v___x_4091_);
lean_dec(v___x_4090_);
if (v___x_4092_ == 0)
{
lean_inc(v_v_4078_);
return v_v_4078_;
}
else
{
lean_inc(v_u_4077_);
return v_u_4077_;
}
}
}
else
{
lean_dec_ref(v_elseK_4079_);
lean_inc(v_v_4078_);
return v_v_4078_;
}
}
else
{
lean_dec_ref(v_elseK_4079_);
lean_inc(v_u_4077_);
return v_u_4077_;
}
}
else
{
lean_dec_ref(v_elseK_4079_);
lean_inc(v_u_4077_);
return v_u_4077_;
}
}
else
{
lean_dec_ref(v_elseK_4079_);
lean_inc(v_v_4078_);
return v_v_4078_;
}
}
else
{
lean_dec_ref(v_elseK_4079_);
lean_inc(v_u_4077_);
return v_u_4077_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_mkLevelMaxCore___boxed(lean_object* v_u_4093_, lean_object* v_v_4094_, lean_object* v_elseK_4095_){
_start:
{
lean_object* v_res_4096_; 
v_res_4096_ = l___private_Lean_Level_0__Lean_mkLevelMaxCore(v_u_4093_, v_v_4094_, v_elseK_4095_);
lean_dec(v_v_4094_);
lean_dec(v_u_4093_);
return v_res_4096_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLevelMax_x27(lean_object* v_u_4097_, lean_object* v_v_4098_){
_start:
{
uint8_t v___x_4099_; 
v___x_4099_ = lean_level_eq(v_u_4097_, v_v_4098_);
if (v___x_4099_ == 0)
{
uint8_t v___x_4100_; 
v___x_4100_ = l_Lean_Level_isZero(v_u_4097_);
if (v___x_4100_ == 0)
{
uint8_t v___x_4101_; 
v___x_4101_ = l_Lean_Level_isZero(v_v_4098_);
if (v___x_4101_ == 0)
{
uint8_t v___x_4102_; 
v___x_4102_ = l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0(v_u_4097_, v_v_4098_);
if (v___x_4102_ == 0)
{
uint8_t v___x_4103_; 
v___x_4103_ = l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0(v_v_4098_, v_u_4097_);
if (v___x_4103_ == 0)
{
lean_object* v___x_4104_; lean_object* v___x_4105_; uint8_t v___x_4106_; 
v___x_4104_ = l_Lean_Level_getLevelOffset(v_u_4097_);
v___x_4105_ = l_Lean_Level_getLevelOffset(v_v_4098_);
v___x_4106_ = lean_level_eq(v___x_4104_, v___x_4105_);
lean_dec(v___x_4105_);
lean_dec(v___x_4104_);
if (v___x_4106_ == 0)
{
lean_object* v___x_4107_; 
v___x_4107_ = l_Lean_Level_max___override(v_u_4097_, v_v_4098_);
return v___x_4107_;
}
else
{
lean_object* v___x_4108_; lean_object* v___x_4109_; uint8_t v___x_4110_; 
v___x_4108_ = l_Lean_Level_getOffset(v_v_4098_);
v___x_4109_ = l_Lean_Level_getOffset(v_u_4097_);
v___x_4110_ = lean_nat_dec_le(v___x_4108_, v___x_4109_);
lean_dec(v___x_4109_);
lean_dec(v___x_4108_);
if (v___x_4110_ == 0)
{
lean_dec(v_u_4097_);
return v_v_4098_;
}
else
{
lean_dec(v_v_4098_);
return v_u_4097_;
}
}
}
else
{
lean_dec(v_u_4097_);
return v_v_4098_;
}
}
else
{
lean_dec(v_v_4098_);
return v_u_4097_;
}
}
else
{
lean_dec(v_v_4098_);
return v_u_4097_;
}
}
else
{
lean_dec(v_u_4097_);
return v_v_4098_;
}
}
else
{
lean_dec(v_v_4098_);
return v_u_4097_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_simpLevelMax_x27(lean_object* v_u_4111_, lean_object* v_v_4112_, lean_object* v_d_4113_){
_start:
{
uint8_t v___x_4114_; 
v___x_4114_ = lean_level_eq(v_u_4111_, v_v_4112_);
if (v___x_4114_ == 0)
{
uint8_t v___x_4115_; 
v___x_4115_ = l_Lean_Level_isZero(v_u_4111_);
if (v___x_4115_ == 0)
{
uint8_t v___x_4116_; 
v___x_4116_ = l_Lean_Level_isZero(v_v_4112_);
if (v___x_4116_ == 0)
{
uint8_t v___x_4117_; 
v___x_4117_ = l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0(v_u_4111_, v_v_4112_);
if (v___x_4117_ == 0)
{
uint8_t v___x_4118_; 
v___x_4118_ = l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0(v_v_4112_, v_u_4111_);
if (v___x_4118_ == 0)
{
lean_object* v___x_4119_; lean_object* v___x_4120_; uint8_t v___x_4121_; 
v___x_4119_ = l_Lean_Level_getLevelOffset(v_u_4111_);
v___x_4120_ = l_Lean_Level_getLevelOffset(v_v_4112_);
v___x_4121_ = lean_level_eq(v___x_4119_, v___x_4120_);
lean_dec(v___x_4120_);
lean_dec(v___x_4119_);
if (v___x_4121_ == 0)
{
lean_inc(v_d_4113_);
return v_d_4113_;
}
else
{
lean_object* v___x_4122_; lean_object* v___x_4123_; uint8_t v___x_4124_; 
v___x_4122_ = l_Lean_Level_getOffset(v_v_4112_);
v___x_4123_ = l_Lean_Level_getOffset(v_u_4111_);
v___x_4124_ = lean_nat_dec_le(v___x_4122_, v___x_4123_);
lean_dec(v___x_4123_);
lean_dec(v___x_4122_);
if (v___x_4124_ == 0)
{
lean_inc(v_v_4112_);
return v_v_4112_;
}
else
{
lean_inc(v_u_4111_);
return v_u_4111_;
}
}
}
else
{
lean_inc(v_v_4112_);
return v_v_4112_;
}
}
else
{
lean_inc(v_u_4111_);
return v_u_4111_;
}
}
else
{
lean_inc(v_u_4111_);
return v_u_4111_;
}
}
else
{
lean_inc(v_v_4112_);
return v_v_4112_;
}
}
else
{
lean_inc(v_u_4111_);
return v_u_4111_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_simpLevelMax_x27___boxed(lean_object* v_u_4125_, lean_object* v_v_4126_, lean_object* v_d_4127_){
_start:
{
lean_object* v_res_4128_; 
v_res_4128_ = l_Lean_simpLevelMax_x27(v_u_4125_, v_v_4126_, v_d_4127_);
lean_dec(v_d_4127_);
lean_dec(v_v_4126_);
lean_dec(v_u_4125_);
return v_res_4128_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_mkLevelIMaxCore(lean_object* v_u_4129_, lean_object* v_v_4130_, lean_object* v_elseK_4131_){
_start:
{
uint8_t v___x_4132_; 
v___x_4132_ = l_Lean_Level_isNeverZero(v_v_4130_);
if (v___x_4132_ == 0)
{
uint8_t v___x_4133_; 
v___x_4133_ = l_Lean_Level_isZero(v_v_4130_);
if (v___x_4133_ == 0)
{
uint8_t v___x_4134_; 
v___x_4134_ = l_Lean_Level_isZero(v_u_4129_);
if (v___x_4134_ == 0)
{
uint8_t v___x_4135_; 
v___x_4135_ = lean_level_eq(v_u_4129_, v_v_4130_);
lean_dec(v_v_4130_);
if (v___x_4135_ == 0)
{
lean_object* v___x_4136_; lean_object* v___x_4137_; 
lean_dec(v_u_4129_);
v___x_4136_ = lean_box(0);
v___x_4137_ = lean_apply_1(v_elseK_4131_, v___x_4136_);
return v___x_4137_;
}
else
{
lean_dec_ref(v_elseK_4131_);
return v_u_4129_;
}
}
else
{
lean_dec_ref(v_elseK_4131_);
lean_dec(v_u_4129_);
return v_v_4130_;
}
}
else
{
lean_dec_ref(v_elseK_4131_);
lean_dec(v_u_4129_);
return v_v_4130_;
}
}
else
{
lean_object* v___x_4138_; 
lean_dec_ref(v_elseK_4131_);
v___x_4138_ = l_Lean_mkLevelMax_x27(v_u_4129_, v_v_4130_);
return v___x_4138_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkLevelIMax_x27(lean_object* v_u_4139_, lean_object* v_v_4140_){
_start:
{
uint8_t v___x_4141_; 
v___x_4141_ = l_Lean_Level_isNeverZero(v_v_4140_);
if (v___x_4141_ == 0)
{
uint8_t v___x_4142_; 
v___x_4142_ = l_Lean_Level_isZero(v_v_4140_);
if (v___x_4142_ == 0)
{
uint8_t v___x_4143_; 
v___x_4143_ = l_Lean_Level_isZero(v_u_4139_);
if (v___x_4143_ == 0)
{
uint8_t v___x_4144_; 
v___x_4144_ = lean_level_eq(v_u_4139_, v_v_4140_);
if (v___x_4144_ == 0)
{
lean_object* v___x_4145_; 
v___x_4145_ = l_Lean_Level_imax___override(v_u_4139_, v_v_4140_);
return v___x_4145_;
}
else
{
lean_dec(v_v_4140_);
return v_u_4139_;
}
}
else
{
lean_dec(v_u_4139_);
return v_v_4140_;
}
}
else
{
lean_dec(v_u_4139_);
return v_v_4140_;
}
}
else
{
lean_object* v___x_4146_; 
v___x_4146_ = l_Lean_mkLevelMax_x27(v_u_4139_, v_v_4140_);
return v___x_4146_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_simpLevelIMax_x27(lean_object* v_u_4147_, lean_object* v_v_4148_, lean_object* v_d_4149_){
_start:
{
uint8_t v___x_4150_; 
v___x_4150_ = l_Lean_Level_isNeverZero(v_v_4148_);
if (v___x_4150_ == 0)
{
uint8_t v___x_4151_; 
v___x_4151_ = l_Lean_Level_isZero(v_v_4148_);
if (v___x_4151_ == 0)
{
uint8_t v___x_4152_; 
v___x_4152_ = l_Lean_Level_isZero(v_u_4147_);
if (v___x_4152_ == 0)
{
uint8_t v___x_4153_; 
v___x_4153_ = lean_level_eq(v_u_4147_, v_v_4148_);
lean_dec(v_v_4148_);
if (v___x_4153_ == 0)
{
lean_dec(v_u_4147_);
lean_inc(v_d_4149_);
return v_d_4149_;
}
else
{
return v_u_4147_;
}
}
else
{
lean_dec(v_u_4147_);
return v_v_4148_;
}
}
else
{
lean_dec(v_u_4147_);
return v_v_4148_;
}
}
else
{
lean_object* v___x_4154_; 
v___x_4154_ = l_Lean_mkLevelMax_x27(v_u_4147_, v_v_4148_);
return v___x_4154_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_simpLevelIMax_x27___boxed(lean_object* v_u_4155_, lean_object* v_v_4156_, lean_object* v_d_4157_){
_start:
{
lean_object* v_res_4158_; 
v_res_4158_ = l_Lean_simpLevelIMax_x27(v_u_4155_, v_v_4156_, v_d_4157_);
lean_dec(v_d_4157_);
return v_res_4158_;
}
}
static lean_object* _init_l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl___closed__2(void){
_start:
{
lean_object* v___x_4161_; lean_object* v___x_4162_; lean_object* v___x_4163_; lean_object* v___x_4164_; lean_object* v___x_4165_; lean_object* v___x_4166_; 
v___x_4161_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl___closed__1));
v___x_4162_ = lean_unsigned_to_nat(14u);
v___x_4163_ = lean_unsigned_to_nat(738u);
v___x_4164_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl___closed__0));
v___x_4165_ = ((lean_object*)(l_Lean_Level_mvarId_x21___closed__0));
v___x_4166_ = l_mkPanicMessageWithDecl(v___x_4165_, v___x_4164_, v___x_4163_, v___x_4162_, v___x_4161_);
return v___x_4166_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl(lean_object* v_lvl_4167_, lean_object* v_newLvl_4168_){
_start:
{
if (lean_obj_tag(v_lvl_4167_) == 1)
{
lean_object* v_a_4169_; size_t v___x_4170_; size_t v___x_4171_; uint8_t v___x_4172_; 
v_a_4169_ = lean_ctor_get(v_lvl_4167_, 0);
v___x_4170_ = lean_ptr_addr(v_a_4169_);
v___x_4171_ = lean_ptr_addr(v_newLvl_4168_);
v___x_4172_ = lean_usize_dec_eq(v___x_4170_, v___x_4171_);
if (v___x_4172_ == 0)
{
lean_object* v___x_4173_; 
v___x_4173_ = l_Lean_Level_succ___override(v_newLvl_4168_);
return v___x_4173_;
}
else
{
lean_dec(v_newLvl_4168_);
lean_inc_ref(v_lvl_4167_);
return v_lvl_4167_;
}
}
else
{
lean_object* v___x_4174_; lean_object* v___x_4175_; lean_object* v___x_4176_; 
lean_dec(v_newLvl_4168_);
v___x_4174_ = lean_box(0);
v___x_4175_ = lean_obj_once(&l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl___closed__2, &l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl___closed__2_once, _init_l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl___closed__2);
v___x_4176_ = l_panic___redArg(v___x_4174_, v___x_4175_);
return v___x_4176_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl___boxed(lean_object* v_lvl_4177_, lean_object* v_newLvl_4178_){
_start:
{
lean_object* v_res_4179_; 
v_res_4179_ = l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl(v_lvl_4177_, v_newLvl_4178_);
lean_dec(v_lvl_4177_);
return v_res_4179_;
}
}
static lean_object* _init_l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl___closed__2(void){
_start:
{
lean_object* v___x_4182_; lean_object* v___x_4183_; lean_object* v___x_4184_; lean_object* v___x_4185_; lean_object* v___x_4186_; lean_object* v___x_4187_; 
v___x_4182_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl___closed__1));
v___x_4183_ = lean_unsigned_to_nat(19u);
v___x_4184_ = lean_unsigned_to_nat(749u);
v___x_4185_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl___closed__0));
v___x_4186_ = ((lean_object*)(l_Lean_Level_mvarId_x21___closed__0));
v___x_4187_ = l_mkPanicMessageWithDecl(v___x_4186_, v___x_4185_, v___x_4184_, v___x_4183_, v___x_4182_);
return v___x_4187_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl(lean_object* v_lvl_4188_, lean_object* v_newLhs_4189_, lean_object* v_newRhs_4190_){
_start:
{
if (lean_obj_tag(v_lvl_4188_) == 2)
{
lean_object* v_a_4191_; lean_object* v_a_4192_; size_t v___x_4193_; size_t v___x_4194_; uint8_t v___x_4195_; 
v_a_4191_ = lean_ctor_get(v_lvl_4188_, 0);
v_a_4192_ = lean_ctor_get(v_lvl_4188_, 1);
v___x_4193_ = lean_ptr_addr(v_a_4191_);
v___x_4194_ = lean_ptr_addr(v_newLhs_4189_);
v___x_4195_ = lean_usize_dec_eq(v___x_4193_, v___x_4194_);
if (v___x_4195_ == 0)
{
lean_object* v___x_4196_; 
v___x_4196_ = l_Lean_mkLevelMax_x27(v_newLhs_4189_, v_newRhs_4190_);
return v___x_4196_;
}
else
{
size_t v___x_4197_; size_t v___x_4198_; uint8_t v___x_4199_; 
v___x_4197_ = lean_ptr_addr(v_a_4192_);
v___x_4198_ = lean_ptr_addr(v_newRhs_4190_);
v___x_4199_ = lean_usize_dec_eq(v___x_4197_, v___x_4198_);
if (v___x_4199_ == 0)
{
lean_object* v___x_4200_; 
v___x_4200_ = l_Lean_mkLevelMax_x27(v_newLhs_4189_, v_newRhs_4190_);
return v___x_4200_;
}
else
{
lean_object* v___x_4201_; 
v___x_4201_ = l_Lean_simpLevelMax_x27(v_newLhs_4189_, v_newRhs_4190_, v_lvl_4188_);
lean_dec(v_newRhs_4190_);
lean_dec(v_newLhs_4189_);
return v___x_4201_;
}
}
}
else
{
lean_object* v___x_4202_; lean_object* v___x_4203_; lean_object* v___x_4204_; 
lean_dec(v_newRhs_4190_);
lean_dec(v_newLhs_4189_);
v___x_4202_ = lean_box(0);
v___x_4203_ = lean_obj_once(&l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl___closed__2, &l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl___closed__2_once, _init_l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl___closed__2);
v___x_4204_ = l_panic___redArg(v___x_4202_, v___x_4203_);
return v___x_4204_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl___boxed(lean_object* v_lvl_4205_, lean_object* v_newLhs_4206_, lean_object* v_newRhs_4207_){
_start:
{
lean_object* v_res_4208_; 
v_res_4208_ = l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl(v_lvl_4205_, v_newLhs_4206_, v_newRhs_4207_);
lean_dec(v_lvl_4205_);
return v_res_4208_;
}
}
static lean_object* _init_l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl___closed__2(void){
_start:
{
lean_object* v___x_4211_; lean_object* v___x_4212_; lean_object* v___x_4213_; lean_object* v___x_4214_; lean_object* v___x_4215_; lean_object* v___x_4216_; 
v___x_4211_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl___closed__1));
v___x_4212_ = lean_unsigned_to_nat(20u);
v___x_4213_ = lean_unsigned_to_nat(760u);
v___x_4214_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl___closed__0));
v___x_4215_ = ((lean_object*)(l_Lean_Level_mvarId_x21___closed__0));
v___x_4216_ = l_mkPanicMessageWithDecl(v___x_4215_, v___x_4214_, v___x_4213_, v___x_4212_, v___x_4211_);
return v___x_4216_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl(lean_object* v_lvl_4217_, lean_object* v_newLhs_4218_, lean_object* v_newRhs_4219_){
_start:
{
if (lean_obj_tag(v_lvl_4217_) == 3)
{
lean_object* v_a_4220_; lean_object* v_a_4221_; size_t v___x_4222_; size_t v___x_4223_; uint8_t v___x_4224_; 
v_a_4220_ = lean_ctor_get(v_lvl_4217_, 0);
v_a_4221_ = lean_ctor_get(v_lvl_4217_, 1);
v___x_4222_ = lean_ptr_addr(v_a_4220_);
v___x_4223_ = lean_ptr_addr(v_newLhs_4218_);
v___x_4224_ = lean_usize_dec_eq(v___x_4222_, v___x_4223_);
if (v___x_4224_ == 0)
{
lean_object* v___x_4225_; 
v___x_4225_ = l_Lean_mkLevelIMax_x27(v_newLhs_4218_, v_newRhs_4219_);
return v___x_4225_;
}
else
{
size_t v___x_4226_; size_t v___x_4227_; uint8_t v___x_4228_; 
v___x_4226_ = lean_ptr_addr(v_a_4221_);
v___x_4227_ = lean_ptr_addr(v_newRhs_4219_);
v___x_4228_ = lean_usize_dec_eq(v___x_4226_, v___x_4227_);
if (v___x_4228_ == 0)
{
lean_object* v___x_4229_; 
v___x_4229_ = l_Lean_mkLevelIMax_x27(v_newLhs_4218_, v_newRhs_4219_);
return v___x_4229_;
}
else
{
lean_object* v___x_4230_; 
v___x_4230_ = l_Lean_simpLevelIMax_x27(v_newLhs_4218_, v_newRhs_4219_, v_lvl_4217_);
return v___x_4230_;
}
}
}
else
{
lean_object* v___x_4231_; lean_object* v___x_4232_; lean_object* v___x_4233_; 
lean_dec(v_newRhs_4219_);
lean_dec(v_newLhs_4218_);
v___x_4231_ = lean_box(0);
v___x_4232_ = lean_obj_once(&l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl___closed__2, &l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl___closed__2_once, _init_l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl___closed__2);
v___x_4233_ = l_panic___redArg(v___x_4231_, v___x_4232_);
return v___x_4233_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl___boxed(lean_object* v_lvl_4234_, lean_object* v_newLhs_4235_, lean_object* v_newRhs_4236_){
_start:
{
lean_object* v_res_4237_; 
v_res_4237_ = l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl(v_lvl_4234_, v_newLhs_4235_, v_newRhs_4236_);
lean_dec(v_lvl_4234_);
return v_res_4237_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_mkNaryMax(lean_object* v_x_4238_){
_start:
{
if (lean_obj_tag(v_x_4238_) == 0)
{
lean_object* v___x_4239_; 
v___x_4239_ = lean_box(0);
return v___x_4239_;
}
else
{
lean_object* v_tail_4240_; 
v_tail_4240_ = lean_ctor_get(v_x_4238_, 1);
if (lean_obj_tag(v_tail_4240_) == 0)
{
lean_object* v_head_4241_; 
v_head_4241_ = lean_ctor_get(v_x_4238_, 0);
lean_inc(v_head_4241_);
lean_dec_ref_known(v_x_4238_, 2);
return v_head_4241_;
}
else
{
lean_object* v_head_4242_; lean_object* v___x_4243_; lean_object* v___x_4244_; 
lean_inc(v_tail_4240_);
v_head_4242_ = lean_ctor_get(v_x_4238_, 0);
lean_inc(v_head_4242_);
lean_dec_ref_known(v_x_4238_, 2);
v___x_4243_ = l_Lean_Level_mkNaryMax(v_tail_4240_);
v___x_4244_ = l_Lean_mkLevelMax_x27(v_head_4242_, v___x_4243_);
return v___x_4244_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_substParams_go(lean_object* v_s_4245_, lean_object* v_u_4246_){
_start:
{
switch(lean_obj_tag(v_u_4246_))
{
case 1:
{
lean_object* v_a_4247_; uint8_t v___x_4248_; 
v_a_4247_ = lean_ctor_get(v_u_4246_, 0);
v___x_4248_ = l_Lean_Level_hasParam(v_u_4246_);
if (v___x_4248_ == 0)
{
lean_dec_ref(v_s_4245_);
return v_u_4246_;
}
else
{
lean_object* v___x_4249_; size_t v___x_4250_; size_t v___x_4251_; uint8_t v___x_4252_; 
lean_inc(v_a_4247_);
v___x_4249_ = l___private_Lean_Level_0__Lean_Level_substParams_go(v_s_4245_, v_a_4247_);
v___x_4250_ = lean_ptr_addr(v_a_4247_);
v___x_4251_ = lean_ptr_addr(v___x_4249_);
v___x_4252_ = lean_usize_dec_eq(v___x_4250_, v___x_4251_);
if (v___x_4252_ == 0)
{
lean_object* v___x_4253_; 
lean_dec_ref_known(v_u_4246_, 1);
v___x_4253_ = l_Lean_Level_succ___override(v___x_4249_);
return v___x_4253_;
}
else
{
lean_dec(v___x_4249_);
return v_u_4246_;
}
}
}
case 2:
{
lean_object* v_a_4254_; lean_object* v_a_4255_; uint8_t v___x_4256_; 
v_a_4254_ = lean_ctor_get(v_u_4246_, 0);
v_a_4255_ = lean_ctor_get(v_u_4246_, 1);
v___x_4256_ = l_Lean_Level_hasParam(v_u_4246_);
if (v___x_4256_ == 0)
{
lean_dec_ref(v_s_4245_);
return v_u_4246_;
}
else
{
lean_object* v___x_4257_; lean_object* v___x_4258_; size_t v___x_4259_; size_t v___x_4260_; uint8_t v___x_4261_; 
lean_inc(v_a_4254_);
lean_inc_ref(v_s_4245_);
v___x_4257_ = l___private_Lean_Level_0__Lean_Level_substParams_go(v_s_4245_, v_a_4254_);
lean_inc(v_a_4255_);
v___x_4258_ = l___private_Lean_Level_0__Lean_Level_substParams_go(v_s_4245_, v_a_4255_);
v___x_4259_ = lean_ptr_addr(v_a_4254_);
v___x_4260_ = lean_ptr_addr(v___x_4257_);
v___x_4261_ = lean_usize_dec_eq(v___x_4259_, v___x_4260_);
if (v___x_4261_ == 0)
{
lean_object* v___x_4262_; 
lean_dec_ref_known(v_u_4246_, 2);
v___x_4262_ = l_Lean_mkLevelMax_x27(v___x_4257_, v___x_4258_);
return v___x_4262_;
}
else
{
size_t v___x_4263_; size_t v___x_4264_; uint8_t v___x_4265_; 
v___x_4263_ = lean_ptr_addr(v_a_4255_);
v___x_4264_ = lean_ptr_addr(v___x_4258_);
v___x_4265_ = lean_usize_dec_eq(v___x_4263_, v___x_4264_);
if (v___x_4265_ == 0)
{
lean_object* v___x_4266_; 
lean_dec_ref_known(v_u_4246_, 2);
v___x_4266_ = l_Lean_mkLevelMax_x27(v___x_4257_, v___x_4258_);
return v___x_4266_;
}
else
{
lean_object* v___x_4267_; 
v___x_4267_ = l_Lean_simpLevelMax_x27(v___x_4257_, v___x_4258_, v_u_4246_);
lean_dec_ref_known(v_u_4246_, 2);
lean_dec(v___x_4258_);
lean_dec(v___x_4257_);
return v___x_4267_;
}
}
}
}
case 3:
{
lean_object* v_a_4268_; lean_object* v_a_4269_; uint8_t v___x_4270_; 
v_a_4268_ = lean_ctor_get(v_u_4246_, 0);
v_a_4269_ = lean_ctor_get(v_u_4246_, 1);
v___x_4270_ = l_Lean_Level_hasParam(v_u_4246_);
if (v___x_4270_ == 0)
{
lean_dec_ref(v_s_4245_);
return v_u_4246_;
}
else
{
lean_object* v___x_4271_; lean_object* v___x_4272_; size_t v___x_4273_; size_t v___x_4274_; uint8_t v___x_4275_; 
lean_inc(v_a_4268_);
lean_inc_ref(v_s_4245_);
v___x_4271_ = l___private_Lean_Level_0__Lean_Level_substParams_go(v_s_4245_, v_a_4268_);
lean_inc(v_a_4269_);
v___x_4272_ = l___private_Lean_Level_0__Lean_Level_substParams_go(v_s_4245_, v_a_4269_);
v___x_4273_ = lean_ptr_addr(v_a_4268_);
v___x_4274_ = lean_ptr_addr(v___x_4271_);
v___x_4275_ = lean_usize_dec_eq(v___x_4273_, v___x_4274_);
if (v___x_4275_ == 0)
{
lean_object* v___x_4276_; 
lean_dec_ref_known(v_u_4246_, 2);
v___x_4276_ = l_Lean_mkLevelIMax_x27(v___x_4271_, v___x_4272_);
return v___x_4276_;
}
else
{
size_t v___x_4277_; size_t v___x_4278_; uint8_t v___x_4279_; 
v___x_4277_ = lean_ptr_addr(v_a_4269_);
v___x_4278_ = lean_ptr_addr(v___x_4272_);
v___x_4279_ = lean_usize_dec_eq(v___x_4277_, v___x_4278_);
if (v___x_4279_ == 0)
{
lean_object* v___x_4280_; 
lean_dec_ref_known(v_u_4246_, 2);
v___x_4280_ = l_Lean_mkLevelIMax_x27(v___x_4271_, v___x_4272_);
return v___x_4280_;
}
else
{
lean_object* v___x_4281_; 
v___x_4281_ = l_Lean_simpLevelIMax_x27(v___x_4271_, v___x_4272_, v_u_4246_);
lean_dec_ref_known(v_u_4246_, 2);
return v___x_4281_;
}
}
}
}
case 4:
{
lean_object* v_a_4282_; lean_object* v___x_4283_; 
v_a_4282_ = lean_ctor_get(v_u_4246_, 0);
lean_inc(v_a_4282_);
v___x_4283_ = lean_apply_1(v_s_4245_, v_a_4282_);
if (lean_obj_tag(v___x_4283_) == 0)
{
return v_u_4246_;
}
else
{
lean_object* v_val_4284_; 
lean_dec_ref_known(v_u_4246_, 1);
v_val_4284_ = lean_ctor_get(v___x_4283_, 0);
lean_inc(v_val_4284_);
lean_dec_ref_known(v___x_4283_, 1);
return v_val_4284_;
}
}
default: 
{
lean_dec_ref(v_s_4245_);
return v_u_4246_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_substParams(lean_object* v_u_4285_, lean_object* v_s_4286_){
_start:
{
lean_object* v___x_4287_; 
v___x_4287_ = l___private_Lean_Level_0__Lean_Level_substParams_go(v_s_4286_, v_u_4285_);
return v___x_4287_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_getParamSubst(lean_object* v_x_4288_, lean_object* v_x_4289_, lean_object* v_x_4290_){
_start:
{
if (lean_obj_tag(v_x_4288_) == 1)
{
if (lean_obj_tag(v_x_4289_) == 1)
{
lean_object* v_head_4291_; lean_object* v_tail_4292_; lean_object* v_head_4293_; lean_object* v_tail_4294_; uint8_t v___x_4295_; 
v_head_4291_ = lean_ctor_get(v_x_4288_, 0);
v_tail_4292_ = lean_ctor_get(v_x_4288_, 1);
v_head_4293_ = lean_ctor_get(v_x_4289_, 0);
v_tail_4294_ = lean_ctor_get(v_x_4289_, 1);
v___x_4295_ = lean_name_eq(v_head_4291_, v_x_4290_);
if (v___x_4295_ == 0)
{
v_x_4288_ = v_tail_4292_;
v_x_4289_ = v_tail_4294_;
goto _start;
}
else
{
lean_object* v___x_4297_; 
lean_inc(v_head_4293_);
v___x_4297_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4297_, 0, v_head_4293_);
return v___x_4297_;
}
}
else
{
lean_object* v___x_4298_; 
v___x_4298_ = lean_box(0);
return v___x_4298_;
}
}
else
{
lean_object* v___x_4299_; 
v___x_4299_ = lean_box(0);
return v___x_4299_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_getParamSubst___boxed(lean_object* v_x_4300_, lean_object* v_x_4301_, lean_object* v_x_4302_){
_start:
{
lean_object* v_res_4303_; 
v_res_4303_ = l_Lean_Level_getParamSubst(v_x_4300_, v_x_4301_, v_x_4302_);
lean_dec(v_x_4302_);
lean_dec(v_x_4301_);
lean_dec(v_x_4300_);
return v_res_4303_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_instantiateParams(lean_object* v_u_4304_, lean_object* v_paramNames_4305_, lean_object* v_vs_4306_){
_start:
{
lean_object* v___x_4307_; lean_object* v___x_4308_; 
v___x_4307_ = lean_alloc_closure((void*)(l_Lean_Level_getParamSubst___boxed), 3, 2);
lean_closure_set(v___x_4307_, 0, v_paramNames_4305_);
lean_closure_set(v___x_4307_, 1, v_vs_4306_);
v___x_4308_ = l___private_Lean_Level_0__Lean_Level_substParams_go(v___x_4307_, v_u_4304_);
return v___x_4308_;
}
}
LEAN_EXPORT lean_object* lean_level_instantiate_params(lean_object* v_u_4309_, lean_object* v_paramNames_4310_, lean_object* v_vs_4311_){
_start:
{
lean_object* v___x_4312_; 
lean_inc(v_vs_4311_);
lean_inc(v_paramNames_4310_);
v___x_4312_ = l_Lean_Level_instantiateParams(v_u_4309_, v_paramNames_4310_, v_vs_4311_);
return v___x_4312_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_instantiateParamsEx___boxed(lean_object* v_u_4313_, lean_object* v_paramNames_4314_, lean_object* v_vs_4315_){
_start:
{
lean_object* v_res_4316_; 
v_res_4316_ = lean_level_instantiate_params(v_u_4313_, v_paramNames_4314_, v_vs_4315_);
lean_dec(v_vs_4315_);
lean_dec(v_paramNames_4314_);
return v_res_4316_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Level_0__Lean_Level_geq_go(lean_object* v_u_4317_, lean_object* v_v_4318_){
_start:
{
lean_object* v_u_u2081_4333_; lean_object* v_u_u2082_4334_; lean_object* v_v_4335_; uint8_t v___x_4338_; 
v___x_4338_ = lean_level_eq(v_u_4317_, v_v_4318_);
if (v___x_4338_ == 0)
{
switch(lean_obj_tag(v_v_4318_))
{
case 0:
{
uint8_t v___x_4339_; 
v___x_4339_ = 1;
return v___x_4339_;
}
case 2:
{
lean_object* v_a_4340_; lean_object* v_a_4341_; uint8_t v___x_4342_; 
v_a_4340_ = lean_ctor_get(v_v_4318_, 0);
v_a_4341_ = lean_ctor_get(v_v_4318_, 1);
v___x_4342_ = l___private_Lean_Level_0__Lean_Level_geq_go(v_u_4317_, v_a_4340_);
if (v___x_4342_ == 0)
{
return v___x_4342_;
}
else
{
v_v_4318_ = v_a_4341_;
goto _start;
}
}
case 1:
{
switch(lean_obj_tag(v_u_4317_))
{
case 2:
{
lean_object* v_a_4344_; lean_object* v_a_4345_; 
v_a_4344_ = lean_ctor_get(v_u_4317_, 0);
v_a_4345_ = lean_ctor_get(v_u_4317_, 1);
v_u_u2081_4333_ = v_a_4344_;
v_u_u2082_4334_ = v_a_4345_;
v_v_4335_ = v_v_4318_;
goto v___jp_4332_;
}
case 3:
{
lean_object* v_a_4346_; 
v_a_4346_ = lean_ctor_get(v_u_4317_, 1);
v_u_4317_ = v_a_4346_;
goto _start;
}
case 1:
{
lean_object* v_a_4348_; lean_object* v_a_4349_; 
v_a_4348_ = lean_ctor_get(v_v_4318_, 0);
v_a_4349_ = lean_ctor_get(v_u_4317_, 0);
v_u_4317_ = v_a_4349_;
v_v_4318_ = v_a_4348_;
goto _start;
}
default: 
{
goto v___jp_4323_;
}
}
}
default: 
{
switch(lean_obj_tag(v_u_4317_))
{
case 2:
{
lean_object* v_a_4351_; lean_object* v_a_4352_; 
v_a_4351_ = lean_ctor_get(v_u_4317_, 0);
v_a_4352_ = lean_ctor_get(v_u_4317_, 1);
v_u_u2081_4333_ = v_a_4351_;
v_u_u2082_4334_ = v_a_4352_;
v_v_4335_ = v_v_4318_;
goto v___jp_4332_;
}
case 3:
{
lean_object* v_a_4353_; 
v_a_4353_ = lean_ctor_get(v_u_4317_, 1);
v_u_4317_ = v_a_4353_;
goto _start;
}
default: 
{
goto v___jp_4323_;
}
}
}
}
}
else
{
return v___x_4338_;
}
v___jp_4319_:
{
lean_object* v___x_4320_; lean_object* v___x_4321_; uint8_t v___x_4322_; 
v___x_4320_ = l_Lean_Level_getOffset(v_v_4318_);
v___x_4321_ = l_Lean_Level_getOffset(v_u_4317_);
v___x_4322_ = lean_nat_dec_le(v___x_4320_, v___x_4321_);
lean_dec(v___x_4321_);
lean_dec(v___x_4320_);
return v___x_4322_;
}
v___jp_4323_:
{
if (lean_obj_tag(v_v_4318_) == 3)
{
lean_object* v_a_4324_; lean_object* v_a_4325_; uint8_t v___x_4326_; 
v_a_4324_ = lean_ctor_get(v_v_4318_, 0);
v_a_4325_ = lean_ctor_get(v_v_4318_, 1);
v___x_4326_ = l___private_Lean_Level_0__Lean_Level_geq_go(v_u_4317_, v_a_4324_);
if (v___x_4326_ == 0)
{
return v___x_4326_;
}
else
{
v_v_4318_ = v_a_4325_;
goto _start;
}
}
else
{
lean_object* v_v_x27_4328_; lean_object* v___x_4329_; uint8_t v___x_4330_; 
v_v_x27_4328_ = l_Lean_Level_getLevelOffset(v_v_4318_);
v___x_4329_ = l_Lean_Level_getLevelOffset(v_u_4317_);
v___x_4330_ = lean_level_eq(v___x_4329_, v_v_x27_4328_);
lean_dec(v___x_4329_);
if (v___x_4330_ == 0)
{
uint8_t v___x_4331_; 
v___x_4331_ = l_Lean_Level_isZero(v_v_x27_4328_);
lean_dec(v_v_x27_4328_);
if (v___x_4331_ == 0)
{
return v___x_4331_;
}
else
{
goto v___jp_4319_;
}
}
else
{
lean_dec(v_v_x27_4328_);
goto v___jp_4319_;
}
}
}
v___jp_4332_:
{
uint8_t v___x_4336_; 
v___x_4336_ = l___private_Lean_Level_0__Lean_Level_geq_go(v_u_u2081_4333_, v_v_4335_);
if (v___x_4336_ == 0)
{
uint8_t v___x_4337_; 
v___x_4337_ = l___private_Lean_Level_0__Lean_Level_geq_go(v_u_u2082_4334_, v_v_4335_);
if (v___x_4337_ == 0)
{
goto v___jp_4323_;
}
else
{
return v___x_4337_;
}
}
else
{
return v___x_4336_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_geq_go___boxed(lean_object* v_u_4355_, lean_object* v_v_4356_){
_start:
{
uint8_t v_res_4357_; lean_object* v_r_4358_; 
v_res_4357_ = l___private_Lean_Level_0__Lean_Level_geq_go(v_u_4355_, v_v_4356_);
lean_dec(v_v_4356_);
lean_dec(v_u_4355_);
v_r_4358_ = lean_box(v_res_4357_);
return v_r_4358_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_geq_go_match__1_splitter___redArg(lean_object* v_u_4359_, lean_object* v_v_4360_, lean_object* v_h__1_4361_, lean_object* v_h__2_4362_, lean_object* v_h__3_4363_, lean_object* v_h__4_4364_, lean_object* v_h__5_4365_, lean_object* v_h__6_4366_){
_start:
{
switch(lean_obj_tag(v_v_4360_))
{
case 0:
{
lean_object* v___x_4367_; 
lean_dec(v_h__6_4366_);
lean_dec(v_h__5_4365_);
lean_dec(v_h__4_4364_);
lean_dec(v_h__3_4363_);
lean_dec(v_h__2_4362_);
v___x_4367_ = lean_apply_1(v_h__1_4361_, v_u_4359_);
return v___x_4367_;
}
case 2:
{
lean_object* v_a_4368_; lean_object* v_a_4369_; lean_object* v___x_4370_; 
lean_dec(v_h__6_4366_);
lean_dec(v_h__5_4365_);
lean_dec(v_h__4_4364_);
lean_dec(v_h__3_4363_);
lean_dec(v_h__1_4361_);
v_a_4368_ = lean_ctor_get(v_v_4360_, 0);
lean_inc(v_a_4368_);
v_a_4369_ = lean_ctor_get(v_v_4360_, 1);
lean_inc(v_a_4369_);
lean_dec_ref_known(v_v_4360_, 2);
v___x_4370_ = lean_apply_3(v_h__2_4362_, v_u_4359_, v_a_4368_, v_a_4369_);
return v___x_4370_;
}
case 1:
{
lean_dec(v_h__2_4362_);
lean_dec(v_h__1_4361_);
switch(lean_obj_tag(v_u_4359_))
{
case 2:
{
lean_object* v_a_4371_; lean_object* v_a_4372_; lean_object* v___x_4373_; 
lean_dec(v_h__6_4366_);
lean_dec(v_h__5_4365_);
lean_dec(v_h__4_4364_);
v_a_4371_ = lean_ctor_get(v_u_4359_, 0);
lean_inc(v_a_4371_);
v_a_4372_ = lean_ctor_get(v_u_4359_, 1);
lean_inc(v_a_4372_);
lean_dec_ref_known(v_u_4359_, 2);
v___x_4373_ = lean_apply_5(v_h__3_4363_, v_a_4371_, v_a_4372_, v_v_4360_, lean_box(0), lean_box(0));
return v___x_4373_;
}
case 3:
{
lean_object* v_a_4374_; lean_object* v_a_4375_; lean_object* v___x_4376_; 
lean_dec(v_h__6_4366_);
lean_dec(v_h__5_4365_);
lean_dec(v_h__3_4363_);
v_a_4374_ = lean_ctor_get(v_u_4359_, 0);
lean_inc(v_a_4374_);
v_a_4375_ = lean_ctor_get(v_u_4359_, 1);
lean_inc(v_a_4375_);
lean_dec_ref_known(v_u_4359_, 2);
v___x_4376_ = lean_apply_5(v_h__4_4364_, v_a_4374_, v_a_4375_, v_v_4360_, lean_box(0), lean_box(0));
return v___x_4376_;
}
case 1:
{
lean_object* v_a_4377_; lean_object* v_a_4378_; lean_object* v___x_4379_; 
lean_dec(v_h__6_4366_);
lean_dec(v_h__4_4364_);
lean_dec(v_h__3_4363_);
v_a_4377_ = lean_ctor_get(v_v_4360_, 0);
lean_inc(v_a_4377_);
lean_dec_ref_known(v_v_4360_, 1);
v_a_4378_ = lean_ctor_get(v_u_4359_, 0);
lean_inc(v_a_4378_);
lean_dec_ref_known(v_u_4359_, 1);
v___x_4379_ = lean_apply_2(v_h__5_4365_, v_a_4378_, v_a_4377_);
return v___x_4379_;
}
default: 
{
lean_object* v___x_4380_; 
lean_dec(v_h__5_4365_);
lean_dec(v_h__4_4364_);
lean_dec(v_h__3_4363_);
v___x_4380_ = lean_apply_7(v_h__6_4366_, v_u_4359_, v_v_4360_, lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_4380_;
}
}
}
default: 
{
lean_dec(v_h__5_4365_);
lean_dec(v_h__2_4362_);
lean_dec(v_h__1_4361_);
switch(lean_obj_tag(v_u_4359_))
{
case 2:
{
lean_object* v_a_4381_; lean_object* v_a_4382_; lean_object* v___x_4383_; 
lean_dec(v_h__6_4366_);
lean_dec(v_h__4_4364_);
v_a_4381_ = lean_ctor_get(v_u_4359_, 0);
lean_inc(v_a_4381_);
v_a_4382_ = lean_ctor_get(v_u_4359_, 1);
lean_inc(v_a_4382_);
lean_dec_ref_known(v_u_4359_, 2);
v___x_4383_ = lean_apply_5(v_h__3_4363_, v_a_4381_, v_a_4382_, v_v_4360_, lean_box(0), lean_box(0));
return v___x_4383_;
}
case 3:
{
lean_object* v_a_4384_; lean_object* v_a_4385_; lean_object* v___x_4386_; 
lean_dec(v_h__6_4366_);
lean_dec(v_h__3_4363_);
v_a_4384_ = lean_ctor_get(v_u_4359_, 0);
lean_inc(v_a_4384_);
v_a_4385_ = lean_ctor_get(v_u_4359_, 1);
lean_inc(v_a_4385_);
lean_dec_ref_known(v_u_4359_, 2);
v___x_4386_ = lean_apply_5(v_h__4_4364_, v_a_4384_, v_a_4385_, v_v_4360_, lean_box(0), lean_box(0));
return v___x_4386_;
}
default: 
{
lean_object* v___x_4387_; 
lean_dec(v_h__4_4364_);
lean_dec(v_h__3_4363_);
v___x_4387_ = lean_apply_7(v_h__6_4366_, v_u_4359_, v_v_4360_, lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_4387_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_geq_go_match__1_splitter(lean_object* v_motive_4388_, lean_object* v_u_4389_, lean_object* v_v_4390_, lean_object* v_h__1_4391_, lean_object* v_h__2_4392_, lean_object* v_h__3_4393_, lean_object* v_h__4_4394_, lean_object* v_h__5_4395_, lean_object* v_h__6_4396_){
_start:
{
switch(lean_obj_tag(v_v_4390_))
{
case 0:
{
lean_object* v___x_4397_; 
lean_dec(v_h__6_4396_);
lean_dec(v_h__5_4395_);
lean_dec(v_h__4_4394_);
lean_dec(v_h__3_4393_);
lean_dec(v_h__2_4392_);
v___x_4397_ = lean_apply_1(v_h__1_4391_, v_u_4389_);
return v___x_4397_;
}
case 2:
{
lean_object* v_a_4398_; lean_object* v_a_4399_; lean_object* v___x_4400_; 
lean_dec(v_h__6_4396_);
lean_dec(v_h__5_4395_);
lean_dec(v_h__4_4394_);
lean_dec(v_h__3_4393_);
lean_dec(v_h__1_4391_);
v_a_4398_ = lean_ctor_get(v_v_4390_, 0);
lean_inc(v_a_4398_);
v_a_4399_ = lean_ctor_get(v_v_4390_, 1);
lean_inc(v_a_4399_);
lean_dec_ref_known(v_v_4390_, 2);
v___x_4400_ = lean_apply_3(v_h__2_4392_, v_u_4389_, v_a_4398_, v_a_4399_);
return v___x_4400_;
}
case 1:
{
lean_dec(v_h__2_4392_);
lean_dec(v_h__1_4391_);
switch(lean_obj_tag(v_u_4389_))
{
case 2:
{
lean_object* v_a_4401_; lean_object* v_a_4402_; lean_object* v___x_4403_; 
lean_dec(v_h__6_4396_);
lean_dec(v_h__5_4395_);
lean_dec(v_h__4_4394_);
v_a_4401_ = lean_ctor_get(v_u_4389_, 0);
lean_inc(v_a_4401_);
v_a_4402_ = lean_ctor_get(v_u_4389_, 1);
lean_inc(v_a_4402_);
lean_dec_ref_known(v_u_4389_, 2);
v___x_4403_ = lean_apply_5(v_h__3_4393_, v_a_4401_, v_a_4402_, v_v_4390_, lean_box(0), lean_box(0));
return v___x_4403_;
}
case 3:
{
lean_object* v_a_4404_; lean_object* v_a_4405_; lean_object* v___x_4406_; 
lean_dec(v_h__6_4396_);
lean_dec(v_h__5_4395_);
lean_dec(v_h__3_4393_);
v_a_4404_ = lean_ctor_get(v_u_4389_, 0);
lean_inc(v_a_4404_);
v_a_4405_ = lean_ctor_get(v_u_4389_, 1);
lean_inc(v_a_4405_);
lean_dec_ref_known(v_u_4389_, 2);
v___x_4406_ = lean_apply_5(v_h__4_4394_, v_a_4404_, v_a_4405_, v_v_4390_, lean_box(0), lean_box(0));
return v___x_4406_;
}
case 1:
{
lean_object* v_a_4407_; lean_object* v_a_4408_; lean_object* v___x_4409_; 
lean_dec(v_h__6_4396_);
lean_dec(v_h__4_4394_);
lean_dec(v_h__3_4393_);
v_a_4407_ = lean_ctor_get(v_v_4390_, 0);
lean_inc(v_a_4407_);
lean_dec_ref_known(v_v_4390_, 1);
v_a_4408_ = lean_ctor_get(v_u_4389_, 0);
lean_inc(v_a_4408_);
lean_dec_ref_known(v_u_4389_, 1);
v___x_4409_ = lean_apply_2(v_h__5_4395_, v_a_4408_, v_a_4407_);
return v___x_4409_;
}
default: 
{
lean_object* v___x_4410_; 
lean_dec(v_h__5_4395_);
lean_dec(v_h__4_4394_);
lean_dec(v_h__3_4393_);
v___x_4410_ = lean_apply_7(v_h__6_4396_, v_u_4389_, v_v_4390_, lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_4410_;
}
}
}
default: 
{
lean_dec(v_h__5_4395_);
lean_dec(v_h__2_4392_);
lean_dec(v_h__1_4391_);
switch(lean_obj_tag(v_u_4389_))
{
case 2:
{
lean_object* v_a_4411_; lean_object* v_a_4412_; lean_object* v___x_4413_; 
lean_dec(v_h__6_4396_);
lean_dec(v_h__4_4394_);
v_a_4411_ = lean_ctor_get(v_u_4389_, 0);
lean_inc(v_a_4411_);
v_a_4412_ = lean_ctor_get(v_u_4389_, 1);
lean_inc(v_a_4412_);
lean_dec_ref_known(v_u_4389_, 2);
v___x_4413_ = lean_apply_5(v_h__3_4393_, v_a_4411_, v_a_4412_, v_v_4390_, lean_box(0), lean_box(0));
return v___x_4413_;
}
case 3:
{
lean_object* v_a_4414_; lean_object* v_a_4415_; lean_object* v___x_4416_; 
lean_dec(v_h__6_4396_);
lean_dec(v_h__3_4393_);
v_a_4414_ = lean_ctor_get(v_u_4389_, 0);
lean_inc(v_a_4414_);
v_a_4415_ = lean_ctor_get(v_u_4389_, 1);
lean_inc(v_a_4415_);
lean_dec_ref_known(v_u_4389_, 2);
v___x_4416_ = lean_apply_5(v_h__4_4394_, v_a_4414_, v_a_4415_, v_v_4390_, lean_box(0), lean_box(0));
return v___x_4416_;
}
default: 
{
lean_object* v___x_4417_; 
lean_dec(v_h__4_4394_);
lean_dec(v_h__3_4393_);
v___x_4417_ = lean_apply_7(v_h__6_4396_, v_u_4389_, v_v_4390_, lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_4417_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_isIMax_match__1_splitter___redArg(lean_object* v_x_4418_, lean_object* v_h__1_4419_, lean_object* v_h__2_4420_){
_start:
{
if (lean_obj_tag(v_x_4418_) == 3)
{
lean_object* v_a_4421_; lean_object* v_a_4422_; lean_object* v___x_4423_; 
lean_dec(v_h__2_4420_);
v_a_4421_ = lean_ctor_get(v_x_4418_, 0);
lean_inc(v_a_4421_);
v_a_4422_ = lean_ctor_get(v_x_4418_, 1);
lean_inc(v_a_4422_);
lean_dec_ref_known(v_x_4418_, 2);
v___x_4423_ = lean_apply_2(v_h__1_4419_, v_a_4421_, v_a_4422_);
return v___x_4423_;
}
else
{
lean_object* v___x_4424_; 
lean_dec(v_h__1_4419_);
v___x_4424_ = lean_apply_2(v_h__2_4420_, v_x_4418_, lean_box(0));
return v___x_4424_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_isIMax_match__1_splitter(lean_object* v_motive_4425_, lean_object* v_x_4426_, lean_object* v_h__1_4427_, lean_object* v_h__2_4428_){
_start:
{
if (lean_obj_tag(v_x_4426_) == 3)
{
lean_object* v_a_4429_; lean_object* v_a_4430_; lean_object* v___x_4431_; 
lean_dec(v_h__2_4428_);
v_a_4429_ = lean_ctor_get(v_x_4426_, 0);
lean_inc(v_a_4429_);
v_a_4430_ = lean_ctor_get(v_x_4426_, 1);
lean_inc(v_a_4430_);
lean_dec_ref_known(v_x_4426_, 2);
v___x_4431_ = lean_apply_2(v_h__1_4427_, v_a_4429_, v_a_4430_);
return v___x_4431_;
}
else
{
lean_object* v___x_4432_; 
lean_dec(v_h__1_4427_);
v___x_4432_ = lean_apply_2(v_h__2_4428_, v_x_4426_, lean_box(0));
return v___x_4432_;
}
}
}
LEAN_EXPORT uint8_t lean_level_geq(lean_object* v_u_4433_, lean_object* v_v_4434_){
_start:
{
uint8_t v___x_4435_; 
v___x_4435_ = lean_level_eq(v_u_4433_, v_v_4434_);
if (v___x_4435_ == 0)
{
lean_object* v___x_4436_; lean_object* v___x_4437_; uint8_t v___x_4438_; 
v___x_4436_ = l_Lean_Level_normalize(v_u_4433_);
v___x_4437_ = l_Lean_Level_normalize(v_v_4434_);
v___x_4438_ = l___private_Lean_Level_0__Lean_Level_geq_go(v___x_4436_, v___x_4437_);
lean_dec(v___x_4437_);
lean_dec(v___x_4436_);
if (v___x_4438_ == 0)
{
lean_object* v___x_4439_; lean_object* v___x_4440_; uint8_t v___x_4441_; 
lean_inc(v_v_4434_);
v___x_4439_ = l_Lean_Level_Canonical_normalize(v_v_4434_);
lean_inc(v_u_4433_);
v___x_4440_ = l_Lean_Level_Canonical_normalize(v_u_4433_);
v___x_4441_ = l_Lean_Level_Canonical_NormLevel_le(v___x_4439_, v___x_4440_);
return v___x_4441_;
}
else
{
return v___x_4438_;
}
}
else
{
return v___x_4435_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_geq___boxed(lean_object* v_u_4442_, lean_object* v_v_4443_){
_start:
{
uint8_t v_res_4444_; lean_object* v_r_4445_; 
v_res_4444_ = lean_level_geq(v_u_4442_, v_v_4443_);
lean_dec(v_v_4443_);
lean_dec(v_u_4442_);
v_r_4445_ = lean_box(v_res_4444_);
return v_r_4445_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_collectMVars_spec__1___redArg(lean_object* v_k_4446_, lean_object* v_v_4447_, lean_object* v_t_4448_){
_start:
{
if (lean_obj_tag(v_t_4448_) == 0)
{
lean_object* v_size_4449_; lean_object* v_k_4450_; lean_object* v_v_4451_; lean_object* v_l_4452_; lean_object* v_r_4453_; lean_object* v___x_4455_; uint8_t v_isShared_4456_; uint8_t v_isSharedCheck_4733_; 
v_size_4449_ = lean_ctor_get(v_t_4448_, 0);
v_k_4450_ = lean_ctor_get(v_t_4448_, 1);
v_v_4451_ = lean_ctor_get(v_t_4448_, 2);
v_l_4452_ = lean_ctor_get(v_t_4448_, 3);
v_r_4453_ = lean_ctor_get(v_t_4448_, 4);
v_isSharedCheck_4733_ = !lean_is_exclusive(v_t_4448_);
if (v_isSharedCheck_4733_ == 0)
{
v___x_4455_ = v_t_4448_;
v_isShared_4456_ = v_isSharedCheck_4733_;
goto v_resetjp_4454_;
}
else
{
lean_inc(v_r_4453_);
lean_inc(v_l_4452_);
lean_inc(v_v_4451_);
lean_inc(v_k_4450_);
lean_inc(v_size_4449_);
lean_dec(v_t_4448_);
v___x_4455_ = lean_box(0);
v_isShared_4456_ = v_isSharedCheck_4733_;
goto v_resetjp_4454_;
}
v_resetjp_4454_:
{
uint8_t v___x_4457_; 
v___x_4457_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_4446_, v_k_4450_);
switch(v___x_4457_)
{
case 0:
{
lean_object* v_impl_4458_; lean_object* v___x_4459_; 
lean_dec(v_size_4449_);
v_impl_4458_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_collectMVars_spec__1___redArg(v_k_4446_, v_v_4447_, v_l_4452_);
v___x_4459_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_r_4453_) == 0)
{
lean_object* v_size_4460_; lean_object* v_size_4461_; lean_object* v_k_4462_; lean_object* v_v_4463_; lean_object* v_l_4464_; lean_object* v_r_4465_; lean_object* v___x_4466_; lean_object* v___x_4467_; uint8_t v___x_4468_; 
v_size_4460_ = lean_ctor_get(v_r_4453_, 0);
v_size_4461_ = lean_ctor_get(v_impl_4458_, 0);
v_k_4462_ = lean_ctor_get(v_impl_4458_, 1);
v_v_4463_ = lean_ctor_get(v_impl_4458_, 2);
v_l_4464_ = lean_ctor_get(v_impl_4458_, 3);
v_r_4465_ = lean_ctor_get(v_impl_4458_, 4);
lean_inc(v_r_4465_);
v___x_4466_ = lean_unsigned_to_nat(3u);
v___x_4467_ = lean_nat_mul(v___x_4466_, v_size_4460_);
v___x_4468_ = lean_nat_dec_lt(v___x_4467_, v_size_4461_);
lean_dec(v___x_4467_);
if (v___x_4468_ == 0)
{
lean_object* v___x_4469_; lean_object* v___x_4470_; lean_object* v___x_4472_; 
lean_dec(v_r_4465_);
v___x_4469_ = lean_nat_add(v___x_4459_, v_size_4461_);
v___x_4470_ = lean_nat_add(v___x_4469_, v_size_4460_);
lean_dec(v___x_4469_);
if (v_isShared_4456_ == 0)
{
lean_ctor_set(v___x_4455_, 3, v_impl_4458_);
lean_ctor_set(v___x_4455_, 0, v___x_4470_);
v___x_4472_ = v___x_4455_;
goto v_reusejp_4471_;
}
else
{
lean_object* v_reuseFailAlloc_4473_; 
v_reuseFailAlloc_4473_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4473_, 0, v___x_4470_);
lean_ctor_set(v_reuseFailAlloc_4473_, 1, v_k_4450_);
lean_ctor_set(v_reuseFailAlloc_4473_, 2, v_v_4451_);
lean_ctor_set(v_reuseFailAlloc_4473_, 3, v_impl_4458_);
lean_ctor_set(v_reuseFailAlloc_4473_, 4, v_r_4453_);
v___x_4472_ = v_reuseFailAlloc_4473_;
goto v_reusejp_4471_;
}
v_reusejp_4471_:
{
return v___x_4472_;
}
}
else
{
lean_object* v___x_4475_; uint8_t v_isShared_4476_; uint8_t v_isSharedCheck_4539_; 
lean_inc(v_l_4464_);
lean_inc(v_v_4463_);
lean_inc(v_k_4462_);
lean_inc(v_size_4461_);
v_isSharedCheck_4539_ = !lean_is_exclusive(v_impl_4458_);
if (v_isSharedCheck_4539_ == 0)
{
lean_object* v_unused_4540_; lean_object* v_unused_4541_; lean_object* v_unused_4542_; lean_object* v_unused_4543_; lean_object* v_unused_4544_; 
v_unused_4540_ = lean_ctor_get(v_impl_4458_, 4);
lean_dec(v_unused_4540_);
v_unused_4541_ = lean_ctor_get(v_impl_4458_, 3);
lean_dec(v_unused_4541_);
v_unused_4542_ = lean_ctor_get(v_impl_4458_, 2);
lean_dec(v_unused_4542_);
v_unused_4543_ = lean_ctor_get(v_impl_4458_, 1);
lean_dec(v_unused_4543_);
v_unused_4544_ = lean_ctor_get(v_impl_4458_, 0);
lean_dec(v_unused_4544_);
v___x_4475_ = v_impl_4458_;
v_isShared_4476_ = v_isSharedCheck_4539_;
goto v_resetjp_4474_;
}
else
{
lean_dec(v_impl_4458_);
v___x_4475_ = lean_box(0);
v_isShared_4476_ = v_isSharedCheck_4539_;
goto v_resetjp_4474_;
}
v_resetjp_4474_:
{
lean_object* v_size_4477_; lean_object* v_size_4478_; lean_object* v_k_4479_; lean_object* v_v_4480_; lean_object* v_l_4481_; lean_object* v_r_4482_; lean_object* v___x_4483_; lean_object* v___x_4484_; uint8_t v___x_4485_; 
v_size_4477_ = lean_ctor_get(v_l_4464_, 0);
v_size_4478_ = lean_ctor_get(v_r_4465_, 0);
v_k_4479_ = lean_ctor_get(v_r_4465_, 1);
v_v_4480_ = lean_ctor_get(v_r_4465_, 2);
v_l_4481_ = lean_ctor_get(v_r_4465_, 3);
v_r_4482_ = lean_ctor_get(v_r_4465_, 4);
v___x_4483_ = lean_unsigned_to_nat(2u);
v___x_4484_ = lean_nat_mul(v___x_4483_, v_size_4477_);
v___x_4485_ = lean_nat_dec_lt(v_size_4478_, v___x_4484_);
lean_dec(v___x_4484_);
if (v___x_4485_ == 0)
{
lean_object* v___x_4487_; uint8_t v_isShared_4488_; uint8_t v_isSharedCheck_4514_; 
lean_inc(v_r_4482_);
lean_inc(v_l_4481_);
lean_inc(v_v_4480_);
lean_inc(v_k_4479_);
v_isSharedCheck_4514_ = !lean_is_exclusive(v_r_4465_);
if (v_isSharedCheck_4514_ == 0)
{
lean_object* v_unused_4515_; lean_object* v_unused_4516_; lean_object* v_unused_4517_; lean_object* v_unused_4518_; lean_object* v_unused_4519_; 
v_unused_4515_ = lean_ctor_get(v_r_4465_, 4);
lean_dec(v_unused_4515_);
v_unused_4516_ = lean_ctor_get(v_r_4465_, 3);
lean_dec(v_unused_4516_);
v_unused_4517_ = lean_ctor_get(v_r_4465_, 2);
lean_dec(v_unused_4517_);
v_unused_4518_ = lean_ctor_get(v_r_4465_, 1);
lean_dec(v_unused_4518_);
v_unused_4519_ = lean_ctor_get(v_r_4465_, 0);
lean_dec(v_unused_4519_);
v___x_4487_ = v_r_4465_;
v_isShared_4488_ = v_isSharedCheck_4514_;
goto v_resetjp_4486_;
}
else
{
lean_dec(v_r_4465_);
v___x_4487_ = lean_box(0);
v_isShared_4488_ = v_isSharedCheck_4514_;
goto v_resetjp_4486_;
}
v_resetjp_4486_:
{
lean_object* v___x_4489_; lean_object* v___x_4490_; lean_object* v___y_4492_; lean_object* v___y_4493_; lean_object* v___y_4494_; lean_object* v___x_4502_; lean_object* v___y_4504_; 
v___x_4489_ = lean_nat_add(v___x_4459_, v_size_4461_);
lean_dec(v_size_4461_);
v___x_4490_ = lean_nat_add(v___x_4489_, v_size_4460_);
lean_dec(v___x_4489_);
v___x_4502_ = lean_nat_add(v___x_4459_, v_size_4477_);
if (lean_obj_tag(v_l_4481_) == 0)
{
lean_object* v_size_4512_; 
v_size_4512_ = lean_ctor_get(v_l_4481_, 0);
lean_inc(v_size_4512_);
v___y_4504_ = v_size_4512_;
goto v___jp_4503_;
}
else
{
lean_object* v___x_4513_; 
v___x_4513_ = lean_unsigned_to_nat(0u);
v___y_4504_ = v___x_4513_;
goto v___jp_4503_;
}
v___jp_4491_:
{
lean_object* v___x_4495_; lean_object* v___x_4497_; 
v___x_4495_ = lean_nat_add(v___y_4493_, v___y_4494_);
lean_dec(v___y_4494_);
lean_dec(v___y_4493_);
if (v_isShared_4488_ == 0)
{
lean_ctor_set(v___x_4487_, 4, v_r_4453_);
lean_ctor_set(v___x_4487_, 3, v_r_4482_);
lean_ctor_set(v___x_4487_, 2, v_v_4451_);
lean_ctor_set(v___x_4487_, 1, v_k_4450_);
lean_ctor_set(v___x_4487_, 0, v___x_4495_);
v___x_4497_ = v___x_4487_;
goto v_reusejp_4496_;
}
else
{
lean_object* v_reuseFailAlloc_4501_; 
v_reuseFailAlloc_4501_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4501_, 0, v___x_4495_);
lean_ctor_set(v_reuseFailAlloc_4501_, 1, v_k_4450_);
lean_ctor_set(v_reuseFailAlloc_4501_, 2, v_v_4451_);
lean_ctor_set(v_reuseFailAlloc_4501_, 3, v_r_4482_);
lean_ctor_set(v_reuseFailAlloc_4501_, 4, v_r_4453_);
v___x_4497_ = v_reuseFailAlloc_4501_;
goto v_reusejp_4496_;
}
v_reusejp_4496_:
{
lean_object* v___x_4499_; 
if (v_isShared_4476_ == 0)
{
lean_ctor_set(v___x_4475_, 4, v___x_4497_);
lean_ctor_set(v___x_4475_, 3, v___y_4492_);
lean_ctor_set(v___x_4475_, 2, v_v_4480_);
lean_ctor_set(v___x_4475_, 1, v_k_4479_);
lean_ctor_set(v___x_4475_, 0, v___x_4490_);
v___x_4499_ = v___x_4475_;
goto v_reusejp_4498_;
}
else
{
lean_object* v_reuseFailAlloc_4500_; 
v_reuseFailAlloc_4500_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4500_, 0, v___x_4490_);
lean_ctor_set(v_reuseFailAlloc_4500_, 1, v_k_4479_);
lean_ctor_set(v_reuseFailAlloc_4500_, 2, v_v_4480_);
lean_ctor_set(v_reuseFailAlloc_4500_, 3, v___y_4492_);
lean_ctor_set(v_reuseFailAlloc_4500_, 4, v___x_4497_);
v___x_4499_ = v_reuseFailAlloc_4500_;
goto v_reusejp_4498_;
}
v_reusejp_4498_:
{
return v___x_4499_;
}
}
}
v___jp_4503_:
{
lean_object* v___x_4505_; lean_object* v___x_4507_; 
v___x_4505_ = lean_nat_add(v___x_4502_, v___y_4504_);
lean_dec(v___y_4504_);
lean_dec(v___x_4502_);
if (v_isShared_4456_ == 0)
{
lean_ctor_set(v___x_4455_, 4, v_l_4481_);
lean_ctor_set(v___x_4455_, 3, v_l_4464_);
lean_ctor_set(v___x_4455_, 2, v_v_4463_);
lean_ctor_set(v___x_4455_, 1, v_k_4462_);
lean_ctor_set(v___x_4455_, 0, v___x_4505_);
v___x_4507_ = v___x_4455_;
goto v_reusejp_4506_;
}
else
{
lean_object* v_reuseFailAlloc_4511_; 
v_reuseFailAlloc_4511_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4511_, 0, v___x_4505_);
lean_ctor_set(v_reuseFailAlloc_4511_, 1, v_k_4462_);
lean_ctor_set(v_reuseFailAlloc_4511_, 2, v_v_4463_);
lean_ctor_set(v_reuseFailAlloc_4511_, 3, v_l_4464_);
lean_ctor_set(v_reuseFailAlloc_4511_, 4, v_l_4481_);
v___x_4507_ = v_reuseFailAlloc_4511_;
goto v_reusejp_4506_;
}
v_reusejp_4506_:
{
lean_object* v___x_4508_; 
v___x_4508_ = lean_nat_add(v___x_4459_, v_size_4460_);
if (lean_obj_tag(v_r_4482_) == 0)
{
lean_object* v_size_4509_; 
v_size_4509_ = lean_ctor_get(v_r_4482_, 0);
lean_inc(v_size_4509_);
v___y_4492_ = v___x_4507_;
v___y_4493_ = v___x_4508_;
v___y_4494_ = v_size_4509_;
goto v___jp_4491_;
}
else
{
lean_object* v___x_4510_; 
v___x_4510_ = lean_unsigned_to_nat(0u);
v___y_4492_ = v___x_4507_;
v___y_4493_ = v___x_4508_;
v___y_4494_ = v___x_4510_;
goto v___jp_4491_;
}
}
}
}
}
else
{
lean_object* v___x_4520_; lean_object* v___x_4521_; lean_object* v___x_4522_; lean_object* v___x_4523_; lean_object* v___x_4525_; 
lean_del_object(v___x_4455_);
v___x_4520_ = lean_nat_add(v___x_4459_, v_size_4461_);
lean_dec(v_size_4461_);
v___x_4521_ = lean_nat_add(v___x_4520_, v_size_4460_);
lean_dec(v___x_4520_);
v___x_4522_ = lean_nat_add(v___x_4459_, v_size_4460_);
v___x_4523_ = lean_nat_add(v___x_4522_, v_size_4478_);
lean_dec(v___x_4522_);
lean_inc_ref(v_r_4453_);
if (v_isShared_4476_ == 0)
{
lean_ctor_set(v___x_4475_, 4, v_r_4453_);
lean_ctor_set(v___x_4475_, 3, v_r_4465_);
lean_ctor_set(v___x_4475_, 2, v_v_4451_);
lean_ctor_set(v___x_4475_, 1, v_k_4450_);
lean_ctor_set(v___x_4475_, 0, v___x_4523_);
v___x_4525_ = v___x_4475_;
goto v_reusejp_4524_;
}
else
{
lean_object* v_reuseFailAlloc_4538_; 
v_reuseFailAlloc_4538_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4538_, 0, v___x_4523_);
lean_ctor_set(v_reuseFailAlloc_4538_, 1, v_k_4450_);
lean_ctor_set(v_reuseFailAlloc_4538_, 2, v_v_4451_);
lean_ctor_set(v_reuseFailAlloc_4538_, 3, v_r_4465_);
lean_ctor_set(v_reuseFailAlloc_4538_, 4, v_r_4453_);
v___x_4525_ = v_reuseFailAlloc_4538_;
goto v_reusejp_4524_;
}
v_reusejp_4524_:
{
lean_object* v___x_4527_; uint8_t v_isShared_4528_; uint8_t v_isSharedCheck_4532_; 
v_isSharedCheck_4532_ = !lean_is_exclusive(v_r_4453_);
if (v_isSharedCheck_4532_ == 0)
{
lean_object* v_unused_4533_; lean_object* v_unused_4534_; lean_object* v_unused_4535_; lean_object* v_unused_4536_; lean_object* v_unused_4537_; 
v_unused_4533_ = lean_ctor_get(v_r_4453_, 4);
lean_dec(v_unused_4533_);
v_unused_4534_ = lean_ctor_get(v_r_4453_, 3);
lean_dec(v_unused_4534_);
v_unused_4535_ = lean_ctor_get(v_r_4453_, 2);
lean_dec(v_unused_4535_);
v_unused_4536_ = lean_ctor_get(v_r_4453_, 1);
lean_dec(v_unused_4536_);
v_unused_4537_ = lean_ctor_get(v_r_4453_, 0);
lean_dec(v_unused_4537_);
v___x_4527_ = v_r_4453_;
v_isShared_4528_ = v_isSharedCheck_4532_;
goto v_resetjp_4526_;
}
else
{
lean_dec(v_r_4453_);
v___x_4527_ = lean_box(0);
v_isShared_4528_ = v_isSharedCheck_4532_;
goto v_resetjp_4526_;
}
v_resetjp_4526_:
{
lean_object* v___x_4530_; 
if (v_isShared_4528_ == 0)
{
lean_ctor_set(v___x_4527_, 4, v___x_4525_);
lean_ctor_set(v___x_4527_, 3, v_l_4464_);
lean_ctor_set(v___x_4527_, 2, v_v_4463_);
lean_ctor_set(v___x_4527_, 1, v_k_4462_);
lean_ctor_set(v___x_4527_, 0, v___x_4521_);
v___x_4530_ = v___x_4527_;
goto v_reusejp_4529_;
}
else
{
lean_object* v_reuseFailAlloc_4531_; 
v_reuseFailAlloc_4531_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4531_, 0, v___x_4521_);
lean_ctor_set(v_reuseFailAlloc_4531_, 1, v_k_4462_);
lean_ctor_set(v_reuseFailAlloc_4531_, 2, v_v_4463_);
lean_ctor_set(v_reuseFailAlloc_4531_, 3, v_l_4464_);
lean_ctor_set(v_reuseFailAlloc_4531_, 4, v___x_4525_);
v___x_4530_ = v_reuseFailAlloc_4531_;
goto v_reusejp_4529_;
}
v_reusejp_4529_:
{
return v___x_4530_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_4545_; 
v_l_4545_ = lean_ctor_get(v_impl_4458_, 3);
if (lean_obj_tag(v_l_4545_) == 0)
{
lean_object* v_r_4546_; lean_object* v_k_4547_; lean_object* v_v_4548_; lean_object* v___x_4550_; uint8_t v_isShared_4551_; uint8_t v_isSharedCheck_4559_; 
lean_inc_ref(v_l_4545_);
v_r_4546_ = lean_ctor_get(v_impl_4458_, 4);
v_k_4547_ = lean_ctor_get(v_impl_4458_, 1);
v_v_4548_ = lean_ctor_get(v_impl_4458_, 2);
v_isSharedCheck_4559_ = !lean_is_exclusive(v_impl_4458_);
if (v_isSharedCheck_4559_ == 0)
{
lean_object* v_unused_4560_; lean_object* v_unused_4561_; 
v_unused_4560_ = lean_ctor_get(v_impl_4458_, 3);
lean_dec(v_unused_4560_);
v_unused_4561_ = lean_ctor_get(v_impl_4458_, 0);
lean_dec(v_unused_4561_);
v___x_4550_ = v_impl_4458_;
v_isShared_4551_ = v_isSharedCheck_4559_;
goto v_resetjp_4549_;
}
else
{
lean_inc(v_r_4546_);
lean_inc(v_v_4548_);
lean_inc(v_k_4547_);
lean_dec(v_impl_4458_);
v___x_4550_ = lean_box(0);
v_isShared_4551_ = v_isSharedCheck_4559_;
goto v_resetjp_4549_;
}
v_resetjp_4549_:
{
lean_object* v___x_4552_; lean_object* v___x_4554_; 
v___x_4552_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_4546_);
if (v_isShared_4551_ == 0)
{
lean_ctor_set(v___x_4550_, 3, v_r_4546_);
lean_ctor_set(v___x_4550_, 2, v_v_4451_);
lean_ctor_set(v___x_4550_, 1, v_k_4450_);
lean_ctor_set(v___x_4550_, 0, v___x_4459_);
v___x_4554_ = v___x_4550_;
goto v_reusejp_4553_;
}
else
{
lean_object* v_reuseFailAlloc_4558_; 
v_reuseFailAlloc_4558_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4558_, 0, v___x_4459_);
lean_ctor_set(v_reuseFailAlloc_4558_, 1, v_k_4450_);
lean_ctor_set(v_reuseFailAlloc_4558_, 2, v_v_4451_);
lean_ctor_set(v_reuseFailAlloc_4558_, 3, v_r_4546_);
lean_ctor_set(v_reuseFailAlloc_4558_, 4, v_r_4546_);
v___x_4554_ = v_reuseFailAlloc_4558_;
goto v_reusejp_4553_;
}
v_reusejp_4553_:
{
lean_object* v___x_4556_; 
if (v_isShared_4456_ == 0)
{
lean_ctor_set(v___x_4455_, 4, v___x_4554_);
lean_ctor_set(v___x_4455_, 3, v_l_4545_);
lean_ctor_set(v___x_4455_, 2, v_v_4548_);
lean_ctor_set(v___x_4455_, 1, v_k_4547_);
lean_ctor_set(v___x_4455_, 0, v___x_4552_);
v___x_4556_ = v___x_4455_;
goto v_reusejp_4555_;
}
else
{
lean_object* v_reuseFailAlloc_4557_; 
v_reuseFailAlloc_4557_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4557_, 0, v___x_4552_);
lean_ctor_set(v_reuseFailAlloc_4557_, 1, v_k_4547_);
lean_ctor_set(v_reuseFailAlloc_4557_, 2, v_v_4548_);
lean_ctor_set(v_reuseFailAlloc_4557_, 3, v_l_4545_);
lean_ctor_set(v_reuseFailAlloc_4557_, 4, v___x_4554_);
v___x_4556_ = v_reuseFailAlloc_4557_;
goto v_reusejp_4555_;
}
v_reusejp_4555_:
{
return v___x_4556_;
}
}
}
}
else
{
lean_object* v_r_4562_; 
v_r_4562_ = lean_ctor_get(v_impl_4458_, 4);
lean_inc(v_r_4562_);
if (lean_obj_tag(v_r_4562_) == 0)
{
lean_object* v_k_4563_; lean_object* v_v_4564_; lean_object* v___x_4566_; uint8_t v_isShared_4567_; uint8_t v_isSharedCheck_4587_; 
lean_inc(v_l_4545_);
v_k_4563_ = lean_ctor_get(v_impl_4458_, 1);
v_v_4564_ = lean_ctor_get(v_impl_4458_, 2);
v_isSharedCheck_4587_ = !lean_is_exclusive(v_impl_4458_);
if (v_isSharedCheck_4587_ == 0)
{
lean_object* v_unused_4588_; lean_object* v_unused_4589_; lean_object* v_unused_4590_; 
v_unused_4588_ = lean_ctor_get(v_impl_4458_, 4);
lean_dec(v_unused_4588_);
v_unused_4589_ = lean_ctor_get(v_impl_4458_, 3);
lean_dec(v_unused_4589_);
v_unused_4590_ = lean_ctor_get(v_impl_4458_, 0);
lean_dec(v_unused_4590_);
v___x_4566_ = v_impl_4458_;
v_isShared_4567_ = v_isSharedCheck_4587_;
goto v_resetjp_4565_;
}
else
{
lean_inc(v_v_4564_);
lean_inc(v_k_4563_);
lean_dec(v_impl_4458_);
v___x_4566_ = lean_box(0);
v_isShared_4567_ = v_isSharedCheck_4587_;
goto v_resetjp_4565_;
}
v_resetjp_4565_:
{
lean_object* v_k_4568_; lean_object* v_v_4569_; lean_object* v___x_4571_; uint8_t v_isShared_4572_; uint8_t v_isSharedCheck_4583_; 
v_k_4568_ = lean_ctor_get(v_r_4562_, 1);
v_v_4569_ = lean_ctor_get(v_r_4562_, 2);
v_isSharedCheck_4583_ = !lean_is_exclusive(v_r_4562_);
if (v_isSharedCheck_4583_ == 0)
{
lean_object* v_unused_4584_; lean_object* v_unused_4585_; lean_object* v_unused_4586_; 
v_unused_4584_ = lean_ctor_get(v_r_4562_, 4);
lean_dec(v_unused_4584_);
v_unused_4585_ = lean_ctor_get(v_r_4562_, 3);
lean_dec(v_unused_4585_);
v_unused_4586_ = lean_ctor_get(v_r_4562_, 0);
lean_dec(v_unused_4586_);
v___x_4571_ = v_r_4562_;
v_isShared_4572_ = v_isSharedCheck_4583_;
goto v_resetjp_4570_;
}
else
{
lean_inc(v_v_4569_);
lean_inc(v_k_4568_);
lean_dec(v_r_4562_);
v___x_4571_ = lean_box(0);
v_isShared_4572_ = v_isSharedCheck_4583_;
goto v_resetjp_4570_;
}
v_resetjp_4570_:
{
lean_object* v___x_4573_; lean_object* v___x_4575_; 
v___x_4573_ = lean_unsigned_to_nat(3u);
if (v_isShared_4572_ == 0)
{
lean_ctor_set(v___x_4571_, 4, v_l_4545_);
lean_ctor_set(v___x_4571_, 3, v_l_4545_);
lean_ctor_set(v___x_4571_, 2, v_v_4564_);
lean_ctor_set(v___x_4571_, 1, v_k_4563_);
lean_ctor_set(v___x_4571_, 0, v___x_4459_);
v___x_4575_ = v___x_4571_;
goto v_reusejp_4574_;
}
else
{
lean_object* v_reuseFailAlloc_4582_; 
v_reuseFailAlloc_4582_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4582_, 0, v___x_4459_);
lean_ctor_set(v_reuseFailAlloc_4582_, 1, v_k_4563_);
lean_ctor_set(v_reuseFailAlloc_4582_, 2, v_v_4564_);
lean_ctor_set(v_reuseFailAlloc_4582_, 3, v_l_4545_);
lean_ctor_set(v_reuseFailAlloc_4582_, 4, v_l_4545_);
v___x_4575_ = v_reuseFailAlloc_4582_;
goto v_reusejp_4574_;
}
v_reusejp_4574_:
{
lean_object* v___x_4577_; 
if (v_isShared_4567_ == 0)
{
lean_ctor_set(v___x_4566_, 4, v_l_4545_);
lean_ctor_set(v___x_4566_, 2, v_v_4451_);
lean_ctor_set(v___x_4566_, 1, v_k_4450_);
lean_ctor_set(v___x_4566_, 0, v___x_4459_);
v___x_4577_ = v___x_4566_;
goto v_reusejp_4576_;
}
else
{
lean_object* v_reuseFailAlloc_4581_; 
v_reuseFailAlloc_4581_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4581_, 0, v___x_4459_);
lean_ctor_set(v_reuseFailAlloc_4581_, 1, v_k_4450_);
lean_ctor_set(v_reuseFailAlloc_4581_, 2, v_v_4451_);
lean_ctor_set(v_reuseFailAlloc_4581_, 3, v_l_4545_);
lean_ctor_set(v_reuseFailAlloc_4581_, 4, v_l_4545_);
v___x_4577_ = v_reuseFailAlloc_4581_;
goto v_reusejp_4576_;
}
v_reusejp_4576_:
{
lean_object* v___x_4579_; 
if (v_isShared_4456_ == 0)
{
lean_ctor_set(v___x_4455_, 4, v___x_4577_);
lean_ctor_set(v___x_4455_, 3, v___x_4575_);
lean_ctor_set(v___x_4455_, 2, v_v_4569_);
lean_ctor_set(v___x_4455_, 1, v_k_4568_);
lean_ctor_set(v___x_4455_, 0, v___x_4573_);
v___x_4579_ = v___x_4455_;
goto v_reusejp_4578_;
}
else
{
lean_object* v_reuseFailAlloc_4580_; 
v_reuseFailAlloc_4580_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4580_, 0, v___x_4573_);
lean_ctor_set(v_reuseFailAlloc_4580_, 1, v_k_4568_);
lean_ctor_set(v_reuseFailAlloc_4580_, 2, v_v_4569_);
lean_ctor_set(v_reuseFailAlloc_4580_, 3, v___x_4575_);
lean_ctor_set(v_reuseFailAlloc_4580_, 4, v___x_4577_);
v___x_4579_ = v_reuseFailAlloc_4580_;
goto v_reusejp_4578_;
}
v_reusejp_4578_:
{
return v___x_4579_;
}
}
}
}
}
}
else
{
lean_object* v___x_4591_; lean_object* v___x_4593_; 
v___x_4591_ = lean_unsigned_to_nat(2u);
if (v_isShared_4456_ == 0)
{
lean_ctor_set(v___x_4455_, 4, v_r_4562_);
lean_ctor_set(v___x_4455_, 3, v_impl_4458_);
lean_ctor_set(v___x_4455_, 0, v___x_4591_);
v___x_4593_ = v___x_4455_;
goto v_reusejp_4592_;
}
else
{
lean_object* v_reuseFailAlloc_4594_; 
v_reuseFailAlloc_4594_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4594_, 0, v___x_4591_);
lean_ctor_set(v_reuseFailAlloc_4594_, 1, v_k_4450_);
lean_ctor_set(v_reuseFailAlloc_4594_, 2, v_v_4451_);
lean_ctor_set(v_reuseFailAlloc_4594_, 3, v_impl_4458_);
lean_ctor_set(v_reuseFailAlloc_4594_, 4, v_r_4562_);
v___x_4593_ = v_reuseFailAlloc_4594_;
goto v_reusejp_4592_;
}
v_reusejp_4592_:
{
return v___x_4593_;
}
}
}
}
}
case 1:
{
lean_object* v___x_4596_; 
lean_dec(v_v_4451_);
lean_dec(v_k_4450_);
if (v_isShared_4456_ == 0)
{
lean_ctor_set(v___x_4455_, 2, v_v_4447_);
lean_ctor_set(v___x_4455_, 1, v_k_4446_);
v___x_4596_ = v___x_4455_;
goto v_reusejp_4595_;
}
else
{
lean_object* v_reuseFailAlloc_4597_; 
v_reuseFailAlloc_4597_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4597_, 0, v_size_4449_);
lean_ctor_set(v_reuseFailAlloc_4597_, 1, v_k_4446_);
lean_ctor_set(v_reuseFailAlloc_4597_, 2, v_v_4447_);
lean_ctor_set(v_reuseFailAlloc_4597_, 3, v_l_4452_);
lean_ctor_set(v_reuseFailAlloc_4597_, 4, v_r_4453_);
v___x_4596_ = v_reuseFailAlloc_4597_;
goto v_reusejp_4595_;
}
v_reusejp_4595_:
{
return v___x_4596_;
}
}
default: 
{
lean_object* v_impl_4598_; lean_object* v___x_4599_; 
lean_dec(v_size_4449_);
v_impl_4598_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_collectMVars_spec__1___redArg(v_k_4446_, v_v_4447_, v_r_4453_);
v___x_4599_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_l_4452_) == 0)
{
lean_object* v_size_4600_; lean_object* v_size_4601_; lean_object* v_k_4602_; lean_object* v_v_4603_; lean_object* v_l_4604_; lean_object* v_r_4605_; lean_object* v___x_4606_; lean_object* v___x_4607_; uint8_t v___x_4608_; 
v_size_4600_ = lean_ctor_get(v_l_4452_, 0);
v_size_4601_ = lean_ctor_get(v_impl_4598_, 0);
v_k_4602_ = lean_ctor_get(v_impl_4598_, 1);
v_v_4603_ = lean_ctor_get(v_impl_4598_, 2);
v_l_4604_ = lean_ctor_get(v_impl_4598_, 3);
lean_inc(v_l_4604_);
v_r_4605_ = lean_ctor_get(v_impl_4598_, 4);
v___x_4606_ = lean_unsigned_to_nat(3u);
v___x_4607_ = lean_nat_mul(v___x_4606_, v_size_4600_);
v___x_4608_ = lean_nat_dec_lt(v___x_4607_, v_size_4601_);
lean_dec(v___x_4607_);
if (v___x_4608_ == 0)
{
lean_object* v___x_4609_; lean_object* v___x_4610_; lean_object* v___x_4612_; 
lean_dec(v_l_4604_);
v___x_4609_ = lean_nat_add(v___x_4599_, v_size_4600_);
v___x_4610_ = lean_nat_add(v___x_4609_, v_size_4601_);
lean_dec(v___x_4609_);
if (v_isShared_4456_ == 0)
{
lean_ctor_set(v___x_4455_, 4, v_impl_4598_);
lean_ctor_set(v___x_4455_, 0, v___x_4610_);
v___x_4612_ = v___x_4455_;
goto v_reusejp_4611_;
}
else
{
lean_object* v_reuseFailAlloc_4613_; 
v_reuseFailAlloc_4613_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4613_, 0, v___x_4610_);
lean_ctor_set(v_reuseFailAlloc_4613_, 1, v_k_4450_);
lean_ctor_set(v_reuseFailAlloc_4613_, 2, v_v_4451_);
lean_ctor_set(v_reuseFailAlloc_4613_, 3, v_l_4452_);
lean_ctor_set(v_reuseFailAlloc_4613_, 4, v_impl_4598_);
v___x_4612_ = v_reuseFailAlloc_4613_;
goto v_reusejp_4611_;
}
v_reusejp_4611_:
{
return v___x_4612_;
}
}
else
{
lean_object* v___x_4615_; uint8_t v_isShared_4616_; uint8_t v_isSharedCheck_4677_; 
lean_inc(v_r_4605_);
lean_inc(v_v_4603_);
lean_inc(v_k_4602_);
lean_inc(v_size_4601_);
v_isSharedCheck_4677_ = !lean_is_exclusive(v_impl_4598_);
if (v_isSharedCheck_4677_ == 0)
{
lean_object* v_unused_4678_; lean_object* v_unused_4679_; lean_object* v_unused_4680_; lean_object* v_unused_4681_; lean_object* v_unused_4682_; 
v_unused_4678_ = lean_ctor_get(v_impl_4598_, 4);
lean_dec(v_unused_4678_);
v_unused_4679_ = lean_ctor_get(v_impl_4598_, 3);
lean_dec(v_unused_4679_);
v_unused_4680_ = lean_ctor_get(v_impl_4598_, 2);
lean_dec(v_unused_4680_);
v_unused_4681_ = lean_ctor_get(v_impl_4598_, 1);
lean_dec(v_unused_4681_);
v_unused_4682_ = lean_ctor_get(v_impl_4598_, 0);
lean_dec(v_unused_4682_);
v___x_4615_ = v_impl_4598_;
v_isShared_4616_ = v_isSharedCheck_4677_;
goto v_resetjp_4614_;
}
else
{
lean_dec(v_impl_4598_);
v___x_4615_ = lean_box(0);
v_isShared_4616_ = v_isSharedCheck_4677_;
goto v_resetjp_4614_;
}
v_resetjp_4614_:
{
lean_object* v_size_4617_; lean_object* v_k_4618_; lean_object* v_v_4619_; lean_object* v_l_4620_; lean_object* v_r_4621_; lean_object* v_size_4622_; lean_object* v___x_4623_; lean_object* v___x_4624_; uint8_t v___x_4625_; 
v_size_4617_ = lean_ctor_get(v_l_4604_, 0);
v_k_4618_ = lean_ctor_get(v_l_4604_, 1);
v_v_4619_ = lean_ctor_get(v_l_4604_, 2);
v_l_4620_ = lean_ctor_get(v_l_4604_, 3);
v_r_4621_ = lean_ctor_get(v_l_4604_, 4);
v_size_4622_ = lean_ctor_get(v_r_4605_, 0);
v___x_4623_ = lean_unsigned_to_nat(2u);
v___x_4624_ = lean_nat_mul(v___x_4623_, v_size_4622_);
v___x_4625_ = lean_nat_dec_lt(v_size_4617_, v___x_4624_);
lean_dec(v___x_4624_);
if (v___x_4625_ == 0)
{
lean_object* v___x_4627_; uint8_t v_isShared_4628_; uint8_t v_isSharedCheck_4653_; 
lean_inc(v_r_4621_);
lean_inc(v_l_4620_);
lean_inc(v_v_4619_);
lean_inc(v_k_4618_);
v_isSharedCheck_4653_ = !lean_is_exclusive(v_l_4604_);
if (v_isSharedCheck_4653_ == 0)
{
lean_object* v_unused_4654_; lean_object* v_unused_4655_; lean_object* v_unused_4656_; lean_object* v_unused_4657_; lean_object* v_unused_4658_; 
v_unused_4654_ = lean_ctor_get(v_l_4604_, 4);
lean_dec(v_unused_4654_);
v_unused_4655_ = lean_ctor_get(v_l_4604_, 3);
lean_dec(v_unused_4655_);
v_unused_4656_ = lean_ctor_get(v_l_4604_, 2);
lean_dec(v_unused_4656_);
v_unused_4657_ = lean_ctor_get(v_l_4604_, 1);
lean_dec(v_unused_4657_);
v_unused_4658_ = lean_ctor_get(v_l_4604_, 0);
lean_dec(v_unused_4658_);
v___x_4627_ = v_l_4604_;
v_isShared_4628_ = v_isSharedCheck_4653_;
goto v_resetjp_4626_;
}
else
{
lean_dec(v_l_4604_);
v___x_4627_ = lean_box(0);
v_isShared_4628_ = v_isSharedCheck_4653_;
goto v_resetjp_4626_;
}
v_resetjp_4626_:
{
lean_object* v___x_4629_; lean_object* v___x_4630_; lean_object* v___y_4632_; lean_object* v___y_4633_; lean_object* v___y_4634_; lean_object* v___y_4643_; 
v___x_4629_ = lean_nat_add(v___x_4599_, v_size_4600_);
v___x_4630_ = lean_nat_add(v___x_4629_, v_size_4601_);
lean_dec(v_size_4601_);
if (lean_obj_tag(v_l_4620_) == 0)
{
lean_object* v_size_4651_; 
v_size_4651_ = lean_ctor_get(v_l_4620_, 0);
lean_inc(v_size_4651_);
v___y_4643_ = v_size_4651_;
goto v___jp_4642_;
}
else
{
lean_object* v___x_4652_; 
v___x_4652_ = lean_unsigned_to_nat(0u);
v___y_4643_ = v___x_4652_;
goto v___jp_4642_;
}
v___jp_4631_:
{
lean_object* v___x_4635_; lean_object* v___x_4637_; 
v___x_4635_ = lean_nat_add(v___y_4633_, v___y_4634_);
lean_dec(v___y_4634_);
lean_dec(v___y_4633_);
if (v_isShared_4628_ == 0)
{
lean_ctor_set(v___x_4627_, 4, v_r_4605_);
lean_ctor_set(v___x_4627_, 3, v_r_4621_);
lean_ctor_set(v___x_4627_, 2, v_v_4603_);
lean_ctor_set(v___x_4627_, 1, v_k_4602_);
lean_ctor_set(v___x_4627_, 0, v___x_4635_);
v___x_4637_ = v___x_4627_;
goto v_reusejp_4636_;
}
else
{
lean_object* v_reuseFailAlloc_4641_; 
v_reuseFailAlloc_4641_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4641_, 0, v___x_4635_);
lean_ctor_set(v_reuseFailAlloc_4641_, 1, v_k_4602_);
lean_ctor_set(v_reuseFailAlloc_4641_, 2, v_v_4603_);
lean_ctor_set(v_reuseFailAlloc_4641_, 3, v_r_4621_);
lean_ctor_set(v_reuseFailAlloc_4641_, 4, v_r_4605_);
v___x_4637_ = v_reuseFailAlloc_4641_;
goto v_reusejp_4636_;
}
v_reusejp_4636_:
{
lean_object* v___x_4639_; 
if (v_isShared_4616_ == 0)
{
lean_ctor_set(v___x_4615_, 4, v___x_4637_);
lean_ctor_set(v___x_4615_, 3, v___y_4632_);
lean_ctor_set(v___x_4615_, 2, v_v_4619_);
lean_ctor_set(v___x_4615_, 1, v_k_4618_);
lean_ctor_set(v___x_4615_, 0, v___x_4630_);
v___x_4639_ = v___x_4615_;
goto v_reusejp_4638_;
}
else
{
lean_object* v_reuseFailAlloc_4640_; 
v_reuseFailAlloc_4640_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4640_, 0, v___x_4630_);
lean_ctor_set(v_reuseFailAlloc_4640_, 1, v_k_4618_);
lean_ctor_set(v_reuseFailAlloc_4640_, 2, v_v_4619_);
lean_ctor_set(v_reuseFailAlloc_4640_, 3, v___y_4632_);
lean_ctor_set(v_reuseFailAlloc_4640_, 4, v___x_4637_);
v___x_4639_ = v_reuseFailAlloc_4640_;
goto v_reusejp_4638_;
}
v_reusejp_4638_:
{
return v___x_4639_;
}
}
}
v___jp_4642_:
{
lean_object* v___x_4644_; lean_object* v___x_4646_; 
v___x_4644_ = lean_nat_add(v___x_4629_, v___y_4643_);
lean_dec(v___y_4643_);
lean_dec(v___x_4629_);
if (v_isShared_4456_ == 0)
{
lean_ctor_set(v___x_4455_, 4, v_l_4620_);
lean_ctor_set(v___x_4455_, 0, v___x_4644_);
v___x_4646_ = v___x_4455_;
goto v_reusejp_4645_;
}
else
{
lean_object* v_reuseFailAlloc_4650_; 
v_reuseFailAlloc_4650_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4650_, 0, v___x_4644_);
lean_ctor_set(v_reuseFailAlloc_4650_, 1, v_k_4450_);
lean_ctor_set(v_reuseFailAlloc_4650_, 2, v_v_4451_);
lean_ctor_set(v_reuseFailAlloc_4650_, 3, v_l_4452_);
lean_ctor_set(v_reuseFailAlloc_4650_, 4, v_l_4620_);
v___x_4646_ = v_reuseFailAlloc_4650_;
goto v_reusejp_4645_;
}
v_reusejp_4645_:
{
lean_object* v___x_4647_; 
v___x_4647_ = lean_nat_add(v___x_4599_, v_size_4622_);
if (lean_obj_tag(v_r_4621_) == 0)
{
lean_object* v_size_4648_; 
v_size_4648_ = lean_ctor_get(v_r_4621_, 0);
lean_inc(v_size_4648_);
v___y_4632_ = v___x_4646_;
v___y_4633_ = v___x_4647_;
v___y_4634_ = v_size_4648_;
goto v___jp_4631_;
}
else
{
lean_object* v___x_4649_; 
v___x_4649_ = lean_unsigned_to_nat(0u);
v___y_4632_ = v___x_4646_;
v___y_4633_ = v___x_4647_;
v___y_4634_ = v___x_4649_;
goto v___jp_4631_;
}
}
}
}
}
else
{
lean_object* v___x_4659_; lean_object* v___x_4660_; lean_object* v___x_4661_; lean_object* v___x_4663_; 
lean_del_object(v___x_4455_);
v___x_4659_ = lean_nat_add(v___x_4599_, v_size_4600_);
v___x_4660_ = lean_nat_add(v___x_4659_, v_size_4601_);
lean_dec(v_size_4601_);
v___x_4661_ = lean_nat_add(v___x_4659_, v_size_4617_);
lean_dec(v___x_4659_);
lean_inc_ref(v_l_4452_);
if (v_isShared_4616_ == 0)
{
lean_ctor_set(v___x_4615_, 4, v_l_4604_);
lean_ctor_set(v___x_4615_, 3, v_l_4452_);
lean_ctor_set(v___x_4615_, 2, v_v_4451_);
lean_ctor_set(v___x_4615_, 1, v_k_4450_);
lean_ctor_set(v___x_4615_, 0, v___x_4661_);
v___x_4663_ = v___x_4615_;
goto v_reusejp_4662_;
}
else
{
lean_object* v_reuseFailAlloc_4676_; 
v_reuseFailAlloc_4676_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4676_, 0, v___x_4661_);
lean_ctor_set(v_reuseFailAlloc_4676_, 1, v_k_4450_);
lean_ctor_set(v_reuseFailAlloc_4676_, 2, v_v_4451_);
lean_ctor_set(v_reuseFailAlloc_4676_, 3, v_l_4452_);
lean_ctor_set(v_reuseFailAlloc_4676_, 4, v_l_4604_);
v___x_4663_ = v_reuseFailAlloc_4676_;
goto v_reusejp_4662_;
}
v_reusejp_4662_:
{
lean_object* v___x_4665_; uint8_t v_isShared_4666_; uint8_t v_isSharedCheck_4670_; 
v_isSharedCheck_4670_ = !lean_is_exclusive(v_l_4452_);
if (v_isSharedCheck_4670_ == 0)
{
lean_object* v_unused_4671_; lean_object* v_unused_4672_; lean_object* v_unused_4673_; lean_object* v_unused_4674_; lean_object* v_unused_4675_; 
v_unused_4671_ = lean_ctor_get(v_l_4452_, 4);
lean_dec(v_unused_4671_);
v_unused_4672_ = lean_ctor_get(v_l_4452_, 3);
lean_dec(v_unused_4672_);
v_unused_4673_ = lean_ctor_get(v_l_4452_, 2);
lean_dec(v_unused_4673_);
v_unused_4674_ = lean_ctor_get(v_l_4452_, 1);
lean_dec(v_unused_4674_);
v_unused_4675_ = lean_ctor_get(v_l_4452_, 0);
lean_dec(v_unused_4675_);
v___x_4665_ = v_l_4452_;
v_isShared_4666_ = v_isSharedCheck_4670_;
goto v_resetjp_4664_;
}
else
{
lean_dec(v_l_4452_);
v___x_4665_ = lean_box(0);
v_isShared_4666_ = v_isSharedCheck_4670_;
goto v_resetjp_4664_;
}
v_resetjp_4664_:
{
lean_object* v___x_4668_; 
if (v_isShared_4666_ == 0)
{
lean_ctor_set(v___x_4665_, 4, v_r_4605_);
lean_ctor_set(v___x_4665_, 3, v___x_4663_);
lean_ctor_set(v___x_4665_, 2, v_v_4603_);
lean_ctor_set(v___x_4665_, 1, v_k_4602_);
lean_ctor_set(v___x_4665_, 0, v___x_4660_);
v___x_4668_ = v___x_4665_;
goto v_reusejp_4667_;
}
else
{
lean_object* v_reuseFailAlloc_4669_; 
v_reuseFailAlloc_4669_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4669_, 0, v___x_4660_);
lean_ctor_set(v_reuseFailAlloc_4669_, 1, v_k_4602_);
lean_ctor_set(v_reuseFailAlloc_4669_, 2, v_v_4603_);
lean_ctor_set(v_reuseFailAlloc_4669_, 3, v___x_4663_);
lean_ctor_set(v_reuseFailAlloc_4669_, 4, v_r_4605_);
v___x_4668_ = v_reuseFailAlloc_4669_;
goto v_reusejp_4667_;
}
v_reusejp_4667_:
{
return v___x_4668_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_4683_; 
v_l_4683_ = lean_ctor_get(v_impl_4598_, 3);
lean_inc(v_l_4683_);
if (lean_obj_tag(v_l_4683_) == 0)
{
lean_object* v_r_4684_; lean_object* v_k_4685_; lean_object* v_v_4686_; lean_object* v___x_4688_; uint8_t v_isShared_4689_; uint8_t v_isSharedCheck_4709_; 
v_r_4684_ = lean_ctor_get(v_impl_4598_, 4);
v_k_4685_ = lean_ctor_get(v_impl_4598_, 1);
v_v_4686_ = lean_ctor_get(v_impl_4598_, 2);
v_isSharedCheck_4709_ = !lean_is_exclusive(v_impl_4598_);
if (v_isSharedCheck_4709_ == 0)
{
lean_object* v_unused_4710_; lean_object* v_unused_4711_; 
v_unused_4710_ = lean_ctor_get(v_impl_4598_, 3);
lean_dec(v_unused_4710_);
v_unused_4711_ = lean_ctor_get(v_impl_4598_, 0);
lean_dec(v_unused_4711_);
v___x_4688_ = v_impl_4598_;
v_isShared_4689_ = v_isSharedCheck_4709_;
goto v_resetjp_4687_;
}
else
{
lean_inc(v_r_4684_);
lean_inc(v_v_4686_);
lean_inc(v_k_4685_);
lean_dec(v_impl_4598_);
v___x_4688_ = lean_box(0);
v_isShared_4689_ = v_isSharedCheck_4709_;
goto v_resetjp_4687_;
}
v_resetjp_4687_:
{
lean_object* v_k_4690_; lean_object* v_v_4691_; lean_object* v___x_4693_; uint8_t v_isShared_4694_; uint8_t v_isSharedCheck_4705_; 
v_k_4690_ = lean_ctor_get(v_l_4683_, 1);
v_v_4691_ = lean_ctor_get(v_l_4683_, 2);
v_isSharedCheck_4705_ = !lean_is_exclusive(v_l_4683_);
if (v_isSharedCheck_4705_ == 0)
{
lean_object* v_unused_4706_; lean_object* v_unused_4707_; lean_object* v_unused_4708_; 
v_unused_4706_ = lean_ctor_get(v_l_4683_, 4);
lean_dec(v_unused_4706_);
v_unused_4707_ = lean_ctor_get(v_l_4683_, 3);
lean_dec(v_unused_4707_);
v_unused_4708_ = lean_ctor_get(v_l_4683_, 0);
lean_dec(v_unused_4708_);
v___x_4693_ = v_l_4683_;
v_isShared_4694_ = v_isSharedCheck_4705_;
goto v_resetjp_4692_;
}
else
{
lean_inc(v_v_4691_);
lean_inc(v_k_4690_);
lean_dec(v_l_4683_);
v___x_4693_ = lean_box(0);
v_isShared_4694_ = v_isSharedCheck_4705_;
goto v_resetjp_4692_;
}
v_resetjp_4692_:
{
lean_object* v___x_4695_; lean_object* v___x_4697_; 
v___x_4695_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_4684_, 2);
if (v_isShared_4694_ == 0)
{
lean_ctor_set(v___x_4693_, 4, v_r_4684_);
lean_ctor_set(v___x_4693_, 3, v_r_4684_);
lean_ctor_set(v___x_4693_, 2, v_v_4451_);
lean_ctor_set(v___x_4693_, 1, v_k_4450_);
lean_ctor_set(v___x_4693_, 0, v___x_4599_);
v___x_4697_ = v___x_4693_;
goto v_reusejp_4696_;
}
else
{
lean_object* v_reuseFailAlloc_4704_; 
v_reuseFailAlloc_4704_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4704_, 0, v___x_4599_);
lean_ctor_set(v_reuseFailAlloc_4704_, 1, v_k_4450_);
lean_ctor_set(v_reuseFailAlloc_4704_, 2, v_v_4451_);
lean_ctor_set(v_reuseFailAlloc_4704_, 3, v_r_4684_);
lean_ctor_set(v_reuseFailAlloc_4704_, 4, v_r_4684_);
v___x_4697_ = v_reuseFailAlloc_4704_;
goto v_reusejp_4696_;
}
v_reusejp_4696_:
{
lean_object* v___x_4699_; 
lean_inc(v_r_4684_);
if (v_isShared_4689_ == 0)
{
lean_ctor_set(v___x_4688_, 3, v_r_4684_);
lean_ctor_set(v___x_4688_, 0, v___x_4599_);
v___x_4699_ = v___x_4688_;
goto v_reusejp_4698_;
}
else
{
lean_object* v_reuseFailAlloc_4703_; 
v_reuseFailAlloc_4703_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4703_, 0, v___x_4599_);
lean_ctor_set(v_reuseFailAlloc_4703_, 1, v_k_4685_);
lean_ctor_set(v_reuseFailAlloc_4703_, 2, v_v_4686_);
lean_ctor_set(v_reuseFailAlloc_4703_, 3, v_r_4684_);
lean_ctor_set(v_reuseFailAlloc_4703_, 4, v_r_4684_);
v___x_4699_ = v_reuseFailAlloc_4703_;
goto v_reusejp_4698_;
}
v_reusejp_4698_:
{
lean_object* v___x_4701_; 
if (v_isShared_4456_ == 0)
{
lean_ctor_set(v___x_4455_, 4, v___x_4699_);
lean_ctor_set(v___x_4455_, 3, v___x_4697_);
lean_ctor_set(v___x_4455_, 2, v_v_4691_);
lean_ctor_set(v___x_4455_, 1, v_k_4690_);
lean_ctor_set(v___x_4455_, 0, v___x_4695_);
v___x_4701_ = v___x_4455_;
goto v_reusejp_4700_;
}
else
{
lean_object* v_reuseFailAlloc_4702_; 
v_reuseFailAlloc_4702_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4702_, 0, v___x_4695_);
lean_ctor_set(v_reuseFailAlloc_4702_, 1, v_k_4690_);
lean_ctor_set(v_reuseFailAlloc_4702_, 2, v_v_4691_);
lean_ctor_set(v_reuseFailAlloc_4702_, 3, v___x_4697_);
lean_ctor_set(v_reuseFailAlloc_4702_, 4, v___x_4699_);
v___x_4701_ = v_reuseFailAlloc_4702_;
goto v_reusejp_4700_;
}
v_reusejp_4700_:
{
return v___x_4701_;
}
}
}
}
}
}
else
{
lean_object* v_r_4712_; 
v_r_4712_ = lean_ctor_get(v_impl_4598_, 4);
lean_inc(v_r_4712_);
if (lean_obj_tag(v_r_4712_) == 0)
{
lean_object* v_k_4713_; lean_object* v_v_4714_; lean_object* v___x_4716_; uint8_t v_isShared_4717_; uint8_t v_isSharedCheck_4725_; 
v_k_4713_ = lean_ctor_get(v_impl_4598_, 1);
v_v_4714_ = lean_ctor_get(v_impl_4598_, 2);
v_isSharedCheck_4725_ = !lean_is_exclusive(v_impl_4598_);
if (v_isSharedCheck_4725_ == 0)
{
lean_object* v_unused_4726_; lean_object* v_unused_4727_; lean_object* v_unused_4728_; 
v_unused_4726_ = lean_ctor_get(v_impl_4598_, 4);
lean_dec(v_unused_4726_);
v_unused_4727_ = lean_ctor_get(v_impl_4598_, 3);
lean_dec(v_unused_4727_);
v_unused_4728_ = lean_ctor_get(v_impl_4598_, 0);
lean_dec(v_unused_4728_);
v___x_4716_ = v_impl_4598_;
v_isShared_4717_ = v_isSharedCheck_4725_;
goto v_resetjp_4715_;
}
else
{
lean_inc(v_v_4714_);
lean_inc(v_k_4713_);
lean_dec(v_impl_4598_);
v___x_4716_ = lean_box(0);
v_isShared_4717_ = v_isSharedCheck_4725_;
goto v_resetjp_4715_;
}
v_resetjp_4715_:
{
lean_object* v___x_4718_; lean_object* v___x_4720_; 
v___x_4718_ = lean_unsigned_to_nat(3u);
if (v_isShared_4717_ == 0)
{
lean_ctor_set(v___x_4716_, 4, v_l_4683_);
lean_ctor_set(v___x_4716_, 2, v_v_4451_);
lean_ctor_set(v___x_4716_, 1, v_k_4450_);
lean_ctor_set(v___x_4716_, 0, v___x_4599_);
v___x_4720_ = v___x_4716_;
goto v_reusejp_4719_;
}
else
{
lean_object* v_reuseFailAlloc_4724_; 
v_reuseFailAlloc_4724_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4724_, 0, v___x_4599_);
lean_ctor_set(v_reuseFailAlloc_4724_, 1, v_k_4450_);
lean_ctor_set(v_reuseFailAlloc_4724_, 2, v_v_4451_);
lean_ctor_set(v_reuseFailAlloc_4724_, 3, v_l_4683_);
lean_ctor_set(v_reuseFailAlloc_4724_, 4, v_l_4683_);
v___x_4720_ = v_reuseFailAlloc_4724_;
goto v_reusejp_4719_;
}
v_reusejp_4719_:
{
lean_object* v___x_4722_; 
if (v_isShared_4456_ == 0)
{
lean_ctor_set(v___x_4455_, 4, v_r_4712_);
lean_ctor_set(v___x_4455_, 3, v___x_4720_);
lean_ctor_set(v___x_4455_, 2, v_v_4714_);
lean_ctor_set(v___x_4455_, 1, v_k_4713_);
lean_ctor_set(v___x_4455_, 0, v___x_4718_);
v___x_4722_ = v___x_4455_;
goto v_reusejp_4721_;
}
else
{
lean_object* v_reuseFailAlloc_4723_; 
v_reuseFailAlloc_4723_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4723_, 0, v___x_4718_);
lean_ctor_set(v_reuseFailAlloc_4723_, 1, v_k_4713_);
lean_ctor_set(v_reuseFailAlloc_4723_, 2, v_v_4714_);
lean_ctor_set(v_reuseFailAlloc_4723_, 3, v___x_4720_);
lean_ctor_set(v_reuseFailAlloc_4723_, 4, v_r_4712_);
v___x_4722_ = v_reuseFailAlloc_4723_;
goto v_reusejp_4721_;
}
v_reusejp_4721_:
{
return v___x_4722_;
}
}
}
}
else
{
lean_object* v___x_4729_; lean_object* v___x_4731_; 
v___x_4729_ = lean_unsigned_to_nat(2u);
if (v_isShared_4456_ == 0)
{
lean_ctor_set(v___x_4455_, 4, v_impl_4598_);
lean_ctor_set(v___x_4455_, 3, v_r_4712_);
lean_ctor_set(v___x_4455_, 0, v___x_4729_);
v___x_4731_ = v___x_4455_;
goto v_reusejp_4730_;
}
else
{
lean_object* v_reuseFailAlloc_4732_; 
v_reuseFailAlloc_4732_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4732_, 0, v___x_4729_);
lean_ctor_set(v_reuseFailAlloc_4732_, 1, v_k_4450_);
lean_ctor_set(v_reuseFailAlloc_4732_, 2, v_v_4451_);
lean_ctor_set(v_reuseFailAlloc_4732_, 3, v_r_4712_);
lean_ctor_set(v_reuseFailAlloc_4732_, 4, v_impl_4598_);
v___x_4731_ = v_reuseFailAlloc_4732_;
goto v_reusejp_4730_;
}
v_reusejp_4730_:
{
return v___x_4731_;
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
lean_object* v___x_4734_; lean_object* v___x_4735_; 
v___x_4734_ = lean_unsigned_to_nat(1u);
v___x_4735_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4735_, 0, v___x_4734_);
lean_ctor_set(v___x_4735_, 1, v_k_4446_);
lean_ctor_set(v___x_4735_, 2, v_v_4447_);
lean_ctor_set(v___x_4735_, 3, v_t_4448_);
lean_ctor_set(v___x_4735_, 4, v_t_4448_);
return v___x_4735_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Level_collectMVars_spec__0___redArg(lean_object* v_k_4736_, lean_object* v_t_4737_){
_start:
{
if (lean_obj_tag(v_t_4737_) == 0)
{
lean_object* v_k_4738_; lean_object* v_l_4739_; lean_object* v_r_4740_; uint8_t v___x_4741_; 
v_k_4738_ = lean_ctor_get(v_t_4737_, 1);
v_l_4739_ = lean_ctor_get(v_t_4737_, 3);
v_r_4740_ = lean_ctor_get(v_t_4737_, 4);
v___x_4741_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_4736_, v_k_4738_);
switch(v___x_4741_)
{
case 0:
{
v_t_4737_ = v_l_4739_;
goto _start;
}
case 1:
{
uint8_t v___x_4743_; 
v___x_4743_ = 1;
return v___x_4743_;
}
default: 
{
v_t_4737_ = v_r_4740_;
goto _start;
}
}
}
else
{
uint8_t v___x_4745_; 
v___x_4745_ = 0;
return v___x_4745_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Level_collectMVars_spec__0___redArg___boxed(lean_object* v_k_4746_, lean_object* v_t_4747_){
_start:
{
uint8_t v_res_4748_; lean_object* v_r_4749_; 
v_res_4748_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Level_collectMVars_spec__0___redArg(v_k_4746_, v_t_4747_);
lean_dec(v_t_4747_);
lean_dec(v_k_4746_);
v_r_4749_ = lean_box(v_res_4748_);
return v_r_4749_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_collectMVars(lean_object* v_u_4750_, lean_object* v_s_4751_){
_start:
{
lean_object* v_u_4753_; lean_object* v_v_4754_; 
switch(lean_obj_tag(v_u_4750_))
{
case 1:
{
lean_object* v_a_4757_; 
v_a_4757_ = lean_ctor_get(v_u_4750_, 0);
lean_inc(v_a_4757_);
lean_dec_ref_known(v_u_4750_, 1);
v_u_4750_ = v_a_4757_;
goto _start;
}
case 2:
{
lean_object* v_a_4759_; lean_object* v_a_4760_; 
v_a_4759_ = lean_ctor_get(v_u_4750_, 0);
lean_inc(v_a_4759_);
v_a_4760_ = lean_ctor_get(v_u_4750_, 1);
lean_inc(v_a_4760_);
lean_dec_ref_known(v_u_4750_, 2);
v_u_4753_ = v_a_4759_;
v_v_4754_ = v_a_4760_;
goto v___jp_4752_;
}
case 3:
{
lean_object* v_a_4761_; lean_object* v_a_4762_; 
v_a_4761_ = lean_ctor_get(v_u_4750_, 0);
lean_inc(v_a_4761_);
v_a_4762_ = lean_ctor_get(v_u_4750_, 1);
lean_inc(v_a_4762_);
lean_dec_ref_known(v_u_4750_, 2);
v_u_4753_ = v_a_4761_;
v_v_4754_ = v_a_4762_;
goto v___jp_4752_;
}
case 5:
{
lean_object* v_a_4763_; uint8_t v___x_4764_; 
v_a_4763_ = lean_ctor_get(v_u_4750_, 0);
lean_inc(v_a_4763_);
lean_dec_ref_known(v_u_4750_, 1);
v___x_4764_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Level_collectMVars_spec__0___redArg(v_a_4763_, v_s_4751_);
if (v___x_4764_ == 0)
{
lean_object* v___x_4765_; lean_object* v___x_4766_; 
v___x_4765_ = lean_box(0);
v___x_4766_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_collectMVars_spec__1___redArg(v_a_4763_, v___x_4765_, v_s_4751_);
return v___x_4766_;
}
else
{
lean_dec(v_a_4763_);
return v_s_4751_;
}
}
default: 
{
lean_dec(v_u_4750_);
return v_s_4751_;
}
}
v___jp_4752_:
{
lean_object* v___x_4755_; 
v___x_4755_ = l_Lean_Level_collectMVars(v_v_4754_, v_s_4751_);
v_u_4750_ = v_u_4753_;
v_s_4751_ = v___x_4755_;
goto _start;
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Level_collectMVars_spec__0(lean_object* v_00_u03b2_4767_, lean_object* v_k_4768_, lean_object* v_t_4769_){
_start:
{
uint8_t v___x_4770_; 
v___x_4770_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Level_collectMVars_spec__0___redArg(v_k_4768_, v_t_4769_);
return v___x_4770_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Level_collectMVars_spec__0___boxed(lean_object* v_00_u03b2_4771_, lean_object* v_k_4772_, lean_object* v_t_4773_){
_start:
{
uint8_t v_res_4774_; lean_object* v_r_4775_; 
v_res_4774_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Level_collectMVars_spec__0(v_00_u03b2_4771_, v_k_4772_, v_t_4773_);
lean_dec(v_t_4773_);
lean_dec(v_k_4772_);
v_r_4775_ = lean_box(v_res_4774_);
return v_r_4775_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_collectMVars_spec__1(lean_object* v_00_u03b2_4776_, lean_object* v_k_4777_, lean_object* v_v_4778_, lean_object* v_t_4779_, lean_object* v_hl_4780_){
_start:
{
lean_object* v___x_4781_; 
v___x_4781_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_collectMVars_spec__1___redArg(v_k_4777_, v_v_4778_, v_t_4779_);
return v___x_4781_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_find_x3f_visit(lean_object* v_p_4782_, lean_object* v_u_4783_){
_start:
{
lean_object* v_u_4785_; lean_object* v_v_4786_; lean_object* v___x_4789_; uint8_t v___x_4790_; 
lean_inc_ref(v_p_4782_);
lean_inc(v_u_4783_);
v___x_4789_ = lean_apply_1(v_p_4782_, v_u_4783_);
v___x_4790_ = lean_unbox(v___x_4789_);
if (v___x_4790_ == 0)
{
switch(lean_obj_tag(v_u_4783_))
{
case 1:
{
lean_object* v_a_4791_; 
v_a_4791_ = lean_ctor_get(v_u_4783_, 0);
lean_inc(v_a_4791_);
lean_dec_ref_known(v_u_4783_, 1);
v_u_4783_ = v_a_4791_;
goto _start;
}
case 2:
{
lean_object* v_a_4793_; lean_object* v_a_4794_; 
v_a_4793_ = lean_ctor_get(v_u_4783_, 0);
lean_inc(v_a_4793_);
v_a_4794_ = lean_ctor_get(v_u_4783_, 1);
lean_inc(v_a_4794_);
lean_dec_ref_known(v_u_4783_, 2);
v_u_4785_ = v_a_4793_;
v_v_4786_ = v_a_4794_;
goto v___jp_4784_;
}
case 3:
{
lean_object* v_a_4795_; lean_object* v_a_4796_; 
v_a_4795_ = lean_ctor_get(v_u_4783_, 0);
lean_inc(v_a_4795_);
v_a_4796_ = lean_ctor_get(v_u_4783_, 1);
lean_inc(v_a_4796_);
lean_dec_ref_known(v_u_4783_, 2);
v_u_4785_ = v_a_4795_;
v_v_4786_ = v_a_4796_;
goto v___jp_4784_;
}
default: 
{
lean_object* v___x_4797_; 
lean_dec(v_u_4783_);
lean_dec_ref(v_p_4782_);
v___x_4797_ = lean_box(0);
return v___x_4797_;
}
}
}
else
{
lean_object* v___x_4798_; 
lean_dec_ref(v_p_4782_);
v___x_4798_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4798_, 0, v_u_4783_);
return v___x_4798_;
}
v___jp_4784_:
{
lean_object* v___x_4787_; 
lean_inc_ref(v_p_4782_);
v___x_4787_ = l___private_Lean_Level_0__Lean_Level_find_x3f_visit(v_p_4782_, v_u_4785_);
if (lean_obj_tag(v___x_4787_) == 0)
{
v_u_4783_ = v_v_4786_;
goto _start;
}
else
{
lean_dec(v_v_4786_);
lean_dec_ref(v_p_4782_);
return v___x_4787_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_find_x3f(lean_object* v_u_4799_, lean_object* v_p_4800_){
_start:
{
lean_object* v___x_4801_; 
v___x_4801_ = l___private_Lean_Level_0__Lean_Level_find_x3f_visit(v_p_4800_, v_u_4799_);
return v___x_4801_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_any(lean_object* v_u_4802_, lean_object* v_p_4803_){
_start:
{
lean_object* v___x_4804_; 
v___x_4804_ = l___private_Lean_Level_0__Lean_Level_find_x3f_visit(v_p_4803_, v_u_4802_);
if (lean_obj_tag(v___x_4804_) == 0)
{
uint8_t v___x_4805_; 
v___x_4805_ = 0;
return v___x_4805_;
}
else
{
uint8_t v___x_4806_; 
lean_dec_ref_known(v___x_4804_, 1);
v___x_4806_ = 1;
return v___x_4806_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_any___boxed(lean_object* v_u_4807_, lean_object* v_p_4808_){
_start:
{
uint8_t v_res_4809_; lean_object* v_r_4810_; 
v_res_4809_ = l_Lean_Level_any(v_u_4807_, v_p_4808_);
v_r_4810_ = lean_box(v_res_4809_);
return v_r_4810_;
}
}
LEAN_EXPORT lean_object* l_Lean_Nat_toLevel(lean_object* v_n_4811_){
_start:
{
lean_object* v___x_4812_; 
v___x_4812_ = l_Lean_Level_ofNat(v_n_4811_);
return v___x_4812_;
}
}
LEAN_EXPORT lean_object* l_Lean_Nat_toLevel___boxed(lean_object* v_n_4813_){
_start:
{
lean_object* v_res_4814_; 
v_res_4814_ = l_Lean_Nat_toLevel(v_n_4813_);
lean_dec(v_n_4813_);
return v_res_4814_;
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
