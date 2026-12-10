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
LEAN_EXPORT uint64_t l_Lean_instHashableLevelMVarId_hash(lean_object* v_x_123_){
_start:
{
uint64_t v___x_124_; 
v___x_124_ = 0ULL;
if (lean_obj_tag(v_x_123_) == 0)
{
uint64_t v___x_125_; 
v___x_125_ = 8934034000889494153ULL;
return v___x_125_;
}
else
{
uint64_t v_hash_126_; uint64_t v___x_127_; 
v_hash_126_ = lean_ctor_get_uint64(v_x_123_, sizeof(void*)*2);
v___x_127_ = lean_uint64_mix_hash(v___x_124_, v_hash_126_);
return v___x_127_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instHashableLevelMVarId_hash___boxed(lean_object* v_x_128_){
_start:
{
uint64_t v_res_129_; lean_object* v_r_130_; 
v_res_129_ = l_Lean_instHashableLevelMVarId_hash(v_x_128_);
lean_dec(v_x_128_);
v_r_130_ = lean_box_uint64(v_res_129_);
return v_r_130_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_instReprLevelMVarId_repr_spec__0(lean_object* v_a_133_){
_start:
{
lean_object* v___x_134_; 
v___x_134_ = lean_nat_to_int(v_a_133_);
return v___x_134_;
}
}
static lean_object* _init_l_Lean_instReprLevelMVarId_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_148_; lean_object* v___x_149_; 
v___x_148_ = lean_unsigned_to_nat(8u);
v___x_149_ = lean_nat_to_int(v___x_148_);
return v___x_149_;
}
}
static lean_object* _init_l_Lean_instReprLevelMVarId_repr___redArg___closed__9(void){
_start:
{
lean_object* v___x_151_; lean_object* v___x_152_; 
v___x_151_ = ((lean_object*)(l_Lean_instReprLevelMVarId_repr___redArg___closed__0));
v___x_152_ = lean_string_length(v___x_151_);
return v___x_152_;
}
}
static lean_object* _init_l_Lean_instReprLevelMVarId_repr___redArg___closed__10(void){
_start:
{
lean_object* v___x_153_; lean_object* v___x_154_; 
v___x_153_ = lean_obj_once(&l_Lean_instReprLevelMVarId_repr___redArg___closed__9, &l_Lean_instReprLevelMVarId_repr___redArg___closed__9_once, _init_l_Lean_instReprLevelMVarId_repr___redArg___closed__9);
v___x_154_ = lean_nat_to_int(v___x_153_);
return v___x_154_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprLevelMVarId_repr___redArg(lean_object* v_x_159_){
_start:
{
lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; lean_object* v___x_164_; uint8_t v___x_165_; lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; 
v___x_160_ = ((lean_object*)(l_Lean_instReprLevelMVarId_repr___redArg___closed__6));
v___x_161_ = lean_obj_once(&l_Lean_instReprLevelMVarId_repr___redArg___closed__7, &l_Lean_instReprLevelMVarId_repr___redArg___closed__7_once, _init_l_Lean_instReprLevelMVarId_repr___redArg___closed__7);
v___x_162_ = lean_unsigned_to_nat(0u);
v___x_163_ = l_Lean_Name_reprPrec(v_x_159_, v___x_162_);
v___x_164_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_164_, 0, v___x_161_);
lean_ctor_set(v___x_164_, 1, v___x_163_);
v___x_165_ = 0;
v___x_166_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_166_, 0, v___x_164_);
lean_ctor_set_uint8(v___x_166_, sizeof(void*)*1, v___x_165_);
v___x_167_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_167_, 0, v___x_160_);
lean_ctor_set(v___x_167_, 1, v___x_166_);
v___x_168_ = lean_obj_once(&l_Lean_instReprLevelMVarId_repr___redArg___closed__10, &l_Lean_instReprLevelMVarId_repr___redArg___closed__10_once, _init_l_Lean_instReprLevelMVarId_repr___redArg___closed__10);
v___x_169_ = ((lean_object*)(l_Lean_instReprLevelMVarId_repr___redArg___closed__11));
v___x_170_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_170_, 0, v___x_169_);
lean_ctor_set(v___x_170_, 1, v___x_167_);
v___x_171_ = ((lean_object*)(l_Lean_instReprLevelMVarId_repr___redArg___closed__12));
v___x_172_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_172_, 0, v___x_170_);
lean_ctor_set(v___x_172_, 1, v___x_171_);
v___x_173_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_173_, 0, v___x_168_);
lean_ctor_set(v___x_173_, 1, v___x_172_);
v___x_174_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_174_, 0, v___x_173_);
lean_ctor_set_uint8(v___x_174_, sizeof(void*)*1, v___x_165_);
return v___x_174_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprLevelMVarId_repr(lean_object* v_x_175_, lean_object* v_prec_176_){
_start:
{
lean_object* v___x_177_; 
v___x_177_ = l_Lean_instReprLevelMVarId_repr___redArg(v_x_175_);
return v___x_177_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprLevelMVarId_repr___boxed(lean_object* v_x_178_, lean_object* v_prec_179_){
_start:
{
lean_object* v_res_180_; 
v_res_180_ = l_Lean_instReprLevelMVarId_repr(v_x_178_, v_prec_179_);
lean_dec(v_prec_179_);
return v_res_180_;
}
}
static lean_object* _init_l_Lean_instInhabitedLMVarIdSet___aux__1(void){
_start:
{
lean_object* v___x_185_; 
v___x_185_ = lean_box(1);
return v___x_185_;
}
}
static lean_object* _init_l_Lean_instInhabitedLMVarIdSet(void){
_start:
{
lean_object* v___x_186_; 
v___x_186_ = lean_box(1);
return v___x_186_;
}
}
static lean_object* _init_l_Lean_instEmptyCollectionLMVarIdSet___aux__1(void){
_start:
{
lean_object* v___x_187_; 
v___x_187_ = lean_box(1);
return v___x_187_;
}
}
static lean_object* _init_l_Lean_instEmptyCollectionLMVarIdSet(void){
_start:
{
lean_object* v___x_188_; 
v___x_188_ = lean_box(1);
return v___x_188_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInLMVarIdSetLMVarIdOfMonad___aux__1___redArg___lam__0(lean_object* v_f_189_, lean_object* v_a_190_, lean_object* v_b_191_, lean_object* v_c_192_){
_start:
{
lean_object* v___x_193_; 
v___x_193_ = lean_apply_2(v_f_189_, v_a_190_, v_c_192_);
return v___x_193_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInLMVarIdSetLMVarIdOfMonad___aux__1___redArg___lam__1(lean_object* v_toPure_194_, lean_object* v_____do__lift_195_){
_start:
{
lean_object* v_a_196_; lean_object* v___x_197_; 
v_a_196_ = lean_ctor_get(v_____do__lift_195_, 0);
lean_inc(v_a_196_);
lean_dec_ref(v_____do__lift_195_);
v___x_197_ = lean_apply_2(v_toPure_194_, lean_box(0), v_a_196_);
return v___x_197_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInLMVarIdSetLMVarIdOfMonad___aux__1___redArg(lean_object* v_inst_198_, lean_object* v_m_199_, lean_object* v_init_200_, lean_object* v_f_201_){
_start:
{
lean_object* v_toApplicative_202_; lean_object* v_toBind_203_; lean_object* v_toPure_204_; lean_object* v___f_205_; lean_object* v___x_206_; lean_object* v___f_207_; lean_object* v___x_208_; 
v_toApplicative_202_ = lean_ctor_get(v_inst_198_, 0);
v_toBind_203_ = lean_ctor_get(v_inst_198_, 1);
lean_inc(v_toBind_203_);
v_toPure_204_ = lean_ctor_get(v_toApplicative_202_, 1);
lean_inc(v_toPure_204_);
v___f_205_ = lean_alloc_closure((void*)(l_Lean_instForInLMVarIdSetLMVarIdOfMonad___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_205_, 0, v_f_201_);
v___x_206_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_198_, v___f_205_, v_init_200_, v_m_199_);
v___f_207_ = lean_alloc_closure((void*)(l_Lean_instForInLMVarIdSetLMVarIdOfMonad___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_207_, 0, v_toPure_204_);
v___x_208_ = lean_apply_4(v_toBind_203_, lean_box(0), lean_box(0), v___x_206_, v___f_207_);
return v___x_208_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInLMVarIdSetLMVarIdOfMonad___aux__1(lean_object* v_m_209_, lean_object* v_inst_210_, lean_object* v_00_u03b2_211_, lean_object* v_m_212_, lean_object* v_init_213_, lean_object* v_f_214_){
_start:
{
lean_object* v_toApplicative_215_; lean_object* v_toBind_216_; lean_object* v_toPure_217_; lean_object* v___f_218_; lean_object* v___x_219_; lean_object* v___f_220_; lean_object* v___x_221_; 
v_toApplicative_215_ = lean_ctor_get(v_inst_210_, 0);
v_toBind_216_ = lean_ctor_get(v_inst_210_, 1);
lean_inc(v_toBind_216_);
v_toPure_217_ = lean_ctor_get(v_toApplicative_215_, 1);
lean_inc(v_toPure_217_);
v___f_218_ = lean_alloc_closure((void*)(l_Lean_instForInLMVarIdSetLMVarIdOfMonad___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_218_, 0, v_f_214_);
v___x_219_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_210_, v___f_218_, v_init_213_, v_m_212_);
v___f_220_ = lean_alloc_closure((void*)(l_Lean_instForInLMVarIdSetLMVarIdOfMonad___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_220_, 0, v_toPure_217_);
v___x_221_ = lean_apply_4(v_toBind_216_, lean_box(0), lean_box(0), v___x_219_, v___f_220_);
return v___x_221_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInLMVarIdSetLMVarIdOfMonad___redArg(lean_object* v_inst_222_){
_start:
{
lean_object* v___x_223_; 
v___x_223_ = lean_alloc_closure((void*)(l_Lean_instForInLMVarIdSetLMVarIdOfMonad___aux__1), 6, 2);
lean_closure_set(v___x_223_, 0, lean_box(0));
lean_closure_set(v___x_223_, 1, v_inst_222_);
return v___x_223_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInLMVarIdSetLMVarIdOfMonad(lean_object* v_m_224_, lean_object* v_inst_225_){
_start:
{
lean_object* v___x_226_; 
v___x_226_ = lean_alloc_closure((void*)(l_Lean_instForInLMVarIdSetLMVarIdOfMonad___aux__1), 6, 2);
lean_closure_set(v___x_226_, 0, lean_box(0));
lean_closure_set(v___x_226_, 1, v_inst_225_);
return v___x_226_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionLMVarIdMap___aux__1___redArg(){
_start:
{
lean_object* v___x_228_; 
v___x_228_ = lean_box(1);
return v___x_228_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionLMVarIdMap___aux__1___redArg___boxed(lean_object* v___dummy_229_){
_start:
{
lean_object* v_res_230_; 
v_res_230_ = l_Lean_instEmptyCollectionLMVarIdMap___aux__1___redArg();
return v_res_230_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionLMVarIdMap___aux__1(lean_object* v_00_u03b1_231_){
_start:
{
lean_object* v___x_232_; 
v___x_232_ = lean_box(1);
return v___x_232_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionLMVarIdMap___redArg(){
_start:
{
lean_object* v___x_234_; 
v___x_234_ = lean_box(1);
return v___x_234_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionLMVarIdMap___redArg___boxed(lean_object* v___dummy_235_){
_start:
{
lean_object* v_res_236_; 
v_res_236_ = l_Lean_instEmptyCollectionLMVarIdMap___redArg();
return v_res_236_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionLMVarIdMap(lean_object* v_00_u03b1_237_){
_start:
{
lean_object* v___x_238_; 
v___x_238_ = lean_box(1);
return v___x_238_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInLMVarIdMapProdLMVarIdOfMonad___aux__1___redArg___lam__0(lean_object* v_f_239_, lean_object* v_a_240_, lean_object* v_b_241_, lean_object* v_c_242_){
_start:
{
lean_object* v___x_243_; lean_object* v___x_244_; 
v___x_243_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_243_, 0, v_a_240_);
lean_ctor_set(v___x_243_, 1, v_b_241_);
v___x_244_ = lean_apply_2(v_f_239_, v___x_243_, v_c_242_);
return v___x_244_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInLMVarIdMapProdLMVarIdOfMonad___aux__1___redArg(lean_object* v_inst_245_, lean_object* v_m_246_, lean_object* v_init_247_, lean_object* v_f_248_){
_start:
{
lean_object* v_toApplicative_249_; lean_object* v_toBind_250_; lean_object* v_toPure_251_; lean_object* v___f_252_; lean_object* v___x_253_; lean_object* v___f_254_; lean_object* v___x_255_; 
v_toApplicative_249_ = lean_ctor_get(v_inst_245_, 0);
v_toBind_250_ = lean_ctor_get(v_inst_245_, 1);
lean_inc(v_toBind_250_);
v_toPure_251_ = lean_ctor_get(v_toApplicative_249_, 1);
lean_inc(v_toPure_251_);
v___f_252_ = lean_alloc_closure((void*)(l_Lean_instForInLMVarIdMapProdLMVarIdOfMonad___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_252_, 0, v_f_248_);
v___x_253_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_245_, v___f_252_, v_init_247_, v_m_246_);
v___f_254_ = lean_alloc_closure((void*)(l_Lean_instForInLMVarIdSetLMVarIdOfMonad___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_254_, 0, v_toPure_251_);
v___x_255_ = lean_apply_4(v_toBind_250_, lean_box(0), lean_box(0), v___x_253_, v___f_254_);
return v___x_255_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInLMVarIdMapProdLMVarIdOfMonad___aux__1(lean_object* v_m_256_, lean_object* v_00_u03b1_257_, lean_object* v_inst_258_, lean_object* v_00_u03b2_259_, lean_object* v_m_260_, lean_object* v_init_261_, lean_object* v_f_262_){
_start:
{
lean_object* v_toApplicative_263_; lean_object* v_toBind_264_; lean_object* v_toPure_265_; lean_object* v___f_266_; lean_object* v___x_267_; lean_object* v___f_268_; lean_object* v___x_269_; 
v_toApplicative_263_ = lean_ctor_get(v_inst_258_, 0);
v_toBind_264_ = lean_ctor_get(v_inst_258_, 1);
lean_inc(v_toBind_264_);
v_toPure_265_ = lean_ctor_get(v_toApplicative_263_, 1);
lean_inc(v_toPure_265_);
v___f_266_ = lean_alloc_closure((void*)(l_Lean_instForInLMVarIdMapProdLMVarIdOfMonad___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_266_, 0, v_f_262_);
v___x_267_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_258_, v___f_266_, v_init_261_, v_m_260_);
v___f_268_ = lean_alloc_closure((void*)(l_Lean_instForInLMVarIdSetLMVarIdOfMonad___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_268_, 0, v_toPure_265_);
v___x_269_ = lean_apply_4(v_toBind_264_, lean_box(0), lean_box(0), v___x_267_, v___f_268_);
return v___x_269_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInLMVarIdMapProdLMVarIdOfMonad___redArg(lean_object* v_inst_270_){
_start:
{
lean_object* v___x_271_; 
v___x_271_ = lean_alloc_closure((void*)(l_Lean_instForInLMVarIdMapProdLMVarIdOfMonad___aux__1), 7, 3);
lean_closure_set(v___x_271_, 0, lean_box(0));
lean_closure_set(v___x_271_, 1, lean_box(0));
lean_closure_set(v___x_271_, 2, v_inst_270_);
return v___x_271_;
}
}
LEAN_EXPORT lean_object* l_Lean_instForInLMVarIdMapProdLMVarIdOfMonad(lean_object* v_m_272_, lean_object* v_00_u03b1_273_, lean_object* v_inst_274_){
_start:
{
lean_object* v___x_275_; 
v___x_275_ = lean_alloc_closure((void*)(l_Lean_instForInLMVarIdMapProdLMVarIdOfMonad___aux__1), 7, 3);
lean_closure_set(v___x_275_, 0, lean_box(0));
lean_closure_set(v___x_275_, 1, lean_box(0));
lean_closure_set(v___x_275_, 2, v_inst_274_);
return v___x_275_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedLMVarIdMap___redArg(){
_start:
{
lean_object* v___x_277_; 
v___x_277_ = lean_box(1);
return v___x_277_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedLMVarIdMap___redArg___boxed(lean_object* v___dummy_278_){
_start:
{
lean_object* v_res_279_; 
v_res_279_ = l_Lean_instInhabitedLMVarIdMap___redArg();
return v_res_279_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedLMVarIdMap(lean_object* v_00_u03b1_280_){
_start:
{
lean_object* v___x_281_; 
v___x_281_ = lean_box(1);
return v___x_281_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_ctorIdx___impl(lean_object* v_x_282_){
_start:
{
lean_object* v___x_283_; 
v___x_283_ = lean_obj_tag_nat(v_x_282_);
return v___x_283_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_ctorIdx___impl___boxed(lean_object* v_x_284_){
_start:
{
lean_object* v_res_285_; 
v_res_285_ = l_Lean_Level_ctorIdx___impl(v_x_284_);
lean_dec(v_x_284_);
return v_res_285_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_ctorElim___redArg(lean_object* v_t_286_, lean_object* v_k_287_){
_start:
{
switch(lean_obj_tag(v_t_286_))
{
case 0:
{
return v_k_287_;
}
case 2:
{
lean_object* v_a_288_; lean_object* v_a_289_; lean_object* v___x_290_; 
v_a_288_ = lean_ctor_get(v_t_286_, 0);
lean_inc(v_a_288_);
v_a_289_ = lean_ctor_get(v_t_286_, 1);
lean_inc(v_a_289_);
lean_dec_ref_known(v_t_286_, 2);
v___x_290_ = lean_apply_2(v_k_287_, v_a_288_, v_a_289_);
return v___x_290_;
}
case 3:
{
lean_object* v_a_291_; lean_object* v_a_292_; lean_object* v___x_293_; 
v_a_291_ = lean_ctor_get(v_t_286_, 0);
lean_inc(v_a_291_);
v_a_292_ = lean_ctor_get(v_t_286_, 1);
lean_inc(v_a_292_);
lean_dec_ref_known(v_t_286_, 2);
v___x_293_ = lean_apply_2(v_k_287_, v_a_291_, v_a_292_);
return v___x_293_;
}
default: 
{
lean_object* v_a_294_; lean_object* v___x_295_; 
v_a_294_ = lean_ctor_get(v_t_286_, 0);
lean_inc(v_a_294_);
lean_dec(v_t_286_);
v___x_295_ = lean_apply_1(v_k_287_, v_a_294_);
return v___x_295_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_ctorElim(lean_object* v_motive_296_, lean_object* v_ctorIdx_297_, lean_object* v_t_298_, lean_object* v_h_299_, lean_object* v_k_300_){
_start:
{
lean_object* v___x_301_; 
v___x_301_ = l_Lean_Level_ctorElim___redArg(v_t_298_, v_k_300_);
return v___x_301_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_ctorElim___boxed(lean_object* v_motive_302_, lean_object* v_ctorIdx_303_, lean_object* v_t_304_, lean_object* v_h_305_, lean_object* v_k_306_){
_start:
{
lean_object* v_res_307_; 
v_res_307_ = l_Lean_Level_ctorElim(v_motive_302_, v_ctorIdx_303_, v_t_304_, v_h_305_, v_k_306_);
lean_dec(v_ctorIdx_303_);
return v_res_307_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_zero_elim___redArg(lean_object* v_t_308_, lean_object* v_zero_309_){
_start:
{
lean_object* v___x_310_; 
v___x_310_ = l_Lean_Level_ctorElim___redArg(v_t_308_, v_zero_309_);
return v___x_310_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_zero_elim(lean_object* v_motive_311_, lean_object* v_t_312_, lean_object* v_h_313_, lean_object* v_zero_314_){
_start:
{
lean_object* v___x_315_; 
v___x_315_ = l_Lean_Level_ctorElim___redArg(v_t_312_, v_zero_314_);
return v___x_315_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_succ_elim___redArg(lean_object* v_t_316_, lean_object* v_succ_317_){
_start:
{
lean_object* v___x_318_; 
v___x_318_ = l_Lean_Level_ctorElim___redArg(v_t_316_, v_succ_317_);
return v___x_318_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_succ_elim(lean_object* v_motive_319_, lean_object* v_t_320_, lean_object* v_h_321_, lean_object* v_succ_322_){
_start:
{
lean_object* v___x_323_; 
v___x_323_ = l_Lean_Level_ctorElim___redArg(v_t_320_, v_succ_322_);
return v___x_323_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_max_elim___redArg(lean_object* v_t_324_, lean_object* v_max_325_){
_start:
{
lean_object* v___x_326_; 
v___x_326_ = l_Lean_Level_ctorElim___redArg(v_t_324_, v_max_325_);
return v___x_326_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_max_elim(lean_object* v_motive_327_, lean_object* v_t_328_, lean_object* v_h_329_, lean_object* v_max_330_){
_start:
{
lean_object* v___x_331_; 
v___x_331_ = l_Lean_Level_ctorElim___redArg(v_t_328_, v_max_330_);
return v___x_331_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_imax_elim___redArg(lean_object* v_t_332_, lean_object* v_imax_333_){
_start:
{
lean_object* v___x_334_; 
v___x_334_ = l_Lean_Level_ctorElim___redArg(v_t_332_, v_imax_333_);
return v___x_334_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_imax_elim(lean_object* v_motive_335_, lean_object* v_t_336_, lean_object* v_h_337_, lean_object* v_imax_338_){
_start:
{
lean_object* v___x_339_; 
v___x_339_ = l_Lean_Level_ctorElim___redArg(v_t_336_, v_imax_338_);
return v___x_339_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_param_elim___redArg(lean_object* v_t_340_, lean_object* v_param_341_){
_start:
{
lean_object* v___x_342_; 
v___x_342_ = l_Lean_Level_ctorElim___redArg(v_t_340_, v_param_341_);
return v___x_342_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_param_elim(lean_object* v_motive_343_, lean_object* v_t_344_, lean_object* v_h_345_, lean_object* v_param_346_){
_start:
{
lean_object* v___x_347_; 
v___x_347_ = l_Lean_Level_ctorElim___redArg(v_t_344_, v_param_346_);
return v___x_347_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_mvar_elim___redArg(lean_object* v_t_348_, lean_object* v_mvar_349_){
_start:
{
lean_object* v___x_350_; 
v___x_350_ = l_Lean_Level_ctorElim___redArg(v_t_348_, v_mvar_349_);
return v___x_350_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_mvar_elim(lean_object* v_motive_351_, lean_object* v_t_352_, lean_object* v_h_353_, lean_object* v_mvar_354_){
_start:
{
lean_object* v___x_355_; 
v___x_355_ = l_Lean_Level_ctorElim___redArg(v_t_352_, v_mvar_354_);
return v___x_355_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_casesOn___override___redArg(lean_object* v_t_356_, lean_object* v_zero_357_, lean_object* v_succ_358_, lean_object* v_max_359_, lean_object* v_imax_360_, lean_object* v_param_361_, lean_object* v_mvar_362_){
_start:
{
switch(lean_obj_tag(v_t_356_))
{
case 0:
{
lean_dec(v_mvar_362_);
lean_dec(v_param_361_);
lean_dec(v_imax_360_);
lean_dec(v_max_359_);
lean_dec(v_succ_358_);
lean_inc(v_zero_357_);
return v_zero_357_;
}
case 1:
{
lean_object* v_a_363_; lean_object* v___x_364_; 
lean_dec(v_mvar_362_);
lean_dec(v_param_361_);
lean_dec(v_imax_360_);
lean_dec(v_max_359_);
v_a_363_ = lean_ctor_get(v_t_356_, 0);
lean_inc(v_a_363_);
lean_dec_ref_known(v_t_356_, 1);
v___x_364_ = lean_apply_1(v_succ_358_, v_a_363_);
return v___x_364_;
}
case 2:
{
lean_object* v_a_365_; lean_object* v_a_366_; lean_object* v___x_367_; 
lean_dec(v_mvar_362_);
lean_dec(v_param_361_);
lean_dec(v_imax_360_);
lean_dec(v_succ_358_);
v_a_365_ = lean_ctor_get(v_t_356_, 0);
lean_inc(v_a_365_);
v_a_366_ = lean_ctor_get(v_t_356_, 1);
lean_inc(v_a_366_);
lean_dec_ref_known(v_t_356_, 2);
v___x_367_ = lean_apply_2(v_max_359_, v_a_365_, v_a_366_);
return v___x_367_;
}
case 3:
{
lean_object* v_a_368_; lean_object* v_a_369_; lean_object* v___x_370_; 
lean_dec(v_mvar_362_);
lean_dec(v_param_361_);
lean_dec(v_max_359_);
lean_dec(v_succ_358_);
v_a_368_ = lean_ctor_get(v_t_356_, 0);
lean_inc(v_a_368_);
v_a_369_ = lean_ctor_get(v_t_356_, 1);
lean_inc(v_a_369_);
lean_dec_ref_known(v_t_356_, 2);
v___x_370_ = lean_apply_2(v_imax_360_, v_a_368_, v_a_369_);
return v___x_370_;
}
case 4:
{
lean_object* v_a_371_; lean_object* v___x_372_; 
lean_dec(v_mvar_362_);
lean_dec(v_imax_360_);
lean_dec(v_max_359_);
lean_dec(v_succ_358_);
v_a_371_ = lean_ctor_get(v_t_356_, 0);
lean_inc(v_a_371_);
lean_dec_ref_known(v_t_356_, 1);
v___x_372_ = lean_apply_1(v_param_361_, v_a_371_);
return v___x_372_;
}
default: 
{
lean_object* v_a_373_; lean_object* v___x_374_; 
lean_dec(v_param_361_);
lean_dec(v_imax_360_);
lean_dec(v_max_359_);
lean_dec(v_succ_358_);
v_a_373_ = lean_ctor_get(v_t_356_, 0);
lean_inc(v_a_373_);
lean_dec_ref_known(v_t_356_, 1);
v___x_374_ = lean_apply_1(v_mvar_362_, v_a_373_);
return v___x_374_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_casesOn___override___redArg___boxed(lean_object* v_t_375_, lean_object* v_zero_376_, lean_object* v_succ_377_, lean_object* v_max_378_, lean_object* v_imax_379_, lean_object* v_param_380_, lean_object* v_mvar_381_){
_start:
{
lean_object* v_res_382_; 
v_res_382_ = l_Lean_Level_casesOn___override___redArg(v_t_375_, v_zero_376_, v_succ_377_, v_max_378_, v_imax_379_, v_param_380_, v_mvar_381_);
lean_dec(v_zero_376_);
return v_res_382_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_casesOn___override(lean_object* v_motive_383_, lean_object* v_t_384_, lean_object* v_zero_385_, lean_object* v_succ_386_, lean_object* v_max_387_, lean_object* v_imax_388_, lean_object* v_param_389_, lean_object* v_mvar_390_){
_start:
{
switch(lean_obj_tag(v_t_384_))
{
case 0:
{
lean_dec(v_mvar_390_);
lean_dec(v_param_389_);
lean_dec(v_imax_388_);
lean_dec(v_max_387_);
lean_dec(v_succ_386_);
lean_inc(v_zero_385_);
return v_zero_385_;
}
case 1:
{
lean_object* v_a_391_; lean_object* v___x_392_; 
lean_dec(v_mvar_390_);
lean_dec(v_param_389_);
lean_dec(v_imax_388_);
lean_dec(v_max_387_);
v_a_391_ = lean_ctor_get(v_t_384_, 0);
lean_inc(v_a_391_);
lean_dec_ref_known(v_t_384_, 1);
v___x_392_ = lean_apply_1(v_succ_386_, v_a_391_);
return v___x_392_;
}
case 2:
{
lean_object* v_a_393_; lean_object* v_a_394_; lean_object* v___x_395_; 
lean_dec(v_mvar_390_);
lean_dec(v_param_389_);
lean_dec(v_imax_388_);
lean_dec(v_succ_386_);
v_a_393_ = lean_ctor_get(v_t_384_, 0);
lean_inc(v_a_393_);
v_a_394_ = lean_ctor_get(v_t_384_, 1);
lean_inc(v_a_394_);
lean_dec_ref_known(v_t_384_, 2);
v___x_395_ = lean_apply_2(v_max_387_, v_a_393_, v_a_394_);
return v___x_395_;
}
case 3:
{
lean_object* v_a_396_; lean_object* v_a_397_; lean_object* v___x_398_; 
lean_dec(v_mvar_390_);
lean_dec(v_param_389_);
lean_dec(v_max_387_);
lean_dec(v_succ_386_);
v_a_396_ = lean_ctor_get(v_t_384_, 0);
lean_inc(v_a_396_);
v_a_397_ = lean_ctor_get(v_t_384_, 1);
lean_inc(v_a_397_);
lean_dec_ref_known(v_t_384_, 2);
v___x_398_ = lean_apply_2(v_imax_388_, v_a_396_, v_a_397_);
return v___x_398_;
}
case 4:
{
lean_object* v_a_399_; lean_object* v___x_400_; 
lean_dec(v_mvar_390_);
lean_dec(v_imax_388_);
lean_dec(v_max_387_);
lean_dec(v_succ_386_);
v_a_399_ = lean_ctor_get(v_t_384_, 0);
lean_inc(v_a_399_);
lean_dec_ref_known(v_t_384_, 1);
v___x_400_ = lean_apply_1(v_param_389_, v_a_399_);
return v___x_400_;
}
default: 
{
lean_object* v_a_401_; lean_object* v___x_402_; 
lean_dec(v_param_389_);
lean_dec(v_imax_388_);
lean_dec(v_max_387_);
lean_dec(v_succ_386_);
v_a_401_ = lean_ctor_get(v_t_384_, 0);
lean_inc(v_a_401_);
lean_dec_ref_known(v_t_384_, 1);
v___x_402_ = lean_apply_1(v_mvar_390_, v_a_401_);
return v___x_402_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_casesOn___override___boxed(lean_object* v_motive_403_, lean_object* v_t_404_, lean_object* v_zero_405_, lean_object* v_succ_406_, lean_object* v_max_407_, lean_object* v_imax_408_, lean_object* v_param_409_, lean_object* v_mvar_410_){
_start:
{
lean_object* v_res_411_; 
v_res_411_ = l_Lean_Level_casesOn___override(v_motive_403_, v_t_404_, v_zero_405_, v_succ_406_, v_max_407_, v_imax_408_, v_param_409_, v_mvar_410_);
lean_dec(v_zero_405_);
return v_res_411_;
}
}
static lean_object* _init_l_Lean_Level_zero___override(void){
_start:
{
lean_object* v___x_412_; 
v___x_412_ = lean_box(0);
return v___x_412_;
}
}
static uint64_t _init_l_Lean_Level_data___override___closed__0(void){
_start:
{
uint8_t v___x_413_; lean_object* v___x_414_; uint64_t v___x_415_; uint64_t v___x_416_; 
v___x_413_ = 0;
v___x_414_ = lean_unsigned_to_nat(0u);
v___x_415_ = 2221ULL;
v___x_416_ = lean_level_mk_data(v___x_415_, v___x_414_, v___x_413_, v___x_413_);
return v___x_416_;
}
}
LEAN_EXPORT uint64_t l_Lean_Level_data___override(lean_object* v_x_417_){
_start:
{
switch(lean_obj_tag(v_x_417_))
{
case 0:
{
uint64_t v___x_418_; 
v___x_418_ = lean_uint64_once(&l_Lean_Level_data___override___closed__0, &l_Lean_Level_data___override___closed__0_once, _init_l_Lean_Level_data___override___closed__0);
return v___x_418_;
}
case 2:
{
uint64_t v_data_419_; 
v_data_419_ = lean_ctor_get_uint64(v_x_417_, sizeof(void*)*2);
return v_data_419_;
}
case 3:
{
uint64_t v_data_420_; 
v_data_420_ = lean_ctor_get_uint64(v_x_417_, sizeof(void*)*2);
return v_data_420_;
}
default: 
{
uint64_t v_data_421_; 
v_data_421_ = lean_ctor_get_uint64(v_x_417_, sizeof(void*)*1);
return v_data_421_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_data___override___boxed(lean_object* v_x_422_){
_start:
{
uint64_t v_res_423_; lean_object* v_r_424_; 
v_res_423_ = l_Lean_Level_data___override(v_x_422_);
lean_dec(v_x_422_);
v_r_424_ = lean_box_uint64(v_res_423_);
return v_r_424_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_succ___override(lean_object* v_a_425_){
_start:
{
uint64_t v___x_426_; uint64_t v___x_427_; uint64_t v___x_428_; uint64_t v___x_429_; uint32_t v___x_430_; lean_object* v___x_431_; lean_object* v___x_432_; lean_object* v___x_433_; uint8_t v___x_434_; uint8_t v___x_435_; uint64_t v___x_436_; lean_object* v___x_437_; 
v___x_426_ = 2243ULL;
v___x_427_ = l_Lean_Level_data___override(v_a_425_);
v___x_428_ = l_Lean_Level_Data_hash(v___x_427_);
v___x_429_ = lean_uint64_mix_hash(v___x_426_, v___x_428_);
v___x_430_ = l_Lean_Level_Data_depth(v___x_427_);
v___x_431_ = lean_uint32_to_nat(v___x_430_);
v___x_432_ = lean_unsigned_to_nat(1u);
v___x_433_ = lean_nat_add(v___x_431_, v___x_432_);
lean_dec(v___x_431_);
v___x_434_ = l_Lean_Level_Data_hasMVar(v___x_427_);
v___x_435_ = l_Lean_Level_Data_hasParam(v___x_427_);
v___x_436_ = lean_level_mk_data(v___x_429_, v___x_433_, v___x_434_, v___x_435_);
v___x_437_ = lean_alloc_ctor(1, 1, 8);
lean_ctor_set(v___x_437_, 0, v_a_425_);
lean_ctor_set_uint64(v___x_437_, sizeof(void*)*1, v___x_436_);
return v___x_437_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_max___override(lean_object* v_a_438_, lean_object* v_a_439_){
_start:
{
uint64_t v___x_440_; uint64_t v___x_441_; uint64_t v___x_442_; uint64_t v___x_443_; uint64_t v___x_444_; uint64_t v___x_445_; uint64_t v___x_446_; uint8_t v___y_448_; lean_object* v___y_449_; uint8_t v___y_450_; lean_object* v___y_454_; uint8_t v___y_455_; lean_object* v___y_459_; uint32_t v___x_464_; lean_object* v___x_465_; uint32_t v___x_466_; lean_object* v___x_467_; uint8_t v___x_468_; 
v___x_440_ = 2251ULL;
v___x_441_ = l_Lean_Level_data___override(v_a_438_);
v___x_442_ = l_Lean_Level_Data_hash(v___x_441_);
v___x_443_ = l_Lean_Level_data___override(v_a_439_);
v___x_444_ = l_Lean_Level_Data_hash(v___x_443_);
v___x_445_ = lean_uint64_mix_hash(v___x_442_, v___x_444_);
v___x_446_ = lean_uint64_mix_hash(v___x_440_, v___x_445_);
v___x_464_ = l_Lean_Level_Data_depth(v___x_441_);
v___x_465_ = lean_uint32_to_nat(v___x_464_);
v___x_466_ = l_Lean_Level_Data_depth(v___x_443_);
v___x_467_ = lean_uint32_to_nat(v___x_466_);
v___x_468_ = lean_nat_dec_le(v___x_465_, v___x_467_);
if (v___x_468_ == 0)
{
lean_dec(v___x_467_);
v___y_459_ = v___x_465_;
goto v___jp_458_;
}
else
{
lean_dec(v___x_465_);
v___y_459_ = v___x_467_;
goto v___jp_458_;
}
v___jp_447_:
{
uint64_t v___x_451_; lean_object* v___x_452_; 
v___x_451_ = lean_level_mk_data(v___x_446_, v___y_449_, v___y_448_, v___y_450_);
v___x_452_ = lean_alloc_ctor(2, 2, 8);
lean_ctor_set(v___x_452_, 0, v_a_438_);
lean_ctor_set(v___x_452_, 1, v_a_439_);
lean_ctor_set_uint64(v___x_452_, sizeof(void*)*2, v___x_451_);
return v___x_452_;
}
v___jp_453_:
{
uint8_t v___x_456_; 
v___x_456_ = l_Lean_Level_Data_hasParam(v___x_441_);
if (v___x_456_ == 0)
{
uint8_t v___x_457_; 
v___x_457_ = l_Lean_Level_Data_hasParam(v___x_443_);
v___y_448_ = v___y_455_;
v___y_449_ = v___y_454_;
v___y_450_ = v___x_457_;
goto v___jp_447_;
}
else
{
v___y_448_ = v___y_455_;
v___y_449_ = v___y_454_;
v___y_450_ = v___x_456_;
goto v___jp_447_;
}
}
v___jp_458_:
{
lean_object* v___x_460_; lean_object* v___x_461_; uint8_t v___x_462_; 
v___x_460_ = lean_unsigned_to_nat(1u);
v___x_461_ = lean_nat_add(v___y_459_, v___x_460_);
lean_dec(v___y_459_);
v___x_462_ = l_Lean_Level_Data_hasMVar(v___x_441_);
if (v___x_462_ == 0)
{
uint8_t v___x_463_; 
v___x_463_ = l_Lean_Level_Data_hasMVar(v___x_443_);
v___y_454_ = v___x_461_;
v___y_455_ = v___x_463_;
goto v___jp_453_;
}
else
{
v___y_454_ = v___x_461_;
v___y_455_ = v___x_462_;
goto v___jp_453_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_imax___override(lean_object* v_a_469_, lean_object* v_a_470_){
_start:
{
uint64_t v___x_471_; uint64_t v___x_472_; uint64_t v___x_473_; uint64_t v___x_474_; uint64_t v___x_475_; uint64_t v___x_476_; uint64_t v___x_477_; lean_object* v___y_479_; uint8_t v___y_480_; uint8_t v___y_481_; lean_object* v___y_485_; uint8_t v___y_486_; lean_object* v___y_490_; uint32_t v___x_495_; lean_object* v___x_496_; uint32_t v___x_497_; lean_object* v___x_498_; uint8_t v___x_499_; 
v___x_471_ = 2267ULL;
v___x_472_ = l_Lean_Level_data___override(v_a_469_);
v___x_473_ = l_Lean_Level_Data_hash(v___x_472_);
v___x_474_ = l_Lean_Level_data___override(v_a_470_);
v___x_475_ = l_Lean_Level_Data_hash(v___x_474_);
v___x_476_ = lean_uint64_mix_hash(v___x_473_, v___x_475_);
v___x_477_ = lean_uint64_mix_hash(v___x_471_, v___x_476_);
v___x_495_ = l_Lean_Level_Data_depth(v___x_472_);
v___x_496_ = lean_uint32_to_nat(v___x_495_);
v___x_497_ = l_Lean_Level_Data_depth(v___x_474_);
v___x_498_ = lean_uint32_to_nat(v___x_497_);
v___x_499_ = lean_nat_dec_le(v___x_496_, v___x_498_);
if (v___x_499_ == 0)
{
lean_dec(v___x_498_);
v___y_490_ = v___x_496_;
goto v___jp_489_;
}
else
{
lean_dec(v___x_496_);
v___y_490_ = v___x_498_;
goto v___jp_489_;
}
v___jp_478_:
{
uint64_t v___x_482_; lean_object* v___x_483_; 
v___x_482_ = lean_level_mk_data(v___x_477_, v___y_479_, v___y_480_, v___y_481_);
v___x_483_ = lean_alloc_ctor(3, 2, 8);
lean_ctor_set(v___x_483_, 0, v_a_469_);
lean_ctor_set(v___x_483_, 1, v_a_470_);
lean_ctor_set_uint64(v___x_483_, sizeof(void*)*2, v___x_482_);
return v___x_483_;
}
v___jp_484_:
{
uint8_t v___x_487_; 
v___x_487_ = l_Lean_Level_Data_hasParam(v___x_472_);
if (v___x_487_ == 0)
{
uint8_t v___x_488_; 
v___x_488_ = l_Lean_Level_Data_hasParam(v___x_474_);
v___y_479_ = v___y_485_;
v___y_480_ = v___y_486_;
v___y_481_ = v___x_488_;
goto v___jp_478_;
}
else
{
v___y_479_ = v___y_485_;
v___y_480_ = v___y_486_;
v___y_481_ = v___x_487_;
goto v___jp_478_;
}
}
v___jp_489_:
{
lean_object* v___x_491_; lean_object* v___x_492_; uint8_t v___x_493_; 
v___x_491_ = lean_unsigned_to_nat(1u);
v___x_492_ = lean_nat_add(v___y_490_, v___x_491_);
lean_dec(v___y_490_);
v___x_493_ = l_Lean_Level_Data_hasMVar(v___x_472_);
if (v___x_493_ == 0)
{
uint8_t v___x_494_; 
v___x_494_ = l_Lean_Level_Data_hasMVar(v___x_474_);
v___y_485_ = v___x_492_;
v___y_486_ = v___x_494_;
goto v___jp_484_;
}
else
{
v___y_485_ = v___x_492_;
v___y_486_ = v___x_493_;
goto v___jp_484_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_param___override(lean_object* v_a_500_){
_start:
{
uint64_t v___x_501_; uint64_t v___y_503_; 
v___x_501_ = 2239ULL;
if (lean_obj_tag(v_a_500_) == 0)
{
uint64_t v___x_510_; 
v___x_510_ = 1723ULL;
v___y_503_ = v___x_510_;
goto v___jp_502_;
}
else
{
uint64_t v_hash_511_; 
v_hash_511_ = lean_ctor_get_uint64(v_a_500_, sizeof(void*)*2);
v___y_503_ = v_hash_511_;
goto v___jp_502_;
}
v___jp_502_:
{
uint64_t v___x_504_; lean_object* v___x_505_; uint8_t v___x_506_; uint8_t v___x_507_; uint64_t v___x_508_; lean_object* v___x_509_; 
v___x_504_ = lean_uint64_mix_hash(v___x_501_, v___y_503_);
v___x_505_ = lean_unsigned_to_nat(0u);
v___x_506_ = 0;
v___x_507_ = 1;
v___x_508_ = lean_level_mk_data(v___x_504_, v___x_505_, v___x_506_, v___x_507_);
v___x_509_ = lean_alloc_ctor(4, 1, 8);
lean_ctor_set(v___x_509_, 0, v_a_500_);
lean_ctor_set_uint64(v___x_509_, sizeof(void*)*1, v___x_508_);
return v___x_509_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_mvar___override(lean_object* v_a_512_){
_start:
{
uint64_t v___x_513_; uint64_t v___x_514_; uint64_t v___x_515_; lean_object* v___x_516_; uint8_t v___x_517_; uint8_t v___x_518_; uint64_t v___x_519_; lean_object* v___x_520_; 
v___x_513_ = 2237ULL;
v___x_514_ = l_Lean_instHashableLevelMVarId_hash(v_a_512_);
v___x_515_ = lean_uint64_mix_hash(v___x_513_, v___x_514_);
v___x_516_ = lean_unsigned_to_nat(0u);
v___x_517_ = 1;
v___x_518_ = 0;
v___x_519_ = lean_level_mk_data(v___x_515_, v___x_516_, v___x_517_, v___x_518_);
v___x_520_ = lean_alloc_ctor(5, 1, 8);
lean_ctor_set(v___x_520_, 0, v_a_512_);
lean_ctor_set_uint64(v___x_520_, sizeof(void*)*1, v___x_519_);
return v___x_520_;
}
}
static lean_object* _init_l_Lean_instInhabitedLevel_default(void){
_start:
{
lean_object* v___x_521_; 
v___x_521_ = lean_box(0);
return v___x_521_;
}
}
static lean_object* _init_l_Lean_instInhabitedLevel(void){
_start:
{
lean_object* v___x_522_; 
v___x_522_ = lean_box(0);
return v___x_522_;
}
}
static lean_object* _init_l_Lean_instReprLevel_repr___closed__2(void){
_start:
{
lean_object* v___x_526_; lean_object* v___x_527_; 
v___x_526_ = lean_unsigned_to_nat(2u);
v___x_527_ = lean_nat_to_int(v___x_526_);
return v___x_527_;
}
}
static lean_object* _init_l_Lean_instReprLevel_repr___closed__3(void){
_start:
{
lean_object* v___x_528_; lean_object* v___x_529_; 
v___x_528_ = lean_unsigned_to_nat(1u);
v___x_529_ = lean_nat_to_int(v___x_528_);
return v___x_529_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprLevel_repr(lean_object* v_x_560_, lean_object* v_prec_561_){
_start:
{
lean_object* v___y_563_; 
switch(lean_obj_tag(v_x_560_))
{
case 0:
{
lean_object* v___x_569_; uint8_t v___x_570_; 
v___x_569_ = lean_unsigned_to_nat(1024u);
v___x_570_ = lean_nat_dec_le(v___x_569_, v_prec_561_);
if (v___x_570_ == 0)
{
lean_object* v___x_571_; 
v___x_571_ = lean_obj_once(&l_Lean_instReprLevel_repr___closed__2, &l_Lean_instReprLevel_repr___closed__2_once, _init_l_Lean_instReprLevel_repr___closed__2);
v___y_563_ = v___x_571_;
goto v___jp_562_;
}
else
{
lean_object* v___x_572_; 
v___x_572_ = lean_obj_once(&l_Lean_instReprLevel_repr___closed__3, &l_Lean_instReprLevel_repr___closed__3_once, _init_l_Lean_instReprLevel_repr___closed__3);
v___y_563_ = v___x_572_;
goto v___jp_562_;
}
}
case 1:
{
lean_object* v_a_573_; lean_object* v___x_574_; lean_object* v___y_576_; uint8_t v___x_584_; 
v_a_573_ = lean_ctor_get(v_x_560_, 0);
lean_inc(v_a_573_);
lean_dec_ref_known(v_x_560_, 1);
v___x_574_ = lean_unsigned_to_nat(1024u);
v___x_584_ = lean_nat_dec_le(v___x_574_, v_prec_561_);
if (v___x_584_ == 0)
{
lean_object* v___x_585_; 
v___x_585_ = lean_obj_once(&l_Lean_instReprLevel_repr___closed__2, &l_Lean_instReprLevel_repr___closed__2_once, _init_l_Lean_instReprLevel_repr___closed__2);
v___y_576_ = v___x_585_;
goto v___jp_575_;
}
else
{
lean_object* v___x_586_; 
v___x_586_ = lean_obj_once(&l_Lean_instReprLevel_repr___closed__3, &l_Lean_instReprLevel_repr___closed__3_once, _init_l_Lean_instReprLevel_repr___closed__3);
v___y_576_ = v___x_586_;
goto v___jp_575_;
}
v___jp_575_:
{
lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___x_580_; uint8_t v___x_581_; lean_object* v___x_582_; lean_object* v___x_583_; 
v___x_577_ = ((lean_object*)(l_Lean_instReprLevel_repr___closed__6));
v___x_578_ = l_Lean_instReprLevel_repr(v_a_573_, v___x_574_);
v___x_579_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_579_, 0, v___x_577_);
lean_ctor_set(v___x_579_, 1, v___x_578_);
lean_inc(v___y_576_);
v___x_580_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_580_, 0, v___y_576_);
lean_ctor_set(v___x_580_, 1, v___x_579_);
v___x_581_ = 0;
v___x_582_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_582_, 0, v___x_580_);
lean_ctor_set_uint8(v___x_582_, sizeof(void*)*1, v___x_581_);
v___x_583_ = l_Repr_addAppParen(v___x_582_, v_prec_561_);
return v___x_583_;
}
}
case 2:
{
lean_object* v_a_587_; lean_object* v_a_588_; lean_object* v___x_589_; lean_object* v___y_591_; uint8_t v___x_603_; 
v_a_587_ = lean_ctor_get(v_x_560_, 0);
lean_inc(v_a_587_);
v_a_588_ = lean_ctor_get(v_x_560_, 1);
lean_inc(v_a_588_);
lean_dec_ref_known(v_x_560_, 2);
v___x_589_ = lean_unsigned_to_nat(1024u);
v___x_603_ = lean_nat_dec_le(v___x_589_, v_prec_561_);
if (v___x_603_ == 0)
{
lean_object* v___x_604_; 
v___x_604_ = lean_obj_once(&l_Lean_instReprLevel_repr___closed__2, &l_Lean_instReprLevel_repr___closed__2_once, _init_l_Lean_instReprLevel_repr___closed__2);
v___y_591_ = v___x_604_;
goto v___jp_590_;
}
else
{
lean_object* v___x_605_; 
v___x_605_ = lean_obj_once(&l_Lean_instReprLevel_repr___closed__3, &l_Lean_instReprLevel_repr___closed__3_once, _init_l_Lean_instReprLevel_repr___closed__3);
v___y_591_ = v___x_605_;
goto v___jp_590_;
}
v___jp_590_:
{
lean_object* v___x_592_; lean_object* v___x_593_; lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; lean_object* v___x_598_; lean_object* v___x_599_; uint8_t v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; 
v___x_592_ = lean_box(1);
v___x_593_ = ((lean_object*)(l_Lean_instReprLevel_repr___closed__9));
v___x_594_ = l_Lean_instReprLevel_repr(v_a_587_, v___x_589_);
v___x_595_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_595_, 0, v___x_593_);
lean_ctor_set(v___x_595_, 1, v___x_594_);
v___x_596_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_596_, 0, v___x_595_);
lean_ctor_set(v___x_596_, 1, v___x_592_);
v___x_597_ = l_Lean_instReprLevel_repr(v_a_588_, v___x_589_);
v___x_598_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_598_, 0, v___x_596_);
lean_ctor_set(v___x_598_, 1, v___x_597_);
lean_inc(v___y_591_);
v___x_599_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_599_, 0, v___y_591_);
lean_ctor_set(v___x_599_, 1, v___x_598_);
v___x_600_ = 0;
v___x_601_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_601_, 0, v___x_599_);
lean_ctor_set_uint8(v___x_601_, sizeof(void*)*1, v___x_600_);
v___x_602_ = l_Repr_addAppParen(v___x_601_, v_prec_561_);
return v___x_602_;
}
}
case 3:
{
lean_object* v_a_606_; lean_object* v_a_607_; lean_object* v___x_608_; lean_object* v___y_610_; uint8_t v___x_622_; 
v_a_606_ = lean_ctor_get(v_x_560_, 0);
lean_inc(v_a_606_);
v_a_607_ = lean_ctor_get(v_x_560_, 1);
lean_inc(v_a_607_);
lean_dec_ref_known(v_x_560_, 2);
v___x_608_ = lean_unsigned_to_nat(1024u);
v___x_622_ = lean_nat_dec_le(v___x_608_, v_prec_561_);
if (v___x_622_ == 0)
{
lean_object* v___x_623_; 
v___x_623_ = lean_obj_once(&l_Lean_instReprLevel_repr___closed__2, &l_Lean_instReprLevel_repr___closed__2_once, _init_l_Lean_instReprLevel_repr___closed__2);
v___y_610_ = v___x_623_;
goto v___jp_609_;
}
else
{
lean_object* v___x_624_; 
v___x_624_ = lean_obj_once(&l_Lean_instReprLevel_repr___closed__3, &l_Lean_instReprLevel_repr___closed__3_once, _init_l_Lean_instReprLevel_repr___closed__3);
v___y_610_ = v___x_624_;
goto v___jp_609_;
}
v___jp_609_:
{
lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; uint8_t v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; 
v___x_611_ = lean_box(1);
v___x_612_ = ((lean_object*)(l_Lean_instReprLevel_repr___closed__12));
v___x_613_ = l_Lean_instReprLevel_repr(v_a_606_, v___x_608_);
v___x_614_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_614_, 0, v___x_612_);
lean_ctor_set(v___x_614_, 1, v___x_613_);
v___x_615_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_615_, 0, v___x_614_);
lean_ctor_set(v___x_615_, 1, v___x_611_);
v___x_616_ = l_Lean_instReprLevel_repr(v_a_607_, v___x_608_);
v___x_617_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_617_, 0, v___x_615_);
lean_ctor_set(v___x_617_, 1, v___x_616_);
lean_inc(v___y_610_);
v___x_618_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_618_, 0, v___y_610_);
lean_ctor_set(v___x_618_, 1, v___x_617_);
v___x_619_ = 0;
v___x_620_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_620_, 0, v___x_618_);
lean_ctor_set_uint8(v___x_620_, sizeof(void*)*1, v___x_619_);
v___x_621_ = l_Repr_addAppParen(v___x_620_, v_prec_561_);
return v___x_621_;
}
}
case 4:
{
lean_object* v_a_625_; lean_object* v___y_627_; lean_object* v___x_636_; uint8_t v___x_637_; 
v_a_625_ = lean_ctor_get(v_x_560_, 0);
lean_inc(v_a_625_);
lean_dec_ref_known(v_x_560_, 1);
v___x_636_ = lean_unsigned_to_nat(1024u);
v___x_637_ = lean_nat_dec_le(v___x_636_, v_prec_561_);
if (v___x_637_ == 0)
{
lean_object* v___x_638_; 
v___x_638_ = lean_obj_once(&l_Lean_instReprLevel_repr___closed__2, &l_Lean_instReprLevel_repr___closed__2_once, _init_l_Lean_instReprLevel_repr___closed__2);
v___y_627_ = v___x_638_;
goto v___jp_626_;
}
else
{
lean_object* v___x_639_; 
v___x_639_ = lean_obj_once(&l_Lean_instReprLevel_repr___closed__3, &l_Lean_instReprLevel_repr___closed__3_once, _init_l_Lean_instReprLevel_repr___closed__3);
v___y_627_ = v___x_639_;
goto v___jp_626_;
}
v___jp_626_:
{
lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; uint8_t v___x_633_; lean_object* v___x_634_; lean_object* v___x_635_; 
v___x_628_ = ((lean_object*)(l_Lean_instReprLevel_repr___closed__15));
v___x_629_ = lean_unsigned_to_nat(1024u);
v___x_630_ = l_Lean_Name_reprPrec(v_a_625_, v___x_629_);
v___x_631_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_631_, 0, v___x_628_);
lean_ctor_set(v___x_631_, 1, v___x_630_);
lean_inc(v___y_627_);
v___x_632_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_632_, 0, v___y_627_);
lean_ctor_set(v___x_632_, 1, v___x_631_);
v___x_633_ = 0;
v___x_634_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_634_, 0, v___x_632_);
lean_ctor_set_uint8(v___x_634_, sizeof(void*)*1, v___x_633_);
v___x_635_ = l_Repr_addAppParen(v___x_634_, v_prec_561_);
return v___x_635_;
}
}
default: 
{
lean_object* v_a_640_; lean_object* v___y_642_; lean_object* v___x_651_; uint8_t v___x_652_; 
v_a_640_ = lean_ctor_get(v_x_560_, 0);
lean_inc(v_a_640_);
lean_dec_ref_known(v_x_560_, 1);
v___x_651_ = lean_unsigned_to_nat(1024u);
v___x_652_ = lean_nat_dec_le(v___x_651_, v_prec_561_);
if (v___x_652_ == 0)
{
lean_object* v___x_653_; 
v___x_653_ = lean_obj_once(&l_Lean_instReprLevel_repr___closed__2, &l_Lean_instReprLevel_repr___closed__2_once, _init_l_Lean_instReprLevel_repr___closed__2);
v___y_642_ = v___x_653_;
goto v___jp_641_;
}
else
{
lean_object* v___x_654_; 
v___x_654_ = lean_obj_once(&l_Lean_instReprLevel_repr___closed__3, &l_Lean_instReprLevel_repr___closed__3_once, _init_l_Lean_instReprLevel_repr___closed__3);
v___y_642_ = v___x_654_;
goto v___jp_641_;
}
v___jp_641_:
{
lean_object* v___x_643_; lean_object* v___x_644_; lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_647_; uint8_t v___x_648_; lean_object* v___x_649_; lean_object* v___x_650_; 
v___x_643_ = ((lean_object*)(l_Lean_instReprLevel_repr___closed__18));
v___x_644_ = lean_unsigned_to_nat(1024u);
v___x_645_ = l_Lean_Name_reprPrec(v_a_640_, v___x_644_);
v___x_646_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_646_, 0, v___x_643_);
lean_ctor_set(v___x_646_, 1, v___x_645_);
lean_inc(v___y_642_);
v___x_647_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_647_, 0, v___y_642_);
lean_ctor_set(v___x_647_, 1, v___x_646_);
v___x_648_ = 0;
v___x_649_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_649_, 0, v___x_647_);
lean_ctor_set_uint8(v___x_649_, sizeof(void*)*1, v___x_648_);
v___x_650_ = l_Repr_addAppParen(v___x_649_, v_prec_561_);
return v___x_650_;
}
}
}
v___jp_562_:
{
lean_object* v___x_564_; lean_object* v___x_565_; uint8_t v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; 
v___x_564_ = ((lean_object*)(l_Lean_instReprLevel_repr___closed__1));
lean_inc(v___y_563_);
v___x_565_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_565_, 0, v___y_563_);
lean_ctor_set(v___x_565_, 1, v___x_564_);
v___x_566_ = 0;
v___x_567_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_567_, 0, v___x_565_);
lean_ctor_set_uint8(v___x_567_, sizeof(void*)*1, v___x_566_);
v___x_568_ = l_Repr_addAppParen(v___x_567_, v_prec_561_);
return v___x_568_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instReprLevel_repr___boxed(lean_object* v_x_655_, lean_object* v_prec_656_){
_start:
{
lean_object* v_res_657_; 
v_res_657_ = l_Lean_instReprLevel_repr(v_x_655_, v_prec_656_);
lean_dec(v_prec_656_);
return v_res_657_;
}
}
LEAN_EXPORT uint64_t l_Lean_Level_hash(lean_object* v_u_660_){
_start:
{
uint64_t v___x_661_; uint64_t v___x_662_; 
v___x_661_ = l_Lean_Level_data___override(v_u_660_);
v___x_662_ = l_Lean_Level_Data_hash(v___x_661_);
return v___x_662_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_hash___boxed(lean_object* v_u_663_){
_start:
{
uint64_t v_res_664_; lean_object* v_r_665_; 
v_res_664_ = l_Lean_Level_hash(v_u_663_);
lean_dec(v_u_663_);
v_r_665_ = lean_box_uint64(v_res_664_);
return v_r_665_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_depth(lean_object* v_u_668_){
_start:
{
uint64_t v___x_669_; uint32_t v___x_670_; lean_object* v___x_671_; 
v___x_669_ = l_Lean_Level_data___override(v_u_668_);
v___x_670_ = l_Lean_Level_Data_depth(v___x_669_);
v___x_671_ = lean_uint32_to_nat(v___x_670_);
return v___x_671_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_depth___boxed(lean_object* v_u_672_){
_start:
{
lean_object* v_res_673_; 
v_res_673_ = l_Lean_Level_depth(v_u_672_);
lean_dec(v_u_672_);
return v_res_673_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_hasMVar(lean_object* v_u_674_){
_start:
{
uint64_t v___x_675_; uint8_t v___x_676_; 
v___x_675_ = l_Lean_Level_data___override(v_u_674_);
v___x_676_ = l_Lean_Level_Data_hasMVar(v___x_675_);
return v___x_676_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_hasMVar___boxed(lean_object* v_u_677_){
_start:
{
uint8_t v_res_678_; lean_object* v_r_679_; 
v_res_678_ = l_Lean_Level_hasMVar(v_u_677_);
lean_dec(v_u_677_);
v_r_679_ = lean_box(v_res_678_);
return v_r_679_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_hasParam(lean_object* v_u_680_){
_start:
{
uint64_t v___x_681_; uint8_t v___x_682_; 
v___x_681_ = l_Lean_Level_data___override(v_u_680_);
v___x_682_ = l_Lean_Level_Data_hasParam(v___x_681_);
return v___x_682_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_hasParam___boxed(lean_object* v_u_683_){
_start:
{
uint8_t v_res_684_; lean_object* v_r_685_; 
v_res_684_ = l_Lean_Level_hasParam(v_u_683_);
lean_dec(v_u_683_);
v_r_685_ = lean_box(v_res_684_);
return v_r_685_;
}
}
LEAN_EXPORT uint32_t lean_level_hash(lean_object* v_u_686_){
_start:
{
uint64_t v___x_687_; uint32_t v___x_688_; 
v___x_687_ = l_Lean_Level_hash(v_u_686_);
lean_dec(v_u_686_);
v___x_688_ = lean_uint64_to_uint32(v___x_687_);
return v___x_688_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_hashEx___boxed(lean_object* v_u_689_){
_start:
{
uint32_t v_res_690_; lean_object* v_r_691_; 
v_res_690_ = lean_level_hash(v_u_689_);
v_r_691_ = lean_box_uint32(v_res_690_);
return v_r_691_;
}
}
LEAN_EXPORT uint8_t lean_level_has_mvar(lean_object* v_u_692_){
_start:
{
uint8_t v___x_693_; 
v___x_693_ = l_Lean_Level_hasMVar(v_u_692_);
lean_dec(v_u_692_);
return v___x_693_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_hasMVarEx___boxed(lean_object* v_u_694_){
_start:
{
uint8_t v_res_695_; lean_object* v_r_696_; 
v_res_695_ = lean_level_has_mvar(v_u_694_);
v_r_696_ = lean_box(v_res_695_);
return v_r_696_;
}
}
LEAN_EXPORT uint8_t lean_level_has_param(lean_object* v_u_697_){
_start:
{
uint8_t v___x_698_; 
v___x_698_ = l_Lean_Level_hasParam(v_u_697_);
lean_dec(v_u_697_);
return v___x_698_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_hasParamEx___boxed(lean_object* v_u_699_){
_start:
{
uint8_t v_res_700_; lean_object* v_r_701_; 
v_res_700_ = lean_level_has_param(v_u_699_);
v_r_701_ = lean_box(v_res_700_);
return v_r_701_;
}
}
LEAN_EXPORT uint32_t lean_level_depth(lean_object* v_u_702_){
_start:
{
uint64_t v___x_703_; uint32_t v___x_704_; 
v___x_703_ = l_Lean_Level_data___override(v_u_702_);
lean_dec(v_u_702_);
v___x_704_ = l_Lean_Level_Data_depth(v___x_703_);
return v___x_704_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_depthEx___boxed(lean_object* v_u_705_){
_start:
{
uint32_t v_res_706_; lean_object* v_r_707_; 
v_res_706_ = lean_level_depth(v_u_705_);
v_r_707_ = lean_box_uint32(v_res_706_);
return v_r_707_;
}
}
static lean_object* _init_l_Lean_levelZero(void){
_start:
{
lean_object* v___x_708_; 
v___x_708_ = lean_box(0);
return v___x_708_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLevelMVar(lean_object* v_mvarId_709_){
_start:
{
lean_object* v___x_710_; 
v___x_710_ = l_Lean_Level_mvar___override(v_mvarId_709_);
return v___x_710_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLevelParam(lean_object* v_name_711_){
_start:
{
lean_object* v___x_712_; 
v___x_712_ = l_Lean_Level_param___override(v_name_711_);
return v___x_712_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLevelSucc(lean_object* v_u_713_){
_start:
{
lean_object* v___x_714_; 
v___x_714_ = l_Lean_Level_succ___override(v_u_713_);
return v___x_714_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLevelMax(lean_object* v_u_715_, lean_object* v_v_716_){
_start:
{
lean_object* v___x_717_; 
v___x_717_ = l_Lean_Level_max___override(v_u_715_, v_v_716_);
return v___x_717_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLevelIMax(lean_object* v_u_718_, lean_object* v_v_719_){
_start:
{
lean_object* v___x_720_; 
v___x_720_ = l_Lean_Level_imax___override(v_u_718_, v_v_719_);
return v___x_720_;
}
}
static lean_object* _init_l_Lean_Level_one___closed__0(void){
_start:
{
lean_object* v___x_721_; lean_object* v___x_722_; 
v___x_721_ = lean_box(0);
v___x_722_ = l_Lean_Level_succ___override(v___x_721_);
return v___x_722_;
}
}
static lean_object* _init_l_Lean_Level_one(void){
_start:
{
lean_object* v___x_723_; 
v___x_723_ = lean_obj_once(&l_Lean_Level_one___closed__0, &l_Lean_Level_one___closed__0_once, _init_l_Lean_Level_one___closed__0);
return v___x_723_;
}
}
static lean_object* _init_l_Lean_levelOne(void){
_start:
{
lean_object* v___x_724_; 
v___x_724_ = lean_obj_once(&l_Lean_Level_one___closed__0, &l_Lean_Level_one___closed__0_once, _init_l_Lean_Level_one___closed__0);
return v___x_724_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLevelZeroEx___redArg(){
_start:
{
lean_object* v___x_726_; 
v___x_726_ = lean_box(0);
return v___x_726_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLevelZeroEx___redArg___boxed(lean_object* v___dummy_727_){
_start:
{
lean_object* v_res_728_; 
v_res_728_ = l_Lean_mkLevelZeroEx___redArg();
return v_res_728_;
}
}
LEAN_EXPORT lean_object* lean_level_mk_zero(lean_object* v_x_729_){
_start:
{
lean_object* v___x_730_; 
v___x_730_ = lean_box(0);
return v___x_730_;
}
}
LEAN_EXPORT lean_object* lean_level_mk_succ(lean_object* v_u_731_){
_start:
{
lean_object* v___x_732_; 
v___x_732_ = l_Lean_Level_succ___override(v_u_731_);
return v___x_732_;
}
}
LEAN_EXPORT lean_object* lean_level_mk_param(lean_object* v_name_733_){
_start:
{
lean_object* v___x_734_; 
v___x_734_ = l_Lean_Level_param___override(v_name_733_);
return v___x_734_;
}
}
LEAN_EXPORT lean_object* lean_level_mk_max(lean_object* v_u_735_, lean_object* v_v_736_){
_start:
{
lean_object* v___x_737_; 
v___x_737_ = l_Lean_Level_max___override(v_u_735_, v_v_736_);
return v___x_737_;
}
}
LEAN_EXPORT lean_object* lean_level_mk_imax(lean_object* v_u_738_, lean_object* v_v_739_){
_start:
{
lean_object* v___x_740_; 
v___x_740_ = l_Lean_Level_imax___override(v_u_738_, v_v_739_);
return v___x_740_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_isZero(lean_object* v_x_741_){
_start:
{
if (lean_obj_tag(v_x_741_) == 0)
{
uint8_t v___x_742_; 
v___x_742_ = 1;
return v___x_742_;
}
else
{
uint8_t v___x_743_; 
v___x_743_ = 0;
return v___x_743_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_isZero___boxed(lean_object* v_x_744_){
_start:
{
uint8_t v_res_745_; lean_object* v_r_746_; 
v_res_745_ = l_Lean_Level_isZero(v_x_744_);
lean_dec(v_x_744_);
v_r_746_ = lean_box(v_res_745_);
return v_r_746_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_isSucc(lean_object* v_x_747_){
_start:
{
if (lean_obj_tag(v_x_747_) == 1)
{
uint8_t v___x_748_; 
v___x_748_ = 1;
return v___x_748_;
}
else
{
uint8_t v___x_749_; 
v___x_749_ = 0;
return v___x_749_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_isSucc___boxed(lean_object* v_x_750_){
_start:
{
uint8_t v_res_751_; lean_object* v_r_752_; 
v_res_751_ = l_Lean_Level_isSucc(v_x_750_);
lean_dec(v_x_750_);
v_r_752_ = lean_box(v_res_751_);
return v_r_752_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_isMax(lean_object* v_x_753_){
_start:
{
if (lean_obj_tag(v_x_753_) == 2)
{
uint8_t v___x_754_; 
v___x_754_ = 1;
return v___x_754_;
}
else
{
uint8_t v___x_755_; 
v___x_755_ = 0;
return v___x_755_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_isMax___boxed(lean_object* v_x_756_){
_start:
{
uint8_t v_res_757_; lean_object* v_r_758_; 
v_res_757_ = l_Lean_Level_isMax(v_x_756_);
lean_dec(v_x_756_);
v_r_758_ = lean_box(v_res_757_);
return v_r_758_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_isIMax(lean_object* v_x_759_){
_start:
{
if (lean_obj_tag(v_x_759_) == 3)
{
uint8_t v___x_760_; 
v___x_760_ = 1;
return v___x_760_;
}
else
{
uint8_t v___x_761_; 
v___x_761_ = 0;
return v___x_761_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_isIMax___boxed(lean_object* v_x_762_){
_start:
{
uint8_t v_res_763_; lean_object* v_r_764_; 
v_res_763_ = l_Lean_Level_isIMax(v_x_762_);
lean_dec(v_x_762_);
v_r_764_ = lean_box(v_res_763_);
return v_r_764_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_isMaxIMax(lean_object* v_x_765_){
_start:
{
switch(lean_obj_tag(v_x_765_))
{
case 2:
{
uint8_t v___x_766_; 
v___x_766_ = 1;
return v___x_766_;
}
case 3:
{
uint8_t v___x_767_; 
v___x_767_ = 1;
return v___x_767_;
}
default: 
{
uint8_t v___x_768_; 
v___x_768_ = 0;
return v___x_768_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_isMaxIMax___boxed(lean_object* v_x_769_){
_start:
{
uint8_t v_res_770_; lean_object* v_r_771_; 
v_res_770_ = l_Lean_Level_isMaxIMax(v_x_769_);
lean_dec(v_x_769_);
v_r_771_ = lean_box(v_res_770_);
return v_r_771_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_isParam(lean_object* v_x_772_){
_start:
{
if (lean_obj_tag(v_x_772_) == 4)
{
uint8_t v___x_773_; 
v___x_773_ = 1;
return v___x_773_;
}
else
{
uint8_t v___x_774_; 
v___x_774_ = 0;
return v___x_774_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_isParam___boxed(lean_object* v_x_775_){
_start:
{
uint8_t v_res_776_; lean_object* v_r_777_; 
v_res_776_ = l_Lean_Level_isParam(v_x_775_);
lean_dec(v_x_775_);
v_r_777_ = lean_box(v_res_776_);
return v_r_777_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_isMVar(lean_object* v_x_778_){
_start:
{
if (lean_obj_tag(v_x_778_) == 5)
{
uint8_t v___x_779_; 
v___x_779_ = 1;
return v___x_779_;
}
else
{
uint8_t v___x_780_; 
v___x_780_ = 0;
return v___x_780_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_isMVar___boxed(lean_object* v_x_781_){
_start:
{
uint8_t v_res_782_; lean_object* v_r_783_; 
v_res_782_ = l_Lean_Level_isMVar(v_x_781_);
lean_dec(v_x_781_);
v_r_783_ = lean_box(v_res_782_);
return v_r_783_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Level_mvarId_x21_spec__0(lean_object* v_msg_784_){
_start:
{
lean_object* v___x_785_; lean_object* v___x_786_; 
v___x_785_ = lean_box(0);
v___x_786_ = lean_panic_fn_borrowed(v___x_785_, v_msg_784_);
return v___x_786_;
}
}
static lean_object* _init_l_Lean_Level_mvarId_x21___closed__3(void){
_start:
{
lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; 
v___x_790_ = ((lean_object*)(l_Lean_Level_mvarId_x21___closed__2));
v___x_791_ = lean_unsigned_to_nat(19u);
v___x_792_ = lean_unsigned_to_nat(195u);
v___x_793_ = ((lean_object*)(l_Lean_Level_mvarId_x21___closed__1));
v___x_794_ = ((lean_object*)(l_Lean_Level_mvarId_x21___closed__0));
v___x_795_ = l_mkPanicMessageWithDecl(v___x_794_, v___x_793_, v___x_792_, v___x_791_, v___x_790_);
return v___x_795_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_mvarId_x21(lean_object* v_x_796_){
_start:
{
if (lean_obj_tag(v_x_796_) == 5)
{
lean_object* v_a_797_; 
v_a_797_ = lean_ctor_get(v_x_796_, 0);
lean_inc(v_a_797_);
return v_a_797_;
}
else
{
lean_object* v___x_798_; lean_object* v___x_799_; 
v___x_798_ = lean_obj_once(&l_Lean_Level_mvarId_x21___closed__3, &l_Lean_Level_mvarId_x21___closed__3_once, _init_l_Lean_Level_mvarId_x21___closed__3);
v___x_799_ = l_panic___at___00Lean_Level_mvarId_x21_spec__0(v___x_798_);
return v___x_799_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_mvarId_x21___boxed(lean_object* v_x_800_){
_start:
{
lean_object* v_res_801_; 
v_res_801_ = l_Lean_Level_mvarId_x21(v_x_800_);
lean_dec(v_x_800_);
return v_res_801_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_isNeverZero(lean_object* v_x_802_){
_start:
{
switch(lean_obj_tag(v_x_802_))
{
case 1:
{
uint8_t v___x_803_; 
v___x_803_ = 1;
return v___x_803_;
}
case 2:
{
lean_object* v_a_804_; lean_object* v_a_805_; uint8_t v___x_806_; 
v_a_804_ = lean_ctor_get(v_x_802_, 0);
v_a_805_ = lean_ctor_get(v_x_802_, 1);
v___x_806_ = l_Lean_Level_isNeverZero(v_a_804_);
if (v___x_806_ == 0)
{
v_x_802_ = v_a_805_;
goto _start;
}
else
{
return v___x_806_;
}
}
case 3:
{
lean_object* v_a_808_; 
v_a_808_ = lean_ctor_get(v_x_802_, 1);
v_x_802_ = v_a_808_;
goto _start;
}
default: 
{
uint8_t v___x_810_; 
v___x_810_ = 0;
return v___x_810_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_isNeverZero___boxed(lean_object* v_x_811_){
_start:
{
uint8_t v_res_812_; lean_object* v_r_813_; 
v_res_812_ = l_Lean_Level_isNeverZero(v_x_811_);
lean_dec(v_x_811_);
v_r_813_ = lean_box(v_res_812_);
return v_r_813_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_isAlwaysZero(lean_object* v_x_814_){
_start:
{
switch(lean_obj_tag(v_x_814_))
{
case 0:
{
uint8_t v___x_815_; 
v___x_815_ = 1;
return v___x_815_;
}
case 2:
{
lean_object* v_a_816_; lean_object* v_a_817_; uint8_t v___x_818_; 
v_a_816_ = lean_ctor_get(v_x_814_, 0);
v_a_817_ = lean_ctor_get(v_x_814_, 1);
v___x_818_ = l_Lean_Level_isAlwaysZero(v_a_816_);
if (v___x_818_ == 0)
{
return v___x_818_;
}
else
{
v_x_814_ = v_a_817_;
goto _start;
}
}
case 3:
{
lean_object* v_a_820_; 
v_a_820_ = lean_ctor_get(v_x_814_, 1);
v_x_814_ = v_a_820_;
goto _start;
}
default: 
{
uint8_t v___x_822_; 
v___x_822_ = 0;
return v___x_822_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_isAlwaysZero___boxed(lean_object* v_x_823_){
_start:
{
uint8_t v_res_824_; lean_object* v_r_825_; 
v_res_824_ = l_Lean_Level_isAlwaysZero(v_x_823_);
lean_dec(v_x_823_);
v_r_825_ = lean_box(v_res_824_);
return v_r_825_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_ofNat(lean_object* v_x_826_){
_start:
{
lean_object* v_zero_827_; uint8_t v_isZero_828_; 
v_zero_827_ = lean_unsigned_to_nat(0u);
v_isZero_828_ = lean_nat_dec_eq(v_x_826_, v_zero_827_);
if (v_isZero_828_ == 1)
{
lean_object* v___x_829_; 
v___x_829_ = lean_box(0);
return v___x_829_;
}
else
{
lean_object* v_one_830_; lean_object* v_n_831_; lean_object* v___x_832_; lean_object* v___x_833_; 
v_one_830_ = lean_unsigned_to_nat(1u);
v_n_831_ = lean_nat_sub(v_x_826_, v_one_830_);
v___x_832_ = l_Lean_Level_ofNat(v_n_831_);
lean_dec(v_n_831_);
v___x_833_ = l_Lean_Level_succ___override(v___x_832_);
return v___x_833_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_ofNat___boxed(lean_object* v_x_834_){
_start:
{
lean_object* v_res_835_; 
v_res_835_ = l_Lean_Level_ofNat(v_x_834_);
lean_dec(v_x_834_);
return v_res_835_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_instOfNat(lean_object* v_n_836_){
_start:
{
lean_object* v___x_837_; 
v___x_837_ = l_Lean_Level_ofNat(v_n_836_);
return v___x_837_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_instOfNat___boxed(lean_object* v_n_838_){
_start:
{
lean_object* v_res_839_; 
v_res_839_ = l_Lean_Level_instOfNat(v_n_838_);
lean_dec(v_n_838_);
return v_res_839_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_addOffsetAux(lean_object* v_x_840_, lean_object* v_x_841_){
_start:
{
lean_object* v_zero_842_; uint8_t v_isZero_843_; 
v_zero_842_ = lean_unsigned_to_nat(0u);
v_isZero_843_ = lean_nat_dec_eq(v_x_840_, v_zero_842_);
if (v_isZero_843_ == 1)
{
lean_dec(v_x_840_);
return v_x_841_;
}
else
{
lean_object* v_one_844_; lean_object* v_n_845_; lean_object* v___x_846_; 
v_one_844_ = lean_unsigned_to_nat(1u);
v_n_845_ = lean_nat_sub(v_x_840_, v_one_844_);
lean_dec(v_x_840_);
v___x_846_ = l_Lean_Level_succ___override(v_x_841_);
v_x_840_ = v_n_845_;
v_x_841_ = v___x_846_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_addOffset(lean_object* v_u_848_, lean_object* v_n_849_){
_start:
{
lean_object* v___x_850_; 
v___x_850_ = l_Lean_Level_addOffsetAux(v_n_849_, v_u_848_);
return v___x_850_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_isExplicit(lean_object* v_x_851_){
_start:
{
switch(lean_obj_tag(v_x_851_))
{
case 0:
{
uint8_t v___x_852_; 
v___x_852_ = 1;
return v___x_852_;
}
case 1:
{
lean_object* v_a_853_; uint8_t v___x_854_; 
v_a_853_ = lean_ctor_get(v_x_851_, 0);
v___x_854_ = l_Lean_Level_hasMVar(v_a_853_);
if (v___x_854_ == 0)
{
uint8_t v___x_855_; 
v___x_855_ = l_Lean_Level_hasParam(v_a_853_);
if (v___x_855_ == 0)
{
v_x_851_ = v_a_853_;
goto _start;
}
else
{
return v___x_854_;
}
}
else
{
uint8_t v___x_857_; 
v___x_857_ = 0;
return v___x_857_;
}
}
default: 
{
uint8_t v___x_858_; 
v___x_858_ = 0;
return v___x_858_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_isExplicit___boxed(lean_object* v_x_859_){
_start:
{
uint8_t v_res_860_; lean_object* v_r_861_; 
v_res_860_ = l_Lean_Level_isExplicit(v_x_859_);
lean_dec(v_x_859_);
v_r_861_ = lean_box(v_res_860_);
return v_r_861_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_getOffsetAux(lean_object* v_x_862_, lean_object* v_x_863_){
_start:
{
if (lean_obj_tag(v_x_862_) == 1)
{
lean_object* v_a_864_; lean_object* v___x_865_; lean_object* v___x_866_; 
v_a_864_ = lean_ctor_get(v_x_862_, 0);
v___x_865_ = lean_unsigned_to_nat(1u);
v___x_866_ = lean_nat_add(v_x_863_, v___x_865_);
lean_dec(v_x_863_);
v_x_862_ = v_a_864_;
v_x_863_ = v___x_866_;
goto _start;
}
else
{
return v_x_863_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_getOffsetAux___boxed(lean_object* v_x_868_, lean_object* v_x_869_){
_start:
{
lean_object* v_res_870_; 
v_res_870_ = l_Lean_Level_getOffsetAux(v_x_868_, v_x_869_);
lean_dec(v_x_868_);
return v_res_870_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_getOffset(lean_object* v_lvl_871_){
_start:
{
lean_object* v___x_872_; lean_object* v___x_873_; 
v___x_872_ = lean_unsigned_to_nat(0u);
v___x_873_ = l_Lean_Level_getOffsetAux(v_lvl_871_, v___x_872_);
return v___x_873_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_getOffset___boxed(lean_object* v_lvl_874_){
_start:
{
lean_object* v_res_875_; 
v_res_875_ = l_Lean_Level_getOffset(v_lvl_874_);
lean_dec(v_lvl_874_);
return v_res_875_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_getLevelOffset(lean_object* v_x_876_){
_start:
{
if (lean_obj_tag(v_x_876_) == 1)
{
lean_object* v_a_877_; 
v_a_877_ = lean_ctor_get(v_x_876_, 0);
v_x_876_ = v_a_877_;
goto _start;
}
else
{
lean_inc(v_x_876_);
return v_x_876_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_getLevelOffset___boxed(lean_object* v_x_879_){
_start:
{
lean_object* v_res_880_; 
v_res_880_ = l_Lean_Level_getLevelOffset(v_x_879_);
lean_dec(v_x_879_);
return v_res_880_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_toNat(lean_object* v_lvl_881_){
_start:
{
lean_object* v___x_882_; 
v___x_882_ = l_Lean_Level_getLevelOffset(v_lvl_881_);
if (lean_obj_tag(v___x_882_) == 0)
{
lean_object* v___x_883_; lean_object* v___x_884_; 
v___x_883_ = l_Lean_Level_getOffset(v_lvl_881_);
v___x_884_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_884_, 0, v___x_883_);
return v___x_884_;
}
else
{
lean_object* v___x_885_; 
lean_dec(v___x_882_);
v___x_885_ = lean_box(0);
return v___x_885_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_toNat___boxed(lean_object* v_lvl_886_){
_start:
{
lean_object* v_res_887_; 
v_res_887_ = l_Lean_Level_toNat(v_lvl_886_);
lean_dec(v_lvl_886_);
return v_res_887_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_beq___boxed(lean_object* v_a_890_, lean_object* v_b_891_){
_start:
{
uint8_t v_res_892_; lean_object* v_r_893_; 
v_res_892_ = lean_level_eq(v_a_890_, v_b_891_);
lean_dec(v_b_891_);
lean_dec(v_a_890_);
v_r_893_ = lean_box(v_res_892_);
return v_r_893_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_occurs(lean_object* v_x_896_, lean_object* v_x_897_){
_start:
{
switch(lean_obj_tag(v_x_897_))
{
case 1:
{
lean_object* v_a_898_; uint8_t v___x_899_; 
v_a_898_ = lean_ctor_get(v_x_897_, 0);
v___x_899_ = lean_level_eq(v_x_896_, v_x_897_);
if (v___x_899_ == 0)
{
v_x_897_ = v_a_898_;
goto _start;
}
else
{
return v___x_899_;
}
}
case 2:
{
lean_object* v_a_901_; lean_object* v_a_902_; uint8_t v___x_903_; 
v_a_901_ = lean_ctor_get(v_x_897_, 0);
v_a_902_ = lean_ctor_get(v_x_897_, 1);
v___x_903_ = lean_level_eq(v_x_896_, v_x_897_);
if (v___x_903_ == 0)
{
uint8_t v___x_904_; 
v___x_904_ = l_Lean_Level_occurs(v_x_896_, v_a_901_);
if (v___x_904_ == 0)
{
v_x_897_ = v_a_902_;
goto _start;
}
else
{
return v___x_904_;
}
}
else
{
return v___x_903_;
}
}
case 3:
{
lean_object* v_a_906_; lean_object* v_a_907_; uint8_t v___x_908_; 
v_a_906_ = lean_ctor_get(v_x_897_, 0);
v_a_907_ = lean_ctor_get(v_x_897_, 1);
v___x_908_ = lean_level_eq(v_x_896_, v_x_897_);
if (v___x_908_ == 0)
{
uint8_t v___x_909_; 
v___x_909_ = l_Lean_Level_occurs(v_x_896_, v_a_906_);
if (v___x_909_ == 0)
{
v_x_897_ = v_a_907_;
goto _start;
}
else
{
return v___x_909_;
}
}
else
{
return v___x_908_;
}
}
default: 
{
uint8_t v___x_911_; 
v___x_911_ = lean_level_eq(v_x_896_, v_x_897_);
return v___x_911_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_occurs___boxed(lean_object* v_x_912_, lean_object* v_x_913_){
_start:
{
uint8_t v_res_914_; lean_object* v_r_915_; 
v_res_914_ = l_Lean_Level_occurs(v_x_912_, v_x_913_);
lean_dec(v_x_913_);
lean_dec(v_x_912_);
v_r_915_ = lean_box(v_res_914_);
return v_r_915_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_ctorToNat(lean_object* v_x_916_){
_start:
{
switch(lean_obj_tag(v_x_916_))
{
case 0:
{
lean_object* v___x_917_; 
v___x_917_ = lean_unsigned_to_nat(0u);
return v___x_917_;
}
case 1:
{
lean_object* v___x_918_; 
v___x_918_ = lean_unsigned_to_nat(3u);
return v___x_918_;
}
case 2:
{
lean_object* v___x_919_; 
v___x_919_ = lean_unsigned_to_nat(4u);
return v___x_919_;
}
case 3:
{
lean_object* v___x_920_; 
v___x_920_ = lean_unsigned_to_nat(5u);
return v___x_920_;
}
case 4:
{
lean_object* v___x_921_; 
v___x_921_ = lean_unsigned_to_nat(1u);
return v___x_921_;
}
default: 
{
lean_object* v___x_922_; 
v___x_922_ = lean_unsigned_to_nat(2u);
return v___x_922_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_ctorToNat___boxed(lean_object* v_x_923_){
_start:
{
lean_object* v_res_924_; 
v_res_924_ = l_Lean_Level_ctorToNat(v_x_923_);
lean_dec(v_x_923_);
return v_res_924_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_normLtAux(lean_object* v_x_925_, lean_object* v_x_926_, lean_object* v_x_927_, lean_object* v_x_928_){
_start:
{
lean_object* v_l_u2081_930_; lean_object* v_k_u2081_931_; lean_object* v_l_u2082_932_; lean_object* v_k_u2082_933_; lean_object* v_l_u2081_938_; lean_object* v_k_u2081_939_; lean_object* v_l_u2082_940_; lean_object* v_k_u2082_941_; 
switch(lean_obj_tag(v_x_925_))
{
case 1:
{
lean_object* v_a_947_; lean_object* v___x_948_; lean_object* v___x_949_; 
v_a_947_ = lean_ctor_get(v_x_925_, 0);
v___x_948_ = lean_unsigned_to_nat(1u);
v___x_949_ = lean_nat_add(v_x_926_, v___x_948_);
lean_dec(v_x_926_);
v_x_925_ = v_a_947_;
v_x_926_ = v___x_949_;
goto _start;
}
case 2:
{
switch(lean_obj_tag(v_x_927_))
{
case 1:
{
lean_object* v_a_951_; 
v_a_951_ = lean_ctor_get(v_x_927_, 0);
v_l_u2081_930_ = v_x_925_;
v_k_u2081_931_ = v_x_926_;
v_l_u2082_932_ = v_a_951_;
v_k_u2082_933_ = v_x_928_;
goto v___jp_929_;
}
case 2:
{
lean_object* v_a_952_; lean_object* v_a_953_; lean_object* v_a_954_; lean_object* v_a_955_; uint8_t v___x_956_; 
v_a_952_ = lean_ctor_get(v_x_925_, 0);
v_a_953_ = lean_ctor_get(v_x_925_, 1);
v_a_954_ = lean_ctor_get(v_x_927_, 0);
v_a_955_ = lean_ctor_get(v_x_927_, 1);
v___x_956_ = lean_level_eq(v_x_925_, v_x_927_);
if (v___x_956_ == 0)
{
uint8_t v___x_957_; 
lean_dec(v_x_928_);
lean_dec(v_x_926_);
v___x_957_ = lean_level_eq(v_a_952_, v_a_954_);
if (v___x_957_ == 0)
{
lean_object* v___x_958_; 
v___x_958_ = lean_unsigned_to_nat(0u);
v_x_925_ = v_a_952_;
v_x_926_ = v___x_958_;
v_x_927_ = v_a_954_;
v_x_928_ = v___x_958_;
goto _start;
}
else
{
lean_object* v___x_960_; 
v___x_960_ = lean_unsigned_to_nat(0u);
v_x_925_ = v_a_953_;
v_x_926_ = v___x_960_;
v_x_927_ = v_a_955_;
v_x_928_ = v___x_960_;
goto _start;
}
}
else
{
uint8_t v___x_962_; 
v___x_962_ = lean_nat_dec_lt(v_x_926_, v_x_928_);
lean_dec(v_x_928_);
lean_dec(v_x_926_);
return v___x_962_;
}
}
default: 
{
v_l_u2081_938_ = v_x_925_;
v_k_u2081_939_ = v_x_926_;
v_l_u2082_940_ = v_x_927_;
v_k_u2082_941_ = v_x_928_;
goto v___jp_937_;
}
}
}
case 3:
{
switch(lean_obj_tag(v_x_927_))
{
case 1:
{
lean_object* v_a_963_; 
v_a_963_ = lean_ctor_get(v_x_927_, 0);
v_l_u2081_930_ = v_x_925_;
v_k_u2081_931_ = v_x_926_;
v_l_u2082_932_ = v_a_963_;
v_k_u2082_933_ = v_x_928_;
goto v___jp_929_;
}
case 3:
{
lean_object* v_a_964_; lean_object* v_a_965_; lean_object* v_a_966_; lean_object* v_a_967_; uint8_t v___x_968_; 
v_a_964_ = lean_ctor_get(v_x_925_, 0);
v_a_965_ = lean_ctor_get(v_x_925_, 1);
v_a_966_ = lean_ctor_get(v_x_927_, 0);
v_a_967_ = lean_ctor_get(v_x_927_, 1);
v___x_968_ = lean_level_eq(v_x_925_, v_x_927_);
if (v___x_968_ == 0)
{
uint8_t v___x_969_; 
lean_dec(v_x_928_);
lean_dec(v_x_926_);
v___x_969_ = lean_level_eq(v_a_964_, v_a_966_);
if (v___x_969_ == 0)
{
lean_object* v___x_970_; 
v___x_970_ = lean_unsigned_to_nat(0u);
v_x_925_ = v_a_964_;
v_x_926_ = v___x_970_;
v_x_927_ = v_a_966_;
v_x_928_ = v___x_970_;
goto _start;
}
else
{
lean_object* v___x_972_; 
v___x_972_ = lean_unsigned_to_nat(0u);
v_x_925_ = v_a_965_;
v_x_926_ = v___x_972_;
v_x_927_ = v_a_967_;
v_x_928_ = v___x_972_;
goto _start;
}
}
else
{
uint8_t v___x_974_; 
v___x_974_ = lean_nat_dec_lt(v_x_926_, v_x_928_);
lean_dec(v_x_928_);
lean_dec(v_x_926_);
return v___x_974_;
}
}
default: 
{
v_l_u2081_938_ = v_x_925_;
v_k_u2081_939_ = v_x_926_;
v_l_u2082_940_ = v_x_927_;
v_k_u2082_941_ = v_x_928_;
goto v___jp_937_;
}
}
}
case 4:
{
switch(lean_obj_tag(v_x_927_))
{
case 1:
{
lean_object* v_a_975_; 
v_a_975_ = lean_ctor_get(v_x_927_, 0);
v_l_u2081_930_ = v_x_925_;
v_k_u2081_931_ = v_x_926_;
v_l_u2082_932_ = v_a_975_;
v_k_u2082_933_ = v_x_928_;
goto v___jp_929_;
}
case 4:
{
lean_object* v_a_976_; lean_object* v_a_977_; uint8_t v___x_978_; 
v_a_976_ = lean_ctor_get(v_x_925_, 0);
v_a_977_ = lean_ctor_get(v_x_927_, 0);
v___x_978_ = lean_name_eq(v_a_976_, v_a_977_);
if (v___x_978_ == 0)
{
uint8_t v___x_979_; 
lean_dec(v_x_928_);
lean_dec(v_x_926_);
v___x_979_ = l_Lean_Name_lt(v_a_976_, v_a_977_);
return v___x_979_;
}
else
{
uint8_t v___x_980_; 
v___x_980_ = lean_nat_dec_lt(v_x_926_, v_x_928_);
lean_dec(v_x_928_);
lean_dec(v_x_926_);
return v___x_980_;
}
}
default: 
{
v_l_u2081_938_ = v_x_925_;
v_k_u2081_939_ = v_x_926_;
v_l_u2082_940_ = v_x_927_;
v_k_u2082_941_ = v_x_928_;
goto v___jp_937_;
}
}
}
case 5:
{
switch(lean_obj_tag(v_x_927_))
{
case 1:
{
lean_object* v_a_981_; 
v_a_981_ = lean_ctor_get(v_x_927_, 0);
v_l_u2081_930_ = v_x_925_;
v_k_u2081_931_ = v_x_926_;
v_l_u2082_932_ = v_a_981_;
v_k_u2082_933_ = v_x_928_;
goto v___jp_929_;
}
case 5:
{
lean_object* v_a_982_; lean_object* v_a_983_; uint8_t v___x_984_; 
v_a_982_ = lean_ctor_get(v_x_925_, 0);
v_a_983_ = lean_ctor_get(v_x_927_, 0);
v___x_984_ = lean_name_eq(v_a_982_, v_a_983_);
if (v___x_984_ == 0)
{
uint8_t v___x_985_; 
lean_dec(v_x_928_);
lean_dec(v_x_926_);
v___x_985_ = l_Lean_Name_lt(v_a_982_, v_a_983_);
return v___x_985_;
}
else
{
uint8_t v___x_986_; 
v___x_986_ = lean_nat_dec_lt(v_x_926_, v_x_928_);
lean_dec(v_x_928_);
lean_dec(v_x_926_);
return v___x_986_;
}
}
default: 
{
v_l_u2081_938_ = v_x_925_;
v_k_u2081_939_ = v_x_926_;
v_l_u2082_940_ = v_x_927_;
v_k_u2082_941_ = v_x_928_;
goto v___jp_937_;
}
}
}
default: 
{
if (lean_obj_tag(v_x_927_) == 1)
{
lean_object* v_a_987_; 
v_a_987_ = lean_ctor_get(v_x_927_, 0);
v_l_u2081_930_ = v_x_925_;
v_k_u2081_931_ = v_x_926_;
v_l_u2082_932_ = v_a_987_;
v_k_u2082_933_ = v_x_928_;
goto v___jp_929_;
}
else
{
v_l_u2081_938_ = v_x_925_;
v_k_u2081_939_ = v_x_926_;
v_l_u2082_940_ = v_x_927_;
v_k_u2082_941_ = v_x_928_;
goto v___jp_937_;
}
}
}
v___jp_929_:
{
lean_object* v___x_934_; lean_object* v___x_935_; 
v___x_934_ = lean_unsigned_to_nat(1u);
v___x_935_ = lean_nat_add(v_k_u2082_933_, v___x_934_);
lean_dec(v_k_u2082_933_);
v_x_925_ = v_l_u2081_930_;
v_x_926_ = v_k_u2081_931_;
v_x_927_ = v_l_u2082_932_;
v_x_928_ = v___x_935_;
goto _start;
}
v___jp_937_:
{
uint8_t v___x_942_; 
v___x_942_ = lean_level_eq(v_l_u2081_938_, v_l_u2082_940_);
if (v___x_942_ == 0)
{
lean_object* v___x_943_; lean_object* v___x_944_; uint8_t v___x_945_; 
lean_dec(v_k_u2082_941_);
lean_dec(v_k_u2081_939_);
v___x_943_ = l_Lean_Level_ctorToNat(v_l_u2081_938_);
v___x_944_ = l_Lean_Level_ctorToNat(v_l_u2082_940_);
v___x_945_ = lean_nat_dec_lt(v___x_943_, v___x_944_);
lean_dec(v___x_944_);
lean_dec(v___x_943_);
return v___x_945_;
}
else
{
uint8_t v___x_946_; 
v___x_946_ = lean_nat_dec_lt(v_k_u2081_939_, v_k_u2082_941_);
lean_dec(v_k_u2082_941_);
lean_dec(v_k_u2081_939_);
return v___x_946_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_normLtAux___boxed(lean_object* v_x_988_, lean_object* v_x_989_, lean_object* v_x_990_, lean_object* v_x_991_){
_start:
{
uint8_t v_res_992_; lean_object* v_r_993_; 
v_res_992_ = l_Lean_Level_normLtAux(v_x_988_, v_x_989_, v_x_990_, v_x_991_);
lean_dec(v_x_990_);
lean_dec(v_x_988_);
v_r_993_ = lean_box(v_res_992_);
return v_r_993_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_normLtAux_match__1_splitter___redArg(lean_object* v_x_994_, lean_object* v_x_995_, lean_object* v_x_996_, lean_object* v_x_997_, lean_object* v_h__1_998_, lean_object* v_h__2_999_, lean_object* v_h__3_1000_, lean_object* v_h__4_1001_, lean_object* v_h__5_1002_, lean_object* v_h__6_1003_, lean_object* v_h__7_1004_){
_start:
{
switch(lean_obj_tag(v_x_994_))
{
case 1:
{
lean_object* v_a_1005_; lean_object* v___x_1006_; 
lean_dec(v_h__7_1004_);
lean_dec(v_h__6_1003_);
lean_dec(v_h__5_1002_);
lean_dec(v_h__4_1001_);
lean_dec(v_h__3_1000_);
lean_dec(v_h__2_999_);
v_a_1005_ = lean_ctor_get(v_x_994_, 0);
lean_inc(v_a_1005_);
lean_dec_ref_known(v_x_994_, 1);
v___x_1006_ = lean_apply_4(v_h__1_998_, v_a_1005_, v_x_995_, v_x_996_, v_x_997_);
return v___x_1006_;
}
case 2:
{
lean_dec(v_h__6_1003_);
lean_dec(v_h__5_1002_);
lean_dec(v_h__4_1001_);
lean_dec(v_h__1_998_);
switch(lean_obj_tag(v_x_996_))
{
case 1:
{
lean_object* v_a_1007_; lean_object* v___x_1008_; 
lean_dec(v_h__7_1004_);
lean_dec(v_h__3_1000_);
v_a_1007_ = lean_ctor_get(v_x_996_, 0);
lean_inc(v_a_1007_);
lean_dec_ref_known(v_x_996_, 1);
v___x_1008_ = lean_apply_5(v_h__2_999_, v_x_994_, v_x_995_, v_a_1007_, v_x_997_, lean_box(0));
return v___x_1008_;
}
case 2:
{
lean_object* v_a_1009_; lean_object* v_a_1010_; lean_object* v_a_1011_; lean_object* v_a_1012_; lean_object* v___x_1013_; 
lean_dec(v_h__7_1004_);
lean_dec(v_h__2_999_);
v_a_1009_ = lean_ctor_get(v_x_994_, 0);
lean_inc(v_a_1009_);
v_a_1010_ = lean_ctor_get(v_x_994_, 1);
lean_inc(v_a_1010_);
lean_dec_ref_known(v_x_994_, 2);
v_a_1011_ = lean_ctor_get(v_x_996_, 0);
lean_inc(v_a_1011_);
v_a_1012_ = lean_ctor_get(v_x_996_, 1);
lean_inc(v_a_1012_);
lean_dec_ref_known(v_x_996_, 2);
v___x_1013_ = lean_apply_6(v_h__3_1000_, v_a_1009_, v_a_1010_, v_x_995_, v_a_1011_, v_a_1012_, v_x_997_);
return v___x_1013_;
}
default: 
{
lean_object* v___x_1014_; 
lean_dec(v_h__3_1000_);
lean_dec(v_h__2_999_);
v___x_1014_ = lean_apply_10(v_h__7_1004_, v_x_994_, v_x_995_, v_x_996_, v_x_997_, lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_1014_;
}
}
}
case 3:
{
lean_dec(v_h__6_1003_);
lean_dec(v_h__5_1002_);
lean_dec(v_h__3_1000_);
lean_dec(v_h__1_998_);
switch(lean_obj_tag(v_x_996_))
{
case 1:
{
lean_object* v_a_1015_; lean_object* v___x_1016_; 
lean_dec(v_h__7_1004_);
lean_dec(v_h__4_1001_);
v_a_1015_ = lean_ctor_get(v_x_996_, 0);
lean_inc(v_a_1015_);
lean_dec_ref_known(v_x_996_, 1);
v___x_1016_ = lean_apply_5(v_h__2_999_, v_x_994_, v_x_995_, v_a_1015_, v_x_997_, lean_box(0));
return v___x_1016_;
}
case 3:
{
lean_object* v_a_1017_; lean_object* v_a_1018_; lean_object* v_a_1019_; lean_object* v_a_1020_; lean_object* v___x_1021_; 
lean_dec(v_h__7_1004_);
lean_dec(v_h__2_999_);
v_a_1017_ = lean_ctor_get(v_x_994_, 0);
lean_inc(v_a_1017_);
v_a_1018_ = lean_ctor_get(v_x_994_, 1);
lean_inc(v_a_1018_);
lean_dec_ref_known(v_x_994_, 2);
v_a_1019_ = lean_ctor_get(v_x_996_, 0);
lean_inc(v_a_1019_);
v_a_1020_ = lean_ctor_get(v_x_996_, 1);
lean_inc(v_a_1020_);
lean_dec_ref_known(v_x_996_, 2);
v___x_1021_ = lean_apply_6(v_h__4_1001_, v_a_1017_, v_a_1018_, v_x_995_, v_a_1019_, v_a_1020_, v_x_997_);
return v___x_1021_;
}
default: 
{
lean_object* v___x_1022_; 
lean_dec(v_h__4_1001_);
lean_dec(v_h__2_999_);
v___x_1022_ = lean_apply_10(v_h__7_1004_, v_x_994_, v_x_995_, v_x_996_, v_x_997_, lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_1022_;
}
}
}
case 4:
{
lean_dec(v_h__6_1003_);
lean_dec(v_h__4_1001_);
lean_dec(v_h__3_1000_);
lean_dec(v_h__1_998_);
switch(lean_obj_tag(v_x_996_))
{
case 1:
{
lean_object* v_a_1023_; lean_object* v___x_1024_; 
lean_dec(v_h__7_1004_);
lean_dec(v_h__5_1002_);
v_a_1023_ = lean_ctor_get(v_x_996_, 0);
lean_inc(v_a_1023_);
lean_dec_ref_known(v_x_996_, 1);
v___x_1024_ = lean_apply_5(v_h__2_999_, v_x_994_, v_x_995_, v_a_1023_, v_x_997_, lean_box(0));
return v___x_1024_;
}
case 4:
{
lean_object* v_a_1025_; lean_object* v_a_1026_; lean_object* v___x_1027_; 
lean_dec(v_h__7_1004_);
lean_dec(v_h__2_999_);
v_a_1025_ = lean_ctor_get(v_x_994_, 0);
lean_inc(v_a_1025_);
lean_dec_ref_known(v_x_994_, 1);
v_a_1026_ = lean_ctor_get(v_x_996_, 0);
lean_inc(v_a_1026_);
lean_dec_ref_known(v_x_996_, 1);
v___x_1027_ = lean_apply_4(v_h__5_1002_, v_a_1025_, v_x_995_, v_a_1026_, v_x_997_);
return v___x_1027_;
}
default: 
{
lean_object* v___x_1028_; 
lean_dec(v_h__5_1002_);
lean_dec(v_h__2_999_);
v___x_1028_ = lean_apply_10(v_h__7_1004_, v_x_994_, v_x_995_, v_x_996_, v_x_997_, lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_1028_;
}
}
}
case 5:
{
lean_dec(v_h__5_1002_);
lean_dec(v_h__4_1001_);
lean_dec(v_h__3_1000_);
lean_dec(v_h__1_998_);
switch(lean_obj_tag(v_x_996_))
{
case 1:
{
lean_object* v_a_1029_; lean_object* v___x_1030_; 
lean_dec(v_h__7_1004_);
lean_dec(v_h__6_1003_);
v_a_1029_ = lean_ctor_get(v_x_996_, 0);
lean_inc(v_a_1029_);
lean_dec_ref_known(v_x_996_, 1);
v___x_1030_ = lean_apply_5(v_h__2_999_, v_x_994_, v_x_995_, v_a_1029_, v_x_997_, lean_box(0));
return v___x_1030_;
}
case 5:
{
lean_object* v_a_1031_; lean_object* v_a_1032_; lean_object* v___x_1033_; 
lean_dec(v_h__7_1004_);
lean_dec(v_h__2_999_);
v_a_1031_ = lean_ctor_get(v_x_994_, 0);
lean_inc(v_a_1031_);
lean_dec_ref_known(v_x_994_, 1);
v_a_1032_ = lean_ctor_get(v_x_996_, 0);
lean_inc(v_a_1032_);
lean_dec_ref_known(v_x_996_, 1);
v___x_1033_ = lean_apply_4(v_h__6_1003_, v_a_1031_, v_x_995_, v_a_1032_, v_x_997_);
return v___x_1033_;
}
default: 
{
lean_object* v___x_1034_; 
lean_dec(v_h__6_1003_);
lean_dec(v_h__2_999_);
v___x_1034_ = lean_apply_10(v_h__7_1004_, v_x_994_, v_x_995_, v_x_996_, v_x_997_, lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_1034_;
}
}
}
default: 
{
lean_dec(v_h__6_1003_);
lean_dec(v_h__5_1002_);
lean_dec(v_h__4_1001_);
lean_dec(v_h__3_1000_);
lean_dec(v_h__1_998_);
if (lean_obj_tag(v_x_996_) == 1)
{
lean_object* v_a_1035_; lean_object* v___x_1036_; 
lean_dec(v_h__7_1004_);
v_a_1035_ = lean_ctor_get(v_x_996_, 0);
lean_inc(v_a_1035_);
lean_dec_ref_known(v_x_996_, 1);
v___x_1036_ = lean_apply_5(v_h__2_999_, v_x_994_, v_x_995_, v_a_1035_, v_x_997_, lean_box(0));
return v___x_1036_;
}
else
{
lean_object* v___x_1037_; 
lean_dec(v_h__2_999_);
v___x_1037_ = lean_apply_10(v_h__7_1004_, v_x_994_, v_x_995_, v_x_996_, v_x_997_, lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_1037_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_normLtAux_match__1_splitter(lean_object* v_motive_1038_, lean_object* v_x_1039_, lean_object* v_x_1040_, lean_object* v_x_1041_, lean_object* v_x_1042_, lean_object* v_h__1_1043_, lean_object* v_h__2_1044_, lean_object* v_h__3_1045_, lean_object* v_h__4_1046_, lean_object* v_h__5_1047_, lean_object* v_h__6_1048_, lean_object* v_h__7_1049_){
_start:
{
switch(lean_obj_tag(v_x_1039_))
{
case 1:
{
lean_object* v_a_1050_; lean_object* v___x_1051_; 
lean_dec(v_h__7_1049_);
lean_dec(v_h__6_1048_);
lean_dec(v_h__5_1047_);
lean_dec(v_h__4_1046_);
lean_dec(v_h__3_1045_);
lean_dec(v_h__2_1044_);
v_a_1050_ = lean_ctor_get(v_x_1039_, 0);
lean_inc(v_a_1050_);
lean_dec_ref_known(v_x_1039_, 1);
v___x_1051_ = lean_apply_4(v_h__1_1043_, v_a_1050_, v_x_1040_, v_x_1041_, v_x_1042_);
return v___x_1051_;
}
case 2:
{
lean_dec(v_h__6_1048_);
lean_dec(v_h__5_1047_);
lean_dec(v_h__4_1046_);
lean_dec(v_h__1_1043_);
switch(lean_obj_tag(v_x_1041_))
{
case 1:
{
lean_object* v_a_1052_; lean_object* v___x_1053_; 
lean_dec(v_h__7_1049_);
lean_dec(v_h__3_1045_);
v_a_1052_ = lean_ctor_get(v_x_1041_, 0);
lean_inc(v_a_1052_);
lean_dec_ref_known(v_x_1041_, 1);
v___x_1053_ = lean_apply_5(v_h__2_1044_, v_x_1039_, v_x_1040_, v_a_1052_, v_x_1042_, lean_box(0));
return v___x_1053_;
}
case 2:
{
lean_object* v_a_1054_; lean_object* v_a_1055_; lean_object* v_a_1056_; lean_object* v_a_1057_; lean_object* v___x_1058_; 
lean_dec(v_h__7_1049_);
lean_dec(v_h__2_1044_);
v_a_1054_ = lean_ctor_get(v_x_1039_, 0);
lean_inc(v_a_1054_);
v_a_1055_ = lean_ctor_get(v_x_1039_, 1);
lean_inc(v_a_1055_);
lean_dec_ref_known(v_x_1039_, 2);
v_a_1056_ = lean_ctor_get(v_x_1041_, 0);
lean_inc(v_a_1056_);
v_a_1057_ = lean_ctor_get(v_x_1041_, 1);
lean_inc(v_a_1057_);
lean_dec_ref_known(v_x_1041_, 2);
v___x_1058_ = lean_apply_6(v_h__3_1045_, v_a_1054_, v_a_1055_, v_x_1040_, v_a_1056_, v_a_1057_, v_x_1042_);
return v___x_1058_;
}
default: 
{
lean_object* v___x_1059_; 
lean_dec(v_h__3_1045_);
lean_dec(v_h__2_1044_);
v___x_1059_ = lean_apply_10(v_h__7_1049_, v_x_1039_, v_x_1040_, v_x_1041_, v_x_1042_, lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_1059_;
}
}
}
case 3:
{
lean_dec(v_h__6_1048_);
lean_dec(v_h__5_1047_);
lean_dec(v_h__3_1045_);
lean_dec(v_h__1_1043_);
switch(lean_obj_tag(v_x_1041_))
{
case 1:
{
lean_object* v_a_1060_; lean_object* v___x_1061_; 
lean_dec(v_h__7_1049_);
lean_dec(v_h__4_1046_);
v_a_1060_ = lean_ctor_get(v_x_1041_, 0);
lean_inc(v_a_1060_);
lean_dec_ref_known(v_x_1041_, 1);
v___x_1061_ = lean_apply_5(v_h__2_1044_, v_x_1039_, v_x_1040_, v_a_1060_, v_x_1042_, lean_box(0));
return v___x_1061_;
}
case 3:
{
lean_object* v_a_1062_; lean_object* v_a_1063_; lean_object* v_a_1064_; lean_object* v_a_1065_; lean_object* v___x_1066_; 
lean_dec(v_h__7_1049_);
lean_dec(v_h__2_1044_);
v_a_1062_ = lean_ctor_get(v_x_1039_, 0);
lean_inc(v_a_1062_);
v_a_1063_ = lean_ctor_get(v_x_1039_, 1);
lean_inc(v_a_1063_);
lean_dec_ref_known(v_x_1039_, 2);
v_a_1064_ = lean_ctor_get(v_x_1041_, 0);
lean_inc(v_a_1064_);
v_a_1065_ = lean_ctor_get(v_x_1041_, 1);
lean_inc(v_a_1065_);
lean_dec_ref_known(v_x_1041_, 2);
v___x_1066_ = lean_apply_6(v_h__4_1046_, v_a_1062_, v_a_1063_, v_x_1040_, v_a_1064_, v_a_1065_, v_x_1042_);
return v___x_1066_;
}
default: 
{
lean_object* v___x_1067_; 
lean_dec(v_h__4_1046_);
lean_dec(v_h__2_1044_);
v___x_1067_ = lean_apply_10(v_h__7_1049_, v_x_1039_, v_x_1040_, v_x_1041_, v_x_1042_, lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_1067_;
}
}
}
case 4:
{
lean_dec(v_h__6_1048_);
lean_dec(v_h__4_1046_);
lean_dec(v_h__3_1045_);
lean_dec(v_h__1_1043_);
switch(lean_obj_tag(v_x_1041_))
{
case 1:
{
lean_object* v_a_1068_; lean_object* v___x_1069_; 
lean_dec(v_h__7_1049_);
lean_dec(v_h__5_1047_);
v_a_1068_ = lean_ctor_get(v_x_1041_, 0);
lean_inc(v_a_1068_);
lean_dec_ref_known(v_x_1041_, 1);
v___x_1069_ = lean_apply_5(v_h__2_1044_, v_x_1039_, v_x_1040_, v_a_1068_, v_x_1042_, lean_box(0));
return v___x_1069_;
}
case 4:
{
lean_object* v_a_1070_; lean_object* v_a_1071_; lean_object* v___x_1072_; 
lean_dec(v_h__7_1049_);
lean_dec(v_h__2_1044_);
v_a_1070_ = lean_ctor_get(v_x_1039_, 0);
lean_inc(v_a_1070_);
lean_dec_ref_known(v_x_1039_, 1);
v_a_1071_ = lean_ctor_get(v_x_1041_, 0);
lean_inc(v_a_1071_);
lean_dec_ref_known(v_x_1041_, 1);
v___x_1072_ = lean_apply_4(v_h__5_1047_, v_a_1070_, v_x_1040_, v_a_1071_, v_x_1042_);
return v___x_1072_;
}
default: 
{
lean_object* v___x_1073_; 
lean_dec(v_h__5_1047_);
lean_dec(v_h__2_1044_);
v___x_1073_ = lean_apply_10(v_h__7_1049_, v_x_1039_, v_x_1040_, v_x_1041_, v_x_1042_, lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_1073_;
}
}
}
case 5:
{
lean_dec(v_h__5_1047_);
lean_dec(v_h__4_1046_);
lean_dec(v_h__3_1045_);
lean_dec(v_h__1_1043_);
switch(lean_obj_tag(v_x_1041_))
{
case 1:
{
lean_object* v_a_1074_; lean_object* v___x_1075_; 
lean_dec(v_h__7_1049_);
lean_dec(v_h__6_1048_);
v_a_1074_ = lean_ctor_get(v_x_1041_, 0);
lean_inc(v_a_1074_);
lean_dec_ref_known(v_x_1041_, 1);
v___x_1075_ = lean_apply_5(v_h__2_1044_, v_x_1039_, v_x_1040_, v_a_1074_, v_x_1042_, lean_box(0));
return v___x_1075_;
}
case 5:
{
lean_object* v_a_1076_; lean_object* v_a_1077_; lean_object* v___x_1078_; 
lean_dec(v_h__7_1049_);
lean_dec(v_h__2_1044_);
v_a_1076_ = lean_ctor_get(v_x_1039_, 0);
lean_inc(v_a_1076_);
lean_dec_ref_known(v_x_1039_, 1);
v_a_1077_ = lean_ctor_get(v_x_1041_, 0);
lean_inc(v_a_1077_);
lean_dec_ref_known(v_x_1041_, 1);
v___x_1078_ = lean_apply_4(v_h__6_1048_, v_a_1076_, v_x_1040_, v_a_1077_, v_x_1042_);
return v___x_1078_;
}
default: 
{
lean_object* v___x_1079_; 
lean_dec(v_h__6_1048_);
lean_dec(v_h__2_1044_);
v___x_1079_ = lean_apply_10(v_h__7_1049_, v_x_1039_, v_x_1040_, v_x_1041_, v_x_1042_, lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_1079_;
}
}
}
default: 
{
lean_dec(v_h__6_1048_);
lean_dec(v_h__5_1047_);
lean_dec(v_h__4_1046_);
lean_dec(v_h__3_1045_);
lean_dec(v_h__1_1043_);
if (lean_obj_tag(v_x_1041_) == 1)
{
lean_object* v_a_1080_; lean_object* v___x_1081_; 
lean_dec(v_h__7_1049_);
v_a_1080_ = lean_ctor_get(v_x_1041_, 0);
lean_inc(v_a_1080_);
lean_dec_ref_known(v_x_1041_, 1);
v___x_1081_ = lean_apply_5(v_h__2_1044_, v_x_1039_, v_x_1040_, v_a_1080_, v_x_1042_, lean_box(0));
return v___x_1081_;
}
else
{
lean_object* v___x_1082_; 
lean_dec(v_h__2_1044_);
v___x_1082_ = lean_apply_10(v_h__7_1049_, v_x_1039_, v_x_1040_, v_x_1041_, v_x_1042_, lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_1082_;
}
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_Level_normLt(lean_object* v_l_u2081_1083_, lean_object* v_l_u2082_1084_){
_start:
{
lean_object* v___x_1085_; uint8_t v___x_1086_; 
v___x_1085_ = lean_unsigned_to_nat(0u);
v___x_1086_ = l_Lean_Level_normLtAux(v_l_u2081_1083_, v___x_1085_, v_l_u2082_1084_, v___x_1085_);
return v___x_1086_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_normLt___boxed(lean_object* v_l_u2081_1087_, lean_object* v_l_u2082_1088_){
_start:
{
uint8_t v_res_1089_; lean_object* v_r_1090_; 
v_res_1089_ = l_Lean_Level_normLt(v_l_u2081_1087_, v_l_u2082_1088_);
lean_dec(v_l_u2082_1088_);
lean_dec(v_l_u2081_1087_);
v_r_1090_ = lean_box(v_res_1089_);
return v_r_1090_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_isAlreadyNormalizedCheap(lean_object* v_x_1091_){
_start:
{
switch(lean_obj_tag(v_x_1091_))
{
case 0:
{
uint8_t v___x_1092_; 
v___x_1092_ = 1;
return v___x_1092_;
}
case 4:
{
uint8_t v___x_1093_; 
v___x_1093_ = 1;
return v___x_1093_;
}
case 5:
{
uint8_t v___x_1094_; 
v___x_1094_ = 1;
return v___x_1094_;
}
case 1:
{
lean_object* v_a_1095_; 
v_a_1095_ = lean_ctor_get(v_x_1091_, 0);
v_x_1091_ = v_a_1095_;
goto _start;
}
default: 
{
uint8_t v___x_1097_; 
v___x_1097_ = 0;
return v___x_1097_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_isAlreadyNormalizedCheap___boxed(lean_object* v_x_1098_){
_start:
{
uint8_t v_res_1099_; lean_object* v_r_1100_; 
v_res_1099_ = l_Lean_Level_isAlreadyNormalizedCheap(v_x_1098_);
lean_dec(v_x_1098_);
v_r_1100_ = lean_box(v_res_1099_);
return v_r_1100_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_mkIMaxAux(lean_object* v_x_1101_, lean_object* v_x_1102_){
_start:
{
lean_object* v_u_u2081_1104_; lean_object* v_u_u2082_1105_; 
if (lean_obj_tag(v_x_1102_) == 0)
{
lean_dec(v_x_1101_);
return v_x_1102_;
}
else
{
switch(lean_obj_tag(v_x_1101_))
{
case 0:
{
return v_x_1102_;
}
case 1:
{
lean_object* v_a_1108_; 
v_a_1108_ = lean_ctor_get(v_x_1101_, 0);
if (lean_obj_tag(v_a_1108_) == 0)
{
lean_dec_ref_known(v_x_1101_, 1);
return v_x_1102_;
}
else
{
v_u_u2081_1104_ = v_x_1101_;
v_u_u2082_1105_ = v_x_1102_;
goto v___jp_1103_;
}
}
default: 
{
v_u_u2081_1104_ = v_x_1101_;
v_u_u2082_1105_ = v_x_1102_;
goto v___jp_1103_;
}
}
}
v___jp_1103_:
{
uint8_t v___x_1106_; 
v___x_1106_ = lean_level_eq(v_u_u2081_1104_, v_u_u2082_1105_);
if (v___x_1106_ == 0)
{
lean_object* v___x_1107_; 
v___x_1107_ = l_Lean_Level_imax___override(v_u_u2081_1104_, v_u_u2082_1105_);
return v___x_1107_;
}
else
{
lean_dec(v_u_u2082_1105_);
return v_u_u2081_1104_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_getMaxArgsAux(lean_object* v_normalize_1109_, lean_object* v_x_1110_, uint8_t v_x_1111_, lean_object* v_x_1112_){
_start:
{
if (lean_obj_tag(v_x_1110_) == 2)
{
lean_object* v_a_1113_; lean_object* v_a_1114_; lean_object* v___x_1115_; 
v_a_1113_ = lean_ctor_get(v_x_1110_, 0);
lean_inc(v_a_1113_);
v_a_1114_ = lean_ctor_get(v_x_1110_, 1);
lean_inc(v_a_1114_);
lean_dec_ref_known(v_x_1110_, 2);
lean_inc_ref(v_normalize_1109_);
v___x_1115_ = l___private_Lean_Level_0__Lean_Level_getMaxArgsAux(v_normalize_1109_, v_a_1113_, v_x_1111_, v_x_1112_);
v_x_1110_ = v_a_1114_;
v_x_1112_ = v___x_1115_;
goto _start;
}
else
{
if (v_x_1111_ == 0)
{
lean_object* v___x_1117_; uint8_t v___x_1118_; 
lean_inc_ref(v_normalize_1109_);
v___x_1117_ = lean_apply_1(v_normalize_1109_, v_x_1110_);
v___x_1118_ = 1;
v_x_1110_ = v___x_1117_;
v_x_1111_ = v___x_1118_;
goto _start;
}
else
{
lean_object* v___x_1120_; 
lean_dec_ref(v_normalize_1109_);
v___x_1120_ = lean_array_push(v_x_1112_, v_x_1110_);
return v___x_1120_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_getMaxArgsAux___boxed(lean_object* v_normalize_1121_, lean_object* v_x_1122_, lean_object* v_x_1123_, lean_object* v_x_1124_){
_start:
{
uint8_t v_x_31__boxed_1125_; lean_object* v_res_1126_; 
v_x_31__boxed_1125_ = lean_unbox(v_x_1123_);
v_res_1126_ = l___private_Lean_Level_0__Lean_Level_getMaxArgsAux(v_normalize_1121_, v_x_1122_, v_x_31__boxed_1125_, v_x_1124_);
return v_res_1126_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_accMax(lean_object* v_result_1127_, lean_object* v_prev_1128_, lean_object* v_offset_1129_){
_start:
{
uint8_t v___x_1130_; 
v___x_1130_ = l_Lean_Level_isZero(v_result_1127_);
if (v___x_1130_ == 0)
{
lean_object* v___x_1131_; lean_object* v___x_1132_; 
v___x_1131_ = l_Lean_Level_addOffsetAux(v_offset_1129_, v_prev_1128_);
v___x_1132_ = l_Lean_Level_max___override(v_result_1127_, v___x_1131_);
return v___x_1132_;
}
else
{
lean_object* v___x_1133_; 
lean_dec(v_result_1127_);
v___x_1133_ = l_Lean_Level_addOffsetAux(v_offset_1129_, v_prev_1128_);
return v___x_1133_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_mkMaxAux(lean_object* v_lvls_1134_, lean_object* v_extraK_1135_, lean_object* v_i_1136_, lean_object* v_prev_1137_, lean_object* v_prevK_1138_, lean_object* v_result_1139_){
_start:
{
lean_object* v___x_1140_; uint8_t v___x_1141_; 
v___x_1140_ = lean_array_get_size(v_lvls_1134_);
v___x_1141_ = lean_nat_dec_lt(v_i_1136_, v___x_1140_);
if (v___x_1141_ == 0)
{
lean_object* v___x_1142_; lean_object* v___x_1143_; 
lean_dec(v_i_1136_);
v___x_1142_ = lean_nat_add(v_extraK_1135_, v_prevK_1138_);
lean_dec(v_prevK_1138_);
v___x_1143_ = l___private_Lean_Level_0__Lean_Level_accMax(v_result_1139_, v_prev_1137_, v___x_1142_);
return v___x_1143_;
}
else
{
lean_object* v_lvl_1144_; lean_object* v_curr_1145_; lean_object* v_currK_1146_; uint8_t v___x_1147_; 
v_lvl_1144_ = lean_array_fget_borrowed(v_lvls_1134_, v_i_1136_);
v_curr_1145_ = l_Lean_Level_getLevelOffset(v_lvl_1144_);
v_currK_1146_ = l_Lean_Level_getOffset(v_lvl_1144_);
v___x_1147_ = lean_level_eq(v_curr_1145_, v_prev_1137_);
if (v___x_1147_ == 0)
{
lean_object* v___x_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; lean_object* v___x_1151_; 
v___x_1148_ = lean_unsigned_to_nat(1u);
v___x_1149_ = lean_nat_add(v_i_1136_, v___x_1148_);
lean_dec(v_i_1136_);
v___x_1150_ = lean_nat_add(v_extraK_1135_, v_prevK_1138_);
lean_dec(v_prevK_1138_);
v___x_1151_ = l___private_Lean_Level_0__Lean_Level_accMax(v_result_1139_, v_prev_1137_, v___x_1150_);
v_i_1136_ = v___x_1149_;
v_prev_1137_ = v_curr_1145_;
v_prevK_1138_ = v_currK_1146_;
v_result_1139_ = v___x_1151_;
goto _start;
}
else
{
lean_object* v___x_1153_; lean_object* v___x_1154_; 
lean_dec(v_prevK_1138_);
lean_dec(v_prev_1137_);
v___x_1153_ = lean_unsigned_to_nat(1u);
v___x_1154_ = lean_nat_add(v_i_1136_, v___x_1153_);
lean_dec(v_i_1136_);
v_i_1136_ = v___x_1154_;
v_prev_1137_ = v_curr_1145_;
v_prevK_1138_ = v_currK_1146_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_mkMaxAux___boxed(lean_object* v_lvls_1156_, lean_object* v_extraK_1157_, lean_object* v_i_1158_, lean_object* v_prev_1159_, lean_object* v_prevK_1160_, lean_object* v_result_1161_){
_start:
{
lean_object* v_res_1162_; 
v_res_1162_ = l___private_Lean_Level_0__Lean_Level_mkMaxAux(v_lvls_1156_, v_extraK_1157_, v_i_1158_, v_prev_1159_, v_prevK_1160_, v_result_1161_);
lean_dec(v_extraK_1157_);
lean_dec_ref(v_lvls_1156_);
return v_res_1162_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_skipExplicit(lean_object* v_lvls_1163_, lean_object* v_i_1164_){
_start:
{
lean_object* v___x_1165_; uint8_t v___x_1166_; 
v___x_1165_ = lean_array_get_size(v_lvls_1163_);
v___x_1166_ = lean_nat_dec_lt(v_i_1164_, v___x_1165_);
if (v___x_1166_ == 0)
{
return v_i_1164_;
}
else
{
lean_object* v_lvl_1167_; lean_object* v___x_1168_; uint8_t v___x_1169_; 
v_lvl_1167_ = lean_array_fget_borrowed(v_lvls_1163_, v_i_1164_);
v___x_1168_ = l_Lean_Level_getLevelOffset(v_lvl_1167_);
v___x_1169_ = l_Lean_Level_isZero(v___x_1168_);
lean_dec(v___x_1168_);
if (v___x_1169_ == 0)
{
return v_i_1164_;
}
else
{
lean_object* v___x_1170_; lean_object* v___x_1171_; 
v___x_1170_ = lean_unsigned_to_nat(1u);
v___x_1171_ = lean_nat_add(v_i_1164_, v___x_1170_);
lean_dec(v_i_1164_);
v_i_1164_ = v___x_1171_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_skipExplicit___boxed(lean_object* v_lvls_1173_, lean_object* v_i_1174_){
_start:
{
lean_object* v_res_1175_; 
v_res_1175_ = l___private_Lean_Level_0__Lean_Level_skipExplicit(v_lvls_1173_, v_i_1174_);
lean_dec_ref(v_lvls_1173_);
return v_res_1175_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Level_0__Lean_Level_isExplicitSubsumedAux(lean_object* v_lvls_1176_, lean_object* v_maxExplicit_1177_, lean_object* v_i_1178_){
_start:
{
lean_object* v___x_1179_; uint8_t v___x_1180_; 
v___x_1179_ = lean_array_get_size(v_lvls_1176_);
v___x_1180_ = lean_nat_dec_lt(v_i_1178_, v___x_1179_);
if (v___x_1180_ == 0)
{
lean_dec(v_i_1178_);
return v___x_1180_;
}
else
{
lean_object* v_lvl_1181_; lean_object* v___x_1182_; uint8_t v___x_1183_; 
v_lvl_1181_ = lean_array_fget_borrowed(v_lvls_1176_, v_i_1178_);
v___x_1182_ = l_Lean_Level_getOffset(v_lvl_1181_);
v___x_1183_ = lean_nat_dec_le(v_maxExplicit_1177_, v___x_1182_);
lean_dec(v___x_1182_);
if (v___x_1183_ == 0)
{
lean_object* v___x_1184_; lean_object* v___x_1185_; 
v___x_1184_ = lean_unsigned_to_nat(1u);
v___x_1185_ = lean_nat_add(v_i_1178_, v___x_1184_);
lean_dec(v_i_1178_);
v_i_1178_ = v___x_1185_;
goto _start;
}
else
{
lean_dec(v_i_1178_);
return v___x_1183_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_isExplicitSubsumedAux___boxed(lean_object* v_lvls_1187_, lean_object* v_maxExplicit_1188_, lean_object* v_i_1189_){
_start:
{
uint8_t v_res_1190_; lean_object* v_r_1191_; 
v_res_1190_ = l___private_Lean_Level_0__Lean_Level_isExplicitSubsumedAux(v_lvls_1187_, v_maxExplicit_1188_, v_i_1189_);
lean_dec(v_maxExplicit_1188_);
lean_dec_ref(v_lvls_1187_);
v_r_1191_ = lean_box(v_res_1190_);
return v_r_1191_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Level_0__Lean_Level_isExplicitSubsumed(lean_object* v_lvls_1192_, lean_object* v_firstNonExplicit_1193_){
_start:
{
lean_object* v___x_1194_; uint8_t v___x_1195_; 
v___x_1194_ = lean_unsigned_to_nat(0u);
v___x_1195_ = lean_nat_dec_eq(v_firstNonExplicit_1193_, v___x_1194_);
if (v___x_1195_ == 0)
{
lean_object* v___x_1196_; lean_object* v___x_1197_; lean_object* v___x_1198_; lean_object* v___x_1199_; lean_object* v_max_1200_; uint8_t v___x_1201_; 
v___x_1196_ = lean_box(0);
v___x_1197_ = lean_unsigned_to_nat(1u);
v___x_1198_ = lean_nat_sub(v_firstNonExplicit_1193_, v___x_1197_);
v___x_1199_ = lean_array_get_borrowed(v___x_1196_, v_lvls_1192_, v___x_1198_);
lean_dec(v___x_1198_);
v_max_1200_ = l_Lean_Level_getOffset(v___x_1199_);
v___x_1201_ = l___private_Lean_Level_0__Lean_Level_isExplicitSubsumedAux(v_lvls_1192_, v_max_1200_, v_firstNonExplicit_1193_);
lean_dec(v_max_1200_);
return v___x_1201_;
}
else
{
uint8_t v___x_1202_; 
lean_dec(v_firstNonExplicit_1193_);
v___x_1202_ = 0;
return v___x_1202_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_isExplicitSubsumed___boxed(lean_object* v_lvls_1203_, lean_object* v_firstNonExplicit_1204_){
_start:
{
uint8_t v_res_1205_; lean_object* v_r_1206_; 
v_res_1205_ = l___private_Lean_Level_0__Lean_Level_isExplicitSubsumed(v_lvls_1203_, v_firstNonExplicit_1204_);
lean_dec_ref(v_lvls_1203_);
v_r_1206_ = lean_box(v_res_1205_);
return v_r_1206_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Level_normalize_spec__2(lean_object* v_msg_1207_){
_start:
{
lean_object* v___x_1208_; lean_object* v___x_1209_; 
v___x_1208_ = lean_box(0);
v___x_1209_ = lean_panic_fn_borrowed(v___x_1208_, v_msg_1207_);
return v___x_1209_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1_spec__1___redArg(lean_object* v_hi_1210_, lean_object* v_pivot_1211_, lean_object* v_as_1212_, lean_object* v_i_1213_, lean_object* v_k_1214_){
_start:
{
uint8_t v___x_1215_; 
v___x_1215_ = lean_nat_dec_lt(v_k_1214_, v_hi_1210_);
if (v___x_1215_ == 0)
{
lean_object* v___x_1216_; lean_object* v___x_1217_; 
lean_dec(v_k_1214_);
v___x_1216_ = lean_array_fswap(v_as_1212_, v_i_1213_, v_hi_1210_);
v___x_1217_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1217_, 0, v_i_1213_);
lean_ctor_set(v___x_1217_, 1, v___x_1216_);
return v___x_1217_;
}
else
{
lean_object* v___x_1218_; uint8_t v___x_1219_; 
v___x_1218_ = lean_array_fget_borrowed(v_as_1212_, v_k_1214_);
v___x_1219_ = l_Lean_Level_normLt(v___x_1218_, v_pivot_1211_);
if (v___x_1219_ == 0)
{
lean_object* v___x_1220_; lean_object* v___x_1221_; 
v___x_1220_ = lean_unsigned_to_nat(1u);
v___x_1221_ = lean_nat_add(v_k_1214_, v___x_1220_);
lean_dec(v_k_1214_);
v_k_1214_ = v___x_1221_;
goto _start;
}
else
{
lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; lean_object* v___x_1226_; 
v___x_1223_ = lean_array_fswap(v_as_1212_, v_i_1213_, v_k_1214_);
v___x_1224_ = lean_unsigned_to_nat(1u);
v___x_1225_ = lean_nat_add(v_i_1213_, v___x_1224_);
lean_dec(v_i_1213_);
v___x_1226_ = lean_nat_add(v_k_1214_, v___x_1224_);
lean_dec(v_k_1214_);
v_as_1212_ = v___x_1223_;
v_i_1213_ = v___x_1225_;
v_k_1214_ = v___x_1226_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1_spec__1___redArg___boxed(lean_object* v_hi_1228_, lean_object* v_pivot_1229_, lean_object* v_as_1230_, lean_object* v_i_1231_, lean_object* v_k_1232_){
_start:
{
lean_object* v_res_1233_; 
v_res_1233_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1_spec__1___redArg(v_hi_1228_, v_pivot_1229_, v_as_1230_, v_i_1231_, v_k_1232_);
lean_dec(v_pivot_1229_);
lean_dec(v_hi_1228_);
return v_res_1233_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1___redArg(lean_object* v_n_1234_, lean_object* v_as_1235_, lean_object* v_lo_1236_, lean_object* v_hi_1237_){
_start:
{
lean_object* v___y_1239_; uint8_t v___x_1249_; 
v___x_1249_ = lean_nat_dec_lt(v_lo_1236_, v_hi_1237_);
if (v___x_1249_ == 0)
{
lean_dec(v_lo_1236_);
return v_as_1235_;
}
else
{
lean_object* v___x_1250_; lean_object* v___x_1251_; lean_object* v_mid_1252_; lean_object* v___y_1254_; lean_object* v___y_1260_; lean_object* v___x_1265_; lean_object* v___x_1266_; uint8_t v___x_1267_; 
v___x_1250_ = lean_nat_add(v_lo_1236_, v_hi_1237_);
v___x_1251_ = lean_unsigned_to_nat(1u);
v_mid_1252_ = lean_nat_shiftr(v___x_1250_, v___x_1251_);
lean_dec(v___x_1250_);
v___x_1265_ = lean_array_fget_borrowed(v_as_1235_, v_mid_1252_);
v___x_1266_ = lean_array_fget_borrowed(v_as_1235_, v_lo_1236_);
v___x_1267_ = l_Lean_Level_normLt(v___x_1265_, v___x_1266_);
if (v___x_1267_ == 0)
{
v___y_1260_ = v_as_1235_;
goto v___jp_1259_;
}
else
{
lean_object* v___x_1268_; 
v___x_1268_ = lean_array_fswap(v_as_1235_, v_lo_1236_, v_mid_1252_);
v___y_1260_ = v___x_1268_;
goto v___jp_1259_;
}
v___jp_1253_:
{
lean_object* v___x_1255_; lean_object* v___x_1256_; uint8_t v___x_1257_; 
v___x_1255_ = lean_array_fget_borrowed(v___y_1254_, v_mid_1252_);
v___x_1256_ = lean_array_fget_borrowed(v___y_1254_, v_hi_1237_);
v___x_1257_ = l_Lean_Level_normLt(v___x_1255_, v___x_1256_);
if (v___x_1257_ == 0)
{
lean_dec(v_mid_1252_);
v___y_1239_ = v___y_1254_;
goto v___jp_1238_;
}
else
{
lean_object* v___x_1258_; 
v___x_1258_ = lean_array_fswap(v___y_1254_, v_mid_1252_, v_hi_1237_);
lean_dec(v_mid_1252_);
v___y_1239_ = v___x_1258_;
goto v___jp_1238_;
}
}
v___jp_1259_:
{
lean_object* v___x_1261_; lean_object* v___x_1262_; uint8_t v___x_1263_; 
v___x_1261_ = lean_array_fget_borrowed(v___y_1260_, v_hi_1237_);
v___x_1262_ = lean_array_fget_borrowed(v___y_1260_, v_lo_1236_);
v___x_1263_ = l_Lean_Level_normLt(v___x_1261_, v___x_1262_);
if (v___x_1263_ == 0)
{
v___y_1254_ = v___y_1260_;
goto v___jp_1253_;
}
else
{
lean_object* v___x_1264_; 
v___x_1264_ = lean_array_fswap(v___y_1260_, v_lo_1236_, v_hi_1237_);
v___y_1254_ = v___x_1264_;
goto v___jp_1253_;
}
}
}
v___jp_1238_:
{
lean_object* v_pivot_1240_; lean_object* v___x_1241_; lean_object* v_fst_1242_; lean_object* v_snd_1243_; uint8_t v___x_1244_; 
v_pivot_1240_ = lean_array_fget(v___y_1239_, v_hi_1237_);
lean_inc_n(v_lo_1236_, 2);
v___x_1241_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1_spec__1___redArg(v_hi_1237_, v_pivot_1240_, v___y_1239_, v_lo_1236_, v_lo_1236_);
lean_dec(v_pivot_1240_);
v_fst_1242_ = lean_ctor_get(v___x_1241_, 0);
lean_inc(v_fst_1242_);
v_snd_1243_ = lean_ctor_get(v___x_1241_, 1);
lean_inc(v_snd_1243_);
lean_dec_ref(v___x_1241_);
v___x_1244_ = lean_nat_dec_le(v_hi_1237_, v_fst_1242_);
if (v___x_1244_ == 0)
{
lean_object* v___x_1245_; lean_object* v___x_1246_; lean_object* v___x_1247_; 
v___x_1245_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1___redArg(v_n_1234_, v_snd_1243_, v_lo_1236_, v_fst_1242_);
v___x_1246_ = lean_unsigned_to_nat(1u);
v___x_1247_ = lean_nat_add(v_fst_1242_, v___x_1246_);
lean_dec(v_fst_1242_);
v_as_1235_ = v___x_1245_;
v_lo_1236_ = v___x_1247_;
goto _start;
}
else
{
lean_dec(v_fst_1242_);
lean_dec(v_lo_1236_);
return v_snd_1243_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1___redArg___boxed(lean_object* v_n_1269_, lean_object* v_as_1270_, lean_object* v_lo_1271_, lean_object* v_hi_1272_){
_start:
{
lean_object* v_res_1273_; 
v_res_1273_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1___redArg(v_n_1269_, v_as_1270_, v_lo_1271_, v_hi_1272_);
lean_dec(v_hi_1272_);
lean_dec(v_n_1269_);
return v_res_1273_;
}
}
static lean_object* _init_l_Lean_Level_normalize___closed__3(void){
_start:
{
lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; 
v___x_1278_ = ((lean_object*)(l_Lean_Level_normalize___closed__2));
v___x_1279_ = lean_unsigned_to_nat(11u);
v___x_1280_ = lean_unsigned_to_nat(403u);
v___x_1281_ = ((lean_object*)(l_Lean_Level_normalize___closed__1));
v___x_1282_ = ((lean_object*)(l_Lean_Level_mvarId_x21___closed__0));
v___x_1283_ = l_mkPanicMessageWithDecl(v___x_1282_, v___x_1281_, v___x_1280_, v___x_1279_, v___x_1278_);
return v___x_1283_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_normalize(lean_object* v_l_1284_){
_start:
{
uint8_t v___x_1285_; 
v___x_1285_ = l_Lean_Level_isAlreadyNormalizedCheap(v_l_1284_);
if (v___x_1285_ == 0)
{
lean_object* v_k_1286_; lean_object* v_u_1287_; 
v_k_1286_ = l_Lean_Level_getOffset(v_l_1284_);
v_u_1287_ = l_Lean_Level_getLevelOffset(v_l_1284_);
switch(lean_obj_tag(v_u_1287_))
{
case 2:
{
lean_object* v_a_1288_; lean_object* v_a_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v_lvls_1293_; lean_object* v_lvls_1294_; lean_object* v___x_1295_; lean_object* v___y_1297_; lean_object* v___y_1298_; lean_object* v___y_1305_; lean_object* v___x_1309_; lean_object* v___y_1311_; lean_object* v___y_1312_; uint8_t v___x_1314_; 
v_a_1288_ = lean_ctor_get(v_u_1287_, 0);
lean_inc(v_a_1288_);
v_a_1289_ = lean_ctor_get(v_u_1287_, 1);
lean_inc(v_a_1289_);
lean_dec_ref_known(v_u_1287_, 2);
v___x_1290_ = lean_box(0);
v___x_1291_ = lean_unsigned_to_nat(0u);
v___x_1292_ = ((lean_object*)(l_Lean_Level_normalize___closed__0));
v_lvls_1293_ = l___private_Lean_Level_0__Lean_Level_getMaxArgsAux___at___00Lean_Level_normalize_spec__0(v_a_1288_, v___x_1285_, v___x_1292_);
v_lvls_1294_ = l___private_Lean_Level_0__Lean_Level_getMaxArgsAux___at___00Lean_Level_normalize_spec__0(v_a_1289_, v___x_1285_, v_lvls_1293_);
v___x_1295_ = lean_unsigned_to_nat(1u);
v___x_1309_ = lean_array_get_size(v_lvls_1294_);
v___x_1314_ = lean_nat_dec_eq(v___x_1309_, v___x_1291_);
if (v___x_1314_ == 0)
{
lean_object* v___x_1315_; lean_object* v___y_1317_; uint8_t v___x_1319_; 
v___x_1315_ = lean_nat_sub(v___x_1309_, v___x_1295_);
v___x_1319_ = lean_nat_dec_le(v___x_1291_, v___x_1315_);
if (v___x_1319_ == 0)
{
lean_inc(v___x_1315_);
v___y_1317_ = v___x_1315_;
goto v___jp_1316_;
}
else
{
v___y_1317_ = v___x_1291_;
goto v___jp_1316_;
}
v___jp_1316_:
{
uint8_t v___x_1318_; 
v___x_1318_ = lean_nat_dec_le(v___y_1317_, v___x_1315_);
if (v___x_1318_ == 0)
{
lean_dec(v___x_1315_);
lean_inc(v___y_1317_);
v___y_1311_ = v___y_1317_;
v___y_1312_ = v___y_1317_;
goto v___jp_1310_;
}
else
{
v___y_1311_ = v___y_1317_;
v___y_1312_ = v___x_1315_;
goto v___jp_1310_;
}
}
}
else
{
v___y_1305_ = v_lvls_1294_;
goto v___jp_1304_;
}
v___jp_1296_:
{
lean_object* v_lvl_u2081_1299_; lean_object* v_prev_1300_; lean_object* v_prevK_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; 
v_lvl_u2081_1299_ = lean_array_get_borrowed(v___x_1290_, v___y_1297_, v___y_1298_);
v_prev_1300_ = l_Lean_Level_getLevelOffset(v_lvl_u2081_1299_);
v_prevK_1301_ = l_Lean_Level_getOffset(v_lvl_u2081_1299_);
v___x_1302_ = lean_nat_add(v___y_1298_, v___x_1295_);
lean_dec(v___y_1298_);
v___x_1303_ = l___private_Lean_Level_0__Lean_Level_mkMaxAux(v___y_1297_, v_k_1286_, v___x_1302_, v_prev_1300_, v_prevK_1301_, v___x_1290_);
lean_dec(v_k_1286_);
lean_dec_ref(v___y_1297_);
return v___x_1303_;
}
v___jp_1304_:
{
lean_object* v_firstNonExplicit_1306_; uint8_t v___x_1307_; 
v_firstNonExplicit_1306_ = l___private_Lean_Level_0__Lean_Level_skipExplicit(v___y_1305_, v___x_1291_);
lean_inc(v_firstNonExplicit_1306_);
v___x_1307_ = l___private_Lean_Level_0__Lean_Level_isExplicitSubsumed(v___y_1305_, v_firstNonExplicit_1306_);
if (v___x_1307_ == 0)
{
lean_object* v___x_1308_; 
v___x_1308_ = lean_nat_sub(v_firstNonExplicit_1306_, v___x_1295_);
lean_dec(v_firstNonExplicit_1306_);
v___y_1297_ = v___y_1305_;
v___y_1298_ = v___x_1308_;
goto v___jp_1296_;
}
else
{
v___y_1297_ = v___y_1305_;
v___y_1298_ = v_firstNonExplicit_1306_;
goto v___jp_1296_;
}
}
v___jp_1310_:
{
lean_object* v___x_1313_; 
v___x_1313_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1___redArg(v___x_1309_, v_lvls_1294_, v___y_1311_, v___y_1312_);
lean_dec(v___y_1312_);
v___y_1305_ = v___x_1313_;
goto v___jp_1304_;
}
}
case 3:
{
lean_object* v_a_1320_; lean_object* v_a_1321_; uint8_t v___x_1322_; 
v_a_1320_ = lean_ctor_get(v_u_1287_, 0);
lean_inc(v_a_1320_);
v_a_1321_ = lean_ctor_get(v_u_1287_, 1);
lean_inc(v_a_1321_);
lean_dec_ref_known(v_u_1287_, 2);
v___x_1322_ = l_Lean_Level_isNeverZero(v_a_1321_);
if (v___x_1322_ == 0)
{
lean_object* v_l_u2081_1323_; lean_object* v_l_u2082_1324_; lean_object* v___x_1325_; lean_object* v___x_1326_; 
v_l_u2081_1323_ = l_Lean_Level_normalize(v_a_1320_);
lean_dec(v_a_1320_);
v_l_u2082_1324_ = l_Lean_Level_normalize(v_a_1321_);
lean_dec(v_a_1321_);
v___x_1325_ = l___private_Lean_Level_0__Lean_Level_mkIMaxAux(v_l_u2081_1323_, v_l_u2082_1324_);
v___x_1326_ = l_Lean_Level_addOffsetAux(v_k_1286_, v___x_1325_);
return v___x_1326_;
}
else
{
lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; 
v___x_1327_ = l_Lean_Level_max___override(v_a_1320_, v_a_1321_);
v___x_1328_ = l_Lean_Level_normalize(v___x_1327_);
lean_dec(v___x_1327_);
v___x_1329_ = l_Lean_Level_addOffsetAux(v_k_1286_, v___x_1328_);
return v___x_1329_;
}
}
default: 
{
lean_object* v___x_1330_; lean_object* v___x_1331_; 
lean_dec(v_u_1287_);
lean_dec(v_k_1286_);
v___x_1330_ = lean_obj_once(&l_Lean_Level_normalize___closed__3, &l_Lean_Level_normalize___closed__3_once, _init_l_Lean_Level_normalize___closed__3);
v___x_1331_ = l_panic___at___00Lean_Level_normalize_spec__2(v___x_1330_);
return v___x_1331_;
}
}
}
else
{
lean_inc(v_l_1284_);
return v_l_1284_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_getMaxArgsAux___at___00Lean_Level_normalize_spec__0(lean_object* v_x_1332_, uint8_t v_x_1333_, lean_object* v_x_1334_){
_start:
{
if (lean_obj_tag(v_x_1332_) == 2)
{
lean_object* v_a_1335_; lean_object* v_a_1336_; lean_object* v___x_1337_; 
v_a_1335_ = lean_ctor_get(v_x_1332_, 0);
lean_inc(v_a_1335_);
v_a_1336_ = lean_ctor_get(v_x_1332_, 1);
lean_inc(v_a_1336_);
lean_dec_ref_known(v_x_1332_, 2);
v___x_1337_ = l___private_Lean_Level_0__Lean_Level_getMaxArgsAux___at___00Lean_Level_normalize_spec__0(v_a_1335_, v_x_1333_, v_x_1334_);
v_x_1332_ = v_a_1336_;
v_x_1334_ = v___x_1337_;
goto _start;
}
else
{
if (v_x_1333_ == 0)
{
lean_object* v___x_1339_; uint8_t v___x_1340_; 
v___x_1339_ = l_Lean_Level_normalize(v_x_1332_);
lean_dec(v_x_1332_);
v___x_1340_ = 1;
v_x_1332_ = v___x_1339_;
v_x_1333_ = v___x_1340_;
goto _start;
}
else
{
lean_object* v___x_1342_; 
v___x_1342_ = lean_array_push(v_x_1334_, v_x_1332_);
return v___x_1342_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_getMaxArgsAux___at___00Lean_Level_normalize_spec__0___boxed(lean_object* v_x_1343_, lean_object* v_x_1344_, lean_object* v_x_1345_){
_start:
{
uint8_t v_x_483__boxed_1346_; lean_object* v_res_1347_; 
v_x_483__boxed_1346_ = lean_unbox(v_x_1344_);
v_res_1347_ = l___private_Lean_Level_0__Lean_Level_getMaxArgsAux___at___00Lean_Level_normalize_spec__0(v_x_1343_, v_x_483__boxed_1346_, v_x_1345_);
return v_res_1347_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_normalize___boxed(lean_object* v_l_1348_){
_start:
{
lean_object* v_res_1349_; 
v_res_1349_ = l_Lean_Level_normalize(v_l_1348_);
lean_dec(v_l_1348_);
return v_res_1349_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1(lean_object* v_n_1350_, lean_object* v_as_1351_, lean_object* v_lo_1352_, lean_object* v_hi_1353_, lean_object* v_w_1354_, lean_object* v_hlo_1355_, lean_object* v_hhi_1356_){
_start:
{
lean_object* v___x_1357_; 
v___x_1357_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1___redArg(v_n_1350_, v_as_1351_, v_lo_1352_, v_hi_1353_);
return v___x_1357_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1___boxed(lean_object* v_n_1358_, lean_object* v_as_1359_, lean_object* v_lo_1360_, lean_object* v_hi_1361_, lean_object* v_w_1362_, lean_object* v_hlo_1363_, lean_object* v_hhi_1364_){
_start:
{
lean_object* v_res_1365_; 
v_res_1365_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1(v_n_1358_, v_as_1359_, v_lo_1360_, v_hi_1361_, v_w_1362_, v_hlo_1363_, v_hhi_1364_);
lean_dec(v_hi_1361_);
lean_dec(v_n_1358_);
return v_res_1365_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1_spec__1(lean_object* v_n_1366_, lean_object* v_lo_1367_, lean_object* v_hi_1368_, lean_object* v_hhi_1369_, lean_object* v_pivot_1370_, lean_object* v_as_1371_, lean_object* v_i_1372_, lean_object* v_k_1373_, lean_object* v_ilo_1374_, lean_object* v_ik_1375_, lean_object* v_w_1376_){
_start:
{
lean_object* v___x_1377_; 
v___x_1377_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1_spec__1___redArg(v_hi_1368_, v_pivot_1370_, v_as_1371_, v_i_1372_, v_k_1373_);
return v___x_1377_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1_spec__1___boxed(lean_object* v_n_1378_, lean_object* v_lo_1379_, lean_object* v_hi_1380_, lean_object* v_hhi_1381_, lean_object* v_pivot_1382_, lean_object* v_as_1383_, lean_object* v_i_1384_, lean_object* v_k_1385_, lean_object* v_ilo_1386_, lean_object* v_ik_1387_, lean_object* v_w_1388_){
_start:
{
lean_object* v_res_1389_; 
v_res_1389_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1_spec__1(v_n_1378_, v_lo_1379_, v_hi_1380_, v_hhi_1381_, v_pivot_1382_, v_as_1383_, v_i_1384_, v_k_1385_, v_ilo_1386_, v_ik_1387_, v_w_1388_);
lean_dec(v_pivot_1382_);
lean_dec(v_hi_1380_);
lean_dec(v_lo_1379_);
lean_dec(v_n_1378_);
return v_res_1389_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_instBEqVarNode_beq(lean_object* v_x_1392_, lean_object* v_x_1393_){
_start:
{
lean_object* v_var_1394_; lean_object* v_offset_1395_; lean_object* v_var_1396_; lean_object* v_offset_1397_; uint8_t v___x_1398_; 
v_var_1394_ = lean_ctor_get(v_x_1392_, 0);
v_offset_1395_ = lean_ctor_get(v_x_1392_, 1);
v_var_1396_ = lean_ctor_get(v_x_1393_, 0);
v_offset_1397_ = lean_ctor_get(v_x_1393_, 1);
v___x_1398_ = lean_name_eq(v_var_1394_, v_var_1396_);
if (v___x_1398_ == 0)
{
return v___x_1398_;
}
else
{
uint8_t v___x_1399_; 
v___x_1399_ = lean_nat_dec_eq(v_offset_1395_, v_offset_1397_);
return v___x_1399_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instBEqVarNode_beq___boxed(lean_object* v_x_1400_, lean_object* v_x_1401_){
_start:
{
uint8_t v_res_1402_; lean_object* v_r_1403_; 
v_res_1402_ = l_Lean_Level_Canonical_instBEqVarNode_beq(v_x_1400_, v_x_1401_);
lean_dec_ref(v_x_1401_);
lean_dec_ref(v_x_1400_);
v_r_1403_ = lean_box(v_res_1402_);
return v_r_1403_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_instOrdVarNode_ord(lean_object* v_x_1406_, lean_object* v_x_1407_){
_start:
{
lean_object* v_var_1408_; lean_object* v_offset_1409_; lean_object* v_var_1410_; lean_object* v_offset_1411_; uint8_t v___x_1412_; 
v_var_1408_ = lean_ctor_get(v_x_1406_, 0);
v_offset_1409_ = lean_ctor_get(v_x_1406_, 1);
v_var_1410_ = lean_ctor_get(v_x_1407_, 0);
v_offset_1411_ = lean_ctor_get(v_x_1407_, 1);
v___x_1412_ = l_Lean_Name_cmp(v_var_1408_, v_var_1410_);
if (v___x_1412_ == 1)
{
uint8_t v___x_1413_; 
v___x_1413_ = lean_nat_dec_lt(v_offset_1409_, v_offset_1411_);
if (v___x_1413_ == 0)
{
uint8_t v___x_1414_; 
v___x_1414_ = lean_nat_dec_eq(v_offset_1409_, v_offset_1411_);
if (v___x_1414_ == 0)
{
uint8_t v___x_1415_; 
v___x_1415_ = 2;
return v___x_1415_;
}
else
{
return v___x_1412_;
}
}
else
{
uint8_t v___x_1416_; 
v___x_1416_ = 0;
return v___x_1416_;
}
}
else
{
return v___x_1412_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instOrdVarNode_ord___boxed(lean_object* v_x_1417_, lean_object* v_x_1418_){
_start:
{
uint8_t v_res_1419_; lean_object* v_r_1420_; 
v_res_1419_ = l_Lean_Level_Canonical_instOrdVarNode_ord(v_x_1417_, v_x_1418_);
lean_dec_ref(v_x_1418_);
lean_dec_ref(v_x_1417_);
v_r_1420_ = lean_box(v_res_1419_);
return v_r_1420_;
}
}
static lean_object* _init_l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__4(void){
_start:
{
lean_object* v___x_1432_; lean_object* v___x_1433_; 
v___x_1432_ = lean_unsigned_to_nat(7u);
v___x_1433_ = lean_nat_to_int(v___x_1432_);
return v___x_1433_;
}
}
static lean_object* _init_l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__9(void){
_start:
{
lean_object* v___x_1440_; lean_object* v___x_1441_; 
v___x_1440_ = lean_unsigned_to_nat(10u);
v___x_1441_ = lean_nat_to_int(v___x_1440_);
return v___x_1441_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instReprVarNode_repr___redArg(lean_object* v_x_1442_){
_start:
{
lean_object* v_var_1443_; lean_object* v_offset_1444_; lean_object* v___x_1446_; uint8_t v_isShared_1447_; uint8_t v_isSharedCheck_1479_; 
v_var_1443_ = lean_ctor_get(v_x_1442_, 0);
v_offset_1444_ = lean_ctor_get(v_x_1442_, 1);
v_isSharedCheck_1479_ = !lean_is_exclusive(v_x_1442_);
if (v_isSharedCheck_1479_ == 0)
{
v___x_1446_ = v_x_1442_;
v_isShared_1447_ = v_isSharedCheck_1479_;
goto v_resetjp_1445_;
}
else
{
lean_inc(v_offset_1444_);
lean_inc(v_var_1443_);
lean_dec(v_x_1442_);
v___x_1446_ = lean_box(0);
v_isShared_1447_ = v_isSharedCheck_1479_;
goto v_resetjp_1445_;
}
v_resetjp_1445_:
{
lean_object* v___x_1448_; lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v___x_1451_; lean_object* v___x_1452_; lean_object* v___x_1454_; 
v___x_1448_ = ((lean_object*)(l_Lean_instReprLevelMVarId_repr___redArg___closed__5));
v___x_1449_ = ((lean_object*)(l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__3));
v___x_1450_ = lean_obj_once(&l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__4, &l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__4_once, _init_l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__4);
v___x_1451_ = lean_unsigned_to_nat(0u);
v___x_1452_ = l_Lean_Name_reprPrec(v_var_1443_, v___x_1451_);
if (v_isShared_1447_ == 0)
{
lean_ctor_set_tag(v___x_1446_, 4);
lean_ctor_set(v___x_1446_, 1, v___x_1452_);
lean_ctor_set(v___x_1446_, 0, v___x_1450_);
v___x_1454_ = v___x_1446_;
goto v_reusejp_1453_;
}
else
{
lean_object* v_reuseFailAlloc_1478_; 
v_reuseFailAlloc_1478_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1478_, 0, v___x_1450_);
lean_ctor_set(v_reuseFailAlloc_1478_, 1, v___x_1452_);
v___x_1454_ = v_reuseFailAlloc_1478_;
goto v_reusejp_1453_;
}
v_reusejp_1453_:
{
uint8_t v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; lean_object* v___x_1459_; lean_object* v___x_1460_; lean_object* v___x_1461_; lean_object* v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; lean_object* v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; lean_object* v___x_1477_; 
v___x_1455_ = 0;
v___x_1456_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1456_, 0, v___x_1454_);
lean_ctor_set_uint8(v___x_1456_, sizeof(void*)*1, v___x_1455_);
v___x_1457_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1457_, 0, v___x_1449_);
lean_ctor_set(v___x_1457_, 1, v___x_1456_);
v___x_1458_ = ((lean_object*)(l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__6));
v___x_1459_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1459_, 0, v___x_1457_);
lean_ctor_set(v___x_1459_, 1, v___x_1458_);
v___x_1460_ = lean_box(1);
v___x_1461_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1461_, 0, v___x_1459_);
lean_ctor_set(v___x_1461_, 1, v___x_1460_);
v___x_1462_ = ((lean_object*)(l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__8));
v___x_1463_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1463_, 0, v___x_1461_);
lean_ctor_set(v___x_1463_, 1, v___x_1462_);
v___x_1464_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1464_, 0, v___x_1463_);
lean_ctor_set(v___x_1464_, 1, v___x_1448_);
v___x_1465_ = lean_obj_once(&l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__9, &l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__9_once, _init_l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__9);
v___x_1466_ = l_Nat_reprFast(v_offset_1444_);
lean_dec(v_offset_1444_);
v___x_1467_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1467_, 0, v___x_1466_);
v___x_1468_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1468_, 0, v___x_1465_);
lean_ctor_set(v___x_1468_, 1, v___x_1467_);
v___x_1469_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1469_, 0, v___x_1468_);
lean_ctor_set_uint8(v___x_1469_, sizeof(void*)*1, v___x_1455_);
v___x_1470_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1470_, 0, v___x_1464_);
lean_ctor_set(v___x_1470_, 1, v___x_1469_);
v___x_1471_ = lean_obj_once(&l_Lean_instReprLevelMVarId_repr___redArg___closed__10, &l_Lean_instReprLevelMVarId_repr___redArg___closed__10_once, _init_l_Lean_instReprLevelMVarId_repr___redArg___closed__10);
v___x_1472_ = ((lean_object*)(l_Lean_instReprLevelMVarId_repr___redArg___closed__11));
v___x_1473_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1473_, 0, v___x_1472_);
lean_ctor_set(v___x_1473_, 1, v___x_1470_);
v___x_1474_ = ((lean_object*)(l_Lean_instReprLevelMVarId_repr___redArg___closed__12));
v___x_1475_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1475_, 0, v___x_1473_);
lean_ctor_set(v___x_1475_, 1, v___x_1474_);
v___x_1476_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1476_, 0, v___x_1471_);
lean_ctor_set(v___x_1476_, 1, v___x_1475_);
v___x_1477_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1477_, 0, v___x_1476_);
lean_ctor_set_uint8(v___x_1477_, sizeof(void*)*1, v___x_1455_);
return v___x_1477_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instReprVarNode_repr(lean_object* v_x_1480_, lean_object* v_prec_1481_){
_start:
{
lean_object* v___x_1482_; 
v___x_1482_ = l_Lean_Level_Canonical_instReprVarNode_repr___redArg(v_x_1480_);
return v___x_1482_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instReprVarNode_repr___boxed(lean_object* v_x_1483_, lean_object* v_prec_1484_){
_start:
{
lean_object* v_res_1485_; 
v_res_1485_ = l_Lean_Level_Canonical_instReprVarNode_repr(v_x_1483_, v_prec_1484_);
lean_dec(v_prec_1484_);
return v_res_1485_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0_spec__0_spec__1_spec__2(lean_object* v_x_1488_, lean_object* v_x_1489_, lean_object* v_x_1490_){
_start:
{
if (lean_obj_tag(v_x_1490_) == 0)
{
lean_dec(v_x_1488_);
return v_x_1489_;
}
else
{
lean_object* v_head_1491_; lean_object* v_tail_1492_; lean_object* v___x_1494_; uint8_t v_isShared_1495_; uint8_t v_isSharedCheck_1502_; 
v_head_1491_ = lean_ctor_get(v_x_1490_, 0);
v_tail_1492_ = lean_ctor_get(v_x_1490_, 1);
v_isSharedCheck_1502_ = !lean_is_exclusive(v_x_1490_);
if (v_isSharedCheck_1502_ == 0)
{
v___x_1494_ = v_x_1490_;
v_isShared_1495_ = v_isSharedCheck_1502_;
goto v_resetjp_1493_;
}
else
{
lean_inc(v_tail_1492_);
lean_inc(v_head_1491_);
lean_dec(v_x_1490_);
v___x_1494_ = lean_box(0);
v_isShared_1495_ = v_isSharedCheck_1502_;
goto v_resetjp_1493_;
}
v_resetjp_1493_:
{
lean_object* v___x_1497_; 
lean_inc(v_x_1488_);
if (v_isShared_1495_ == 0)
{
lean_ctor_set_tag(v___x_1494_, 5);
lean_ctor_set(v___x_1494_, 1, v_x_1488_);
lean_ctor_set(v___x_1494_, 0, v_x_1489_);
v___x_1497_ = v___x_1494_;
goto v_reusejp_1496_;
}
else
{
lean_object* v_reuseFailAlloc_1501_; 
v_reuseFailAlloc_1501_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1501_, 0, v_x_1489_);
lean_ctor_set(v_reuseFailAlloc_1501_, 1, v_x_1488_);
v___x_1497_ = v_reuseFailAlloc_1501_;
goto v_reusejp_1496_;
}
v_reusejp_1496_:
{
lean_object* v___x_1498_; lean_object* v___x_1499_; 
v___x_1498_ = l_Lean_Level_Canonical_instReprVarNode_repr___redArg(v_head_1491_);
v___x_1499_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1499_, 0, v___x_1497_);
lean_ctor_set(v___x_1499_, 1, v___x_1498_);
v_x_1489_ = v___x_1499_;
v_x_1490_ = v_tail_1492_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0_spec__0_spec__1(lean_object* v_x_1503_, lean_object* v_x_1504_, lean_object* v_x_1505_){
_start:
{
if (lean_obj_tag(v_x_1505_) == 0)
{
lean_dec(v_x_1503_);
return v_x_1504_;
}
else
{
lean_object* v_head_1506_; lean_object* v_tail_1507_; lean_object* v___x_1509_; uint8_t v_isShared_1510_; uint8_t v_isSharedCheck_1517_; 
v_head_1506_ = lean_ctor_get(v_x_1505_, 0);
v_tail_1507_ = lean_ctor_get(v_x_1505_, 1);
v_isSharedCheck_1517_ = !lean_is_exclusive(v_x_1505_);
if (v_isSharedCheck_1517_ == 0)
{
v___x_1509_ = v_x_1505_;
v_isShared_1510_ = v_isSharedCheck_1517_;
goto v_resetjp_1508_;
}
else
{
lean_inc(v_tail_1507_);
lean_inc(v_head_1506_);
lean_dec(v_x_1505_);
v___x_1509_ = lean_box(0);
v_isShared_1510_ = v_isSharedCheck_1517_;
goto v_resetjp_1508_;
}
v_resetjp_1508_:
{
lean_object* v___x_1512_; 
lean_inc(v_x_1503_);
if (v_isShared_1510_ == 0)
{
lean_ctor_set_tag(v___x_1509_, 5);
lean_ctor_set(v___x_1509_, 1, v_x_1503_);
lean_ctor_set(v___x_1509_, 0, v_x_1504_);
v___x_1512_ = v___x_1509_;
goto v_reusejp_1511_;
}
else
{
lean_object* v_reuseFailAlloc_1516_; 
v_reuseFailAlloc_1516_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1516_, 0, v_x_1504_);
lean_ctor_set(v_reuseFailAlloc_1516_, 1, v_x_1503_);
v___x_1512_ = v_reuseFailAlloc_1516_;
goto v_reusejp_1511_;
}
v_reusejp_1511_:
{
lean_object* v___x_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; 
v___x_1513_ = l_Lean_Level_Canonical_instReprVarNode_repr___redArg(v_head_1506_);
v___x_1514_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1514_, 0, v___x_1512_);
lean_ctor_set(v___x_1514_, 1, v___x_1513_);
v___x_1515_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0_spec__0_spec__1_spec__2(v_x_1503_, v___x_1514_, v_tail_1507_);
return v___x_1515_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0_spec__0(lean_object* v_x_1518_, lean_object* v_x_1519_){
_start:
{
if (lean_obj_tag(v_x_1518_) == 0)
{
lean_object* v___x_1520_; 
lean_dec(v_x_1519_);
v___x_1520_ = lean_box(0);
return v___x_1520_;
}
else
{
lean_object* v_tail_1521_; 
v_tail_1521_ = lean_ctor_get(v_x_1518_, 1);
if (lean_obj_tag(v_tail_1521_) == 0)
{
lean_object* v_head_1522_; lean_object* v___x_1523_; 
lean_dec(v_x_1519_);
v_head_1522_ = lean_ctor_get(v_x_1518_, 0);
lean_inc(v_head_1522_);
lean_dec_ref_known(v_x_1518_, 2);
v___x_1523_ = l_Lean_Level_Canonical_instReprVarNode_repr___redArg(v_head_1522_);
return v___x_1523_;
}
else
{
lean_object* v_head_1524_; lean_object* v___x_1525_; lean_object* v___x_1526_; 
lean_inc(v_tail_1521_);
v_head_1524_ = lean_ctor_get(v_x_1518_, 0);
lean_inc(v_head_1524_);
lean_dec_ref_known(v_x_1518_, 2);
v___x_1525_ = l_Lean_Level_Canonical_instReprVarNode_repr___redArg(v_head_1524_);
v___x_1526_ = l_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0_spec__0_spec__1(v_x_1519_, v___x_1525_, v_tail_1521_);
return v___x_1526_;
}
}
}
}
static lean_object* _init_l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__5(void){
_start:
{
lean_object* v___x_1535_; lean_object* v___x_1536_; 
v___x_1535_ = ((lean_object*)(l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__2));
v___x_1536_ = lean_string_length(v___x_1535_);
return v___x_1536_;
}
}
static lean_object* _init_l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__6(void){
_start:
{
lean_object* v___x_1537_; lean_object* v___x_1538_; 
v___x_1537_ = lean_obj_once(&l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__5, &l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__5_once, _init_l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__5);
v___x_1538_ = lean_nat_to_int(v___x_1537_);
return v___x_1538_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg(lean_object* v_a_1543_){
_start:
{
if (lean_obj_tag(v_a_1543_) == 0)
{
lean_object* v___x_1544_; 
v___x_1544_ = ((lean_object*)(l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__1));
return v___x_1544_;
}
else
{
lean_object* v___x_1545_; lean_object* v___x_1546_; lean_object* v___x_1547_; lean_object* v___x_1548_; lean_object* v___x_1549_; lean_object* v___x_1550_; lean_object* v___x_1551_; lean_object* v___x_1552_; uint8_t v___x_1553_; lean_object* v___x_1554_; 
v___x_1545_ = ((lean_object*)(l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__3));
v___x_1546_ = l_Std_Format_joinSep___at___00List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0_spec__0(v_a_1543_, v___x_1545_);
v___x_1547_ = lean_obj_once(&l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__6, &l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__6_once, _init_l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__6);
v___x_1548_ = ((lean_object*)(l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__7));
v___x_1549_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1549_, 0, v___x_1548_);
lean_ctor_set(v___x_1549_, 1, v___x_1546_);
v___x_1550_ = ((lean_object*)(l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__8));
v___x_1551_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1551_, 0, v___x_1549_);
lean_ctor_set(v___x_1551_, 1, v___x_1550_);
v___x_1552_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1552_, 0, v___x_1547_);
lean_ctor_set(v___x_1552_, 1, v___x_1551_);
v___x_1553_ = 0;
v___x_1554_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1554_, 0, v___x_1552_);
lean_ctor_set_uint8(v___x_1554_, sizeof(void*)*1, v___x_1553_);
return v___x_1554_;
}
}
}
static lean_object* _init_l_Lean_Level_Canonical_instReprNode_repr___redArg___closed__4(void){
_start:
{
lean_object* v___x_1564_; lean_object* v___x_1565_; 
v___x_1564_ = lean_unsigned_to_nat(9u);
v___x_1565_ = lean_nat_to_int(v___x_1564_);
return v___x_1565_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instReprNode_repr___redArg(lean_object* v_x_1566_){
_start:
{
lean_object* v_const_1567_; lean_object* v_var_1568_; lean_object* v___x_1570_; uint8_t v_isShared_1571_; uint8_t v_isSharedCheck_1602_; 
v_const_1567_ = lean_ctor_get(v_x_1566_, 0);
v_var_1568_ = lean_ctor_get(v_x_1566_, 1);
v_isSharedCheck_1602_ = !lean_is_exclusive(v_x_1566_);
if (v_isSharedCheck_1602_ == 0)
{
v___x_1570_ = v_x_1566_;
v_isShared_1571_ = v_isSharedCheck_1602_;
goto v_resetjp_1569_;
}
else
{
lean_inc(v_var_1568_);
lean_inc(v_const_1567_);
lean_dec(v_x_1566_);
v___x_1570_ = lean_box(0);
v_isShared_1571_ = v_isSharedCheck_1602_;
goto v_resetjp_1569_;
}
v_resetjp_1569_:
{
lean_object* v___x_1572_; lean_object* v___x_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; lean_object* v___x_1576_; lean_object* v___x_1578_; 
v___x_1572_ = ((lean_object*)(l_Lean_instReprLevelMVarId_repr___redArg___closed__5));
v___x_1573_ = ((lean_object*)(l_Lean_Level_Canonical_instReprNode_repr___redArg___closed__3));
v___x_1574_ = lean_obj_once(&l_Lean_Level_Canonical_instReprNode_repr___redArg___closed__4, &l_Lean_Level_Canonical_instReprNode_repr___redArg___closed__4_once, _init_l_Lean_Level_Canonical_instReprNode_repr___redArg___closed__4);
v___x_1575_ = l_Nat_reprFast(v_const_1567_);
lean_dec(v_const_1567_);
v___x_1576_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1576_, 0, v___x_1575_);
if (v_isShared_1571_ == 0)
{
lean_ctor_set_tag(v___x_1570_, 4);
lean_ctor_set(v___x_1570_, 1, v___x_1576_);
lean_ctor_set(v___x_1570_, 0, v___x_1574_);
v___x_1578_ = v___x_1570_;
goto v_reusejp_1577_;
}
else
{
lean_object* v_reuseFailAlloc_1601_; 
v_reuseFailAlloc_1601_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1601_, 0, v___x_1574_);
lean_ctor_set(v_reuseFailAlloc_1601_, 1, v___x_1576_);
v___x_1578_ = v_reuseFailAlloc_1601_;
goto v_reusejp_1577_;
}
v_reusejp_1577_:
{
uint8_t v___x_1579_; lean_object* v___x_1580_; lean_object* v___x_1581_; lean_object* v___x_1582_; lean_object* v___x_1583_; lean_object* v___x_1584_; lean_object* v___x_1585_; lean_object* v___x_1586_; lean_object* v___x_1587_; lean_object* v___x_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; lean_object* v___x_1593_; lean_object* v___x_1594_; lean_object* v___x_1595_; lean_object* v___x_1596_; lean_object* v___x_1597_; lean_object* v___x_1598_; lean_object* v___x_1599_; lean_object* v___x_1600_; 
v___x_1579_ = 0;
v___x_1580_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1580_, 0, v___x_1578_);
lean_ctor_set_uint8(v___x_1580_, sizeof(void*)*1, v___x_1579_);
v___x_1581_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1581_, 0, v___x_1573_);
lean_ctor_set(v___x_1581_, 1, v___x_1580_);
v___x_1582_ = ((lean_object*)(l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__6));
v___x_1583_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1583_, 0, v___x_1581_);
lean_ctor_set(v___x_1583_, 1, v___x_1582_);
v___x_1584_ = lean_box(1);
v___x_1585_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1585_, 0, v___x_1583_);
lean_ctor_set(v___x_1585_, 1, v___x_1584_);
v___x_1586_ = ((lean_object*)(l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__1));
v___x_1587_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1587_, 0, v___x_1585_);
lean_ctor_set(v___x_1587_, 1, v___x_1586_);
v___x_1588_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1588_, 0, v___x_1587_);
lean_ctor_set(v___x_1588_, 1, v___x_1572_);
v___x_1589_ = lean_obj_once(&l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__4, &l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__4_once, _init_l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__4);
v___x_1590_ = l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg(v_var_1568_);
v___x_1591_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1591_, 0, v___x_1589_);
lean_ctor_set(v___x_1591_, 1, v___x_1590_);
v___x_1592_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1592_, 0, v___x_1591_);
lean_ctor_set_uint8(v___x_1592_, sizeof(void*)*1, v___x_1579_);
v___x_1593_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1593_, 0, v___x_1588_);
lean_ctor_set(v___x_1593_, 1, v___x_1592_);
v___x_1594_ = lean_obj_once(&l_Lean_instReprLevelMVarId_repr___redArg___closed__10, &l_Lean_instReprLevelMVarId_repr___redArg___closed__10_once, _init_l_Lean_instReprLevelMVarId_repr___redArg___closed__10);
v___x_1595_ = ((lean_object*)(l_Lean_instReprLevelMVarId_repr___redArg___closed__11));
v___x_1596_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1596_, 0, v___x_1595_);
lean_ctor_set(v___x_1596_, 1, v___x_1593_);
v___x_1597_ = ((lean_object*)(l_Lean_instReprLevelMVarId_repr___redArg___closed__12));
v___x_1598_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1598_, 0, v___x_1596_);
lean_ctor_set(v___x_1598_, 1, v___x_1597_);
v___x_1599_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1599_, 0, v___x_1594_);
lean_ctor_set(v___x_1599_, 1, v___x_1598_);
v___x_1600_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1600_, 0, v___x_1599_);
lean_ctor_set_uint8(v___x_1600_, sizeof(void*)*1, v___x_1579_);
return v___x_1600_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instReprNode_repr(lean_object* v_x_1603_, lean_object* v_prec_1604_){
_start:
{
lean_object* v___x_1605_; 
v___x_1605_ = l_Lean_Level_Canonical_instReprNode_repr___redArg(v_x_1603_);
return v___x_1605_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instReprNode_repr___boxed(lean_object* v_x_1606_, lean_object* v_prec_1607_){
_start:
{
lean_object* v_res_1608_; 
v_res_1608_ = l_Lean_Level_Canonical_instReprNode_repr(v_x_1606_, v_prec_1607_);
lean_dec(v_prec_1607_);
return v_res_1608_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0(lean_object* v_a_1609_, lean_object* v_n_1610_){
_start:
{
lean_object* v___x_1611_; 
v___x_1611_ = l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg(v_a_1609_);
return v___x_1611_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___boxed(lean_object* v_a_1612_, lean_object* v_n_1613_){
_start:
{
lean_object* v_res_1614_; 
v_res_1614_ = l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0(v_a_1612_, v_n_1613_);
lean_dec(v_n_1613_);
return v_res_1614_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_instBEqNode___lam__0(lean_object* v___x_1622_, lean_object* v_n_u2081_1623_, lean_object* v_n_u2082_1624_){
_start:
{
lean_object* v_const_1625_; lean_object* v_var_1626_; lean_object* v_const_1627_; lean_object* v_var_1628_; uint8_t v___x_1629_; 
v_const_1625_ = lean_ctor_get(v_n_u2081_1623_, 0);
lean_inc(v_const_1625_);
v_var_1626_ = lean_ctor_get(v_n_u2081_1623_, 1);
lean_inc(v_var_1626_);
lean_dec_ref(v_n_u2081_1623_);
v_const_1627_ = lean_ctor_get(v_n_u2082_1624_, 0);
lean_inc(v_const_1627_);
v_var_1628_ = lean_ctor_get(v_n_u2082_1624_, 1);
lean_inc(v_var_1628_);
lean_dec_ref(v_n_u2082_1624_);
v___x_1629_ = lean_nat_dec_eq(v_const_1625_, v_const_1627_);
lean_dec(v_const_1627_);
lean_dec(v_const_1625_);
if (v___x_1629_ == 0)
{
lean_dec(v_var_1628_);
lean_dec(v_var_1626_);
lean_dec_ref(v___x_1622_);
return v___x_1629_;
}
else
{
uint8_t v___x_1630_; 
v___x_1630_ = l_List_beq___redArg(v___x_1622_, v_var_1626_, v_var_1628_);
return v___x_1630_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instBEqNode___lam__0___boxed(lean_object* v___x_1631_, lean_object* v_n_u2081_1632_, lean_object* v_n_u2082_1633_){
_start:
{
uint8_t v_res_1634_; lean_object* v_r_1635_; 
v_res_1634_ = l_Lean_Level_Canonical_instBEqNode___lam__0(v___x_1631_, v_n_u2081_1632_, v_n_u2082_1633_);
v_r_1635_ = lean_box(v_res_1634_);
return v_r_1635_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_instOrdNode___lam__0(lean_object* v_n_u2081_1639_, lean_object* v_n_u2082_1640_){
_start:
{
lean_object* v_const_1641_; lean_object* v_var_1642_; lean_object* v_const_1643_; lean_object* v_var_1644_; uint8_t v___x_1645_; 
v_const_1641_ = lean_ctor_get(v_n_u2081_1639_, 0);
lean_inc(v_const_1641_);
v_var_1642_ = lean_ctor_get(v_n_u2081_1639_, 1);
lean_inc(v_var_1642_);
lean_dec_ref(v_n_u2081_1639_);
v_const_1643_ = lean_ctor_get(v_n_u2082_1640_, 0);
lean_inc(v_const_1643_);
v_var_1644_ = lean_ctor_get(v_n_u2082_1640_, 1);
lean_inc(v_var_1644_);
lean_dec_ref(v_n_u2082_1640_);
v___x_1645_ = lean_nat_dec_lt(v_const_1641_, v_const_1643_);
if (v___x_1645_ == 0)
{
uint8_t v___x_1646_; 
v___x_1646_ = lean_nat_dec_eq(v_const_1641_, v_const_1643_);
lean_dec(v_const_1643_);
lean_dec(v_const_1641_);
if (v___x_1646_ == 0)
{
uint8_t v___x_1647_; 
lean_dec(v_var_1644_);
lean_dec(v_var_1642_);
v___x_1647_ = 2;
return v___x_1647_;
}
else
{
lean_object* v___x_1648_; uint8_t v___x_1649_; 
v___x_1648_ = ((lean_object*)(l_Lean_Level_Canonical_instOrdVarNode___closed__0));
v___x_1649_ = l_List_compareLex___redArg(v___x_1648_, v_var_1642_, v_var_1644_);
return v___x_1649_;
}
}
else
{
uint8_t v___x_1650_; 
lean_dec(v_var_1644_);
lean_dec(v_const_1643_);
lean_dec(v_var_1642_);
lean_dec(v_const_1641_);
v___x_1650_ = 0;
return v___x_1650_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instOrdNode___lam__0___boxed(lean_object* v_n_u2081_1651_, lean_object* v_n_u2082_1652_){
_start:
{
uint8_t v_res_1653_; lean_object* v_r_1654_; 
v_res_1653_ = l_Lean_Level_Canonical_instOrdNode___lam__0(v_n_u2081_1651_, v_n_u2082_1652_);
v_r_1654_ = lean_box(v_res_1653_);
return v_r_1654_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_Node_isEmpty(lean_object* v_n_1657_){
_start:
{
lean_object* v_const_1658_; lean_object* v_var_1659_; lean_object* v___x_1660_; uint8_t v___x_1661_; 
v_const_1658_ = lean_ctor_get(v_n_1657_, 0);
v_var_1659_ = lean_ctor_get(v_n_1657_, 1);
v___x_1660_ = lean_unsigned_to_nat(0u);
v___x_1661_ = lean_nat_dec_eq(v_const_1658_, v___x_1660_);
if (v___x_1661_ == 0)
{
return v___x_1661_;
}
else
{
uint8_t v___x_1662_; 
v___x_1662_ = l_List_isEmpty___redArg(v_var_1659_);
return v___x_1662_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_Node_isEmpty___boxed(lean_object* v_n_1663_){
_start:
{
uint8_t v_res_1664_; lean_object* v_r_1665_; 
v_res_1664_ = l_Lean_Level_Canonical_Node_isEmpty(v_n_1663_);
lean_dec_ref(v_n_1663_);
v_r_1665_ = lean_box(v_res_1664_);
return v_r_1665_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_subset___redArg(lean_object* v_cmp_1666_, lean_object* v_x_1667_, lean_object* v_x_1668_){
_start:
{
if (lean_obj_tag(v_x_1667_) == 0)
{
uint8_t v___x_1669_; 
lean_dec(v_x_1668_);
lean_dec_ref(v_cmp_1666_);
v___x_1669_ = 1;
return v___x_1669_;
}
else
{
if (lean_obj_tag(v_x_1668_) == 0)
{
uint8_t v___x_1670_; 
lean_dec_ref_known(v_x_1667_, 2);
lean_dec_ref(v_cmp_1666_);
v___x_1670_ = 0;
return v___x_1670_;
}
else
{
lean_object* v_head_1671_; lean_object* v_tail_1672_; lean_object* v_head_1673_; lean_object* v_tail_1674_; lean_object* v___x_1675_; uint8_t v___x_1676_; 
v_head_1671_ = lean_ctor_get(v_x_1667_, 0);
v_tail_1672_ = lean_ctor_get(v_x_1667_, 1);
v_head_1673_ = lean_ctor_get(v_x_1668_, 0);
lean_inc(v_head_1673_);
v_tail_1674_ = lean_ctor_get(v_x_1668_, 1);
lean_inc(v_tail_1674_);
lean_dec_ref_known(v_x_1668_, 2);
lean_inc_ref(v_cmp_1666_);
lean_inc(v_head_1671_);
v___x_1675_ = lean_apply_2(v_cmp_1666_, v_head_1671_, v_head_1673_);
v___x_1676_ = lean_unbox(v___x_1675_);
switch(v___x_1676_)
{
case 0:
{
uint8_t v___x_1677_; 
lean_dec(v_tail_1674_);
lean_dec_ref_known(v_x_1667_, 2);
lean_dec_ref(v_cmp_1666_);
v___x_1677_ = 0;
return v___x_1677_;
}
case 1:
{
lean_inc(v_tail_1672_);
lean_dec_ref_known(v_x_1667_, 2);
v_x_1667_ = v_tail_1672_;
v_x_1668_ = v_tail_1674_;
goto _start;
}
default: 
{
v_x_1668_ = v_tail_1674_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_subset___redArg___boxed(lean_object* v_cmp_1680_, lean_object* v_x_1681_, lean_object* v_x_1682_){
_start:
{
uint8_t v_res_1683_; lean_object* v_r_1684_; 
v_res_1683_ = l_Lean_Level_Canonical_subset___redArg(v_cmp_1680_, v_x_1681_, v_x_1682_);
v_r_1684_ = lean_box(v_res_1683_);
return v_r_1684_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_subset(lean_object* v_00_u03b1_1685_, lean_object* v_cmp_1686_, lean_object* v_x_1687_, lean_object* v_x_1688_){
_start:
{
uint8_t v___x_1689_; 
v___x_1689_ = l_Lean_Level_Canonical_subset___redArg(v_cmp_1686_, v_x_1687_, v_x_1688_);
return v___x_1689_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_subset___boxed(lean_object* v_00_u03b1_1690_, lean_object* v_cmp_1691_, lean_object* v_x_1692_, lean_object* v_x_1693_){
_start:
{
uint8_t v_res_1694_; lean_object* v_r_1695_; 
v_res_1694_ = l_Lean_Level_Canonical_subset(v_00_u03b1_1690_, v_cmp_1691_, v_x_1692_, v_x_1693_);
v_r_1695_ = lean_box(v_res_1694_);
return v_r_1695_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_orderedInsert___redArg(lean_object* v_cmp_1696_, lean_object* v_a_1697_, lean_object* v_x_1698_){
_start:
{
if (lean_obj_tag(v_x_1698_) == 0)
{
lean_object* v___x_1699_; lean_object* v___x_1700_; 
lean_dec_ref(v_cmp_1696_);
v___x_1699_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1699_, 0, v_a_1697_);
lean_ctor_set(v___x_1699_, 1, v_x_1698_);
v___x_1700_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1700_, 0, v___x_1699_);
return v___x_1700_;
}
else
{
lean_object* v_head_1701_; lean_object* v_tail_1702_; lean_object* v___x_1703_; uint8_t v___x_1704_; 
v_head_1701_ = lean_ctor_get(v_x_1698_, 0);
v_tail_1702_ = lean_ctor_get(v_x_1698_, 1);
lean_inc_ref(v_cmp_1696_);
lean_inc(v_head_1701_);
lean_inc(v_a_1697_);
v___x_1703_ = lean_apply_2(v_cmp_1696_, v_a_1697_, v_head_1701_);
v___x_1704_ = lean_unbox(v___x_1703_);
switch(v___x_1704_)
{
case 0:
{
lean_object* v___x_1705_; lean_object* v___x_1706_; 
lean_dec_ref(v_cmp_1696_);
v___x_1705_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1705_, 0, v_a_1697_);
lean_ctor_set(v___x_1705_, 1, v_x_1698_);
v___x_1706_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1706_, 0, v___x_1705_);
return v___x_1706_;
}
case 1:
{
lean_object* v___x_1707_; 
lean_dec_ref_known(v_x_1698_, 2);
lean_dec(v_a_1697_);
lean_dec_ref(v_cmp_1696_);
v___x_1707_ = lean_box(0);
return v___x_1707_;
}
default: 
{
lean_object* v___x_1709_; uint8_t v_isShared_1710_; uint8_t v_isSharedCheck_1723_; 
lean_inc(v_tail_1702_);
lean_inc(v_head_1701_);
v_isSharedCheck_1723_ = !lean_is_exclusive(v_x_1698_);
if (v_isSharedCheck_1723_ == 0)
{
lean_object* v_unused_1724_; lean_object* v_unused_1725_; 
v_unused_1724_ = lean_ctor_get(v_x_1698_, 1);
lean_dec(v_unused_1724_);
v_unused_1725_ = lean_ctor_get(v_x_1698_, 0);
lean_dec(v_unused_1725_);
v___x_1709_ = v_x_1698_;
v_isShared_1710_ = v_isSharedCheck_1723_;
goto v_resetjp_1708_;
}
else
{
lean_dec(v_x_1698_);
v___x_1709_ = lean_box(0);
v_isShared_1710_ = v_isSharedCheck_1723_;
goto v_resetjp_1708_;
}
v_resetjp_1708_:
{
lean_object* v___x_1711_; 
v___x_1711_ = l_Lean_Level_Canonical_orderedInsert___redArg(v_cmp_1696_, v_a_1697_, v_tail_1702_);
if (lean_obj_tag(v___x_1711_) == 0)
{
lean_del_object(v___x_1709_);
lean_dec(v_head_1701_);
return v___x_1711_;
}
else
{
lean_object* v_val_1712_; lean_object* v___x_1714_; uint8_t v_isShared_1715_; uint8_t v_isSharedCheck_1722_; 
v_val_1712_ = lean_ctor_get(v___x_1711_, 0);
v_isSharedCheck_1722_ = !lean_is_exclusive(v___x_1711_);
if (v_isSharedCheck_1722_ == 0)
{
v___x_1714_ = v___x_1711_;
v_isShared_1715_ = v_isSharedCheck_1722_;
goto v_resetjp_1713_;
}
else
{
lean_inc(v_val_1712_);
lean_dec(v___x_1711_);
v___x_1714_ = lean_box(0);
v_isShared_1715_ = v_isSharedCheck_1722_;
goto v_resetjp_1713_;
}
v_resetjp_1713_:
{
lean_object* v___x_1717_; 
if (v_isShared_1710_ == 0)
{
lean_ctor_set(v___x_1709_, 1, v_val_1712_);
v___x_1717_ = v___x_1709_;
goto v_reusejp_1716_;
}
else
{
lean_object* v_reuseFailAlloc_1721_; 
v_reuseFailAlloc_1721_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1721_, 0, v_head_1701_);
lean_ctor_set(v_reuseFailAlloc_1721_, 1, v_val_1712_);
v___x_1717_ = v_reuseFailAlloc_1721_;
goto v_reusejp_1716_;
}
v_reusejp_1716_:
{
lean_object* v___x_1719_; 
if (v_isShared_1715_ == 0)
{
lean_ctor_set(v___x_1714_, 0, v___x_1717_);
v___x_1719_ = v___x_1714_;
goto v_reusejp_1718_;
}
else
{
lean_object* v_reuseFailAlloc_1720_; 
v_reuseFailAlloc_1720_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1720_, 0, v___x_1717_);
v___x_1719_ = v_reuseFailAlloc_1720_;
goto v_reusejp_1718_;
}
v_reusejp_1718_:
{
return v___x_1719_;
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
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_orderedInsert(lean_object* v_00_u03b1_1726_, lean_object* v_cmp_1727_, lean_object* v_a_1728_, lean_object* v_x_1729_){
_start:
{
lean_object* v___x_1730_; 
v___x_1730_ = l_Lean_Level_Canonical_orderedInsert___redArg(v_cmp_1727_, v_a_1728_, v_x_1729_);
return v___x_1730_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instBEqNormLevel___lam__0(lean_object* v___x_1731_, lean_object* v_l_u2081_1732_, lean_object* v___x_1733_, lean_object* v___x_1734_, lean_object* v___x_1735_, lean_object* v_a_1736_, lean_object* v_b_1737_, lean_object* v_acc_1738_){
_start:
{
lean_object* v___x_1739_; lean_object* v___x_1740_; uint8_t v___x_1741_; 
v___x_1739_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(v___x_1731_, v_l_u2081_1732_, v_a_1736_);
v___x_1740_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1740_, 0, v_b_1737_);
v___x_1741_ = l_instBEqOption_beq___redArg(v___x_1733_, v___x_1739_, v___x_1740_);
if (v___x_1741_ == 0)
{
lean_object* v___x_1742_; lean_object* v___x_1743_; lean_object* v___x_1744_; lean_object* v___x_1745_; 
lean_dec_ref(v___x_1735_);
v___x_1742_ = lean_box(v___x_1741_);
v___x_1743_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1743_, 0, v___x_1742_);
v___x_1744_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1744_, 0, v___x_1743_);
lean_ctor_set(v___x_1744_, 1, v___x_1734_);
v___x_1745_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1745_, 0, v___x_1744_);
return v___x_1745_;
}
else
{
lean_object* v___x_1746_; 
v___x_1746_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1746_, 0, v___x_1735_);
return v___x_1746_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instBEqNormLevel___lam__0___boxed(lean_object* v___x_1747_, lean_object* v_l_u2081_1748_, lean_object* v___x_1749_, lean_object* v___x_1750_, lean_object* v___x_1751_, lean_object* v_a_1752_, lean_object* v_b_1753_, lean_object* v_acc_1754_){
_start:
{
lean_object* v_res_1755_; 
v_res_1755_ = l_Lean_Level_Canonical_instBEqNormLevel___lam__0(v___x_1747_, v_l_u2081_1748_, v___x_1749_, v___x_1750_, v___x_1751_, v_a_1752_, v_b_1753_, v_acc_1754_);
lean_dec_ref(v_acc_1754_);
return v_res_1755_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instBEqNormLevel___lam__1(lean_object* v___x_1756_, lean_object* v_l_u2082_1757_, lean_object* v___x_1758_, lean_object* v___x_1759_, lean_object* v___x_1760_, lean_object* v_a_1761_, lean_object* v_b_1762_, lean_object* v_acc_1763_){
_start:
{
lean_object* v___x_1764_; lean_object* v___x_1765_; uint8_t v___x_1766_; 
v___x_1764_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(v___x_1756_, v_l_u2082_1757_, v_a_1761_);
v___x_1765_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1765_, 0, v_b_1762_);
v___x_1766_ = l_instBEqOption_beq___redArg(v___x_1758_, v___x_1764_, v___x_1765_);
if (v___x_1766_ == 0)
{
lean_object* v___x_1767_; lean_object* v___x_1768_; lean_object* v___x_1769_; lean_object* v___x_1770_; 
lean_dec_ref(v___x_1760_);
v___x_1767_ = lean_box(v___x_1766_);
v___x_1768_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1768_, 0, v___x_1767_);
v___x_1769_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1769_, 0, v___x_1768_);
lean_ctor_set(v___x_1769_, 1, v___x_1759_);
v___x_1770_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1770_, 0, v___x_1769_);
return v___x_1770_;
}
else
{
lean_object* v___x_1771_; 
v___x_1771_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1771_, 0, v___x_1760_);
return v___x_1771_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instBEqNormLevel___lam__1___boxed(lean_object* v___x_1772_, lean_object* v_l_u2082_1773_, lean_object* v___x_1774_, lean_object* v___x_1775_, lean_object* v___x_1776_, lean_object* v_a_1777_, lean_object* v_b_1778_, lean_object* v_acc_1779_){
_start:
{
lean_object* v_res_1780_; 
v_res_1780_ = l_Lean_Level_Canonical_instBEqNormLevel___lam__1(v___x_1772_, v_l_u2082_1773_, v___x_1774_, v___x_1775_, v___x_1776_, v_a_1777_, v_b_1778_, v_acc_1779_);
lean_dec_ref(v_acc_1779_);
return v_res_1780_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_instBEqNormLevel___lam__2(lean_object* v___x_1805_, lean_object* v_l_u2081_1806_, lean_object* v_l_u2082_1807_){
_start:
{
lean_object* v___y_1809_; lean_object* v___y_1823_; lean_object* v___x_1828_; lean_object* v___x_1829_; lean_object* v___x_1830_; lean_object* v___x_1831_; lean_object* v___f_1832_; lean_object* v___x_1833_; lean_object* v_a_1834_; 
v___x_1828_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__0));
v___x_1829_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__10));
v___x_1830_ = lean_box(0);
v___x_1831_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__11));
lean_inc_ref(v___x_1805_);
lean_inc(v_l_u2082_1807_);
v___f_1832_ = lean_alloc_closure((void*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__1___boxed), 8, 5);
lean_closure_set(v___f_1832_, 0, v___x_1828_);
lean_closure_set(v___f_1832_, 1, v_l_u2082_1807_);
lean_closure_set(v___f_1832_, 2, v___x_1805_);
lean_closure_set(v___f_1832_, 3, v___x_1830_);
lean_closure_set(v___f_1832_, 4, v___x_1831_);
lean_inc(v_l_u2081_1806_);
v___x_1833_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v___x_1829_, v___f_1832_, v___x_1831_, v_l_u2081_1806_);
v_a_1834_ = lean_ctor_get(v___x_1833_, 0);
lean_inc(v_a_1834_);
lean_dec(v___x_1833_);
v___y_1823_ = v_a_1834_;
goto v___jp_1822_;
v___jp_1808_:
{
lean_object* v_fst_1810_; 
v_fst_1810_ = lean_ctor_get(v___y_1809_, 0);
lean_inc(v_fst_1810_);
lean_dec_ref(v___y_1809_);
if (lean_obj_tag(v_fst_1810_) == 0)
{
uint8_t v___x_1811_; 
v___x_1811_ = 1;
return v___x_1811_;
}
else
{
lean_object* v_val_1812_; uint8_t v___x_1813_; 
v_val_1812_ = lean_ctor_get(v_fst_1810_, 0);
lean_inc(v_val_1812_);
lean_dec_ref_known(v_fst_1810_, 1);
v___x_1813_ = lean_unbox(v_val_1812_);
lean_dec(v_val_1812_);
return v___x_1813_;
}
}
v___jp_1814_:
{
lean_object* v___x_1815_; lean_object* v___x_1816_; lean_object* v___x_1817_; lean_object* v___x_1818_; lean_object* v___f_1819_; lean_object* v___x_1820_; lean_object* v_a_1821_; 
v___x_1815_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__0));
v___x_1816_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__10));
v___x_1817_ = lean_box(0);
v___x_1818_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__11));
v___f_1819_ = lean_alloc_closure((void*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__0___boxed), 8, 5);
lean_closure_set(v___f_1819_, 0, v___x_1815_);
lean_closure_set(v___f_1819_, 1, v_l_u2081_1806_);
lean_closure_set(v___f_1819_, 2, v___x_1805_);
lean_closure_set(v___f_1819_, 3, v___x_1817_);
lean_closure_set(v___f_1819_, 4, v___x_1818_);
v___x_1820_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v___x_1816_, v___f_1819_, v___x_1818_, v_l_u2082_1807_);
v_a_1821_ = lean_ctor_get(v___x_1820_, 0);
lean_inc(v_a_1821_);
lean_dec(v___x_1820_);
v___y_1809_ = v_a_1821_;
goto v___jp_1808_;
}
v___jp_1822_:
{
lean_object* v_fst_1824_; 
v_fst_1824_ = lean_ctor_get(v___y_1823_, 0);
lean_inc(v_fst_1824_);
lean_dec_ref(v___y_1823_);
if (lean_obj_tag(v_fst_1824_) == 0)
{
goto v___jp_1814_;
}
else
{
lean_object* v_val_1825_; uint8_t v___x_1826_; 
v_val_1825_ = lean_ctor_get(v_fst_1824_, 0);
lean_inc(v_val_1825_);
lean_dec_ref_known(v_fst_1824_, 1);
v___x_1826_ = lean_unbox(v_val_1825_);
if (v___x_1826_ == 0)
{
uint8_t v___x_1827_; 
lean_dec(v_l_u2082_1807_);
lean_dec(v_l_u2081_1806_);
lean_dec_ref(v___x_1805_);
v___x_1827_ = lean_unbox(v_val_1825_);
lean_dec(v_val_1825_);
return v___x_1827_;
}
else
{
lean_dec(v_val_1825_);
goto v___jp_1814_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instBEqNormLevel___lam__2___boxed(lean_object* v___x_1835_, lean_object* v_l_u2081_1836_, lean_object* v_l_u2082_1837_){
_start:
{
uint8_t v_res_1838_; lean_object* v_r_1839_; 
v_res_1838_ = l_Lean_Level_Canonical_instBEqNormLevel___lam__2(v___x_1835_, v_l_u2081_1836_, v_l_u2082_1837_);
v_r_1839_ = lean_box(v_res_1838_);
return v_r_1839_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_VarNode_addVar(lean_object* v_v_1843_, lean_object* v_k_1844_, lean_object* v_x_1845_){
_start:
{
if (lean_obj_tag(v_x_1845_) == 0)
{
lean_object* v___x_1846_; lean_object* v___x_1847_; 
v___x_1846_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1846_, 0, v_v_1843_);
lean_ctor_set(v___x_1846_, 1, v_k_1844_);
v___x_1847_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1847_, 0, v___x_1846_);
lean_ctor_set(v___x_1847_, 1, v_x_1845_);
return v___x_1847_;
}
else
{
lean_object* v_head_1848_; lean_object* v_tail_1849_; lean_object* v___y_1851_; lean_object* v_var_1854_; lean_object* v_offset_1855_; uint8_t v___x_1856_; 
v_head_1848_ = lean_ctor_get(v_x_1845_, 0);
lean_inc(v_head_1848_);
v_tail_1849_ = lean_ctor_get(v_x_1845_, 1);
v_var_1854_ = lean_ctor_get(v_head_1848_, 0);
v_offset_1855_ = lean_ctor_get(v_head_1848_, 1);
v___x_1856_ = l_Lean_Name_cmp(v_v_1843_, v_var_1854_);
switch(v___x_1856_)
{
case 0:
{
lean_object* v___x_1858_; uint8_t v_isShared_1859_; uint8_t v_isSharedCheck_1864_; 
v_isSharedCheck_1864_ = !lean_is_exclusive(v_head_1848_);
if (v_isSharedCheck_1864_ == 0)
{
lean_object* v_unused_1865_; lean_object* v_unused_1866_; 
v_unused_1865_ = lean_ctor_get(v_head_1848_, 1);
lean_dec(v_unused_1865_);
v_unused_1866_ = lean_ctor_get(v_head_1848_, 0);
lean_dec(v_unused_1866_);
v___x_1858_ = v_head_1848_;
v_isShared_1859_ = v_isSharedCheck_1864_;
goto v_resetjp_1857_;
}
else
{
lean_dec(v_head_1848_);
v___x_1858_ = lean_box(0);
v_isShared_1859_ = v_isSharedCheck_1864_;
goto v_resetjp_1857_;
}
v_resetjp_1857_:
{
lean_object* v___x_1861_; 
if (v_isShared_1859_ == 0)
{
lean_ctor_set(v___x_1858_, 1, v_k_1844_);
lean_ctor_set(v___x_1858_, 0, v_v_1843_);
v___x_1861_ = v___x_1858_;
goto v_reusejp_1860_;
}
else
{
lean_object* v_reuseFailAlloc_1863_; 
v_reuseFailAlloc_1863_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1863_, 0, v_v_1843_);
lean_ctor_set(v_reuseFailAlloc_1863_, 1, v_k_1844_);
v___x_1861_ = v_reuseFailAlloc_1863_;
goto v_reusejp_1860_;
}
v_reusejp_1860_:
{
lean_object* v___x_1862_; 
v___x_1862_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1862_, 0, v___x_1861_);
lean_ctor_set(v___x_1862_, 1, v_x_1845_);
return v___x_1862_;
}
}
}
case 1:
{
uint8_t v___x_1867_; 
lean_inc(v_offset_1855_);
lean_inc(v_tail_1849_);
lean_dec(v_head_1848_);
lean_dec_ref_known(v_x_1845_, 2);
v___x_1867_ = lean_nat_dec_le(v_offset_1855_, v_k_1844_);
if (v___x_1867_ == 0)
{
lean_dec(v_k_1844_);
v___y_1851_ = v_offset_1855_;
goto v___jp_1850_;
}
else
{
lean_dec(v_offset_1855_);
v___y_1851_ = v_k_1844_;
goto v___jp_1850_;
}
}
default: 
{
lean_object* v___x_1869_; uint8_t v_isShared_1870_; uint8_t v_isSharedCheck_1875_; 
lean_inc(v_tail_1849_);
v_isSharedCheck_1875_ = !lean_is_exclusive(v_x_1845_);
if (v_isSharedCheck_1875_ == 0)
{
lean_object* v_unused_1876_; lean_object* v_unused_1877_; 
v_unused_1876_ = lean_ctor_get(v_x_1845_, 1);
lean_dec(v_unused_1876_);
v_unused_1877_ = lean_ctor_get(v_x_1845_, 0);
lean_dec(v_unused_1877_);
v___x_1869_ = v_x_1845_;
v_isShared_1870_ = v_isSharedCheck_1875_;
goto v_resetjp_1868_;
}
else
{
lean_dec(v_x_1845_);
v___x_1869_ = lean_box(0);
v_isShared_1870_ = v_isSharedCheck_1875_;
goto v_resetjp_1868_;
}
v_resetjp_1868_:
{
lean_object* v___x_1871_; lean_object* v___x_1873_; 
v___x_1871_ = l_Lean_Level_Canonical_VarNode_addVar(v_v_1843_, v_k_1844_, v_tail_1849_);
if (v_isShared_1870_ == 0)
{
lean_ctor_set(v___x_1869_, 1, v___x_1871_);
v___x_1873_ = v___x_1869_;
goto v_reusejp_1872_;
}
else
{
lean_object* v_reuseFailAlloc_1874_; 
v_reuseFailAlloc_1874_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1874_, 0, v_head_1848_);
lean_ctor_set(v_reuseFailAlloc_1874_, 1, v___x_1871_);
v___x_1873_ = v_reuseFailAlloc_1874_;
goto v_reusejp_1872_;
}
v_reusejp_1872_:
{
return v___x_1873_;
}
}
}
}
v___jp_1850_:
{
lean_object* v___x_1852_; lean_object* v___x_1853_; 
v___x_1852_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1852_, 0, v_v_1843_);
lean_ctor_set(v___x_1852_, 1, v___y_1851_);
v___x_1853_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1853_, 0, v___x_1852_);
lean_ctor_set(v___x_1853_, 1, v_tail_1849_);
return v___x_1853_;
}
}
}
}
LEAN_EXPORT uint8_t l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0(lean_object* v_x_1878_, lean_object* v_x_1879_){
_start:
{
if (lean_obj_tag(v_x_1878_) == 0)
{
if (lean_obj_tag(v_x_1879_) == 0)
{
uint8_t v___x_1880_; 
v___x_1880_ = 1;
return v___x_1880_;
}
else
{
uint8_t v___x_1881_; 
v___x_1881_ = 0;
return v___x_1881_;
}
}
else
{
if (lean_obj_tag(v_x_1879_) == 0)
{
uint8_t v___x_1882_; 
v___x_1882_ = 2;
return v___x_1882_;
}
else
{
lean_object* v_head_1883_; lean_object* v_tail_1884_; lean_object* v_head_1885_; lean_object* v_tail_1886_; uint8_t v___x_1887_; 
v_head_1883_ = lean_ctor_get(v_x_1878_, 0);
v_tail_1884_ = lean_ctor_get(v_x_1878_, 1);
v_head_1885_ = lean_ctor_get(v_x_1879_, 0);
v_tail_1886_ = lean_ctor_get(v_x_1879_, 1);
v___x_1887_ = l_Lean_Name_cmp(v_head_1883_, v_head_1885_);
if (v___x_1887_ == 1)
{
v_x_1878_ = v_tail_1884_;
v_x_1879_ = v_tail_1886_;
goto _start;
}
else
{
return v___x_1887_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0___boxed(lean_object* v_x_1889_, lean_object* v_x_1890_){
_start:
{
uint8_t v_res_1891_; lean_object* v_r_1892_; 
v_res_1891_ = l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0(v_x_1889_, v_x_1890_);
lean_dec(v_x_1890_);
lean_dec(v_x_1889_);
v_r_1892_ = lean_box(v_res_1891_);
return v_r_1892_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Lean_Level_Canonical_NormLevel_addVar_spec__1(lean_object* v_v_1893_, lean_object* v_k_1894_, lean_object* v_k_1895_, lean_object* v_t_1896_){
_start:
{
if (lean_obj_tag(v_t_1896_) == 0)
{
lean_object* v_size_1897_; lean_object* v_k_1898_; lean_object* v_v_1899_; lean_object* v_l_1900_; lean_object* v_r_1901_; lean_object* v___x_1903_; uint8_t v_isShared_1904_; uint8_t v_isSharedCheck_1927_; 
v_size_1897_ = lean_ctor_get(v_t_1896_, 0);
v_k_1898_ = lean_ctor_get(v_t_1896_, 1);
v_v_1899_ = lean_ctor_get(v_t_1896_, 2);
v_l_1900_ = lean_ctor_get(v_t_1896_, 3);
v_r_1901_ = lean_ctor_get(v_t_1896_, 4);
v_isSharedCheck_1927_ = !lean_is_exclusive(v_t_1896_);
if (v_isSharedCheck_1927_ == 0)
{
v___x_1903_ = v_t_1896_;
v_isShared_1904_ = v_isSharedCheck_1927_;
goto v_resetjp_1902_;
}
else
{
lean_inc(v_r_1901_);
lean_inc(v_l_1900_);
lean_inc(v_v_1899_);
lean_inc(v_k_1898_);
lean_inc(v_size_1897_);
lean_dec(v_t_1896_);
v___x_1903_ = lean_box(0);
v_isShared_1904_ = v_isSharedCheck_1927_;
goto v_resetjp_1902_;
}
v_resetjp_1902_:
{
uint8_t v___x_1905_; 
v___x_1905_ = l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0(v_k_1895_, v_k_1898_);
switch(v___x_1905_)
{
case 0:
{
lean_object* v___x_1906_; lean_object* v___x_1908_; 
v___x_1906_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Lean_Level_Canonical_NormLevel_addVar_spec__1(v_v_1893_, v_k_1894_, v_k_1895_, v_l_1900_);
if (v_isShared_1904_ == 0)
{
lean_ctor_set(v___x_1903_, 3, v___x_1906_);
v___x_1908_ = v___x_1903_;
goto v_reusejp_1907_;
}
else
{
lean_object* v_reuseFailAlloc_1909_; 
v_reuseFailAlloc_1909_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1909_, 0, v_size_1897_);
lean_ctor_set(v_reuseFailAlloc_1909_, 1, v_k_1898_);
lean_ctor_set(v_reuseFailAlloc_1909_, 2, v_v_1899_);
lean_ctor_set(v_reuseFailAlloc_1909_, 3, v___x_1906_);
lean_ctor_set(v_reuseFailAlloc_1909_, 4, v_r_1901_);
v___x_1908_ = v_reuseFailAlloc_1909_;
goto v_reusejp_1907_;
}
v_reusejp_1907_:
{
return v___x_1908_;
}
}
case 1:
{
lean_object* v_const_1910_; lean_object* v_var_1911_; lean_object* v___x_1913_; uint8_t v_isShared_1914_; uint8_t v_isSharedCheck_1922_; 
lean_dec(v_k_1898_);
v_const_1910_ = lean_ctor_get(v_v_1899_, 0);
v_var_1911_ = lean_ctor_get(v_v_1899_, 1);
v_isSharedCheck_1922_ = !lean_is_exclusive(v_v_1899_);
if (v_isSharedCheck_1922_ == 0)
{
v___x_1913_ = v_v_1899_;
v_isShared_1914_ = v_isSharedCheck_1922_;
goto v_resetjp_1912_;
}
else
{
lean_inc(v_var_1911_);
lean_inc(v_const_1910_);
lean_dec(v_v_1899_);
v___x_1913_ = lean_box(0);
v_isShared_1914_ = v_isSharedCheck_1922_;
goto v_resetjp_1912_;
}
v_resetjp_1912_:
{
lean_object* v___x_1915_; lean_object* v___x_1917_; 
v___x_1915_ = l_Lean_Level_Canonical_VarNode_addVar(v_v_1893_, v_k_1894_, v_var_1911_);
if (v_isShared_1914_ == 0)
{
lean_ctor_set(v___x_1913_, 1, v___x_1915_);
v___x_1917_ = v___x_1913_;
goto v_reusejp_1916_;
}
else
{
lean_object* v_reuseFailAlloc_1921_; 
v_reuseFailAlloc_1921_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1921_, 0, v_const_1910_);
lean_ctor_set(v_reuseFailAlloc_1921_, 1, v___x_1915_);
v___x_1917_ = v_reuseFailAlloc_1921_;
goto v_reusejp_1916_;
}
v_reusejp_1916_:
{
lean_object* v___x_1919_; 
if (v_isShared_1904_ == 0)
{
lean_ctor_set(v___x_1903_, 2, v___x_1917_);
lean_ctor_set(v___x_1903_, 1, v_k_1895_);
v___x_1919_ = v___x_1903_;
goto v_reusejp_1918_;
}
else
{
lean_object* v_reuseFailAlloc_1920_; 
v_reuseFailAlloc_1920_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1920_, 0, v_size_1897_);
lean_ctor_set(v_reuseFailAlloc_1920_, 1, v_k_1895_);
lean_ctor_set(v_reuseFailAlloc_1920_, 2, v___x_1917_);
lean_ctor_set(v_reuseFailAlloc_1920_, 3, v_l_1900_);
lean_ctor_set(v_reuseFailAlloc_1920_, 4, v_r_1901_);
v___x_1919_ = v_reuseFailAlloc_1920_;
goto v_reusejp_1918_;
}
v_reusejp_1918_:
{
return v___x_1919_;
}
}
}
}
default: 
{
lean_object* v___x_1923_; lean_object* v___x_1925_; 
v___x_1923_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Lean_Level_Canonical_NormLevel_addVar_spec__1(v_v_1893_, v_k_1894_, v_k_1895_, v_r_1901_);
if (v_isShared_1904_ == 0)
{
lean_ctor_set(v___x_1903_, 4, v___x_1923_);
v___x_1925_ = v___x_1903_;
goto v_reusejp_1924_;
}
else
{
lean_object* v_reuseFailAlloc_1926_; 
v_reuseFailAlloc_1926_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1926_, 0, v_size_1897_);
lean_ctor_set(v_reuseFailAlloc_1926_, 1, v_k_1898_);
lean_ctor_set(v_reuseFailAlloc_1926_, 2, v_v_1899_);
lean_ctor_set(v_reuseFailAlloc_1926_, 3, v_l_1900_);
lean_ctor_set(v_reuseFailAlloc_1926_, 4, v___x_1923_);
v___x_1925_ = v_reuseFailAlloc_1926_;
goto v_reusejp_1924_;
}
v_reusejp_1924_:
{
return v___x_1925_;
}
}
}
}
}
else
{
lean_dec(v_k_1895_);
lean_dec(v_k_1894_);
lean_dec(v_v_1893_);
return v_t_1896_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_NormLevel_addVar(lean_object* v_v_1928_, lean_object* v_k_1929_, lean_object* v_path_x27_1930_, lean_object* v_s_1931_){
_start:
{
lean_object* v___x_1932_; 
v___x_1932_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Lean_Level_Canonical_NormLevel_addVar_spec__1(v_v_1928_, v_k_1929_, v_path_x27_1930_, v_s_1931_);
return v___x_1932_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg___lam__0(lean_object* v_v_1933_, lean_object* v_k_1934_, lean_object* v_x_1935_){
_start:
{
if (lean_obj_tag(v_x_1935_) == 0)
{
lean_object* v___x_1936_; lean_object* v___x_1937_; lean_object* v___x_1938_; lean_object* v___x_1939_; lean_object* v___x_1940_; lean_object* v___x_1941_; 
v___x_1936_ = lean_unsigned_to_nat(0u);
v___x_1937_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1937_, 0, v_v_1933_);
lean_ctor_set(v___x_1937_, 1, v_k_1934_);
v___x_1938_ = lean_box(0);
v___x_1939_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1939_, 0, v___x_1937_);
lean_ctor_set(v___x_1939_, 1, v___x_1938_);
v___x_1940_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1940_, 0, v___x_1936_);
lean_ctor_set(v___x_1940_, 1, v___x_1939_);
v___x_1941_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1941_, 0, v___x_1940_);
return v___x_1941_;
}
else
{
lean_object* v_val_1942_; lean_object* v___x_1944_; uint8_t v_isShared_1945_; uint8_t v_isSharedCheck_1959_; 
v_val_1942_ = lean_ctor_get(v_x_1935_, 0);
v_isSharedCheck_1959_ = !lean_is_exclusive(v_x_1935_);
if (v_isSharedCheck_1959_ == 0)
{
v___x_1944_ = v_x_1935_;
v_isShared_1945_ = v_isSharedCheck_1959_;
goto v_resetjp_1943_;
}
else
{
lean_inc(v_val_1942_);
lean_dec(v_x_1935_);
v___x_1944_ = lean_box(0);
v_isShared_1945_ = v_isSharedCheck_1959_;
goto v_resetjp_1943_;
}
v_resetjp_1943_:
{
lean_object* v_const_1946_; lean_object* v_var_1947_; lean_object* v___x_1949_; uint8_t v_isShared_1950_; uint8_t v_isSharedCheck_1958_; 
v_const_1946_ = lean_ctor_get(v_val_1942_, 0);
v_var_1947_ = lean_ctor_get(v_val_1942_, 1);
v_isSharedCheck_1958_ = !lean_is_exclusive(v_val_1942_);
if (v_isSharedCheck_1958_ == 0)
{
v___x_1949_ = v_val_1942_;
v_isShared_1950_ = v_isSharedCheck_1958_;
goto v_resetjp_1948_;
}
else
{
lean_inc(v_var_1947_);
lean_inc(v_const_1946_);
lean_dec(v_val_1942_);
v___x_1949_ = lean_box(0);
v_isShared_1950_ = v_isSharedCheck_1958_;
goto v_resetjp_1948_;
}
v_resetjp_1948_:
{
lean_object* v___x_1951_; lean_object* v___x_1953_; 
v___x_1951_ = l_Lean_Level_Canonical_VarNode_addVar(v_v_1933_, v_k_1934_, v_var_1947_);
if (v_isShared_1950_ == 0)
{
lean_ctor_set(v___x_1949_, 1, v___x_1951_);
v___x_1953_ = v___x_1949_;
goto v_reusejp_1952_;
}
else
{
lean_object* v_reuseFailAlloc_1957_; 
v_reuseFailAlloc_1957_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1957_, 0, v_const_1946_);
lean_ctor_set(v_reuseFailAlloc_1957_, 1, v___x_1951_);
v___x_1953_ = v_reuseFailAlloc_1957_;
goto v_reusejp_1952_;
}
v_reusejp_1952_:
{
lean_object* v___x_1955_; 
if (v_isShared_1945_ == 0)
{
lean_ctor_set(v___x_1944_, 0, v___x_1953_);
v___x_1955_ = v___x_1944_;
goto v_reusejp_1954_;
}
else
{
lean_object* v_reuseFailAlloc_1956_; 
v_reuseFailAlloc_1956_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1956_, 0, v___x_1953_);
v___x_1955_ = v_reuseFailAlloc_1956_;
goto v_reusejp_1954_;
}
v_reusejp_1954_:
{
return v___x_1955_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg(lean_object* v_v_1960_, lean_object* v_k_1961_, lean_object* v_k_1962_, lean_object* v_t_1963_){
_start:
{
if (lean_obj_tag(v_t_1963_) == 0)
{
lean_object* v_size_1964_; lean_object* v_k_1965_; lean_object* v_v_1966_; lean_object* v_l_1967_; lean_object* v_r_1968_; lean_object* v___x_1970_; uint8_t v_isShared_1971_; uint8_t v_isSharedCheck_1983_; 
v_size_1964_ = lean_ctor_get(v_t_1963_, 0);
v_k_1965_ = lean_ctor_get(v_t_1963_, 1);
v_v_1966_ = lean_ctor_get(v_t_1963_, 2);
v_l_1967_ = lean_ctor_get(v_t_1963_, 3);
v_r_1968_ = lean_ctor_get(v_t_1963_, 4);
v_isSharedCheck_1983_ = !lean_is_exclusive(v_t_1963_);
if (v_isSharedCheck_1983_ == 0)
{
v___x_1970_ = v_t_1963_;
v_isShared_1971_ = v_isSharedCheck_1983_;
goto v_resetjp_1969_;
}
else
{
lean_inc(v_r_1968_);
lean_inc(v_l_1967_);
lean_inc(v_v_1966_);
lean_inc(v_k_1965_);
lean_inc(v_size_1964_);
lean_dec(v_t_1963_);
v___x_1970_ = lean_box(0);
v_isShared_1971_ = v_isSharedCheck_1983_;
goto v_resetjp_1969_;
}
v_resetjp_1969_:
{
uint8_t v___x_1972_; 
v___x_1972_ = l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0(v_k_1962_, v_k_1965_);
switch(v___x_1972_)
{
case 0:
{
lean_object* v_impl_1973_; lean_object* v___x_1974_; 
lean_del_object(v___x_1970_);
lean_dec(v_size_1964_);
v_impl_1973_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg(v_v_1960_, v_k_1961_, v_k_1962_, v_l_1967_);
v___x_1974_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_1965_, v_v_1966_, v_impl_1973_, v_r_1968_);
return v___x_1974_;
}
case 1:
{
lean_object* v___x_1975_; lean_object* v___x_1976_; lean_object* v_val_1977_; lean_object* v___x_1979_; 
lean_dec(v_k_1965_);
v___x_1975_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1975_, 0, v_v_1966_);
v___x_1976_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg___lam__0(v_v_1960_, v_k_1961_, v___x_1975_);
v_val_1977_ = lean_ctor_get(v___x_1976_, 0);
lean_inc(v_val_1977_);
lean_dec(v___x_1976_);
if (v_isShared_1971_ == 0)
{
lean_ctor_set(v___x_1970_, 2, v_val_1977_);
lean_ctor_set(v___x_1970_, 1, v_k_1962_);
v___x_1979_ = v___x_1970_;
goto v_reusejp_1978_;
}
else
{
lean_object* v_reuseFailAlloc_1980_; 
v_reuseFailAlloc_1980_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1980_, 0, v_size_1964_);
lean_ctor_set(v_reuseFailAlloc_1980_, 1, v_k_1962_);
lean_ctor_set(v_reuseFailAlloc_1980_, 2, v_val_1977_);
lean_ctor_set(v_reuseFailAlloc_1980_, 3, v_l_1967_);
lean_ctor_set(v_reuseFailAlloc_1980_, 4, v_r_1968_);
v___x_1979_ = v_reuseFailAlloc_1980_;
goto v_reusejp_1978_;
}
v_reusejp_1978_:
{
return v___x_1979_;
}
}
default: 
{
lean_object* v_impl_1981_; lean_object* v___x_1982_; 
lean_del_object(v___x_1970_);
lean_dec(v_size_1964_);
v_impl_1981_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg(v_v_1960_, v_k_1961_, v_k_1962_, v_r_1968_);
v___x_1982_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_1965_, v_v_1966_, v_l_1967_, v_impl_1981_);
return v___x_1982_;
}
}
}
}
else
{
lean_object* v___x_1984_; lean_object* v___x_1985_; lean_object* v_val_1986_; lean_object* v___x_1987_; lean_object* v___x_1988_; 
v___x_1984_ = lean_box(0);
v___x_1985_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg___lam__0(v_v_1960_, v_k_1961_, v___x_1984_);
v_val_1986_ = lean_ctor_get(v___x_1985_, 0);
lean_inc(v_val_1986_);
lean_dec(v___x_1985_);
v___x_1987_ = lean_unsigned_to_nat(1u);
v___x_1988_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1988_, 0, v___x_1987_);
lean_ctor_set(v___x_1988_, 1, v_k_1962_);
lean_ctor_set(v___x_1988_, 2, v_val_1986_);
lean_ctor_set(v___x_1988_, 3, v_t_1963_);
lean_ctor_set(v___x_1988_, 4, v_t_1963_);
return v___x_1988_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_NormLevel_addNode(lean_object* v_v_1989_, lean_object* v_k_1990_, lean_object* v_path_x27_1991_, lean_object* v_s_1992_){
_start:
{
lean_object* v___x_1993_; 
v___x_1993_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg(v_v_1989_, v_k_1990_, v_path_x27_1991_, v_s_1992_);
return v___x_1993_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0(lean_object* v_v_1994_, lean_object* v_k_1995_, lean_object* v_k_1996_, lean_object* v_t_1997_, lean_object* v_hl_1998_){
_start:
{
lean_object* v___x_1999_; 
v___x_1999_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg(v_v_1994_, v_k_1995_, v_k_1996_, v_t_1997_);
return v___x_1999_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg___lam__0(lean_object* v_k_2000_, lean_object* v_x_2001_){
_start:
{
if (lean_obj_tag(v_x_2001_) == 0)
{
lean_object* v___x_2002_; lean_object* v___x_2003_; lean_object* v___x_2004_; 
v___x_2002_ = lean_box(0);
v___x_2003_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2003_, 0, v_k_2000_);
lean_ctor_set(v___x_2003_, 1, v___x_2002_);
v___x_2004_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2004_, 0, v___x_2003_);
return v___x_2004_;
}
else
{
lean_object* v_val_2005_; lean_object* v___x_2007_; uint8_t v_isShared_2008_; uint8_t v_isSharedCheck_2024_; 
v_val_2005_ = lean_ctor_get(v_x_2001_, 0);
v_isSharedCheck_2024_ = !lean_is_exclusive(v_x_2001_);
if (v_isSharedCheck_2024_ == 0)
{
v___x_2007_ = v_x_2001_;
v_isShared_2008_ = v_isSharedCheck_2024_;
goto v_resetjp_2006_;
}
else
{
lean_inc(v_val_2005_);
lean_dec(v_x_2001_);
v___x_2007_ = lean_box(0);
v_isShared_2008_ = v_isSharedCheck_2024_;
goto v_resetjp_2006_;
}
v_resetjp_2006_:
{
lean_object* v_const_2009_; lean_object* v_var_2010_; lean_object* v___x_2012_; uint8_t v_isShared_2013_; uint8_t v_isSharedCheck_2023_; 
v_const_2009_ = lean_ctor_get(v_val_2005_, 0);
v_var_2010_ = lean_ctor_get(v_val_2005_, 1);
v_isSharedCheck_2023_ = !lean_is_exclusive(v_val_2005_);
if (v_isSharedCheck_2023_ == 0)
{
v___x_2012_ = v_val_2005_;
v_isShared_2013_ = v_isSharedCheck_2023_;
goto v_resetjp_2011_;
}
else
{
lean_inc(v_var_2010_);
lean_inc(v_const_2009_);
lean_dec(v_val_2005_);
v___x_2012_ = lean_box(0);
v_isShared_2013_ = v_isSharedCheck_2023_;
goto v_resetjp_2011_;
}
v_resetjp_2011_:
{
lean_object* v___y_2015_; uint8_t v___x_2022_; 
v___x_2022_ = lean_nat_dec_le(v_k_2000_, v_const_2009_);
if (v___x_2022_ == 0)
{
lean_dec(v_const_2009_);
v___y_2015_ = v_k_2000_;
goto v___jp_2014_;
}
else
{
lean_dec(v_k_2000_);
v___y_2015_ = v_const_2009_;
goto v___jp_2014_;
}
v___jp_2014_:
{
lean_object* v___x_2017_; 
if (v_isShared_2013_ == 0)
{
lean_ctor_set(v___x_2012_, 0, v___y_2015_);
v___x_2017_ = v___x_2012_;
goto v_reusejp_2016_;
}
else
{
lean_object* v_reuseFailAlloc_2021_; 
v_reuseFailAlloc_2021_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2021_, 0, v___y_2015_);
lean_ctor_set(v_reuseFailAlloc_2021_, 1, v_var_2010_);
v___x_2017_ = v_reuseFailAlloc_2021_;
goto v_reusejp_2016_;
}
v_reusejp_2016_:
{
lean_object* v___x_2019_; 
if (v_isShared_2008_ == 0)
{
lean_ctor_set(v___x_2007_, 0, v___x_2017_);
v___x_2019_ = v___x_2007_;
goto v_reusejp_2018_;
}
else
{
lean_object* v_reuseFailAlloc_2020_; 
v_reuseFailAlloc_2020_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2020_, 0, v___x_2017_);
v___x_2019_ = v_reuseFailAlloc_2020_;
goto v_reusejp_2018_;
}
v_reusejp_2018_:
{
return v___x_2019_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg(lean_object* v_k_2025_, lean_object* v_k_2026_, lean_object* v_t_2027_){
_start:
{
if (lean_obj_tag(v_t_2027_) == 0)
{
lean_object* v_size_2028_; lean_object* v_k_2029_; lean_object* v_v_2030_; lean_object* v_l_2031_; lean_object* v_r_2032_; lean_object* v___x_2034_; uint8_t v_isShared_2035_; uint8_t v_isSharedCheck_2047_; 
v_size_2028_ = lean_ctor_get(v_t_2027_, 0);
v_k_2029_ = lean_ctor_get(v_t_2027_, 1);
v_v_2030_ = lean_ctor_get(v_t_2027_, 2);
v_l_2031_ = lean_ctor_get(v_t_2027_, 3);
v_r_2032_ = lean_ctor_get(v_t_2027_, 4);
v_isSharedCheck_2047_ = !lean_is_exclusive(v_t_2027_);
if (v_isSharedCheck_2047_ == 0)
{
v___x_2034_ = v_t_2027_;
v_isShared_2035_ = v_isSharedCheck_2047_;
goto v_resetjp_2033_;
}
else
{
lean_inc(v_r_2032_);
lean_inc(v_l_2031_);
lean_inc(v_v_2030_);
lean_inc(v_k_2029_);
lean_inc(v_size_2028_);
lean_dec(v_t_2027_);
v___x_2034_ = lean_box(0);
v_isShared_2035_ = v_isSharedCheck_2047_;
goto v_resetjp_2033_;
}
v_resetjp_2033_:
{
uint8_t v___x_2036_; 
v___x_2036_ = l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0(v_k_2026_, v_k_2029_);
switch(v___x_2036_)
{
case 0:
{
lean_object* v_impl_2037_; lean_object* v___x_2038_; 
lean_del_object(v___x_2034_);
lean_dec(v_size_2028_);
v_impl_2037_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg(v_k_2025_, v_k_2026_, v_l_2031_);
v___x_2038_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_2029_, v_v_2030_, v_impl_2037_, v_r_2032_);
return v___x_2038_;
}
case 1:
{
lean_object* v___x_2039_; lean_object* v___x_2040_; lean_object* v_val_2041_; lean_object* v___x_2043_; 
lean_dec(v_k_2029_);
v___x_2039_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2039_, 0, v_v_2030_);
v___x_2040_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg___lam__0(v_k_2025_, v___x_2039_);
v_val_2041_ = lean_ctor_get(v___x_2040_, 0);
lean_inc(v_val_2041_);
lean_dec(v___x_2040_);
if (v_isShared_2035_ == 0)
{
lean_ctor_set(v___x_2034_, 2, v_val_2041_);
lean_ctor_set(v___x_2034_, 1, v_k_2026_);
v___x_2043_ = v___x_2034_;
goto v_reusejp_2042_;
}
else
{
lean_object* v_reuseFailAlloc_2044_; 
v_reuseFailAlloc_2044_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2044_, 0, v_size_2028_);
lean_ctor_set(v_reuseFailAlloc_2044_, 1, v_k_2026_);
lean_ctor_set(v_reuseFailAlloc_2044_, 2, v_val_2041_);
lean_ctor_set(v_reuseFailAlloc_2044_, 3, v_l_2031_);
lean_ctor_set(v_reuseFailAlloc_2044_, 4, v_r_2032_);
v___x_2043_ = v_reuseFailAlloc_2044_;
goto v_reusejp_2042_;
}
v_reusejp_2042_:
{
return v___x_2043_;
}
}
default: 
{
lean_object* v_impl_2045_; lean_object* v___x_2046_; 
lean_del_object(v___x_2034_);
lean_dec(v_size_2028_);
v_impl_2045_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg(v_k_2025_, v_k_2026_, v_r_2032_);
v___x_2046_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_2029_, v_v_2030_, v_l_2031_, v_impl_2045_);
return v___x_2046_;
}
}
}
}
else
{
lean_object* v___x_2048_; lean_object* v___x_2049_; lean_object* v_val_2050_; lean_object* v___x_2051_; lean_object* v___x_2052_; 
v___x_2048_ = lean_box(0);
v___x_2049_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg___lam__0(v_k_2025_, v___x_2048_);
v_val_2050_ = lean_ctor_get(v___x_2049_, 0);
lean_inc(v_val_2050_);
lean_dec(v___x_2049_);
v___x_2051_ = lean_unsigned_to_nat(1u);
v___x_2052_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2052_, 0, v___x_2051_);
lean_ctor_set(v___x_2052_, 1, v_k_2026_);
lean_ctor_set(v___x_2052_, 2, v_val_2050_);
lean_ctor_set(v___x_2052_, 3, v_t_2027_);
lean_ctor_set(v___x_2052_, 4, v_t_2027_);
return v___x_2052_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_NormLevel_addConst(lean_object* v_k_2053_, lean_object* v_path_2054_, lean_object* v_acc_2055_){
_start:
{
lean_object* v___x_2056_; uint8_t v___x_2057_; 
v___x_2056_ = lean_unsigned_to_nat(0u);
v___x_2057_ = lean_nat_dec_eq(v_k_2053_, v___x_2056_);
if (v___x_2057_ == 0)
{
lean_object* v___x_2058_; uint8_t v___x_2059_; 
v___x_2058_ = lean_unsigned_to_nat(1u);
v___x_2059_ = lean_nat_dec_eq(v_k_2053_, v___x_2058_);
if (v___x_2059_ == 0)
{
lean_object* v___x_2060_; 
v___x_2060_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg(v_k_2053_, v_path_2054_, v_acc_2055_);
return v___x_2060_;
}
else
{
uint8_t v___x_2061_; 
v___x_2061_ = l_List_isEmpty___redArg(v_path_2054_);
if (v___x_2061_ == 0)
{
lean_dec(v_path_2054_);
lean_dec(v_k_2053_);
return v_acc_2055_;
}
else
{
lean_object* v___x_2062_; 
v___x_2062_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg(v_k_2053_, v_path_2054_, v_acc_2055_);
return v___x_2062_;
}
}
}
else
{
lean_dec(v_path_2054_);
lean_dec(v_k_2053_);
return v_acc_2055_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0(lean_object* v_k_2063_, lean_object* v_k_2064_, lean_object* v_t_2065_, lean_object* v_hl_2066_){
_start:
{
lean_object* v___x_2067_; 
v___x_2067_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg(v_k_2063_, v_k_2064_, v_t_2065_);
return v___x_2067_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_normalizeAux(lean_object* v_l_2068_, lean_object* v_path_2069_, lean_object* v_k_2070_, lean_object* v_acc_2071_){
_start:
{
lean_object* v_v_2073_; 
switch(lean_obj_tag(v_l_2068_))
{
case 0:
{
lean_object* v___x_2082_; 
v___x_2082_ = l_Lean_Level_Canonical_NormLevel_addConst(v_k_2070_, v_path_2069_, v_acc_2071_);
return v___x_2082_;
}
case 1:
{
lean_object* v_a_2083_; lean_object* v___x_2084_; lean_object* v___x_2085_; 
v_a_2083_ = lean_ctor_get(v_l_2068_, 0);
lean_inc(v_a_2083_);
lean_dec_ref_known(v_l_2068_, 1);
v___x_2084_ = lean_unsigned_to_nat(1u);
v___x_2085_ = lean_nat_add(v_k_2070_, v___x_2084_);
lean_dec(v_k_2070_);
v_l_2068_ = v_a_2083_;
v_k_2070_ = v___x_2085_;
goto _start;
}
case 2:
{
lean_object* v_a_2087_; lean_object* v_a_2088_; lean_object* v___x_2089_; 
v_a_2087_ = lean_ctor_get(v_l_2068_, 0);
lean_inc(v_a_2087_);
v_a_2088_ = lean_ctor_get(v_l_2068_, 1);
lean_inc(v_a_2088_);
lean_dec_ref_known(v_l_2068_, 2);
lean_inc(v_k_2070_);
lean_inc(v_path_2069_);
v___x_2089_ = l_Lean_Level_Canonical_normalizeAux(v_a_2087_, v_path_2069_, v_k_2070_, v_acc_2071_);
v_l_2068_ = v_a_2088_;
v_acc_2071_ = v___x_2089_;
goto _start;
}
case 3:
{
lean_object* v_a_2091_; lean_object* v_a_2092_; lean_object* v_v_2094_; 
v_a_2091_ = lean_ctor_get(v_l_2068_, 0);
lean_inc(v_a_2091_);
v_a_2092_ = lean_ctor_get(v_l_2068_, 1);
lean_inc(v_a_2092_);
lean_dec_ref_known(v_l_2068_, 2);
switch(lean_obj_tag(v_a_2092_))
{
case 0:
{
lean_object* v___x_2106_; 
lean_dec(v_a_2091_);
v___x_2106_ = l_Lean_Level_Canonical_NormLevel_addConst(v_k_2070_, v_path_2069_, v_acc_2071_);
return v___x_2106_;
}
case 1:
{
lean_object* v_a_2107_; lean_object* v___x_2108_; lean_object* v___x_2109_; lean_object* v___x_2110_; 
v_a_2107_ = lean_ctor_get(v_a_2092_, 0);
lean_inc(v_a_2107_);
lean_dec_ref_known(v_a_2092_, 1);
v___x_2108_ = lean_unsigned_to_nat(1u);
v___x_2109_ = lean_nat_add(v_k_2070_, v___x_2108_);
lean_inc(v_path_2069_);
v___x_2110_ = l_Lean_Level_Canonical_normalizeAux(v_a_2091_, v_path_2069_, v_k_2070_, v_acc_2071_);
v_l_2068_ = v_a_2107_;
v_k_2070_ = v___x_2109_;
v_acc_2071_ = v___x_2110_;
goto _start;
}
case 2:
{
lean_object* v_a_2112_; lean_object* v_a_2113_; lean_object* v___x_2114_; lean_object* v___x_2115_; lean_object* v___x_2116_; 
v_a_2112_ = lean_ctor_get(v_a_2092_, 0);
lean_inc(v_a_2112_);
v_a_2113_ = lean_ctor_get(v_a_2092_, 1);
lean_inc(v_a_2113_);
lean_dec_ref_known(v_a_2092_, 2);
lean_inc(v_a_2091_);
v___x_2114_ = l_Lean_Level_imax___override(v_a_2091_, v_a_2113_);
v___x_2115_ = l_Lean_Level_imax___override(v_a_2091_, v_a_2112_);
lean_inc(v_k_2070_);
lean_inc(v_path_2069_);
v___x_2116_ = l_Lean_Level_Canonical_normalizeAux(v___x_2115_, v_path_2069_, v_k_2070_, v_acc_2071_);
v_l_2068_ = v___x_2114_;
v_acc_2071_ = v___x_2116_;
goto _start;
}
case 3:
{
lean_object* v_a_2118_; lean_object* v___x_2119_; lean_object* v___x_2120_; 
v_a_2118_ = lean_ctor_get(v_a_2092_, 1);
lean_inc(v_a_2118_);
v___x_2119_ = l_Lean_Level_imax___override(v_a_2091_, v_a_2118_);
lean_inc(v_k_2070_);
lean_inc(v_path_2069_);
v___x_2120_ = l_Lean_Level_Canonical_normalizeAux(v___x_2119_, v_path_2069_, v_k_2070_, v_acc_2071_);
v_l_2068_ = v_a_2092_;
v_acc_2071_ = v___x_2120_;
goto _start;
}
default: 
{
lean_object* v_a_2122_; 
v_a_2122_ = lean_ctor_get(v_a_2092_, 0);
lean_inc(v_a_2122_);
lean_dec(v_a_2092_);
v_v_2094_ = v_a_2122_;
goto v___jp_2093_;
}
}
v___jp_2093_:
{
lean_object* v___x_2095_; lean_object* v___x_2096_; 
v___x_2095_ = ((lean_object*)(l_Lean_Level_Canonical_instOrdName___closed__0));
lean_inc(v_path_2069_);
lean_inc(v_v_2094_);
v___x_2096_ = l_Lean_Level_Canonical_orderedInsert___redArg(v___x_2095_, v_v_2094_, v_path_2069_);
if (lean_obj_tag(v___x_2096_) == 0)
{
lean_object* v___x_2097_; uint8_t v___x_2098_; 
v___x_2097_ = lean_unsigned_to_nat(0u);
v___x_2098_ = lean_nat_dec_eq(v_k_2070_, v___x_2097_);
if (v___x_2098_ == 0)
{
lean_object* v___x_2099_; 
lean_inc(v_path_2069_);
lean_inc(v_k_2070_);
v___x_2099_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Lean_Level_Canonical_NormLevel_addVar_spec__1(v_v_2094_, v_k_2070_, v_path_2069_, v_acc_2071_);
v_l_2068_ = v_a_2091_;
v_acc_2071_ = v___x_2099_;
goto _start;
}
else
{
lean_dec(v_v_2094_);
v_l_2068_ = v_a_2091_;
goto _start;
}
}
else
{
lean_object* v_val_2102_; lean_object* v___x_2103_; lean_object* v___x_2104_; 
v_val_2102_ = lean_ctor_get(v___x_2096_, 0);
lean_inc_n(v_val_2102_, 2);
lean_dec_ref_known(v___x_2096_, 1);
lean_inc_n(v_k_2070_, 2);
v___x_2103_ = l_Lean_Level_Canonical_NormLevel_addConst(v_k_2070_, v_path_2069_, v_acc_2071_);
v___x_2104_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg(v_v_2094_, v_k_2070_, v_val_2102_, v___x_2103_);
v_l_2068_ = v_a_2091_;
v_path_2069_ = v_val_2102_;
v_acc_2071_ = v___x_2104_;
goto _start;
}
}
}
default: 
{
lean_object* v_a_2123_; 
v_a_2123_ = lean_ctor_get(v_l_2068_, 0);
lean_inc(v_a_2123_);
lean_dec(v_l_2068_);
v_v_2073_ = v_a_2123_;
goto v___jp_2072_;
}
}
v___jp_2072_:
{
lean_object* v___x_2074_; lean_object* v___x_2075_; 
v___x_2074_ = ((lean_object*)(l_Lean_Level_Canonical_instOrdName___closed__0));
lean_inc(v_path_2069_);
lean_inc(v_v_2073_);
v___x_2075_ = l_Lean_Level_Canonical_orderedInsert___redArg(v___x_2074_, v_v_2073_, v_path_2069_);
if (lean_obj_tag(v___x_2075_) == 0)
{
lean_object* v___x_2076_; uint8_t v___x_2077_; 
v___x_2076_ = lean_unsigned_to_nat(0u);
v___x_2077_ = lean_nat_dec_eq(v_k_2070_, v___x_2076_);
if (v___x_2077_ == 0)
{
lean_object* v___x_2078_; 
v___x_2078_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Lean_Level_Canonical_NormLevel_addVar_spec__1(v_v_2073_, v_k_2070_, v_path_2069_, v_acc_2071_);
return v___x_2078_;
}
else
{
lean_dec(v_v_2073_);
lean_dec(v_k_2070_);
lean_dec(v_path_2069_);
return v_acc_2071_;
}
}
else
{
lean_object* v_val_2079_; lean_object* v___x_2080_; lean_object* v___x_2081_; 
v_val_2079_ = lean_ctor_get(v___x_2075_, 0);
lean_inc(v_val_2079_);
lean_dec_ref_known(v___x_2075_, 1);
lean_inc(v_k_2070_);
v___x_2080_ = l_Lean_Level_Canonical_NormLevel_addConst(v_k_2070_, v_path_2069_, v_acc_2071_);
v___x_2081_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg(v_v_2073_, v_k_2070_, v_val_2079_, v___x_2080_);
return v___x_2081_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_Canonical_normalizeAux_match__3_splitter___redArg(lean_object* v_l_2124_, lean_object* v_h__1_2125_, lean_object* v_h__2_2126_, lean_object* v_h__3_2127_, lean_object* v_h__4_2128_, lean_object* v_h__5_2129_, lean_object* v_h__6_2130_, lean_object* v_h__7_2131_, lean_object* v_h__8_2132_, lean_object* v_h__9_2133_, lean_object* v_h__10_2134_, lean_object* v_h__11_2135_){
_start:
{
switch(lean_obj_tag(v_l_2124_))
{
case 0:
{
lean_object* v___x_2136_; lean_object* v___x_2137_; 
lean_dec(v_h__11_2135_);
lean_dec(v_h__10_2134_);
lean_dec(v_h__9_2133_);
lean_dec(v_h__8_2132_);
lean_dec(v_h__7_2131_);
lean_dec(v_h__6_2130_);
lean_dec(v_h__5_2129_);
lean_dec(v_h__4_2128_);
lean_dec(v_h__3_2127_);
lean_dec(v_h__2_2126_);
v___x_2136_ = lean_box(0);
v___x_2137_ = lean_apply_1(v_h__1_2125_, v___x_2136_);
return v___x_2137_;
}
case 1:
{
lean_object* v_a_2138_; lean_object* v___x_2139_; 
lean_dec(v_h__11_2135_);
lean_dec(v_h__10_2134_);
lean_dec(v_h__9_2133_);
lean_dec(v_h__8_2132_);
lean_dec(v_h__7_2131_);
lean_dec(v_h__6_2130_);
lean_dec(v_h__5_2129_);
lean_dec(v_h__4_2128_);
lean_dec(v_h__2_2126_);
lean_dec(v_h__1_2125_);
v_a_2138_ = lean_ctor_get(v_l_2124_, 0);
lean_inc(v_a_2138_);
lean_dec_ref_known(v_l_2124_, 1);
v___x_2139_ = lean_apply_1(v_h__3_2127_, v_a_2138_);
return v___x_2139_;
}
case 2:
{
lean_object* v_a_2140_; lean_object* v_a_2141_; lean_object* v___x_2142_; 
lean_dec(v_h__11_2135_);
lean_dec(v_h__10_2134_);
lean_dec(v_h__9_2133_);
lean_dec(v_h__8_2132_);
lean_dec(v_h__7_2131_);
lean_dec(v_h__6_2130_);
lean_dec(v_h__5_2129_);
lean_dec(v_h__3_2127_);
lean_dec(v_h__2_2126_);
lean_dec(v_h__1_2125_);
v_a_2140_ = lean_ctor_get(v_l_2124_, 0);
lean_inc(v_a_2140_);
v_a_2141_ = lean_ctor_get(v_l_2124_, 1);
lean_inc(v_a_2141_);
lean_dec_ref_known(v_l_2124_, 2);
v___x_2142_ = lean_apply_2(v_h__4_2128_, v_a_2140_, v_a_2141_);
return v___x_2142_;
}
case 3:
{
lean_object* v_a_2143_; 
lean_dec(v_h__11_2135_);
lean_dec(v_h__10_2134_);
lean_dec(v_h__4_2128_);
lean_dec(v_h__3_2127_);
lean_dec(v_h__1_2125_);
v_a_2143_ = lean_ctor_get(v_l_2124_, 1);
switch(lean_obj_tag(v_a_2143_))
{
case 0:
{
lean_object* v_a_2144_; lean_object* v___x_2145_; 
lean_dec(v_h__9_2133_);
lean_dec(v_h__8_2132_);
lean_dec(v_h__7_2131_);
lean_dec(v_h__6_2130_);
lean_dec(v_h__5_2129_);
v_a_2144_ = lean_ctor_get(v_l_2124_, 0);
lean_inc(v_a_2144_);
lean_dec_ref_known(v_l_2124_, 2);
v___x_2145_ = lean_apply_1(v_h__2_2126_, v_a_2144_);
return v___x_2145_;
}
case 1:
{
lean_object* v_a_2146_; lean_object* v_a_2147_; lean_object* v___x_2148_; 
lean_inc_ref(v_a_2143_);
lean_dec(v_h__9_2133_);
lean_dec(v_h__8_2132_);
lean_dec(v_h__7_2131_);
lean_dec(v_h__6_2130_);
lean_dec(v_h__2_2126_);
v_a_2146_ = lean_ctor_get(v_l_2124_, 0);
lean_inc(v_a_2146_);
lean_dec_ref_known(v_l_2124_, 2);
v_a_2147_ = lean_ctor_get(v_a_2143_, 0);
lean_inc(v_a_2147_);
lean_dec_ref_known(v_a_2143_, 1);
v___x_2148_ = lean_apply_2(v_h__5_2129_, v_a_2146_, v_a_2147_);
return v___x_2148_;
}
case 2:
{
lean_object* v_a_2149_; lean_object* v_a_2150_; lean_object* v_a_2151_; lean_object* v___x_2152_; 
lean_inc_ref(v_a_2143_);
lean_dec(v_h__9_2133_);
lean_dec(v_h__8_2132_);
lean_dec(v_h__7_2131_);
lean_dec(v_h__5_2129_);
lean_dec(v_h__2_2126_);
v_a_2149_ = lean_ctor_get(v_l_2124_, 0);
lean_inc(v_a_2149_);
lean_dec_ref_known(v_l_2124_, 2);
v_a_2150_ = lean_ctor_get(v_a_2143_, 0);
lean_inc(v_a_2150_);
v_a_2151_ = lean_ctor_get(v_a_2143_, 1);
lean_inc(v_a_2151_);
lean_dec_ref_known(v_a_2143_, 2);
v___x_2152_ = lean_apply_3(v_h__6_2130_, v_a_2149_, v_a_2150_, v_a_2151_);
return v___x_2152_;
}
case 3:
{
lean_object* v_a_2153_; lean_object* v_a_2154_; lean_object* v_a_2155_; lean_object* v___x_2156_; 
lean_inc_ref(v_a_2143_);
lean_dec(v_h__9_2133_);
lean_dec(v_h__8_2132_);
lean_dec(v_h__6_2130_);
lean_dec(v_h__5_2129_);
lean_dec(v_h__2_2126_);
v_a_2153_ = lean_ctor_get(v_l_2124_, 0);
lean_inc(v_a_2153_);
lean_dec_ref_known(v_l_2124_, 2);
v_a_2154_ = lean_ctor_get(v_a_2143_, 0);
lean_inc(v_a_2154_);
v_a_2155_ = lean_ctor_get(v_a_2143_, 1);
lean_inc(v_a_2155_);
lean_dec_ref_known(v_a_2143_, 2);
v___x_2156_ = lean_apply_3(v_h__7_2131_, v_a_2153_, v_a_2154_, v_a_2155_);
return v___x_2156_;
}
case 4:
{
lean_object* v_a_2157_; lean_object* v_a_2158_; lean_object* v___x_2159_; 
lean_inc_ref(v_a_2143_);
lean_dec(v_h__9_2133_);
lean_dec(v_h__7_2131_);
lean_dec(v_h__6_2130_);
lean_dec(v_h__5_2129_);
lean_dec(v_h__2_2126_);
v_a_2157_ = lean_ctor_get(v_l_2124_, 0);
lean_inc(v_a_2157_);
lean_dec_ref_known(v_l_2124_, 2);
v_a_2158_ = lean_ctor_get(v_a_2143_, 0);
lean_inc(v_a_2158_);
lean_dec_ref_known(v_a_2143_, 1);
v___x_2159_ = lean_apply_2(v_h__8_2132_, v_a_2157_, v_a_2158_);
return v___x_2159_;
}
default: 
{
lean_object* v_a_2160_; lean_object* v_a_2161_; lean_object* v___x_2162_; 
lean_inc_ref(v_a_2143_);
lean_dec(v_h__8_2132_);
lean_dec(v_h__7_2131_);
lean_dec(v_h__6_2130_);
lean_dec(v_h__5_2129_);
lean_dec(v_h__2_2126_);
v_a_2160_ = lean_ctor_get(v_l_2124_, 0);
lean_inc(v_a_2160_);
lean_dec_ref_known(v_l_2124_, 2);
v_a_2161_ = lean_ctor_get(v_a_2143_, 0);
lean_inc(v_a_2161_);
lean_dec_ref_known(v_a_2143_, 1);
v___x_2162_ = lean_apply_2(v_h__9_2133_, v_a_2160_, v_a_2161_);
return v___x_2162_;
}
}
}
case 4:
{
lean_object* v_a_2163_; lean_object* v___x_2164_; 
lean_dec(v_h__10_2134_);
lean_dec(v_h__9_2133_);
lean_dec(v_h__8_2132_);
lean_dec(v_h__7_2131_);
lean_dec(v_h__6_2130_);
lean_dec(v_h__5_2129_);
lean_dec(v_h__4_2128_);
lean_dec(v_h__3_2127_);
lean_dec(v_h__2_2126_);
lean_dec(v_h__1_2125_);
v_a_2163_ = lean_ctor_get(v_l_2124_, 0);
lean_inc(v_a_2163_);
lean_dec_ref_known(v_l_2124_, 1);
v___x_2164_ = lean_apply_1(v_h__11_2135_, v_a_2163_);
return v___x_2164_;
}
default: 
{
lean_object* v_a_2165_; lean_object* v___x_2166_; 
lean_dec(v_h__11_2135_);
lean_dec(v_h__9_2133_);
lean_dec(v_h__8_2132_);
lean_dec(v_h__7_2131_);
lean_dec(v_h__6_2130_);
lean_dec(v_h__5_2129_);
lean_dec(v_h__4_2128_);
lean_dec(v_h__3_2127_);
lean_dec(v_h__2_2126_);
lean_dec(v_h__1_2125_);
v_a_2165_ = lean_ctor_get(v_l_2124_, 0);
lean_inc(v_a_2165_);
lean_dec_ref_known(v_l_2124_, 1);
v___x_2166_ = lean_apply_1(v_h__10_2134_, v_a_2165_);
return v___x_2166_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_Canonical_normalizeAux_match__3_splitter(lean_object* v_motive_2167_, lean_object* v_l_2168_, lean_object* v_h__1_2169_, lean_object* v_h__2_2170_, lean_object* v_h__3_2171_, lean_object* v_h__4_2172_, lean_object* v_h__5_2173_, lean_object* v_h__6_2174_, lean_object* v_h__7_2175_, lean_object* v_h__8_2176_, lean_object* v_h__9_2177_, lean_object* v_h__10_2178_, lean_object* v_h__11_2179_){
_start:
{
switch(lean_obj_tag(v_l_2168_))
{
case 0:
{
lean_object* v___x_2180_; lean_object* v___x_2181_; 
lean_dec(v_h__11_2179_);
lean_dec(v_h__10_2178_);
lean_dec(v_h__9_2177_);
lean_dec(v_h__8_2176_);
lean_dec(v_h__7_2175_);
lean_dec(v_h__6_2174_);
lean_dec(v_h__5_2173_);
lean_dec(v_h__4_2172_);
lean_dec(v_h__3_2171_);
lean_dec(v_h__2_2170_);
v___x_2180_ = lean_box(0);
v___x_2181_ = lean_apply_1(v_h__1_2169_, v___x_2180_);
return v___x_2181_;
}
case 1:
{
lean_object* v_a_2182_; lean_object* v___x_2183_; 
lean_dec(v_h__11_2179_);
lean_dec(v_h__10_2178_);
lean_dec(v_h__9_2177_);
lean_dec(v_h__8_2176_);
lean_dec(v_h__7_2175_);
lean_dec(v_h__6_2174_);
lean_dec(v_h__5_2173_);
lean_dec(v_h__4_2172_);
lean_dec(v_h__2_2170_);
lean_dec(v_h__1_2169_);
v_a_2182_ = lean_ctor_get(v_l_2168_, 0);
lean_inc(v_a_2182_);
lean_dec_ref_known(v_l_2168_, 1);
v___x_2183_ = lean_apply_1(v_h__3_2171_, v_a_2182_);
return v___x_2183_;
}
case 2:
{
lean_object* v_a_2184_; lean_object* v_a_2185_; lean_object* v___x_2186_; 
lean_dec(v_h__11_2179_);
lean_dec(v_h__10_2178_);
lean_dec(v_h__9_2177_);
lean_dec(v_h__8_2176_);
lean_dec(v_h__7_2175_);
lean_dec(v_h__6_2174_);
lean_dec(v_h__5_2173_);
lean_dec(v_h__3_2171_);
lean_dec(v_h__2_2170_);
lean_dec(v_h__1_2169_);
v_a_2184_ = lean_ctor_get(v_l_2168_, 0);
lean_inc(v_a_2184_);
v_a_2185_ = lean_ctor_get(v_l_2168_, 1);
lean_inc(v_a_2185_);
lean_dec_ref_known(v_l_2168_, 2);
v___x_2186_ = lean_apply_2(v_h__4_2172_, v_a_2184_, v_a_2185_);
return v___x_2186_;
}
case 3:
{
lean_object* v_a_2187_; 
lean_dec(v_h__11_2179_);
lean_dec(v_h__10_2178_);
lean_dec(v_h__4_2172_);
lean_dec(v_h__3_2171_);
lean_dec(v_h__1_2169_);
v_a_2187_ = lean_ctor_get(v_l_2168_, 1);
switch(lean_obj_tag(v_a_2187_))
{
case 0:
{
lean_object* v_a_2188_; lean_object* v___x_2189_; 
lean_dec(v_h__9_2177_);
lean_dec(v_h__8_2176_);
lean_dec(v_h__7_2175_);
lean_dec(v_h__6_2174_);
lean_dec(v_h__5_2173_);
v_a_2188_ = lean_ctor_get(v_l_2168_, 0);
lean_inc(v_a_2188_);
lean_dec_ref_known(v_l_2168_, 2);
v___x_2189_ = lean_apply_1(v_h__2_2170_, v_a_2188_);
return v___x_2189_;
}
case 1:
{
lean_object* v_a_2190_; lean_object* v_a_2191_; lean_object* v___x_2192_; 
lean_inc_ref(v_a_2187_);
lean_dec(v_h__9_2177_);
lean_dec(v_h__8_2176_);
lean_dec(v_h__7_2175_);
lean_dec(v_h__6_2174_);
lean_dec(v_h__2_2170_);
v_a_2190_ = lean_ctor_get(v_l_2168_, 0);
lean_inc(v_a_2190_);
lean_dec_ref_known(v_l_2168_, 2);
v_a_2191_ = lean_ctor_get(v_a_2187_, 0);
lean_inc(v_a_2191_);
lean_dec_ref_known(v_a_2187_, 1);
v___x_2192_ = lean_apply_2(v_h__5_2173_, v_a_2190_, v_a_2191_);
return v___x_2192_;
}
case 2:
{
lean_object* v_a_2193_; lean_object* v_a_2194_; lean_object* v_a_2195_; lean_object* v___x_2196_; 
lean_inc_ref(v_a_2187_);
lean_dec(v_h__9_2177_);
lean_dec(v_h__8_2176_);
lean_dec(v_h__7_2175_);
lean_dec(v_h__5_2173_);
lean_dec(v_h__2_2170_);
v_a_2193_ = lean_ctor_get(v_l_2168_, 0);
lean_inc(v_a_2193_);
lean_dec_ref_known(v_l_2168_, 2);
v_a_2194_ = lean_ctor_get(v_a_2187_, 0);
lean_inc(v_a_2194_);
v_a_2195_ = lean_ctor_get(v_a_2187_, 1);
lean_inc(v_a_2195_);
lean_dec_ref_known(v_a_2187_, 2);
v___x_2196_ = lean_apply_3(v_h__6_2174_, v_a_2193_, v_a_2194_, v_a_2195_);
return v___x_2196_;
}
case 3:
{
lean_object* v_a_2197_; lean_object* v_a_2198_; lean_object* v_a_2199_; lean_object* v___x_2200_; 
lean_inc_ref(v_a_2187_);
lean_dec(v_h__9_2177_);
lean_dec(v_h__8_2176_);
lean_dec(v_h__6_2174_);
lean_dec(v_h__5_2173_);
lean_dec(v_h__2_2170_);
v_a_2197_ = lean_ctor_get(v_l_2168_, 0);
lean_inc(v_a_2197_);
lean_dec_ref_known(v_l_2168_, 2);
v_a_2198_ = lean_ctor_get(v_a_2187_, 0);
lean_inc(v_a_2198_);
v_a_2199_ = lean_ctor_get(v_a_2187_, 1);
lean_inc(v_a_2199_);
lean_dec_ref_known(v_a_2187_, 2);
v___x_2200_ = lean_apply_3(v_h__7_2175_, v_a_2197_, v_a_2198_, v_a_2199_);
return v___x_2200_;
}
case 4:
{
lean_object* v_a_2201_; lean_object* v_a_2202_; lean_object* v___x_2203_; 
lean_inc_ref(v_a_2187_);
lean_dec(v_h__9_2177_);
lean_dec(v_h__7_2175_);
lean_dec(v_h__6_2174_);
lean_dec(v_h__5_2173_);
lean_dec(v_h__2_2170_);
v_a_2201_ = lean_ctor_get(v_l_2168_, 0);
lean_inc(v_a_2201_);
lean_dec_ref_known(v_l_2168_, 2);
v_a_2202_ = lean_ctor_get(v_a_2187_, 0);
lean_inc(v_a_2202_);
lean_dec_ref_known(v_a_2187_, 1);
v___x_2203_ = lean_apply_2(v_h__8_2176_, v_a_2201_, v_a_2202_);
return v___x_2203_;
}
default: 
{
lean_object* v_a_2204_; lean_object* v_a_2205_; lean_object* v___x_2206_; 
lean_inc_ref(v_a_2187_);
lean_dec(v_h__8_2176_);
lean_dec(v_h__7_2175_);
lean_dec(v_h__6_2174_);
lean_dec(v_h__5_2173_);
lean_dec(v_h__2_2170_);
v_a_2204_ = lean_ctor_get(v_l_2168_, 0);
lean_inc(v_a_2204_);
lean_dec_ref_known(v_l_2168_, 2);
v_a_2205_ = lean_ctor_get(v_a_2187_, 0);
lean_inc(v_a_2205_);
lean_dec_ref_known(v_a_2187_, 1);
v___x_2206_ = lean_apply_2(v_h__9_2177_, v_a_2204_, v_a_2205_);
return v___x_2206_;
}
}
}
case 4:
{
lean_object* v_a_2207_; lean_object* v___x_2208_; 
lean_dec(v_h__10_2178_);
lean_dec(v_h__9_2177_);
lean_dec(v_h__8_2176_);
lean_dec(v_h__7_2175_);
lean_dec(v_h__6_2174_);
lean_dec(v_h__5_2173_);
lean_dec(v_h__4_2172_);
lean_dec(v_h__3_2171_);
lean_dec(v_h__2_2170_);
lean_dec(v_h__1_2169_);
v_a_2207_ = lean_ctor_get(v_l_2168_, 0);
lean_inc(v_a_2207_);
lean_dec_ref_known(v_l_2168_, 1);
v___x_2208_ = lean_apply_1(v_h__11_2179_, v_a_2207_);
return v___x_2208_;
}
default: 
{
lean_object* v_a_2209_; lean_object* v___x_2210_; 
lean_dec(v_h__11_2179_);
lean_dec(v_h__9_2177_);
lean_dec(v_h__8_2176_);
lean_dec(v_h__7_2175_);
lean_dec(v_h__6_2174_);
lean_dec(v_h__5_2173_);
lean_dec(v_h__4_2172_);
lean_dec(v_h__3_2171_);
lean_dec(v_h__2_2170_);
lean_dec(v_h__1_2169_);
v_a_2209_ = lean_ctor_get(v_l_2168_, 0);
lean_inc(v_a_2209_);
lean_dec_ref_known(v_l_2168_, 1);
v___x_2210_ = lean_apply_1(v_h__10_2178_, v_a_2209_);
return v___x_2210_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_Canonical_normalizeAux_match__1_splitter___redArg(lean_object* v_x_2211_, lean_object* v_h__1_2212_, lean_object* v_h__2_2213_){
_start:
{
if (lean_obj_tag(v_x_2211_) == 0)
{
lean_object* v___x_2214_; lean_object* v___x_2215_; 
lean_dec(v_h__1_2212_);
v___x_2214_ = lean_box(0);
v___x_2215_ = lean_apply_1(v_h__2_2213_, v___x_2214_);
return v___x_2215_;
}
else
{
lean_object* v_val_2216_; lean_object* v___x_2217_; 
lean_dec(v_h__2_2213_);
v_val_2216_ = lean_ctor_get(v_x_2211_, 0);
lean_inc(v_val_2216_);
lean_dec_ref_known(v_x_2211_, 1);
v___x_2217_ = lean_apply_1(v_h__1_2212_, v_val_2216_);
return v___x_2217_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_Canonical_normalizeAux_match__1_splitter(lean_object* v_motive_2218_, lean_object* v_x_2219_, lean_object* v_h__1_2220_, lean_object* v_h__2_2221_){
_start:
{
if (lean_obj_tag(v_x_2219_) == 0)
{
lean_object* v___x_2222_; lean_object* v___x_2223_; 
lean_dec(v_h__1_2220_);
v___x_2222_ = lean_box(0);
v___x_2223_ = lean_apply_1(v_h__2_2221_, v___x_2222_);
return v___x_2223_;
}
else
{
lean_object* v_val_2224_; lean_object* v___x_2225_; 
lean_dec(v_h__2_2221_);
v_val_2224_ = lean_ctor_get(v_x_2219_, 0);
lean_inc(v_val_2224_);
lean_dec_ref_known(v_x_2219_, 1);
v___x_2225_ = lean_apply_1(v_h__1_2220_, v_val_2224_);
return v___x_2225_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_subsumeVars(lean_object* v_x_2226_, lean_object* v_x_2227_){
_start:
{
if (lean_obj_tag(v_x_2226_) == 0)
{
lean_dec(v_x_2227_);
return v_x_2226_;
}
else
{
if (lean_obj_tag(v_x_2227_) == 0)
{
return v_x_2226_;
}
else
{
lean_object* v_head_2228_; lean_object* v_head_2229_; lean_object* v_tail_2230_; lean_object* v_tail_2231_; lean_object* v_var_2232_; lean_object* v_offset_2233_; lean_object* v_var_2234_; lean_object* v_offset_2235_; uint8_t v___x_2236_; 
v_head_2228_ = lean_ctor_get(v_x_2226_, 0);
v_head_2229_ = lean_ctor_get(v_x_2227_, 0);
v_tail_2230_ = lean_ctor_get(v_x_2226_, 1);
v_tail_2231_ = lean_ctor_get(v_x_2227_, 1);
v_var_2232_ = lean_ctor_get(v_head_2228_, 0);
v_offset_2233_ = lean_ctor_get(v_head_2228_, 1);
v_var_2234_ = lean_ctor_get(v_head_2229_, 0);
v_offset_2235_ = lean_ctor_get(v_head_2229_, 1);
v___x_2236_ = l_Lean_Name_cmp(v_var_2232_, v_var_2234_);
switch(v___x_2236_)
{
case 0:
{
lean_object* v___x_2238_; uint8_t v_isShared_2239_; uint8_t v_isSharedCheck_2244_; 
lean_inc(v_tail_2230_);
lean_inc(v_head_2228_);
v_isSharedCheck_2244_ = !lean_is_exclusive(v_x_2226_);
if (v_isSharedCheck_2244_ == 0)
{
lean_object* v_unused_2245_; lean_object* v_unused_2246_; 
v_unused_2245_ = lean_ctor_get(v_x_2226_, 1);
lean_dec(v_unused_2245_);
v_unused_2246_ = lean_ctor_get(v_x_2226_, 0);
lean_dec(v_unused_2246_);
v___x_2238_ = v_x_2226_;
v_isShared_2239_ = v_isSharedCheck_2244_;
goto v_resetjp_2237_;
}
else
{
lean_dec(v_x_2226_);
v___x_2238_ = lean_box(0);
v_isShared_2239_ = v_isSharedCheck_2244_;
goto v_resetjp_2237_;
}
v_resetjp_2237_:
{
lean_object* v___x_2240_; lean_object* v___x_2242_; 
v___x_2240_ = l_Lean_Level_Canonical_subsumeVars(v_tail_2230_, v_x_2227_);
if (v_isShared_2239_ == 0)
{
lean_ctor_set(v___x_2238_, 1, v___x_2240_);
v___x_2242_ = v___x_2238_;
goto v_reusejp_2241_;
}
else
{
lean_object* v_reuseFailAlloc_2243_; 
v_reuseFailAlloc_2243_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2243_, 0, v_head_2228_);
lean_ctor_set(v_reuseFailAlloc_2243_, 1, v___x_2240_);
v___x_2242_ = v_reuseFailAlloc_2243_;
goto v_reusejp_2241_;
}
v_reusejp_2241_:
{
return v___x_2242_;
}
}
}
case 1:
{
lean_object* v___x_2248_; uint8_t v_isShared_2249_; uint8_t v_isSharedCheck_2256_; 
lean_inc(v_offset_2235_);
lean_inc(v_tail_2231_);
lean_inc(v_tail_2230_);
lean_inc(v_head_2228_);
lean_dec_ref_known(v_x_2226_, 2);
v_isSharedCheck_2256_ = !lean_is_exclusive(v_x_2227_);
if (v_isSharedCheck_2256_ == 0)
{
lean_object* v_unused_2257_; lean_object* v_unused_2258_; 
v_unused_2257_ = lean_ctor_get(v_x_2227_, 1);
lean_dec(v_unused_2257_);
v_unused_2258_ = lean_ctor_get(v_x_2227_, 0);
lean_dec(v_unused_2258_);
v___x_2248_ = v_x_2227_;
v_isShared_2249_ = v_isSharedCheck_2256_;
goto v_resetjp_2247_;
}
else
{
lean_dec(v_x_2227_);
v___x_2248_ = lean_box(0);
v_isShared_2249_ = v_isSharedCheck_2256_;
goto v_resetjp_2247_;
}
v_resetjp_2247_:
{
uint8_t v___x_2250_; 
v___x_2250_ = lean_nat_dec_le(v_offset_2233_, v_offset_2235_);
lean_dec(v_offset_2235_);
if (v___x_2250_ == 0)
{
lean_object* v___x_2251_; lean_object* v___x_2253_; 
v___x_2251_ = l_Lean_Level_Canonical_subsumeVars(v_tail_2230_, v_tail_2231_);
if (v_isShared_2249_ == 0)
{
lean_ctor_set(v___x_2248_, 1, v___x_2251_);
lean_ctor_set(v___x_2248_, 0, v_head_2228_);
v___x_2253_ = v___x_2248_;
goto v_reusejp_2252_;
}
else
{
lean_object* v_reuseFailAlloc_2254_; 
v_reuseFailAlloc_2254_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2254_, 0, v_head_2228_);
lean_ctor_set(v_reuseFailAlloc_2254_, 1, v___x_2251_);
v___x_2253_ = v_reuseFailAlloc_2254_;
goto v_reusejp_2252_;
}
v_reusejp_2252_:
{
return v___x_2253_;
}
}
else
{
lean_del_object(v___x_2248_);
lean_dec(v_head_2228_);
v_x_2226_ = v_tail_2230_;
v_x_2227_ = v_tail_2231_;
goto _start;
}
}
}
default: 
{
lean_inc(v_tail_2231_);
lean_dec_ref_known(v_x_2227_, 2);
v_x_2227_ = v_tail_2231_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_Canonical_subsumeVars_match__1_splitter___redArg(lean_object* v_x_2260_, lean_object* v_x_2261_, lean_object* v_h__1_2262_, lean_object* v_h__2_2263_, lean_object* v_h__3_2264_){
_start:
{
if (lean_obj_tag(v_x_2260_) == 0)
{
lean_object* v___x_2265_; 
lean_dec(v_h__3_2264_);
lean_dec(v_h__2_2263_);
v___x_2265_ = lean_apply_1(v_h__1_2262_, v_x_2261_);
return v___x_2265_;
}
else
{
lean_dec(v_h__1_2262_);
if (lean_obj_tag(v_x_2261_) == 0)
{
lean_object* v___x_2266_; 
lean_dec(v_h__3_2264_);
v___x_2266_ = lean_apply_2(v_h__2_2263_, v_x_2260_, lean_box(0));
return v___x_2266_;
}
else
{
lean_object* v_head_2267_; lean_object* v_tail_2268_; lean_object* v_head_2269_; lean_object* v_tail_2270_; lean_object* v___x_2271_; 
lean_dec(v_h__2_2263_);
v_head_2267_ = lean_ctor_get(v_x_2260_, 0);
lean_inc(v_head_2267_);
v_tail_2268_ = lean_ctor_get(v_x_2260_, 1);
lean_inc(v_tail_2268_);
lean_dec_ref_known(v_x_2260_, 2);
v_head_2269_ = lean_ctor_get(v_x_2261_, 0);
lean_inc(v_head_2269_);
v_tail_2270_ = lean_ctor_get(v_x_2261_, 1);
lean_inc(v_tail_2270_);
lean_dec_ref_known(v_x_2261_, 2);
v___x_2271_ = lean_apply_4(v_h__3_2264_, v_head_2267_, v_tail_2268_, v_head_2269_, v_tail_2270_);
return v___x_2271_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_Canonical_subsumeVars_match__1_splitter(lean_object* v_motive_2272_, lean_object* v_x_2273_, lean_object* v_x_2274_, lean_object* v_h__1_2275_, lean_object* v_h__2_2276_, lean_object* v_h__3_2277_){
_start:
{
if (lean_obj_tag(v_x_2273_) == 0)
{
lean_object* v___x_2278_; 
lean_dec(v_h__3_2277_);
lean_dec(v_h__2_2276_);
v___x_2278_ = lean_apply_1(v_h__1_2275_, v_x_2274_);
return v___x_2278_;
}
else
{
lean_dec(v_h__1_2275_);
if (lean_obj_tag(v_x_2274_) == 0)
{
lean_object* v___x_2279_; 
lean_dec(v_h__3_2277_);
v___x_2279_ = lean_apply_2(v_h__2_2276_, v_x_2273_, lean_box(0));
return v___x_2279_;
}
else
{
lean_object* v_head_2280_; lean_object* v_tail_2281_; lean_object* v_head_2282_; lean_object* v_tail_2283_; lean_object* v___x_2284_; 
lean_dec(v_h__2_2276_);
v_head_2280_ = lean_ctor_get(v_x_2273_, 0);
lean_inc(v_head_2280_);
v_tail_2281_ = lean_ctor_get(v_x_2273_, 1);
lean_inc(v_tail_2281_);
lean_dec_ref_known(v_x_2273_, 2);
v_head_2282_ = lean_ctor_get(v_x_2274_, 0);
lean_inc(v_head_2282_);
v_tail_2283_ = lean_ctor_get(v_x_2274_, 1);
lean_inc(v_tail_2283_);
lean_dec_ref_known(v_x_2274_, 2);
v___x_2284_ = lean_apply_4(v_h__3_2277_, v_head_2280_, v_tail_2281_, v_head_2282_, v_tail_2283_);
return v___x_2284_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_Canonical_subset_match__1_splitter___redArg(uint8_t v_x_2285_, lean_object* v_h__1_2286_, lean_object* v_h__2_2287_, lean_object* v_h__3_2288_){
_start:
{
switch(v_x_2285_)
{
case 0:
{
lean_object* v___x_2289_; lean_object* v___x_2290_; 
lean_dec(v_h__3_2288_);
lean_dec(v_h__2_2287_);
v___x_2289_ = lean_box(0);
v___x_2290_ = lean_apply_1(v_h__1_2286_, v___x_2289_);
return v___x_2290_;
}
case 1:
{
lean_object* v___x_2291_; lean_object* v___x_2292_; 
lean_dec(v_h__3_2288_);
lean_dec(v_h__1_2286_);
v___x_2291_ = lean_box(0);
v___x_2292_ = lean_apply_1(v_h__2_2287_, v___x_2291_);
return v___x_2292_;
}
default: 
{
lean_object* v___x_2293_; lean_object* v___x_2294_; 
lean_dec(v_h__2_2287_);
lean_dec(v_h__1_2286_);
v___x_2293_ = lean_box(0);
v___x_2294_ = lean_apply_1(v_h__3_2288_, v___x_2293_);
return v___x_2294_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_Canonical_subset_match__1_splitter___redArg___boxed(lean_object* v_x_2295_, lean_object* v_h__1_2296_, lean_object* v_h__2_2297_, lean_object* v_h__3_2298_){
_start:
{
uint8_t v_x_33__boxed_2299_; lean_object* v_res_2300_; 
v_x_33__boxed_2299_ = lean_unbox(v_x_2295_);
v_res_2300_ = l___private_Lean_Level_0__Lean_Level_Canonical_subset_match__1_splitter___redArg(v_x_33__boxed_2299_, v_h__1_2296_, v_h__2_2297_, v_h__3_2298_);
return v_res_2300_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_Canonical_subset_match__1_splitter(lean_object* v_motive_2301_, uint8_t v_x_2302_, lean_object* v_h__1_2303_, lean_object* v_h__2_2304_, lean_object* v_h__3_2305_){
_start:
{
switch(v_x_2302_)
{
case 0:
{
lean_object* v___x_2306_; lean_object* v___x_2307_; 
lean_dec(v_h__3_2305_);
lean_dec(v_h__2_2304_);
v___x_2306_ = lean_box(0);
v___x_2307_ = lean_apply_1(v_h__1_2303_, v___x_2306_);
return v___x_2307_;
}
case 1:
{
lean_object* v___x_2308_; lean_object* v___x_2309_; 
lean_dec(v_h__3_2305_);
lean_dec(v_h__1_2303_);
v___x_2308_ = lean_box(0);
v___x_2309_ = lean_apply_1(v_h__2_2304_, v___x_2308_);
return v___x_2309_;
}
default: 
{
lean_object* v___x_2310_; lean_object* v___x_2311_; 
lean_dec(v_h__2_2304_);
lean_dec(v_h__1_2303_);
v___x_2310_ = lean_box(0);
v___x_2311_ = lean_apply_1(v_h__3_2305_, v___x_2310_);
return v___x_2311_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_Canonical_subset_match__1_splitter___boxed(lean_object* v_motive_2312_, lean_object* v_x_2313_, lean_object* v_h__1_2314_, lean_object* v_h__2_2315_, lean_object* v_h__3_2316_){
_start:
{
uint8_t v_x_48__boxed_2317_; lean_object* v_res_2318_; 
v_x_48__boxed_2317_ = lean_unbox(v_x_2313_);
v_res_2318_ = l___private_Lean_Level_0__Lean_Level_Canonical_subset_match__1_splitter(v_motive_2312_, v_x_48__boxed_2317_, v_h__1_2314_, v_h__2_2315_, v_h__3_2316_);
return v_res_2318_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Level_Canonical_Node_subsumeBy_spec__0(lean_object* v_x_2319_, lean_object* v_x_2320_){
_start:
{
if (lean_obj_tag(v_x_2320_) == 0)
{
lean_inc(v_x_2319_);
return v_x_2319_;
}
else
{
lean_object* v_head_2321_; lean_object* v_tail_2322_; lean_object* v_offset_2323_; uint8_t v___x_2324_; 
v_head_2321_ = lean_ctor_get(v_x_2320_, 0);
v_tail_2322_ = lean_ctor_get(v_x_2320_, 1);
v_offset_2323_ = lean_ctor_get(v_head_2321_, 1);
v___x_2324_ = lean_nat_dec_le(v_x_2319_, v_offset_2323_);
if (v___x_2324_ == 0)
{
v_x_2320_ = v_tail_2322_;
goto _start;
}
else
{
v_x_2319_ = v_offset_2323_;
v_x_2320_ = v_tail_2322_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Level_Canonical_Node_subsumeBy_spec__0___boxed(lean_object* v_x_2327_, lean_object* v_x_2328_){
_start:
{
lean_object* v_res_2329_; 
v_res_2329_ = l_List_foldl___at___00Lean_Level_Canonical_Node_subsumeBy_spec__0(v_x_2327_, v_x_2328_);
lean_dec(v_x_2328_);
lean_dec(v_x_2327_);
return v_res_2329_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_Node_subsumeBy(uint8_t v_same_2330_, lean_object* v_n_u2081_2331_, lean_object* v_n_u2082_2332_){
_start:
{
lean_object* v___y_2334_; lean_object* v_const_2347_; lean_object* v_var_2348_; lean_object* v___x_2349_; uint8_t v___x_2359_; 
v_const_2347_ = lean_ctor_get(v_n_u2081_2331_, 0);
v_var_2348_ = lean_ctor_get(v_n_u2081_2331_, 1);
v___x_2349_ = lean_unsigned_to_nat(0u);
v___x_2359_ = lean_nat_dec_eq(v_const_2347_, v___x_2349_);
if (v___x_2359_ == 0)
{
if (v_same_2330_ == 0)
{
lean_object* v_const_2360_; uint8_t v___x_2361_; 
v_const_2360_ = lean_ctor_get(v_n_u2082_2332_, 0);
v___x_2361_ = lean_nat_dec_lt(v_const_2360_, v_const_2347_);
if (v___x_2361_ == 0)
{
lean_inc(v_var_2348_);
lean_dec_ref(v_n_u2081_2331_);
goto v___jp_2350_;
}
else
{
goto v___jp_2352_;
}
}
else
{
goto v___jp_2352_;
}
}
else
{
v___y_2334_ = v_n_u2081_2331_;
goto v___jp_2333_;
}
v___jp_2333_:
{
if (v_same_2330_ == 0)
{
lean_object* v_var_2335_; uint8_t v___x_2336_; 
v_var_2335_ = lean_ctor_get(v_n_u2082_2332_, 1);
lean_inc(v_var_2335_);
lean_dec_ref(v_n_u2082_2332_);
v___x_2336_ = l_List_isEmpty___redArg(v_var_2335_);
if (v___x_2336_ == 0)
{
lean_object* v_const_2337_; lean_object* v_var_2338_; lean_object* v___x_2340_; uint8_t v_isShared_2341_; uint8_t v_isSharedCheck_2346_; 
v_const_2337_ = lean_ctor_get(v___y_2334_, 0);
v_var_2338_ = lean_ctor_get(v___y_2334_, 1);
v_isSharedCheck_2346_ = !lean_is_exclusive(v___y_2334_);
if (v_isSharedCheck_2346_ == 0)
{
v___x_2340_ = v___y_2334_;
v_isShared_2341_ = v_isSharedCheck_2346_;
goto v_resetjp_2339_;
}
else
{
lean_inc(v_var_2338_);
lean_inc(v_const_2337_);
lean_dec(v___y_2334_);
v___x_2340_ = lean_box(0);
v_isShared_2341_ = v_isSharedCheck_2346_;
goto v_resetjp_2339_;
}
v_resetjp_2339_:
{
lean_object* v___x_2342_; lean_object* v___x_2344_; 
v___x_2342_ = l_Lean_Level_Canonical_subsumeVars(v_var_2338_, v_var_2335_);
if (v_isShared_2341_ == 0)
{
lean_ctor_set(v___x_2340_, 1, v___x_2342_);
v___x_2344_ = v___x_2340_;
goto v_reusejp_2343_;
}
else
{
lean_object* v_reuseFailAlloc_2345_; 
v_reuseFailAlloc_2345_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2345_, 0, v_const_2337_);
lean_ctor_set(v_reuseFailAlloc_2345_, 1, v___x_2342_);
v___x_2344_ = v_reuseFailAlloc_2345_;
goto v_reusejp_2343_;
}
v_reusejp_2343_:
{
return v___x_2344_;
}
}
}
else
{
lean_dec(v_var_2335_);
return v___y_2334_;
}
}
else
{
lean_dec_ref(v_n_u2082_2332_);
return v___y_2334_;
}
}
v___jp_2350_:
{
lean_object* v___x_2351_; 
v___x_2351_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2351_, 0, v___x_2349_);
lean_ctor_set(v___x_2351_, 1, v_var_2348_);
v___y_2334_ = v___x_2351_;
goto v___jp_2333_;
}
v___jp_2352_:
{
lean_object* v_var_2353_; uint8_t v___x_2354_; 
v_var_2353_ = lean_ctor_get(v_n_u2082_2332_, 1);
v___x_2354_ = l_List_isEmpty___redArg(v_var_2353_);
if (v___x_2354_ == 0)
{
lean_object* v___x_2355_; lean_object* v___x_2356_; lean_object* v___x_2357_; uint8_t v___x_2358_; 
v___x_2355_ = l_List_foldl___at___00Lean_Level_Canonical_Node_subsumeBy_spec__0(v___x_2349_, v_var_2353_);
v___x_2356_ = lean_unsigned_to_nat(1u);
v___x_2357_ = lean_nat_add(v___x_2355_, v___x_2356_);
lean_dec(v___x_2355_);
v___x_2358_ = lean_nat_dec_lt(v___x_2357_, v_const_2347_);
lean_dec(v___x_2357_);
if (v___x_2358_ == 0)
{
lean_inc(v_var_2348_);
lean_dec_ref(v_n_u2081_2331_);
goto v___jp_2350_;
}
else
{
v___y_2334_ = v_n_u2081_2331_;
goto v___jp_2333_;
}
}
else
{
v___y_2334_ = v_n_u2081_2331_;
goto v___jp_2333_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_Node_subsumeBy___boxed(lean_object* v_same_2362_, lean_object* v_n_u2081_2363_, lean_object* v_n_u2082_2364_){
_start:
{
uint8_t v_same_boxed_2365_; lean_object* v_res_2366_; 
v_same_boxed_2365_ = lean_unbox(v_same_2362_);
v_res_2366_ = l_Lean_Level_Canonical_Node_subsumeBy(v_same_boxed_2365_, v_n_u2081_2363_, v_n_u2082_2364_);
return v_res_2366_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_Node_subsume(lean_object* v_p_u2081_2367_, lean_object* v_n_u2081_2368_, lean_object* v_p_u2082_2369_, lean_object* v_n_u2082_2370_){
_start:
{
lean_object* v___x_2371_; uint8_t v___x_2372_; 
v___x_2371_ = ((lean_object*)(l_Lean_Level_Canonical_instOrdName___closed__0));
lean_inc(v_p_u2081_2367_);
lean_inc(v_p_u2082_2369_);
v___x_2372_ = l_Lean_Level_Canonical_subset___redArg(v___x_2371_, v_p_u2082_2369_, v_p_u2081_2367_);
if (v___x_2372_ == 0)
{
lean_dec_ref(v_n_u2082_2370_);
lean_dec(v_p_u2082_2369_);
lean_dec(v_p_u2081_2367_);
return v_n_u2081_2368_;
}
else
{
lean_object* v___x_2373_; lean_object* v___x_2374_; uint8_t v___x_2375_; lean_object* v___x_2376_; 
v___x_2373_ = l_List_lengthTR___redArg(v_p_u2081_2367_);
lean_dec(v_p_u2081_2367_);
v___x_2374_ = l_List_lengthTR___redArg(v_p_u2082_2369_);
lean_dec(v_p_u2082_2369_);
v___x_2375_ = lean_nat_dec_eq(v___x_2373_, v___x_2374_);
lean_dec(v___x_2374_);
lean_dec(v___x_2373_);
v___x_2376_ = l_Lean_Level_Canonical_Node_subsumeBy(v___x_2375_, v_n_u2081_2368_, v_n_u2082_2370_);
return v___x_2376_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_minimize_spec__0_spec__0(lean_object* v_p_u2081_2377_, lean_object* v_init_2378_, lean_object* v_x_2379_){
_start:
{
if (lean_obj_tag(v_x_2379_) == 0)
{
lean_object* v_k_2380_; lean_object* v_v_2381_; lean_object* v_l_2382_; lean_object* v_r_2383_; lean_object* v___x_2384_; lean_object* v___x_2385_; 
v_k_2380_ = lean_ctor_get(v_x_2379_, 1);
lean_inc(v_k_2380_);
v_v_2381_ = lean_ctor_get(v_x_2379_, 2);
lean_inc(v_v_2381_);
v_l_2382_ = lean_ctor_get(v_x_2379_, 3);
lean_inc(v_l_2382_);
v_r_2383_ = lean_ctor_get(v_x_2379_, 4);
lean_inc(v_r_2383_);
lean_dec_ref_known(v_x_2379_, 5);
lean_inc_n(v_p_u2081_2377_, 2);
v___x_2384_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_minimize_spec__0_spec__0(v_p_u2081_2377_, v_init_2378_, v_l_2382_);
v___x_2385_ = l_Lean_Level_Canonical_Node_subsume(v_p_u2081_2377_, v___x_2384_, v_k_2380_, v_v_2381_);
v_init_2378_ = v___x_2385_;
v_x_2379_ = v_r_2383_;
goto _start;
}
else
{
lean_dec(v_p_u2081_2377_);
return v_init_2378_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_NormLevel_minimize(lean_object* v_acc_2387_, lean_object* v_p_u2081_2388_, lean_object* v_n_u2081_2389_){
_start:
{
lean_object* v___x_2390_; 
v___x_2390_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_minimize_spec__0_spec__0(v_p_u2081_2388_, v_n_u2081_2389_, v_acc_2387_);
return v___x_2390_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_minimize_spec__0(lean_object* v_p_u2081_2391_, lean_object* v_init_2392_, lean_object* v_t_2393_){
_start:
{
lean_object* v___x_2394_; 
v___x_2394_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_minimize_spec__0_spec__0(v_p_u2081_2391_, v_init_2392_, v_t_2393_);
return v___x_2394_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__0___redArg(lean_object* v_k_2395_, lean_object* v_v_2396_, lean_object* v_t_2397_){
_start:
{
if (lean_obj_tag(v_t_2397_) == 0)
{
lean_object* v_size_2398_; lean_object* v_k_2399_; lean_object* v_v_2400_; lean_object* v_l_2401_; lean_object* v_r_2402_; lean_object* v___x_2404_; uint8_t v_isShared_2405_; uint8_t v_isSharedCheck_2682_; 
v_size_2398_ = lean_ctor_get(v_t_2397_, 0);
v_k_2399_ = lean_ctor_get(v_t_2397_, 1);
v_v_2400_ = lean_ctor_get(v_t_2397_, 2);
v_l_2401_ = lean_ctor_get(v_t_2397_, 3);
v_r_2402_ = lean_ctor_get(v_t_2397_, 4);
v_isSharedCheck_2682_ = !lean_is_exclusive(v_t_2397_);
if (v_isSharedCheck_2682_ == 0)
{
v___x_2404_ = v_t_2397_;
v_isShared_2405_ = v_isSharedCheck_2682_;
goto v_resetjp_2403_;
}
else
{
lean_inc(v_r_2402_);
lean_inc(v_l_2401_);
lean_inc(v_v_2400_);
lean_inc(v_k_2399_);
lean_inc(v_size_2398_);
lean_dec(v_t_2397_);
v___x_2404_ = lean_box(0);
v_isShared_2405_ = v_isSharedCheck_2682_;
goto v_resetjp_2403_;
}
v_resetjp_2403_:
{
uint8_t v___x_2406_; 
v___x_2406_ = l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0(v_k_2395_, v_k_2399_);
switch(v___x_2406_)
{
case 0:
{
lean_object* v_impl_2407_; lean_object* v___x_2408_; 
lean_dec(v_size_2398_);
v_impl_2407_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__0___redArg(v_k_2395_, v_v_2396_, v_l_2401_);
v___x_2408_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_r_2402_) == 0)
{
lean_object* v_size_2409_; lean_object* v_size_2410_; lean_object* v_k_2411_; lean_object* v_v_2412_; lean_object* v_l_2413_; lean_object* v_r_2414_; lean_object* v___x_2415_; lean_object* v___x_2416_; uint8_t v___x_2417_; 
v_size_2409_ = lean_ctor_get(v_r_2402_, 0);
v_size_2410_ = lean_ctor_get(v_impl_2407_, 0);
v_k_2411_ = lean_ctor_get(v_impl_2407_, 1);
v_v_2412_ = lean_ctor_get(v_impl_2407_, 2);
v_l_2413_ = lean_ctor_get(v_impl_2407_, 3);
v_r_2414_ = lean_ctor_get(v_impl_2407_, 4);
lean_inc(v_r_2414_);
v___x_2415_ = lean_unsigned_to_nat(3u);
v___x_2416_ = lean_nat_mul(v___x_2415_, v_size_2409_);
v___x_2417_ = lean_nat_dec_lt(v___x_2416_, v_size_2410_);
lean_dec(v___x_2416_);
if (v___x_2417_ == 0)
{
lean_object* v___x_2418_; lean_object* v___x_2419_; lean_object* v___x_2421_; 
lean_dec(v_r_2414_);
v___x_2418_ = lean_nat_add(v___x_2408_, v_size_2410_);
v___x_2419_ = lean_nat_add(v___x_2418_, v_size_2409_);
lean_dec(v___x_2418_);
if (v_isShared_2405_ == 0)
{
lean_ctor_set(v___x_2404_, 3, v_impl_2407_);
lean_ctor_set(v___x_2404_, 0, v___x_2419_);
v___x_2421_ = v___x_2404_;
goto v_reusejp_2420_;
}
else
{
lean_object* v_reuseFailAlloc_2422_; 
v_reuseFailAlloc_2422_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2422_, 0, v___x_2419_);
lean_ctor_set(v_reuseFailAlloc_2422_, 1, v_k_2399_);
lean_ctor_set(v_reuseFailAlloc_2422_, 2, v_v_2400_);
lean_ctor_set(v_reuseFailAlloc_2422_, 3, v_impl_2407_);
lean_ctor_set(v_reuseFailAlloc_2422_, 4, v_r_2402_);
v___x_2421_ = v_reuseFailAlloc_2422_;
goto v_reusejp_2420_;
}
v_reusejp_2420_:
{
return v___x_2421_;
}
}
else
{
lean_object* v___x_2424_; uint8_t v_isShared_2425_; uint8_t v_isSharedCheck_2488_; 
lean_inc(v_l_2413_);
lean_inc(v_v_2412_);
lean_inc(v_k_2411_);
lean_inc(v_size_2410_);
v_isSharedCheck_2488_ = !lean_is_exclusive(v_impl_2407_);
if (v_isSharedCheck_2488_ == 0)
{
lean_object* v_unused_2489_; lean_object* v_unused_2490_; lean_object* v_unused_2491_; lean_object* v_unused_2492_; lean_object* v_unused_2493_; 
v_unused_2489_ = lean_ctor_get(v_impl_2407_, 4);
lean_dec(v_unused_2489_);
v_unused_2490_ = lean_ctor_get(v_impl_2407_, 3);
lean_dec(v_unused_2490_);
v_unused_2491_ = lean_ctor_get(v_impl_2407_, 2);
lean_dec(v_unused_2491_);
v_unused_2492_ = lean_ctor_get(v_impl_2407_, 1);
lean_dec(v_unused_2492_);
v_unused_2493_ = lean_ctor_get(v_impl_2407_, 0);
lean_dec(v_unused_2493_);
v___x_2424_ = v_impl_2407_;
v_isShared_2425_ = v_isSharedCheck_2488_;
goto v_resetjp_2423_;
}
else
{
lean_dec(v_impl_2407_);
v___x_2424_ = lean_box(0);
v_isShared_2425_ = v_isSharedCheck_2488_;
goto v_resetjp_2423_;
}
v_resetjp_2423_:
{
lean_object* v_size_2426_; lean_object* v_size_2427_; lean_object* v_k_2428_; lean_object* v_v_2429_; lean_object* v_l_2430_; lean_object* v_r_2431_; lean_object* v___x_2432_; lean_object* v___x_2433_; uint8_t v___x_2434_; 
v_size_2426_ = lean_ctor_get(v_l_2413_, 0);
v_size_2427_ = lean_ctor_get(v_r_2414_, 0);
v_k_2428_ = lean_ctor_get(v_r_2414_, 1);
v_v_2429_ = lean_ctor_get(v_r_2414_, 2);
v_l_2430_ = lean_ctor_get(v_r_2414_, 3);
v_r_2431_ = lean_ctor_get(v_r_2414_, 4);
v___x_2432_ = lean_unsigned_to_nat(2u);
v___x_2433_ = lean_nat_mul(v___x_2432_, v_size_2426_);
v___x_2434_ = lean_nat_dec_lt(v_size_2427_, v___x_2433_);
lean_dec(v___x_2433_);
if (v___x_2434_ == 0)
{
lean_object* v___x_2436_; uint8_t v_isShared_2437_; uint8_t v_isSharedCheck_2463_; 
lean_inc(v_r_2431_);
lean_inc(v_l_2430_);
lean_inc(v_v_2429_);
lean_inc(v_k_2428_);
v_isSharedCheck_2463_ = !lean_is_exclusive(v_r_2414_);
if (v_isSharedCheck_2463_ == 0)
{
lean_object* v_unused_2464_; lean_object* v_unused_2465_; lean_object* v_unused_2466_; lean_object* v_unused_2467_; lean_object* v_unused_2468_; 
v_unused_2464_ = lean_ctor_get(v_r_2414_, 4);
lean_dec(v_unused_2464_);
v_unused_2465_ = lean_ctor_get(v_r_2414_, 3);
lean_dec(v_unused_2465_);
v_unused_2466_ = lean_ctor_get(v_r_2414_, 2);
lean_dec(v_unused_2466_);
v_unused_2467_ = lean_ctor_get(v_r_2414_, 1);
lean_dec(v_unused_2467_);
v_unused_2468_ = lean_ctor_get(v_r_2414_, 0);
lean_dec(v_unused_2468_);
v___x_2436_ = v_r_2414_;
v_isShared_2437_ = v_isSharedCheck_2463_;
goto v_resetjp_2435_;
}
else
{
lean_dec(v_r_2414_);
v___x_2436_ = lean_box(0);
v_isShared_2437_ = v_isSharedCheck_2463_;
goto v_resetjp_2435_;
}
v_resetjp_2435_:
{
lean_object* v___x_2438_; lean_object* v___x_2439_; lean_object* v___y_2441_; lean_object* v___y_2442_; lean_object* v___y_2443_; lean_object* v___x_2451_; lean_object* v___y_2453_; 
v___x_2438_ = lean_nat_add(v___x_2408_, v_size_2410_);
lean_dec(v_size_2410_);
v___x_2439_ = lean_nat_add(v___x_2438_, v_size_2409_);
lean_dec(v___x_2438_);
v___x_2451_ = lean_nat_add(v___x_2408_, v_size_2426_);
if (lean_obj_tag(v_l_2430_) == 0)
{
lean_object* v_size_2461_; 
v_size_2461_ = lean_ctor_get(v_l_2430_, 0);
lean_inc(v_size_2461_);
v___y_2453_ = v_size_2461_;
goto v___jp_2452_;
}
else
{
lean_object* v___x_2462_; 
v___x_2462_ = lean_unsigned_to_nat(0u);
v___y_2453_ = v___x_2462_;
goto v___jp_2452_;
}
v___jp_2440_:
{
lean_object* v___x_2444_; lean_object* v___x_2446_; 
v___x_2444_ = lean_nat_add(v___y_2442_, v___y_2443_);
lean_dec(v___y_2443_);
lean_dec(v___y_2442_);
if (v_isShared_2437_ == 0)
{
lean_ctor_set(v___x_2436_, 4, v_r_2402_);
lean_ctor_set(v___x_2436_, 3, v_r_2431_);
lean_ctor_set(v___x_2436_, 2, v_v_2400_);
lean_ctor_set(v___x_2436_, 1, v_k_2399_);
lean_ctor_set(v___x_2436_, 0, v___x_2444_);
v___x_2446_ = v___x_2436_;
goto v_reusejp_2445_;
}
else
{
lean_object* v_reuseFailAlloc_2450_; 
v_reuseFailAlloc_2450_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2450_, 0, v___x_2444_);
lean_ctor_set(v_reuseFailAlloc_2450_, 1, v_k_2399_);
lean_ctor_set(v_reuseFailAlloc_2450_, 2, v_v_2400_);
lean_ctor_set(v_reuseFailAlloc_2450_, 3, v_r_2431_);
lean_ctor_set(v_reuseFailAlloc_2450_, 4, v_r_2402_);
v___x_2446_ = v_reuseFailAlloc_2450_;
goto v_reusejp_2445_;
}
v_reusejp_2445_:
{
lean_object* v___x_2448_; 
if (v_isShared_2425_ == 0)
{
lean_ctor_set(v___x_2424_, 4, v___x_2446_);
lean_ctor_set(v___x_2424_, 3, v___y_2441_);
lean_ctor_set(v___x_2424_, 2, v_v_2429_);
lean_ctor_set(v___x_2424_, 1, v_k_2428_);
lean_ctor_set(v___x_2424_, 0, v___x_2439_);
v___x_2448_ = v___x_2424_;
goto v_reusejp_2447_;
}
else
{
lean_object* v_reuseFailAlloc_2449_; 
v_reuseFailAlloc_2449_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2449_, 0, v___x_2439_);
lean_ctor_set(v_reuseFailAlloc_2449_, 1, v_k_2428_);
lean_ctor_set(v_reuseFailAlloc_2449_, 2, v_v_2429_);
lean_ctor_set(v_reuseFailAlloc_2449_, 3, v___y_2441_);
lean_ctor_set(v_reuseFailAlloc_2449_, 4, v___x_2446_);
v___x_2448_ = v_reuseFailAlloc_2449_;
goto v_reusejp_2447_;
}
v_reusejp_2447_:
{
return v___x_2448_;
}
}
}
v___jp_2452_:
{
lean_object* v___x_2454_; lean_object* v___x_2456_; 
v___x_2454_ = lean_nat_add(v___x_2451_, v___y_2453_);
lean_dec(v___y_2453_);
lean_dec(v___x_2451_);
if (v_isShared_2405_ == 0)
{
lean_ctor_set(v___x_2404_, 4, v_l_2430_);
lean_ctor_set(v___x_2404_, 3, v_l_2413_);
lean_ctor_set(v___x_2404_, 2, v_v_2412_);
lean_ctor_set(v___x_2404_, 1, v_k_2411_);
lean_ctor_set(v___x_2404_, 0, v___x_2454_);
v___x_2456_ = v___x_2404_;
goto v_reusejp_2455_;
}
else
{
lean_object* v_reuseFailAlloc_2460_; 
v_reuseFailAlloc_2460_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2460_, 0, v___x_2454_);
lean_ctor_set(v_reuseFailAlloc_2460_, 1, v_k_2411_);
lean_ctor_set(v_reuseFailAlloc_2460_, 2, v_v_2412_);
lean_ctor_set(v_reuseFailAlloc_2460_, 3, v_l_2413_);
lean_ctor_set(v_reuseFailAlloc_2460_, 4, v_l_2430_);
v___x_2456_ = v_reuseFailAlloc_2460_;
goto v_reusejp_2455_;
}
v_reusejp_2455_:
{
lean_object* v___x_2457_; 
v___x_2457_ = lean_nat_add(v___x_2408_, v_size_2409_);
if (lean_obj_tag(v_r_2431_) == 0)
{
lean_object* v_size_2458_; 
v_size_2458_ = lean_ctor_get(v_r_2431_, 0);
lean_inc(v_size_2458_);
v___y_2441_ = v___x_2456_;
v___y_2442_ = v___x_2457_;
v___y_2443_ = v_size_2458_;
goto v___jp_2440_;
}
else
{
lean_object* v___x_2459_; 
v___x_2459_ = lean_unsigned_to_nat(0u);
v___y_2441_ = v___x_2456_;
v___y_2442_ = v___x_2457_;
v___y_2443_ = v___x_2459_;
goto v___jp_2440_;
}
}
}
}
}
else
{
lean_object* v___x_2469_; lean_object* v___x_2470_; lean_object* v___x_2471_; lean_object* v___x_2472_; lean_object* v___x_2474_; 
lean_del_object(v___x_2404_);
v___x_2469_ = lean_nat_add(v___x_2408_, v_size_2410_);
lean_dec(v_size_2410_);
v___x_2470_ = lean_nat_add(v___x_2469_, v_size_2409_);
lean_dec(v___x_2469_);
v___x_2471_ = lean_nat_add(v___x_2408_, v_size_2409_);
v___x_2472_ = lean_nat_add(v___x_2471_, v_size_2427_);
lean_dec(v___x_2471_);
lean_inc_ref(v_r_2402_);
if (v_isShared_2425_ == 0)
{
lean_ctor_set(v___x_2424_, 4, v_r_2402_);
lean_ctor_set(v___x_2424_, 3, v_r_2414_);
lean_ctor_set(v___x_2424_, 2, v_v_2400_);
lean_ctor_set(v___x_2424_, 1, v_k_2399_);
lean_ctor_set(v___x_2424_, 0, v___x_2472_);
v___x_2474_ = v___x_2424_;
goto v_reusejp_2473_;
}
else
{
lean_object* v_reuseFailAlloc_2487_; 
v_reuseFailAlloc_2487_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2487_, 0, v___x_2472_);
lean_ctor_set(v_reuseFailAlloc_2487_, 1, v_k_2399_);
lean_ctor_set(v_reuseFailAlloc_2487_, 2, v_v_2400_);
lean_ctor_set(v_reuseFailAlloc_2487_, 3, v_r_2414_);
lean_ctor_set(v_reuseFailAlloc_2487_, 4, v_r_2402_);
v___x_2474_ = v_reuseFailAlloc_2487_;
goto v_reusejp_2473_;
}
v_reusejp_2473_:
{
lean_object* v___x_2476_; uint8_t v_isShared_2477_; uint8_t v_isSharedCheck_2481_; 
v_isSharedCheck_2481_ = !lean_is_exclusive(v_r_2402_);
if (v_isSharedCheck_2481_ == 0)
{
lean_object* v_unused_2482_; lean_object* v_unused_2483_; lean_object* v_unused_2484_; lean_object* v_unused_2485_; lean_object* v_unused_2486_; 
v_unused_2482_ = lean_ctor_get(v_r_2402_, 4);
lean_dec(v_unused_2482_);
v_unused_2483_ = lean_ctor_get(v_r_2402_, 3);
lean_dec(v_unused_2483_);
v_unused_2484_ = lean_ctor_get(v_r_2402_, 2);
lean_dec(v_unused_2484_);
v_unused_2485_ = lean_ctor_get(v_r_2402_, 1);
lean_dec(v_unused_2485_);
v_unused_2486_ = lean_ctor_get(v_r_2402_, 0);
lean_dec(v_unused_2486_);
v___x_2476_ = v_r_2402_;
v_isShared_2477_ = v_isSharedCheck_2481_;
goto v_resetjp_2475_;
}
else
{
lean_dec(v_r_2402_);
v___x_2476_ = lean_box(0);
v_isShared_2477_ = v_isSharedCheck_2481_;
goto v_resetjp_2475_;
}
v_resetjp_2475_:
{
lean_object* v___x_2479_; 
if (v_isShared_2477_ == 0)
{
lean_ctor_set(v___x_2476_, 4, v___x_2474_);
lean_ctor_set(v___x_2476_, 3, v_l_2413_);
lean_ctor_set(v___x_2476_, 2, v_v_2412_);
lean_ctor_set(v___x_2476_, 1, v_k_2411_);
lean_ctor_set(v___x_2476_, 0, v___x_2470_);
v___x_2479_ = v___x_2476_;
goto v_reusejp_2478_;
}
else
{
lean_object* v_reuseFailAlloc_2480_; 
v_reuseFailAlloc_2480_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2480_, 0, v___x_2470_);
lean_ctor_set(v_reuseFailAlloc_2480_, 1, v_k_2411_);
lean_ctor_set(v_reuseFailAlloc_2480_, 2, v_v_2412_);
lean_ctor_set(v_reuseFailAlloc_2480_, 3, v_l_2413_);
lean_ctor_set(v_reuseFailAlloc_2480_, 4, v___x_2474_);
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
}
else
{
lean_object* v_l_2494_; 
v_l_2494_ = lean_ctor_get(v_impl_2407_, 3);
if (lean_obj_tag(v_l_2494_) == 0)
{
lean_object* v_r_2495_; lean_object* v_k_2496_; lean_object* v_v_2497_; lean_object* v___x_2499_; uint8_t v_isShared_2500_; uint8_t v_isSharedCheck_2508_; 
lean_inc_ref(v_l_2494_);
v_r_2495_ = lean_ctor_get(v_impl_2407_, 4);
v_k_2496_ = lean_ctor_get(v_impl_2407_, 1);
v_v_2497_ = lean_ctor_get(v_impl_2407_, 2);
v_isSharedCheck_2508_ = !lean_is_exclusive(v_impl_2407_);
if (v_isSharedCheck_2508_ == 0)
{
lean_object* v_unused_2509_; lean_object* v_unused_2510_; 
v_unused_2509_ = lean_ctor_get(v_impl_2407_, 3);
lean_dec(v_unused_2509_);
v_unused_2510_ = lean_ctor_get(v_impl_2407_, 0);
lean_dec(v_unused_2510_);
v___x_2499_ = v_impl_2407_;
v_isShared_2500_ = v_isSharedCheck_2508_;
goto v_resetjp_2498_;
}
else
{
lean_inc(v_r_2495_);
lean_inc(v_v_2497_);
lean_inc(v_k_2496_);
lean_dec(v_impl_2407_);
v___x_2499_ = lean_box(0);
v_isShared_2500_ = v_isSharedCheck_2508_;
goto v_resetjp_2498_;
}
v_resetjp_2498_:
{
lean_object* v___x_2501_; lean_object* v___x_2503_; 
v___x_2501_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_2495_);
if (v_isShared_2500_ == 0)
{
lean_ctor_set(v___x_2499_, 3, v_r_2495_);
lean_ctor_set(v___x_2499_, 2, v_v_2400_);
lean_ctor_set(v___x_2499_, 1, v_k_2399_);
lean_ctor_set(v___x_2499_, 0, v___x_2408_);
v___x_2503_ = v___x_2499_;
goto v_reusejp_2502_;
}
else
{
lean_object* v_reuseFailAlloc_2507_; 
v_reuseFailAlloc_2507_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2507_, 0, v___x_2408_);
lean_ctor_set(v_reuseFailAlloc_2507_, 1, v_k_2399_);
lean_ctor_set(v_reuseFailAlloc_2507_, 2, v_v_2400_);
lean_ctor_set(v_reuseFailAlloc_2507_, 3, v_r_2495_);
lean_ctor_set(v_reuseFailAlloc_2507_, 4, v_r_2495_);
v___x_2503_ = v_reuseFailAlloc_2507_;
goto v_reusejp_2502_;
}
v_reusejp_2502_:
{
lean_object* v___x_2505_; 
if (v_isShared_2405_ == 0)
{
lean_ctor_set(v___x_2404_, 4, v___x_2503_);
lean_ctor_set(v___x_2404_, 3, v_l_2494_);
lean_ctor_set(v___x_2404_, 2, v_v_2497_);
lean_ctor_set(v___x_2404_, 1, v_k_2496_);
lean_ctor_set(v___x_2404_, 0, v___x_2501_);
v___x_2505_ = v___x_2404_;
goto v_reusejp_2504_;
}
else
{
lean_object* v_reuseFailAlloc_2506_; 
v_reuseFailAlloc_2506_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2506_, 0, v___x_2501_);
lean_ctor_set(v_reuseFailAlloc_2506_, 1, v_k_2496_);
lean_ctor_set(v_reuseFailAlloc_2506_, 2, v_v_2497_);
lean_ctor_set(v_reuseFailAlloc_2506_, 3, v_l_2494_);
lean_ctor_set(v_reuseFailAlloc_2506_, 4, v___x_2503_);
v___x_2505_ = v_reuseFailAlloc_2506_;
goto v_reusejp_2504_;
}
v_reusejp_2504_:
{
return v___x_2505_;
}
}
}
}
else
{
lean_object* v_r_2511_; 
v_r_2511_ = lean_ctor_get(v_impl_2407_, 4);
lean_inc(v_r_2511_);
if (lean_obj_tag(v_r_2511_) == 0)
{
lean_object* v_k_2512_; lean_object* v_v_2513_; lean_object* v___x_2515_; uint8_t v_isShared_2516_; uint8_t v_isSharedCheck_2536_; 
lean_inc(v_l_2494_);
v_k_2512_ = lean_ctor_get(v_impl_2407_, 1);
v_v_2513_ = lean_ctor_get(v_impl_2407_, 2);
v_isSharedCheck_2536_ = !lean_is_exclusive(v_impl_2407_);
if (v_isSharedCheck_2536_ == 0)
{
lean_object* v_unused_2537_; lean_object* v_unused_2538_; lean_object* v_unused_2539_; 
v_unused_2537_ = lean_ctor_get(v_impl_2407_, 4);
lean_dec(v_unused_2537_);
v_unused_2538_ = lean_ctor_get(v_impl_2407_, 3);
lean_dec(v_unused_2538_);
v_unused_2539_ = lean_ctor_get(v_impl_2407_, 0);
lean_dec(v_unused_2539_);
v___x_2515_ = v_impl_2407_;
v_isShared_2516_ = v_isSharedCheck_2536_;
goto v_resetjp_2514_;
}
else
{
lean_inc(v_v_2513_);
lean_inc(v_k_2512_);
lean_dec(v_impl_2407_);
v___x_2515_ = lean_box(0);
v_isShared_2516_ = v_isSharedCheck_2536_;
goto v_resetjp_2514_;
}
v_resetjp_2514_:
{
lean_object* v_k_2517_; lean_object* v_v_2518_; lean_object* v___x_2520_; uint8_t v_isShared_2521_; uint8_t v_isSharedCheck_2532_; 
v_k_2517_ = lean_ctor_get(v_r_2511_, 1);
v_v_2518_ = lean_ctor_get(v_r_2511_, 2);
v_isSharedCheck_2532_ = !lean_is_exclusive(v_r_2511_);
if (v_isSharedCheck_2532_ == 0)
{
lean_object* v_unused_2533_; lean_object* v_unused_2534_; lean_object* v_unused_2535_; 
v_unused_2533_ = lean_ctor_get(v_r_2511_, 4);
lean_dec(v_unused_2533_);
v_unused_2534_ = lean_ctor_get(v_r_2511_, 3);
lean_dec(v_unused_2534_);
v_unused_2535_ = lean_ctor_get(v_r_2511_, 0);
lean_dec(v_unused_2535_);
v___x_2520_ = v_r_2511_;
v_isShared_2521_ = v_isSharedCheck_2532_;
goto v_resetjp_2519_;
}
else
{
lean_inc(v_v_2518_);
lean_inc(v_k_2517_);
lean_dec(v_r_2511_);
v___x_2520_ = lean_box(0);
v_isShared_2521_ = v_isSharedCheck_2532_;
goto v_resetjp_2519_;
}
v_resetjp_2519_:
{
lean_object* v___x_2522_; lean_object* v___x_2524_; 
v___x_2522_ = lean_unsigned_to_nat(3u);
if (v_isShared_2521_ == 0)
{
lean_ctor_set(v___x_2520_, 4, v_l_2494_);
lean_ctor_set(v___x_2520_, 3, v_l_2494_);
lean_ctor_set(v___x_2520_, 2, v_v_2513_);
lean_ctor_set(v___x_2520_, 1, v_k_2512_);
lean_ctor_set(v___x_2520_, 0, v___x_2408_);
v___x_2524_ = v___x_2520_;
goto v_reusejp_2523_;
}
else
{
lean_object* v_reuseFailAlloc_2531_; 
v_reuseFailAlloc_2531_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2531_, 0, v___x_2408_);
lean_ctor_set(v_reuseFailAlloc_2531_, 1, v_k_2512_);
lean_ctor_set(v_reuseFailAlloc_2531_, 2, v_v_2513_);
lean_ctor_set(v_reuseFailAlloc_2531_, 3, v_l_2494_);
lean_ctor_set(v_reuseFailAlloc_2531_, 4, v_l_2494_);
v___x_2524_ = v_reuseFailAlloc_2531_;
goto v_reusejp_2523_;
}
v_reusejp_2523_:
{
lean_object* v___x_2526_; 
if (v_isShared_2516_ == 0)
{
lean_ctor_set(v___x_2515_, 4, v_l_2494_);
lean_ctor_set(v___x_2515_, 2, v_v_2400_);
lean_ctor_set(v___x_2515_, 1, v_k_2399_);
lean_ctor_set(v___x_2515_, 0, v___x_2408_);
v___x_2526_ = v___x_2515_;
goto v_reusejp_2525_;
}
else
{
lean_object* v_reuseFailAlloc_2530_; 
v_reuseFailAlloc_2530_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2530_, 0, v___x_2408_);
lean_ctor_set(v_reuseFailAlloc_2530_, 1, v_k_2399_);
lean_ctor_set(v_reuseFailAlloc_2530_, 2, v_v_2400_);
lean_ctor_set(v_reuseFailAlloc_2530_, 3, v_l_2494_);
lean_ctor_set(v_reuseFailAlloc_2530_, 4, v_l_2494_);
v___x_2526_ = v_reuseFailAlloc_2530_;
goto v_reusejp_2525_;
}
v_reusejp_2525_:
{
lean_object* v___x_2528_; 
if (v_isShared_2405_ == 0)
{
lean_ctor_set(v___x_2404_, 4, v___x_2526_);
lean_ctor_set(v___x_2404_, 3, v___x_2524_);
lean_ctor_set(v___x_2404_, 2, v_v_2518_);
lean_ctor_set(v___x_2404_, 1, v_k_2517_);
lean_ctor_set(v___x_2404_, 0, v___x_2522_);
v___x_2528_ = v___x_2404_;
goto v_reusejp_2527_;
}
else
{
lean_object* v_reuseFailAlloc_2529_; 
v_reuseFailAlloc_2529_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2529_, 0, v___x_2522_);
lean_ctor_set(v_reuseFailAlloc_2529_, 1, v_k_2517_);
lean_ctor_set(v_reuseFailAlloc_2529_, 2, v_v_2518_);
lean_ctor_set(v_reuseFailAlloc_2529_, 3, v___x_2524_);
lean_ctor_set(v_reuseFailAlloc_2529_, 4, v___x_2526_);
v___x_2528_ = v_reuseFailAlloc_2529_;
goto v_reusejp_2527_;
}
v_reusejp_2527_:
{
return v___x_2528_;
}
}
}
}
}
}
else
{
lean_object* v___x_2540_; lean_object* v___x_2542_; 
v___x_2540_ = lean_unsigned_to_nat(2u);
if (v_isShared_2405_ == 0)
{
lean_ctor_set(v___x_2404_, 4, v_r_2511_);
lean_ctor_set(v___x_2404_, 3, v_impl_2407_);
lean_ctor_set(v___x_2404_, 0, v___x_2540_);
v___x_2542_ = v___x_2404_;
goto v_reusejp_2541_;
}
else
{
lean_object* v_reuseFailAlloc_2543_; 
v_reuseFailAlloc_2543_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2543_, 0, v___x_2540_);
lean_ctor_set(v_reuseFailAlloc_2543_, 1, v_k_2399_);
lean_ctor_set(v_reuseFailAlloc_2543_, 2, v_v_2400_);
lean_ctor_set(v_reuseFailAlloc_2543_, 3, v_impl_2407_);
lean_ctor_set(v_reuseFailAlloc_2543_, 4, v_r_2511_);
v___x_2542_ = v_reuseFailAlloc_2543_;
goto v_reusejp_2541_;
}
v_reusejp_2541_:
{
return v___x_2542_;
}
}
}
}
}
case 1:
{
lean_object* v___x_2545_; 
lean_dec(v_v_2400_);
lean_dec(v_k_2399_);
if (v_isShared_2405_ == 0)
{
lean_ctor_set(v___x_2404_, 2, v_v_2396_);
lean_ctor_set(v___x_2404_, 1, v_k_2395_);
v___x_2545_ = v___x_2404_;
goto v_reusejp_2544_;
}
else
{
lean_object* v_reuseFailAlloc_2546_; 
v_reuseFailAlloc_2546_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2546_, 0, v_size_2398_);
lean_ctor_set(v_reuseFailAlloc_2546_, 1, v_k_2395_);
lean_ctor_set(v_reuseFailAlloc_2546_, 2, v_v_2396_);
lean_ctor_set(v_reuseFailAlloc_2546_, 3, v_l_2401_);
lean_ctor_set(v_reuseFailAlloc_2546_, 4, v_r_2402_);
v___x_2545_ = v_reuseFailAlloc_2546_;
goto v_reusejp_2544_;
}
v_reusejp_2544_:
{
return v___x_2545_;
}
}
default: 
{
lean_object* v_impl_2547_; lean_object* v___x_2548_; 
lean_dec(v_size_2398_);
v_impl_2547_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__0___redArg(v_k_2395_, v_v_2396_, v_r_2402_);
v___x_2548_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_l_2401_) == 0)
{
lean_object* v_size_2549_; lean_object* v_size_2550_; lean_object* v_k_2551_; lean_object* v_v_2552_; lean_object* v_l_2553_; lean_object* v_r_2554_; lean_object* v___x_2555_; lean_object* v___x_2556_; uint8_t v___x_2557_; 
v_size_2549_ = lean_ctor_get(v_l_2401_, 0);
v_size_2550_ = lean_ctor_get(v_impl_2547_, 0);
v_k_2551_ = lean_ctor_get(v_impl_2547_, 1);
v_v_2552_ = lean_ctor_get(v_impl_2547_, 2);
v_l_2553_ = lean_ctor_get(v_impl_2547_, 3);
lean_inc(v_l_2553_);
v_r_2554_ = lean_ctor_get(v_impl_2547_, 4);
v___x_2555_ = lean_unsigned_to_nat(3u);
v___x_2556_ = lean_nat_mul(v___x_2555_, v_size_2549_);
v___x_2557_ = lean_nat_dec_lt(v___x_2556_, v_size_2550_);
lean_dec(v___x_2556_);
if (v___x_2557_ == 0)
{
lean_object* v___x_2558_; lean_object* v___x_2559_; lean_object* v___x_2561_; 
lean_dec(v_l_2553_);
v___x_2558_ = lean_nat_add(v___x_2548_, v_size_2549_);
v___x_2559_ = lean_nat_add(v___x_2558_, v_size_2550_);
lean_dec(v___x_2558_);
if (v_isShared_2405_ == 0)
{
lean_ctor_set(v___x_2404_, 4, v_impl_2547_);
lean_ctor_set(v___x_2404_, 0, v___x_2559_);
v___x_2561_ = v___x_2404_;
goto v_reusejp_2560_;
}
else
{
lean_object* v_reuseFailAlloc_2562_; 
v_reuseFailAlloc_2562_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2562_, 0, v___x_2559_);
lean_ctor_set(v_reuseFailAlloc_2562_, 1, v_k_2399_);
lean_ctor_set(v_reuseFailAlloc_2562_, 2, v_v_2400_);
lean_ctor_set(v_reuseFailAlloc_2562_, 3, v_l_2401_);
lean_ctor_set(v_reuseFailAlloc_2562_, 4, v_impl_2547_);
v___x_2561_ = v_reuseFailAlloc_2562_;
goto v_reusejp_2560_;
}
v_reusejp_2560_:
{
return v___x_2561_;
}
}
else
{
lean_object* v___x_2564_; uint8_t v_isShared_2565_; uint8_t v_isSharedCheck_2626_; 
lean_inc(v_r_2554_);
lean_inc(v_v_2552_);
lean_inc(v_k_2551_);
lean_inc(v_size_2550_);
v_isSharedCheck_2626_ = !lean_is_exclusive(v_impl_2547_);
if (v_isSharedCheck_2626_ == 0)
{
lean_object* v_unused_2627_; lean_object* v_unused_2628_; lean_object* v_unused_2629_; lean_object* v_unused_2630_; lean_object* v_unused_2631_; 
v_unused_2627_ = lean_ctor_get(v_impl_2547_, 4);
lean_dec(v_unused_2627_);
v_unused_2628_ = lean_ctor_get(v_impl_2547_, 3);
lean_dec(v_unused_2628_);
v_unused_2629_ = lean_ctor_get(v_impl_2547_, 2);
lean_dec(v_unused_2629_);
v_unused_2630_ = lean_ctor_get(v_impl_2547_, 1);
lean_dec(v_unused_2630_);
v_unused_2631_ = lean_ctor_get(v_impl_2547_, 0);
lean_dec(v_unused_2631_);
v___x_2564_ = v_impl_2547_;
v_isShared_2565_ = v_isSharedCheck_2626_;
goto v_resetjp_2563_;
}
else
{
lean_dec(v_impl_2547_);
v___x_2564_ = lean_box(0);
v_isShared_2565_ = v_isSharedCheck_2626_;
goto v_resetjp_2563_;
}
v_resetjp_2563_:
{
lean_object* v_size_2566_; lean_object* v_k_2567_; lean_object* v_v_2568_; lean_object* v_l_2569_; lean_object* v_r_2570_; lean_object* v_size_2571_; lean_object* v___x_2572_; lean_object* v___x_2573_; uint8_t v___x_2574_; 
v_size_2566_ = lean_ctor_get(v_l_2553_, 0);
v_k_2567_ = lean_ctor_get(v_l_2553_, 1);
v_v_2568_ = lean_ctor_get(v_l_2553_, 2);
v_l_2569_ = lean_ctor_get(v_l_2553_, 3);
v_r_2570_ = lean_ctor_get(v_l_2553_, 4);
v_size_2571_ = lean_ctor_get(v_r_2554_, 0);
v___x_2572_ = lean_unsigned_to_nat(2u);
v___x_2573_ = lean_nat_mul(v___x_2572_, v_size_2571_);
v___x_2574_ = lean_nat_dec_lt(v_size_2566_, v___x_2573_);
lean_dec(v___x_2573_);
if (v___x_2574_ == 0)
{
lean_object* v___x_2576_; uint8_t v_isShared_2577_; uint8_t v_isSharedCheck_2602_; 
lean_inc(v_r_2570_);
lean_inc(v_l_2569_);
lean_inc(v_v_2568_);
lean_inc(v_k_2567_);
v_isSharedCheck_2602_ = !lean_is_exclusive(v_l_2553_);
if (v_isSharedCheck_2602_ == 0)
{
lean_object* v_unused_2603_; lean_object* v_unused_2604_; lean_object* v_unused_2605_; lean_object* v_unused_2606_; lean_object* v_unused_2607_; 
v_unused_2603_ = lean_ctor_get(v_l_2553_, 4);
lean_dec(v_unused_2603_);
v_unused_2604_ = lean_ctor_get(v_l_2553_, 3);
lean_dec(v_unused_2604_);
v_unused_2605_ = lean_ctor_get(v_l_2553_, 2);
lean_dec(v_unused_2605_);
v_unused_2606_ = lean_ctor_get(v_l_2553_, 1);
lean_dec(v_unused_2606_);
v_unused_2607_ = lean_ctor_get(v_l_2553_, 0);
lean_dec(v_unused_2607_);
v___x_2576_ = v_l_2553_;
v_isShared_2577_ = v_isSharedCheck_2602_;
goto v_resetjp_2575_;
}
else
{
lean_dec(v_l_2553_);
v___x_2576_ = lean_box(0);
v_isShared_2577_ = v_isSharedCheck_2602_;
goto v_resetjp_2575_;
}
v_resetjp_2575_:
{
lean_object* v___x_2578_; lean_object* v___x_2579_; lean_object* v___y_2581_; lean_object* v___y_2582_; lean_object* v___y_2583_; lean_object* v___y_2592_; 
v___x_2578_ = lean_nat_add(v___x_2548_, v_size_2549_);
v___x_2579_ = lean_nat_add(v___x_2578_, v_size_2550_);
lean_dec(v_size_2550_);
if (lean_obj_tag(v_l_2569_) == 0)
{
lean_object* v_size_2600_; 
v_size_2600_ = lean_ctor_get(v_l_2569_, 0);
lean_inc(v_size_2600_);
v___y_2592_ = v_size_2600_;
goto v___jp_2591_;
}
else
{
lean_object* v___x_2601_; 
v___x_2601_ = lean_unsigned_to_nat(0u);
v___y_2592_ = v___x_2601_;
goto v___jp_2591_;
}
v___jp_2580_:
{
lean_object* v___x_2584_; lean_object* v___x_2586_; 
v___x_2584_ = lean_nat_add(v___y_2582_, v___y_2583_);
lean_dec(v___y_2583_);
lean_dec(v___y_2582_);
if (v_isShared_2577_ == 0)
{
lean_ctor_set(v___x_2576_, 4, v_r_2554_);
lean_ctor_set(v___x_2576_, 3, v_r_2570_);
lean_ctor_set(v___x_2576_, 2, v_v_2552_);
lean_ctor_set(v___x_2576_, 1, v_k_2551_);
lean_ctor_set(v___x_2576_, 0, v___x_2584_);
v___x_2586_ = v___x_2576_;
goto v_reusejp_2585_;
}
else
{
lean_object* v_reuseFailAlloc_2590_; 
v_reuseFailAlloc_2590_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2590_, 0, v___x_2584_);
lean_ctor_set(v_reuseFailAlloc_2590_, 1, v_k_2551_);
lean_ctor_set(v_reuseFailAlloc_2590_, 2, v_v_2552_);
lean_ctor_set(v_reuseFailAlloc_2590_, 3, v_r_2570_);
lean_ctor_set(v_reuseFailAlloc_2590_, 4, v_r_2554_);
v___x_2586_ = v_reuseFailAlloc_2590_;
goto v_reusejp_2585_;
}
v_reusejp_2585_:
{
lean_object* v___x_2588_; 
if (v_isShared_2565_ == 0)
{
lean_ctor_set(v___x_2564_, 4, v___x_2586_);
lean_ctor_set(v___x_2564_, 3, v___y_2581_);
lean_ctor_set(v___x_2564_, 2, v_v_2568_);
lean_ctor_set(v___x_2564_, 1, v_k_2567_);
lean_ctor_set(v___x_2564_, 0, v___x_2579_);
v___x_2588_ = v___x_2564_;
goto v_reusejp_2587_;
}
else
{
lean_object* v_reuseFailAlloc_2589_; 
v_reuseFailAlloc_2589_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2589_, 0, v___x_2579_);
lean_ctor_set(v_reuseFailAlloc_2589_, 1, v_k_2567_);
lean_ctor_set(v_reuseFailAlloc_2589_, 2, v_v_2568_);
lean_ctor_set(v_reuseFailAlloc_2589_, 3, v___y_2581_);
lean_ctor_set(v_reuseFailAlloc_2589_, 4, v___x_2586_);
v___x_2588_ = v_reuseFailAlloc_2589_;
goto v_reusejp_2587_;
}
v_reusejp_2587_:
{
return v___x_2588_;
}
}
}
v___jp_2591_:
{
lean_object* v___x_2593_; lean_object* v___x_2595_; 
v___x_2593_ = lean_nat_add(v___x_2578_, v___y_2592_);
lean_dec(v___y_2592_);
lean_dec(v___x_2578_);
if (v_isShared_2405_ == 0)
{
lean_ctor_set(v___x_2404_, 4, v_l_2569_);
lean_ctor_set(v___x_2404_, 0, v___x_2593_);
v___x_2595_ = v___x_2404_;
goto v_reusejp_2594_;
}
else
{
lean_object* v_reuseFailAlloc_2599_; 
v_reuseFailAlloc_2599_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2599_, 0, v___x_2593_);
lean_ctor_set(v_reuseFailAlloc_2599_, 1, v_k_2399_);
lean_ctor_set(v_reuseFailAlloc_2599_, 2, v_v_2400_);
lean_ctor_set(v_reuseFailAlloc_2599_, 3, v_l_2401_);
lean_ctor_set(v_reuseFailAlloc_2599_, 4, v_l_2569_);
v___x_2595_ = v_reuseFailAlloc_2599_;
goto v_reusejp_2594_;
}
v_reusejp_2594_:
{
lean_object* v___x_2596_; 
v___x_2596_ = lean_nat_add(v___x_2548_, v_size_2571_);
if (lean_obj_tag(v_r_2570_) == 0)
{
lean_object* v_size_2597_; 
v_size_2597_ = lean_ctor_get(v_r_2570_, 0);
lean_inc(v_size_2597_);
v___y_2581_ = v___x_2595_;
v___y_2582_ = v___x_2596_;
v___y_2583_ = v_size_2597_;
goto v___jp_2580_;
}
else
{
lean_object* v___x_2598_; 
v___x_2598_ = lean_unsigned_to_nat(0u);
v___y_2581_ = v___x_2595_;
v___y_2582_ = v___x_2596_;
v___y_2583_ = v___x_2598_;
goto v___jp_2580_;
}
}
}
}
}
else
{
lean_object* v___x_2608_; lean_object* v___x_2609_; lean_object* v___x_2610_; lean_object* v___x_2612_; 
lean_del_object(v___x_2404_);
v___x_2608_ = lean_nat_add(v___x_2548_, v_size_2549_);
v___x_2609_ = lean_nat_add(v___x_2608_, v_size_2550_);
lean_dec(v_size_2550_);
v___x_2610_ = lean_nat_add(v___x_2608_, v_size_2566_);
lean_dec(v___x_2608_);
lean_inc_ref(v_l_2401_);
if (v_isShared_2565_ == 0)
{
lean_ctor_set(v___x_2564_, 4, v_l_2553_);
lean_ctor_set(v___x_2564_, 3, v_l_2401_);
lean_ctor_set(v___x_2564_, 2, v_v_2400_);
lean_ctor_set(v___x_2564_, 1, v_k_2399_);
lean_ctor_set(v___x_2564_, 0, v___x_2610_);
v___x_2612_ = v___x_2564_;
goto v_reusejp_2611_;
}
else
{
lean_object* v_reuseFailAlloc_2625_; 
v_reuseFailAlloc_2625_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2625_, 0, v___x_2610_);
lean_ctor_set(v_reuseFailAlloc_2625_, 1, v_k_2399_);
lean_ctor_set(v_reuseFailAlloc_2625_, 2, v_v_2400_);
lean_ctor_set(v_reuseFailAlloc_2625_, 3, v_l_2401_);
lean_ctor_set(v_reuseFailAlloc_2625_, 4, v_l_2553_);
v___x_2612_ = v_reuseFailAlloc_2625_;
goto v_reusejp_2611_;
}
v_reusejp_2611_:
{
lean_object* v___x_2614_; uint8_t v_isShared_2615_; uint8_t v_isSharedCheck_2619_; 
v_isSharedCheck_2619_ = !lean_is_exclusive(v_l_2401_);
if (v_isSharedCheck_2619_ == 0)
{
lean_object* v_unused_2620_; lean_object* v_unused_2621_; lean_object* v_unused_2622_; lean_object* v_unused_2623_; lean_object* v_unused_2624_; 
v_unused_2620_ = lean_ctor_get(v_l_2401_, 4);
lean_dec(v_unused_2620_);
v_unused_2621_ = lean_ctor_get(v_l_2401_, 3);
lean_dec(v_unused_2621_);
v_unused_2622_ = lean_ctor_get(v_l_2401_, 2);
lean_dec(v_unused_2622_);
v_unused_2623_ = lean_ctor_get(v_l_2401_, 1);
lean_dec(v_unused_2623_);
v_unused_2624_ = lean_ctor_get(v_l_2401_, 0);
lean_dec(v_unused_2624_);
v___x_2614_ = v_l_2401_;
v_isShared_2615_ = v_isSharedCheck_2619_;
goto v_resetjp_2613_;
}
else
{
lean_dec(v_l_2401_);
v___x_2614_ = lean_box(0);
v_isShared_2615_ = v_isSharedCheck_2619_;
goto v_resetjp_2613_;
}
v_resetjp_2613_:
{
lean_object* v___x_2617_; 
if (v_isShared_2615_ == 0)
{
lean_ctor_set(v___x_2614_, 4, v_r_2554_);
lean_ctor_set(v___x_2614_, 3, v___x_2612_);
lean_ctor_set(v___x_2614_, 2, v_v_2552_);
lean_ctor_set(v___x_2614_, 1, v_k_2551_);
lean_ctor_set(v___x_2614_, 0, v___x_2609_);
v___x_2617_ = v___x_2614_;
goto v_reusejp_2616_;
}
else
{
lean_object* v_reuseFailAlloc_2618_; 
v_reuseFailAlloc_2618_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2618_, 0, v___x_2609_);
lean_ctor_set(v_reuseFailAlloc_2618_, 1, v_k_2551_);
lean_ctor_set(v_reuseFailAlloc_2618_, 2, v_v_2552_);
lean_ctor_set(v_reuseFailAlloc_2618_, 3, v___x_2612_);
lean_ctor_set(v_reuseFailAlloc_2618_, 4, v_r_2554_);
v___x_2617_ = v_reuseFailAlloc_2618_;
goto v_reusejp_2616_;
}
v_reusejp_2616_:
{
return v___x_2617_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_2632_; 
v_l_2632_ = lean_ctor_get(v_impl_2547_, 3);
lean_inc(v_l_2632_);
if (lean_obj_tag(v_l_2632_) == 0)
{
lean_object* v_r_2633_; lean_object* v_k_2634_; lean_object* v_v_2635_; lean_object* v___x_2637_; uint8_t v_isShared_2638_; uint8_t v_isSharedCheck_2658_; 
v_r_2633_ = lean_ctor_get(v_impl_2547_, 4);
v_k_2634_ = lean_ctor_get(v_impl_2547_, 1);
v_v_2635_ = lean_ctor_get(v_impl_2547_, 2);
v_isSharedCheck_2658_ = !lean_is_exclusive(v_impl_2547_);
if (v_isSharedCheck_2658_ == 0)
{
lean_object* v_unused_2659_; lean_object* v_unused_2660_; 
v_unused_2659_ = lean_ctor_get(v_impl_2547_, 3);
lean_dec(v_unused_2659_);
v_unused_2660_ = lean_ctor_get(v_impl_2547_, 0);
lean_dec(v_unused_2660_);
v___x_2637_ = v_impl_2547_;
v_isShared_2638_ = v_isSharedCheck_2658_;
goto v_resetjp_2636_;
}
else
{
lean_inc(v_r_2633_);
lean_inc(v_v_2635_);
lean_inc(v_k_2634_);
lean_dec(v_impl_2547_);
v___x_2637_ = lean_box(0);
v_isShared_2638_ = v_isSharedCheck_2658_;
goto v_resetjp_2636_;
}
v_resetjp_2636_:
{
lean_object* v_k_2639_; lean_object* v_v_2640_; lean_object* v___x_2642_; uint8_t v_isShared_2643_; uint8_t v_isSharedCheck_2654_; 
v_k_2639_ = lean_ctor_get(v_l_2632_, 1);
v_v_2640_ = lean_ctor_get(v_l_2632_, 2);
v_isSharedCheck_2654_ = !lean_is_exclusive(v_l_2632_);
if (v_isSharedCheck_2654_ == 0)
{
lean_object* v_unused_2655_; lean_object* v_unused_2656_; lean_object* v_unused_2657_; 
v_unused_2655_ = lean_ctor_get(v_l_2632_, 4);
lean_dec(v_unused_2655_);
v_unused_2656_ = lean_ctor_get(v_l_2632_, 3);
lean_dec(v_unused_2656_);
v_unused_2657_ = lean_ctor_get(v_l_2632_, 0);
lean_dec(v_unused_2657_);
v___x_2642_ = v_l_2632_;
v_isShared_2643_ = v_isSharedCheck_2654_;
goto v_resetjp_2641_;
}
else
{
lean_inc(v_v_2640_);
lean_inc(v_k_2639_);
lean_dec(v_l_2632_);
v___x_2642_ = lean_box(0);
v_isShared_2643_ = v_isSharedCheck_2654_;
goto v_resetjp_2641_;
}
v_resetjp_2641_:
{
lean_object* v___x_2644_; lean_object* v___x_2646_; 
v___x_2644_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_2633_, 2);
if (v_isShared_2643_ == 0)
{
lean_ctor_set(v___x_2642_, 4, v_r_2633_);
lean_ctor_set(v___x_2642_, 3, v_r_2633_);
lean_ctor_set(v___x_2642_, 2, v_v_2400_);
lean_ctor_set(v___x_2642_, 1, v_k_2399_);
lean_ctor_set(v___x_2642_, 0, v___x_2548_);
v___x_2646_ = v___x_2642_;
goto v_reusejp_2645_;
}
else
{
lean_object* v_reuseFailAlloc_2653_; 
v_reuseFailAlloc_2653_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2653_, 0, v___x_2548_);
lean_ctor_set(v_reuseFailAlloc_2653_, 1, v_k_2399_);
lean_ctor_set(v_reuseFailAlloc_2653_, 2, v_v_2400_);
lean_ctor_set(v_reuseFailAlloc_2653_, 3, v_r_2633_);
lean_ctor_set(v_reuseFailAlloc_2653_, 4, v_r_2633_);
v___x_2646_ = v_reuseFailAlloc_2653_;
goto v_reusejp_2645_;
}
v_reusejp_2645_:
{
lean_object* v___x_2648_; 
lean_inc(v_r_2633_);
if (v_isShared_2638_ == 0)
{
lean_ctor_set(v___x_2637_, 3, v_r_2633_);
lean_ctor_set(v___x_2637_, 0, v___x_2548_);
v___x_2648_ = v___x_2637_;
goto v_reusejp_2647_;
}
else
{
lean_object* v_reuseFailAlloc_2652_; 
v_reuseFailAlloc_2652_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2652_, 0, v___x_2548_);
lean_ctor_set(v_reuseFailAlloc_2652_, 1, v_k_2634_);
lean_ctor_set(v_reuseFailAlloc_2652_, 2, v_v_2635_);
lean_ctor_set(v_reuseFailAlloc_2652_, 3, v_r_2633_);
lean_ctor_set(v_reuseFailAlloc_2652_, 4, v_r_2633_);
v___x_2648_ = v_reuseFailAlloc_2652_;
goto v_reusejp_2647_;
}
v_reusejp_2647_:
{
lean_object* v___x_2650_; 
if (v_isShared_2405_ == 0)
{
lean_ctor_set(v___x_2404_, 4, v___x_2648_);
lean_ctor_set(v___x_2404_, 3, v___x_2646_);
lean_ctor_set(v___x_2404_, 2, v_v_2640_);
lean_ctor_set(v___x_2404_, 1, v_k_2639_);
lean_ctor_set(v___x_2404_, 0, v___x_2644_);
v___x_2650_ = v___x_2404_;
goto v_reusejp_2649_;
}
else
{
lean_object* v_reuseFailAlloc_2651_; 
v_reuseFailAlloc_2651_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2651_, 0, v___x_2644_);
lean_ctor_set(v_reuseFailAlloc_2651_, 1, v_k_2639_);
lean_ctor_set(v_reuseFailAlloc_2651_, 2, v_v_2640_);
lean_ctor_set(v_reuseFailAlloc_2651_, 3, v___x_2646_);
lean_ctor_set(v_reuseFailAlloc_2651_, 4, v___x_2648_);
v___x_2650_ = v_reuseFailAlloc_2651_;
goto v_reusejp_2649_;
}
v_reusejp_2649_:
{
return v___x_2650_;
}
}
}
}
}
}
else
{
lean_object* v_r_2661_; 
v_r_2661_ = lean_ctor_get(v_impl_2547_, 4);
lean_inc(v_r_2661_);
if (lean_obj_tag(v_r_2661_) == 0)
{
lean_object* v_k_2662_; lean_object* v_v_2663_; lean_object* v___x_2665_; uint8_t v_isShared_2666_; uint8_t v_isSharedCheck_2674_; 
v_k_2662_ = lean_ctor_get(v_impl_2547_, 1);
v_v_2663_ = lean_ctor_get(v_impl_2547_, 2);
v_isSharedCheck_2674_ = !lean_is_exclusive(v_impl_2547_);
if (v_isSharedCheck_2674_ == 0)
{
lean_object* v_unused_2675_; lean_object* v_unused_2676_; lean_object* v_unused_2677_; 
v_unused_2675_ = lean_ctor_get(v_impl_2547_, 4);
lean_dec(v_unused_2675_);
v_unused_2676_ = lean_ctor_get(v_impl_2547_, 3);
lean_dec(v_unused_2676_);
v_unused_2677_ = lean_ctor_get(v_impl_2547_, 0);
lean_dec(v_unused_2677_);
v___x_2665_ = v_impl_2547_;
v_isShared_2666_ = v_isSharedCheck_2674_;
goto v_resetjp_2664_;
}
else
{
lean_inc(v_v_2663_);
lean_inc(v_k_2662_);
lean_dec(v_impl_2547_);
v___x_2665_ = lean_box(0);
v_isShared_2666_ = v_isSharedCheck_2674_;
goto v_resetjp_2664_;
}
v_resetjp_2664_:
{
lean_object* v___x_2667_; lean_object* v___x_2669_; 
v___x_2667_ = lean_unsigned_to_nat(3u);
if (v_isShared_2666_ == 0)
{
lean_ctor_set(v___x_2665_, 4, v_l_2632_);
lean_ctor_set(v___x_2665_, 2, v_v_2400_);
lean_ctor_set(v___x_2665_, 1, v_k_2399_);
lean_ctor_set(v___x_2665_, 0, v___x_2548_);
v___x_2669_ = v___x_2665_;
goto v_reusejp_2668_;
}
else
{
lean_object* v_reuseFailAlloc_2673_; 
v_reuseFailAlloc_2673_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2673_, 0, v___x_2548_);
lean_ctor_set(v_reuseFailAlloc_2673_, 1, v_k_2399_);
lean_ctor_set(v_reuseFailAlloc_2673_, 2, v_v_2400_);
lean_ctor_set(v_reuseFailAlloc_2673_, 3, v_l_2632_);
lean_ctor_set(v_reuseFailAlloc_2673_, 4, v_l_2632_);
v___x_2669_ = v_reuseFailAlloc_2673_;
goto v_reusejp_2668_;
}
v_reusejp_2668_:
{
lean_object* v___x_2671_; 
if (v_isShared_2405_ == 0)
{
lean_ctor_set(v___x_2404_, 4, v_r_2661_);
lean_ctor_set(v___x_2404_, 3, v___x_2669_);
lean_ctor_set(v___x_2404_, 2, v_v_2663_);
lean_ctor_set(v___x_2404_, 1, v_k_2662_);
lean_ctor_set(v___x_2404_, 0, v___x_2667_);
v___x_2671_ = v___x_2404_;
goto v_reusejp_2670_;
}
else
{
lean_object* v_reuseFailAlloc_2672_; 
v_reuseFailAlloc_2672_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2672_, 0, v___x_2667_);
lean_ctor_set(v_reuseFailAlloc_2672_, 1, v_k_2662_);
lean_ctor_set(v_reuseFailAlloc_2672_, 2, v_v_2663_);
lean_ctor_set(v_reuseFailAlloc_2672_, 3, v___x_2669_);
lean_ctor_set(v_reuseFailAlloc_2672_, 4, v_r_2661_);
v___x_2671_ = v_reuseFailAlloc_2672_;
goto v_reusejp_2670_;
}
v_reusejp_2670_:
{
return v___x_2671_;
}
}
}
}
else
{
lean_object* v___x_2678_; lean_object* v___x_2680_; 
v___x_2678_ = lean_unsigned_to_nat(2u);
if (v_isShared_2405_ == 0)
{
lean_ctor_set(v___x_2404_, 4, v_impl_2547_);
lean_ctor_set(v___x_2404_, 3, v_r_2661_);
lean_ctor_set(v___x_2404_, 0, v___x_2678_);
v___x_2680_ = v___x_2404_;
goto v_reusejp_2679_;
}
else
{
lean_object* v_reuseFailAlloc_2681_; 
v_reuseFailAlloc_2681_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2681_, 0, v___x_2678_);
lean_ctor_set(v_reuseFailAlloc_2681_, 1, v_k_2399_);
lean_ctor_set(v_reuseFailAlloc_2681_, 2, v_v_2400_);
lean_ctor_set(v_reuseFailAlloc_2681_, 3, v_r_2661_);
lean_ctor_set(v_reuseFailAlloc_2681_, 4, v_impl_2547_);
v___x_2680_ = v_reuseFailAlloc_2681_;
goto v_reusejp_2679_;
}
v_reusejp_2679_:
{
return v___x_2680_;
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
lean_object* v___x_2683_; lean_object* v___x_2684_; 
v___x_2683_ = lean_unsigned_to_nat(1u);
v___x_2684_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2684_, 0, v___x_2683_);
lean_ctor_set(v___x_2684_, 1, v_k_2395_);
lean_ctor_set(v___x_2684_, 2, v_v_2396_);
lean_ctor_set(v___x_2684_, 3, v_t_2397_);
lean_ctor_set(v___x_2684_, 4, v_t_2397_);
return v___x_2684_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1___redArg(lean_object* v_k_2685_, lean_object* v_t_2686_){
_start:
{
if (lean_obj_tag(v_t_2686_) == 0)
{
lean_object* v_k_2687_; lean_object* v_v_2688_; lean_object* v_l_2689_; lean_object* v_r_2690_; lean_object* v___x_2692_; uint8_t v_isShared_2693_; uint8_t v_isSharedCheck_3344_; 
v_k_2687_ = lean_ctor_get(v_t_2686_, 1);
v_v_2688_ = lean_ctor_get(v_t_2686_, 2);
v_l_2689_ = lean_ctor_get(v_t_2686_, 3);
v_r_2690_ = lean_ctor_get(v_t_2686_, 4);
v_isSharedCheck_3344_ = !lean_is_exclusive(v_t_2686_);
if (v_isSharedCheck_3344_ == 0)
{
lean_object* v_unused_3345_; 
v_unused_3345_ = lean_ctor_get(v_t_2686_, 0);
lean_dec(v_unused_3345_);
v___x_2692_ = v_t_2686_;
v_isShared_2693_ = v_isSharedCheck_3344_;
goto v_resetjp_2691_;
}
else
{
lean_inc(v_r_2690_);
lean_inc(v_l_2689_);
lean_inc(v_v_2688_);
lean_inc(v_k_2687_);
lean_dec(v_t_2686_);
v___x_2692_ = lean_box(0);
v_isShared_2693_ = v_isSharedCheck_3344_;
goto v_resetjp_2691_;
}
v_resetjp_2691_:
{
uint8_t v___x_2694_; 
v___x_2694_ = l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0(v_k_2685_, v_k_2687_);
switch(v___x_2694_)
{
case 0:
{
lean_object* v_impl_2695_; lean_object* v___x_2696_; 
v_impl_2695_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1___redArg(v_k_2685_, v_l_2689_);
v___x_2696_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_impl_2695_) == 0)
{
if (lean_obj_tag(v_r_2690_) == 0)
{
lean_object* v_size_2697_; lean_object* v_size_2698_; lean_object* v_k_2699_; lean_object* v_v_2700_; lean_object* v_l_2701_; lean_object* v_r_2702_; lean_object* v___x_2703_; lean_object* v___x_2704_; uint8_t v___x_2705_; 
v_size_2697_ = lean_ctor_get(v_impl_2695_, 0);
v_size_2698_ = lean_ctor_get(v_r_2690_, 0);
v_k_2699_ = lean_ctor_get(v_r_2690_, 1);
v_v_2700_ = lean_ctor_get(v_r_2690_, 2);
v_l_2701_ = lean_ctor_get(v_r_2690_, 3);
lean_inc(v_l_2701_);
v_r_2702_ = lean_ctor_get(v_r_2690_, 4);
v___x_2703_ = lean_unsigned_to_nat(3u);
v___x_2704_ = lean_nat_mul(v___x_2703_, v_size_2697_);
v___x_2705_ = lean_nat_dec_lt(v___x_2704_, v_size_2698_);
lean_dec(v___x_2704_);
if (v___x_2705_ == 0)
{
lean_object* v___x_2706_; lean_object* v___x_2707_; lean_object* v___x_2709_; 
lean_dec(v_l_2701_);
v___x_2706_ = lean_nat_add(v___x_2696_, v_size_2697_);
v___x_2707_ = lean_nat_add(v___x_2706_, v_size_2698_);
lean_dec(v___x_2706_);
if (v_isShared_2693_ == 0)
{
lean_ctor_set(v___x_2692_, 3, v_impl_2695_);
lean_ctor_set(v___x_2692_, 0, v___x_2707_);
v___x_2709_ = v___x_2692_;
goto v_reusejp_2708_;
}
else
{
lean_object* v_reuseFailAlloc_2710_; 
v_reuseFailAlloc_2710_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2710_, 0, v___x_2707_);
lean_ctor_set(v_reuseFailAlloc_2710_, 1, v_k_2687_);
lean_ctor_set(v_reuseFailAlloc_2710_, 2, v_v_2688_);
lean_ctor_set(v_reuseFailAlloc_2710_, 3, v_impl_2695_);
lean_ctor_set(v_reuseFailAlloc_2710_, 4, v_r_2690_);
v___x_2709_ = v_reuseFailAlloc_2710_;
goto v_reusejp_2708_;
}
v_reusejp_2708_:
{
return v___x_2709_;
}
}
else
{
lean_object* v___x_2712_; uint8_t v_isShared_2713_; uint8_t v_isSharedCheck_2774_; 
lean_inc(v_r_2702_);
lean_inc(v_v_2700_);
lean_inc(v_k_2699_);
lean_inc(v_size_2698_);
v_isSharedCheck_2774_ = !lean_is_exclusive(v_r_2690_);
if (v_isSharedCheck_2774_ == 0)
{
lean_object* v_unused_2775_; lean_object* v_unused_2776_; lean_object* v_unused_2777_; lean_object* v_unused_2778_; lean_object* v_unused_2779_; 
v_unused_2775_ = lean_ctor_get(v_r_2690_, 4);
lean_dec(v_unused_2775_);
v_unused_2776_ = lean_ctor_get(v_r_2690_, 3);
lean_dec(v_unused_2776_);
v_unused_2777_ = lean_ctor_get(v_r_2690_, 2);
lean_dec(v_unused_2777_);
v_unused_2778_ = lean_ctor_get(v_r_2690_, 1);
lean_dec(v_unused_2778_);
v_unused_2779_ = lean_ctor_get(v_r_2690_, 0);
lean_dec(v_unused_2779_);
v___x_2712_ = v_r_2690_;
v_isShared_2713_ = v_isSharedCheck_2774_;
goto v_resetjp_2711_;
}
else
{
lean_dec(v_r_2690_);
v___x_2712_ = lean_box(0);
v_isShared_2713_ = v_isSharedCheck_2774_;
goto v_resetjp_2711_;
}
v_resetjp_2711_:
{
lean_object* v_size_2714_; lean_object* v_k_2715_; lean_object* v_v_2716_; lean_object* v_l_2717_; lean_object* v_r_2718_; lean_object* v_size_2719_; lean_object* v___x_2720_; lean_object* v___x_2721_; uint8_t v___x_2722_; 
v_size_2714_ = lean_ctor_get(v_l_2701_, 0);
v_k_2715_ = lean_ctor_get(v_l_2701_, 1);
v_v_2716_ = lean_ctor_get(v_l_2701_, 2);
v_l_2717_ = lean_ctor_get(v_l_2701_, 3);
v_r_2718_ = lean_ctor_get(v_l_2701_, 4);
v_size_2719_ = lean_ctor_get(v_r_2702_, 0);
v___x_2720_ = lean_unsigned_to_nat(2u);
v___x_2721_ = lean_nat_mul(v___x_2720_, v_size_2719_);
v___x_2722_ = lean_nat_dec_lt(v_size_2714_, v___x_2721_);
lean_dec(v___x_2721_);
if (v___x_2722_ == 0)
{
lean_object* v___x_2724_; uint8_t v_isShared_2725_; uint8_t v_isSharedCheck_2750_; 
lean_inc(v_r_2718_);
lean_inc(v_l_2717_);
lean_inc(v_v_2716_);
lean_inc(v_k_2715_);
v_isSharedCheck_2750_ = !lean_is_exclusive(v_l_2701_);
if (v_isSharedCheck_2750_ == 0)
{
lean_object* v_unused_2751_; lean_object* v_unused_2752_; lean_object* v_unused_2753_; lean_object* v_unused_2754_; lean_object* v_unused_2755_; 
v_unused_2751_ = lean_ctor_get(v_l_2701_, 4);
lean_dec(v_unused_2751_);
v_unused_2752_ = lean_ctor_get(v_l_2701_, 3);
lean_dec(v_unused_2752_);
v_unused_2753_ = lean_ctor_get(v_l_2701_, 2);
lean_dec(v_unused_2753_);
v_unused_2754_ = lean_ctor_get(v_l_2701_, 1);
lean_dec(v_unused_2754_);
v_unused_2755_ = lean_ctor_get(v_l_2701_, 0);
lean_dec(v_unused_2755_);
v___x_2724_ = v_l_2701_;
v_isShared_2725_ = v_isSharedCheck_2750_;
goto v_resetjp_2723_;
}
else
{
lean_dec(v_l_2701_);
v___x_2724_ = lean_box(0);
v_isShared_2725_ = v_isSharedCheck_2750_;
goto v_resetjp_2723_;
}
v_resetjp_2723_:
{
lean_object* v___x_2726_; lean_object* v___x_2727_; lean_object* v___y_2729_; lean_object* v___y_2730_; lean_object* v___y_2731_; lean_object* v___y_2740_; 
v___x_2726_ = lean_nat_add(v___x_2696_, v_size_2697_);
v___x_2727_ = lean_nat_add(v___x_2726_, v_size_2698_);
lean_dec(v_size_2698_);
if (lean_obj_tag(v_l_2717_) == 0)
{
lean_object* v_size_2748_; 
v_size_2748_ = lean_ctor_get(v_l_2717_, 0);
lean_inc(v_size_2748_);
v___y_2740_ = v_size_2748_;
goto v___jp_2739_;
}
else
{
lean_object* v___x_2749_; 
v___x_2749_ = lean_unsigned_to_nat(0u);
v___y_2740_ = v___x_2749_;
goto v___jp_2739_;
}
v___jp_2728_:
{
lean_object* v___x_2732_; lean_object* v___x_2734_; 
v___x_2732_ = lean_nat_add(v___y_2730_, v___y_2731_);
lean_dec(v___y_2731_);
lean_dec(v___y_2730_);
if (v_isShared_2725_ == 0)
{
lean_ctor_set(v___x_2724_, 4, v_r_2702_);
lean_ctor_set(v___x_2724_, 3, v_r_2718_);
lean_ctor_set(v___x_2724_, 2, v_v_2700_);
lean_ctor_set(v___x_2724_, 1, v_k_2699_);
lean_ctor_set(v___x_2724_, 0, v___x_2732_);
v___x_2734_ = v___x_2724_;
goto v_reusejp_2733_;
}
else
{
lean_object* v_reuseFailAlloc_2738_; 
v_reuseFailAlloc_2738_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2738_, 0, v___x_2732_);
lean_ctor_set(v_reuseFailAlloc_2738_, 1, v_k_2699_);
lean_ctor_set(v_reuseFailAlloc_2738_, 2, v_v_2700_);
lean_ctor_set(v_reuseFailAlloc_2738_, 3, v_r_2718_);
lean_ctor_set(v_reuseFailAlloc_2738_, 4, v_r_2702_);
v___x_2734_ = v_reuseFailAlloc_2738_;
goto v_reusejp_2733_;
}
v_reusejp_2733_:
{
lean_object* v___x_2736_; 
if (v_isShared_2713_ == 0)
{
lean_ctor_set(v___x_2712_, 4, v___x_2734_);
lean_ctor_set(v___x_2712_, 3, v___y_2729_);
lean_ctor_set(v___x_2712_, 2, v_v_2716_);
lean_ctor_set(v___x_2712_, 1, v_k_2715_);
lean_ctor_set(v___x_2712_, 0, v___x_2727_);
v___x_2736_ = v___x_2712_;
goto v_reusejp_2735_;
}
else
{
lean_object* v_reuseFailAlloc_2737_; 
v_reuseFailAlloc_2737_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2737_, 0, v___x_2727_);
lean_ctor_set(v_reuseFailAlloc_2737_, 1, v_k_2715_);
lean_ctor_set(v_reuseFailAlloc_2737_, 2, v_v_2716_);
lean_ctor_set(v_reuseFailAlloc_2737_, 3, v___y_2729_);
lean_ctor_set(v_reuseFailAlloc_2737_, 4, v___x_2734_);
v___x_2736_ = v_reuseFailAlloc_2737_;
goto v_reusejp_2735_;
}
v_reusejp_2735_:
{
return v___x_2736_;
}
}
}
v___jp_2739_:
{
lean_object* v___x_2741_; lean_object* v___x_2743_; 
v___x_2741_ = lean_nat_add(v___x_2726_, v___y_2740_);
lean_dec(v___y_2740_);
lean_dec(v___x_2726_);
if (v_isShared_2693_ == 0)
{
lean_ctor_set(v___x_2692_, 4, v_l_2717_);
lean_ctor_set(v___x_2692_, 3, v_impl_2695_);
lean_ctor_set(v___x_2692_, 0, v___x_2741_);
v___x_2743_ = v___x_2692_;
goto v_reusejp_2742_;
}
else
{
lean_object* v_reuseFailAlloc_2747_; 
v_reuseFailAlloc_2747_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2747_, 0, v___x_2741_);
lean_ctor_set(v_reuseFailAlloc_2747_, 1, v_k_2687_);
lean_ctor_set(v_reuseFailAlloc_2747_, 2, v_v_2688_);
lean_ctor_set(v_reuseFailAlloc_2747_, 3, v_impl_2695_);
lean_ctor_set(v_reuseFailAlloc_2747_, 4, v_l_2717_);
v___x_2743_ = v_reuseFailAlloc_2747_;
goto v_reusejp_2742_;
}
v_reusejp_2742_:
{
lean_object* v___x_2744_; 
v___x_2744_ = lean_nat_add(v___x_2696_, v_size_2719_);
if (lean_obj_tag(v_r_2718_) == 0)
{
lean_object* v_size_2745_; 
v_size_2745_ = lean_ctor_get(v_r_2718_, 0);
lean_inc(v_size_2745_);
v___y_2729_ = v___x_2743_;
v___y_2730_ = v___x_2744_;
v___y_2731_ = v_size_2745_;
goto v___jp_2728_;
}
else
{
lean_object* v___x_2746_; 
v___x_2746_ = lean_unsigned_to_nat(0u);
v___y_2729_ = v___x_2743_;
v___y_2730_ = v___x_2744_;
v___y_2731_ = v___x_2746_;
goto v___jp_2728_;
}
}
}
}
}
else
{
lean_object* v___x_2756_; lean_object* v___x_2757_; lean_object* v___x_2758_; lean_object* v___x_2760_; 
lean_del_object(v___x_2692_);
v___x_2756_ = lean_nat_add(v___x_2696_, v_size_2697_);
v___x_2757_ = lean_nat_add(v___x_2756_, v_size_2698_);
lean_dec(v_size_2698_);
v___x_2758_ = lean_nat_add(v___x_2756_, v_size_2714_);
lean_dec(v___x_2756_);
lean_inc_ref(v_impl_2695_);
if (v_isShared_2713_ == 0)
{
lean_ctor_set(v___x_2712_, 4, v_l_2701_);
lean_ctor_set(v___x_2712_, 3, v_impl_2695_);
lean_ctor_set(v___x_2712_, 2, v_v_2688_);
lean_ctor_set(v___x_2712_, 1, v_k_2687_);
lean_ctor_set(v___x_2712_, 0, v___x_2758_);
v___x_2760_ = v___x_2712_;
goto v_reusejp_2759_;
}
else
{
lean_object* v_reuseFailAlloc_2773_; 
v_reuseFailAlloc_2773_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2773_, 0, v___x_2758_);
lean_ctor_set(v_reuseFailAlloc_2773_, 1, v_k_2687_);
lean_ctor_set(v_reuseFailAlloc_2773_, 2, v_v_2688_);
lean_ctor_set(v_reuseFailAlloc_2773_, 3, v_impl_2695_);
lean_ctor_set(v_reuseFailAlloc_2773_, 4, v_l_2701_);
v___x_2760_ = v_reuseFailAlloc_2773_;
goto v_reusejp_2759_;
}
v_reusejp_2759_:
{
lean_object* v___x_2762_; uint8_t v_isShared_2763_; uint8_t v_isSharedCheck_2767_; 
v_isSharedCheck_2767_ = !lean_is_exclusive(v_impl_2695_);
if (v_isSharedCheck_2767_ == 0)
{
lean_object* v_unused_2768_; lean_object* v_unused_2769_; lean_object* v_unused_2770_; lean_object* v_unused_2771_; lean_object* v_unused_2772_; 
v_unused_2768_ = lean_ctor_get(v_impl_2695_, 4);
lean_dec(v_unused_2768_);
v_unused_2769_ = lean_ctor_get(v_impl_2695_, 3);
lean_dec(v_unused_2769_);
v_unused_2770_ = lean_ctor_get(v_impl_2695_, 2);
lean_dec(v_unused_2770_);
v_unused_2771_ = lean_ctor_get(v_impl_2695_, 1);
lean_dec(v_unused_2771_);
v_unused_2772_ = lean_ctor_get(v_impl_2695_, 0);
lean_dec(v_unused_2772_);
v___x_2762_ = v_impl_2695_;
v_isShared_2763_ = v_isSharedCheck_2767_;
goto v_resetjp_2761_;
}
else
{
lean_dec(v_impl_2695_);
v___x_2762_ = lean_box(0);
v_isShared_2763_ = v_isSharedCheck_2767_;
goto v_resetjp_2761_;
}
v_resetjp_2761_:
{
lean_object* v___x_2765_; 
if (v_isShared_2763_ == 0)
{
lean_ctor_set(v___x_2762_, 4, v_r_2702_);
lean_ctor_set(v___x_2762_, 3, v___x_2760_);
lean_ctor_set(v___x_2762_, 2, v_v_2700_);
lean_ctor_set(v___x_2762_, 1, v_k_2699_);
lean_ctor_set(v___x_2762_, 0, v___x_2757_);
v___x_2765_ = v___x_2762_;
goto v_reusejp_2764_;
}
else
{
lean_object* v_reuseFailAlloc_2766_; 
v_reuseFailAlloc_2766_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2766_, 0, v___x_2757_);
lean_ctor_set(v_reuseFailAlloc_2766_, 1, v_k_2699_);
lean_ctor_set(v_reuseFailAlloc_2766_, 2, v_v_2700_);
lean_ctor_set(v_reuseFailAlloc_2766_, 3, v___x_2760_);
lean_ctor_set(v_reuseFailAlloc_2766_, 4, v_r_2702_);
v___x_2765_ = v_reuseFailAlloc_2766_;
goto v_reusejp_2764_;
}
v_reusejp_2764_:
{
return v___x_2765_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_2780_; lean_object* v___x_2781_; lean_object* v___x_2783_; 
v_size_2780_ = lean_ctor_get(v_impl_2695_, 0);
v___x_2781_ = lean_nat_add(v___x_2696_, v_size_2780_);
if (v_isShared_2693_ == 0)
{
lean_ctor_set(v___x_2692_, 3, v_impl_2695_);
lean_ctor_set(v___x_2692_, 0, v___x_2781_);
v___x_2783_ = v___x_2692_;
goto v_reusejp_2782_;
}
else
{
lean_object* v_reuseFailAlloc_2784_; 
v_reuseFailAlloc_2784_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2784_, 0, v___x_2781_);
lean_ctor_set(v_reuseFailAlloc_2784_, 1, v_k_2687_);
lean_ctor_set(v_reuseFailAlloc_2784_, 2, v_v_2688_);
lean_ctor_set(v_reuseFailAlloc_2784_, 3, v_impl_2695_);
lean_ctor_set(v_reuseFailAlloc_2784_, 4, v_r_2690_);
v___x_2783_ = v_reuseFailAlloc_2784_;
goto v_reusejp_2782_;
}
v_reusejp_2782_:
{
return v___x_2783_;
}
}
}
else
{
if (lean_obj_tag(v_r_2690_) == 0)
{
lean_object* v_l_2785_; 
v_l_2785_ = lean_ctor_get(v_r_2690_, 3);
lean_inc(v_l_2785_);
if (lean_obj_tag(v_l_2785_) == 0)
{
lean_object* v_r_2786_; 
v_r_2786_ = lean_ctor_get(v_r_2690_, 4);
lean_inc(v_r_2786_);
if (lean_obj_tag(v_r_2786_) == 0)
{
lean_object* v_size_2787_; lean_object* v_k_2788_; lean_object* v_v_2789_; lean_object* v___x_2791_; uint8_t v_isShared_2792_; uint8_t v_isSharedCheck_2802_; 
v_size_2787_ = lean_ctor_get(v_r_2690_, 0);
v_k_2788_ = lean_ctor_get(v_r_2690_, 1);
v_v_2789_ = lean_ctor_get(v_r_2690_, 2);
v_isSharedCheck_2802_ = !lean_is_exclusive(v_r_2690_);
if (v_isSharedCheck_2802_ == 0)
{
lean_object* v_unused_2803_; lean_object* v_unused_2804_; 
v_unused_2803_ = lean_ctor_get(v_r_2690_, 4);
lean_dec(v_unused_2803_);
v_unused_2804_ = lean_ctor_get(v_r_2690_, 3);
lean_dec(v_unused_2804_);
v___x_2791_ = v_r_2690_;
v_isShared_2792_ = v_isSharedCheck_2802_;
goto v_resetjp_2790_;
}
else
{
lean_inc(v_v_2789_);
lean_inc(v_k_2788_);
lean_inc(v_size_2787_);
lean_dec(v_r_2690_);
v___x_2791_ = lean_box(0);
v_isShared_2792_ = v_isSharedCheck_2802_;
goto v_resetjp_2790_;
}
v_resetjp_2790_:
{
lean_object* v_size_2793_; lean_object* v___x_2794_; lean_object* v___x_2795_; lean_object* v___x_2797_; 
v_size_2793_ = lean_ctor_get(v_l_2785_, 0);
v___x_2794_ = lean_nat_add(v___x_2696_, v_size_2787_);
lean_dec(v_size_2787_);
v___x_2795_ = lean_nat_add(v___x_2696_, v_size_2793_);
if (v_isShared_2792_ == 0)
{
lean_ctor_set(v___x_2791_, 4, v_l_2785_);
lean_ctor_set(v___x_2791_, 3, v_impl_2695_);
lean_ctor_set(v___x_2791_, 2, v_v_2688_);
lean_ctor_set(v___x_2791_, 1, v_k_2687_);
lean_ctor_set(v___x_2791_, 0, v___x_2795_);
v___x_2797_ = v___x_2791_;
goto v_reusejp_2796_;
}
else
{
lean_object* v_reuseFailAlloc_2801_; 
v_reuseFailAlloc_2801_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2801_, 0, v___x_2795_);
lean_ctor_set(v_reuseFailAlloc_2801_, 1, v_k_2687_);
lean_ctor_set(v_reuseFailAlloc_2801_, 2, v_v_2688_);
lean_ctor_set(v_reuseFailAlloc_2801_, 3, v_impl_2695_);
lean_ctor_set(v_reuseFailAlloc_2801_, 4, v_l_2785_);
v___x_2797_ = v_reuseFailAlloc_2801_;
goto v_reusejp_2796_;
}
v_reusejp_2796_:
{
lean_object* v___x_2799_; 
if (v_isShared_2693_ == 0)
{
lean_ctor_set(v___x_2692_, 4, v_r_2786_);
lean_ctor_set(v___x_2692_, 3, v___x_2797_);
lean_ctor_set(v___x_2692_, 2, v_v_2789_);
lean_ctor_set(v___x_2692_, 1, v_k_2788_);
lean_ctor_set(v___x_2692_, 0, v___x_2794_);
v___x_2799_ = v___x_2692_;
goto v_reusejp_2798_;
}
else
{
lean_object* v_reuseFailAlloc_2800_; 
v_reuseFailAlloc_2800_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2800_, 0, v___x_2794_);
lean_ctor_set(v_reuseFailAlloc_2800_, 1, v_k_2788_);
lean_ctor_set(v_reuseFailAlloc_2800_, 2, v_v_2789_);
lean_ctor_set(v_reuseFailAlloc_2800_, 3, v___x_2797_);
lean_ctor_set(v_reuseFailAlloc_2800_, 4, v_r_2786_);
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
else
{
lean_object* v_k_2805_; lean_object* v_v_2806_; lean_object* v___x_2808_; uint8_t v_isShared_2809_; uint8_t v_isSharedCheck_2829_; 
v_k_2805_ = lean_ctor_get(v_r_2690_, 1);
v_v_2806_ = lean_ctor_get(v_r_2690_, 2);
v_isSharedCheck_2829_ = !lean_is_exclusive(v_r_2690_);
if (v_isSharedCheck_2829_ == 0)
{
lean_object* v_unused_2830_; lean_object* v_unused_2831_; lean_object* v_unused_2832_; 
v_unused_2830_ = lean_ctor_get(v_r_2690_, 4);
lean_dec(v_unused_2830_);
v_unused_2831_ = lean_ctor_get(v_r_2690_, 3);
lean_dec(v_unused_2831_);
v_unused_2832_ = lean_ctor_get(v_r_2690_, 0);
lean_dec(v_unused_2832_);
v___x_2808_ = v_r_2690_;
v_isShared_2809_ = v_isSharedCheck_2829_;
goto v_resetjp_2807_;
}
else
{
lean_inc(v_v_2806_);
lean_inc(v_k_2805_);
lean_dec(v_r_2690_);
v___x_2808_ = lean_box(0);
v_isShared_2809_ = v_isSharedCheck_2829_;
goto v_resetjp_2807_;
}
v_resetjp_2807_:
{
lean_object* v_k_2810_; lean_object* v_v_2811_; lean_object* v___x_2813_; uint8_t v_isShared_2814_; uint8_t v_isSharedCheck_2825_; 
v_k_2810_ = lean_ctor_get(v_l_2785_, 1);
v_v_2811_ = lean_ctor_get(v_l_2785_, 2);
v_isSharedCheck_2825_ = !lean_is_exclusive(v_l_2785_);
if (v_isSharedCheck_2825_ == 0)
{
lean_object* v_unused_2826_; lean_object* v_unused_2827_; lean_object* v_unused_2828_; 
v_unused_2826_ = lean_ctor_get(v_l_2785_, 4);
lean_dec(v_unused_2826_);
v_unused_2827_ = lean_ctor_get(v_l_2785_, 3);
lean_dec(v_unused_2827_);
v_unused_2828_ = lean_ctor_get(v_l_2785_, 0);
lean_dec(v_unused_2828_);
v___x_2813_ = v_l_2785_;
v_isShared_2814_ = v_isSharedCheck_2825_;
goto v_resetjp_2812_;
}
else
{
lean_inc(v_v_2811_);
lean_inc(v_k_2810_);
lean_dec(v_l_2785_);
v___x_2813_ = lean_box(0);
v_isShared_2814_ = v_isSharedCheck_2825_;
goto v_resetjp_2812_;
}
v_resetjp_2812_:
{
lean_object* v___x_2815_; lean_object* v___x_2817_; 
v___x_2815_ = lean_unsigned_to_nat(3u);
if (v_isShared_2814_ == 0)
{
lean_ctor_set(v___x_2813_, 4, v_r_2786_);
lean_ctor_set(v___x_2813_, 3, v_r_2786_);
lean_ctor_set(v___x_2813_, 2, v_v_2688_);
lean_ctor_set(v___x_2813_, 1, v_k_2687_);
lean_ctor_set(v___x_2813_, 0, v___x_2696_);
v___x_2817_ = v___x_2813_;
goto v_reusejp_2816_;
}
else
{
lean_object* v_reuseFailAlloc_2824_; 
v_reuseFailAlloc_2824_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2824_, 0, v___x_2696_);
lean_ctor_set(v_reuseFailAlloc_2824_, 1, v_k_2687_);
lean_ctor_set(v_reuseFailAlloc_2824_, 2, v_v_2688_);
lean_ctor_set(v_reuseFailAlloc_2824_, 3, v_r_2786_);
lean_ctor_set(v_reuseFailAlloc_2824_, 4, v_r_2786_);
v___x_2817_ = v_reuseFailAlloc_2824_;
goto v_reusejp_2816_;
}
v_reusejp_2816_:
{
lean_object* v___x_2819_; 
if (v_isShared_2809_ == 0)
{
lean_ctor_set(v___x_2808_, 3, v_r_2786_);
lean_ctor_set(v___x_2808_, 0, v___x_2696_);
v___x_2819_ = v___x_2808_;
goto v_reusejp_2818_;
}
else
{
lean_object* v_reuseFailAlloc_2823_; 
v_reuseFailAlloc_2823_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2823_, 0, v___x_2696_);
lean_ctor_set(v_reuseFailAlloc_2823_, 1, v_k_2805_);
lean_ctor_set(v_reuseFailAlloc_2823_, 2, v_v_2806_);
lean_ctor_set(v_reuseFailAlloc_2823_, 3, v_r_2786_);
lean_ctor_set(v_reuseFailAlloc_2823_, 4, v_r_2786_);
v___x_2819_ = v_reuseFailAlloc_2823_;
goto v_reusejp_2818_;
}
v_reusejp_2818_:
{
lean_object* v___x_2821_; 
if (v_isShared_2693_ == 0)
{
lean_ctor_set(v___x_2692_, 4, v___x_2819_);
lean_ctor_set(v___x_2692_, 3, v___x_2817_);
lean_ctor_set(v___x_2692_, 2, v_v_2811_);
lean_ctor_set(v___x_2692_, 1, v_k_2810_);
lean_ctor_set(v___x_2692_, 0, v___x_2815_);
v___x_2821_ = v___x_2692_;
goto v_reusejp_2820_;
}
else
{
lean_object* v_reuseFailAlloc_2822_; 
v_reuseFailAlloc_2822_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2822_, 0, v___x_2815_);
lean_ctor_set(v_reuseFailAlloc_2822_, 1, v_k_2810_);
lean_ctor_set(v_reuseFailAlloc_2822_, 2, v_v_2811_);
lean_ctor_set(v_reuseFailAlloc_2822_, 3, v___x_2817_);
lean_ctor_set(v_reuseFailAlloc_2822_, 4, v___x_2819_);
v___x_2821_ = v_reuseFailAlloc_2822_;
goto v_reusejp_2820_;
}
v_reusejp_2820_:
{
return v___x_2821_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_2833_; 
v_r_2833_ = lean_ctor_get(v_r_2690_, 4);
lean_inc(v_r_2833_);
if (lean_obj_tag(v_r_2833_) == 0)
{
lean_object* v_k_2834_; lean_object* v_v_2835_; lean_object* v___x_2837_; uint8_t v_isShared_2838_; uint8_t v_isSharedCheck_2846_; 
v_k_2834_ = lean_ctor_get(v_r_2690_, 1);
v_v_2835_ = lean_ctor_get(v_r_2690_, 2);
v_isSharedCheck_2846_ = !lean_is_exclusive(v_r_2690_);
if (v_isSharedCheck_2846_ == 0)
{
lean_object* v_unused_2847_; lean_object* v_unused_2848_; lean_object* v_unused_2849_; 
v_unused_2847_ = lean_ctor_get(v_r_2690_, 4);
lean_dec(v_unused_2847_);
v_unused_2848_ = lean_ctor_get(v_r_2690_, 3);
lean_dec(v_unused_2848_);
v_unused_2849_ = lean_ctor_get(v_r_2690_, 0);
lean_dec(v_unused_2849_);
v___x_2837_ = v_r_2690_;
v_isShared_2838_ = v_isSharedCheck_2846_;
goto v_resetjp_2836_;
}
else
{
lean_inc(v_v_2835_);
lean_inc(v_k_2834_);
lean_dec(v_r_2690_);
v___x_2837_ = lean_box(0);
v_isShared_2838_ = v_isSharedCheck_2846_;
goto v_resetjp_2836_;
}
v_resetjp_2836_:
{
lean_object* v___x_2839_; lean_object* v___x_2841_; 
v___x_2839_ = lean_unsigned_to_nat(3u);
if (v_isShared_2838_ == 0)
{
lean_ctor_set(v___x_2837_, 4, v_l_2785_);
lean_ctor_set(v___x_2837_, 2, v_v_2688_);
lean_ctor_set(v___x_2837_, 1, v_k_2687_);
lean_ctor_set(v___x_2837_, 0, v___x_2696_);
v___x_2841_ = v___x_2837_;
goto v_reusejp_2840_;
}
else
{
lean_object* v_reuseFailAlloc_2845_; 
v_reuseFailAlloc_2845_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2845_, 0, v___x_2696_);
lean_ctor_set(v_reuseFailAlloc_2845_, 1, v_k_2687_);
lean_ctor_set(v_reuseFailAlloc_2845_, 2, v_v_2688_);
lean_ctor_set(v_reuseFailAlloc_2845_, 3, v_l_2785_);
lean_ctor_set(v_reuseFailAlloc_2845_, 4, v_l_2785_);
v___x_2841_ = v_reuseFailAlloc_2845_;
goto v_reusejp_2840_;
}
v_reusejp_2840_:
{
lean_object* v___x_2843_; 
if (v_isShared_2693_ == 0)
{
lean_ctor_set(v___x_2692_, 4, v_r_2833_);
lean_ctor_set(v___x_2692_, 3, v___x_2841_);
lean_ctor_set(v___x_2692_, 2, v_v_2835_);
lean_ctor_set(v___x_2692_, 1, v_k_2834_);
lean_ctor_set(v___x_2692_, 0, v___x_2839_);
v___x_2843_ = v___x_2692_;
goto v_reusejp_2842_;
}
else
{
lean_object* v_reuseFailAlloc_2844_; 
v_reuseFailAlloc_2844_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2844_, 0, v___x_2839_);
lean_ctor_set(v_reuseFailAlloc_2844_, 1, v_k_2834_);
lean_ctor_set(v_reuseFailAlloc_2844_, 2, v_v_2835_);
lean_ctor_set(v_reuseFailAlloc_2844_, 3, v___x_2841_);
lean_ctor_set(v_reuseFailAlloc_2844_, 4, v_r_2833_);
v___x_2843_ = v_reuseFailAlloc_2844_;
goto v_reusejp_2842_;
}
v_reusejp_2842_:
{
return v___x_2843_;
}
}
}
}
else
{
lean_object* v_size_2850_; lean_object* v_k_2851_; lean_object* v_v_2852_; lean_object* v___x_2854_; uint8_t v_isShared_2855_; uint8_t v_isSharedCheck_2863_; 
v_size_2850_ = lean_ctor_get(v_r_2690_, 0);
v_k_2851_ = lean_ctor_get(v_r_2690_, 1);
v_v_2852_ = lean_ctor_get(v_r_2690_, 2);
v_isSharedCheck_2863_ = !lean_is_exclusive(v_r_2690_);
if (v_isSharedCheck_2863_ == 0)
{
lean_object* v_unused_2864_; lean_object* v_unused_2865_; 
v_unused_2864_ = lean_ctor_get(v_r_2690_, 4);
lean_dec(v_unused_2864_);
v_unused_2865_ = lean_ctor_get(v_r_2690_, 3);
lean_dec(v_unused_2865_);
v___x_2854_ = v_r_2690_;
v_isShared_2855_ = v_isSharedCheck_2863_;
goto v_resetjp_2853_;
}
else
{
lean_inc(v_v_2852_);
lean_inc(v_k_2851_);
lean_inc(v_size_2850_);
lean_dec(v_r_2690_);
v___x_2854_ = lean_box(0);
v_isShared_2855_ = v_isSharedCheck_2863_;
goto v_resetjp_2853_;
}
v_resetjp_2853_:
{
lean_object* v___x_2857_; 
if (v_isShared_2855_ == 0)
{
lean_ctor_set(v___x_2854_, 3, v_r_2833_);
v___x_2857_ = v___x_2854_;
goto v_reusejp_2856_;
}
else
{
lean_object* v_reuseFailAlloc_2862_; 
v_reuseFailAlloc_2862_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2862_, 0, v_size_2850_);
lean_ctor_set(v_reuseFailAlloc_2862_, 1, v_k_2851_);
lean_ctor_set(v_reuseFailAlloc_2862_, 2, v_v_2852_);
lean_ctor_set(v_reuseFailAlloc_2862_, 3, v_r_2833_);
lean_ctor_set(v_reuseFailAlloc_2862_, 4, v_r_2833_);
v___x_2857_ = v_reuseFailAlloc_2862_;
goto v_reusejp_2856_;
}
v_reusejp_2856_:
{
lean_object* v___x_2858_; lean_object* v___x_2860_; 
v___x_2858_ = lean_unsigned_to_nat(2u);
if (v_isShared_2693_ == 0)
{
lean_ctor_set(v___x_2692_, 4, v___x_2857_);
lean_ctor_set(v___x_2692_, 3, v_r_2833_);
lean_ctor_set(v___x_2692_, 0, v___x_2858_);
v___x_2860_ = v___x_2692_;
goto v_reusejp_2859_;
}
else
{
lean_object* v_reuseFailAlloc_2861_; 
v_reuseFailAlloc_2861_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2861_, 0, v___x_2858_);
lean_ctor_set(v_reuseFailAlloc_2861_, 1, v_k_2687_);
lean_ctor_set(v_reuseFailAlloc_2861_, 2, v_v_2688_);
lean_ctor_set(v_reuseFailAlloc_2861_, 3, v_r_2833_);
lean_ctor_set(v_reuseFailAlloc_2861_, 4, v___x_2857_);
v___x_2860_ = v_reuseFailAlloc_2861_;
goto v_reusejp_2859_;
}
v_reusejp_2859_:
{
return v___x_2860_;
}
}
}
}
}
}
else
{
lean_object* v___x_2867_; 
if (v_isShared_2693_ == 0)
{
lean_ctor_set(v___x_2692_, 3, v_r_2690_);
lean_ctor_set(v___x_2692_, 0, v___x_2696_);
v___x_2867_ = v___x_2692_;
goto v_reusejp_2866_;
}
else
{
lean_object* v_reuseFailAlloc_2868_; 
v_reuseFailAlloc_2868_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2868_, 0, v___x_2696_);
lean_ctor_set(v_reuseFailAlloc_2868_, 1, v_k_2687_);
lean_ctor_set(v_reuseFailAlloc_2868_, 2, v_v_2688_);
lean_ctor_set(v_reuseFailAlloc_2868_, 3, v_r_2690_);
lean_ctor_set(v_reuseFailAlloc_2868_, 4, v_r_2690_);
v___x_2867_ = v_reuseFailAlloc_2868_;
goto v_reusejp_2866_;
}
v_reusejp_2866_:
{
return v___x_2867_;
}
}
}
}
case 1:
{
lean_del_object(v___x_2692_);
lean_dec(v_v_2688_);
lean_dec(v_k_2687_);
if (lean_obj_tag(v_l_2689_) == 0)
{
if (lean_obj_tag(v_r_2690_) == 0)
{
lean_object* v_size_2869_; lean_object* v_k_2870_; lean_object* v_v_2871_; lean_object* v_l_2872_; lean_object* v_r_2873_; lean_object* v_size_2874_; lean_object* v_k_2875_; lean_object* v_v_2876_; lean_object* v_l_2877_; lean_object* v_r_2878_; lean_object* v___x_2879_; uint8_t v___x_2880_; 
v_size_2869_ = lean_ctor_get(v_l_2689_, 0);
v_k_2870_ = lean_ctor_get(v_l_2689_, 1);
v_v_2871_ = lean_ctor_get(v_l_2689_, 2);
v_l_2872_ = lean_ctor_get(v_l_2689_, 3);
v_r_2873_ = lean_ctor_get(v_l_2689_, 4);
lean_inc(v_r_2873_);
v_size_2874_ = lean_ctor_get(v_r_2690_, 0);
v_k_2875_ = lean_ctor_get(v_r_2690_, 1);
v_v_2876_ = lean_ctor_get(v_r_2690_, 2);
v_l_2877_ = lean_ctor_get(v_r_2690_, 3);
lean_inc(v_l_2877_);
v_r_2878_ = lean_ctor_get(v_r_2690_, 4);
v___x_2879_ = lean_unsigned_to_nat(1u);
v___x_2880_ = lean_nat_dec_lt(v_size_2869_, v_size_2874_);
if (v___x_2880_ == 0)
{
lean_object* v___x_2882_; uint8_t v_isShared_2883_; uint8_t v_isSharedCheck_3016_; 
lean_inc(v_l_2872_);
lean_inc(v_v_2871_);
lean_inc(v_k_2870_);
v_isSharedCheck_3016_ = !lean_is_exclusive(v_l_2689_);
if (v_isSharedCheck_3016_ == 0)
{
lean_object* v_unused_3017_; lean_object* v_unused_3018_; lean_object* v_unused_3019_; lean_object* v_unused_3020_; lean_object* v_unused_3021_; 
v_unused_3017_ = lean_ctor_get(v_l_2689_, 4);
lean_dec(v_unused_3017_);
v_unused_3018_ = lean_ctor_get(v_l_2689_, 3);
lean_dec(v_unused_3018_);
v_unused_3019_ = lean_ctor_get(v_l_2689_, 2);
lean_dec(v_unused_3019_);
v_unused_3020_ = lean_ctor_get(v_l_2689_, 1);
lean_dec(v_unused_3020_);
v_unused_3021_ = lean_ctor_get(v_l_2689_, 0);
lean_dec(v_unused_3021_);
v___x_2882_ = v_l_2689_;
v_isShared_2883_ = v_isSharedCheck_3016_;
goto v_resetjp_2881_;
}
else
{
lean_dec(v_l_2689_);
v___x_2882_ = lean_box(0);
v_isShared_2883_ = v_isSharedCheck_3016_;
goto v_resetjp_2881_;
}
v_resetjp_2881_:
{
lean_object* v___x_2884_; lean_object* v_tree_2885_; 
v___x_2884_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_2870_, v_v_2871_, v_l_2872_, v_r_2873_);
v_tree_2885_ = lean_ctor_get(v___x_2884_, 2);
if (lean_obj_tag(v_tree_2885_) == 0)
{
lean_object* v_k_2886_; lean_object* v_v_2887_; lean_object* v_size_2888_; lean_object* v___x_2889_; lean_object* v___x_2890_; uint8_t v___x_2891_; 
lean_inc_ref(v_tree_2885_);
v_k_2886_ = lean_ctor_get(v___x_2884_, 0);
lean_inc(v_k_2886_);
v_v_2887_ = lean_ctor_get(v___x_2884_, 1);
lean_inc(v_v_2887_);
lean_dec_ref(v___x_2884_);
v_size_2888_ = lean_ctor_get(v_tree_2885_, 0);
v___x_2889_ = lean_unsigned_to_nat(3u);
v___x_2890_ = lean_nat_mul(v___x_2889_, v_size_2888_);
v___x_2891_ = lean_nat_dec_lt(v___x_2890_, v_size_2874_);
lean_dec(v___x_2890_);
if (v___x_2891_ == 0)
{
lean_object* v___x_2892_; lean_object* v___x_2893_; lean_object* v___x_2895_; 
lean_dec(v_l_2877_);
v___x_2892_ = lean_nat_add(v___x_2879_, v_size_2888_);
v___x_2893_ = lean_nat_add(v___x_2892_, v_size_2874_);
lean_dec(v___x_2892_);
if (v_isShared_2883_ == 0)
{
lean_ctor_set(v___x_2882_, 4, v_r_2690_);
lean_ctor_set(v___x_2882_, 3, v_tree_2885_);
lean_ctor_set(v___x_2882_, 2, v_v_2887_);
lean_ctor_set(v___x_2882_, 1, v_k_2886_);
lean_ctor_set(v___x_2882_, 0, v___x_2893_);
v___x_2895_ = v___x_2882_;
goto v_reusejp_2894_;
}
else
{
lean_object* v_reuseFailAlloc_2896_; 
v_reuseFailAlloc_2896_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2896_, 0, v___x_2893_);
lean_ctor_set(v_reuseFailAlloc_2896_, 1, v_k_2886_);
lean_ctor_set(v_reuseFailAlloc_2896_, 2, v_v_2887_);
lean_ctor_set(v_reuseFailAlloc_2896_, 3, v_tree_2885_);
lean_ctor_set(v_reuseFailAlloc_2896_, 4, v_r_2690_);
v___x_2895_ = v_reuseFailAlloc_2896_;
goto v_reusejp_2894_;
}
v_reusejp_2894_:
{
return v___x_2895_;
}
}
else
{
lean_object* v___x_2898_; uint8_t v_isShared_2899_; uint8_t v_isSharedCheck_2951_; 
lean_inc(v_r_2878_);
lean_inc(v_v_2876_);
lean_inc(v_k_2875_);
lean_inc(v_size_2874_);
v_isSharedCheck_2951_ = !lean_is_exclusive(v_r_2690_);
if (v_isSharedCheck_2951_ == 0)
{
lean_object* v_unused_2952_; lean_object* v_unused_2953_; lean_object* v_unused_2954_; lean_object* v_unused_2955_; lean_object* v_unused_2956_; 
v_unused_2952_ = lean_ctor_get(v_r_2690_, 4);
lean_dec(v_unused_2952_);
v_unused_2953_ = lean_ctor_get(v_r_2690_, 3);
lean_dec(v_unused_2953_);
v_unused_2954_ = lean_ctor_get(v_r_2690_, 2);
lean_dec(v_unused_2954_);
v_unused_2955_ = lean_ctor_get(v_r_2690_, 1);
lean_dec(v_unused_2955_);
v_unused_2956_ = lean_ctor_get(v_r_2690_, 0);
lean_dec(v_unused_2956_);
v___x_2898_ = v_r_2690_;
v_isShared_2899_ = v_isSharedCheck_2951_;
goto v_resetjp_2897_;
}
else
{
lean_dec(v_r_2690_);
v___x_2898_ = lean_box(0);
v_isShared_2899_ = v_isSharedCheck_2951_;
goto v_resetjp_2897_;
}
v_resetjp_2897_:
{
lean_object* v_size_2900_; lean_object* v_k_2901_; lean_object* v_v_2902_; lean_object* v_l_2903_; lean_object* v_r_2904_; lean_object* v_size_2905_; lean_object* v___x_2906_; lean_object* v___x_2907_; uint8_t v___x_2908_; 
v_size_2900_ = lean_ctor_get(v_l_2877_, 0);
v_k_2901_ = lean_ctor_get(v_l_2877_, 1);
v_v_2902_ = lean_ctor_get(v_l_2877_, 2);
v_l_2903_ = lean_ctor_get(v_l_2877_, 3);
v_r_2904_ = lean_ctor_get(v_l_2877_, 4);
v_size_2905_ = lean_ctor_get(v_r_2878_, 0);
v___x_2906_ = lean_unsigned_to_nat(2u);
v___x_2907_ = lean_nat_mul(v___x_2906_, v_size_2905_);
v___x_2908_ = lean_nat_dec_lt(v_size_2900_, v___x_2907_);
lean_dec(v___x_2907_);
if (v___x_2908_ == 0)
{
lean_object* v___x_2910_; uint8_t v_isShared_2911_; uint8_t v_isSharedCheck_2936_; 
lean_inc(v_r_2904_);
lean_inc(v_l_2903_);
lean_inc(v_v_2902_);
lean_inc(v_k_2901_);
v_isSharedCheck_2936_ = !lean_is_exclusive(v_l_2877_);
if (v_isSharedCheck_2936_ == 0)
{
lean_object* v_unused_2937_; lean_object* v_unused_2938_; lean_object* v_unused_2939_; lean_object* v_unused_2940_; lean_object* v_unused_2941_; 
v_unused_2937_ = lean_ctor_get(v_l_2877_, 4);
lean_dec(v_unused_2937_);
v_unused_2938_ = lean_ctor_get(v_l_2877_, 3);
lean_dec(v_unused_2938_);
v_unused_2939_ = lean_ctor_get(v_l_2877_, 2);
lean_dec(v_unused_2939_);
v_unused_2940_ = lean_ctor_get(v_l_2877_, 1);
lean_dec(v_unused_2940_);
v_unused_2941_ = lean_ctor_get(v_l_2877_, 0);
lean_dec(v_unused_2941_);
v___x_2910_ = v_l_2877_;
v_isShared_2911_ = v_isSharedCheck_2936_;
goto v_resetjp_2909_;
}
else
{
lean_dec(v_l_2877_);
v___x_2910_ = lean_box(0);
v_isShared_2911_ = v_isSharedCheck_2936_;
goto v_resetjp_2909_;
}
v_resetjp_2909_:
{
lean_object* v___x_2912_; lean_object* v___x_2913_; lean_object* v___y_2915_; lean_object* v___y_2916_; lean_object* v___y_2917_; lean_object* v___y_2926_; 
v___x_2912_ = lean_nat_add(v___x_2879_, v_size_2888_);
v___x_2913_ = lean_nat_add(v___x_2912_, v_size_2874_);
lean_dec(v_size_2874_);
if (lean_obj_tag(v_l_2903_) == 0)
{
lean_object* v_size_2934_; 
v_size_2934_ = lean_ctor_get(v_l_2903_, 0);
lean_inc(v_size_2934_);
v___y_2926_ = v_size_2934_;
goto v___jp_2925_;
}
else
{
lean_object* v___x_2935_; 
v___x_2935_ = lean_unsigned_to_nat(0u);
v___y_2926_ = v___x_2935_;
goto v___jp_2925_;
}
v___jp_2914_:
{
lean_object* v___x_2918_; lean_object* v___x_2920_; 
v___x_2918_ = lean_nat_add(v___y_2915_, v___y_2917_);
lean_dec(v___y_2917_);
lean_dec(v___y_2915_);
if (v_isShared_2911_ == 0)
{
lean_ctor_set(v___x_2910_, 4, v_r_2878_);
lean_ctor_set(v___x_2910_, 3, v_r_2904_);
lean_ctor_set(v___x_2910_, 2, v_v_2876_);
lean_ctor_set(v___x_2910_, 1, v_k_2875_);
lean_ctor_set(v___x_2910_, 0, v___x_2918_);
v___x_2920_ = v___x_2910_;
goto v_reusejp_2919_;
}
else
{
lean_object* v_reuseFailAlloc_2924_; 
v_reuseFailAlloc_2924_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2924_, 0, v___x_2918_);
lean_ctor_set(v_reuseFailAlloc_2924_, 1, v_k_2875_);
lean_ctor_set(v_reuseFailAlloc_2924_, 2, v_v_2876_);
lean_ctor_set(v_reuseFailAlloc_2924_, 3, v_r_2904_);
lean_ctor_set(v_reuseFailAlloc_2924_, 4, v_r_2878_);
v___x_2920_ = v_reuseFailAlloc_2924_;
goto v_reusejp_2919_;
}
v_reusejp_2919_:
{
lean_object* v___x_2922_; 
if (v_isShared_2899_ == 0)
{
lean_ctor_set(v___x_2898_, 4, v___x_2920_);
lean_ctor_set(v___x_2898_, 3, v___y_2916_);
lean_ctor_set(v___x_2898_, 2, v_v_2902_);
lean_ctor_set(v___x_2898_, 1, v_k_2901_);
lean_ctor_set(v___x_2898_, 0, v___x_2913_);
v___x_2922_ = v___x_2898_;
goto v_reusejp_2921_;
}
else
{
lean_object* v_reuseFailAlloc_2923_; 
v_reuseFailAlloc_2923_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2923_, 0, v___x_2913_);
lean_ctor_set(v_reuseFailAlloc_2923_, 1, v_k_2901_);
lean_ctor_set(v_reuseFailAlloc_2923_, 2, v_v_2902_);
lean_ctor_set(v_reuseFailAlloc_2923_, 3, v___y_2916_);
lean_ctor_set(v_reuseFailAlloc_2923_, 4, v___x_2920_);
v___x_2922_ = v_reuseFailAlloc_2923_;
goto v_reusejp_2921_;
}
v_reusejp_2921_:
{
return v___x_2922_;
}
}
}
v___jp_2925_:
{
lean_object* v___x_2927_; lean_object* v___x_2929_; 
v___x_2927_ = lean_nat_add(v___x_2912_, v___y_2926_);
lean_dec(v___y_2926_);
lean_dec(v___x_2912_);
if (v_isShared_2883_ == 0)
{
lean_ctor_set(v___x_2882_, 4, v_l_2903_);
lean_ctor_set(v___x_2882_, 3, v_tree_2885_);
lean_ctor_set(v___x_2882_, 2, v_v_2887_);
lean_ctor_set(v___x_2882_, 1, v_k_2886_);
lean_ctor_set(v___x_2882_, 0, v___x_2927_);
v___x_2929_ = v___x_2882_;
goto v_reusejp_2928_;
}
else
{
lean_object* v_reuseFailAlloc_2933_; 
v_reuseFailAlloc_2933_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2933_, 0, v___x_2927_);
lean_ctor_set(v_reuseFailAlloc_2933_, 1, v_k_2886_);
lean_ctor_set(v_reuseFailAlloc_2933_, 2, v_v_2887_);
lean_ctor_set(v_reuseFailAlloc_2933_, 3, v_tree_2885_);
lean_ctor_set(v_reuseFailAlloc_2933_, 4, v_l_2903_);
v___x_2929_ = v_reuseFailAlloc_2933_;
goto v_reusejp_2928_;
}
v_reusejp_2928_:
{
lean_object* v___x_2930_; 
v___x_2930_ = lean_nat_add(v___x_2879_, v_size_2905_);
if (lean_obj_tag(v_r_2904_) == 0)
{
lean_object* v_size_2931_; 
v_size_2931_ = lean_ctor_get(v_r_2904_, 0);
lean_inc(v_size_2931_);
v___y_2915_ = v___x_2930_;
v___y_2916_ = v___x_2929_;
v___y_2917_ = v_size_2931_;
goto v___jp_2914_;
}
else
{
lean_object* v___x_2932_; 
v___x_2932_ = lean_unsigned_to_nat(0u);
v___y_2915_ = v___x_2930_;
v___y_2916_ = v___x_2929_;
v___y_2917_ = v___x_2932_;
goto v___jp_2914_;
}
}
}
}
}
else
{
lean_object* v___x_2942_; lean_object* v___x_2943_; lean_object* v___x_2944_; lean_object* v___x_2946_; 
v___x_2942_ = lean_nat_add(v___x_2879_, v_size_2888_);
v___x_2943_ = lean_nat_add(v___x_2942_, v_size_2874_);
lean_dec(v_size_2874_);
v___x_2944_ = lean_nat_add(v___x_2942_, v_size_2900_);
lean_dec(v___x_2942_);
if (v_isShared_2899_ == 0)
{
lean_ctor_set(v___x_2898_, 4, v_l_2877_);
lean_ctor_set(v___x_2898_, 3, v_tree_2885_);
lean_ctor_set(v___x_2898_, 2, v_v_2887_);
lean_ctor_set(v___x_2898_, 1, v_k_2886_);
lean_ctor_set(v___x_2898_, 0, v___x_2944_);
v___x_2946_ = v___x_2898_;
goto v_reusejp_2945_;
}
else
{
lean_object* v_reuseFailAlloc_2950_; 
v_reuseFailAlloc_2950_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2950_, 0, v___x_2944_);
lean_ctor_set(v_reuseFailAlloc_2950_, 1, v_k_2886_);
lean_ctor_set(v_reuseFailAlloc_2950_, 2, v_v_2887_);
lean_ctor_set(v_reuseFailAlloc_2950_, 3, v_tree_2885_);
lean_ctor_set(v_reuseFailAlloc_2950_, 4, v_l_2877_);
v___x_2946_ = v_reuseFailAlloc_2950_;
goto v_reusejp_2945_;
}
v_reusejp_2945_:
{
lean_object* v___x_2948_; 
if (v_isShared_2883_ == 0)
{
lean_ctor_set(v___x_2882_, 4, v_r_2878_);
lean_ctor_set(v___x_2882_, 3, v___x_2946_);
lean_ctor_set(v___x_2882_, 2, v_v_2876_);
lean_ctor_set(v___x_2882_, 1, v_k_2875_);
lean_ctor_set(v___x_2882_, 0, v___x_2943_);
v___x_2948_ = v___x_2882_;
goto v_reusejp_2947_;
}
else
{
lean_object* v_reuseFailAlloc_2949_; 
v_reuseFailAlloc_2949_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2949_, 0, v___x_2943_);
lean_ctor_set(v_reuseFailAlloc_2949_, 1, v_k_2875_);
lean_ctor_set(v_reuseFailAlloc_2949_, 2, v_v_2876_);
lean_ctor_set(v_reuseFailAlloc_2949_, 3, v___x_2946_);
lean_ctor_set(v_reuseFailAlloc_2949_, 4, v_r_2878_);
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
lean_object* v___x_2958_; uint8_t v_isShared_2959_; uint8_t v_isSharedCheck_3010_; 
lean_inc(v_r_2878_);
lean_inc(v_v_2876_);
lean_inc(v_k_2875_);
lean_inc(v_size_2874_);
v_isSharedCheck_3010_ = !lean_is_exclusive(v_r_2690_);
if (v_isSharedCheck_3010_ == 0)
{
lean_object* v_unused_3011_; lean_object* v_unused_3012_; lean_object* v_unused_3013_; lean_object* v_unused_3014_; lean_object* v_unused_3015_; 
v_unused_3011_ = lean_ctor_get(v_r_2690_, 4);
lean_dec(v_unused_3011_);
v_unused_3012_ = lean_ctor_get(v_r_2690_, 3);
lean_dec(v_unused_3012_);
v_unused_3013_ = lean_ctor_get(v_r_2690_, 2);
lean_dec(v_unused_3013_);
v_unused_3014_ = lean_ctor_get(v_r_2690_, 1);
lean_dec(v_unused_3014_);
v_unused_3015_ = lean_ctor_get(v_r_2690_, 0);
lean_dec(v_unused_3015_);
v___x_2958_ = v_r_2690_;
v_isShared_2959_ = v_isSharedCheck_3010_;
goto v_resetjp_2957_;
}
else
{
lean_dec(v_r_2690_);
v___x_2958_ = lean_box(0);
v_isShared_2959_ = v_isSharedCheck_3010_;
goto v_resetjp_2957_;
}
v_resetjp_2957_:
{
if (lean_obj_tag(v_l_2877_) == 0)
{
if (lean_obj_tag(v_r_2878_) == 0)
{
lean_object* v_k_2960_; lean_object* v_v_2961_; lean_object* v_size_2962_; lean_object* v___x_2963_; lean_object* v___x_2964_; lean_object* v___x_2966_; 
lean_inc(v_tree_2885_);
v_k_2960_ = lean_ctor_get(v___x_2884_, 0);
lean_inc(v_k_2960_);
v_v_2961_ = lean_ctor_get(v___x_2884_, 1);
lean_inc(v_v_2961_);
lean_dec_ref(v___x_2884_);
v_size_2962_ = lean_ctor_get(v_l_2877_, 0);
v___x_2963_ = lean_nat_add(v___x_2879_, v_size_2874_);
lean_dec(v_size_2874_);
v___x_2964_ = lean_nat_add(v___x_2879_, v_size_2962_);
if (v_isShared_2959_ == 0)
{
lean_ctor_set(v___x_2958_, 4, v_l_2877_);
lean_ctor_set(v___x_2958_, 3, v_tree_2885_);
lean_ctor_set(v___x_2958_, 2, v_v_2961_);
lean_ctor_set(v___x_2958_, 1, v_k_2960_);
lean_ctor_set(v___x_2958_, 0, v___x_2964_);
v___x_2966_ = v___x_2958_;
goto v_reusejp_2965_;
}
else
{
lean_object* v_reuseFailAlloc_2970_; 
v_reuseFailAlloc_2970_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2970_, 0, v___x_2964_);
lean_ctor_set(v_reuseFailAlloc_2970_, 1, v_k_2960_);
lean_ctor_set(v_reuseFailAlloc_2970_, 2, v_v_2961_);
lean_ctor_set(v_reuseFailAlloc_2970_, 3, v_tree_2885_);
lean_ctor_set(v_reuseFailAlloc_2970_, 4, v_l_2877_);
v___x_2966_ = v_reuseFailAlloc_2970_;
goto v_reusejp_2965_;
}
v_reusejp_2965_:
{
lean_object* v___x_2968_; 
if (v_isShared_2883_ == 0)
{
lean_ctor_set(v___x_2882_, 4, v_r_2878_);
lean_ctor_set(v___x_2882_, 3, v___x_2966_);
lean_ctor_set(v___x_2882_, 2, v_v_2876_);
lean_ctor_set(v___x_2882_, 1, v_k_2875_);
lean_ctor_set(v___x_2882_, 0, v___x_2963_);
v___x_2968_ = v___x_2882_;
goto v_reusejp_2967_;
}
else
{
lean_object* v_reuseFailAlloc_2969_; 
v_reuseFailAlloc_2969_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2969_, 0, v___x_2963_);
lean_ctor_set(v_reuseFailAlloc_2969_, 1, v_k_2875_);
lean_ctor_set(v_reuseFailAlloc_2969_, 2, v_v_2876_);
lean_ctor_set(v_reuseFailAlloc_2969_, 3, v___x_2966_);
lean_ctor_set(v_reuseFailAlloc_2969_, 4, v_r_2878_);
v___x_2968_ = v_reuseFailAlloc_2969_;
goto v_reusejp_2967_;
}
v_reusejp_2967_:
{
return v___x_2968_;
}
}
}
else
{
lean_object* v_k_2971_; lean_object* v_v_2972_; lean_object* v_k_2973_; lean_object* v_v_2974_; lean_object* v___x_2976_; uint8_t v_isShared_2977_; uint8_t v_isSharedCheck_2988_; 
lean_dec(v_size_2874_);
v_k_2971_ = lean_ctor_get(v___x_2884_, 0);
lean_inc(v_k_2971_);
v_v_2972_ = lean_ctor_get(v___x_2884_, 1);
lean_inc(v_v_2972_);
lean_dec_ref(v___x_2884_);
v_k_2973_ = lean_ctor_get(v_l_2877_, 1);
v_v_2974_ = lean_ctor_get(v_l_2877_, 2);
v_isSharedCheck_2988_ = !lean_is_exclusive(v_l_2877_);
if (v_isSharedCheck_2988_ == 0)
{
lean_object* v_unused_2989_; lean_object* v_unused_2990_; lean_object* v_unused_2991_; 
v_unused_2989_ = lean_ctor_get(v_l_2877_, 4);
lean_dec(v_unused_2989_);
v_unused_2990_ = lean_ctor_get(v_l_2877_, 3);
lean_dec(v_unused_2990_);
v_unused_2991_ = lean_ctor_get(v_l_2877_, 0);
lean_dec(v_unused_2991_);
v___x_2976_ = v_l_2877_;
v_isShared_2977_ = v_isSharedCheck_2988_;
goto v_resetjp_2975_;
}
else
{
lean_inc(v_v_2974_);
lean_inc(v_k_2973_);
lean_dec(v_l_2877_);
v___x_2976_ = lean_box(0);
v_isShared_2977_ = v_isSharedCheck_2988_;
goto v_resetjp_2975_;
}
v_resetjp_2975_:
{
lean_object* v___x_2978_; lean_object* v___x_2980_; 
v___x_2978_ = lean_unsigned_to_nat(3u);
if (v_isShared_2977_ == 0)
{
lean_ctor_set(v___x_2976_, 4, v_r_2878_);
lean_ctor_set(v___x_2976_, 3, v_r_2878_);
lean_ctor_set(v___x_2976_, 2, v_v_2972_);
lean_ctor_set(v___x_2976_, 1, v_k_2971_);
lean_ctor_set(v___x_2976_, 0, v___x_2879_);
v___x_2980_ = v___x_2976_;
goto v_reusejp_2979_;
}
else
{
lean_object* v_reuseFailAlloc_2987_; 
v_reuseFailAlloc_2987_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2987_, 0, v___x_2879_);
lean_ctor_set(v_reuseFailAlloc_2987_, 1, v_k_2971_);
lean_ctor_set(v_reuseFailAlloc_2987_, 2, v_v_2972_);
lean_ctor_set(v_reuseFailAlloc_2987_, 3, v_r_2878_);
lean_ctor_set(v_reuseFailAlloc_2987_, 4, v_r_2878_);
v___x_2980_ = v_reuseFailAlloc_2987_;
goto v_reusejp_2979_;
}
v_reusejp_2979_:
{
lean_object* v___x_2982_; 
if (v_isShared_2959_ == 0)
{
lean_ctor_set(v___x_2958_, 3, v_r_2878_);
lean_ctor_set(v___x_2958_, 0, v___x_2879_);
v___x_2982_ = v___x_2958_;
goto v_reusejp_2981_;
}
else
{
lean_object* v_reuseFailAlloc_2986_; 
v_reuseFailAlloc_2986_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2986_, 0, v___x_2879_);
lean_ctor_set(v_reuseFailAlloc_2986_, 1, v_k_2875_);
lean_ctor_set(v_reuseFailAlloc_2986_, 2, v_v_2876_);
lean_ctor_set(v_reuseFailAlloc_2986_, 3, v_r_2878_);
lean_ctor_set(v_reuseFailAlloc_2986_, 4, v_r_2878_);
v___x_2982_ = v_reuseFailAlloc_2986_;
goto v_reusejp_2981_;
}
v_reusejp_2981_:
{
lean_object* v___x_2984_; 
if (v_isShared_2883_ == 0)
{
lean_ctor_set(v___x_2882_, 4, v___x_2982_);
lean_ctor_set(v___x_2882_, 3, v___x_2980_);
lean_ctor_set(v___x_2882_, 2, v_v_2974_);
lean_ctor_set(v___x_2882_, 1, v_k_2973_);
lean_ctor_set(v___x_2882_, 0, v___x_2978_);
v___x_2984_ = v___x_2882_;
goto v_reusejp_2983_;
}
else
{
lean_object* v_reuseFailAlloc_2985_; 
v_reuseFailAlloc_2985_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2985_, 0, v___x_2978_);
lean_ctor_set(v_reuseFailAlloc_2985_, 1, v_k_2973_);
lean_ctor_set(v_reuseFailAlloc_2985_, 2, v_v_2974_);
lean_ctor_set(v_reuseFailAlloc_2985_, 3, v___x_2980_);
lean_ctor_set(v_reuseFailAlloc_2985_, 4, v___x_2982_);
v___x_2984_ = v_reuseFailAlloc_2985_;
goto v_reusejp_2983_;
}
v_reusejp_2983_:
{
return v___x_2984_;
}
}
}
}
}
}
else
{
if (lean_obj_tag(v_r_2878_) == 0)
{
lean_object* v_k_2992_; lean_object* v_v_2993_; lean_object* v___x_2994_; lean_object* v___x_2996_; 
lean_dec(v_size_2874_);
v_k_2992_ = lean_ctor_get(v___x_2884_, 0);
lean_inc(v_k_2992_);
v_v_2993_ = lean_ctor_get(v___x_2884_, 1);
lean_inc(v_v_2993_);
lean_dec_ref(v___x_2884_);
v___x_2994_ = lean_unsigned_to_nat(3u);
if (v_isShared_2959_ == 0)
{
lean_ctor_set(v___x_2958_, 4, v_l_2877_);
lean_ctor_set(v___x_2958_, 2, v_v_2993_);
lean_ctor_set(v___x_2958_, 1, v_k_2992_);
lean_ctor_set(v___x_2958_, 0, v___x_2879_);
v___x_2996_ = v___x_2958_;
goto v_reusejp_2995_;
}
else
{
lean_object* v_reuseFailAlloc_3000_; 
v_reuseFailAlloc_3000_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3000_, 0, v___x_2879_);
lean_ctor_set(v_reuseFailAlloc_3000_, 1, v_k_2992_);
lean_ctor_set(v_reuseFailAlloc_3000_, 2, v_v_2993_);
lean_ctor_set(v_reuseFailAlloc_3000_, 3, v_l_2877_);
lean_ctor_set(v_reuseFailAlloc_3000_, 4, v_l_2877_);
v___x_2996_ = v_reuseFailAlloc_3000_;
goto v_reusejp_2995_;
}
v_reusejp_2995_:
{
lean_object* v___x_2998_; 
if (v_isShared_2883_ == 0)
{
lean_ctor_set(v___x_2882_, 4, v_r_2878_);
lean_ctor_set(v___x_2882_, 3, v___x_2996_);
lean_ctor_set(v___x_2882_, 2, v_v_2876_);
lean_ctor_set(v___x_2882_, 1, v_k_2875_);
lean_ctor_set(v___x_2882_, 0, v___x_2994_);
v___x_2998_ = v___x_2882_;
goto v_reusejp_2997_;
}
else
{
lean_object* v_reuseFailAlloc_2999_; 
v_reuseFailAlloc_2999_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2999_, 0, v___x_2994_);
lean_ctor_set(v_reuseFailAlloc_2999_, 1, v_k_2875_);
lean_ctor_set(v_reuseFailAlloc_2999_, 2, v_v_2876_);
lean_ctor_set(v_reuseFailAlloc_2999_, 3, v___x_2996_);
lean_ctor_set(v_reuseFailAlloc_2999_, 4, v_r_2878_);
v___x_2998_ = v_reuseFailAlloc_2999_;
goto v_reusejp_2997_;
}
v_reusejp_2997_:
{
return v___x_2998_;
}
}
}
else
{
lean_object* v_k_3001_; lean_object* v_v_3002_; lean_object* v___x_3004_; 
v_k_3001_ = lean_ctor_get(v___x_2884_, 0);
lean_inc(v_k_3001_);
v_v_3002_ = lean_ctor_get(v___x_2884_, 1);
lean_inc(v_v_3002_);
lean_dec_ref(v___x_2884_);
if (v_isShared_2959_ == 0)
{
lean_ctor_set(v___x_2958_, 3, v_r_2878_);
v___x_3004_ = v___x_2958_;
goto v_reusejp_3003_;
}
else
{
lean_object* v_reuseFailAlloc_3009_; 
v_reuseFailAlloc_3009_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3009_, 0, v_size_2874_);
lean_ctor_set(v_reuseFailAlloc_3009_, 1, v_k_2875_);
lean_ctor_set(v_reuseFailAlloc_3009_, 2, v_v_2876_);
lean_ctor_set(v_reuseFailAlloc_3009_, 3, v_r_2878_);
lean_ctor_set(v_reuseFailAlloc_3009_, 4, v_r_2878_);
v___x_3004_ = v_reuseFailAlloc_3009_;
goto v_reusejp_3003_;
}
v_reusejp_3003_:
{
lean_object* v___x_3005_; lean_object* v___x_3007_; 
v___x_3005_ = lean_unsigned_to_nat(2u);
if (v_isShared_2883_ == 0)
{
lean_ctor_set(v___x_2882_, 4, v___x_3004_);
lean_ctor_set(v___x_2882_, 3, v_r_2878_);
lean_ctor_set(v___x_2882_, 2, v_v_3002_);
lean_ctor_set(v___x_2882_, 1, v_k_3001_);
lean_ctor_set(v___x_2882_, 0, v___x_3005_);
v___x_3007_ = v___x_2882_;
goto v_reusejp_3006_;
}
else
{
lean_object* v_reuseFailAlloc_3008_; 
v_reuseFailAlloc_3008_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3008_, 0, v___x_3005_);
lean_ctor_set(v_reuseFailAlloc_3008_, 1, v_k_3001_);
lean_ctor_set(v_reuseFailAlloc_3008_, 2, v_v_3002_);
lean_ctor_set(v_reuseFailAlloc_3008_, 3, v_r_2878_);
lean_ctor_set(v_reuseFailAlloc_3008_, 4, v___x_3004_);
v___x_3007_ = v_reuseFailAlloc_3008_;
goto v_reusejp_3006_;
}
v_reusejp_3006_:
{
return v___x_3007_;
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
lean_object* v___x_3023_; uint8_t v_isShared_3024_; uint8_t v_isSharedCheck_3174_; 
lean_inc(v_r_2878_);
lean_inc(v_v_2876_);
lean_inc(v_k_2875_);
v_isSharedCheck_3174_ = !lean_is_exclusive(v_r_2690_);
if (v_isSharedCheck_3174_ == 0)
{
lean_object* v_unused_3175_; lean_object* v_unused_3176_; lean_object* v_unused_3177_; lean_object* v_unused_3178_; lean_object* v_unused_3179_; 
v_unused_3175_ = lean_ctor_get(v_r_2690_, 4);
lean_dec(v_unused_3175_);
v_unused_3176_ = lean_ctor_get(v_r_2690_, 3);
lean_dec(v_unused_3176_);
v_unused_3177_ = lean_ctor_get(v_r_2690_, 2);
lean_dec(v_unused_3177_);
v_unused_3178_ = lean_ctor_get(v_r_2690_, 1);
lean_dec(v_unused_3178_);
v_unused_3179_ = lean_ctor_get(v_r_2690_, 0);
lean_dec(v_unused_3179_);
v___x_3023_ = v_r_2690_;
v_isShared_3024_ = v_isSharedCheck_3174_;
goto v_resetjp_3022_;
}
else
{
lean_dec(v_r_2690_);
v___x_3023_ = lean_box(0);
v_isShared_3024_ = v_isSharedCheck_3174_;
goto v_resetjp_3022_;
}
v_resetjp_3022_:
{
lean_object* v___x_3025_; lean_object* v_tree_3026_; 
v___x_3025_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_2875_, v_v_2876_, v_l_2877_, v_r_2878_);
v_tree_3026_ = lean_ctor_get(v___x_3025_, 2);
lean_inc(v_tree_3026_);
if (lean_obj_tag(v_tree_3026_) == 0)
{
lean_object* v_k_3027_; lean_object* v_v_3028_; lean_object* v_size_3029_; lean_object* v___x_3030_; lean_object* v___x_3031_; uint8_t v___x_3032_; 
v_k_3027_ = lean_ctor_get(v___x_3025_, 0);
lean_inc(v_k_3027_);
v_v_3028_ = lean_ctor_get(v___x_3025_, 1);
lean_inc(v_v_3028_);
lean_dec_ref(v___x_3025_);
v_size_3029_ = lean_ctor_get(v_tree_3026_, 0);
v___x_3030_ = lean_unsigned_to_nat(3u);
v___x_3031_ = lean_nat_mul(v___x_3030_, v_size_3029_);
v___x_3032_ = lean_nat_dec_lt(v___x_3031_, v_size_2869_);
lean_dec(v___x_3031_);
if (v___x_3032_ == 0)
{
lean_object* v___x_3033_; lean_object* v___x_3034_; lean_object* v___x_3036_; 
lean_dec(v_r_2873_);
v___x_3033_ = lean_nat_add(v___x_2879_, v_size_2869_);
v___x_3034_ = lean_nat_add(v___x_3033_, v_size_3029_);
lean_dec(v___x_3033_);
if (v_isShared_3024_ == 0)
{
lean_ctor_set(v___x_3023_, 4, v_tree_3026_);
lean_ctor_set(v___x_3023_, 3, v_l_2689_);
lean_ctor_set(v___x_3023_, 2, v_v_3028_);
lean_ctor_set(v___x_3023_, 1, v_k_3027_);
lean_ctor_set(v___x_3023_, 0, v___x_3034_);
v___x_3036_ = v___x_3023_;
goto v_reusejp_3035_;
}
else
{
lean_object* v_reuseFailAlloc_3037_; 
v_reuseFailAlloc_3037_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3037_, 0, v___x_3034_);
lean_ctor_set(v_reuseFailAlloc_3037_, 1, v_k_3027_);
lean_ctor_set(v_reuseFailAlloc_3037_, 2, v_v_3028_);
lean_ctor_set(v_reuseFailAlloc_3037_, 3, v_l_2689_);
lean_ctor_set(v_reuseFailAlloc_3037_, 4, v_tree_3026_);
v___x_3036_ = v_reuseFailAlloc_3037_;
goto v_reusejp_3035_;
}
v_reusejp_3035_:
{
return v___x_3036_;
}
}
else
{
lean_object* v___x_3039_; uint8_t v_isShared_3040_; uint8_t v_isSharedCheck_3103_; 
lean_inc(v_l_2872_);
lean_inc(v_v_2871_);
lean_inc(v_k_2870_);
lean_inc(v_size_2869_);
v_isSharedCheck_3103_ = !lean_is_exclusive(v_l_2689_);
if (v_isSharedCheck_3103_ == 0)
{
lean_object* v_unused_3104_; lean_object* v_unused_3105_; lean_object* v_unused_3106_; lean_object* v_unused_3107_; lean_object* v_unused_3108_; 
v_unused_3104_ = lean_ctor_get(v_l_2689_, 4);
lean_dec(v_unused_3104_);
v_unused_3105_ = lean_ctor_get(v_l_2689_, 3);
lean_dec(v_unused_3105_);
v_unused_3106_ = lean_ctor_get(v_l_2689_, 2);
lean_dec(v_unused_3106_);
v_unused_3107_ = lean_ctor_get(v_l_2689_, 1);
lean_dec(v_unused_3107_);
v_unused_3108_ = lean_ctor_get(v_l_2689_, 0);
lean_dec(v_unused_3108_);
v___x_3039_ = v_l_2689_;
v_isShared_3040_ = v_isSharedCheck_3103_;
goto v_resetjp_3038_;
}
else
{
lean_dec(v_l_2689_);
v___x_3039_ = lean_box(0);
v_isShared_3040_ = v_isSharedCheck_3103_;
goto v_resetjp_3038_;
}
v_resetjp_3038_:
{
lean_object* v_size_3041_; lean_object* v_size_3042_; lean_object* v_k_3043_; lean_object* v_v_3044_; lean_object* v_l_3045_; lean_object* v_r_3046_; lean_object* v___x_3047_; lean_object* v___x_3048_; uint8_t v___x_3049_; 
v_size_3041_ = lean_ctor_get(v_l_2872_, 0);
v_size_3042_ = lean_ctor_get(v_r_2873_, 0);
v_k_3043_ = lean_ctor_get(v_r_2873_, 1);
v_v_3044_ = lean_ctor_get(v_r_2873_, 2);
v_l_3045_ = lean_ctor_get(v_r_2873_, 3);
v_r_3046_ = lean_ctor_get(v_r_2873_, 4);
v___x_3047_ = lean_unsigned_to_nat(2u);
v___x_3048_ = lean_nat_mul(v___x_3047_, v_size_3041_);
v___x_3049_ = lean_nat_dec_lt(v_size_3042_, v___x_3048_);
lean_dec(v___x_3048_);
if (v___x_3049_ == 0)
{
lean_object* v___x_3051_; uint8_t v_isShared_3052_; uint8_t v_isSharedCheck_3087_; 
lean_inc(v_r_3046_);
lean_inc(v_l_3045_);
lean_inc(v_v_3044_);
lean_inc(v_k_3043_);
lean_del_object(v___x_3039_);
v_isSharedCheck_3087_ = !lean_is_exclusive(v_r_2873_);
if (v_isSharedCheck_3087_ == 0)
{
lean_object* v_unused_3088_; lean_object* v_unused_3089_; lean_object* v_unused_3090_; lean_object* v_unused_3091_; lean_object* v_unused_3092_; 
v_unused_3088_ = lean_ctor_get(v_r_2873_, 4);
lean_dec(v_unused_3088_);
v_unused_3089_ = lean_ctor_get(v_r_2873_, 3);
lean_dec(v_unused_3089_);
v_unused_3090_ = lean_ctor_get(v_r_2873_, 2);
lean_dec(v_unused_3090_);
v_unused_3091_ = lean_ctor_get(v_r_2873_, 1);
lean_dec(v_unused_3091_);
v_unused_3092_ = lean_ctor_get(v_r_2873_, 0);
lean_dec(v_unused_3092_);
v___x_3051_ = v_r_2873_;
v_isShared_3052_ = v_isSharedCheck_3087_;
goto v_resetjp_3050_;
}
else
{
lean_dec(v_r_2873_);
v___x_3051_ = lean_box(0);
v_isShared_3052_ = v_isSharedCheck_3087_;
goto v_resetjp_3050_;
}
v_resetjp_3050_:
{
lean_object* v___x_3053_; lean_object* v___x_3054_; lean_object* v___y_3056_; lean_object* v___y_3057_; lean_object* v___y_3058_; lean_object* v___x_3075_; lean_object* v___y_3077_; 
v___x_3053_ = lean_nat_add(v___x_2879_, v_size_2869_);
lean_dec(v_size_2869_);
v___x_3054_ = lean_nat_add(v___x_3053_, v_size_3029_);
lean_dec(v___x_3053_);
v___x_3075_ = lean_nat_add(v___x_2879_, v_size_3041_);
if (lean_obj_tag(v_l_3045_) == 0)
{
lean_object* v_size_3085_; 
v_size_3085_ = lean_ctor_get(v_l_3045_, 0);
lean_inc(v_size_3085_);
v___y_3077_ = v_size_3085_;
goto v___jp_3076_;
}
else
{
lean_object* v___x_3086_; 
v___x_3086_ = lean_unsigned_to_nat(0u);
v___y_3077_ = v___x_3086_;
goto v___jp_3076_;
}
v___jp_3055_:
{
lean_object* v___x_3059_; lean_object* v___x_3061_; 
v___x_3059_ = lean_nat_add(v___y_3056_, v___y_3058_);
lean_dec(v___y_3058_);
lean_dec(v___y_3056_);
lean_inc_ref(v_tree_3026_);
if (v_isShared_3052_ == 0)
{
lean_ctor_set(v___x_3051_, 4, v_tree_3026_);
lean_ctor_set(v___x_3051_, 3, v_r_3046_);
lean_ctor_set(v___x_3051_, 2, v_v_3028_);
lean_ctor_set(v___x_3051_, 1, v_k_3027_);
lean_ctor_set(v___x_3051_, 0, v___x_3059_);
v___x_3061_ = v___x_3051_;
goto v_reusejp_3060_;
}
else
{
lean_object* v_reuseFailAlloc_3074_; 
v_reuseFailAlloc_3074_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3074_, 0, v___x_3059_);
lean_ctor_set(v_reuseFailAlloc_3074_, 1, v_k_3027_);
lean_ctor_set(v_reuseFailAlloc_3074_, 2, v_v_3028_);
lean_ctor_set(v_reuseFailAlloc_3074_, 3, v_r_3046_);
lean_ctor_set(v_reuseFailAlloc_3074_, 4, v_tree_3026_);
v___x_3061_ = v_reuseFailAlloc_3074_;
goto v_reusejp_3060_;
}
v_reusejp_3060_:
{
lean_object* v___x_3063_; uint8_t v_isShared_3064_; uint8_t v_isSharedCheck_3068_; 
v_isSharedCheck_3068_ = !lean_is_exclusive(v_tree_3026_);
if (v_isSharedCheck_3068_ == 0)
{
lean_object* v_unused_3069_; lean_object* v_unused_3070_; lean_object* v_unused_3071_; lean_object* v_unused_3072_; lean_object* v_unused_3073_; 
v_unused_3069_ = lean_ctor_get(v_tree_3026_, 4);
lean_dec(v_unused_3069_);
v_unused_3070_ = lean_ctor_get(v_tree_3026_, 3);
lean_dec(v_unused_3070_);
v_unused_3071_ = lean_ctor_get(v_tree_3026_, 2);
lean_dec(v_unused_3071_);
v_unused_3072_ = lean_ctor_get(v_tree_3026_, 1);
lean_dec(v_unused_3072_);
v_unused_3073_ = lean_ctor_get(v_tree_3026_, 0);
lean_dec(v_unused_3073_);
v___x_3063_ = v_tree_3026_;
v_isShared_3064_ = v_isSharedCheck_3068_;
goto v_resetjp_3062_;
}
else
{
lean_dec(v_tree_3026_);
v___x_3063_ = lean_box(0);
v_isShared_3064_ = v_isSharedCheck_3068_;
goto v_resetjp_3062_;
}
v_resetjp_3062_:
{
lean_object* v___x_3066_; 
if (v_isShared_3064_ == 0)
{
lean_ctor_set(v___x_3063_, 4, v___x_3061_);
lean_ctor_set(v___x_3063_, 3, v___y_3057_);
lean_ctor_set(v___x_3063_, 2, v_v_3044_);
lean_ctor_set(v___x_3063_, 1, v_k_3043_);
lean_ctor_set(v___x_3063_, 0, v___x_3054_);
v___x_3066_ = v___x_3063_;
goto v_reusejp_3065_;
}
else
{
lean_object* v_reuseFailAlloc_3067_; 
v_reuseFailAlloc_3067_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3067_, 0, v___x_3054_);
lean_ctor_set(v_reuseFailAlloc_3067_, 1, v_k_3043_);
lean_ctor_set(v_reuseFailAlloc_3067_, 2, v_v_3044_);
lean_ctor_set(v_reuseFailAlloc_3067_, 3, v___y_3057_);
lean_ctor_set(v_reuseFailAlloc_3067_, 4, v___x_3061_);
v___x_3066_ = v_reuseFailAlloc_3067_;
goto v_reusejp_3065_;
}
v_reusejp_3065_:
{
return v___x_3066_;
}
}
}
}
v___jp_3076_:
{
lean_object* v___x_3078_; lean_object* v___x_3080_; 
v___x_3078_ = lean_nat_add(v___x_3075_, v___y_3077_);
lean_dec(v___y_3077_);
lean_dec(v___x_3075_);
if (v_isShared_3024_ == 0)
{
lean_ctor_set(v___x_3023_, 4, v_l_3045_);
lean_ctor_set(v___x_3023_, 3, v_l_2872_);
lean_ctor_set(v___x_3023_, 2, v_v_2871_);
lean_ctor_set(v___x_3023_, 1, v_k_2870_);
lean_ctor_set(v___x_3023_, 0, v___x_3078_);
v___x_3080_ = v___x_3023_;
goto v_reusejp_3079_;
}
else
{
lean_object* v_reuseFailAlloc_3084_; 
v_reuseFailAlloc_3084_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3084_, 0, v___x_3078_);
lean_ctor_set(v_reuseFailAlloc_3084_, 1, v_k_2870_);
lean_ctor_set(v_reuseFailAlloc_3084_, 2, v_v_2871_);
lean_ctor_set(v_reuseFailAlloc_3084_, 3, v_l_2872_);
lean_ctor_set(v_reuseFailAlloc_3084_, 4, v_l_3045_);
v___x_3080_ = v_reuseFailAlloc_3084_;
goto v_reusejp_3079_;
}
v_reusejp_3079_:
{
lean_object* v___x_3081_; 
v___x_3081_ = lean_nat_add(v___x_2879_, v_size_3029_);
if (lean_obj_tag(v_r_3046_) == 0)
{
lean_object* v_size_3082_; 
v_size_3082_ = lean_ctor_get(v_r_3046_, 0);
lean_inc(v_size_3082_);
v___y_3056_ = v___x_3081_;
v___y_3057_ = v___x_3080_;
v___y_3058_ = v_size_3082_;
goto v___jp_3055_;
}
else
{
lean_object* v___x_3083_; 
v___x_3083_ = lean_unsigned_to_nat(0u);
v___y_3056_ = v___x_3081_;
v___y_3057_ = v___x_3080_;
v___y_3058_ = v___x_3083_;
goto v___jp_3055_;
}
}
}
}
}
else
{
lean_object* v___x_3093_; lean_object* v___x_3094_; lean_object* v___x_3095_; lean_object* v___x_3096_; lean_object* v___x_3098_; 
v___x_3093_ = lean_nat_add(v___x_2879_, v_size_2869_);
lean_dec(v_size_2869_);
v___x_3094_ = lean_nat_add(v___x_3093_, v_size_3029_);
lean_dec(v___x_3093_);
v___x_3095_ = lean_nat_add(v___x_2879_, v_size_3029_);
v___x_3096_ = lean_nat_add(v___x_3095_, v_size_3042_);
lean_dec(v___x_3095_);
if (v_isShared_3024_ == 0)
{
lean_ctor_set(v___x_3023_, 4, v_tree_3026_);
lean_ctor_set(v___x_3023_, 3, v_r_2873_);
lean_ctor_set(v___x_3023_, 2, v_v_3028_);
lean_ctor_set(v___x_3023_, 1, v_k_3027_);
lean_ctor_set(v___x_3023_, 0, v___x_3096_);
v___x_3098_ = v___x_3023_;
goto v_reusejp_3097_;
}
else
{
lean_object* v_reuseFailAlloc_3102_; 
v_reuseFailAlloc_3102_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3102_, 0, v___x_3096_);
lean_ctor_set(v_reuseFailAlloc_3102_, 1, v_k_3027_);
lean_ctor_set(v_reuseFailAlloc_3102_, 2, v_v_3028_);
lean_ctor_set(v_reuseFailAlloc_3102_, 3, v_r_2873_);
lean_ctor_set(v_reuseFailAlloc_3102_, 4, v_tree_3026_);
v___x_3098_ = v_reuseFailAlloc_3102_;
goto v_reusejp_3097_;
}
v_reusejp_3097_:
{
lean_object* v___x_3100_; 
if (v_isShared_3040_ == 0)
{
lean_ctor_set(v___x_3039_, 4, v___x_3098_);
lean_ctor_set(v___x_3039_, 0, v___x_3094_);
v___x_3100_ = v___x_3039_;
goto v_reusejp_3099_;
}
else
{
lean_object* v_reuseFailAlloc_3101_; 
v_reuseFailAlloc_3101_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3101_, 0, v___x_3094_);
lean_ctor_set(v_reuseFailAlloc_3101_, 1, v_k_2870_);
lean_ctor_set(v_reuseFailAlloc_3101_, 2, v_v_2871_);
lean_ctor_set(v_reuseFailAlloc_3101_, 3, v_l_2872_);
lean_ctor_set(v_reuseFailAlloc_3101_, 4, v___x_3098_);
v___x_3100_ = v_reuseFailAlloc_3101_;
goto v_reusejp_3099_;
}
v_reusejp_3099_:
{
return v___x_3100_;
}
}
}
}
}
}
else
{
if (lean_obj_tag(v_l_2872_) == 0)
{
lean_object* v___x_3110_; uint8_t v_isShared_3111_; uint8_t v_isSharedCheck_3132_; 
lean_inc_ref(v_l_2872_);
lean_inc(v_v_2871_);
lean_inc(v_k_2870_);
lean_inc(v_size_2869_);
v_isSharedCheck_3132_ = !lean_is_exclusive(v_l_2689_);
if (v_isSharedCheck_3132_ == 0)
{
lean_object* v_unused_3133_; lean_object* v_unused_3134_; lean_object* v_unused_3135_; lean_object* v_unused_3136_; lean_object* v_unused_3137_; 
v_unused_3133_ = lean_ctor_get(v_l_2689_, 4);
lean_dec(v_unused_3133_);
v_unused_3134_ = lean_ctor_get(v_l_2689_, 3);
lean_dec(v_unused_3134_);
v_unused_3135_ = lean_ctor_get(v_l_2689_, 2);
lean_dec(v_unused_3135_);
v_unused_3136_ = lean_ctor_get(v_l_2689_, 1);
lean_dec(v_unused_3136_);
v_unused_3137_ = lean_ctor_get(v_l_2689_, 0);
lean_dec(v_unused_3137_);
v___x_3110_ = v_l_2689_;
v_isShared_3111_ = v_isSharedCheck_3132_;
goto v_resetjp_3109_;
}
else
{
lean_dec(v_l_2689_);
v___x_3110_ = lean_box(0);
v_isShared_3111_ = v_isSharedCheck_3132_;
goto v_resetjp_3109_;
}
v_resetjp_3109_:
{
if (lean_obj_tag(v_r_2873_) == 0)
{
lean_object* v_k_3112_; lean_object* v_v_3113_; lean_object* v_size_3114_; lean_object* v___x_3115_; lean_object* v___x_3116_; lean_object* v___x_3118_; 
v_k_3112_ = lean_ctor_get(v___x_3025_, 0);
lean_inc(v_k_3112_);
v_v_3113_ = lean_ctor_get(v___x_3025_, 1);
lean_inc(v_v_3113_);
lean_dec_ref(v___x_3025_);
v_size_3114_ = lean_ctor_get(v_r_2873_, 0);
v___x_3115_ = lean_nat_add(v___x_2879_, v_size_2869_);
lean_dec(v_size_2869_);
v___x_3116_ = lean_nat_add(v___x_2879_, v_size_3114_);
if (v_isShared_3024_ == 0)
{
lean_ctor_set(v___x_3023_, 4, v_tree_3026_);
lean_ctor_set(v___x_3023_, 3, v_r_2873_);
lean_ctor_set(v___x_3023_, 2, v_v_3113_);
lean_ctor_set(v___x_3023_, 1, v_k_3112_);
lean_ctor_set(v___x_3023_, 0, v___x_3116_);
v___x_3118_ = v___x_3023_;
goto v_reusejp_3117_;
}
else
{
lean_object* v_reuseFailAlloc_3122_; 
v_reuseFailAlloc_3122_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3122_, 0, v___x_3116_);
lean_ctor_set(v_reuseFailAlloc_3122_, 1, v_k_3112_);
lean_ctor_set(v_reuseFailAlloc_3122_, 2, v_v_3113_);
lean_ctor_set(v_reuseFailAlloc_3122_, 3, v_r_2873_);
lean_ctor_set(v_reuseFailAlloc_3122_, 4, v_tree_3026_);
v___x_3118_ = v_reuseFailAlloc_3122_;
goto v_reusejp_3117_;
}
v_reusejp_3117_:
{
lean_object* v___x_3120_; 
if (v_isShared_3111_ == 0)
{
lean_ctor_set(v___x_3110_, 4, v___x_3118_);
lean_ctor_set(v___x_3110_, 0, v___x_3115_);
v___x_3120_ = v___x_3110_;
goto v_reusejp_3119_;
}
else
{
lean_object* v_reuseFailAlloc_3121_; 
v_reuseFailAlloc_3121_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3121_, 0, v___x_3115_);
lean_ctor_set(v_reuseFailAlloc_3121_, 1, v_k_2870_);
lean_ctor_set(v_reuseFailAlloc_3121_, 2, v_v_2871_);
lean_ctor_set(v_reuseFailAlloc_3121_, 3, v_l_2872_);
lean_ctor_set(v_reuseFailAlloc_3121_, 4, v___x_3118_);
v___x_3120_ = v_reuseFailAlloc_3121_;
goto v_reusejp_3119_;
}
v_reusejp_3119_:
{
return v___x_3120_;
}
}
}
else
{
lean_object* v_k_3123_; lean_object* v_v_3124_; lean_object* v___x_3125_; lean_object* v___x_3127_; 
lean_dec(v_size_2869_);
v_k_3123_ = lean_ctor_get(v___x_3025_, 0);
lean_inc(v_k_3123_);
v_v_3124_ = lean_ctor_get(v___x_3025_, 1);
lean_inc(v_v_3124_);
lean_dec_ref(v___x_3025_);
v___x_3125_ = lean_unsigned_to_nat(3u);
if (v_isShared_3024_ == 0)
{
lean_ctor_set(v___x_3023_, 4, v_r_2873_);
lean_ctor_set(v___x_3023_, 3, v_r_2873_);
lean_ctor_set(v___x_3023_, 2, v_v_3124_);
lean_ctor_set(v___x_3023_, 1, v_k_3123_);
lean_ctor_set(v___x_3023_, 0, v___x_2879_);
v___x_3127_ = v___x_3023_;
goto v_reusejp_3126_;
}
else
{
lean_object* v_reuseFailAlloc_3131_; 
v_reuseFailAlloc_3131_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3131_, 0, v___x_2879_);
lean_ctor_set(v_reuseFailAlloc_3131_, 1, v_k_3123_);
lean_ctor_set(v_reuseFailAlloc_3131_, 2, v_v_3124_);
lean_ctor_set(v_reuseFailAlloc_3131_, 3, v_r_2873_);
lean_ctor_set(v_reuseFailAlloc_3131_, 4, v_r_2873_);
v___x_3127_ = v_reuseFailAlloc_3131_;
goto v_reusejp_3126_;
}
v_reusejp_3126_:
{
lean_object* v___x_3129_; 
if (v_isShared_3111_ == 0)
{
lean_ctor_set(v___x_3110_, 4, v___x_3127_);
lean_ctor_set(v___x_3110_, 0, v___x_3125_);
v___x_3129_ = v___x_3110_;
goto v_reusejp_3128_;
}
else
{
lean_object* v_reuseFailAlloc_3130_; 
v_reuseFailAlloc_3130_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3130_, 0, v___x_3125_);
lean_ctor_set(v_reuseFailAlloc_3130_, 1, v_k_2870_);
lean_ctor_set(v_reuseFailAlloc_3130_, 2, v_v_2871_);
lean_ctor_set(v_reuseFailAlloc_3130_, 3, v_l_2872_);
lean_ctor_set(v_reuseFailAlloc_3130_, 4, v___x_3127_);
v___x_3129_ = v_reuseFailAlloc_3130_;
goto v_reusejp_3128_;
}
v_reusejp_3128_:
{
return v___x_3129_;
}
}
}
}
}
else
{
if (lean_obj_tag(v_r_2873_) == 0)
{
lean_object* v___x_3139_; uint8_t v_isShared_3140_; uint8_t v_isSharedCheck_3162_; 
lean_inc(v_l_2872_);
lean_inc(v_v_2871_);
lean_inc(v_k_2870_);
v_isSharedCheck_3162_ = !lean_is_exclusive(v_l_2689_);
if (v_isSharedCheck_3162_ == 0)
{
lean_object* v_unused_3163_; lean_object* v_unused_3164_; lean_object* v_unused_3165_; lean_object* v_unused_3166_; lean_object* v_unused_3167_; 
v_unused_3163_ = lean_ctor_get(v_l_2689_, 4);
lean_dec(v_unused_3163_);
v_unused_3164_ = lean_ctor_get(v_l_2689_, 3);
lean_dec(v_unused_3164_);
v_unused_3165_ = lean_ctor_get(v_l_2689_, 2);
lean_dec(v_unused_3165_);
v_unused_3166_ = lean_ctor_get(v_l_2689_, 1);
lean_dec(v_unused_3166_);
v_unused_3167_ = lean_ctor_get(v_l_2689_, 0);
lean_dec(v_unused_3167_);
v___x_3139_ = v_l_2689_;
v_isShared_3140_ = v_isSharedCheck_3162_;
goto v_resetjp_3138_;
}
else
{
lean_dec(v_l_2689_);
v___x_3139_ = lean_box(0);
v_isShared_3140_ = v_isSharedCheck_3162_;
goto v_resetjp_3138_;
}
v_resetjp_3138_:
{
lean_object* v_k_3141_; lean_object* v_v_3142_; lean_object* v_k_3143_; lean_object* v_v_3144_; lean_object* v___x_3146_; uint8_t v_isShared_3147_; uint8_t v_isSharedCheck_3158_; 
v_k_3141_ = lean_ctor_get(v___x_3025_, 0);
lean_inc(v_k_3141_);
v_v_3142_ = lean_ctor_get(v___x_3025_, 1);
lean_inc(v_v_3142_);
lean_dec_ref(v___x_3025_);
v_k_3143_ = lean_ctor_get(v_r_2873_, 1);
v_v_3144_ = lean_ctor_get(v_r_2873_, 2);
v_isSharedCheck_3158_ = !lean_is_exclusive(v_r_2873_);
if (v_isSharedCheck_3158_ == 0)
{
lean_object* v_unused_3159_; lean_object* v_unused_3160_; lean_object* v_unused_3161_; 
v_unused_3159_ = lean_ctor_get(v_r_2873_, 4);
lean_dec(v_unused_3159_);
v_unused_3160_ = lean_ctor_get(v_r_2873_, 3);
lean_dec(v_unused_3160_);
v_unused_3161_ = lean_ctor_get(v_r_2873_, 0);
lean_dec(v_unused_3161_);
v___x_3146_ = v_r_2873_;
v_isShared_3147_ = v_isSharedCheck_3158_;
goto v_resetjp_3145_;
}
else
{
lean_inc(v_v_3144_);
lean_inc(v_k_3143_);
lean_dec(v_r_2873_);
v___x_3146_ = lean_box(0);
v_isShared_3147_ = v_isSharedCheck_3158_;
goto v_resetjp_3145_;
}
v_resetjp_3145_:
{
lean_object* v___x_3148_; lean_object* v___x_3150_; 
v___x_3148_ = lean_unsigned_to_nat(3u);
if (v_isShared_3147_ == 0)
{
lean_ctor_set(v___x_3146_, 4, v_l_2872_);
lean_ctor_set(v___x_3146_, 3, v_l_2872_);
lean_ctor_set(v___x_3146_, 2, v_v_2871_);
lean_ctor_set(v___x_3146_, 1, v_k_2870_);
lean_ctor_set(v___x_3146_, 0, v___x_2879_);
v___x_3150_ = v___x_3146_;
goto v_reusejp_3149_;
}
else
{
lean_object* v_reuseFailAlloc_3157_; 
v_reuseFailAlloc_3157_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3157_, 0, v___x_2879_);
lean_ctor_set(v_reuseFailAlloc_3157_, 1, v_k_2870_);
lean_ctor_set(v_reuseFailAlloc_3157_, 2, v_v_2871_);
lean_ctor_set(v_reuseFailAlloc_3157_, 3, v_l_2872_);
lean_ctor_set(v_reuseFailAlloc_3157_, 4, v_l_2872_);
v___x_3150_ = v_reuseFailAlloc_3157_;
goto v_reusejp_3149_;
}
v_reusejp_3149_:
{
lean_object* v___x_3152_; 
if (v_isShared_3024_ == 0)
{
lean_ctor_set(v___x_3023_, 4, v_l_2872_);
lean_ctor_set(v___x_3023_, 3, v_l_2872_);
lean_ctor_set(v___x_3023_, 2, v_v_3142_);
lean_ctor_set(v___x_3023_, 1, v_k_3141_);
lean_ctor_set(v___x_3023_, 0, v___x_2879_);
v___x_3152_ = v___x_3023_;
goto v_reusejp_3151_;
}
else
{
lean_object* v_reuseFailAlloc_3156_; 
v_reuseFailAlloc_3156_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3156_, 0, v___x_2879_);
lean_ctor_set(v_reuseFailAlloc_3156_, 1, v_k_3141_);
lean_ctor_set(v_reuseFailAlloc_3156_, 2, v_v_3142_);
lean_ctor_set(v_reuseFailAlloc_3156_, 3, v_l_2872_);
lean_ctor_set(v_reuseFailAlloc_3156_, 4, v_l_2872_);
v___x_3152_ = v_reuseFailAlloc_3156_;
goto v_reusejp_3151_;
}
v_reusejp_3151_:
{
lean_object* v___x_3154_; 
if (v_isShared_3140_ == 0)
{
lean_ctor_set(v___x_3139_, 4, v___x_3152_);
lean_ctor_set(v___x_3139_, 3, v___x_3150_);
lean_ctor_set(v___x_3139_, 2, v_v_3144_);
lean_ctor_set(v___x_3139_, 1, v_k_3143_);
lean_ctor_set(v___x_3139_, 0, v___x_3148_);
v___x_3154_ = v___x_3139_;
goto v_reusejp_3153_;
}
else
{
lean_object* v_reuseFailAlloc_3155_; 
v_reuseFailAlloc_3155_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3155_, 0, v___x_3148_);
lean_ctor_set(v_reuseFailAlloc_3155_, 1, v_k_3143_);
lean_ctor_set(v_reuseFailAlloc_3155_, 2, v_v_3144_);
lean_ctor_set(v_reuseFailAlloc_3155_, 3, v___x_3150_);
lean_ctor_set(v_reuseFailAlloc_3155_, 4, v___x_3152_);
v___x_3154_ = v_reuseFailAlloc_3155_;
goto v_reusejp_3153_;
}
v_reusejp_3153_:
{
return v___x_3154_;
}
}
}
}
}
}
else
{
lean_object* v_k_3168_; lean_object* v_v_3169_; lean_object* v___x_3170_; lean_object* v___x_3172_; 
v_k_3168_ = lean_ctor_get(v___x_3025_, 0);
lean_inc(v_k_3168_);
v_v_3169_ = lean_ctor_get(v___x_3025_, 1);
lean_inc(v_v_3169_);
lean_dec_ref(v___x_3025_);
v___x_3170_ = lean_unsigned_to_nat(2u);
if (v_isShared_3024_ == 0)
{
lean_ctor_set(v___x_3023_, 4, v_r_2873_);
lean_ctor_set(v___x_3023_, 3, v_l_2689_);
lean_ctor_set(v___x_3023_, 2, v_v_3169_);
lean_ctor_set(v___x_3023_, 1, v_k_3168_);
lean_ctor_set(v___x_3023_, 0, v___x_3170_);
v___x_3172_ = v___x_3023_;
goto v_reusejp_3171_;
}
else
{
lean_object* v_reuseFailAlloc_3173_; 
v_reuseFailAlloc_3173_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3173_, 0, v___x_3170_);
lean_ctor_set(v_reuseFailAlloc_3173_, 1, v_k_3168_);
lean_ctor_set(v_reuseFailAlloc_3173_, 2, v_v_3169_);
lean_ctor_set(v_reuseFailAlloc_3173_, 3, v_l_2689_);
lean_ctor_set(v_reuseFailAlloc_3173_, 4, v_r_2873_);
v___x_3172_ = v_reuseFailAlloc_3173_;
goto v_reusejp_3171_;
}
v_reusejp_3171_:
{
return v___x_3172_;
}
}
}
}
}
}
}
else
{
return v_l_2689_;
}
}
else
{
return v_r_2690_;
}
}
default: 
{
lean_object* v_impl_3180_; lean_object* v___x_3181_; 
v_impl_3180_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1___redArg(v_k_2685_, v_r_2690_);
v___x_3181_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_impl_3180_) == 0)
{
if (lean_obj_tag(v_l_2689_) == 0)
{
lean_object* v_size_3182_; lean_object* v_size_3183_; lean_object* v_k_3184_; lean_object* v_v_3185_; lean_object* v_l_3186_; lean_object* v_r_3187_; lean_object* v___x_3188_; lean_object* v___x_3189_; uint8_t v___x_3190_; 
v_size_3182_ = lean_ctor_get(v_impl_3180_, 0);
v_size_3183_ = lean_ctor_get(v_l_2689_, 0);
v_k_3184_ = lean_ctor_get(v_l_2689_, 1);
v_v_3185_ = lean_ctor_get(v_l_2689_, 2);
v_l_3186_ = lean_ctor_get(v_l_2689_, 3);
v_r_3187_ = lean_ctor_get(v_l_2689_, 4);
lean_inc(v_r_3187_);
v___x_3188_ = lean_unsigned_to_nat(3u);
v___x_3189_ = lean_nat_mul(v___x_3188_, v_size_3182_);
v___x_3190_ = lean_nat_dec_lt(v___x_3189_, v_size_3183_);
lean_dec(v___x_3189_);
if (v___x_3190_ == 0)
{
lean_object* v___x_3191_; lean_object* v___x_3192_; lean_object* v___x_3194_; 
lean_dec(v_r_3187_);
v___x_3191_ = lean_nat_add(v___x_3181_, v_size_3183_);
v___x_3192_ = lean_nat_add(v___x_3191_, v_size_3182_);
lean_dec(v___x_3191_);
if (v_isShared_2693_ == 0)
{
lean_ctor_set(v___x_2692_, 4, v_impl_3180_);
lean_ctor_set(v___x_2692_, 0, v___x_3192_);
v___x_3194_ = v___x_2692_;
goto v_reusejp_3193_;
}
else
{
lean_object* v_reuseFailAlloc_3195_; 
v_reuseFailAlloc_3195_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3195_, 0, v___x_3192_);
lean_ctor_set(v_reuseFailAlloc_3195_, 1, v_k_2687_);
lean_ctor_set(v_reuseFailAlloc_3195_, 2, v_v_2688_);
lean_ctor_set(v_reuseFailAlloc_3195_, 3, v_l_2689_);
lean_ctor_set(v_reuseFailAlloc_3195_, 4, v_impl_3180_);
v___x_3194_ = v_reuseFailAlloc_3195_;
goto v_reusejp_3193_;
}
v_reusejp_3193_:
{
return v___x_3194_;
}
}
else
{
lean_object* v___x_3197_; uint8_t v_isShared_3198_; uint8_t v_isSharedCheck_3261_; 
lean_inc(v_l_3186_);
lean_inc(v_v_3185_);
lean_inc(v_k_3184_);
lean_inc(v_size_3183_);
v_isSharedCheck_3261_ = !lean_is_exclusive(v_l_2689_);
if (v_isSharedCheck_3261_ == 0)
{
lean_object* v_unused_3262_; lean_object* v_unused_3263_; lean_object* v_unused_3264_; lean_object* v_unused_3265_; lean_object* v_unused_3266_; 
v_unused_3262_ = lean_ctor_get(v_l_2689_, 4);
lean_dec(v_unused_3262_);
v_unused_3263_ = lean_ctor_get(v_l_2689_, 3);
lean_dec(v_unused_3263_);
v_unused_3264_ = lean_ctor_get(v_l_2689_, 2);
lean_dec(v_unused_3264_);
v_unused_3265_ = lean_ctor_get(v_l_2689_, 1);
lean_dec(v_unused_3265_);
v_unused_3266_ = lean_ctor_get(v_l_2689_, 0);
lean_dec(v_unused_3266_);
v___x_3197_ = v_l_2689_;
v_isShared_3198_ = v_isSharedCheck_3261_;
goto v_resetjp_3196_;
}
else
{
lean_dec(v_l_2689_);
v___x_3197_ = lean_box(0);
v_isShared_3198_ = v_isSharedCheck_3261_;
goto v_resetjp_3196_;
}
v_resetjp_3196_:
{
lean_object* v_size_3199_; lean_object* v_size_3200_; lean_object* v_k_3201_; lean_object* v_v_3202_; lean_object* v_l_3203_; lean_object* v_r_3204_; lean_object* v___x_3205_; lean_object* v___x_3206_; uint8_t v___x_3207_; 
v_size_3199_ = lean_ctor_get(v_l_3186_, 0);
v_size_3200_ = lean_ctor_get(v_r_3187_, 0);
v_k_3201_ = lean_ctor_get(v_r_3187_, 1);
v_v_3202_ = lean_ctor_get(v_r_3187_, 2);
v_l_3203_ = lean_ctor_get(v_r_3187_, 3);
v_r_3204_ = lean_ctor_get(v_r_3187_, 4);
v___x_3205_ = lean_unsigned_to_nat(2u);
v___x_3206_ = lean_nat_mul(v___x_3205_, v_size_3199_);
v___x_3207_ = lean_nat_dec_lt(v_size_3200_, v___x_3206_);
lean_dec(v___x_3206_);
if (v___x_3207_ == 0)
{
lean_object* v___x_3209_; uint8_t v_isShared_3210_; uint8_t v_isSharedCheck_3236_; 
lean_inc(v_r_3204_);
lean_inc(v_l_3203_);
lean_inc(v_v_3202_);
lean_inc(v_k_3201_);
v_isSharedCheck_3236_ = !lean_is_exclusive(v_r_3187_);
if (v_isSharedCheck_3236_ == 0)
{
lean_object* v_unused_3237_; lean_object* v_unused_3238_; lean_object* v_unused_3239_; lean_object* v_unused_3240_; lean_object* v_unused_3241_; 
v_unused_3237_ = lean_ctor_get(v_r_3187_, 4);
lean_dec(v_unused_3237_);
v_unused_3238_ = lean_ctor_get(v_r_3187_, 3);
lean_dec(v_unused_3238_);
v_unused_3239_ = lean_ctor_get(v_r_3187_, 2);
lean_dec(v_unused_3239_);
v_unused_3240_ = lean_ctor_get(v_r_3187_, 1);
lean_dec(v_unused_3240_);
v_unused_3241_ = lean_ctor_get(v_r_3187_, 0);
lean_dec(v_unused_3241_);
v___x_3209_ = v_r_3187_;
v_isShared_3210_ = v_isSharedCheck_3236_;
goto v_resetjp_3208_;
}
else
{
lean_dec(v_r_3187_);
v___x_3209_ = lean_box(0);
v_isShared_3210_ = v_isSharedCheck_3236_;
goto v_resetjp_3208_;
}
v_resetjp_3208_:
{
lean_object* v___x_3211_; lean_object* v___x_3212_; lean_object* v___y_3214_; lean_object* v___y_3215_; lean_object* v___y_3216_; lean_object* v___x_3224_; lean_object* v___y_3226_; 
v___x_3211_ = lean_nat_add(v___x_3181_, v_size_3183_);
lean_dec(v_size_3183_);
v___x_3212_ = lean_nat_add(v___x_3211_, v_size_3182_);
lean_dec(v___x_3211_);
v___x_3224_ = lean_nat_add(v___x_3181_, v_size_3199_);
if (lean_obj_tag(v_l_3203_) == 0)
{
lean_object* v_size_3234_; 
v_size_3234_ = lean_ctor_get(v_l_3203_, 0);
lean_inc(v_size_3234_);
v___y_3226_ = v_size_3234_;
goto v___jp_3225_;
}
else
{
lean_object* v___x_3235_; 
v___x_3235_ = lean_unsigned_to_nat(0u);
v___y_3226_ = v___x_3235_;
goto v___jp_3225_;
}
v___jp_3213_:
{
lean_object* v___x_3217_; lean_object* v___x_3219_; 
v___x_3217_ = lean_nat_add(v___y_3215_, v___y_3216_);
lean_dec(v___y_3216_);
lean_dec(v___y_3215_);
if (v_isShared_3210_ == 0)
{
lean_ctor_set(v___x_3209_, 4, v_impl_3180_);
lean_ctor_set(v___x_3209_, 3, v_r_3204_);
lean_ctor_set(v___x_3209_, 2, v_v_2688_);
lean_ctor_set(v___x_3209_, 1, v_k_2687_);
lean_ctor_set(v___x_3209_, 0, v___x_3217_);
v___x_3219_ = v___x_3209_;
goto v_reusejp_3218_;
}
else
{
lean_object* v_reuseFailAlloc_3223_; 
v_reuseFailAlloc_3223_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3223_, 0, v___x_3217_);
lean_ctor_set(v_reuseFailAlloc_3223_, 1, v_k_2687_);
lean_ctor_set(v_reuseFailAlloc_3223_, 2, v_v_2688_);
lean_ctor_set(v_reuseFailAlloc_3223_, 3, v_r_3204_);
lean_ctor_set(v_reuseFailAlloc_3223_, 4, v_impl_3180_);
v___x_3219_ = v_reuseFailAlloc_3223_;
goto v_reusejp_3218_;
}
v_reusejp_3218_:
{
lean_object* v___x_3221_; 
if (v_isShared_3198_ == 0)
{
lean_ctor_set(v___x_3197_, 4, v___x_3219_);
lean_ctor_set(v___x_3197_, 3, v___y_3214_);
lean_ctor_set(v___x_3197_, 2, v_v_3202_);
lean_ctor_set(v___x_3197_, 1, v_k_3201_);
lean_ctor_set(v___x_3197_, 0, v___x_3212_);
v___x_3221_ = v___x_3197_;
goto v_reusejp_3220_;
}
else
{
lean_object* v_reuseFailAlloc_3222_; 
v_reuseFailAlloc_3222_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3222_, 0, v___x_3212_);
lean_ctor_set(v_reuseFailAlloc_3222_, 1, v_k_3201_);
lean_ctor_set(v_reuseFailAlloc_3222_, 2, v_v_3202_);
lean_ctor_set(v_reuseFailAlloc_3222_, 3, v___y_3214_);
lean_ctor_set(v_reuseFailAlloc_3222_, 4, v___x_3219_);
v___x_3221_ = v_reuseFailAlloc_3222_;
goto v_reusejp_3220_;
}
v_reusejp_3220_:
{
return v___x_3221_;
}
}
}
v___jp_3225_:
{
lean_object* v___x_3227_; lean_object* v___x_3229_; 
v___x_3227_ = lean_nat_add(v___x_3224_, v___y_3226_);
lean_dec(v___y_3226_);
lean_dec(v___x_3224_);
if (v_isShared_2693_ == 0)
{
lean_ctor_set(v___x_2692_, 4, v_l_3203_);
lean_ctor_set(v___x_2692_, 3, v_l_3186_);
lean_ctor_set(v___x_2692_, 2, v_v_3185_);
lean_ctor_set(v___x_2692_, 1, v_k_3184_);
lean_ctor_set(v___x_2692_, 0, v___x_3227_);
v___x_3229_ = v___x_2692_;
goto v_reusejp_3228_;
}
else
{
lean_object* v_reuseFailAlloc_3233_; 
v_reuseFailAlloc_3233_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3233_, 0, v___x_3227_);
lean_ctor_set(v_reuseFailAlloc_3233_, 1, v_k_3184_);
lean_ctor_set(v_reuseFailAlloc_3233_, 2, v_v_3185_);
lean_ctor_set(v_reuseFailAlloc_3233_, 3, v_l_3186_);
lean_ctor_set(v_reuseFailAlloc_3233_, 4, v_l_3203_);
v___x_3229_ = v_reuseFailAlloc_3233_;
goto v_reusejp_3228_;
}
v_reusejp_3228_:
{
lean_object* v___x_3230_; 
v___x_3230_ = lean_nat_add(v___x_3181_, v_size_3182_);
if (lean_obj_tag(v_r_3204_) == 0)
{
lean_object* v_size_3231_; 
v_size_3231_ = lean_ctor_get(v_r_3204_, 0);
lean_inc(v_size_3231_);
v___y_3214_ = v___x_3229_;
v___y_3215_ = v___x_3230_;
v___y_3216_ = v_size_3231_;
goto v___jp_3213_;
}
else
{
lean_object* v___x_3232_; 
v___x_3232_ = lean_unsigned_to_nat(0u);
v___y_3214_ = v___x_3229_;
v___y_3215_ = v___x_3230_;
v___y_3216_ = v___x_3232_;
goto v___jp_3213_;
}
}
}
}
}
else
{
lean_object* v___x_3242_; lean_object* v___x_3243_; lean_object* v___x_3244_; lean_object* v___x_3245_; lean_object* v___x_3247_; 
lean_del_object(v___x_2692_);
v___x_3242_ = lean_nat_add(v___x_3181_, v_size_3183_);
lean_dec(v_size_3183_);
v___x_3243_ = lean_nat_add(v___x_3242_, v_size_3182_);
lean_dec(v___x_3242_);
v___x_3244_ = lean_nat_add(v___x_3181_, v_size_3182_);
v___x_3245_ = lean_nat_add(v___x_3244_, v_size_3200_);
lean_dec(v___x_3244_);
lean_inc_ref(v_impl_3180_);
if (v_isShared_3198_ == 0)
{
lean_ctor_set(v___x_3197_, 4, v_impl_3180_);
lean_ctor_set(v___x_3197_, 3, v_r_3187_);
lean_ctor_set(v___x_3197_, 2, v_v_2688_);
lean_ctor_set(v___x_3197_, 1, v_k_2687_);
lean_ctor_set(v___x_3197_, 0, v___x_3245_);
v___x_3247_ = v___x_3197_;
goto v_reusejp_3246_;
}
else
{
lean_object* v_reuseFailAlloc_3260_; 
v_reuseFailAlloc_3260_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3260_, 0, v___x_3245_);
lean_ctor_set(v_reuseFailAlloc_3260_, 1, v_k_2687_);
lean_ctor_set(v_reuseFailAlloc_3260_, 2, v_v_2688_);
lean_ctor_set(v_reuseFailAlloc_3260_, 3, v_r_3187_);
lean_ctor_set(v_reuseFailAlloc_3260_, 4, v_impl_3180_);
v___x_3247_ = v_reuseFailAlloc_3260_;
goto v_reusejp_3246_;
}
v_reusejp_3246_:
{
lean_object* v___x_3249_; uint8_t v_isShared_3250_; uint8_t v_isSharedCheck_3254_; 
v_isSharedCheck_3254_ = !lean_is_exclusive(v_impl_3180_);
if (v_isSharedCheck_3254_ == 0)
{
lean_object* v_unused_3255_; lean_object* v_unused_3256_; lean_object* v_unused_3257_; lean_object* v_unused_3258_; lean_object* v_unused_3259_; 
v_unused_3255_ = lean_ctor_get(v_impl_3180_, 4);
lean_dec(v_unused_3255_);
v_unused_3256_ = lean_ctor_get(v_impl_3180_, 3);
lean_dec(v_unused_3256_);
v_unused_3257_ = lean_ctor_get(v_impl_3180_, 2);
lean_dec(v_unused_3257_);
v_unused_3258_ = lean_ctor_get(v_impl_3180_, 1);
lean_dec(v_unused_3258_);
v_unused_3259_ = lean_ctor_get(v_impl_3180_, 0);
lean_dec(v_unused_3259_);
v___x_3249_ = v_impl_3180_;
v_isShared_3250_ = v_isSharedCheck_3254_;
goto v_resetjp_3248_;
}
else
{
lean_dec(v_impl_3180_);
v___x_3249_ = lean_box(0);
v_isShared_3250_ = v_isSharedCheck_3254_;
goto v_resetjp_3248_;
}
v_resetjp_3248_:
{
lean_object* v___x_3252_; 
if (v_isShared_3250_ == 0)
{
lean_ctor_set(v___x_3249_, 4, v___x_3247_);
lean_ctor_set(v___x_3249_, 3, v_l_3186_);
lean_ctor_set(v___x_3249_, 2, v_v_3185_);
lean_ctor_set(v___x_3249_, 1, v_k_3184_);
lean_ctor_set(v___x_3249_, 0, v___x_3243_);
v___x_3252_ = v___x_3249_;
goto v_reusejp_3251_;
}
else
{
lean_object* v_reuseFailAlloc_3253_; 
v_reuseFailAlloc_3253_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3253_, 0, v___x_3243_);
lean_ctor_set(v_reuseFailAlloc_3253_, 1, v_k_3184_);
lean_ctor_set(v_reuseFailAlloc_3253_, 2, v_v_3185_);
lean_ctor_set(v_reuseFailAlloc_3253_, 3, v_l_3186_);
lean_ctor_set(v_reuseFailAlloc_3253_, 4, v___x_3247_);
v___x_3252_ = v_reuseFailAlloc_3253_;
goto v_reusejp_3251_;
}
v_reusejp_3251_:
{
return v___x_3252_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_3267_; lean_object* v___x_3268_; lean_object* v___x_3270_; 
v_size_3267_ = lean_ctor_get(v_impl_3180_, 0);
v___x_3268_ = lean_nat_add(v___x_3181_, v_size_3267_);
if (v_isShared_2693_ == 0)
{
lean_ctor_set(v___x_2692_, 4, v_impl_3180_);
lean_ctor_set(v___x_2692_, 0, v___x_3268_);
v___x_3270_ = v___x_2692_;
goto v_reusejp_3269_;
}
else
{
lean_object* v_reuseFailAlloc_3271_; 
v_reuseFailAlloc_3271_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3271_, 0, v___x_3268_);
lean_ctor_set(v_reuseFailAlloc_3271_, 1, v_k_2687_);
lean_ctor_set(v_reuseFailAlloc_3271_, 2, v_v_2688_);
lean_ctor_set(v_reuseFailAlloc_3271_, 3, v_l_2689_);
lean_ctor_set(v_reuseFailAlloc_3271_, 4, v_impl_3180_);
v___x_3270_ = v_reuseFailAlloc_3271_;
goto v_reusejp_3269_;
}
v_reusejp_3269_:
{
return v___x_3270_;
}
}
}
else
{
if (lean_obj_tag(v_l_2689_) == 0)
{
lean_object* v_l_3272_; 
v_l_3272_ = lean_ctor_get(v_l_2689_, 3);
if (lean_obj_tag(v_l_3272_) == 0)
{
lean_object* v_r_3273_; 
lean_inc_ref(v_l_3272_);
v_r_3273_ = lean_ctor_get(v_l_2689_, 4);
lean_inc(v_r_3273_);
if (lean_obj_tag(v_r_3273_) == 0)
{
lean_object* v_size_3274_; lean_object* v_k_3275_; lean_object* v_v_3276_; lean_object* v___x_3278_; uint8_t v_isShared_3279_; uint8_t v_isSharedCheck_3289_; 
v_size_3274_ = lean_ctor_get(v_l_2689_, 0);
v_k_3275_ = lean_ctor_get(v_l_2689_, 1);
v_v_3276_ = lean_ctor_get(v_l_2689_, 2);
v_isSharedCheck_3289_ = !lean_is_exclusive(v_l_2689_);
if (v_isSharedCheck_3289_ == 0)
{
lean_object* v_unused_3290_; lean_object* v_unused_3291_; 
v_unused_3290_ = lean_ctor_get(v_l_2689_, 4);
lean_dec(v_unused_3290_);
v_unused_3291_ = lean_ctor_get(v_l_2689_, 3);
lean_dec(v_unused_3291_);
v___x_3278_ = v_l_2689_;
v_isShared_3279_ = v_isSharedCheck_3289_;
goto v_resetjp_3277_;
}
else
{
lean_inc(v_v_3276_);
lean_inc(v_k_3275_);
lean_inc(v_size_3274_);
lean_dec(v_l_2689_);
v___x_3278_ = lean_box(0);
v_isShared_3279_ = v_isSharedCheck_3289_;
goto v_resetjp_3277_;
}
v_resetjp_3277_:
{
lean_object* v_size_3280_; lean_object* v___x_3281_; lean_object* v___x_3282_; lean_object* v___x_3284_; 
v_size_3280_ = lean_ctor_get(v_r_3273_, 0);
v___x_3281_ = lean_nat_add(v___x_3181_, v_size_3274_);
lean_dec(v_size_3274_);
v___x_3282_ = lean_nat_add(v___x_3181_, v_size_3280_);
if (v_isShared_3279_ == 0)
{
lean_ctor_set(v___x_3278_, 4, v_impl_3180_);
lean_ctor_set(v___x_3278_, 3, v_r_3273_);
lean_ctor_set(v___x_3278_, 2, v_v_2688_);
lean_ctor_set(v___x_3278_, 1, v_k_2687_);
lean_ctor_set(v___x_3278_, 0, v___x_3282_);
v___x_3284_ = v___x_3278_;
goto v_reusejp_3283_;
}
else
{
lean_object* v_reuseFailAlloc_3288_; 
v_reuseFailAlloc_3288_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3288_, 0, v___x_3282_);
lean_ctor_set(v_reuseFailAlloc_3288_, 1, v_k_2687_);
lean_ctor_set(v_reuseFailAlloc_3288_, 2, v_v_2688_);
lean_ctor_set(v_reuseFailAlloc_3288_, 3, v_r_3273_);
lean_ctor_set(v_reuseFailAlloc_3288_, 4, v_impl_3180_);
v___x_3284_ = v_reuseFailAlloc_3288_;
goto v_reusejp_3283_;
}
v_reusejp_3283_:
{
lean_object* v___x_3286_; 
if (v_isShared_2693_ == 0)
{
lean_ctor_set(v___x_2692_, 4, v___x_3284_);
lean_ctor_set(v___x_2692_, 3, v_l_3272_);
lean_ctor_set(v___x_2692_, 2, v_v_3276_);
lean_ctor_set(v___x_2692_, 1, v_k_3275_);
lean_ctor_set(v___x_2692_, 0, v___x_3281_);
v___x_3286_ = v___x_2692_;
goto v_reusejp_3285_;
}
else
{
lean_object* v_reuseFailAlloc_3287_; 
v_reuseFailAlloc_3287_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3287_, 0, v___x_3281_);
lean_ctor_set(v_reuseFailAlloc_3287_, 1, v_k_3275_);
lean_ctor_set(v_reuseFailAlloc_3287_, 2, v_v_3276_);
lean_ctor_set(v_reuseFailAlloc_3287_, 3, v_l_3272_);
lean_ctor_set(v_reuseFailAlloc_3287_, 4, v___x_3284_);
v___x_3286_ = v_reuseFailAlloc_3287_;
goto v_reusejp_3285_;
}
v_reusejp_3285_:
{
return v___x_3286_;
}
}
}
}
else
{
lean_object* v_k_3292_; lean_object* v_v_3293_; lean_object* v___x_3295_; uint8_t v_isShared_3296_; uint8_t v_isSharedCheck_3304_; 
v_k_3292_ = lean_ctor_get(v_l_2689_, 1);
v_v_3293_ = lean_ctor_get(v_l_2689_, 2);
v_isSharedCheck_3304_ = !lean_is_exclusive(v_l_2689_);
if (v_isSharedCheck_3304_ == 0)
{
lean_object* v_unused_3305_; lean_object* v_unused_3306_; lean_object* v_unused_3307_; 
v_unused_3305_ = lean_ctor_get(v_l_2689_, 4);
lean_dec(v_unused_3305_);
v_unused_3306_ = lean_ctor_get(v_l_2689_, 3);
lean_dec(v_unused_3306_);
v_unused_3307_ = lean_ctor_get(v_l_2689_, 0);
lean_dec(v_unused_3307_);
v___x_3295_ = v_l_2689_;
v_isShared_3296_ = v_isSharedCheck_3304_;
goto v_resetjp_3294_;
}
else
{
lean_inc(v_v_3293_);
lean_inc(v_k_3292_);
lean_dec(v_l_2689_);
v___x_3295_ = lean_box(0);
v_isShared_3296_ = v_isSharedCheck_3304_;
goto v_resetjp_3294_;
}
v_resetjp_3294_:
{
lean_object* v___x_3297_; lean_object* v___x_3299_; 
v___x_3297_ = lean_unsigned_to_nat(3u);
if (v_isShared_3296_ == 0)
{
lean_ctor_set(v___x_3295_, 3, v_r_3273_);
lean_ctor_set(v___x_3295_, 2, v_v_2688_);
lean_ctor_set(v___x_3295_, 1, v_k_2687_);
lean_ctor_set(v___x_3295_, 0, v___x_3181_);
v___x_3299_ = v___x_3295_;
goto v_reusejp_3298_;
}
else
{
lean_object* v_reuseFailAlloc_3303_; 
v_reuseFailAlloc_3303_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3303_, 0, v___x_3181_);
lean_ctor_set(v_reuseFailAlloc_3303_, 1, v_k_2687_);
lean_ctor_set(v_reuseFailAlloc_3303_, 2, v_v_2688_);
lean_ctor_set(v_reuseFailAlloc_3303_, 3, v_r_3273_);
lean_ctor_set(v_reuseFailAlloc_3303_, 4, v_r_3273_);
v___x_3299_ = v_reuseFailAlloc_3303_;
goto v_reusejp_3298_;
}
v_reusejp_3298_:
{
lean_object* v___x_3301_; 
if (v_isShared_2693_ == 0)
{
lean_ctor_set(v___x_2692_, 4, v___x_3299_);
lean_ctor_set(v___x_2692_, 3, v_l_3272_);
lean_ctor_set(v___x_2692_, 2, v_v_3293_);
lean_ctor_set(v___x_2692_, 1, v_k_3292_);
lean_ctor_set(v___x_2692_, 0, v___x_3297_);
v___x_3301_ = v___x_2692_;
goto v_reusejp_3300_;
}
else
{
lean_object* v_reuseFailAlloc_3302_; 
v_reuseFailAlloc_3302_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3302_, 0, v___x_3297_);
lean_ctor_set(v_reuseFailAlloc_3302_, 1, v_k_3292_);
lean_ctor_set(v_reuseFailAlloc_3302_, 2, v_v_3293_);
lean_ctor_set(v_reuseFailAlloc_3302_, 3, v_l_3272_);
lean_ctor_set(v_reuseFailAlloc_3302_, 4, v___x_3299_);
v___x_3301_ = v_reuseFailAlloc_3302_;
goto v_reusejp_3300_;
}
v_reusejp_3300_:
{
return v___x_3301_;
}
}
}
}
}
else
{
lean_object* v_r_3308_; 
v_r_3308_ = lean_ctor_get(v_l_2689_, 4);
lean_inc(v_r_3308_);
if (lean_obj_tag(v_r_3308_) == 0)
{
lean_object* v_k_3309_; lean_object* v_v_3310_; lean_object* v___x_3312_; uint8_t v_isShared_3313_; uint8_t v_isSharedCheck_3333_; 
lean_inc(v_l_3272_);
v_k_3309_ = lean_ctor_get(v_l_2689_, 1);
v_v_3310_ = lean_ctor_get(v_l_2689_, 2);
v_isSharedCheck_3333_ = !lean_is_exclusive(v_l_2689_);
if (v_isSharedCheck_3333_ == 0)
{
lean_object* v_unused_3334_; lean_object* v_unused_3335_; lean_object* v_unused_3336_; 
v_unused_3334_ = lean_ctor_get(v_l_2689_, 4);
lean_dec(v_unused_3334_);
v_unused_3335_ = lean_ctor_get(v_l_2689_, 3);
lean_dec(v_unused_3335_);
v_unused_3336_ = lean_ctor_get(v_l_2689_, 0);
lean_dec(v_unused_3336_);
v___x_3312_ = v_l_2689_;
v_isShared_3313_ = v_isSharedCheck_3333_;
goto v_resetjp_3311_;
}
else
{
lean_inc(v_v_3310_);
lean_inc(v_k_3309_);
lean_dec(v_l_2689_);
v___x_3312_ = lean_box(0);
v_isShared_3313_ = v_isSharedCheck_3333_;
goto v_resetjp_3311_;
}
v_resetjp_3311_:
{
lean_object* v_k_3314_; lean_object* v_v_3315_; lean_object* v___x_3317_; uint8_t v_isShared_3318_; uint8_t v_isSharedCheck_3329_; 
v_k_3314_ = lean_ctor_get(v_r_3308_, 1);
v_v_3315_ = lean_ctor_get(v_r_3308_, 2);
v_isSharedCheck_3329_ = !lean_is_exclusive(v_r_3308_);
if (v_isSharedCheck_3329_ == 0)
{
lean_object* v_unused_3330_; lean_object* v_unused_3331_; lean_object* v_unused_3332_; 
v_unused_3330_ = lean_ctor_get(v_r_3308_, 4);
lean_dec(v_unused_3330_);
v_unused_3331_ = lean_ctor_get(v_r_3308_, 3);
lean_dec(v_unused_3331_);
v_unused_3332_ = lean_ctor_get(v_r_3308_, 0);
lean_dec(v_unused_3332_);
v___x_3317_ = v_r_3308_;
v_isShared_3318_ = v_isSharedCheck_3329_;
goto v_resetjp_3316_;
}
else
{
lean_inc(v_v_3315_);
lean_inc(v_k_3314_);
lean_dec(v_r_3308_);
v___x_3317_ = lean_box(0);
v_isShared_3318_ = v_isSharedCheck_3329_;
goto v_resetjp_3316_;
}
v_resetjp_3316_:
{
lean_object* v___x_3319_; lean_object* v___x_3321_; 
v___x_3319_ = lean_unsigned_to_nat(3u);
if (v_isShared_3318_ == 0)
{
lean_ctor_set(v___x_3317_, 4, v_l_3272_);
lean_ctor_set(v___x_3317_, 3, v_l_3272_);
lean_ctor_set(v___x_3317_, 2, v_v_3310_);
lean_ctor_set(v___x_3317_, 1, v_k_3309_);
lean_ctor_set(v___x_3317_, 0, v___x_3181_);
v___x_3321_ = v___x_3317_;
goto v_reusejp_3320_;
}
else
{
lean_object* v_reuseFailAlloc_3328_; 
v_reuseFailAlloc_3328_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3328_, 0, v___x_3181_);
lean_ctor_set(v_reuseFailAlloc_3328_, 1, v_k_3309_);
lean_ctor_set(v_reuseFailAlloc_3328_, 2, v_v_3310_);
lean_ctor_set(v_reuseFailAlloc_3328_, 3, v_l_3272_);
lean_ctor_set(v_reuseFailAlloc_3328_, 4, v_l_3272_);
v___x_3321_ = v_reuseFailAlloc_3328_;
goto v_reusejp_3320_;
}
v_reusejp_3320_:
{
lean_object* v___x_3323_; 
if (v_isShared_3313_ == 0)
{
lean_ctor_set(v___x_3312_, 4, v_l_3272_);
lean_ctor_set(v___x_3312_, 2, v_v_2688_);
lean_ctor_set(v___x_3312_, 1, v_k_2687_);
lean_ctor_set(v___x_3312_, 0, v___x_3181_);
v___x_3323_ = v___x_3312_;
goto v_reusejp_3322_;
}
else
{
lean_object* v_reuseFailAlloc_3327_; 
v_reuseFailAlloc_3327_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3327_, 0, v___x_3181_);
lean_ctor_set(v_reuseFailAlloc_3327_, 1, v_k_2687_);
lean_ctor_set(v_reuseFailAlloc_3327_, 2, v_v_2688_);
lean_ctor_set(v_reuseFailAlloc_3327_, 3, v_l_3272_);
lean_ctor_set(v_reuseFailAlloc_3327_, 4, v_l_3272_);
v___x_3323_ = v_reuseFailAlloc_3327_;
goto v_reusejp_3322_;
}
v_reusejp_3322_:
{
lean_object* v___x_3325_; 
if (v_isShared_2693_ == 0)
{
lean_ctor_set(v___x_2692_, 4, v___x_3323_);
lean_ctor_set(v___x_2692_, 3, v___x_3321_);
lean_ctor_set(v___x_2692_, 2, v_v_3315_);
lean_ctor_set(v___x_2692_, 1, v_k_3314_);
lean_ctor_set(v___x_2692_, 0, v___x_3319_);
v___x_3325_ = v___x_2692_;
goto v_reusejp_3324_;
}
else
{
lean_object* v_reuseFailAlloc_3326_; 
v_reuseFailAlloc_3326_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3326_, 0, v___x_3319_);
lean_ctor_set(v_reuseFailAlloc_3326_, 1, v_k_3314_);
lean_ctor_set(v_reuseFailAlloc_3326_, 2, v_v_3315_);
lean_ctor_set(v_reuseFailAlloc_3326_, 3, v___x_3321_);
lean_ctor_set(v_reuseFailAlloc_3326_, 4, v___x_3323_);
v___x_3325_ = v_reuseFailAlloc_3326_;
goto v_reusejp_3324_;
}
v_reusejp_3324_:
{
return v___x_3325_;
}
}
}
}
}
}
else
{
lean_object* v___x_3337_; lean_object* v___x_3339_; 
v___x_3337_ = lean_unsigned_to_nat(2u);
if (v_isShared_2693_ == 0)
{
lean_ctor_set(v___x_2692_, 4, v_r_3308_);
lean_ctor_set(v___x_2692_, 0, v___x_3337_);
v___x_3339_ = v___x_2692_;
goto v_reusejp_3338_;
}
else
{
lean_object* v_reuseFailAlloc_3340_; 
v_reuseFailAlloc_3340_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3340_, 0, v___x_3337_);
lean_ctor_set(v_reuseFailAlloc_3340_, 1, v_k_2687_);
lean_ctor_set(v_reuseFailAlloc_3340_, 2, v_v_2688_);
lean_ctor_set(v_reuseFailAlloc_3340_, 3, v_l_2689_);
lean_ctor_set(v_reuseFailAlloc_3340_, 4, v_r_3308_);
v___x_3339_ = v_reuseFailAlloc_3340_;
goto v_reusejp_3338_;
}
v_reusejp_3338_:
{
return v___x_3339_;
}
}
}
}
else
{
lean_object* v___x_3342_; 
if (v_isShared_2693_ == 0)
{
lean_ctor_set(v___x_2692_, 4, v_l_2689_);
lean_ctor_set(v___x_2692_, 0, v___x_3181_);
v___x_3342_ = v___x_2692_;
goto v_reusejp_3341_;
}
else
{
lean_object* v_reuseFailAlloc_3343_; 
v_reuseFailAlloc_3343_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3343_, 0, v___x_3181_);
lean_ctor_set(v_reuseFailAlloc_3343_, 1, v_k_2687_);
lean_ctor_set(v_reuseFailAlloc_3343_, 2, v_v_2688_);
lean_ctor_set(v_reuseFailAlloc_3343_, 3, v_l_2689_);
lean_ctor_set(v_reuseFailAlloc_3343_, 4, v_l_2689_);
v___x_3342_ = v_reuseFailAlloc_3343_;
goto v_reusejp_3341_;
}
v_reusejp_3341_:
{
return v___x_3342_;
}
}
}
}
}
}
}
else
{
return v_t_2686_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1___redArg___boxed(lean_object* v_k_3346_, lean_object* v_t_3347_){
_start:
{
lean_object* v_res_3348_; 
v_res_3348_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1___redArg(v_k_3346_, v_t_3347_);
lean_dec(v_k_3346_);
return v_res_3348_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__2_spec__2(lean_object* v_init_3349_, lean_object* v_x_3350_){
_start:
{
if (lean_obj_tag(v_x_3350_) == 0)
{
lean_object* v_k_3351_; lean_object* v_v_3352_; lean_object* v_l_3353_; lean_object* v_r_3354_; lean_object* v___x_3355_; lean_object* v_n_3356_; uint8_t v___x_3357_; 
v_k_3351_ = lean_ctor_get(v_x_3350_, 1);
lean_inc_n(v_k_3351_, 2);
v_v_3352_ = lean_ctor_get(v_x_3350_, 2);
lean_inc(v_v_3352_);
v_l_3353_ = lean_ctor_get(v_x_3350_, 3);
lean_inc(v_l_3353_);
v_r_3354_ = lean_ctor_get(v_x_3350_, 4);
lean_inc(v_r_3354_);
lean_dec_ref_known(v_x_3350_, 5);
v___x_3355_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__2_spec__2(v_init_3349_, v_l_3353_);
lean_inc(v___x_3355_);
v_n_3356_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_minimize_spec__0_spec__0(v_k_3351_, v_v_3352_, v___x_3355_);
v___x_3357_ = l_Lean_Level_Canonical_Node_isEmpty(v_n_3356_);
if (v___x_3357_ == 0)
{
lean_object* v___x_3358_; 
v___x_3358_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__0___redArg(v_k_3351_, v_n_3356_, v___x_3355_);
v_init_3349_ = v___x_3358_;
v_x_3350_ = v_r_3354_;
goto _start;
}
else
{
lean_object* v___x_3360_; 
lean_dec_ref(v_n_3356_);
v___x_3360_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1___redArg(v_k_3351_, v___x_3355_);
lean_dec(v_k_3351_);
v_init_3349_ = v___x_3360_;
v_x_3350_ = v_r_3354_;
goto _start;
}
}
else
{
return v_init_3349_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_NormLevel_subsumption(lean_object* v_acc_3362_){
_start:
{
lean_object* v___x_3363_; 
lean_inc(v_acc_3362_);
v___x_3363_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__2_spec__2(v_acc_3362_, v_acc_3362_);
return v___x_3363_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__0(lean_object* v_00_u03b2_3364_, lean_object* v_k_3365_, lean_object* v_v_3366_, lean_object* v_t_3367_, lean_object* v_hl_3368_){
_start:
{
lean_object* v___x_3369_; 
v___x_3369_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__0___redArg(v_k_3365_, v_v_3366_, v_t_3367_);
return v___x_3369_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1(lean_object* v_00_u03b2_3370_, lean_object* v_k_3371_, lean_object* v_t_3372_, lean_object* v_h_3373_){
_start:
{
lean_object* v___x_3374_; 
v___x_3374_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1___redArg(v_k_3371_, v_t_3372_);
return v___x_3374_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1___boxed(lean_object* v_00_u03b2_3375_, lean_object* v_k_3376_, lean_object* v_t_3377_, lean_object* v_h_3378_){
_start:
{
lean_object* v_res_3379_; 
v_res_3379_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1(v_00_u03b2_3375_, v_k_3376_, v_t_3377_, v_h_3378_);
lean_dec(v_k_3376_);
return v_res_3379_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__2(lean_object* v_init_3380_, lean_object* v_t_3381_){
_start:
{
lean_object* v___x_3382_; 
v___x_3382_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__2_spec__2(v_init_3380_, v_t_3381_);
return v___x_3382_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_normalize(lean_object* v_l_3383_){
_start:
{
lean_object* v___x_3384_; lean_object* v___x_3385_; lean_object* v___x_3386_; lean_object* v___x_3387_; lean_object* v___x_3388_; 
v___x_3384_ = lean_box(0);
v___x_3385_ = lean_unsigned_to_nat(0u);
v___x_3386_ = lean_box(1);
v___x_3387_ = l_Lean_Level_Canonical_normalizeAux(v_l_3383_, v___x_3384_, v___x_3385_, v___x_3386_);
lean_inc(v___x_3387_);
v___x_3388_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__2_spec__2(v___x_3387_, v___x_3387_);
return v___x_3388_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Level_Canonical_NormLevel_le_spec__0(lean_object* v_a_3389_, lean_object* v_init_3390_, lean_object* v_x_3391_){
_start:
{
if (lean_obj_tag(v_x_3391_) == 0)
{
lean_object* v_k_3392_; lean_object* v_v_3393_; lean_object* v_l_3394_; lean_object* v_r_3395_; lean_object* v___x_3396_; 
v_k_3392_ = lean_ctor_get(v_x_3391_, 1);
lean_inc(v_k_3392_);
v_v_3393_ = lean_ctor_get(v_x_3391_, 2);
lean_inc(v_v_3393_);
v_l_3394_ = lean_ctor_get(v_x_3391_, 3);
lean_inc(v_l_3394_);
v_r_3395_ = lean_ctor_get(v_x_3391_, 4);
lean_inc(v_r_3395_);
lean_dec_ref_known(v_x_3391_, 5);
lean_inc(v_a_3389_);
v___x_3396_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Level_Canonical_NormLevel_le_spec__0(v_a_3389_, v_init_3390_, v_l_3394_);
if (lean_obj_tag(v___x_3396_) == 0)
{
lean_dec(v_r_3395_);
lean_dec(v_v_3393_);
lean_dec(v_k_3392_);
lean_dec(v_a_3389_);
return v___x_3396_;
}
else
{
lean_object* v_val_3397_; lean_object* v___x_3398_; uint8_t v___x_3399_; 
v_val_3397_ = lean_ctor_get(v___x_3396_, 0);
lean_inc(v_val_3397_);
lean_dec_ref_known(v___x_3396_, 1);
v___x_3398_ = ((lean_object*)(l_Lean_Level_Canonical_instOrdName___closed__0));
lean_inc(v_a_3389_);
v___x_3399_ = l_Lean_Level_Canonical_subset___redArg(v___x_3398_, v_k_3392_, v_a_3389_);
if (v___x_3399_ == 0)
{
lean_dec(v_v_3393_);
v_init_3390_ = v_val_3397_;
v_x_3391_ = v_r_3395_;
goto _start;
}
else
{
uint8_t v___x_3401_; lean_object* v_n_3402_; uint8_t v___x_3403_; 
v___x_3401_ = 0;
v_n_3402_ = l_Lean_Level_Canonical_Node_subsumeBy(v___x_3401_, v_val_3397_, v_v_3393_);
v___x_3403_ = l_Lean_Level_Canonical_Node_isEmpty(v_n_3402_);
if (v___x_3403_ == 0)
{
v_init_3390_ = v_n_3402_;
v_x_3391_ = v_r_3395_;
goto _start;
}
else
{
lean_object* v___x_3405_; 
lean_dec_ref(v_n_3402_);
lean_dec(v_r_3395_);
lean_dec(v_a_3389_);
v___x_3405_ = lean_box(0);
return v___x_3405_;
}
}
}
}
else
{
lean_object* v___x_3406_; 
lean_dec(v_a_3389_);
v___x_3406_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3406_, 0, v_init_3390_);
return v___x_3406_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_Canonical_NormLevel_le_spec__1(lean_object* v_l_u2082_3415_, lean_object* v_init_3416_, lean_object* v_x_3417_){
_start:
{
if (lean_obj_tag(v_x_3417_) == 0)
{
lean_object* v_k_3418_; lean_object* v_v_3419_; lean_object* v_l_3420_; lean_object* v_r_3421_; lean_object* v___x_3422_; 
v_k_3418_ = lean_ctor_get(v_x_3417_, 1);
lean_inc(v_k_3418_);
v_v_3419_ = lean_ctor_get(v_x_3417_, 2);
lean_inc(v_v_3419_);
v_l_3420_ = lean_ctor_get(v_x_3417_, 3);
lean_inc(v_l_3420_);
v_r_3421_ = lean_ctor_get(v_x_3417_, 4);
lean_inc(v_r_3421_);
lean_dec_ref_known(v_x_3417_, 5);
lean_inc(v_l_u2082_3415_);
v___x_3422_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_Canonical_NormLevel_le_spec__1(v_l_u2082_3415_, v_init_3416_, v_l_3420_);
if (lean_obj_tag(v___x_3422_) == 0)
{
lean_dec(v_r_3421_);
lean_dec(v_v_3419_);
lean_dec(v_k_3418_);
lean_dec(v_l_u2082_3415_);
return v___x_3422_;
}
else
{
lean_object* v___x_3423_; 
lean_dec_ref_known(v___x_3422_, 1);
lean_inc(v_l_u2082_3415_);
v___x_3423_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Level_Canonical_NormLevel_le_spec__0(v_k_3418_, v_v_3419_, v_l_u2082_3415_);
if (lean_obj_tag(v___x_3423_) == 0)
{
lean_object* v___x_3424_; 
v___x_3424_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__11));
v_init_3416_ = v___x_3424_;
v_x_3417_ = v_r_3421_;
goto _start;
}
else
{
lean_object* v___x_3426_; 
lean_dec_ref_known(v___x_3423_, 1);
lean_dec(v_r_3421_);
lean_dec(v_l_u2082_3415_);
v___x_3426_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_Canonical_NormLevel_le_spec__1___closed__2));
return v___x_3426_;
}
}
}
else
{
lean_object* v___x_3427_; 
lean_dec(v_l_u2082_3415_);
v___x_3427_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3427_, 0, v_init_3416_);
return v___x_3427_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_NormLevel_le(lean_object* v_l_u2081_3428_, lean_object* v_l_u2082_3429_){
_start:
{
lean_object* v___y_3431_; lean_object* v___x_3436_; lean_object* v___x_3437_; lean_object* v_a_3438_; 
v___x_3436_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__11));
v___x_3437_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_Canonical_NormLevel_le_spec__1(v_l_u2082_3429_, v___x_3436_, v_l_u2081_3428_);
v_a_3438_ = lean_ctor_get(v___x_3437_, 0);
lean_inc(v_a_3438_);
lean_dec_ref(v___x_3437_);
v___y_3431_ = v_a_3438_;
goto v___jp_3430_;
v___jp_3430_:
{
lean_object* v_fst_3432_; 
v_fst_3432_ = lean_ctor_get(v___y_3431_, 0);
lean_inc(v_fst_3432_);
lean_dec_ref(v___y_3431_);
if (lean_obj_tag(v_fst_3432_) == 0)
{
uint8_t v___x_3433_; 
v___x_3433_ = 1;
return v___x_3433_;
}
else
{
lean_object* v_val_3434_; uint8_t v___x_3435_; 
v_val_3434_ = lean_ctor_get(v_fst_3432_, 0);
lean_inc(v_val_3434_);
lean_dec_ref_known(v_fst_3432_, 1);
v___x_3435_ = lean_unbox(v_val_3434_);
lean_dec(v_val_3434_);
return v___x_3435_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_NormLevel_le___boxed(lean_object* v_l_u2081_3439_, lean_object* v_l_u2082_3440_){
_start:
{
uint8_t v_res_3441_; lean_object* v_r_3442_; 
v_res_3441_ = l_Lean_Level_Canonical_NormLevel_le(v_l_u2081_3439_, v_l_u2082_3440_);
v_r_3442_ = lean_box(v_res_3441_);
return v_r_3442_;
}
}
LEAN_EXPORT uint8_t l_List_beq___at___00instBEqOption_beq___at___00Lean_Level_isEquiv_spec__1_spec__1(lean_object* v_x_3443_, lean_object* v_x_3444_){
_start:
{
if (lean_obj_tag(v_x_3443_) == 0)
{
if (lean_obj_tag(v_x_3444_) == 0)
{
uint8_t v___x_3445_; 
v___x_3445_ = 1;
return v___x_3445_;
}
else
{
uint8_t v___x_3446_; 
v___x_3446_ = 0;
return v___x_3446_;
}
}
else
{
if (lean_obj_tag(v_x_3444_) == 0)
{
uint8_t v___x_3447_; 
v___x_3447_ = 0;
return v___x_3447_;
}
else
{
lean_object* v_head_3448_; lean_object* v_tail_3449_; lean_object* v_head_3450_; lean_object* v_tail_3451_; uint8_t v___x_3452_; 
v_head_3448_ = lean_ctor_get(v_x_3443_, 0);
v_tail_3449_ = lean_ctor_get(v_x_3443_, 1);
v_head_3450_ = lean_ctor_get(v_x_3444_, 0);
v_tail_3451_ = lean_ctor_get(v_x_3444_, 1);
v___x_3452_ = l_Lean_Level_Canonical_instBEqVarNode_beq(v_head_3448_, v_head_3450_);
if (v___x_3452_ == 0)
{
return v___x_3452_;
}
else
{
v_x_3443_ = v_tail_3449_;
v_x_3444_ = v_tail_3451_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_beq___at___00instBEqOption_beq___at___00Lean_Level_isEquiv_spec__1_spec__1___boxed(lean_object* v_x_3454_, lean_object* v_x_3455_){
_start:
{
uint8_t v_res_3456_; lean_object* v_r_3457_; 
v_res_3456_ = l_List_beq___at___00instBEqOption_beq___at___00Lean_Level_isEquiv_spec__1_spec__1(v_x_3454_, v_x_3455_);
lean_dec(v_x_3455_);
lean_dec(v_x_3454_);
v_r_3457_ = lean_box(v_res_3456_);
return v_r_3457_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Level_isEquiv_spec__1(lean_object* v_x_3458_, lean_object* v_x_3459_){
_start:
{
if (lean_obj_tag(v_x_3458_) == 0)
{
if (lean_obj_tag(v_x_3459_) == 0)
{
uint8_t v___x_3460_; 
v___x_3460_ = 1;
return v___x_3460_;
}
else
{
uint8_t v___x_3461_; 
v___x_3461_ = 0;
return v___x_3461_;
}
}
else
{
if (lean_obj_tag(v_x_3459_) == 0)
{
uint8_t v___x_3462_; 
v___x_3462_ = 0;
return v___x_3462_;
}
else
{
lean_object* v_val_3463_; lean_object* v_val_3464_; lean_object* v_const_3465_; lean_object* v_var_3466_; lean_object* v_const_3467_; lean_object* v_var_3468_; uint8_t v___x_3469_; 
v_val_3463_ = lean_ctor_get(v_x_3458_, 0);
v_val_3464_ = lean_ctor_get(v_x_3459_, 0);
v_const_3465_ = lean_ctor_get(v_val_3463_, 0);
v_var_3466_ = lean_ctor_get(v_val_3463_, 1);
v_const_3467_ = lean_ctor_get(v_val_3464_, 0);
v_var_3468_ = lean_ctor_get(v_val_3464_, 1);
v___x_3469_ = lean_nat_dec_eq(v_const_3465_, v_const_3467_);
if (v___x_3469_ == 0)
{
return v___x_3469_;
}
else
{
uint8_t v___x_3470_; 
v___x_3470_ = l_List_beq___at___00instBEqOption_beq___at___00Lean_Level_isEquiv_spec__1_spec__1(v_var_3466_, v_var_3468_);
return v___x_3470_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Level_isEquiv_spec__1___boxed(lean_object* v_x_3471_, lean_object* v_x_3472_){
_start:
{
uint8_t v_res_3473_; lean_object* v_r_3474_; 
v_res_3473_ = l_instBEqOption_beq___at___00Lean_Level_isEquiv_spec__1(v_x_3471_, v_x_3472_);
lean_dec(v_x_3472_);
lean_dec(v_x_3471_);
v_r_3474_ = lean_box(v_res_3473_);
return v_r_3474_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Level_isEquiv_spec__0___redArg(lean_object* v_t_3475_, lean_object* v_k_3476_){
_start:
{
if (lean_obj_tag(v_t_3475_) == 0)
{
lean_object* v_k_3477_; lean_object* v_v_3478_; lean_object* v_l_3479_; lean_object* v_r_3480_; uint8_t v___x_3481_; 
v_k_3477_ = lean_ctor_get(v_t_3475_, 1);
v_v_3478_ = lean_ctor_get(v_t_3475_, 2);
v_l_3479_ = lean_ctor_get(v_t_3475_, 3);
v_r_3480_ = lean_ctor_get(v_t_3475_, 4);
v___x_3481_ = l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0(v_k_3476_, v_k_3477_);
switch(v___x_3481_)
{
case 0:
{
v_t_3475_ = v_l_3479_;
goto _start;
}
case 1:
{
lean_object* v___x_3483_; 
lean_inc(v_v_3478_);
v___x_3483_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3483_, 0, v_v_3478_);
return v___x_3483_;
}
default: 
{
v_t_3475_ = v_r_3480_;
goto _start;
}
}
}
else
{
lean_object* v___x_3485_; 
v___x_3485_ = lean_box(0);
return v___x_3485_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Level_isEquiv_spec__0___redArg___boxed(lean_object* v_t_3486_, lean_object* v_k_3487_){
_start:
{
lean_object* v_res_3488_; 
v_res_3488_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Level_isEquiv_spec__0___redArg(v_t_3486_, v_k_3487_);
lean_dec(v_k_3487_);
lean_dec(v_t_3486_);
return v_res_3488_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_isEquiv_spec__2(uint8_t v___x_3489_, lean_object* v___x_3490_, lean_object* v_init_3491_, lean_object* v_x_3492_){
_start:
{
if (lean_obj_tag(v_x_3492_) == 0)
{
lean_object* v_k_3493_; lean_object* v_v_3494_; lean_object* v_l_3495_; lean_object* v_r_3496_; lean_object* v___x_3497_; 
v_k_3493_ = lean_ctor_get(v_x_3492_, 1);
v_v_3494_ = lean_ctor_get(v_x_3492_, 2);
v_l_3495_ = lean_ctor_get(v_x_3492_, 3);
v_r_3496_ = lean_ctor_get(v_x_3492_, 4);
v___x_3497_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_isEquiv_spec__2(v___x_3489_, v___x_3490_, v_init_3491_, v_l_3495_);
if (lean_obj_tag(v___x_3497_) == 0)
{
return v___x_3497_;
}
else
{
lean_object* v___x_3499_; uint8_t v_isShared_3500_; uint8_t v_isSharedCheck_3514_; 
v_isSharedCheck_3514_ = !lean_is_exclusive(v___x_3497_);
if (v_isSharedCheck_3514_ == 0)
{
lean_object* v_unused_3515_; 
v_unused_3515_ = lean_ctor_get(v___x_3497_, 0);
lean_dec(v_unused_3515_);
v___x_3499_ = v___x_3497_;
v_isShared_3500_ = v_isSharedCheck_3514_;
goto v_resetjp_3498_;
}
else
{
lean_dec(v___x_3497_);
v___x_3499_ = lean_box(0);
v_isShared_3500_ = v_isSharedCheck_3514_;
goto v_resetjp_3498_;
}
v_resetjp_3498_:
{
lean_object* v___x_3501_; lean_object* v___x_3509_; lean_object* v___x_3510_; uint8_t v___x_3511_; 
v___x_3501_ = lean_box(0);
v___x_3509_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Level_isEquiv_spec__0___redArg(v___x_3490_, v_k_3493_);
lean_inc(v_v_3494_);
v___x_3510_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3510_, 0, v_v_3494_);
v___x_3511_ = l_instBEqOption_beq___at___00Lean_Level_isEquiv_spec__1(v___x_3509_, v___x_3510_);
lean_dec_ref_known(v___x_3510_, 1);
lean_dec(v___x_3509_);
if (v___x_3511_ == 0)
{
goto v___jp_3502_;
}
else
{
if (v___x_3489_ == 0)
{
lean_object* v___x_3512_; 
lean_del_object(v___x_3499_);
v___x_3512_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__11));
v_init_3491_ = v___x_3512_;
v_x_3492_ = v_r_3496_;
goto _start;
}
else
{
goto v___jp_3502_;
}
}
v___jp_3502_:
{
lean_object* v___x_3503_; lean_object* v___x_3504_; lean_object* v___x_3505_; lean_object* v___x_3507_; 
v___x_3503_ = lean_box(v___x_3489_);
v___x_3504_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3504_, 0, v___x_3503_);
v___x_3505_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3505_, 0, v___x_3504_);
lean_ctor_set(v___x_3505_, 1, v___x_3501_);
if (v_isShared_3500_ == 0)
{
lean_ctor_set_tag(v___x_3499_, 0);
lean_ctor_set(v___x_3499_, 0, v___x_3505_);
v___x_3507_ = v___x_3499_;
goto v_reusejp_3506_;
}
else
{
lean_object* v_reuseFailAlloc_3508_; 
v_reuseFailAlloc_3508_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3508_, 0, v___x_3505_);
v___x_3507_ = v_reuseFailAlloc_3508_;
goto v_reusejp_3506_;
}
v_reusejp_3506_:
{
return v___x_3507_;
}
}
}
}
}
else
{
lean_object* v___x_3516_; 
v___x_3516_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3516_, 0, v_init_3491_);
return v___x_3516_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_isEquiv_spec__2___boxed(lean_object* v___x_3517_, lean_object* v___x_3518_, lean_object* v_init_3519_, lean_object* v_x_3520_){
_start:
{
uint8_t v___x_589__boxed_3521_; lean_object* v_res_3522_; 
v___x_589__boxed_3521_ = lean_unbox(v___x_3517_);
v_res_3522_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_isEquiv_spec__2(v___x_589__boxed_3521_, v___x_3518_, v_init_3519_, v_x_3520_);
lean_dec(v_x_3520_);
lean_dec(v___x_3518_);
return v_res_3522_;
}
}
LEAN_EXPORT uint8_t lean_level_is_equiv(lean_object* v_u_3523_, lean_object* v_v_3524_){
_start:
{
lean_object* v___y_3526_; uint8_t v___x_3531_; uint8_t v___x_3532_; 
v___x_3531_ = lean_level_eq(v_u_3523_, v_v_3524_);
v___x_3532_ = 1;
if (v___x_3531_ == 0)
{
lean_object* v_un_3533_; lean_object* v_vn_3534_; uint8_t v___x_3535_; 
v_un_3533_ = l_Lean_Level_normalize(v_u_3523_);
lean_dec(v_u_3523_);
v_vn_3534_ = l_Lean_Level_normalize(v_v_3524_);
lean_dec(v_v_3524_);
v___x_3535_ = lean_level_eq(v_un_3533_, v_vn_3534_);
if (v___x_3535_ == 0)
{
lean_object* v___x_3536_; lean_object* v___x_3537_; lean_object* v___y_3543_; lean_object* v___x_3548_; lean_object* v___x_3549_; lean_object* v_a_3550_; 
v___x_3536_ = l_Lean_Level_Canonical_normalize(v_un_3533_);
v___x_3537_ = l_Lean_Level_Canonical_normalize(v_vn_3534_);
v___x_3548_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__11));
v___x_3549_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_isEquiv_spec__2(v___x_3535_, v___x_3537_, v___x_3548_, v___x_3536_);
v_a_3550_ = lean_ctor_get(v___x_3549_, 0);
lean_inc(v_a_3550_);
lean_dec_ref(v___x_3549_);
v___y_3543_ = v_a_3550_;
goto v___jp_3542_;
v___jp_3538_:
{
lean_object* v___x_3539_; lean_object* v___x_3540_; lean_object* v_a_3541_; 
v___x_3539_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__11));
v___x_3540_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_isEquiv_spec__2(v___x_3535_, v___x_3536_, v___x_3539_, v___x_3537_);
lean_dec(v___x_3537_);
lean_dec(v___x_3536_);
v_a_3541_ = lean_ctor_get(v___x_3540_, 0);
lean_inc(v_a_3541_);
lean_dec_ref(v___x_3540_);
v___y_3526_ = v_a_3541_;
goto v___jp_3525_;
}
v___jp_3542_:
{
lean_object* v_fst_3544_; 
v_fst_3544_ = lean_ctor_get(v___y_3543_, 0);
lean_inc(v_fst_3544_);
lean_dec_ref(v___y_3543_);
if (lean_obj_tag(v_fst_3544_) == 0)
{
goto v___jp_3538_;
}
else
{
lean_object* v_val_3545_; uint8_t v___x_3546_; 
v_val_3545_ = lean_ctor_get(v_fst_3544_, 0);
lean_inc(v_val_3545_);
lean_dec_ref_known(v_fst_3544_, 1);
v___x_3546_ = lean_unbox(v_val_3545_);
if (v___x_3546_ == 0)
{
uint8_t v___x_3547_; 
lean_dec(v___x_3537_);
lean_dec(v___x_3536_);
v___x_3547_ = lean_unbox(v_val_3545_);
lean_dec(v_val_3545_);
return v___x_3547_;
}
else
{
lean_dec(v_val_3545_);
goto v___jp_3538_;
}
}
}
}
else
{
lean_dec(v_vn_3534_);
lean_dec(v_un_3533_);
return v___x_3532_;
}
}
else
{
lean_dec(v_v_3524_);
lean_dec(v_u_3523_);
return v___x_3532_;
}
v___jp_3525_:
{
lean_object* v_fst_3527_; 
v_fst_3527_ = lean_ctor_get(v___y_3526_, 0);
lean_inc(v_fst_3527_);
lean_dec_ref(v___y_3526_);
if (lean_obj_tag(v_fst_3527_) == 0)
{
uint8_t v___x_3528_; 
v___x_3528_ = 1;
return v___x_3528_;
}
else
{
lean_object* v_val_3529_; uint8_t v___x_3530_; 
v_val_3529_ = lean_ctor_get(v_fst_3527_, 0);
lean_inc(v_val_3529_);
lean_dec_ref_known(v_fst_3527_, 1);
v___x_3530_ = lean_unbox(v_val_3529_);
lean_dec(v_val_3529_);
return v___x_3530_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_isEquiv___boxed(lean_object* v_u_3551_, lean_object* v_v_3552_){
_start:
{
uint8_t v_res_3553_; lean_object* v_r_3554_; 
v_res_3553_ = lean_level_is_equiv(v_u_3551_, v_v_3552_);
v_r_3554_ = lean_box(v_res_3553_);
return v_r_3554_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Level_isEquiv_spec__0(lean_object* v_00_u03b4_3555_, lean_object* v_t_3556_, lean_object* v_k_3557_){
_start:
{
lean_object* v___x_3558_; 
v___x_3558_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Level_isEquiv_spec__0___redArg(v_t_3556_, v_k_3557_);
return v___x_3558_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Level_isEquiv_spec__0___boxed(lean_object* v_00_u03b4_3559_, lean_object* v_t_3560_, lean_object* v_k_3561_){
_start:
{
lean_object* v_res_3562_; 
v_res_3562_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Level_isEquiv_spec__0(v_00_u03b4_3559_, v_t_3560_, v_k_3561_);
lean_dec(v_k_3561_);
lean_dec(v_t_3560_);
return v_res_3562_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_dec(lean_object* v_x_3563_){
_start:
{
lean_object* v_l_u2081_3565_; lean_object* v_l_u2082_3566_; 
switch(lean_obj_tag(v_x_3563_))
{
case 1:
{
lean_object* v_a_3579_; lean_object* v___x_3580_; 
v_a_3579_ = lean_ctor_get(v_x_3563_, 0);
lean_inc(v_a_3579_);
v___x_3580_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3580_, 0, v_a_3579_);
return v___x_3580_;
}
case 2:
{
lean_object* v_a_3581_; lean_object* v_a_3582_; 
v_a_3581_ = lean_ctor_get(v_x_3563_, 0);
v_a_3582_ = lean_ctor_get(v_x_3563_, 1);
v_l_u2081_3565_ = v_a_3581_;
v_l_u2082_3566_ = v_a_3582_;
goto v___jp_3564_;
}
case 3:
{
lean_object* v_a_3583_; lean_object* v_a_3584_; 
v_a_3583_ = lean_ctor_get(v_x_3563_, 0);
v_a_3584_ = lean_ctor_get(v_x_3563_, 1);
v_l_u2081_3565_ = v_a_3583_;
v_l_u2082_3566_ = v_a_3584_;
goto v___jp_3564_;
}
default: 
{
lean_object* v___x_3585_; 
v___x_3585_ = lean_box(0);
return v___x_3585_;
}
}
v___jp_3564_:
{
lean_object* v___x_3567_; 
v___x_3567_ = l_Lean_Level_dec(v_l_u2081_3565_);
if (lean_obj_tag(v___x_3567_) == 0)
{
return v___x_3567_;
}
else
{
lean_object* v_val_3568_; lean_object* v___x_3569_; 
v_val_3568_ = lean_ctor_get(v___x_3567_, 0);
lean_inc(v_val_3568_);
lean_dec_ref_known(v___x_3567_, 1);
v___x_3569_ = l_Lean_Level_dec(v_l_u2082_3566_);
if (lean_obj_tag(v___x_3569_) == 0)
{
lean_dec(v_val_3568_);
return v___x_3569_;
}
else
{
lean_object* v_val_3570_; lean_object* v___x_3572_; uint8_t v_isShared_3573_; uint8_t v_isSharedCheck_3578_; 
v_val_3570_ = lean_ctor_get(v___x_3569_, 0);
v_isSharedCheck_3578_ = !lean_is_exclusive(v___x_3569_);
if (v_isSharedCheck_3578_ == 0)
{
v___x_3572_ = v___x_3569_;
v_isShared_3573_ = v_isSharedCheck_3578_;
goto v_resetjp_3571_;
}
else
{
lean_inc(v_val_3570_);
lean_dec(v___x_3569_);
v___x_3572_ = lean_box(0);
v_isShared_3573_ = v_isSharedCheck_3578_;
goto v_resetjp_3571_;
}
v_resetjp_3571_:
{
lean_object* v___x_3574_; lean_object* v___x_3576_; 
v___x_3574_ = l_Lean_Level_max___override(v_val_3568_, v_val_3570_);
if (v_isShared_3573_ == 0)
{
lean_ctor_set(v___x_3572_, 0, v___x_3574_);
v___x_3576_ = v___x_3572_;
goto v_reusejp_3575_;
}
else
{
lean_object* v_reuseFailAlloc_3577_; 
v_reuseFailAlloc_3577_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3577_, 0, v___x_3574_);
v___x_3576_ = v_reuseFailAlloc_3577_;
goto v_reusejp_3575_;
}
v_reusejp_3575_:
{
return v___x_3576_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_dec___boxed(lean_object* v_x_3586_){
_start:
{
lean_object* v_res_3587_; 
v_res_3587_ = l_Lean_Level_dec(v_x_3586_);
lean_dec(v_x_3586_);
return v_res_3587_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_ctorIdx___impl(lean_object* v_x_3588_){
_start:
{
lean_object* v___x_3589_; 
v___x_3589_ = lean_obj_tag_nat(v_x_3588_);
return v___x_3589_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_ctorIdx___impl___boxed(lean_object* v_x_3590_){
_start:
{
lean_object* v_res_3591_; 
v_res_3591_ = l_Lean_Level_PP_Result_ctorIdx___impl(v_x_3590_);
lean_dec_ref(v_x_3590_);
return v_res_3591_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_ctorElim___redArg(lean_object* v_t_3592_, lean_object* v_k_3593_){
_start:
{
if (lean_obj_tag(v_t_3592_) == 2)
{
lean_object* v_a_3594_; lean_object* v_a_3595_; lean_object* v___x_3596_; 
v_a_3594_ = lean_ctor_get(v_t_3592_, 0);
lean_inc_ref(v_a_3594_);
v_a_3595_ = lean_ctor_get(v_t_3592_, 1);
lean_inc(v_a_3595_);
lean_dec_ref_known(v_t_3592_, 2);
v___x_3596_ = lean_apply_2(v_k_3593_, v_a_3594_, v_a_3595_);
return v___x_3596_;
}
else
{
lean_object* v_a_3597_; lean_object* v___x_3598_; 
v_a_3597_ = lean_ctor_get(v_t_3592_, 0);
lean_inc(v_a_3597_);
lean_dec_ref(v_t_3592_);
v___x_3598_ = lean_apply_1(v_k_3593_, v_a_3597_);
return v___x_3598_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_ctorElim(lean_object* v_motive__1_3599_, lean_object* v_ctorIdx_3600_, lean_object* v_t_3601_, lean_object* v_h_3602_, lean_object* v_k_3603_){
_start:
{
lean_object* v___x_3604_; 
v___x_3604_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3601_, v_k_3603_);
return v___x_3604_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_ctorElim___boxed(lean_object* v_motive__1_3605_, lean_object* v_ctorIdx_3606_, lean_object* v_t_3607_, lean_object* v_h_3608_, lean_object* v_k_3609_){
_start:
{
lean_object* v_res_3610_; 
v_res_3610_ = l_Lean_Level_PP_Result_ctorElim(v_motive__1_3605_, v_ctorIdx_3606_, v_t_3607_, v_h_3608_, v_k_3609_);
lean_dec(v_ctorIdx_3606_);
return v_res_3610_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_leaf_elim___redArg(lean_object* v_t_3611_, lean_object* v_leaf_3612_){
_start:
{
lean_object* v___x_3613_; 
v___x_3613_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3611_, v_leaf_3612_);
return v___x_3613_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_leaf_elim(lean_object* v_motive__1_3614_, lean_object* v_t_3615_, lean_object* v_h_3616_, lean_object* v_leaf_3617_){
_start:
{
lean_object* v___x_3618_; 
v___x_3618_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3615_, v_leaf_3617_);
return v___x_3618_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_num_elim___redArg(lean_object* v_t_3619_, lean_object* v_num_3620_){
_start:
{
lean_object* v___x_3621_; 
v___x_3621_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3619_, v_num_3620_);
return v___x_3621_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_num_elim(lean_object* v_motive__1_3622_, lean_object* v_t_3623_, lean_object* v_h_3624_, lean_object* v_num_3625_){
_start:
{
lean_object* v___x_3626_; 
v___x_3626_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3623_, v_num_3625_);
return v___x_3626_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_offset_elim___redArg(lean_object* v_t_3627_, lean_object* v_offset_3628_){
_start:
{
lean_object* v___x_3629_; 
v___x_3629_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3627_, v_offset_3628_);
return v___x_3629_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_offset_elim(lean_object* v_motive__1_3630_, lean_object* v_t_3631_, lean_object* v_h_3632_, lean_object* v_offset_3633_){
_start:
{
lean_object* v___x_3634_; 
v___x_3634_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3631_, v_offset_3633_);
return v___x_3634_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_maxNode_elim___redArg(lean_object* v_t_3635_, lean_object* v_maxNode_3636_){
_start:
{
lean_object* v___x_3637_; 
v___x_3637_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3635_, v_maxNode_3636_);
return v___x_3637_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_maxNode_elim(lean_object* v_motive__1_3638_, lean_object* v_t_3639_, lean_object* v_h_3640_, lean_object* v_maxNode_3641_){
_start:
{
lean_object* v___x_3642_; 
v___x_3642_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3639_, v_maxNode_3641_);
return v___x_3642_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_imaxNode_elim___redArg(lean_object* v_t_3643_, lean_object* v_imaxNode_3644_){
_start:
{
lean_object* v___x_3645_; 
v___x_3645_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3643_, v_imaxNode_3644_);
return v___x_3645_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_imaxNode_elim(lean_object* v_motive__1_3646_, lean_object* v_t_3647_, lean_object* v_h_3648_, lean_object* v_imaxNode_3649_){
_start:
{
lean_object* v___x_3650_; 
v___x_3650_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3647_, v_imaxNode_3649_);
return v___x_3650_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_succ(lean_object* v_x_3651_){
_start:
{
switch(lean_obj_tag(v_x_3651_))
{
case 2:
{
lean_object* v_a_3652_; lean_object* v_a_3653_; lean_object* v___x_3655_; uint8_t v_isShared_3656_; uint8_t v_isSharedCheck_3662_; 
v_a_3652_ = lean_ctor_get(v_x_3651_, 0);
v_a_3653_ = lean_ctor_get(v_x_3651_, 1);
v_isSharedCheck_3662_ = !lean_is_exclusive(v_x_3651_);
if (v_isSharedCheck_3662_ == 0)
{
v___x_3655_ = v_x_3651_;
v_isShared_3656_ = v_isSharedCheck_3662_;
goto v_resetjp_3654_;
}
else
{
lean_inc(v_a_3653_);
lean_inc(v_a_3652_);
lean_dec(v_x_3651_);
v___x_3655_ = lean_box(0);
v_isShared_3656_ = v_isSharedCheck_3662_;
goto v_resetjp_3654_;
}
v_resetjp_3654_:
{
lean_object* v___x_3657_; lean_object* v___x_3658_; lean_object* v___x_3660_; 
v___x_3657_ = lean_unsigned_to_nat(1u);
v___x_3658_ = lean_nat_add(v_a_3653_, v___x_3657_);
lean_dec(v_a_3653_);
if (v_isShared_3656_ == 0)
{
lean_ctor_set(v___x_3655_, 1, v___x_3658_);
v___x_3660_ = v___x_3655_;
goto v_reusejp_3659_;
}
else
{
lean_object* v_reuseFailAlloc_3661_; 
v_reuseFailAlloc_3661_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3661_, 0, v_a_3652_);
lean_ctor_set(v_reuseFailAlloc_3661_, 1, v___x_3658_);
v___x_3660_ = v_reuseFailAlloc_3661_;
goto v_reusejp_3659_;
}
v_reusejp_3659_:
{
return v___x_3660_;
}
}
}
case 1:
{
lean_object* v_a_3663_; lean_object* v___x_3665_; uint8_t v_isShared_3666_; uint8_t v_isSharedCheck_3672_; 
v_a_3663_ = lean_ctor_get(v_x_3651_, 0);
v_isSharedCheck_3672_ = !lean_is_exclusive(v_x_3651_);
if (v_isSharedCheck_3672_ == 0)
{
v___x_3665_ = v_x_3651_;
v_isShared_3666_ = v_isSharedCheck_3672_;
goto v_resetjp_3664_;
}
else
{
lean_inc(v_a_3663_);
lean_dec(v_x_3651_);
v___x_3665_ = lean_box(0);
v_isShared_3666_ = v_isSharedCheck_3672_;
goto v_resetjp_3664_;
}
v_resetjp_3664_:
{
lean_object* v___x_3667_; lean_object* v___x_3668_; lean_object* v___x_3670_; 
v___x_3667_ = lean_unsigned_to_nat(1u);
v___x_3668_ = lean_nat_add(v_a_3663_, v___x_3667_);
lean_dec(v_a_3663_);
if (v_isShared_3666_ == 0)
{
lean_ctor_set(v___x_3665_, 0, v___x_3668_);
v___x_3670_ = v___x_3665_;
goto v_reusejp_3669_;
}
else
{
lean_object* v_reuseFailAlloc_3671_; 
v_reuseFailAlloc_3671_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3671_, 0, v___x_3668_);
v___x_3670_ = v_reuseFailAlloc_3671_;
goto v_reusejp_3669_;
}
v_reusejp_3669_:
{
return v___x_3670_;
}
}
}
default: 
{
lean_object* v___x_3673_; lean_object* v___x_3674_; 
v___x_3673_ = lean_unsigned_to_nat(1u);
v___x_3674_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3674_, 0, v_x_3651_);
lean_ctor_set(v___x_3674_, 1, v___x_3673_);
return v___x_3674_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_max(lean_object* v_x_3675_, lean_object* v_x_3676_){
_start:
{
if (lean_obj_tag(v_x_3676_) == 3)
{
lean_object* v_a_3677_; lean_object* v___x_3679_; uint8_t v_isShared_3680_; uint8_t v_isSharedCheck_3685_; 
v_a_3677_ = lean_ctor_get(v_x_3676_, 0);
v_isSharedCheck_3685_ = !lean_is_exclusive(v_x_3676_);
if (v_isSharedCheck_3685_ == 0)
{
v___x_3679_ = v_x_3676_;
v_isShared_3680_ = v_isSharedCheck_3685_;
goto v_resetjp_3678_;
}
else
{
lean_inc(v_a_3677_);
lean_dec(v_x_3676_);
v___x_3679_ = lean_box(0);
v_isShared_3680_ = v_isSharedCheck_3685_;
goto v_resetjp_3678_;
}
v_resetjp_3678_:
{
lean_object* v___x_3681_; lean_object* v___x_3683_; 
v___x_3681_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3681_, 0, v_x_3675_);
lean_ctor_set(v___x_3681_, 1, v_a_3677_);
if (v_isShared_3680_ == 0)
{
lean_ctor_set(v___x_3679_, 0, v___x_3681_);
v___x_3683_ = v___x_3679_;
goto v_reusejp_3682_;
}
else
{
lean_object* v_reuseFailAlloc_3684_; 
v_reuseFailAlloc_3684_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3684_, 0, v___x_3681_);
v___x_3683_ = v_reuseFailAlloc_3684_;
goto v_reusejp_3682_;
}
v_reusejp_3682_:
{
return v___x_3683_;
}
}
}
else
{
lean_object* v___x_3686_; lean_object* v___x_3687_; lean_object* v___x_3688_; lean_object* v___x_3689_; 
v___x_3686_ = lean_box(0);
v___x_3687_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3687_, 0, v_x_3676_);
lean_ctor_set(v___x_3687_, 1, v___x_3686_);
v___x_3688_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3688_, 0, v_x_3675_);
lean_ctor_set(v___x_3688_, 1, v___x_3687_);
v___x_3689_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3689_, 0, v___x_3688_);
return v___x_3689_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_imax(lean_object* v_x_3690_, lean_object* v_x_3691_){
_start:
{
if (lean_obj_tag(v_x_3691_) == 4)
{
lean_object* v_a_3692_; lean_object* v___x_3694_; uint8_t v_isShared_3695_; uint8_t v_isSharedCheck_3700_; 
v_a_3692_ = lean_ctor_get(v_x_3691_, 0);
v_isSharedCheck_3700_ = !lean_is_exclusive(v_x_3691_);
if (v_isSharedCheck_3700_ == 0)
{
v___x_3694_ = v_x_3691_;
v_isShared_3695_ = v_isSharedCheck_3700_;
goto v_resetjp_3693_;
}
else
{
lean_inc(v_a_3692_);
lean_dec(v_x_3691_);
v___x_3694_ = lean_box(0);
v_isShared_3695_ = v_isSharedCheck_3700_;
goto v_resetjp_3693_;
}
v_resetjp_3693_:
{
lean_object* v___x_3696_; lean_object* v___x_3698_; 
v___x_3696_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3696_, 0, v_x_3690_);
lean_ctor_set(v___x_3696_, 1, v_a_3692_);
if (v_isShared_3695_ == 0)
{
lean_ctor_set(v___x_3694_, 0, v___x_3696_);
v___x_3698_ = v___x_3694_;
goto v_reusejp_3697_;
}
else
{
lean_object* v_reuseFailAlloc_3699_; 
v_reuseFailAlloc_3699_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3699_, 0, v___x_3696_);
v___x_3698_ = v_reuseFailAlloc_3699_;
goto v_reusejp_3697_;
}
v_reusejp_3697_:
{
return v___x_3698_;
}
}
}
else
{
lean_object* v___x_3701_; lean_object* v___x_3702_; lean_object* v___x_3703_; lean_object* v___x_3704_; 
v___x_3701_ = lean_box(0);
v___x_3702_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3702_, 0, v_x_3691_);
lean_ctor_set(v___x_3702_, 1, v___x_3701_);
v___x_3703_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3703_, 0, v_x_3690_);
lean_ctor_set(v___x_3703_, 1, v___x_3702_);
v___x_3704_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_3704_, 0, v___x_3703_);
return v___x_3704_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_toResult(lean_object* v_l_3723_, lean_object* v_a_3724_){
_start:
{
switch(lean_obj_tag(v_l_3723_))
{
case 0:
{
lean_object* v___x_3725_; 
v___x_3725_ = ((lean_object*)(l_Lean_Level_PP_toResult___closed__0));
return v___x_3725_;
}
case 1:
{
lean_object* v_a_3726_; lean_object* v___x_3727_; lean_object* v___x_3728_; 
v_a_3726_ = lean_ctor_get(v_l_3723_, 0);
lean_inc(v_a_3726_);
lean_dec_ref_known(v_l_3723_, 1);
v___x_3727_ = l_Lean_Level_PP_toResult(v_a_3726_, v_a_3724_);
v___x_3728_ = l_Lean_Level_PP_Result_succ(v___x_3727_);
return v___x_3728_;
}
case 2:
{
lean_object* v_a_3729_; lean_object* v_a_3730_; lean_object* v___x_3731_; lean_object* v___x_3732_; lean_object* v___x_3733_; 
v_a_3729_ = lean_ctor_get(v_l_3723_, 0);
lean_inc(v_a_3729_);
v_a_3730_ = lean_ctor_get(v_l_3723_, 1);
lean_inc(v_a_3730_);
lean_dec_ref_known(v_l_3723_, 2);
v___x_3731_ = l_Lean_Level_PP_toResult(v_a_3729_, v_a_3724_);
v___x_3732_ = l_Lean_Level_PP_toResult(v_a_3730_, v_a_3724_);
v___x_3733_ = l_Lean_Level_PP_Result_max(v___x_3731_, v___x_3732_);
return v___x_3733_;
}
case 3:
{
lean_object* v_a_3734_; lean_object* v_a_3735_; lean_object* v___x_3736_; lean_object* v___x_3737_; lean_object* v___x_3738_; 
v_a_3734_ = lean_ctor_get(v_l_3723_, 0);
lean_inc(v_a_3734_);
v_a_3735_ = lean_ctor_get(v_l_3723_, 1);
lean_inc(v_a_3735_);
lean_dec_ref_known(v_l_3723_, 2);
v___x_3736_ = l_Lean_Level_PP_toResult(v_a_3734_, v_a_3724_);
v___x_3737_ = l_Lean_Level_PP_toResult(v_a_3735_, v_a_3724_);
v___x_3738_ = l_Lean_Level_PP_Result_imax(v___x_3736_, v___x_3737_);
return v___x_3738_;
}
case 4:
{
lean_object* v_a_3739_; lean_object* v___x_3740_; 
v_a_3739_ = lean_ctor_get(v_l_3723_, 0);
lean_inc(v_a_3739_);
lean_dec_ref_known(v_l_3723_, 1);
v___x_3740_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3740_, 0, v_a_3739_);
return v___x_3740_;
}
default: 
{
uint8_t v_mvars_3741_; 
v_mvars_3741_ = lean_ctor_get_uint8(v_a_3724_, sizeof(void*)*1);
if (v_mvars_3741_ == 0)
{
lean_object* v___x_3742_; 
lean_dec_ref_known(v_l_3723_, 1);
v___x_3742_ = ((lean_object*)(l_Lean_Level_PP_toResult___closed__3));
return v___x_3742_;
}
else
{
lean_object* v_a_3743_; lean_object* v_lIndex_x3f_3744_; lean_object* v___x_3745_; 
v_a_3743_ = lean_ctor_get(v_l_3723_, 0);
lean_inc_n(v_a_3743_, 2);
lean_dec_ref_known(v_l_3723_, 1);
v_lIndex_x3f_3744_ = lean_ctor_get(v_a_3724_, 0);
lean_inc_ref(v_lIndex_x3f_3744_);
v___x_3745_ = lean_apply_1(v_lIndex_x3f_3744_, v_a_3743_);
if (lean_obj_tag(v___x_3745_) == 1)
{
lean_object* v_val_3746_; lean_object* v___x_3748_; uint8_t v_isShared_3749_; uint8_t v_isSharedCheck_3757_; 
lean_dec(v_a_3743_);
v_val_3746_ = lean_ctor_get(v___x_3745_, 0);
v_isSharedCheck_3757_ = !lean_is_exclusive(v___x_3745_);
if (v_isSharedCheck_3757_ == 0)
{
v___x_3748_ = v___x_3745_;
v_isShared_3749_ = v_isSharedCheck_3757_;
goto v_resetjp_3747_;
}
else
{
lean_inc(v_val_3746_);
lean_dec(v___x_3745_);
v___x_3748_ = lean_box(0);
v_isShared_3749_ = v_isSharedCheck_3757_;
goto v_resetjp_3747_;
}
v_resetjp_3747_:
{
lean_object* v___x_3750_; lean_object* v___x_3751_; lean_object* v___x_3752_; lean_object* v___x_3753_; lean_object* v___x_3755_; 
v___x_3750_ = ((lean_object*)(l_Lean_Level_PP_toResult___closed__5));
v___x_3751_ = lean_unsigned_to_nat(1u);
v___x_3752_ = lean_nat_add(v_val_3746_, v___x_3751_);
lean_dec(v_val_3746_);
v___x_3753_ = l_Lean_Name_num___override(v___x_3750_, v___x_3752_);
if (v_isShared_3749_ == 0)
{
lean_ctor_set_tag(v___x_3748_, 0);
lean_ctor_set(v___x_3748_, 0, v___x_3753_);
v___x_3755_ = v___x_3748_;
goto v_reusejp_3754_;
}
else
{
lean_object* v_reuseFailAlloc_3756_; 
v_reuseFailAlloc_3756_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3756_, 0, v___x_3753_);
v___x_3755_ = v_reuseFailAlloc_3756_;
goto v_reusejp_3754_;
}
v_reusejp_3754_:
{
return v___x_3755_;
}
}
}
else
{
lean_object* v___x_3758_; lean_object* v___x_3759_; lean_object* v___x_3760_; lean_object* v___x_3761_; 
lean_dec(v___x_3745_);
v___x_3758_ = ((lean_object*)(l_Lean_Level_PP_toResult___closed__7));
v___x_3759_ = ((lean_object*)(l_Lean_Level_PP_toResult___closed__9));
v___x_3760_ = l_Lean_Name_replacePrefix(v_a_3743_, v___x_3758_, v___x_3759_);
v___x_3761_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3761_, 0, v___x_3760_);
return v___x_3761_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_toResult___boxed(lean_object* v_l_3762_, lean_object* v_a_3763_){
_start:
{
lean_object* v_res_3764_; 
v_res_3764_ = l_Lean_Level_PP_toResult(v_l_3762_, v_a_3763_);
lean_dec_ref(v_a_3763_);
return v_res_3764_;
}
}
static lean_object* _init_l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__1(void){
_start:
{
lean_object* v___x_3766_; lean_object* v___x_3767_; 
v___x_3766_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__0));
v___x_3767_ = lean_string_length(v___x_3766_);
return v___x_3767_;
}
}
static lean_object* _init_l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__2(void){
_start:
{
lean_object* v___x_3768_; lean_object* v___x_3769_; 
v___x_3768_ = lean_obj_once(&l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__1, &l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__1_once, _init_l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__1);
v___x_3769_ = lean_nat_to_int(v___x_3768_);
return v___x_3769_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse(lean_object* v_x_3774_, uint8_t v_x_3775_){
_start:
{
if (v_x_3775_ == 0)
{
lean_object* v___x_3776_; lean_object* v___x_3777_; lean_object* v___x_3778_; lean_object* v___x_3779_; lean_object* v___x_3780_; lean_object* v___x_3781_; uint8_t v___x_3782_; lean_object* v___x_3783_; 
v___x_3776_ = lean_obj_once(&l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__2, &l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__2_once, _init_l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__2);
v___x_3777_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__3));
v___x_3778_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3778_, 0, v___x_3777_);
lean_ctor_set(v___x_3778_, 1, v_x_3774_);
v___x_3779_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__4));
v___x_3780_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3780_, 0, v___x_3778_);
lean_ctor_set(v___x_3780_, 1, v___x_3779_);
v___x_3781_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3781_, 0, v___x_3776_);
lean_ctor_set(v___x_3781_, 1, v___x_3780_);
v___x_3782_ = 0;
v___x_3783_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3783_, 0, v___x_3781_);
lean_ctor_set_uint8(v___x_3783_, sizeof(void*)*1, v___x_3782_);
return v___x_3783_;
}
else
{
return v_x_3774_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___boxed(lean_object* v_x_3784_, lean_object* v_x_3785_){
_start:
{
uint8_t v_x_57__boxed_3786_; lean_object* v_res_3787_; 
v_x_57__boxed_3786_ = lean_unbox(v_x_3785_);
v_res_3787_ = l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse(v_x_3784_, v_x_57__boxed_3786_);
return v_res_3787_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_format(lean_object* v_x_3797_, uint8_t v_x_3798_){
_start:
{
switch(lean_obj_tag(v_x_3797_))
{
case 0:
{
lean_object* v_a_3799_; lean_object* v___x_3801_; uint8_t v_isShared_3802_; uint8_t v_isSharedCheck_3808_; 
v_a_3799_ = lean_ctor_get(v_x_3797_, 0);
v_isSharedCheck_3808_ = !lean_is_exclusive(v_x_3797_);
if (v_isSharedCheck_3808_ == 0)
{
v___x_3801_ = v_x_3797_;
v_isShared_3802_ = v_isSharedCheck_3808_;
goto v_resetjp_3800_;
}
else
{
lean_inc(v_a_3799_);
lean_dec(v_x_3797_);
v___x_3801_ = lean_box(0);
v_isShared_3802_ = v_isSharedCheck_3808_;
goto v_resetjp_3800_;
}
v_resetjp_3800_:
{
uint8_t v___x_3803_; lean_object* v___x_3804_; lean_object* v___x_3806_; 
v___x_3803_ = 1;
v___x_3804_ = l_Lean_Name_toString(v_a_3799_, v___x_3803_);
if (v_isShared_3802_ == 0)
{
lean_ctor_set_tag(v___x_3801_, 3);
lean_ctor_set(v___x_3801_, 0, v___x_3804_);
v___x_3806_ = v___x_3801_;
goto v_reusejp_3805_;
}
else
{
lean_object* v_reuseFailAlloc_3807_; 
v_reuseFailAlloc_3807_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3807_, 0, v___x_3804_);
v___x_3806_ = v_reuseFailAlloc_3807_;
goto v_reusejp_3805_;
}
v_reusejp_3805_:
{
return v___x_3806_;
}
}
}
case 1:
{
lean_object* v_a_3809_; lean_object* v___x_3811_; uint8_t v_isShared_3812_; uint8_t v_isSharedCheck_3817_; 
v_a_3809_ = lean_ctor_get(v_x_3797_, 0);
v_isSharedCheck_3817_ = !lean_is_exclusive(v_x_3797_);
if (v_isSharedCheck_3817_ == 0)
{
v___x_3811_ = v_x_3797_;
v_isShared_3812_ = v_isSharedCheck_3817_;
goto v_resetjp_3810_;
}
else
{
lean_inc(v_a_3809_);
lean_dec(v_x_3797_);
v___x_3811_ = lean_box(0);
v_isShared_3812_ = v_isSharedCheck_3817_;
goto v_resetjp_3810_;
}
v_resetjp_3810_:
{
lean_object* v___x_3813_; lean_object* v___x_3815_; 
v___x_3813_ = l_Nat_reprFast(v_a_3809_);
lean_dec(v_a_3809_);
if (v_isShared_3812_ == 0)
{
lean_ctor_set_tag(v___x_3811_, 3);
lean_ctor_set(v___x_3811_, 0, v___x_3813_);
v___x_3815_ = v___x_3811_;
goto v_reusejp_3814_;
}
else
{
lean_object* v_reuseFailAlloc_3816_; 
v_reuseFailAlloc_3816_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3816_, 0, v___x_3813_);
v___x_3815_ = v_reuseFailAlloc_3816_;
goto v_reusejp_3814_;
}
v_reusejp_3814_:
{
return v___x_3815_;
}
}
}
case 2:
{
lean_object* v_a_3818_; lean_object* v_a_3819_; lean_object* v___x_3821_; uint8_t v_isShared_3822_; uint8_t v_isSharedCheck_3838_; 
v_a_3818_ = lean_ctor_get(v_x_3797_, 0);
v_a_3819_ = lean_ctor_get(v_x_3797_, 1);
v_isSharedCheck_3838_ = !lean_is_exclusive(v_x_3797_);
if (v_isSharedCheck_3838_ == 0)
{
v___x_3821_ = v_x_3797_;
v_isShared_3822_ = v_isSharedCheck_3838_;
goto v_resetjp_3820_;
}
else
{
lean_inc(v_a_3819_);
lean_inc(v_a_3818_);
lean_dec(v_x_3797_);
v___x_3821_ = lean_box(0);
v_isShared_3822_ = v_isSharedCheck_3838_;
goto v_resetjp_3820_;
}
v_resetjp_3820_:
{
lean_object* v_zero_3823_; uint8_t v_isZero_3824_; 
v_zero_3823_ = lean_unsigned_to_nat(0u);
v_isZero_3824_ = lean_nat_dec_eq(v_a_3819_, v_zero_3823_);
if (v_isZero_3824_ == 1)
{
lean_del_object(v___x_3821_);
lean_dec(v_a_3819_);
v_x_3797_ = v_a_3818_;
goto _start;
}
else
{
lean_object* v_one_3826_; lean_object* v_n_3827_; lean_object* v_f_x27_3828_; lean_object* v___x_3829_; lean_object* v___x_3831_; 
v_one_3826_ = lean_unsigned_to_nat(1u);
v_n_3827_ = lean_nat_sub(v_a_3819_, v_one_3826_);
lean_dec(v_a_3819_);
v_f_x27_3828_ = l_Lean_Level_PP_Result_format(v_a_3818_, v_isZero_3824_);
v___x_3829_ = ((lean_object*)(l_Lean_Level_PP_Result_format___closed__1));
if (v_isShared_3822_ == 0)
{
lean_ctor_set_tag(v___x_3821_, 5);
lean_ctor_set(v___x_3821_, 1, v___x_3829_);
lean_ctor_set(v___x_3821_, 0, v_f_x27_3828_);
v___x_3831_ = v___x_3821_;
goto v_reusejp_3830_;
}
else
{
lean_object* v_reuseFailAlloc_3837_; 
v_reuseFailAlloc_3837_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3837_, 0, v_f_x27_3828_);
lean_ctor_set(v_reuseFailAlloc_3837_, 1, v___x_3829_);
v___x_3831_ = v_reuseFailAlloc_3837_;
goto v_reusejp_3830_;
}
v_reusejp_3830_:
{
lean_object* v___x_3832_; lean_object* v___x_3833_; lean_object* v___x_3834_; lean_object* v___x_3835_; lean_object* v___x_3836_; 
v___x_3832_ = lean_nat_add(v_n_3827_, v_one_3826_);
lean_dec(v_n_3827_);
v___x_3833_ = l_Nat_reprFast(v___x_3832_);
lean_dec(v___x_3832_);
v___x_3834_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3834_, 0, v___x_3833_);
v___x_3835_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3835_, 0, v___x_3831_);
lean_ctor_set(v___x_3835_, 1, v___x_3834_);
v___x_3836_ = l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse(v___x_3835_, v_x_3798_);
return v___x_3836_;
}
}
}
}
case 3:
{
lean_object* v_a_3839_; lean_object* v___x_3840_; lean_object* v___x_3841_; lean_object* v___x_3842_; uint8_t v___x_3843_; lean_object* v___x_3844_; lean_object* v___x_3845_; 
v_a_3839_ = lean_ctor_get(v_x_3797_, 0);
lean_inc(v_a_3839_);
lean_dec_ref_known(v_x_3797_, 1);
v___x_3840_ = ((lean_object*)(l_Lean_Level_PP_Result_format___closed__3));
v___x_3841_ = l___private_Lean_Level_0__Lean_Level_PP_Result_formatLst(v_a_3839_);
v___x_3842_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3842_, 0, v___x_3840_);
lean_ctor_set(v___x_3842_, 1, v___x_3841_);
v___x_3843_ = 0;
v___x_3844_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3844_, 0, v___x_3842_);
lean_ctor_set_uint8(v___x_3844_, sizeof(void*)*1, v___x_3843_);
v___x_3845_ = l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse(v___x_3844_, v_x_3798_);
return v___x_3845_;
}
default: 
{
lean_object* v_a_3846_; lean_object* v___x_3847_; lean_object* v___x_3848_; lean_object* v___x_3849_; uint8_t v___x_3850_; lean_object* v___x_3851_; lean_object* v___x_3852_; 
v_a_3846_ = lean_ctor_get(v_x_3797_, 0);
lean_inc(v_a_3846_);
lean_dec_ref_known(v_x_3797_, 1);
v___x_3847_ = ((lean_object*)(l_Lean_Level_PP_Result_format___closed__5));
v___x_3848_ = l___private_Lean_Level_0__Lean_Level_PP_Result_formatLst(v_a_3846_);
v___x_3849_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3849_, 0, v___x_3847_);
lean_ctor_set(v___x_3849_, 1, v___x_3848_);
v___x_3850_ = 0;
v___x_3851_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3851_, 0, v___x_3849_);
lean_ctor_set_uint8(v___x_3851_, sizeof(void*)*1, v___x_3850_);
v___x_3852_ = l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse(v___x_3851_, v_x_3798_);
return v___x_3852_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_PP_Result_formatLst(lean_object* v_x_3853_){
_start:
{
if (lean_obj_tag(v_x_3853_) == 0)
{
lean_object* v___x_3854_; 
v___x_3854_ = lean_box(0);
return v___x_3854_;
}
else
{
lean_object* v_head_3855_; lean_object* v_tail_3856_; lean_object* v___x_3858_; uint8_t v_isShared_3859_; uint8_t v_isSharedCheck_3868_; 
v_head_3855_ = lean_ctor_get(v_x_3853_, 0);
v_tail_3856_ = lean_ctor_get(v_x_3853_, 1);
v_isSharedCheck_3868_ = !lean_is_exclusive(v_x_3853_);
if (v_isSharedCheck_3868_ == 0)
{
v___x_3858_ = v_x_3853_;
v_isShared_3859_ = v_isSharedCheck_3868_;
goto v_resetjp_3857_;
}
else
{
lean_inc(v_tail_3856_);
lean_inc(v_head_3855_);
lean_dec(v_x_3853_);
v___x_3858_ = lean_box(0);
v_isShared_3859_ = v_isSharedCheck_3868_;
goto v_resetjp_3857_;
}
v_resetjp_3857_:
{
lean_object* v___x_3860_; uint8_t v___x_3861_; lean_object* v___x_3862_; lean_object* v___x_3864_; 
v___x_3860_ = lean_box(1);
v___x_3861_ = 0;
v___x_3862_ = l_Lean_Level_PP_Result_format(v_head_3855_, v___x_3861_);
if (v_isShared_3859_ == 0)
{
lean_ctor_set_tag(v___x_3858_, 5);
lean_ctor_set(v___x_3858_, 1, v___x_3862_);
lean_ctor_set(v___x_3858_, 0, v___x_3860_);
v___x_3864_ = v___x_3858_;
goto v_reusejp_3863_;
}
else
{
lean_object* v_reuseFailAlloc_3867_; 
v_reuseFailAlloc_3867_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3867_, 0, v___x_3860_);
lean_ctor_set(v_reuseFailAlloc_3867_, 1, v___x_3862_);
v___x_3864_ = v_reuseFailAlloc_3867_;
goto v_reusejp_3863_;
}
v_reusejp_3863_:
{
lean_object* v___x_3865_; lean_object* v___x_3866_; 
v___x_3865_ = l___private_Lean_Level_0__Lean_Level_PP_Result_formatLst(v_tail_3856_);
v___x_3866_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3866_, 0, v___x_3864_);
lean_ctor_set(v___x_3866_, 1, v___x_3865_);
return v___x_3866_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_format___boxed(lean_object* v_x_3869_, lean_object* v_x_3870_){
_start:
{
uint8_t v_x_270__boxed_3871_; lean_object* v_res_3872_; 
v_x_270__boxed_3871_ = lean_unbox(v_x_3870_);
v_res_3872_ = l_Lean_Level_PP_Result_format(v_x_3869_, v_x_270__boxed_3871_);
return v_res_3872_;
}
}
static lean_object* _init_l_Lean_Level_PP_Result_quote___closed__0(void){
_start:
{
uint8_t v___x_3873_; lean_object* v___x_3874_; lean_object* v___x_3875_; 
v___x_3873_ = 0;
v___x_3874_ = lean_box(0);
v___x_3875_ = l_Lean_SourceInfo_fromRef(v___x_3874_, v___x_3873_);
return v___x_3875_;
}
}
static lean_object* _init_l_Lean_Level_PP_Result_quote___closed__6(void){
_start:
{
lean_object* v___x_3885_; lean_object* v___x_3886_; lean_object* v___x_3887_; 
v___x_3885_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__0));
v___x_3886_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__0, &l_Lean_Level_PP_Result_quote___closed__0_once, _init_l_Lean_Level_PP_Result_quote___closed__0);
v___x_3887_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3887_, 0, v___x_3886_);
lean_ctor_set(v___x_3887_, 1, v___x_3885_);
return v___x_3887_;
}
}
static lean_object* _init_l_Lean_Level_PP_Result_quote___closed__7(void){
_start:
{
lean_object* v___x_3888_; lean_object* v___x_3889_; lean_object* v___x_3890_; 
v___x_3888_ = ((lean_object*)(l_Lean_instReprData___lam__0___closed__2));
v___x_3889_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__0, &l_Lean_Level_PP_Result_quote___closed__0_once, _init_l_Lean_Level_PP_Result_quote___closed__0);
v___x_3890_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3890_, 0, v___x_3889_);
lean_ctor_set(v___x_3890_, 1, v___x_3888_);
return v___x_3890_;
}
}
static lean_object* _init_l_Lean_Level_PP_Result_quote___closed__12(void){
_start:
{
lean_object* v___x_3903_; lean_object* v___x_3904_; lean_object* v___x_3905_; 
v___x_3903_ = ((lean_object*)(l_Lean_Level_PP_Result_format___closed__2));
v___x_3904_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__0, &l_Lean_Level_PP_Result_quote___closed__0_once, _init_l_Lean_Level_PP_Result_quote___closed__0);
v___x_3905_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3905_, 0, v___x_3904_);
lean_ctor_set(v___x_3905_, 1, v___x_3903_);
return v___x_3905_;
}
}
static lean_object* _init_l_Lean_Level_PP_Result_quote___closed__15(void){
_start:
{
lean_object* v___x_3909_; 
v___x_3909_ = l_Array_mkArray0___redArg();
return v___x_3909_;
}
}
static lean_object* _init_l_Lean_Level_PP_Result_quote___closed__17(void){
_start:
{
lean_object* v___x_3915_; lean_object* v___x_3916_; lean_object* v___x_3917_; 
v___x_3915_ = ((lean_object*)(l_Lean_Level_PP_Result_format___closed__4));
v___x_3916_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__0, &l_Lean_Level_PP_Result_quote___closed__0_once, _init_l_Lean_Level_PP_Result_quote___closed__0);
v___x_3917_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3917_, 0, v___x_3916_);
lean_ctor_set(v___x_3917_, 1, v___x_3915_);
return v___x_3917_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_quote(lean_object* v_r_3918_, lean_object* v_prec_3919_){
_start:
{
lean_object* v_s_3921_; 
switch(lean_obj_tag(v_r_3918_))
{
case 0:
{
lean_object* v_a_3929_; lean_object* v___x_3930_; 
v_a_3929_ = lean_ctor_get(v_r_3918_, 0);
lean_inc(v_a_3929_);
lean_dec_ref_known(v_r_3918_, 1);
v___x_3930_ = l_Lean_mkIdent(v_a_3929_);
return v___x_3930_;
}
case 1:
{
lean_object* v_a_3931_; lean_object* v___x_3932_; lean_object* v___x_3933_; lean_object* v___x_3934_; 
v_a_3931_ = lean_ctor_get(v_r_3918_, 0);
lean_inc(v_a_3931_);
lean_dec_ref_known(v_r_3918_, 1);
v___x_3932_ = l_Nat_reprFast(v_a_3931_);
lean_dec(v_a_3931_);
v___x_3933_ = lean_box(2);
v___x_3934_ = l_Lean_Syntax_mkNumLit(v___x_3932_, v___x_3933_);
return v___x_3934_;
}
case 2:
{
lean_object* v_a_3935_; lean_object* v_a_3936_; lean_object* v___x_3938_; uint8_t v_isShared_3939_; uint8_t v_isSharedCheck_3959_; 
v_a_3935_ = lean_ctor_get(v_r_3918_, 0);
v_a_3936_ = lean_ctor_get(v_r_3918_, 1);
v_isSharedCheck_3959_ = !lean_is_exclusive(v_r_3918_);
if (v_isSharedCheck_3959_ == 0)
{
v___x_3938_ = v_r_3918_;
v_isShared_3939_ = v_isSharedCheck_3959_;
goto v_resetjp_3937_;
}
else
{
lean_inc(v_a_3936_);
lean_inc(v_a_3935_);
lean_dec(v_r_3918_);
v___x_3938_ = lean_box(0);
v_isShared_3939_ = v_isSharedCheck_3959_;
goto v_resetjp_3937_;
}
v_resetjp_3937_:
{
lean_object* v_zero_3940_; uint8_t v_isZero_3941_; 
v_zero_3940_ = lean_unsigned_to_nat(0u);
v_isZero_3941_ = lean_nat_dec_eq(v_a_3936_, v_zero_3940_);
if (v_isZero_3941_ == 1)
{
lean_del_object(v___x_3938_);
lean_dec(v_a_3936_);
v_r_3918_ = v_a_3935_;
goto _start;
}
else
{
lean_object* v_one_3943_; lean_object* v_n_3944_; lean_object* v___x_3945_; lean_object* v___x_3946_; lean_object* v___x_3947_; lean_object* v___x_3948_; lean_object* v___x_3949_; lean_object* v___x_3950_; lean_object* v___x_3952_; 
v_one_3943_ = lean_unsigned_to_nat(1u);
v_n_3944_ = lean_nat_sub(v_a_3936_, v_one_3943_);
lean_dec(v_a_3936_);
v___x_3945_ = lean_box(0);
v___x_3946_ = l_Lean_SourceInfo_fromRef(v___x_3945_, v_isZero_3941_);
v___x_3947_ = ((lean_object*)(l_Lean_Level_PP_Result_quote___closed__9));
v___x_3948_ = lean_unsigned_to_nat(65u);
v___x_3949_ = l_Lean_Level_PP_Result_quote(v_a_3935_, v___x_3948_);
v___x_3950_ = ((lean_object*)(l_Lean_Level_PP_Result_quote___closed__10));
lean_inc(v___x_3946_);
if (v_isShared_3939_ == 0)
{
lean_ctor_set(v___x_3938_, 1, v___x_3950_);
lean_ctor_set(v___x_3938_, 0, v___x_3946_);
v___x_3952_ = v___x_3938_;
goto v_reusejp_3951_;
}
else
{
lean_object* v_reuseFailAlloc_3958_; 
v_reuseFailAlloc_3958_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3958_, 0, v___x_3946_);
lean_ctor_set(v_reuseFailAlloc_3958_, 1, v___x_3950_);
v___x_3952_ = v_reuseFailAlloc_3958_;
goto v_reusejp_3951_;
}
v_reusejp_3951_:
{
lean_object* v___x_3953_; lean_object* v___x_3954_; lean_object* v___x_3955_; lean_object* v___x_3956_; lean_object* v___x_3957_; 
v___x_3953_ = lean_nat_add(v_n_3944_, v_one_3943_);
lean_dec(v_n_3944_);
v___x_3954_ = l_Nat_reprFast(v___x_3953_);
lean_dec(v___x_3953_);
v___x_3955_ = lean_box(2);
v___x_3956_ = l_Lean_Syntax_mkNumLit(v___x_3954_, v___x_3955_);
v___x_3957_ = l_Lean_Syntax_node3(v___x_3946_, v___x_3947_, v___x_3949_, v___x_3952_, v___x_3956_);
v_s_3921_ = v___x_3957_;
goto v___jp_3920_;
}
}
}
}
case 3:
{
lean_object* v_a_3960_; lean_object* v___x_3961_; lean_object* v___x_3962_; lean_object* v___x_3963_; lean_object* v___x_3964_; lean_object* v___x_3965_; lean_object* v___x_3966_; size_t v_sz_3967_; size_t v___x_3968_; lean_object* v___x_3969_; lean_object* v___x_3970_; lean_object* v___x_3971_; lean_object* v___x_3972_; 
v_a_3960_ = lean_ctor_get(v_r_3918_, 0);
lean_inc(v_a_3960_);
lean_dec_ref_known(v_r_3918_, 1);
v___x_3961_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__0, &l_Lean_Level_PP_Result_quote___closed__0_once, _init_l_Lean_Level_PP_Result_quote___closed__0);
v___x_3962_ = ((lean_object*)(l_Lean_Level_PP_Result_quote___closed__11));
v___x_3963_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__12, &l_Lean_Level_PP_Result_quote___closed__12_once, _init_l_Lean_Level_PP_Result_quote___closed__12);
v___x_3964_ = ((lean_object*)(l_Lean_Level_PP_Result_quote___closed__14));
v___x_3965_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__15, &l_Lean_Level_PP_Result_quote___closed__15_once, _init_l_Lean_Level_PP_Result_quote___closed__15);
v___x_3966_ = lean_array_mk(v_a_3960_);
v_sz_3967_ = lean_array_size(v___x_3966_);
v___x_3968_ = ((size_t)0ULL);
v___x_3969_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Level_PP_Result_quote_spec__0(v_sz_3967_, v___x_3968_, v___x_3966_);
v___x_3970_ = l_Array_append___redArg(v___x_3965_, v___x_3969_);
lean_dec_ref(v___x_3969_);
v___x_3971_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3971_, 0, v___x_3961_);
lean_ctor_set(v___x_3971_, 1, v___x_3964_);
lean_ctor_set(v___x_3971_, 2, v___x_3970_);
v___x_3972_ = l_Lean_Syntax_node2(v___x_3961_, v___x_3962_, v___x_3963_, v___x_3971_);
v_s_3921_ = v___x_3972_;
goto v___jp_3920_;
}
default: 
{
lean_object* v_a_3973_; lean_object* v___x_3974_; lean_object* v___x_3975_; lean_object* v___x_3976_; lean_object* v___x_3977_; lean_object* v___x_3978_; lean_object* v___x_3979_; size_t v_sz_3980_; size_t v___x_3981_; lean_object* v___x_3982_; lean_object* v___x_3983_; lean_object* v___x_3984_; lean_object* v___x_3985_; 
v_a_3973_ = lean_ctor_get(v_r_3918_, 0);
lean_inc(v_a_3973_);
lean_dec_ref_known(v_r_3918_, 1);
v___x_3974_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__0, &l_Lean_Level_PP_Result_quote___closed__0_once, _init_l_Lean_Level_PP_Result_quote___closed__0);
v___x_3975_ = ((lean_object*)(l_Lean_Level_PP_Result_quote___closed__16));
v___x_3976_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__17, &l_Lean_Level_PP_Result_quote___closed__17_once, _init_l_Lean_Level_PP_Result_quote___closed__17);
v___x_3977_ = ((lean_object*)(l_Lean_Level_PP_Result_quote___closed__14));
v___x_3978_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__15, &l_Lean_Level_PP_Result_quote___closed__15_once, _init_l_Lean_Level_PP_Result_quote___closed__15);
v___x_3979_ = lean_array_mk(v_a_3973_);
v_sz_3980_ = lean_array_size(v___x_3979_);
v___x_3981_ = ((size_t)0ULL);
v___x_3982_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Level_PP_Result_quote_spec__0(v_sz_3980_, v___x_3981_, v___x_3979_);
v___x_3983_ = l_Array_append___redArg(v___x_3978_, v___x_3982_);
lean_dec_ref(v___x_3982_);
v___x_3984_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3984_, 0, v___x_3974_);
lean_ctor_set(v___x_3984_, 1, v___x_3977_);
lean_ctor_set(v___x_3984_, 2, v___x_3983_);
v___x_3985_ = l_Lean_Syntax_node2(v___x_3974_, v___x_3975_, v___x_3976_, v___x_3984_);
v_s_3921_ = v___x_3985_;
goto v___jp_3920_;
}
}
v___jp_3920_:
{
lean_object* v___x_3922_; uint8_t v___x_3923_; 
v___x_3922_ = lean_unsigned_to_nat(0u);
v___x_3923_ = lean_nat_dec_lt(v___x_3922_, v_prec_3919_);
if (v___x_3923_ == 0)
{
return v_s_3921_;
}
else
{
lean_object* v___x_3924_; lean_object* v___x_3925_; lean_object* v___x_3926_; lean_object* v___x_3927_; lean_object* v___x_3928_; 
v___x_3924_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__0, &l_Lean_Level_PP_Result_quote___closed__0_once, _init_l_Lean_Level_PP_Result_quote___closed__0);
v___x_3925_ = ((lean_object*)(l_Lean_Level_PP_Result_quote___closed__5));
v___x_3926_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__6, &l_Lean_Level_PP_Result_quote___closed__6_once, _init_l_Lean_Level_PP_Result_quote___closed__6);
v___x_3927_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__7, &l_Lean_Level_PP_Result_quote___closed__7_once, _init_l_Lean_Level_PP_Result_quote___closed__7);
v___x_3928_ = l_Lean_Syntax_node3(v___x_3924_, v___x_3925_, v___x_3926_, v_s_3921_, v___x_3927_);
return v___x_3928_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Level_PP_Result_quote_spec__0(size_t v_sz_3986_, size_t v_i_3987_, lean_object* v_bs_3988_){
_start:
{
uint8_t v___x_3989_; 
v___x_3989_ = lean_usize_dec_lt(v_i_3987_, v_sz_3986_);
if (v___x_3989_ == 0)
{
return v_bs_3988_;
}
else
{
lean_object* v_v_3990_; lean_object* v___x_3991_; lean_object* v_bs_x27_3992_; lean_object* v___x_3993_; lean_object* v___x_3994_; size_t v___x_3995_; size_t v___x_3996_; lean_object* v___x_3997_; 
v_v_3990_ = lean_array_uget(v_bs_3988_, v_i_3987_);
v___x_3991_ = lean_unsigned_to_nat(0u);
v_bs_x27_3992_ = lean_array_uset(v_bs_3988_, v_i_3987_, v___x_3991_);
v___x_3993_ = lean_unsigned_to_nat(1024u);
v___x_3994_ = l_Lean_Level_PP_Result_quote(v_v_3990_, v___x_3993_);
v___x_3995_ = ((size_t)1ULL);
v___x_3996_ = lean_usize_add(v_i_3987_, v___x_3995_);
v___x_3997_ = lean_array_uset(v_bs_x27_3992_, v_i_3987_, v___x_3994_);
v_i_3987_ = v___x_3996_;
v_bs_3988_ = v___x_3997_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Level_PP_Result_quote_spec__0___boxed(lean_object* v_sz_3999_, lean_object* v_i_4000_, lean_object* v_bs_4001_){
_start:
{
size_t v_sz_boxed_4002_; size_t v_i_boxed_4003_; lean_object* v_res_4004_; 
v_sz_boxed_4002_ = lean_unbox_usize(v_sz_3999_);
lean_dec(v_sz_3999_);
v_i_boxed_4003_ = lean_unbox_usize(v_i_4000_);
lean_dec(v_i_4000_);
v_res_4004_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Level_PP_Result_quote_spec__0(v_sz_boxed_4002_, v_i_boxed_4003_, v_bs_4001_);
return v_res_4004_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_quote___boxed(lean_object* v_r_4005_, lean_object* v_prec_4006_){
_start:
{
lean_object* v_res_4007_; 
v_res_4007_ = l_Lean_Level_PP_Result_quote(v_r_4005_, v_prec_4006_);
lean_dec(v_prec_4006_);
return v_res_4007_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_format(lean_object* v_u_4008_, uint8_t v_mvars_4009_, lean_object* v_lIndex_x3f_4010_){
_start:
{
lean_object* v___x_4011_; lean_object* v___x_4012_; uint8_t v___x_4013_; lean_object* v___x_4014_; 
v___x_4011_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4011_, 0, v_lIndex_x3f_4010_);
lean_ctor_set_uint8(v___x_4011_, sizeof(void*)*1, v_mvars_4009_);
v___x_4012_ = l_Lean_Level_PP_toResult(v_u_4008_, v___x_4011_);
lean_dec_ref_known(v___x_4011_, 1);
v___x_4013_ = 1;
v___x_4014_ = l_Lean_Level_PP_Result_format(v___x_4012_, v___x_4013_);
return v___x_4014_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_format___boxed(lean_object* v_u_4015_, lean_object* v_mvars_4016_, lean_object* v_lIndex_x3f_4017_){
_start:
{
uint8_t v_mvars_boxed_4018_; lean_object* v_res_4019_; 
v_mvars_boxed_4018_ = lean_unbox(v_mvars_4016_);
v_res_4019_ = l_Lean_Level_format(v_u_4015_, v_mvars_boxed_4018_, v_lIndex_x3f_4017_);
return v_res_4019_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_instToFormat___lam__0(lean_object* v_x_4020_){
_start:
{
lean_object* v___x_4021_; 
v___x_4021_ = lean_box(0);
return v___x_4021_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_instToFormat___lam__0___boxed(lean_object* v_x_4022_){
_start:
{
lean_object* v_res_4023_; 
v_res_4023_ = l_Lean_Level_instToFormat___lam__0(v_x_4022_);
lean_dec(v_x_4022_);
return v_res_4023_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_instToFormat___lam__1(lean_object* v___f_4024_, lean_object* v_u_4025_){
_start:
{
uint8_t v___x_4026_; lean_object* v___x_4027_; 
v___x_4026_ = 1;
v___x_4027_ = l_Lean_Level_format(v_u_4025_, v___x_4026_, v___f_4024_);
return v___x_4027_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_instToString___lam__1(lean_object* v___f_4032_, lean_object* v_u_4033_){
_start:
{
uint8_t v___x_4034_; lean_object* v___x_4035_; lean_object* v___x_4036_; lean_object* v___x_4037_; lean_object* v___x_4038_; 
v___x_4034_ = 1;
v___x_4035_ = l_Lean_Level_format(v_u_4033_, v___x_4034_, v___f_4032_);
v___x_4036_ = l_Std_Format_defWidth;
v___x_4037_ = lean_unsigned_to_nat(0u);
v___x_4038_ = l_Std_Format_pretty(v___x_4035_, v___x_4036_, v___x_4037_, v___x_4037_);
return v___x_4038_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_quote(lean_object* v_u_4042_, lean_object* v_prec_4043_, uint8_t v_mvars_4044_, lean_object* v_lIndex_x3f_4045_){
_start:
{
lean_object* v___x_4046_; lean_object* v___x_4047_; lean_object* v___x_4048_; 
v___x_4046_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4046_, 0, v_lIndex_x3f_4045_);
lean_ctor_set_uint8(v___x_4046_, sizeof(void*)*1, v_mvars_4044_);
v___x_4047_ = l_Lean_Level_PP_toResult(v_u_4042_, v___x_4046_);
lean_dec_ref_known(v___x_4046_, 1);
v___x_4048_ = l_Lean_Level_PP_Result_quote(v___x_4047_, v_prec_4043_);
return v___x_4048_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_quote___boxed(lean_object* v_u_4049_, lean_object* v_prec_4050_, lean_object* v_mvars_4051_, lean_object* v_lIndex_x3f_4052_){
_start:
{
uint8_t v_mvars_boxed_4053_; lean_object* v_res_4054_; 
v_mvars_boxed_4053_ = lean_unbox(v_mvars_4051_);
v_res_4054_ = l_Lean_Level_quote(v_u_4049_, v_prec_4050_, v_mvars_boxed_4053_, v_lIndex_x3f_4052_);
lean_dec(v_prec_4050_);
return v_res_4054_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_instQuoteMkStr1___lam__1(lean_object* v___f_4055_, lean_object* v_u_4056_){
_start:
{
lean_object* v___x_4057_; uint8_t v___x_4058_; lean_object* v___x_4059_; 
v___x_4057_ = lean_unsigned_to_nat(0u);
v___x_4058_ = 1;
v___x_4059_ = l_Lean_Level_quote(v_u_4056_, v___x_4057_, v___x_4058_, v___f_4055_);
return v___x_4059_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0(lean_object* v_u_4063_, lean_object* v_v_4064_){
_start:
{
uint8_t v___y_4066_; uint8_t v___x_4071_; 
v___x_4071_ = l_Lean_Level_isExplicit(v_v_4064_);
if (v___x_4071_ == 0)
{
v___y_4066_ = v___x_4071_;
goto v___jp_4065_;
}
else
{
lean_object* v___x_4072_; lean_object* v___x_4073_; uint8_t v___x_4074_; 
v___x_4072_ = l_Lean_Level_getOffset(v_v_4064_);
v___x_4073_ = l_Lean_Level_getOffset(v_u_4063_);
v___x_4074_ = lean_nat_dec_le(v___x_4072_, v___x_4073_);
lean_dec(v___x_4073_);
lean_dec(v___x_4072_);
if (v___x_4074_ == 0)
{
v___y_4066_ = v___x_4074_;
goto v___jp_4065_;
}
else
{
return v___x_4071_;
}
}
v___jp_4065_:
{
if (lean_obj_tag(v_u_4063_) == 2)
{
lean_object* v_a_4067_; lean_object* v_a_4068_; uint8_t v___x_4069_; 
v_a_4067_ = lean_ctor_get(v_u_4063_, 0);
v_a_4068_ = lean_ctor_get(v_u_4063_, 1);
v___x_4069_ = lean_level_eq(v_v_4064_, v_a_4067_);
if (v___x_4069_ == 0)
{
uint8_t v___x_4070_; 
v___x_4070_ = lean_level_eq(v_v_4064_, v_a_4068_);
return v___x_4070_;
}
else
{
return v___x_4069_;
}
}
else
{
return v___y_4066_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0___boxed(lean_object* v_u_4075_, lean_object* v_v_4076_){
_start:
{
uint8_t v_res_4077_; lean_object* v_r_4078_; 
v_res_4077_ = l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0(v_u_4075_, v_v_4076_);
lean_dec(v_v_4076_);
lean_dec(v_u_4075_);
v_r_4078_ = lean_box(v_res_4077_);
return v_r_4078_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_mkLevelMaxCore(lean_object* v_u_4079_, lean_object* v_v_4080_, lean_object* v_elseK_4081_){
_start:
{
uint8_t v___x_4082_; 
v___x_4082_ = lean_level_eq(v_u_4079_, v_v_4080_);
if (v___x_4082_ == 0)
{
uint8_t v___x_4083_; 
v___x_4083_ = l_Lean_Level_isZero(v_u_4079_);
if (v___x_4083_ == 0)
{
uint8_t v___x_4084_; 
v___x_4084_ = l_Lean_Level_isZero(v_v_4080_);
if (v___x_4084_ == 0)
{
uint8_t v___x_4085_; 
v___x_4085_ = l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0(v_u_4079_, v_v_4080_);
if (v___x_4085_ == 0)
{
uint8_t v___x_4086_; 
v___x_4086_ = l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0(v_v_4080_, v_u_4079_);
if (v___x_4086_ == 0)
{
lean_object* v___x_4087_; lean_object* v___x_4088_; uint8_t v___x_4089_; 
v___x_4087_ = l_Lean_Level_getLevelOffset(v_u_4079_);
v___x_4088_ = l_Lean_Level_getLevelOffset(v_v_4080_);
v___x_4089_ = lean_level_eq(v___x_4087_, v___x_4088_);
lean_dec(v___x_4088_);
lean_dec(v___x_4087_);
if (v___x_4089_ == 0)
{
lean_object* v___x_4090_; lean_object* v___x_4091_; 
v___x_4090_ = lean_box(0);
v___x_4091_ = lean_apply_1(v_elseK_4081_, v___x_4090_);
return v___x_4091_;
}
else
{
lean_object* v___x_4092_; lean_object* v___x_4093_; uint8_t v___x_4094_; 
lean_dec_ref(v_elseK_4081_);
v___x_4092_ = l_Lean_Level_getOffset(v_v_4080_);
v___x_4093_ = l_Lean_Level_getOffset(v_u_4079_);
v___x_4094_ = lean_nat_dec_le(v___x_4092_, v___x_4093_);
lean_dec(v___x_4093_);
lean_dec(v___x_4092_);
if (v___x_4094_ == 0)
{
lean_inc(v_v_4080_);
return v_v_4080_;
}
else
{
lean_inc(v_u_4079_);
return v_u_4079_;
}
}
}
else
{
lean_dec_ref(v_elseK_4081_);
lean_inc(v_v_4080_);
return v_v_4080_;
}
}
else
{
lean_dec_ref(v_elseK_4081_);
lean_inc(v_u_4079_);
return v_u_4079_;
}
}
else
{
lean_dec_ref(v_elseK_4081_);
lean_inc(v_u_4079_);
return v_u_4079_;
}
}
else
{
lean_dec_ref(v_elseK_4081_);
lean_inc(v_v_4080_);
return v_v_4080_;
}
}
else
{
lean_dec_ref(v_elseK_4081_);
lean_inc(v_u_4079_);
return v_u_4079_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_mkLevelMaxCore___boxed(lean_object* v_u_4095_, lean_object* v_v_4096_, lean_object* v_elseK_4097_){
_start:
{
lean_object* v_res_4098_; 
v_res_4098_ = l___private_Lean_Level_0__Lean_mkLevelMaxCore(v_u_4095_, v_v_4096_, v_elseK_4097_);
lean_dec(v_v_4096_);
lean_dec(v_u_4095_);
return v_res_4098_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLevelMax_x27(lean_object* v_u_4099_, lean_object* v_v_4100_){
_start:
{
uint8_t v___x_4101_; 
v___x_4101_ = lean_level_eq(v_u_4099_, v_v_4100_);
if (v___x_4101_ == 0)
{
uint8_t v___x_4102_; 
v___x_4102_ = l_Lean_Level_isZero(v_u_4099_);
if (v___x_4102_ == 0)
{
uint8_t v___x_4103_; 
v___x_4103_ = l_Lean_Level_isZero(v_v_4100_);
if (v___x_4103_ == 0)
{
uint8_t v___x_4104_; 
v___x_4104_ = l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0(v_u_4099_, v_v_4100_);
if (v___x_4104_ == 0)
{
uint8_t v___x_4105_; 
v___x_4105_ = l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0(v_v_4100_, v_u_4099_);
if (v___x_4105_ == 0)
{
lean_object* v___x_4106_; lean_object* v___x_4107_; uint8_t v___x_4108_; 
v___x_4106_ = l_Lean_Level_getLevelOffset(v_u_4099_);
v___x_4107_ = l_Lean_Level_getLevelOffset(v_v_4100_);
v___x_4108_ = lean_level_eq(v___x_4106_, v___x_4107_);
lean_dec(v___x_4107_);
lean_dec(v___x_4106_);
if (v___x_4108_ == 0)
{
lean_object* v___x_4109_; 
v___x_4109_ = l_Lean_Level_max___override(v_u_4099_, v_v_4100_);
return v___x_4109_;
}
else
{
lean_object* v___x_4110_; lean_object* v___x_4111_; uint8_t v___x_4112_; 
v___x_4110_ = l_Lean_Level_getOffset(v_v_4100_);
v___x_4111_ = l_Lean_Level_getOffset(v_u_4099_);
v___x_4112_ = lean_nat_dec_le(v___x_4110_, v___x_4111_);
lean_dec(v___x_4111_);
lean_dec(v___x_4110_);
if (v___x_4112_ == 0)
{
lean_dec(v_u_4099_);
return v_v_4100_;
}
else
{
lean_dec(v_v_4100_);
return v_u_4099_;
}
}
}
else
{
lean_dec(v_u_4099_);
return v_v_4100_;
}
}
else
{
lean_dec(v_v_4100_);
return v_u_4099_;
}
}
else
{
lean_dec(v_v_4100_);
return v_u_4099_;
}
}
else
{
lean_dec(v_u_4099_);
return v_v_4100_;
}
}
else
{
lean_dec(v_v_4100_);
return v_u_4099_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_simpLevelMax_x27(lean_object* v_u_4113_, lean_object* v_v_4114_, lean_object* v_d_4115_){
_start:
{
uint8_t v___x_4116_; 
v___x_4116_ = lean_level_eq(v_u_4113_, v_v_4114_);
if (v___x_4116_ == 0)
{
uint8_t v___x_4117_; 
v___x_4117_ = l_Lean_Level_isZero(v_u_4113_);
if (v___x_4117_ == 0)
{
uint8_t v___x_4118_; 
v___x_4118_ = l_Lean_Level_isZero(v_v_4114_);
if (v___x_4118_ == 0)
{
uint8_t v___x_4119_; 
v___x_4119_ = l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0(v_u_4113_, v_v_4114_);
if (v___x_4119_ == 0)
{
uint8_t v___x_4120_; 
v___x_4120_ = l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0(v_v_4114_, v_u_4113_);
if (v___x_4120_ == 0)
{
lean_object* v___x_4121_; lean_object* v___x_4122_; uint8_t v___x_4123_; 
v___x_4121_ = l_Lean_Level_getLevelOffset(v_u_4113_);
v___x_4122_ = l_Lean_Level_getLevelOffset(v_v_4114_);
v___x_4123_ = lean_level_eq(v___x_4121_, v___x_4122_);
lean_dec(v___x_4122_);
lean_dec(v___x_4121_);
if (v___x_4123_ == 0)
{
lean_inc(v_d_4115_);
return v_d_4115_;
}
else
{
lean_object* v___x_4124_; lean_object* v___x_4125_; uint8_t v___x_4126_; 
v___x_4124_ = l_Lean_Level_getOffset(v_v_4114_);
v___x_4125_ = l_Lean_Level_getOffset(v_u_4113_);
v___x_4126_ = lean_nat_dec_le(v___x_4124_, v___x_4125_);
lean_dec(v___x_4125_);
lean_dec(v___x_4124_);
if (v___x_4126_ == 0)
{
lean_inc(v_v_4114_);
return v_v_4114_;
}
else
{
lean_inc(v_u_4113_);
return v_u_4113_;
}
}
}
else
{
lean_inc(v_v_4114_);
return v_v_4114_;
}
}
else
{
lean_inc(v_u_4113_);
return v_u_4113_;
}
}
else
{
lean_inc(v_u_4113_);
return v_u_4113_;
}
}
else
{
lean_inc(v_v_4114_);
return v_v_4114_;
}
}
else
{
lean_inc(v_u_4113_);
return v_u_4113_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_simpLevelMax_x27___boxed(lean_object* v_u_4127_, lean_object* v_v_4128_, lean_object* v_d_4129_){
_start:
{
lean_object* v_res_4130_; 
v_res_4130_ = l_Lean_simpLevelMax_x27(v_u_4127_, v_v_4128_, v_d_4129_);
lean_dec(v_d_4129_);
lean_dec(v_v_4128_);
lean_dec(v_u_4127_);
return v_res_4130_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_mkLevelIMaxCore(lean_object* v_u_4131_, lean_object* v_v_4132_, lean_object* v_elseK_4133_){
_start:
{
uint8_t v___x_4134_; 
v___x_4134_ = l_Lean_Level_isNeverZero(v_v_4132_);
if (v___x_4134_ == 0)
{
uint8_t v___x_4135_; 
v___x_4135_ = l_Lean_Level_isZero(v_v_4132_);
if (v___x_4135_ == 0)
{
uint8_t v___x_4136_; 
v___x_4136_ = l_Lean_Level_isZero(v_u_4131_);
if (v___x_4136_ == 0)
{
uint8_t v___x_4137_; 
v___x_4137_ = lean_level_eq(v_u_4131_, v_v_4132_);
lean_dec(v_v_4132_);
if (v___x_4137_ == 0)
{
lean_object* v___x_4138_; lean_object* v___x_4139_; 
lean_dec(v_u_4131_);
v___x_4138_ = lean_box(0);
v___x_4139_ = lean_apply_1(v_elseK_4133_, v___x_4138_);
return v___x_4139_;
}
else
{
lean_dec_ref(v_elseK_4133_);
return v_u_4131_;
}
}
else
{
lean_dec_ref(v_elseK_4133_);
lean_dec(v_u_4131_);
return v_v_4132_;
}
}
else
{
lean_dec_ref(v_elseK_4133_);
lean_dec(v_u_4131_);
return v_v_4132_;
}
}
else
{
lean_object* v___x_4140_; 
lean_dec_ref(v_elseK_4133_);
v___x_4140_ = l_Lean_mkLevelMax_x27(v_u_4131_, v_v_4132_);
return v___x_4140_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkLevelIMax_x27(lean_object* v_u_4141_, lean_object* v_v_4142_){
_start:
{
uint8_t v___x_4143_; 
v___x_4143_ = l_Lean_Level_isNeverZero(v_v_4142_);
if (v___x_4143_ == 0)
{
uint8_t v___x_4144_; 
v___x_4144_ = l_Lean_Level_isZero(v_v_4142_);
if (v___x_4144_ == 0)
{
uint8_t v___x_4145_; 
v___x_4145_ = l_Lean_Level_isZero(v_u_4141_);
if (v___x_4145_ == 0)
{
uint8_t v___x_4146_; 
v___x_4146_ = lean_level_eq(v_u_4141_, v_v_4142_);
if (v___x_4146_ == 0)
{
lean_object* v___x_4147_; 
v___x_4147_ = l_Lean_Level_imax___override(v_u_4141_, v_v_4142_);
return v___x_4147_;
}
else
{
lean_dec(v_v_4142_);
return v_u_4141_;
}
}
else
{
lean_dec(v_u_4141_);
return v_v_4142_;
}
}
else
{
lean_dec(v_u_4141_);
return v_v_4142_;
}
}
else
{
lean_object* v___x_4148_; 
v___x_4148_ = l_Lean_mkLevelMax_x27(v_u_4141_, v_v_4142_);
return v___x_4148_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_simpLevelIMax_x27(lean_object* v_u_4149_, lean_object* v_v_4150_, lean_object* v_d_4151_){
_start:
{
uint8_t v___x_4152_; 
v___x_4152_ = l_Lean_Level_isNeverZero(v_v_4150_);
if (v___x_4152_ == 0)
{
uint8_t v___x_4153_; 
v___x_4153_ = l_Lean_Level_isZero(v_v_4150_);
if (v___x_4153_ == 0)
{
uint8_t v___x_4154_; 
v___x_4154_ = l_Lean_Level_isZero(v_u_4149_);
if (v___x_4154_ == 0)
{
uint8_t v___x_4155_; 
v___x_4155_ = lean_level_eq(v_u_4149_, v_v_4150_);
lean_dec(v_v_4150_);
if (v___x_4155_ == 0)
{
lean_dec(v_u_4149_);
lean_inc(v_d_4151_);
return v_d_4151_;
}
else
{
return v_u_4149_;
}
}
else
{
lean_dec(v_u_4149_);
return v_v_4150_;
}
}
else
{
lean_dec(v_u_4149_);
return v_v_4150_;
}
}
else
{
lean_object* v___x_4156_; 
v___x_4156_ = l_Lean_mkLevelMax_x27(v_u_4149_, v_v_4150_);
return v___x_4156_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_simpLevelIMax_x27___boxed(lean_object* v_u_4157_, lean_object* v_v_4158_, lean_object* v_d_4159_){
_start:
{
lean_object* v_res_4160_; 
v_res_4160_ = l_Lean_simpLevelIMax_x27(v_u_4157_, v_v_4158_, v_d_4159_);
lean_dec(v_d_4159_);
return v_res_4160_;
}
}
static lean_object* _init_l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl___closed__2(void){
_start:
{
lean_object* v___x_4163_; lean_object* v___x_4164_; lean_object* v___x_4165_; lean_object* v___x_4166_; lean_object* v___x_4167_; lean_object* v___x_4168_; 
v___x_4163_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl___closed__1));
v___x_4164_ = lean_unsigned_to_nat(14u);
v___x_4165_ = lean_unsigned_to_nat(737u);
v___x_4166_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl___closed__0));
v___x_4167_ = ((lean_object*)(l_Lean_Level_mvarId_x21___closed__0));
v___x_4168_ = l_mkPanicMessageWithDecl(v___x_4167_, v___x_4166_, v___x_4165_, v___x_4164_, v___x_4163_);
return v___x_4168_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl(lean_object* v_lvl_4169_, lean_object* v_newLvl_4170_){
_start:
{
if (lean_obj_tag(v_lvl_4169_) == 1)
{
lean_object* v_a_4171_; size_t v___x_4172_; size_t v___x_4173_; uint8_t v___x_4174_; 
v_a_4171_ = lean_ctor_get(v_lvl_4169_, 0);
v___x_4172_ = lean_ptr_addr(v_a_4171_);
v___x_4173_ = lean_ptr_addr(v_newLvl_4170_);
v___x_4174_ = lean_usize_dec_eq(v___x_4172_, v___x_4173_);
if (v___x_4174_ == 0)
{
lean_object* v___x_4175_; 
v___x_4175_ = l_Lean_Level_succ___override(v_newLvl_4170_);
return v___x_4175_;
}
else
{
lean_dec(v_newLvl_4170_);
lean_inc_ref(v_lvl_4169_);
return v_lvl_4169_;
}
}
else
{
lean_object* v___x_4176_; lean_object* v___x_4177_; lean_object* v___x_4178_; 
lean_dec(v_newLvl_4170_);
v___x_4176_ = lean_box(0);
v___x_4177_ = lean_obj_once(&l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl___closed__2, &l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl___closed__2_once, _init_l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl___closed__2);
v___x_4178_ = l_panic___redArg(v___x_4176_, v___x_4177_);
return v___x_4178_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl___boxed(lean_object* v_lvl_4179_, lean_object* v_newLvl_4180_){
_start:
{
lean_object* v_res_4181_; 
v_res_4181_ = l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl(v_lvl_4179_, v_newLvl_4180_);
lean_dec(v_lvl_4179_);
return v_res_4181_;
}
}
static lean_object* _init_l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl___closed__2(void){
_start:
{
lean_object* v___x_4184_; lean_object* v___x_4185_; lean_object* v___x_4186_; lean_object* v___x_4187_; lean_object* v___x_4188_; lean_object* v___x_4189_; 
v___x_4184_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl___closed__1));
v___x_4185_ = lean_unsigned_to_nat(19u);
v___x_4186_ = lean_unsigned_to_nat(748u);
v___x_4187_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl___closed__0));
v___x_4188_ = ((lean_object*)(l_Lean_Level_mvarId_x21___closed__0));
v___x_4189_ = l_mkPanicMessageWithDecl(v___x_4188_, v___x_4187_, v___x_4186_, v___x_4185_, v___x_4184_);
return v___x_4189_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl(lean_object* v_lvl_4190_, lean_object* v_newLhs_4191_, lean_object* v_newRhs_4192_){
_start:
{
if (lean_obj_tag(v_lvl_4190_) == 2)
{
lean_object* v_a_4193_; lean_object* v_a_4194_; size_t v___x_4195_; size_t v___x_4196_; uint8_t v___x_4197_; 
v_a_4193_ = lean_ctor_get(v_lvl_4190_, 0);
v_a_4194_ = lean_ctor_get(v_lvl_4190_, 1);
v___x_4195_ = lean_ptr_addr(v_a_4193_);
v___x_4196_ = lean_ptr_addr(v_newLhs_4191_);
v___x_4197_ = lean_usize_dec_eq(v___x_4195_, v___x_4196_);
if (v___x_4197_ == 0)
{
lean_object* v___x_4198_; 
v___x_4198_ = l_Lean_mkLevelMax_x27(v_newLhs_4191_, v_newRhs_4192_);
return v___x_4198_;
}
else
{
size_t v___x_4199_; size_t v___x_4200_; uint8_t v___x_4201_; 
v___x_4199_ = lean_ptr_addr(v_a_4194_);
v___x_4200_ = lean_ptr_addr(v_newRhs_4192_);
v___x_4201_ = lean_usize_dec_eq(v___x_4199_, v___x_4200_);
if (v___x_4201_ == 0)
{
lean_object* v___x_4202_; 
v___x_4202_ = l_Lean_mkLevelMax_x27(v_newLhs_4191_, v_newRhs_4192_);
return v___x_4202_;
}
else
{
lean_object* v___x_4203_; 
v___x_4203_ = l_Lean_simpLevelMax_x27(v_newLhs_4191_, v_newRhs_4192_, v_lvl_4190_);
lean_dec(v_newRhs_4192_);
lean_dec(v_newLhs_4191_);
return v___x_4203_;
}
}
}
else
{
lean_object* v___x_4204_; lean_object* v___x_4205_; lean_object* v___x_4206_; 
lean_dec(v_newRhs_4192_);
lean_dec(v_newLhs_4191_);
v___x_4204_ = lean_box(0);
v___x_4205_ = lean_obj_once(&l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl___closed__2, &l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl___closed__2_once, _init_l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl___closed__2);
v___x_4206_ = l_panic___redArg(v___x_4204_, v___x_4205_);
return v___x_4206_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl___boxed(lean_object* v_lvl_4207_, lean_object* v_newLhs_4208_, lean_object* v_newRhs_4209_){
_start:
{
lean_object* v_res_4210_; 
v_res_4210_ = l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl(v_lvl_4207_, v_newLhs_4208_, v_newRhs_4209_);
lean_dec(v_lvl_4207_);
return v_res_4210_;
}
}
static lean_object* _init_l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl___closed__2(void){
_start:
{
lean_object* v___x_4213_; lean_object* v___x_4214_; lean_object* v___x_4215_; lean_object* v___x_4216_; lean_object* v___x_4217_; lean_object* v___x_4218_; 
v___x_4213_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl___closed__1));
v___x_4214_ = lean_unsigned_to_nat(20u);
v___x_4215_ = lean_unsigned_to_nat(759u);
v___x_4216_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl___closed__0));
v___x_4217_ = ((lean_object*)(l_Lean_Level_mvarId_x21___closed__0));
v___x_4218_ = l_mkPanicMessageWithDecl(v___x_4217_, v___x_4216_, v___x_4215_, v___x_4214_, v___x_4213_);
return v___x_4218_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl(lean_object* v_lvl_4219_, lean_object* v_newLhs_4220_, lean_object* v_newRhs_4221_){
_start:
{
if (lean_obj_tag(v_lvl_4219_) == 3)
{
lean_object* v_a_4222_; lean_object* v_a_4223_; size_t v___x_4224_; size_t v___x_4225_; uint8_t v___x_4226_; 
v_a_4222_ = lean_ctor_get(v_lvl_4219_, 0);
v_a_4223_ = lean_ctor_get(v_lvl_4219_, 1);
v___x_4224_ = lean_ptr_addr(v_a_4222_);
v___x_4225_ = lean_ptr_addr(v_newLhs_4220_);
v___x_4226_ = lean_usize_dec_eq(v___x_4224_, v___x_4225_);
if (v___x_4226_ == 0)
{
lean_object* v___x_4227_; 
v___x_4227_ = l_Lean_mkLevelIMax_x27(v_newLhs_4220_, v_newRhs_4221_);
return v___x_4227_;
}
else
{
size_t v___x_4228_; size_t v___x_4229_; uint8_t v___x_4230_; 
v___x_4228_ = lean_ptr_addr(v_a_4223_);
v___x_4229_ = lean_ptr_addr(v_newRhs_4221_);
v___x_4230_ = lean_usize_dec_eq(v___x_4228_, v___x_4229_);
if (v___x_4230_ == 0)
{
lean_object* v___x_4231_; 
v___x_4231_ = l_Lean_mkLevelIMax_x27(v_newLhs_4220_, v_newRhs_4221_);
return v___x_4231_;
}
else
{
lean_object* v___x_4232_; 
v___x_4232_ = l_Lean_simpLevelIMax_x27(v_newLhs_4220_, v_newRhs_4221_, v_lvl_4219_);
return v___x_4232_;
}
}
}
else
{
lean_object* v___x_4233_; lean_object* v___x_4234_; lean_object* v___x_4235_; 
lean_dec(v_newRhs_4221_);
lean_dec(v_newLhs_4220_);
v___x_4233_ = lean_box(0);
v___x_4234_ = lean_obj_once(&l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl___closed__2, &l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl___closed__2_once, _init_l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl___closed__2);
v___x_4235_ = l_panic___redArg(v___x_4233_, v___x_4234_);
return v___x_4235_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl___boxed(lean_object* v_lvl_4236_, lean_object* v_newLhs_4237_, lean_object* v_newRhs_4238_){
_start:
{
lean_object* v_res_4239_; 
v_res_4239_ = l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl(v_lvl_4236_, v_newLhs_4237_, v_newRhs_4238_);
lean_dec(v_lvl_4236_);
return v_res_4239_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_mkNaryMax(lean_object* v_x_4240_){
_start:
{
if (lean_obj_tag(v_x_4240_) == 0)
{
lean_object* v___x_4241_; 
v___x_4241_ = lean_box(0);
return v___x_4241_;
}
else
{
lean_object* v_tail_4242_; 
v_tail_4242_ = lean_ctor_get(v_x_4240_, 1);
if (lean_obj_tag(v_tail_4242_) == 0)
{
lean_object* v_head_4243_; 
v_head_4243_ = lean_ctor_get(v_x_4240_, 0);
lean_inc(v_head_4243_);
lean_dec_ref_known(v_x_4240_, 2);
return v_head_4243_;
}
else
{
lean_object* v_head_4244_; lean_object* v___x_4245_; lean_object* v___x_4246_; 
lean_inc(v_tail_4242_);
v_head_4244_ = lean_ctor_get(v_x_4240_, 0);
lean_inc(v_head_4244_);
lean_dec_ref_known(v_x_4240_, 2);
v___x_4245_ = l_Lean_Level_mkNaryMax(v_tail_4242_);
v___x_4246_ = l_Lean_mkLevelMax_x27(v_head_4244_, v___x_4245_);
return v___x_4246_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_substParams_go(lean_object* v_s_4247_, lean_object* v_u_4248_){
_start:
{
switch(lean_obj_tag(v_u_4248_))
{
case 1:
{
lean_object* v_a_4249_; uint8_t v___x_4250_; 
v_a_4249_ = lean_ctor_get(v_u_4248_, 0);
v___x_4250_ = l_Lean_Level_hasParam(v_u_4248_);
if (v___x_4250_ == 0)
{
lean_dec_ref(v_s_4247_);
return v_u_4248_;
}
else
{
lean_object* v___x_4251_; size_t v___x_4252_; size_t v___x_4253_; uint8_t v___x_4254_; 
lean_inc(v_a_4249_);
v___x_4251_ = l___private_Lean_Level_0__Lean_Level_substParams_go(v_s_4247_, v_a_4249_);
v___x_4252_ = lean_ptr_addr(v_a_4249_);
v___x_4253_ = lean_ptr_addr(v___x_4251_);
v___x_4254_ = lean_usize_dec_eq(v___x_4252_, v___x_4253_);
if (v___x_4254_ == 0)
{
lean_object* v___x_4255_; 
lean_dec_ref_known(v_u_4248_, 1);
v___x_4255_ = l_Lean_Level_succ___override(v___x_4251_);
return v___x_4255_;
}
else
{
lean_dec(v___x_4251_);
return v_u_4248_;
}
}
}
case 2:
{
lean_object* v_a_4256_; lean_object* v_a_4257_; uint8_t v___x_4258_; 
v_a_4256_ = lean_ctor_get(v_u_4248_, 0);
v_a_4257_ = lean_ctor_get(v_u_4248_, 1);
v___x_4258_ = l_Lean_Level_hasParam(v_u_4248_);
if (v___x_4258_ == 0)
{
lean_dec_ref(v_s_4247_);
return v_u_4248_;
}
else
{
lean_object* v___x_4259_; lean_object* v___x_4260_; size_t v___x_4261_; size_t v___x_4262_; uint8_t v___x_4263_; 
lean_inc(v_a_4256_);
lean_inc_ref(v_s_4247_);
v___x_4259_ = l___private_Lean_Level_0__Lean_Level_substParams_go(v_s_4247_, v_a_4256_);
lean_inc(v_a_4257_);
v___x_4260_ = l___private_Lean_Level_0__Lean_Level_substParams_go(v_s_4247_, v_a_4257_);
v___x_4261_ = lean_ptr_addr(v_a_4256_);
v___x_4262_ = lean_ptr_addr(v___x_4259_);
v___x_4263_ = lean_usize_dec_eq(v___x_4261_, v___x_4262_);
if (v___x_4263_ == 0)
{
lean_object* v___x_4264_; 
lean_dec_ref_known(v_u_4248_, 2);
v___x_4264_ = l_Lean_mkLevelMax_x27(v___x_4259_, v___x_4260_);
return v___x_4264_;
}
else
{
size_t v___x_4265_; size_t v___x_4266_; uint8_t v___x_4267_; 
v___x_4265_ = lean_ptr_addr(v_a_4257_);
v___x_4266_ = lean_ptr_addr(v___x_4260_);
v___x_4267_ = lean_usize_dec_eq(v___x_4265_, v___x_4266_);
if (v___x_4267_ == 0)
{
lean_object* v___x_4268_; 
lean_dec_ref_known(v_u_4248_, 2);
v___x_4268_ = l_Lean_mkLevelMax_x27(v___x_4259_, v___x_4260_);
return v___x_4268_;
}
else
{
lean_object* v___x_4269_; 
v___x_4269_ = l_Lean_simpLevelMax_x27(v___x_4259_, v___x_4260_, v_u_4248_);
lean_dec_ref_known(v_u_4248_, 2);
lean_dec(v___x_4260_);
lean_dec(v___x_4259_);
return v___x_4269_;
}
}
}
}
case 3:
{
lean_object* v_a_4270_; lean_object* v_a_4271_; uint8_t v___x_4272_; 
v_a_4270_ = lean_ctor_get(v_u_4248_, 0);
v_a_4271_ = lean_ctor_get(v_u_4248_, 1);
v___x_4272_ = l_Lean_Level_hasParam(v_u_4248_);
if (v___x_4272_ == 0)
{
lean_dec_ref(v_s_4247_);
return v_u_4248_;
}
else
{
lean_object* v___x_4273_; lean_object* v___x_4274_; size_t v___x_4275_; size_t v___x_4276_; uint8_t v___x_4277_; 
lean_inc(v_a_4270_);
lean_inc_ref(v_s_4247_);
v___x_4273_ = l___private_Lean_Level_0__Lean_Level_substParams_go(v_s_4247_, v_a_4270_);
lean_inc(v_a_4271_);
v___x_4274_ = l___private_Lean_Level_0__Lean_Level_substParams_go(v_s_4247_, v_a_4271_);
v___x_4275_ = lean_ptr_addr(v_a_4270_);
v___x_4276_ = lean_ptr_addr(v___x_4273_);
v___x_4277_ = lean_usize_dec_eq(v___x_4275_, v___x_4276_);
if (v___x_4277_ == 0)
{
lean_object* v___x_4278_; 
lean_dec_ref_known(v_u_4248_, 2);
v___x_4278_ = l_Lean_mkLevelIMax_x27(v___x_4273_, v___x_4274_);
return v___x_4278_;
}
else
{
size_t v___x_4279_; size_t v___x_4280_; uint8_t v___x_4281_; 
v___x_4279_ = lean_ptr_addr(v_a_4271_);
v___x_4280_ = lean_ptr_addr(v___x_4274_);
v___x_4281_ = lean_usize_dec_eq(v___x_4279_, v___x_4280_);
if (v___x_4281_ == 0)
{
lean_object* v___x_4282_; 
lean_dec_ref_known(v_u_4248_, 2);
v___x_4282_ = l_Lean_mkLevelIMax_x27(v___x_4273_, v___x_4274_);
return v___x_4282_;
}
else
{
lean_object* v___x_4283_; 
v___x_4283_ = l_Lean_simpLevelIMax_x27(v___x_4273_, v___x_4274_, v_u_4248_);
lean_dec_ref_known(v_u_4248_, 2);
return v___x_4283_;
}
}
}
}
case 4:
{
lean_object* v_a_4284_; lean_object* v___x_4285_; 
v_a_4284_ = lean_ctor_get(v_u_4248_, 0);
lean_inc(v_a_4284_);
v___x_4285_ = lean_apply_1(v_s_4247_, v_a_4284_);
if (lean_obj_tag(v___x_4285_) == 0)
{
return v_u_4248_;
}
else
{
lean_object* v_val_4286_; 
lean_dec_ref_known(v_u_4248_, 1);
v_val_4286_ = lean_ctor_get(v___x_4285_, 0);
lean_inc(v_val_4286_);
lean_dec_ref_known(v___x_4285_, 1);
return v_val_4286_;
}
}
default: 
{
lean_dec_ref(v_s_4247_);
return v_u_4248_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_substParams(lean_object* v_u_4287_, lean_object* v_s_4288_){
_start:
{
lean_object* v___x_4289_; 
v___x_4289_ = l___private_Lean_Level_0__Lean_Level_substParams_go(v_s_4288_, v_u_4287_);
return v___x_4289_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_getParamSubst(lean_object* v_x_4290_, lean_object* v_x_4291_, lean_object* v_x_4292_){
_start:
{
if (lean_obj_tag(v_x_4290_) == 1)
{
if (lean_obj_tag(v_x_4291_) == 1)
{
lean_object* v_head_4293_; lean_object* v_tail_4294_; lean_object* v_head_4295_; lean_object* v_tail_4296_; uint8_t v___x_4297_; 
v_head_4293_ = lean_ctor_get(v_x_4290_, 0);
v_tail_4294_ = lean_ctor_get(v_x_4290_, 1);
v_head_4295_ = lean_ctor_get(v_x_4291_, 0);
v_tail_4296_ = lean_ctor_get(v_x_4291_, 1);
v___x_4297_ = lean_name_eq(v_head_4293_, v_x_4292_);
if (v___x_4297_ == 0)
{
v_x_4290_ = v_tail_4294_;
v_x_4291_ = v_tail_4296_;
goto _start;
}
else
{
lean_object* v___x_4299_; 
lean_inc(v_head_4295_);
v___x_4299_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4299_, 0, v_head_4295_);
return v___x_4299_;
}
}
else
{
lean_object* v___x_4300_; 
v___x_4300_ = lean_box(0);
return v___x_4300_;
}
}
else
{
lean_object* v___x_4301_; 
v___x_4301_ = lean_box(0);
return v___x_4301_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_getParamSubst___boxed(lean_object* v_x_4302_, lean_object* v_x_4303_, lean_object* v_x_4304_){
_start:
{
lean_object* v_res_4305_; 
v_res_4305_ = l_Lean_Level_getParamSubst(v_x_4302_, v_x_4303_, v_x_4304_);
lean_dec(v_x_4304_);
lean_dec(v_x_4303_);
lean_dec(v_x_4302_);
return v_res_4305_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_instantiateParams(lean_object* v_u_4306_, lean_object* v_paramNames_4307_, lean_object* v_vs_4308_){
_start:
{
lean_object* v___x_4309_; lean_object* v___x_4310_; 
v___x_4309_ = lean_alloc_closure((void*)(l_Lean_Level_getParamSubst___boxed), 3, 2);
lean_closure_set(v___x_4309_, 0, v_paramNames_4307_);
lean_closure_set(v___x_4309_, 1, v_vs_4308_);
v___x_4310_ = l___private_Lean_Level_0__Lean_Level_substParams_go(v___x_4309_, v_u_4306_);
return v___x_4310_;
}
}
LEAN_EXPORT lean_object* lean_level_instantiate_params(lean_object* v_u_4311_, lean_object* v_paramNames_4312_, lean_object* v_vs_4313_){
_start:
{
lean_object* v___x_4314_; 
v___x_4314_ = l_Lean_Level_instantiateParams(v_u_4311_, v_paramNames_4312_, v_vs_4313_);
return v___x_4314_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Level_0__Lean_Level_geq_go(lean_object* v_u_4315_, lean_object* v_v_4316_){
_start:
{
lean_object* v_u_u2081_4331_; lean_object* v_u_u2082_4332_; lean_object* v_v_4333_; uint8_t v___x_4336_; 
v___x_4336_ = lean_level_eq(v_u_4315_, v_v_4316_);
if (v___x_4336_ == 0)
{
switch(lean_obj_tag(v_v_4316_))
{
case 0:
{
uint8_t v___x_4337_; 
v___x_4337_ = 1;
return v___x_4337_;
}
case 2:
{
lean_object* v_a_4338_; lean_object* v_a_4339_; uint8_t v___x_4340_; 
v_a_4338_ = lean_ctor_get(v_v_4316_, 0);
v_a_4339_ = lean_ctor_get(v_v_4316_, 1);
v___x_4340_ = l___private_Lean_Level_0__Lean_Level_geq_go(v_u_4315_, v_a_4338_);
if (v___x_4340_ == 0)
{
return v___x_4340_;
}
else
{
v_v_4316_ = v_a_4339_;
goto _start;
}
}
case 1:
{
switch(lean_obj_tag(v_u_4315_))
{
case 2:
{
lean_object* v_a_4342_; lean_object* v_a_4343_; 
v_a_4342_ = lean_ctor_get(v_u_4315_, 0);
v_a_4343_ = lean_ctor_get(v_u_4315_, 1);
v_u_u2081_4331_ = v_a_4342_;
v_u_u2082_4332_ = v_a_4343_;
v_v_4333_ = v_v_4316_;
goto v___jp_4330_;
}
case 3:
{
lean_object* v_a_4344_; 
v_a_4344_ = lean_ctor_get(v_u_4315_, 1);
v_u_4315_ = v_a_4344_;
goto _start;
}
case 1:
{
lean_object* v_a_4346_; lean_object* v_a_4347_; 
v_a_4346_ = lean_ctor_get(v_v_4316_, 0);
v_a_4347_ = lean_ctor_get(v_u_4315_, 0);
v_u_4315_ = v_a_4347_;
v_v_4316_ = v_a_4346_;
goto _start;
}
default: 
{
goto v___jp_4321_;
}
}
}
default: 
{
switch(lean_obj_tag(v_u_4315_))
{
case 2:
{
lean_object* v_a_4349_; lean_object* v_a_4350_; 
v_a_4349_ = lean_ctor_get(v_u_4315_, 0);
v_a_4350_ = lean_ctor_get(v_u_4315_, 1);
v_u_u2081_4331_ = v_a_4349_;
v_u_u2082_4332_ = v_a_4350_;
v_v_4333_ = v_v_4316_;
goto v___jp_4330_;
}
case 3:
{
lean_object* v_a_4351_; 
v_a_4351_ = lean_ctor_get(v_u_4315_, 1);
v_u_4315_ = v_a_4351_;
goto _start;
}
default: 
{
goto v___jp_4321_;
}
}
}
}
}
else
{
return v___x_4336_;
}
v___jp_4317_:
{
lean_object* v___x_4318_; lean_object* v___x_4319_; uint8_t v___x_4320_; 
v___x_4318_ = l_Lean_Level_getOffset(v_v_4316_);
v___x_4319_ = l_Lean_Level_getOffset(v_u_4315_);
v___x_4320_ = lean_nat_dec_le(v___x_4318_, v___x_4319_);
lean_dec(v___x_4319_);
lean_dec(v___x_4318_);
return v___x_4320_;
}
v___jp_4321_:
{
if (lean_obj_tag(v_v_4316_) == 3)
{
lean_object* v_a_4322_; lean_object* v_a_4323_; uint8_t v___x_4324_; 
v_a_4322_ = lean_ctor_get(v_v_4316_, 0);
v_a_4323_ = lean_ctor_get(v_v_4316_, 1);
v___x_4324_ = l___private_Lean_Level_0__Lean_Level_geq_go(v_u_4315_, v_a_4322_);
if (v___x_4324_ == 0)
{
return v___x_4324_;
}
else
{
v_v_4316_ = v_a_4323_;
goto _start;
}
}
else
{
lean_object* v_v_x27_4326_; lean_object* v___x_4327_; uint8_t v___x_4328_; 
v_v_x27_4326_ = l_Lean_Level_getLevelOffset(v_v_4316_);
v___x_4327_ = l_Lean_Level_getLevelOffset(v_u_4315_);
v___x_4328_ = lean_level_eq(v___x_4327_, v_v_x27_4326_);
lean_dec(v___x_4327_);
if (v___x_4328_ == 0)
{
uint8_t v___x_4329_; 
v___x_4329_ = l_Lean_Level_isZero(v_v_x27_4326_);
lean_dec(v_v_x27_4326_);
if (v___x_4329_ == 0)
{
return v___x_4329_;
}
else
{
goto v___jp_4317_;
}
}
else
{
lean_dec(v_v_x27_4326_);
goto v___jp_4317_;
}
}
}
v___jp_4330_:
{
uint8_t v___x_4334_; 
v___x_4334_ = l___private_Lean_Level_0__Lean_Level_geq_go(v_u_u2081_4331_, v_v_4333_);
if (v___x_4334_ == 0)
{
uint8_t v___x_4335_; 
v___x_4335_ = l___private_Lean_Level_0__Lean_Level_geq_go(v_u_u2082_4332_, v_v_4333_);
if (v___x_4335_ == 0)
{
goto v___jp_4321_;
}
else
{
return v___x_4335_;
}
}
else
{
return v___x_4334_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_geq_go___boxed(lean_object* v_u_4353_, lean_object* v_v_4354_){
_start:
{
uint8_t v_res_4355_; lean_object* v_r_4356_; 
v_res_4355_ = l___private_Lean_Level_0__Lean_Level_geq_go(v_u_4353_, v_v_4354_);
lean_dec(v_v_4354_);
lean_dec(v_u_4353_);
v_r_4356_ = lean_box(v_res_4355_);
return v_r_4356_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_geq_go_match__1_splitter___redArg(lean_object* v_u_4357_, lean_object* v_v_4358_, lean_object* v_h__1_4359_, lean_object* v_h__2_4360_, lean_object* v_h__3_4361_, lean_object* v_h__4_4362_, lean_object* v_h__5_4363_, lean_object* v_h__6_4364_){
_start:
{
switch(lean_obj_tag(v_v_4358_))
{
case 0:
{
lean_object* v___x_4365_; 
lean_dec(v_h__6_4364_);
lean_dec(v_h__5_4363_);
lean_dec(v_h__4_4362_);
lean_dec(v_h__3_4361_);
lean_dec(v_h__2_4360_);
v___x_4365_ = lean_apply_1(v_h__1_4359_, v_u_4357_);
return v___x_4365_;
}
case 2:
{
lean_object* v_a_4366_; lean_object* v_a_4367_; lean_object* v___x_4368_; 
lean_dec(v_h__6_4364_);
lean_dec(v_h__5_4363_);
lean_dec(v_h__4_4362_);
lean_dec(v_h__3_4361_);
lean_dec(v_h__1_4359_);
v_a_4366_ = lean_ctor_get(v_v_4358_, 0);
lean_inc(v_a_4366_);
v_a_4367_ = lean_ctor_get(v_v_4358_, 1);
lean_inc(v_a_4367_);
lean_dec_ref_known(v_v_4358_, 2);
v___x_4368_ = lean_apply_3(v_h__2_4360_, v_u_4357_, v_a_4366_, v_a_4367_);
return v___x_4368_;
}
case 1:
{
lean_dec(v_h__2_4360_);
lean_dec(v_h__1_4359_);
switch(lean_obj_tag(v_u_4357_))
{
case 2:
{
lean_object* v_a_4369_; lean_object* v_a_4370_; lean_object* v___x_4371_; 
lean_dec(v_h__6_4364_);
lean_dec(v_h__5_4363_);
lean_dec(v_h__4_4362_);
v_a_4369_ = lean_ctor_get(v_u_4357_, 0);
lean_inc(v_a_4369_);
v_a_4370_ = lean_ctor_get(v_u_4357_, 1);
lean_inc(v_a_4370_);
lean_dec_ref_known(v_u_4357_, 2);
v___x_4371_ = lean_apply_5(v_h__3_4361_, v_a_4369_, v_a_4370_, v_v_4358_, lean_box(0), lean_box(0));
return v___x_4371_;
}
case 3:
{
lean_object* v_a_4372_; lean_object* v_a_4373_; lean_object* v___x_4374_; 
lean_dec(v_h__6_4364_);
lean_dec(v_h__5_4363_);
lean_dec(v_h__3_4361_);
v_a_4372_ = lean_ctor_get(v_u_4357_, 0);
lean_inc(v_a_4372_);
v_a_4373_ = lean_ctor_get(v_u_4357_, 1);
lean_inc(v_a_4373_);
lean_dec_ref_known(v_u_4357_, 2);
v___x_4374_ = lean_apply_5(v_h__4_4362_, v_a_4372_, v_a_4373_, v_v_4358_, lean_box(0), lean_box(0));
return v___x_4374_;
}
case 1:
{
lean_object* v_a_4375_; lean_object* v_a_4376_; lean_object* v___x_4377_; 
lean_dec(v_h__6_4364_);
lean_dec(v_h__4_4362_);
lean_dec(v_h__3_4361_);
v_a_4375_ = lean_ctor_get(v_v_4358_, 0);
lean_inc(v_a_4375_);
lean_dec_ref_known(v_v_4358_, 1);
v_a_4376_ = lean_ctor_get(v_u_4357_, 0);
lean_inc(v_a_4376_);
lean_dec_ref_known(v_u_4357_, 1);
v___x_4377_ = lean_apply_2(v_h__5_4363_, v_a_4376_, v_a_4375_);
return v___x_4377_;
}
default: 
{
lean_object* v___x_4378_; 
lean_dec(v_h__5_4363_);
lean_dec(v_h__4_4362_);
lean_dec(v_h__3_4361_);
v___x_4378_ = lean_apply_7(v_h__6_4364_, v_u_4357_, v_v_4358_, lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_4378_;
}
}
}
default: 
{
lean_dec(v_h__5_4363_);
lean_dec(v_h__2_4360_);
lean_dec(v_h__1_4359_);
switch(lean_obj_tag(v_u_4357_))
{
case 2:
{
lean_object* v_a_4379_; lean_object* v_a_4380_; lean_object* v___x_4381_; 
lean_dec(v_h__6_4364_);
lean_dec(v_h__4_4362_);
v_a_4379_ = lean_ctor_get(v_u_4357_, 0);
lean_inc(v_a_4379_);
v_a_4380_ = lean_ctor_get(v_u_4357_, 1);
lean_inc(v_a_4380_);
lean_dec_ref_known(v_u_4357_, 2);
v___x_4381_ = lean_apply_5(v_h__3_4361_, v_a_4379_, v_a_4380_, v_v_4358_, lean_box(0), lean_box(0));
return v___x_4381_;
}
case 3:
{
lean_object* v_a_4382_; lean_object* v_a_4383_; lean_object* v___x_4384_; 
lean_dec(v_h__6_4364_);
lean_dec(v_h__3_4361_);
v_a_4382_ = lean_ctor_get(v_u_4357_, 0);
lean_inc(v_a_4382_);
v_a_4383_ = lean_ctor_get(v_u_4357_, 1);
lean_inc(v_a_4383_);
lean_dec_ref_known(v_u_4357_, 2);
v___x_4384_ = lean_apply_5(v_h__4_4362_, v_a_4382_, v_a_4383_, v_v_4358_, lean_box(0), lean_box(0));
return v___x_4384_;
}
default: 
{
lean_object* v___x_4385_; 
lean_dec(v_h__4_4362_);
lean_dec(v_h__3_4361_);
v___x_4385_ = lean_apply_7(v_h__6_4364_, v_u_4357_, v_v_4358_, lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_4385_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_geq_go_match__1_splitter(lean_object* v_motive_4386_, lean_object* v_u_4387_, lean_object* v_v_4388_, lean_object* v_h__1_4389_, lean_object* v_h__2_4390_, lean_object* v_h__3_4391_, lean_object* v_h__4_4392_, lean_object* v_h__5_4393_, lean_object* v_h__6_4394_){
_start:
{
switch(lean_obj_tag(v_v_4388_))
{
case 0:
{
lean_object* v___x_4395_; 
lean_dec(v_h__6_4394_);
lean_dec(v_h__5_4393_);
lean_dec(v_h__4_4392_);
lean_dec(v_h__3_4391_);
lean_dec(v_h__2_4390_);
v___x_4395_ = lean_apply_1(v_h__1_4389_, v_u_4387_);
return v___x_4395_;
}
case 2:
{
lean_object* v_a_4396_; lean_object* v_a_4397_; lean_object* v___x_4398_; 
lean_dec(v_h__6_4394_);
lean_dec(v_h__5_4393_);
lean_dec(v_h__4_4392_);
lean_dec(v_h__3_4391_);
lean_dec(v_h__1_4389_);
v_a_4396_ = lean_ctor_get(v_v_4388_, 0);
lean_inc(v_a_4396_);
v_a_4397_ = lean_ctor_get(v_v_4388_, 1);
lean_inc(v_a_4397_);
lean_dec_ref_known(v_v_4388_, 2);
v___x_4398_ = lean_apply_3(v_h__2_4390_, v_u_4387_, v_a_4396_, v_a_4397_);
return v___x_4398_;
}
case 1:
{
lean_dec(v_h__2_4390_);
lean_dec(v_h__1_4389_);
switch(lean_obj_tag(v_u_4387_))
{
case 2:
{
lean_object* v_a_4399_; lean_object* v_a_4400_; lean_object* v___x_4401_; 
lean_dec(v_h__6_4394_);
lean_dec(v_h__5_4393_);
lean_dec(v_h__4_4392_);
v_a_4399_ = lean_ctor_get(v_u_4387_, 0);
lean_inc(v_a_4399_);
v_a_4400_ = lean_ctor_get(v_u_4387_, 1);
lean_inc(v_a_4400_);
lean_dec_ref_known(v_u_4387_, 2);
v___x_4401_ = lean_apply_5(v_h__3_4391_, v_a_4399_, v_a_4400_, v_v_4388_, lean_box(0), lean_box(0));
return v___x_4401_;
}
case 3:
{
lean_object* v_a_4402_; lean_object* v_a_4403_; lean_object* v___x_4404_; 
lean_dec(v_h__6_4394_);
lean_dec(v_h__5_4393_);
lean_dec(v_h__3_4391_);
v_a_4402_ = lean_ctor_get(v_u_4387_, 0);
lean_inc(v_a_4402_);
v_a_4403_ = lean_ctor_get(v_u_4387_, 1);
lean_inc(v_a_4403_);
lean_dec_ref_known(v_u_4387_, 2);
v___x_4404_ = lean_apply_5(v_h__4_4392_, v_a_4402_, v_a_4403_, v_v_4388_, lean_box(0), lean_box(0));
return v___x_4404_;
}
case 1:
{
lean_object* v_a_4405_; lean_object* v_a_4406_; lean_object* v___x_4407_; 
lean_dec(v_h__6_4394_);
lean_dec(v_h__4_4392_);
lean_dec(v_h__3_4391_);
v_a_4405_ = lean_ctor_get(v_v_4388_, 0);
lean_inc(v_a_4405_);
lean_dec_ref_known(v_v_4388_, 1);
v_a_4406_ = lean_ctor_get(v_u_4387_, 0);
lean_inc(v_a_4406_);
lean_dec_ref_known(v_u_4387_, 1);
v___x_4407_ = lean_apply_2(v_h__5_4393_, v_a_4406_, v_a_4405_);
return v___x_4407_;
}
default: 
{
lean_object* v___x_4408_; 
lean_dec(v_h__5_4393_);
lean_dec(v_h__4_4392_);
lean_dec(v_h__3_4391_);
v___x_4408_ = lean_apply_7(v_h__6_4394_, v_u_4387_, v_v_4388_, lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_4408_;
}
}
}
default: 
{
lean_dec(v_h__5_4393_);
lean_dec(v_h__2_4390_);
lean_dec(v_h__1_4389_);
switch(lean_obj_tag(v_u_4387_))
{
case 2:
{
lean_object* v_a_4409_; lean_object* v_a_4410_; lean_object* v___x_4411_; 
lean_dec(v_h__6_4394_);
lean_dec(v_h__4_4392_);
v_a_4409_ = lean_ctor_get(v_u_4387_, 0);
lean_inc(v_a_4409_);
v_a_4410_ = lean_ctor_get(v_u_4387_, 1);
lean_inc(v_a_4410_);
lean_dec_ref_known(v_u_4387_, 2);
v___x_4411_ = lean_apply_5(v_h__3_4391_, v_a_4409_, v_a_4410_, v_v_4388_, lean_box(0), lean_box(0));
return v___x_4411_;
}
case 3:
{
lean_object* v_a_4412_; lean_object* v_a_4413_; lean_object* v___x_4414_; 
lean_dec(v_h__6_4394_);
lean_dec(v_h__3_4391_);
v_a_4412_ = lean_ctor_get(v_u_4387_, 0);
lean_inc(v_a_4412_);
v_a_4413_ = lean_ctor_get(v_u_4387_, 1);
lean_inc(v_a_4413_);
lean_dec_ref_known(v_u_4387_, 2);
v___x_4414_ = lean_apply_5(v_h__4_4392_, v_a_4412_, v_a_4413_, v_v_4388_, lean_box(0), lean_box(0));
return v___x_4414_;
}
default: 
{
lean_object* v___x_4415_; 
lean_dec(v_h__4_4392_);
lean_dec(v_h__3_4391_);
v___x_4415_ = lean_apply_7(v_h__6_4394_, v_u_4387_, v_v_4388_, lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_4415_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_isIMax_match__1_splitter___redArg(lean_object* v_x_4416_, lean_object* v_h__1_4417_, lean_object* v_h__2_4418_){
_start:
{
if (lean_obj_tag(v_x_4416_) == 3)
{
lean_object* v_a_4419_; lean_object* v_a_4420_; lean_object* v___x_4421_; 
lean_dec(v_h__2_4418_);
v_a_4419_ = lean_ctor_get(v_x_4416_, 0);
lean_inc(v_a_4419_);
v_a_4420_ = lean_ctor_get(v_x_4416_, 1);
lean_inc(v_a_4420_);
lean_dec_ref_known(v_x_4416_, 2);
v___x_4421_ = lean_apply_2(v_h__1_4417_, v_a_4419_, v_a_4420_);
return v___x_4421_;
}
else
{
lean_object* v___x_4422_; 
lean_dec(v_h__1_4417_);
v___x_4422_ = lean_apply_2(v_h__2_4418_, v_x_4416_, lean_box(0));
return v___x_4422_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_isIMax_match__1_splitter(lean_object* v_motive_4423_, lean_object* v_x_4424_, lean_object* v_h__1_4425_, lean_object* v_h__2_4426_){
_start:
{
if (lean_obj_tag(v_x_4424_) == 3)
{
lean_object* v_a_4427_; lean_object* v_a_4428_; lean_object* v___x_4429_; 
lean_dec(v_h__2_4426_);
v_a_4427_ = lean_ctor_get(v_x_4424_, 0);
lean_inc(v_a_4427_);
v_a_4428_ = lean_ctor_get(v_x_4424_, 1);
lean_inc(v_a_4428_);
lean_dec_ref_known(v_x_4424_, 2);
v___x_4429_ = lean_apply_2(v_h__1_4425_, v_a_4427_, v_a_4428_);
return v___x_4429_;
}
else
{
lean_object* v___x_4430_; 
lean_dec(v_h__1_4425_);
v___x_4430_ = lean_apply_2(v_h__2_4426_, v_x_4424_, lean_box(0));
return v___x_4430_;
}
}
}
LEAN_EXPORT uint8_t lean_level_geq(lean_object* v_u_4431_, lean_object* v_v_4432_){
_start:
{
uint8_t v___x_4433_; 
v___x_4433_ = lean_level_eq(v_u_4431_, v_v_4432_);
if (v___x_4433_ == 0)
{
lean_object* v___x_4434_; lean_object* v___x_4435_; uint8_t v___x_4436_; 
v___x_4434_ = l_Lean_Level_normalize(v_u_4431_);
v___x_4435_ = l_Lean_Level_normalize(v_v_4432_);
v___x_4436_ = l___private_Lean_Level_0__Lean_Level_geq_go(v___x_4434_, v___x_4435_);
lean_dec(v___x_4435_);
lean_dec(v___x_4434_);
if (v___x_4436_ == 0)
{
lean_object* v___x_4437_; lean_object* v___x_4438_; uint8_t v___x_4439_; 
v___x_4437_ = l_Lean_Level_Canonical_normalize(v_v_4432_);
v___x_4438_ = l_Lean_Level_Canonical_normalize(v_u_4431_);
v___x_4439_ = l_Lean_Level_Canonical_NormLevel_le(v___x_4437_, v___x_4438_);
return v___x_4439_;
}
else
{
lean_dec(v_v_4432_);
lean_dec(v_u_4431_);
return v___x_4436_;
}
}
else
{
lean_dec(v_v_4432_);
lean_dec(v_u_4431_);
return v___x_4433_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_geq___boxed(lean_object* v_u_4440_, lean_object* v_v_4441_){
_start:
{
uint8_t v_res_4442_; lean_object* v_r_4443_; 
v_res_4442_ = lean_level_geq(v_u_4440_, v_v_4441_);
v_r_4443_ = lean_box(v_res_4442_);
return v_r_4443_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_collectMVars_spec__1___redArg(lean_object* v_k_4444_, lean_object* v_v_4445_, lean_object* v_t_4446_){
_start:
{
if (lean_obj_tag(v_t_4446_) == 0)
{
lean_object* v_size_4447_; lean_object* v_k_4448_; lean_object* v_v_4449_; lean_object* v_l_4450_; lean_object* v_r_4451_; lean_object* v___x_4453_; uint8_t v_isShared_4454_; uint8_t v_isSharedCheck_4731_; 
v_size_4447_ = lean_ctor_get(v_t_4446_, 0);
v_k_4448_ = lean_ctor_get(v_t_4446_, 1);
v_v_4449_ = lean_ctor_get(v_t_4446_, 2);
v_l_4450_ = lean_ctor_get(v_t_4446_, 3);
v_r_4451_ = lean_ctor_get(v_t_4446_, 4);
v_isSharedCheck_4731_ = !lean_is_exclusive(v_t_4446_);
if (v_isSharedCheck_4731_ == 0)
{
v___x_4453_ = v_t_4446_;
v_isShared_4454_ = v_isSharedCheck_4731_;
goto v_resetjp_4452_;
}
else
{
lean_inc(v_r_4451_);
lean_inc(v_l_4450_);
lean_inc(v_v_4449_);
lean_inc(v_k_4448_);
lean_inc(v_size_4447_);
lean_dec(v_t_4446_);
v___x_4453_ = lean_box(0);
v_isShared_4454_ = v_isSharedCheck_4731_;
goto v_resetjp_4452_;
}
v_resetjp_4452_:
{
uint8_t v___x_4455_; 
v___x_4455_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_4444_, v_k_4448_);
switch(v___x_4455_)
{
case 0:
{
lean_object* v_impl_4456_; lean_object* v___x_4457_; 
lean_dec(v_size_4447_);
v_impl_4456_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_collectMVars_spec__1___redArg(v_k_4444_, v_v_4445_, v_l_4450_);
v___x_4457_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_r_4451_) == 0)
{
lean_object* v_size_4458_; lean_object* v_size_4459_; lean_object* v_k_4460_; lean_object* v_v_4461_; lean_object* v_l_4462_; lean_object* v_r_4463_; lean_object* v___x_4464_; lean_object* v___x_4465_; uint8_t v___x_4466_; 
v_size_4458_ = lean_ctor_get(v_r_4451_, 0);
v_size_4459_ = lean_ctor_get(v_impl_4456_, 0);
v_k_4460_ = lean_ctor_get(v_impl_4456_, 1);
v_v_4461_ = lean_ctor_get(v_impl_4456_, 2);
v_l_4462_ = lean_ctor_get(v_impl_4456_, 3);
v_r_4463_ = lean_ctor_get(v_impl_4456_, 4);
lean_inc(v_r_4463_);
v___x_4464_ = lean_unsigned_to_nat(3u);
v___x_4465_ = lean_nat_mul(v___x_4464_, v_size_4458_);
v___x_4466_ = lean_nat_dec_lt(v___x_4465_, v_size_4459_);
lean_dec(v___x_4465_);
if (v___x_4466_ == 0)
{
lean_object* v___x_4467_; lean_object* v___x_4468_; lean_object* v___x_4470_; 
lean_dec(v_r_4463_);
v___x_4467_ = lean_nat_add(v___x_4457_, v_size_4459_);
v___x_4468_ = lean_nat_add(v___x_4467_, v_size_4458_);
lean_dec(v___x_4467_);
if (v_isShared_4454_ == 0)
{
lean_ctor_set(v___x_4453_, 3, v_impl_4456_);
lean_ctor_set(v___x_4453_, 0, v___x_4468_);
v___x_4470_ = v___x_4453_;
goto v_reusejp_4469_;
}
else
{
lean_object* v_reuseFailAlloc_4471_; 
v_reuseFailAlloc_4471_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4471_, 0, v___x_4468_);
lean_ctor_set(v_reuseFailAlloc_4471_, 1, v_k_4448_);
lean_ctor_set(v_reuseFailAlloc_4471_, 2, v_v_4449_);
lean_ctor_set(v_reuseFailAlloc_4471_, 3, v_impl_4456_);
lean_ctor_set(v_reuseFailAlloc_4471_, 4, v_r_4451_);
v___x_4470_ = v_reuseFailAlloc_4471_;
goto v_reusejp_4469_;
}
v_reusejp_4469_:
{
return v___x_4470_;
}
}
else
{
lean_object* v___x_4473_; uint8_t v_isShared_4474_; uint8_t v_isSharedCheck_4537_; 
lean_inc(v_l_4462_);
lean_inc(v_v_4461_);
lean_inc(v_k_4460_);
lean_inc(v_size_4459_);
v_isSharedCheck_4537_ = !lean_is_exclusive(v_impl_4456_);
if (v_isSharedCheck_4537_ == 0)
{
lean_object* v_unused_4538_; lean_object* v_unused_4539_; lean_object* v_unused_4540_; lean_object* v_unused_4541_; lean_object* v_unused_4542_; 
v_unused_4538_ = lean_ctor_get(v_impl_4456_, 4);
lean_dec(v_unused_4538_);
v_unused_4539_ = lean_ctor_get(v_impl_4456_, 3);
lean_dec(v_unused_4539_);
v_unused_4540_ = lean_ctor_get(v_impl_4456_, 2);
lean_dec(v_unused_4540_);
v_unused_4541_ = lean_ctor_get(v_impl_4456_, 1);
lean_dec(v_unused_4541_);
v_unused_4542_ = lean_ctor_get(v_impl_4456_, 0);
lean_dec(v_unused_4542_);
v___x_4473_ = v_impl_4456_;
v_isShared_4474_ = v_isSharedCheck_4537_;
goto v_resetjp_4472_;
}
else
{
lean_dec(v_impl_4456_);
v___x_4473_ = lean_box(0);
v_isShared_4474_ = v_isSharedCheck_4537_;
goto v_resetjp_4472_;
}
v_resetjp_4472_:
{
lean_object* v_size_4475_; lean_object* v_size_4476_; lean_object* v_k_4477_; lean_object* v_v_4478_; lean_object* v_l_4479_; lean_object* v_r_4480_; lean_object* v___x_4481_; lean_object* v___x_4482_; uint8_t v___x_4483_; 
v_size_4475_ = lean_ctor_get(v_l_4462_, 0);
v_size_4476_ = lean_ctor_get(v_r_4463_, 0);
v_k_4477_ = lean_ctor_get(v_r_4463_, 1);
v_v_4478_ = lean_ctor_get(v_r_4463_, 2);
v_l_4479_ = lean_ctor_get(v_r_4463_, 3);
v_r_4480_ = lean_ctor_get(v_r_4463_, 4);
v___x_4481_ = lean_unsigned_to_nat(2u);
v___x_4482_ = lean_nat_mul(v___x_4481_, v_size_4475_);
v___x_4483_ = lean_nat_dec_lt(v_size_4476_, v___x_4482_);
lean_dec(v___x_4482_);
if (v___x_4483_ == 0)
{
lean_object* v___x_4485_; uint8_t v_isShared_4486_; uint8_t v_isSharedCheck_4512_; 
lean_inc(v_r_4480_);
lean_inc(v_l_4479_);
lean_inc(v_v_4478_);
lean_inc(v_k_4477_);
v_isSharedCheck_4512_ = !lean_is_exclusive(v_r_4463_);
if (v_isSharedCheck_4512_ == 0)
{
lean_object* v_unused_4513_; lean_object* v_unused_4514_; lean_object* v_unused_4515_; lean_object* v_unused_4516_; lean_object* v_unused_4517_; 
v_unused_4513_ = lean_ctor_get(v_r_4463_, 4);
lean_dec(v_unused_4513_);
v_unused_4514_ = lean_ctor_get(v_r_4463_, 3);
lean_dec(v_unused_4514_);
v_unused_4515_ = lean_ctor_get(v_r_4463_, 2);
lean_dec(v_unused_4515_);
v_unused_4516_ = lean_ctor_get(v_r_4463_, 1);
lean_dec(v_unused_4516_);
v_unused_4517_ = lean_ctor_get(v_r_4463_, 0);
lean_dec(v_unused_4517_);
v___x_4485_ = v_r_4463_;
v_isShared_4486_ = v_isSharedCheck_4512_;
goto v_resetjp_4484_;
}
else
{
lean_dec(v_r_4463_);
v___x_4485_ = lean_box(0);
v_isShared_4486_ = v_isSharedCheck_4512_;
goto v_resetjp_4484_;
}
v_resetjp_4484_:
{
lean_object* v___x_4487_; lean_object* v___x_4488_; lean_object* v___y_4490_; lean_object* v___y_4491_; lean_object* v___y_4492_; lean_object* v___x_4500_; lean_object* v___y_4502_; 
v___x_4487_ = lean_nat_add(v___x_4457_, v_size_4459_);
lean_dec(v_size_4459_);
v___x_4488_ = lean_nat_add(v___x_4487_, v_size_4458_);
lean_dec(v___x_4487_);
v___x_4500_ = lean_nat_add(v___x_4457_, v_size_4475_);
if (lean_obj_tag(v_l_4479_) == 0)
{
lean_object* v_size_4510_; 
v_size_4510_ = lean_ctor_get(v_l_4479_, 0);
lean_inc(v_size_4510_);
v___y_4502_ = v_size_4510_;
goto v___jp_4501_;
}
else
{
lean_object* v___x_4511_; 
v___x_4511_ = lean_unsigned_to_nat(0u);
v___y_4502_ = v___x_4511_;
goto v___jp_4501_;
}
v___jp_4489_:
{
lean_object* v___x_4493_; lean_object* v___x_4495_; 
v___x_4493_ = lean_nat_add(v___y_4491_, v___y_4492_);
lean_dec(v___y_4492_);
lean_dec(v___y_4491_);
if (v_isShared_4486_ == 0)
{
lean_ctor_set(v___x_4485_, 4, v_r_4451_);
lean_ctor_set(v___x_4485_, 3, v_r_4480_);
lean_ctor_set(v___x_4485_, 2, v_v_4449_);
lean_ctor_set(v___x_4485_, 1, v_k_4448_);
lean_ctor_set(v___x_4485_, 0, v___x_4493_);
v___x_4495_ = v___x_4485_;
goto v_reusejp_4494_;
}
else
{
lean_object* v_reuseFailAlloc_4499_; 
v_reuseFailAlloc_4499_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4499_, 0, v___x_4493_);
lean_ctor_set(v_reuseFailAlloc_4499_, 1, v_k_4448_);
lean_ctor_set(v_reuseFailAlloc_4499_, 2, v_v_4449_);
lean_ctor_set(v_reuseFailAlloc_4499_, 3, v_r_4480_);
lean_ctor_set(v_reuseFailAlloc_4499_, 4, v_r_4451_);
v___x_4495_ = v_reuseFailAlloc_4499_;
goto v_reusejp_4494_;
}
v_reusejp_4494_:
{
lean_object* v___x_4497_; 
if (v_isShared_4474_ == 0)
{
lean_ctor_set(v___x_4473_, 4, v___x_4495_);
lean_ctor_set(v___x_4473_, 3, v___y_4490_);
lean_ctor_set(v___x_4473_, 2, v_v_4478_);
lean_ctor_set(v___x_4473_, 1, v_k_4477_);
lean_ctor_set(v___x_4473_, 0, v___x_4488_);
v___x_4497_ = v___x_4473_;
goto v_reusejp_4496_;
}
else
{
lean_object* v_reuseFailAlloc_4498_; 
v_reuseFailAlloc_4498_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4498_, 0, v___x_4488_);
lean_ctor_set(v_reuseFailAlloc_4498_, 1, v_k_4477_);
lean_ctor_set(v_reuseFailAlloc_4498_, 2, v_v_4478_);
lean_ctor_set(v_reuseFailAlloc_4498_, 3, v___y_4490_);
lean_ctor_set(v_reuseFailAlloc_4498_, 4, v___x_4495_);
v___x_4497_ = v_reuseFailAlloc_4498_;
goto v_reusejp_4496_;
}
v_reusejp_4496_:
{
return v___x_4497_;
}
}
}
v___jp_4501_:
{
lean_object* v___x_4503_; lean_object* v___x_4505_; 
v___x_4503_ = lean_nat_add(v___x_4500_, v___y_4502_);
lean_dec(v___y_4502_);
lean_dec(v___x_4500_);
if (v_isShared_4454_ == 0)
{
lean_ctor_set(v___x_4453_, 4, v_l_4479_);
lean_ctor_set(v___x_4453_, 3, v_l_4462_);
lean_ctor_set(v___x_4453_, 2, v_v_4461_);
lean_ctor_set(v___x_4453_, 1, v_k_4460_);
lean_ctor_set(v___x_4453_, 0, v___x_4503_);
v___x_4505_ = v___x_4453_;
goto v_reusejp_4504_;
}
else
{
lean_object* v_reuseFailAlloc_4509_; 
v_reuseFailAlloc_4509_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4509_, 0, v___x_4503_);
lean_ctor_set(v_reuseFailAlloc_4509_, 1, v_k_4460_);
lean_ctor_set(v_reuseFailAlloc_4509_, 2, v_v_4461_);
lean_ctor_set(v_reuseFailAlloc_4509_, 3, v_l_4462_);
lean_ctor_set(v_reuseFailAlloc_4509_, 4, v_l_4479_);
v___x_4505_ = v_reuseFailAlloc_4509_;
goto v_reusejp_4504_;
}
v_reusejp_4504_:
{
lean_object* v___x_4506_; 
v___x_4506_ = lean_nat_add(v___x_4457_, v_size_4458_);
if (lean_obj_tag(v_r_4480_) == 0)
{
lean_object* v_size_4507_; 
v_size_4507_ = lean_ctor_get(v_r_4480_, 0);
lean_inc(v_size_4507_);
v___y_4490_ = v___x_4505_;
v___y_4491_ = v___x_4506_;
v___y_4492_ = v_size_4507_;
goto v___jp_4489_;
}
else
{
lean_object* v___x_4508_; 
v___x_4508_ = lean_unsigned_to_nat(0u);
v___y_4490_ = v___x_4505_;
v___y_4491_ = v___x_4506_;
v___y_4492_ = v___x_4508_;
goto v___jp_4489_;
}
}
}
}
}
else
{
lean_object* v___x_4518_; lean_object* v___x_4519_; lean_object* v___x_4520_; lean_object* v___x_4521_; lean_object* v___x_4523_; 
lean_del_object(v___x_4453_);
v___x_4518_ = lean_nat_add(v___x_4457_, v_size_4459_);
lean_dec(v_size_4459_);
v___x_4519_ = lean_nat_add(v___x_4518_, v_size_4458_);
lean_dec(v___x_4518_);
v___x_4520_ = lean_nat_add(v___x_4457_, v_size_4458_);
v___x_4521_ = lean_nat_add(v___x_4520_, v_size_4476_);
lean_dec(v___x_4520_);
lean_inc_ref(v_r_4451_);
if (v_isShared_4474_ == 0)
{
lean_ctor_set(v___x_4473_, 4, v_r_4451_);
lean_ctor_set(v___x_4473_, 3, v_r_4463_);
lean_ctor_set(v___x_4473_, 2, v_v_4449_);
lean_ctor_set(v___x_4473_, 1, v_k_4448_);
lean_ctor_set(v___x_4473_, 0, v___x_4521_);
v___x_4523_ = v___x_4473_;
goto v_reusejp_4522_;
}
else
{
lean_object* v_reuseFailAlloc_4536_; 
v_reuseFailAlloc_4536_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4536_, 0, v___x_4521_);
lean_ctor_set(v_reuseFailAlloc_4536_, 1, v_k_4448_);
lean_ctor_set(v_reuseFailAlloc_4536_, 2, v_v_4449_);
lean_ctor_set(v_reuseFailAlloc_4536_, 3, v_r_4463_);
lean_ctor_set(v_reuseFailAlloc_4536_, 4, v_r_4451_);
v___x_4523_ = v_reuseFailAlloc_4536_;
goto v_reusejp_4522_;
}
v_reusejp_4522_:
{
lean_object* v___x_4525_; uint8_t v_isShared_4526_; uint8_t v_isSharedCheck_4530_; 
v_isSharedCheck_4530_ = !lean_is_exclusive(v_r_4451_);
if (v_isSharedCheck_4530_ == 0)
{
lean_object* v_unused_4531_; lean_object* v_unused_4532_; lean_object* v_unused_4533_; lean_object* v_unused_4534_; lean_object* v_unused_4535_; 
v_unused_4531_ = lean_ctor_get(v_r_4451_, 4);
lean_dec(v_unused_4531_);
v_unused_4532_ = lean_ctor_get(v_r_4451_, 3);
lean_dec(v_unused_4532_);
v_unused_4533_ = lean_ctor_get(v_r_4451_, 2);
lean_dec(v_unused_4533_);
v_unused_4534_ = lean_ctor_get(v_r_4451_, 1);
lean_dec(v_unused_4534_);
v_unused_4535_ = lean_ctor_get(v_r_4451_, 0);
lean_dec(v_unused_4535_);
v___x_4525_ = v_r_4451_;
v_isShared_4526_ = v_isSharedCheck_4530_;
goto v_resetjp_4524_;
}
else
{
lean_dec(v_r_4451_);
v___x_4525_ = lean_box(0);
v_isShared_4526_ = v_isSharedCheck_4530_;
goto v_resetjp_4524_;
}
v_resetjp_4524_:
{
lean_object* v___x_4528_; 
if (v_isShared_4526_ == 0)
{
lean_ctor_set(v___x_4525_, 4, v___x_4523_);
lean_ctor_set(v___x_4525_, 3, v_l_4462_);
lean_ctor_set(v___x_4525_, 2, v_v_4461_);
lean_ctor_set(v___x_4525_, 1, v_k_4460_);
lean_ctor_set(v___x_4525_, 0, v___x_4519_);
v___x_4528_ = v___x_4525_;
goto v_reusejp_4527_;
}
else
{
lean_object* v_reuseFailAlloc_4529_; 
v_reuseFailAlloc_4529_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4529_, 0, v___x_4519_);
lean_ctor_set(v_reuseFailAlloc_4529_, 1, v_k_4460_);
lean_ctor_set(v_reuseFailAlloc_4529_, 2, v_v_4461_);
lean_ctor_set(v_reuseFailAlloc_4529_, 3, v_l_4462_);
lean_ctor_set(v_reuseFailAlloc_4529_, 4, v___x_4523_);
v___x_4528_ = v_reuseFailAlloc_4529_;
goto v_reusejp_4527_;
}
v_reusejp_4527_:
{
return v___x_4528_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_4543_; 
v_l_4543_ = lean_ctor_get(v_impl_4456_, 3);
if (lean_obj_tag(v_l_4543_) == 0)
{
lean_object* v_r_4544_; lean_object* v_k_4545_; lean_object* v_v_4546_; lean_object* v___x_4548_; uint8_t v_isShared_4549_; uint8_t v_isSharedCheck_4557_; 
lean_inc_ref(v_l_4543_);
v_r_4544_ = lean_ctor_get(v_impl_4456_, 4);
v_k_4545_ = lean_ctor_get(v_impl_4456_, 1);
v_v_4546_ = lean_ctor_get(v_impl_4456_, 2);
v_isSharedCheck_4557_ = !lean_is_exclusive(v_impl_4456_);
if (v_isSharedCheck_4557_ == 0)
{
lean_object* v_unused_4558_; lean_object* v_unused_4559_; 
v_unused_4558_ = lean_ctor_get(v_impl_4456_, 3);
lean_dec(v_unused_4558_);
v_unused_4559_ = lean_ctor_get(v_impl_4456_, 0);
lean_dec(v_unused_4559_);
v___x_4548_ = v_impl_4456_;
v_isShared_4549_ = v_isSharedCheck_4557_;
goto v_resetjp_4547_;
}
else
{
lean_inc(v_r_4544_);
lean_inc(v_v_4546_);
lean_inc(v_k_4545_);
lean_dec(v_impl_4456_);
v___x_4548_ = lean_box(0);
v_isShared_4549_ = v_isSharedCheck_4557_;
goto v_resetjp_4547_;
}
v_resetjp_4547_:
{
lean_object* v___x_4550_; lean_object* v___x_4552_; 
v___x_4550_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_4544_);
if (v_isShared_4549_ == 0)
{
lean_ctor_set(v___x_4548_, 3, v_r_4544_);
lean_ctor_set(v___x_4548_, 2, v_v_4449_);
lean_ctor_set(v___x_4548_, 1, v_k_4448_);
lean_ctor_set(v___x_4548_, 0, v___x_4457_);
v___x_4552_ = v___x_4548_;
goto v_reusejp_4551_;
}
else
{
lean_object* v_reuseFailAlloc_4556_; 
v_reuseFailAlloc_4556_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4556_, 0, v___x_4457_);
lean_ctor_set(v_reuseFailAlloc_4556_, 1, v_k_4448_);
lean_ctor_set(v_reuseFailAlloc_4556_, 2, v_v_4449_);
lean_ctor_set(v_reuseFailAlloc_4556_, 3, v_r_4544_);
lean_ctor_set(v_reuseFailAlloc_4556_, 4, v_r_4544_);
v___x_4552_ = v_reuseFailAlloc_4556_;
goto v_reusejp_4551_;
}
v_reusejp_4551_:
{
lean_object* v___x_4554_; 
if (v_isShared_4454_ == 0)
{
lean_ctor_set(v___x_4453_, 4, v___x_4552_);
lean_ctor_set(v___x_4453_, 3, v_l_4543_);
lean_ctor_set(v___x_4453_, 2, v_v_4546_);
lean_ctor_set(v___x_4453_, 1, v_k_4545_);
lean_ctor_set(v___x_4453_, 0, v___x_4550_);
v___x_4554_ = v___x_4453_;
goto v_reusejp_4553_;
}
else
{
lean_object* v_reuseFailAlloc_4555_; 
v_reuseFailAlloc_4555_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4555_, 0, v___x_4550_);
lean_ctor_set(v_reuseFailAlloc_4555_, 1, v_k_4545_);
lean_ctor_set(v_reuseFailAlloc_4555_, 2, v_v_4546_);
lean_ctor_set(v_reuseFailAlloc_4555_, 3, v_l_4543_);
lean_ctor_set(v_reuseFailAlloc_4555_, 4, v___x_4552_);
v___x_4554_ = v_reuseFailAlloc_4555_;
goto v_reusejp_4553_;
}
v_reusejp_4553_:
{
return v___x_4554_;
}
}
}
}
else
{
lean_object* v_r_4560_; 
v_r_4560_ = lean_ctor_get(v_impl_4456_, 4);
lean_inc(v_r_4560_);
if (lean_obj_tag(v_r_4560_) == 0)
{
lean_object* v_k_4561_; lean_object* v_v_4562_; lean_object* v___x_4564_; uint8_t v_isShared_4565_; uint8_t v_isSharedCheck_4585_; 
lean_inc(v_l_4543_);
v_k_4561_ = lean_ctor_get(v_impl_4456_, 1);
v_v_4562_ = lean_ctor_get(v_impl_4456_, 2);
v_isSharedCheck_4585_ = !lean_is_exclusive(v_impl_4456_);
if (v_isSharedCheck_4585_ == 0)
{
lean_object* v_unused_4586_; lean_object* v_unused_4587_; lean_object* v_unused_4588_; 
v_unused_4586_ = lean_ctor_get(v_impl_4456_, 4);
lean_dec(v_unused_4586_);
v_unused_4587_ = lean_ctor_get(v_impl_4456_, 3);
lean_dec(v_unused_4587_);
v_unused_4588_ = lean_ctor_get(v_impl_4456_, 0);
lean_dec(v_unused_4588_);
v___x_4564_ = v_impl_4456_;
v_isShared_4565_ = v_isSharedCheck_4585_;
goto v_resetjp_4563_;
}
else
{
lean_inc(v_v_4562_);
lean_inc(v_k_4561_);
lean_dec(v_impl_4456_);
v___x_4564_ = lean_box(0);
v_isShared_4565_ = v_isSharedCheck_4585_;
goto v_resetjp_4563_;
}
v_resetjp_4563_:
{
lean_object* v_k_4566_; lean_object* v_v_4567_; lean_object* v___x_4569_; uint8_t v_isShared_4570_; uint8_t v_isSharedCheck_4581_; 
v_k_4566_ = lean_ctor_get(v_r_4560_, 1);
v_v_4567_ = lean_ctor_get(v_r_4560_, 2);
v_isSharedCheck_4581_ = !lean_is_exclusive(v_r_4560_);
if (v_isSharedCheck_4581_ == 0)
{
lean_object* v_unused_4582_; lean_object* v_unused_4583_; lean_object* v_unused_4584_; 
v_unused_4582_ = lean_ctor_get(v_r_4560_, 4);
lean_dec(v_unused_4582_);
v_unused_4583_ = lean_ctor_get(v_r_4560_, 3);
lean_dec(v_unused_4583_);
v_unused_4584_ = lean_ctor_get(v_r_4560_, 0);
lean_dec(v_unused_4584_);
v___x_4569_ = v_r_4560_;
v_isShared_4570_ = v_isSharedCheck_4581_;
goto v_resetjp_4568_;
}
else
{
lean_inc(v_v_4567_);
lean_inc(v_k_4566_);
lean_dec(v_r_4560_);
v___x_4569_ = lean_box(0);
v_isShared_4570_ = v_isSharedCheck_4581_;
goto v_resetjp_4568_;
}
v_resetjp_4568_:
{
lean_object* v___x_4571_; lean_object* v___x_4573_; 
v___x_4571_ = lean_unsigned_to_nat(3u);
if (v_isShared_4570_ == 0)
{
lean_ctor_set(v___x_4569_, 4, v_l_4543_);
lean_ctor_set(v___x_4569_, 3, v_l_4543_);
lean_ctor_set(v___x_4569_, 2, v_v_4562_);
lean_ctor_set(v___x_4569_, 1, v_k_4561_);
lean_ctor_set(v___x_4569_, 0, v___x_4457_);
v___x_4573_ = v___x_4569_;
goto v_reusejp_4572_;
}
else
{
lean_object* v_reuseFailAlloc_4580_; 
v_reuseFailAlloc_4580_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4580_, 0, v___x_4457_);
lean_ctor_set(v_reuseFailAlloc_4580_, 1, v_k_4561_);
lean_ctor_set(v_reuseFailAlloc_4580_, 2, v_v_4562_);
lean_ctor_set(v_reuseFailAlloc_4580_, 3, v_l_4543_);
lean_ctor_set(v_reuseFailAlloc_4580_, 4, v_l_4543_);
v___x_4573_ = v_reuseFailAlloc_4580_;
goto v_reusejp_4572_;
}
v_reusejp_4572_:
{
lean_object* v___x_4575_; 
if (v_isShared_4565_ == 0)
{
lean_ctor_set(v___x_4564_, 4, v_l_4543_);
lean_ctor_set(v___x_4564_, 2, v_v_4449_);
lean_ctor_set(v___x_4564_, 1, v_k_4448_);
lean_ctor_set(v___x_4564_, 0, v___x_4457_);
v___x_4575_ = v___x_4564_;
goto v_reusejp_4574_;
}
else
{
lean_object* v_reuseFailAlloc_4579_; 
v_reuseFailAlloc_4579_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4579_, 0, v___x_4457_);
lean_ctor_set(v_reuseFailAlloc_4579_, 1, v_k_4448_);
lean_ctor_set(v_reuseFailAlloc_4579_, 2, v_v_4449_);
lean_ctor_set(v_reuseFailAlloc_4579_, 3, v_l_4543_);
lean_ctor_set(v_reuseFailAlloc_4579_, 4, v_l_4543_);
v___x_4575_ = v_reuseFailAlloc_4579_;
goto v_reusejp_4574_;
}
v_reusejp_4574_:
{
lean_object* v___x_4577_; 
if (v_isShared_4454_ == 0)
{
lean_ctor_set(v___x_4453_, 4, v___x_4575_);
lean_ctor_set(v___x_4453_, 3, v___x_4573_);
lean_ctor_set(v___x_4453_, 2, v_v_4567_);
lean_ctor_set(v___x_4453_, 1, v_k_4566_);
lean_ctor_set(v___x_4453_, 0, v___x_4571_);
v___x_4577_ = v___x_4453_;
goto v_reusejp_4576_;
}
else
{
lean_object* v_reuseFailAlloc_4578_; 
v_reuseFailAlloc_4578_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4578_, 0, v___x_4571_);
lean_ctor_set(v_reuseFailAlloc_4578_, 1, v_k_4566_);
lean_ctor_set(v_reuseFailAlloc_4578_, 2, v_v_4567_);
lean_ctor_set(v_reuseFailAlloc_4578_, 3, v___x_4573_);
lean_ctor_set(v_reuseFailAlloc_4578_, 4, v___x_4575_);
v___x_4577_ = v_reuseFailAlloc_4578_;
goto v_reusejp_4576_;
}
v_reusejp_4576_:
{
return v___x_4577_;
}
}
}
}
}
}
else
{
lean_object* v___x_4589_; lean_object* v___x_4591_; 
v___x_4589_ = lean_unsigned_to_nat(2u);
if (v_isShared_4454_ == 0)
{
lean_ctor_set(v___x_4453_, 4, v_r_4560_);
lean_ctor_set(v___x_4453_, 3, v_impl_4456_);
lean_ctor_set(v___x_4453_, 0, v___x_4589_);
v___x_4591_ = v___x_4453_;
goto v_reusejp_4590_;
}
else
{
lean_object* v_reuseFailAlloc_4592_; 
v_reuseFailAlloc_4592_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4592_, 0, v___x_4589_);
lean_ctor_set(v_reuseFailAlloc_4592_, 1, v_k_4448_);
lean_ctor_set(v_reuseFailAlloc_4592_, 2, v_v_4449_);
lean_ctor_set(v_reuseFailAlloc_4592_, 3, v_impl_4456_);
lean_ctor_set(v_reuseFailAlloc_4592_, 4, v_r_4560_);
v___x_4591_ = v_reuseFailAlloc_4592_;
goto v_reusejp_4590_;
}
v_reusejp_4590_:
{
return v___x_4591_;
}
}
}
}
}
case 1:
{
lean_object* v___x_4594_; 
lean_dec(v_v_4449_);
lean_dec(v_k_4448_);
if (v_isShared_4454_ == 0)
{
lean_ctor_set(v___x_4453_, 2, v_v_4445_);
lean_ctor_set(v___x_4453_, 1, v_k_4444_);
v___x_4594_ = v___x_4453_;
goto v_reusejp_4593_;
}
else
{
lean_object* v_reuseFailAlloc_4595_; 
v_reuseFailAlloc_4595_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4595_, 0, v_size_4447_);
lean_ctor_set(v_reuseFailAlloc_4595_, 1, v_k_4444_);
lean_ctor_set(v_reuseFailAlloc_4595_, 2, v_v_4445_);
lean_ctor_set(v_reuseFailAlloc_4595_, 3, v_l_4450_);
lean_ctor_set(v_reuseFailAlloc_4595_, 4, v_r_4451_);
v___x_4594_ = v_reuseFailAlloc_4595_;
goto v_reusejp_4593_;
}
v_reusejp_4593_:
{
return v___x_4594_;
}
}
default: 
{
lean_object* v_impl_4596_; lean_object* v___x_4597_; 
lean_dec(v_size_4447_);
v_impl_4596_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_collectMVars_spec__1___redArg(v_k_4444_, v_v_4445_, v_r_4451_);
v___x_4597_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_l_4450_) == 0)
{
lean_object* v_size_4598_; lean_object* v_size_4599_; lean_object* v_k_4600_; lean_object* v_v_4601_; lean_object* v_l_4602_; lean_object* v_r_4603_; lean_object* v___x_4604_; lean_object* v___x_4605_; uint8_t v___x_4606_; 
v_size_4598_ = lean_ctor_get(v_l_4450_, 0);
v_size_4599_ = lean_ctor_get(v_impl_4596_, 0);
v_k_4600_ = lean_ctor_get(v_impl_4596_, 1);
v_v_4601_ = lean_ctor_get(v_impl_4596_, 2);
v_l_4602_ = lean_ctor_get(v_impl_4596_, 3);
lean_inc(v_l_4602_);
v_r_4603_ = lean_ctor_get(v_impl_4596_, 4);
v___x_4604_ = lean_unsigned_to_nat(3u);
v___x_4605_ = lean_nat_mul(v___x_4604_, v_size_4598_);
v___x_4606_ = lean_nat_dec_lt(v___x_4605_, v_size_4599_);
lean_dec(v___x_4605_);
if (v___x_4606_ == 0)
{
lean_object* v___x_4607_; lean_object* v___x_4608_; lean_object* v___x_4610_; 
lean_dec(v_l_4602_);
v___x_4607_ = lean_nat_add(v___x_4597_, v_size_4598_);
v___x_4608_ = lean_nat_add(v___x_4607_, v_size_4599_);
lean_dec(v___x_4607_);
if (v_isShared_4454_ == 0)
{
lean_ctor_set(v___x_4453_, 4, v_impl_4596_);
lean_ctor_set(v___x_4453_, 0, v___x_4608_);
v___x_4610_ = v___x_4453_;
goto v_reusejp_4609_;
}
else
{
lean_object* v_reuseFailAlloc_4611_; 
v_reuseFailAlloc_4611_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4611_, 0, v___x_4608_);
lean_ctor_set(v_reuseFailAlloc_4611_, 1, v_k_4448_);
lean_ctor_set(v_reuseFailAlloc_4611_, 2, v_v_4449_);
lean_ctor_set(v_reuseFailAlloc_4611_, 3, v_l_4450_);
lean_ctor_set(v_reuseFailAlloc_4611_, 4, v_impl_4596_);
v___x_4610_ = v_reuseFailAlloc_4611_;
goto v_reusejp_4609_;
}
v_reusejp_4609_:
{
return v___x_4610_;
}
}
else
{
lean_object* v___x_4613_; uint8_t v_isShared_4614_; uint8_t v_isSharedCheck_4675_; 
lean_inc(v_r_4603_);
lean_inc(v_v_4601_);
lean_inc(v_k_4600_);
lean_inc(v_size_4599_);
v_isSharedCheck_4675_ = !lean_is_exclusive(v_impl_4596_);
if (v_isSharedCheck_4675_ == 0)
{
lean_object* v_unused_4676_; lean_object* v_unused_4677_; lean_object* v_unused_4678_; lean_object* v_unused_4679_; lean_object* v_unused_4680_; 
v_unused_4676_ = lean_ctor_get(v_impl_4596_, 4);
lean_dec(v_unused_4676_);
v_unused_4677_ = lean_ctor_get(v_impl_4596_, 3);
lean_dec(v_unused_4677_);
v_unused_4678_ = lean_ctor_get(v_impl_4596_, 2);
lean_dec(v_unused_4678_);
v_unused_4679_ = lean_ctor_get(v_impl_4596_, 1);
lean_dec(v_unused_4679_);
v_unused_4680_ = lean_ctor_get(v_impl_4596_, 0);
lean_dec(v_unused_4680_);
v___x_4613_ = v_impl_4596_;
v_isShared_4614_ = v_isSharedCheck_4675_;
goto v_resetjp_4612_;
}
else
{
lean_dec(v_impl_4596_);
v___x_4613_ = lean_box(0);
v_isShared_4614_ = v_isSharedCheck_4675_;
goto v_resetjp_4612_;
}
v_resetjp_4612_:
{
lean_object* v_size_4615_; lean_object* v_k_4616_; lean_object* v_v_4617_; lean_object* v_l_4618_; lean_object* v_r_4619_; lean_object* v_size_4620_; lean_object* v___x_4621_; lean_object* v___x_4622_; uint8_t v___x_4623_; 
v_size_4615_ = lean_ctor_get(v_l_4602_, 0);
v_k_4616_ = lean_ctor_get(v_l_4602_, 1);
v_v_4617_ = lean_ctor_get(v_l_4602_, 2);
v_l_4618_ = lean_ctor_get(v_l_4602_, 3);
v_r_4619_ = lean_ctor_get(v_l_4602_, 4);
v_size_4620_ = lean_ctor_get(v_r_4603_, 0);
v___x_4621_ = lean_unsigned_to_nat(2u);
v___x_4622_ = lean_nat_mul(v___x_4621_, v_size_4620_);
v___x_4623_ = lean_nat_dec_lt(v_size_4615_, v___x_4622_);
lean_dec(v___x_4622_);
if (v___x_4623_ == 0)
{
lean_object* v___x_4625_; uint8_t v_isShared_4626_; uint8_t v_isSharedCheck_4651_; 
lean_inc(v_r_4619_);
lean_inc(v_l_4618_);
lean_inc(v_v_4617_);
lean_inc(v_k_4616_);
v_isSharedCheck_4651_ = !lean_is_exclusive(v_l_4602_);
if (v_isSharedCheck_4651_ == 0)
{
lean_object* v_unused_4652_; lean_object* v_unused_4653_; lean_object* v_unused_4654_; lean_object* v_unused_4655_; lean_object* v_unused_4656_; 
v_unused_4652_ = lean_ctor_get(v_l_4602_, 4);
lean_dec(v_unused_4652_);
v_unused_4653_ = lean_ctor_get(v_l_4602_, 3);
lean_dec(v_unused_4653_);
v_unused_4654_ = lean_ctor_get(v_l_4602_, 2);
lean_dec(v_unused_4654_);
v_unused_4655_ = lean_ctor_get(v_l_4602_, 1);
lean_dec(v_unused_4655_);
v_unused_4656_ = lean_ctor_get(v_l_4602_, 0);
lean_dec(v_unused_4656_);
v___x_4625_ = v_l_4602_;
v_isShared_4626_ = v_isSharedCheck_4651_;
goto v_resetjp_4624_;
}
else
{
lean_dec(v_l_4602_);
v___x_4625_ = lean_box(0);
v_isShared_4626_ = v_isSharedCheck_4651_;
goto v_resetjp_4624_;
}
v_resetjp_4624_:
{
lean_object* v___x_4627_; lean_object* v___x_4628_; lean_object* v___y_4630_; lean_object* v___y_4631_; lean_object* v___y_4632_; lean_object* v___y_4641_; 
v___x_4627_ = lean_nat_add(v___x_4597_, v_size_4598_);
v___x_4628_ = lean_nat_add(v___x_4627_, v_size_4599_);
lean_dec(v_size_4599_);
if (lean_obj_tag(v_l_4618_) == 0)
{
lean_object* v_size_4649_; 
v_size_4649_ = lean_ctor_get(v_l_4618_, 0);
lean_inc(v_size_4649_);
v___y_4641_ = v_size_4649_;
goto v___jp_4640_;
}
else
{
lean_object* v___x_4650_; 
v___x_4650_ = lean_unsigned_to_nat(0u);
v___y_4641_ = v___x_4650_;
goto v___jp_4640_;
}
v___jp_4629_:
{
lean_object* v___x_4633_; lean_object* v___x_4635_; 
v___x_4633_ = lean_nat_add(v___y_4631_, v___y_4632_);
lean_dec(v___y_4632_);
lean_dec(v___y_4631_);
if (v_isShared_4626_ == 0)
{
lean_ctor_set(v___x_4625_, 4, v_r_4603_);
lean_ctor_set(v___x_4625_, 3, v_r_4619_);
lean_ctor_set(v___x_4625_, 2, v_v_4601_);
lean_ctor_set(v___x_4625_, 1, v_k_4600_);
lean_ctor_set(v___x_4625_, 0, v___x_4633_);
v___x_4635_ = v___x_4625_;
goto v_reusejp_4634_;
}
else
{
lean_object* v_reuseFailAlloc_4639_; 
v_reuseFailAlloc_4639_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4639_, 0, v___x_4633_);
lean_ctor_set(v_reuseFailAlloc_4639_, 1, v_k_4600_);
lean_ctor_set(v_reuseFailAlloc_4639_, 2, v_v_4601_);
lean_ctor_set(v_reuseFailAlloc_4639_, 3, v_r_4619_);
lean_ctor_set(v_reuseFailAlloc_4639_, 4, v_r_4603_);
v___x_4635_ = v_reuseFailAlloc_4639_;
goto v_reusejp_4634_;
}
v_reusejp_4634_:
{
lean_object* v___x_4637_; 
if (v_isShared_4614_ == 0)
{
lean_ctor_set(v___x_4613_, 4, v___x_4635_);
lean_ctor_set(v___x_4613_, 3, v___y_4630_);
lean_ctor_set(v___x_4613_, 2, v_v_4617_);
lean_ctor_set(v___x_4613_, 1, v_k_4616_);
lean_ctor_set(v___x_4613_, 0, v___x_4628_);
v___x_4637_ = v___x_4613_;
goto v_reusejp_4636_;
}
else
{
lean_object* v_reuseFailAlloc_4638_; 
v_reuseFailAlloc_4638_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4638_, 0, v___x_4628_);
lean_ctor_set(v_reuseFailAlloc_4638_, 1, v_k_4616_);
lean_ctor_set(v_reuseFailAlloc_4638_, 2, v_v_4617_);
lean_ctor_set(v_reuseFailAlloc_4638_, 3, v___y_4630_);
lean_ctor_set(v_reuseFailAlloc_4638_, 4, v___x_4635_);
v___x_4637_ = v_reuseFailAlloc_4638_;
goto v_reusejp_4636_;
}
v_reusejp_4636_:
{
return v___x_4637_;
}
}
}
v___jp_4640_:
{
lean_object* v___x_4642_; lean_object* v___x_4644_; 
v___x_4642_ = lean_nat_add(v___x_4627_, v___y_4641_);
lean_dec(v___y_4641_);
lean_dec(v___x_4627_);
if (v_isShared_4454_ == 0)
{
lean_ctor_set(v___x_4453_, 4, v_l_4618_);
lean_ctor_set(v___x_4453_, 0, v___x_4642_);
v___x_4644_ = v___x_4453_;
goto v_reusejp_4643_;
}
else
{
lean_object* v_reuseFailAlloc_4648_; 
v_reuseFailAlloc_4648_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4648_, 0, v___x_4642_);
lean_ctor_set(v_reuseFailAlloc_4648_, 1, v_k_4448_);
lean_ctor_set(v_reuseFailAlloc_4648_, 2, v_v_4449_);
lean_ctor_set(v_reuseFailAlloc_4648_, 3, v_l_4450_);
lean_ctor_set(v_reuseFailAlloc_4648_, 4, v_l_4618_);
v___x_4644_ = v_reuseFailAlloc_4648_;
goto v_reusejp_4643_;
}
v_reusejp_4643_:
{
lean_object* v___x_4645_; 
v___x_4645_ = lean_nat_add(v___x_4597_, v_size_4620_);
if (lean_obj_tag(v_r_4619_) == 0)
{
lean_object* v_size_4646_; 
v_size_4646_ = lean_ctor_get(v_r_4619_, 0);
lean_inc(v_size_4646_);
v___y_4630_ = v___x_4644_;
v___y_4631_ = v___x_4645_;
v___y_4632_ = v_size_4646_;
goto v___jp_4629_;
}
else
{
lean_object* v___x_4647_; 
v___x_4647_ = lean_unsigned_to_nat(0u);
v___y_4630_ = v___x_4644_;
v___y_4631_ = v___x_4645_;
v___y_4632_ = v___x_4647_;
goto v___jp_4629_;
}
}
}
}
}
else
{
lean_object* v___x_4657_; lean_object* v___x_4658_; lean_object* v___x_4659_; lean_object* v___x_4661_; 
lean_del_object(v___x_4453_);
v___x_4657_ = lean_nat_add(v___x_4597_, v_size_4598_);
v___x_4658_ = lean_nat_add(v___x_4657_, v_size_4599_);
lean_dec(v_size_4599_);
v___x_4659_ = lean_nat_add(v___x_4657_, v_size_4615_);
lean_dec(v___x_4657_);
lean_inc_ref(v_l_4450_);
if (v_isShared_4614_ == 0)
{
lean_ctor_set(v___x_4613_, 4, v_l_4602_);
lean_ctor_set(v___x_4613_, 3, v_l_4450_);
lean_ctor_set(v___x_4613_, 2, v_v_4449_);
lean_ctor_set(v___x_4613_, 1, v_k_4448_);
lean_ctor_set(v___x_4613_, 0, v___x_4659_);
v___x_4661_ = v___x_4613_;
goto v_reusejp_4660_;
}
else
{
lean_object* v_reuseFailAlloc_4674_; 
v_reuseFailAlloc_4674_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4674_, 0, v___x_4659_);
lean_ctor_set(v_reuseFailAlloc_4674_, 1, v_k_4448_);
lean_ctor_set(v_reuseFailAlloc_4674_, 2, v_v_4449_);
lean_ctor_set(v_reuseFailAlloc_4674_, 3, v_l_4450_);
lean_ctor_set(v_reuseFailAlloc_4674_, 4, v_l_4602_);
v___x_4661_ = v_reuseFailAlloc_4674_;
goto v_reusejp_4660_;
}
v_reusejp_4660_:
{
lean_object* v___x_4663_; uint8_t v_isShared_4664_; uint8_t v_isSharedCheck_4668_; 
v_isSharedCheck_4668_ = !lean_is_exclusive(v_l_4450_);
if (v_isSharedCheck_4668_ == 0)
{
lean_object* v_unused_4669_; lean_object* v_unused_4670_; lean_object* v_unused_4671_; lean_object* v_unused_4672_; lean_object* v_unused_4673_; 
v_unused_4669_ = lean_ctor_get(v_l_4450_, 4);
lean_dec(v_unused_4669_);
v_unused_4670_ = lean_ctor_get(v_l_4450_, 3);
lean_dec(v_unused_4670_);
v_unused_4671_ = lean_ctor_get(v_l_4450_, 2);
lean_dec(v_unused_4671_);
v_unused_4672_ = lean_ctor_get(v_l_4450_, 1);
lean_dec(v_unused_4672_);
v_unused_4673_ = lean_ctor_get(v_l_4450_, 0);
lean_dec(v_unused_4673_);
v___x_4663_ = v_l_4450_;
v_isShared_4664_ = v_isSharedCheck_4668_;
goto v_resetjp_4662_;
}
else
{
lean_dec(v_l_4450_);
v___x_4663_ = lean_box(0);
v_isShared_4664_ = v_isSharedCheck_4668_;
goto v_resetjp_4662_;
}
v_resetjp_4662_:
{
lean_object* v___x_4666_; 
if (v_isShared_4664_ == 0)
{
lean_ctor_set(v___x_4663_, 4, v_r_4603_);
lean_ctor_set(v___x_4663_, 3, v___x_4661_);
lean_ctor_set(v___x_4663_, 2, v_v_4601_);
lean_ctor_set(v___x_4663_, 1, v_k_4600_);
lean_ctor_set(v___x_4663_, 0, v___x_4658_);
v___x_4666_ = v___x_4663_;
goto v_reusejp_4665_;
}
else
{
lean_object* v_reuseFailAlloc_4667_; 
v_reuseFailAlloc_4667_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4667_, 0, v___x_4658_);
lean_ctor_set(v_reuseFailAlloc_4667_, 1, v_k_4600_);
lean_ctor_set(v_reuseFailAlloc_4667_, 2, v_v_4601_);
lean_ctor_set(v_reuseFailAlloc_4667_, 3, v___x_4661_);
lean_ctor_set(v_reuseFailAlloc_4667_, 4, v_r_4603_);
v___x_4666_ = v_reuseFailAlloc_4667_;
goto v_reusejp_4665_;
}
v_reusejp_4665_:
{
return v___x_4666_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_4681_; 
v_l_4681_ = lean_ctor_get(v_impl_4596_, 3);
lean_inc(v_l_4681_);
if (lean_obj_tag(v_l_4681_) == 0)
{
lean_object* v_r_4682_; lean_object* v_k_4683_; lean_object* v_v_4684_; lean_object* v___x_4686_; uint8_t v_isShared_4687_; uint8_t v_isSharedCheck_4707_; 
v_r_4682_ = lean_ctor_get(v_impl_4596_, 4);
v_k_4683_ = lean_ctor_get(v_impl_4596_, 1);
v_v_4684_ = lean_ctor_get(v_impl_4596_, 2);
v_isSharedCheck_4707_ = !lean_is_exclusive(v_impl_4596_);
if (v_isSharedCheck_4707_ == 0)
{
lean_object* v_unused_4708_; lean_object* v_unused_4709_; 
v_unused_4708_ = lean_ctor_get(v_impl_4596_, 3);
lean_dec(v_unused_4708_);
v_unused_4709_ = lean_ctor_get(v_impl_4596_, 0);
lean_dec(v_unused_4709_);
v___x_4686_ = v_impl_4596_;
v_isShared_4687_ = v_isSharedCheck_4707_;
goto v_resetjp_4685_;
}
else
{
lean_inc(v_r_4682_);
lean_inc(v_v_4684_);
lean_inc(v_k_4683_);
lean_dec(v_impl_4596_);
v___x_4686_ = lean_box(0);
v_isShared_4687_ = v_isSharedCheck_4707_;
goto v_resetjp_4685_;
}
v_resetjp_4685_:
{
lean_object* v_k_4688_; lean_object* v_v_4689_; lean_object* v___x_4691_; uint8_t v_isShared_4692_; uint8_t v_isSharedCheck_4703_; 
v_k_4688_ = lean_ctor_get(v_l_4681_, 1);
v_v_4689_ = lean_ctor_get(v_l_4681_, 2);
v_isSharedCheck_4703_ = !lean_is_exclusive(v_l_4681_);
if (v_isSharedCheck_4703_ == 0)
{
lean_object* v_unused_4704_; lean_object* v_unused_4705_; lean_object* v_unused_4706_; 
v_unused_4704_ = lean_ctor_get(v_l_4681_, 4);
lean_dec(v_unused_4704_);
v_unused_4705_ = lean_ctor_get(v_l_4681_, 3);
lean_dec(v_unused_4705_);
v_unused_4706_ = lean_ctor_get(v_l_4681_, 0);
lean_dec(v_unused_4706_);
v___x_4691_ = v_l_4681_;
v_isShared_4692_ = v_isSharedCheck_4703_;
goto v_resetjp_4690_;
}
else
{
lean_inc(v_v_4689_);
lean_inc(v_k_4688_);
lean_dec(v_l_4681_);
v___x_4691_ = lean_box(0);
v_isShared_4692_ = v_isSharedCheck_4703_;
goto v_resetjp_4690_;
}
v_resetjp_4690_:
{
lean_object* v___x_4693_; lean_object* v___x_4695_; 
v___x_4693_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_4682_, 2);
if (v_isShared_4692_ == 0)
{
lean_ctor_set(v___x_4691_, 4, v_r_4682_);
lean_ctor_set(v___x_4691_, 3, v_r_4682_);
lean_ctor_set(v___x_4691_, 2, v_v_4449_);
lean_ctor_set(v___x_4691_, 1, v_k_4448_);
lean_ctor_set(v___x_4691_, 0, v___x_4597_);
v___x_4695_ = v___x_4691_;
goto v_reusejp_4694_;
}
else
{
lean_object* v_reuseFailAlloc_4702_; 
v_reuseFailAlloc_4702_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4702_, 0, v___x_4597_);
lean_ctor_set(v_reuseFailAlloc_4702_, 1, v_k_4448_);
lean_ctor_set(v_reuseFailAlloc_4702_, 2, v_v_4449_);
lean_ctor_set(v_reuseFailAlloc_4702_, 3, v_r_4682_);
lean_ctor_set(v_reuseFailAlloc_4702_, 4, v_r_4682_);
v___x_4695_ = v_reuseFailAlloc_4702_;
goto v_reusejp_4694_;
}
v_reusejp_4694_:
{
lean_object* v___x_4697_; 
lean_inc(v_r_4682_);
if (v_isShared_4687_ == 0)
{
lean_ctor_set(v___x_4686_, 3, v_r_4682_);
lean_ctor_set(v___x_4686_, 0, v___x_4597_);
v___x_4697_ = v___x_4686_;
goto v_reusejp_4696_;
}
else
{
lean_object* v_reuseFailAlloc_4701_; 
v_reuseFailAlloc_4701_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4701_, 0, v___x_4597_);
lean_ctor_set(v_reuseFailAlloc_4701_, 1, v_k_4683_);
lean_ctor_set(v_reuseFailAlloc_4701_, 2, v_v_4684_);
lean_ctor_set(v_reuseFailAlloc_4701_, 3, v_r_4682_);
lean_ctor_set(v_reuseFailAlloc_4701_, 4, v_r_4682_);
v___x_4697_ = v_reuseFailAlloc_4701_;
goto v_reusejp_4696_;
}
v_reusejp_4696_:
{
lean_object* v___x_4699_; 
if (v_isShared_4454_ == 0)
{
lean_ctor_set(v___x_4453_, 4, v___x_4697_);
lean_ctor_set(v___x_4453_, 3, v___x_4695_);
lean_ctor_set(v___x_4453_, 2, v_v_4689_);
lean_ctor_set(v___x_4453_, 1, v_k_4688_);
lean_ctor_set(v___x_4453_, 0, v___x_4693_);
v___x_4699_ = v___x_4453_;
goto v_reusejp_4698_;
}
else
{
lean_object* v_reuseFailAlloc_4700_; 
v_reuseFailAlloc_4700_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4700_, 0, v___x_4693_);
lean_ctor_set(v_reuseFailAlloc_4700_, 1, v_k_4688_);
lean_ctor_set(v_reuseFailAlloc_4700_, 2, v_v_4689_);
lean_ctor_set(v_reuseFailAlloc_4700_, 3, v___x_4695_);
lean_ctor_set(v_reuseFailAlloc_4700_, 4, v___x_4697_);
v___x_4699_ = v_reuseFailAlloc_4700_;
goto v_reusejp_4698_;
}
v_reusejp_4698_:
{
return v___x_4699_;
}
}
}
}
}
}
else
{
lean_object* v_r_4710_; 
v_r_4710_ = lean_ctor_get(v_impl_4596_, 4);
lean_inc(v_r_4710_);
if (lean_obj_tag(v_r_4710_) == 0)
{
lean_object* v_k_4711_; lean_object* v_v_4712_; lean_object* v___x_4714_; uint8_t v_isShared_4715_; uint8_t v_isSharedCheck_4723_; 
v_k_4711_ = lean_ctor_get(v_impl_4596_, 1);
v_v_4712_ = lean_ctor_get(v_impl_4596_, 2);
v_isSharedCheck_4723_ = !lean_is_exclusive(v_impl_4596_);
if (v_isSharedCheck_4723_ == 0)
{
lean_object* v_unused_4724_; lean_object* v_unused_4725_; lean_object* v_unused_4726_; 
v_unused_4724_ = lean_ctor_get(v_impl_4596_, 4);
lean_dec(v_unused_4724_);
v_unused_4725_ = lean_ctor_get(v_impl_4596_, 3);
lean_dec(v_unused_4725_);
v_unused_4726_ = lean_ctor_get(v_impl_4596_, 0);
lean_dec(v_unused_4726_);
v___x_4714_ = v_impl_4596_;
v_isShared_4715_ = v_isSharedCheck_4723_;
goto v_resetjp_4713_;
}
else
{
lean_inc(v_v_4712_);
lean_inc(v_k_4711_);
lean_dec(v_impl_4596_);
v___x_4714_ = lean_box(0);
v_isShared_4715_ = v_isSharedCheck_4723_;
goto v_resetjp_4713_;
}
v_resetjp_4713_:
{
lean_object* v___x_4716_; lean_object* v___x_4718_; 
v___x_4716_ = lean_unsigned_to_nat(3u);
if (v_isShared_4715_ == 0)
{
lean_ctor_set(v___x_4714_, 4, v_l_4681_);
lean_ctor_set(v___x_4714_, 2, v_v_4449_);
lean_ctor_set(v___x_4714_, 1, v_k_4448_);
lean_ctor_set(v___x_4714_, 0, v___x_4597_);
v___x_4718_ = v___x_4714_;
goto v_reusejp_4717_;
}
else
{
lean_object* v_reuseFailAlloc_4722_; 
v_reuseFailAlloc_4722_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4722_, 0, v___x_4597_);
lean_ctor_set(v_reuseFailAlloc_4722_, 1, v_k_4448_);
lean_ctor_set(v_reuseFailAlloc_4722_, 2, v_v_4449_);
lean_ctor_set(v_reuseFailAlloc_4722_, 3, v_l_4681_);
lean_ctor_set(v_reuseFailAlloc_4722_, 4, v_l_4681_);
v___x_4718_ = v_reuseFailAlloc_4722_;
goto v_reusejp_4717_;
}
v_reusejp_4717_:
{
lean_object* v___x_4720_; 
if (v_isShared_4454_ == 0)
{
lean_ctor_set(v___x_4453_, 4, v_r_4710_);
lean_ctor_set(v___x_4453_, 3, v___x_4718_);
lean_ctor_set(v___x_4453_, 2, v_v_4712_);
lean_ctor_set(v___x_4453_, 1, v_k_4711_);
lean_ctor_set(v___x_4453_, 0, v___x_4716_);
v___x_4720_ = v___x_4453_;
goto v_reusejp_4719_;
}
else
{
lean_object* v_reuseFailAlloc_4721_; 
v_reuseFailAlloc_4721_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4721_, 0, v___x_4716_);
lean_ctor_set(v_reuseFailAlloc_4721_, 1, v_k_4711_);
lean_ctor_set(v_reuseFailAlloc_4721_, 2, v_v_4712_);
lean_ctor_set(v_reuseFailAlloc_4721_, 3, v___x_4718_);
lean_ctor_set(v_reuseFailAlloc_4721_, 4, v_r_4710_);
v___x_4720_ = v_reuseFailAlloc_4721_;
goto v_reusejp_4719_;
}
v_reusejp_4719_:
{
return v___x_4720_;
}
}
}
}
else
{
lean_object* v___x_4727_; lean_object* v___x_4729_; 
v___x_4727_ = lean_unsigned_to_nat(2u);
if (v_isShared_4454_ == 0)
{
lean_ctor_set(v___x_4453_, 4, v_impl_4596_);
lean_ctor_set(v___x_4453_, 3, v_r_4710_);
lean_ctor_set(v___x_4453_, 0, v___x_4727_);
v___x_4729_ = v___x_4453_;
goto v_reusejp_4728_;
}
else
{
lean_object* v_reuseFailAlloc_4730_; 
v_reuseFailAlloc_4730_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4730_, 0, v___x_4727_);
lean_ctor_set(v_reuseFailAlloc_4730_, 1, v_k_4448_);
lean_ctor_set(v_reuseFailAlloc_4730_, 2, v_v_4449_);
lean_ctor_set(v_reuseFailAlloc_4730_, 3, v_r_4710_);
lean_ctor_set(v_reuseFailAlloc_4730_, 4, v_impl_4596_);
v___x_4729_ = v_reuseFailAlloc_4730_;
goto v_reusejp_4728_;
}
v_reusejp_4728_:
{
return v___x_4729_;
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
lean_object* v___x_4732_; lean_object* v___x_4733_; 
v___x_4732_ = lean_unsigned_to_nat(1u);
v___x_4733_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4733_, 0, v___x_4732_);
lean_ctor_set(v___x_4733_, 1, v_k_4444_);
lean_ctor_set(v___x_4733_, 2, v_v_4445_);
lean_ctor_set(v___x_4733_, 3, v_t_4446_);
lean_ctor_set(v___x_4733_, 4, v_t_4446_);
return v___x_4733_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Level_collectMVars_spec__0___redArg(lean_object* v_k_4734_, lean_object* v_t_4735_){
_start:
{
if (lean_obj_tag(v_t_4735_) == 0)
{
lean_object* v_k_4736_; lean_object* v_l_4737_; lean_object* v_r_4738_; uint8_t v___x_4739_; 
v_k_4736_ = lean_ctor_get(v_t_4735_, 1);
v_l_4737_ = lean_ctor_get(v_t_4735_, 3);
v_r_4738_ = lean_ctor_get(v_t_4735_, 4);
v___x_4739_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_4734_, v_k_4736_);
switch(v___x_4739_)
{
case 0:
{
v_t_4735_ = v_l_4737_;
goto _start;
}
case 1:
{
uint8_t v___x_4741_; 
v___x_4741_ = 1;
return v___x_4741_;
}
default: 
{
v_t_4735_ = v_r_4738_;
goto _start;
}
}
}
else
{
uint8_t v___x_4743_; 
v___x_4743_ = 0;
return v___x_4743_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Level_collectMVars_spec__0___redArg___boxed(lean_object* v_k_4744_, lean_object* v_t_4745_){
_start:
{
uint8_t v_res_4746_; lean_object* v_r_4747_; 
v_res_4746_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Level_collectMVars_spec__0___redArg(v_k_4744_, v_t_4745_);
lean_dec(v_t_4745_);
lean_dec(v_k_4744_);
v_r_4747_ = lean_box(v_res_4746_);
return v_r_4747_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_collectMVars(lean_object* v_u_4748_, lean_object* v_s_4749_){
_start:
{
lean_object* v_u_4751_; lean_object* v_v_4752_; 
switch(lean_obj_tag(v_u_4748_))
{
case 1:
{
lean_object* v_a_4755_; 
v_a_4755_ = lean_ctor_get(v_u_4748_, 0);
lean_inc(v_a_4755_);
lean_dec_ref_known(v_u_4748_, 1);
v_u_4748_ = v_a_4755_;
goto _start;
}
case 2:
{
lean_object* v_a_4757_; lean_object* v_a_4758_; 
v_a_4757_ = lean_ctor_get(v_u_4748_, 0);
lean_inc(v_a_4757_);
v_a_4758_ = lean_ctor_get(v_u_4748_, 1);
lean_inc(v_a_4758_);
lean_dec_ref_known(v_u_4748_, 2);
v_u_4751_ = v_a_4757_;
v_v_4752_ = v_a_4758_;
goto v___jp_4750_;
}
case 3:
{
lean_object* v_a_4759_; lean_object* v_a_4760_; 
v_a_4759_ = lean_ctor_get(v_u_4748_, 0);
lean_inc(v_a_4759_);
v_a_4760_ = lean_ctor_get(v_u_4748_, 1);
lean_inc(v_a_4760_);
lean_dec_ref_known(v_u_4748_, 2);
v_u_4751_ = v_a_4759_;
v_v_4752_ = v_a_4760_;
goto v___jp_4750_;
}
case 5:
{
lean_object* v_a_4761_; uint8_t v___x_4762_; 
v_a_4761_ = lean_ctor_get(v_u_4748_, 0);
lean_inc(v_a_4761_);
lean_dec_ref_known(v_u_4748_, 1);
v___x_4762_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Level_collectMVars_spec__0___redArg(v_a_4761_, v_s_4749_);
if (v___x_4762_ == 0)
{
lean_object* v___x_4763_; lean_object* v___x_4764_; 
v___x_4763_ = lean_box(0);
v___x_4764_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_collectMVars_spec__1___redArg(v_a_4761_, v___x_4763_, v_s_4749_);
return v___x_4764_;
}
else
{
lean_dec(v_a_4761_);
return v_s_4749_;
}
}
default: 
{
lean_dec(v_u_4748_);
return v_s_4749_;
}
}
v___jp_4750_:
{
lean_object* v___x_4753_; 
v___x_4753_ = l_Lean_Level_collectMVars(v_v_4752_, v_s_4749_);
v_u_4748_ = v_u_4751_;
v_s_4749_ = v___x_4753_;
goto _start;
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Level_collectMVars_spec__0(lean_object* v_00_u03b2_4765_, lean_object* v_k_4766_, lean_object* v_t_4767_){
_start:
{
uint8_t v___x_4768_; 
v___x_4768_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Level_collectMVars_spec__0___redArg(v_k_4766_, v_t_4767_);
return v___x_4768_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Level_collectMVars_spec__0___boxed(lean_object* v_00_u03b2_4769_, lean_object* v_k_4770_, lean_object* v_t_4771_){
_start:
{
uint8_t v_res_4772_; lean_object* v_r_4773_; 
v_res_4772_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Level_collectMVars_spec__0(v_00_u03b2_4769_, v_k_4770_, v_t_4771_);
lean_dec(v_t_4771_);
lean_dec(v_k_4770_);
v_r_4773_ = lean_box(v_res_4772_);
return v_r_4773_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_collectMVars_spec__1(lean_object* v_00_u03b2_4774_, lean_object* v_k_4775_, lean_object* v_v_4776_, lean_object* v_t_4777_, lean_object* v_hl_4778_){
_start:
{
lean_object* v___x_4779_; 
v___x_4779_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_collectMVars_spec__1___redArg(v_k_4775_, v_v_4776_, v_t_4777_);
return v___x_4779_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_find_x3f_visit(lean_object* v_p_4780_, lean_object* v_u_4781_){
_start:
{
lean_object* v_u_4783_; lean_object* v_v_4784_; lean_object* v___x_4787_; uint8_t v___x_4788_; 
lean_inc_ref(v_p_4780_);
lean_inc(v_u_4781_);
v___x_4787_ = lean_apply_1(v_p_4780_, v_u_4781_);
v___x_4788_ = lean_unbox(v___x_4787_);
if (v___x_4788_ == 0)
{
switch(lean_obj_tag(v_u_4781_))
{
case 1:
{
lean_object* v_a_4789_; 
v_a_4789_ = lean_ctor_get(v_u_4781_, 0);
lean_inc(v_a_4789_);
lean_dec_ref_known(v_u_4781_, 1);
v_u_4781_ = v_a_4789_;
goto _start;
}
case 2:
{
lean_object* v_a_4791_; lean_object* v_a_4792_; 
v_a_4791_ = lean_ctor_get(v_u_4781_, 0);
lean_inc(v_a_4791_);
v_a_4792_ = lean_ctor_get(v_u_4781_, 1);
lean_inc(v_a_4792_);
lean_dec_ref_known(v_u_4781_, 2);
v_u_4783_ = v_a_4791_;
v_v_4784_ = v_a_4792_;
goto v___jp_4782_;
}
case 3:
{
lean_object* v_a_4793_; lean_object* v_a_4794_; 
v_a_4793_ = lean_ctor_get(v_u_4781_, 0);
lean_inc(v_a_4793_);
v_a_4794_ = lean_ctor_get(v_u_4781_, 1);
lean_inc(v_a_4794_);
lean_dec_ref_known(v_u_4781_, 2);
v_u_4783_ = v_a_4793_;
v_v_4784_ = v_a_4794_;
goto v___jp_4782_;
}
default: 
{
lean_object* v___x_4795_; 
lean_dec(v_u_4781_);
lean_dec_ref(v_p_4780_);
v___x_4795_ = lean_box(0);
return v___x_4795_;
}
}
}
else
{
lean_object* v___x_4796_; 
lean_dec_ref(v_p_4780_);
v___x_4796_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4796_, 0, v_u_4781_);
return v___x_4796_;
}
v___jp_4782_:
{
lean_object* v___x_4785_; 
lean_inc_ref(v_p_4780_);
v___x_4785_ = l___private_Lean_Level_0__Lean_Level_find_x3f_visit(v_p_4780_, v_u_4783_);
if (lean_obj_tag(v___x_4785_) == 0)
{
v_u_4781_ = v_v_4784_;
goto _start;
}
else
{
lean_dec(v_v_4784_);
lean_dec_ref(v_p_4780_);
return v___x_4785_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_find_x3f(lean_object* v_u_4797_, lean_object* v_p_4798_){
_start:
{
lean_object* v___x_4799_; 
v___x_4799_ = l___private_Lean_Level_0__Lean_Level_find_x3f_visit(v_p_4798_, v_u_4797_);
return v___x_4799_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_any(lean_object* v_u_4800_, lean_object* v_p_4801_){
_start:
{
lean_object* v___x_4802_; 
v___x_4802_ = l___private_Lean_Level_0__Lean_Level_find_x3f_visit(v_p_4801_, v_u_4800_);
if (lean_obj_tag(v___x_4802_) == 0)
{
uint8_t v___x_4803_; 
v___x_4803_ = 0;
return v___x_4803_;
}
else
{
uint8_t v___x_4804_; 
lean_dec_ref_known(v___x_4802_, 1);
v___x_4804_ = 1;
return v___x_4804_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_any___boxed(lean_object* v_u_4805_, lean_object* v_p_4806_){
_start:
{
uint8_t v_res_4807_; lean_object* v_r_4808_; 
v_res_4807_ = l_Lean_Level_any(v_u_4805_, v_p_4806_);
v_r_4808_ = lean_box(v_res_4807_);
return v_r_4808_;
}
}
LEAN_EXPORT lean_object* l_Lean_Nat_toLevel(lean_object* v_n_4809_){
_start:
{
lean_object* v___x_4810_; 
v___x_4810_ = l_Lean_Level_ofNat(v_n_4809_);
return v___x_4810_;
}
}
LEAN_EXPORT lean_object* l_Lean_Nat_toLevel___boxed(lean_object* v_n_4811_){
_start:
{
lean_object* v_res_4812_; 
v_res_4812_ = l_Lean_Nat_toLevel(v_n_4811_);
lean_dec(v_n_4811_);
return v_res_4812_;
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
