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
lean_object* l_Lean_Name_replacePrefix(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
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
static const lean_string_object l_Lean_Level_PP_toResult___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "_uniq"};
static const lean_object* l_Lean_Level_PP_toResult___closed__4 = (const lean_object*)&l_Lean_Level_PP_toResult___closed__4_value;
static const lean_ctor_object l_Lean_Level_PP_toResult___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Level_PP_toResult___closed__4_value),LEAN_SCALAR_PTR_LITERAL(237, 141, 162, 170, 202, 74, 55, 55)}};
static const lean_object* l_Lean_Level_PP_toResult___closed__5 = (const lean_object*)&l_Lean_Level_PP_toResult___closed__5_value;
static const lean_string_object l_Lean_Level_PP_toResult___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "\?_mvar"};
static const lean_object* l_Lean_Level_PP_toResult___closed__6 = (const lean_object*)&l_Lean_Level_PP_toResult___closed__6_value;
static const lean_ctor_object l_Lean_Level_PP_toResult___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Level_PP_toResult___closed__6_value),LEAN_SCALAR_PTR_LITERAL(49, 72, 57, 220, 81, 200, 89, 8)}};
static const lean_object* l_Lean_Level_PP_toResult___closed__7 = (const lean_object*)&l_Lean_Level_PP_toResult___closed__7_value;
static const lean_string_object l_Lean_Level_PP_toResult___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "\?u"};
static const lean_object* l_Lean_Level_PP_toResult___closed__8 = (const lean_object*)&l_Lean_Level_PP_toResult___closed__8_value;
static const lean_ctor_object l_Lean_Level_PP_toResult___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Level_PP_toResult___closed__8_value),LEAN_SCALAR_PTR_LITERAL(228, 117, 157, 98, 226, 186, 76, 191)}};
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
case 0:
{
switch(lean_obj_tag(v_x_925_))
{
case 0:
{
v_l_u2081_936_ = v_x_925_;
v_k_u2081_937_ = v_x_924_;
v_l_u2082_938_ = v_x_925_;
v_k_u2082_939_ = v_x_926_;
goto v___jp_935_;
}
case 1:
{
lean_object* v_a_945_; 
v_a_945_ = lean_ctor_get(v_x_925_, 0);
v_l_u2081_928_ = v_x_923_;
v_k_u2081_929_ = v_x_924_;
v_l_u2082_930_ = v_a_945_;
v_k_u2082_931_ = v_x_926_;
goto v___jp_927_;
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
case 1:
{
lean_object* v_a_946_; lean_object* v___x_947_; lean_object* v___x_948_; 
v_a_946_ = lean_ctor_get(v_x_923_, 0);
v___x_947_ = lean_unsigned_to_nat(1u);
v___x_948_ = lean_nat_add(v_x_924_, v___x_947_);
lean_dec(v_x_924_);
v_x_923_ = v_a_946_;
v_x_924_ = v___x_948_;
goto _start;
}
case 2:
{
switch(lean_obj_tag(v_x_925_))
{
case 1:
{
lean_object* v_a_950_; 
v_a_950_ = lean_ctor_get(v_x_925_, 0);
v_l_u2081_928_ = v_x_923_;
v_k_u2081_929_ = v_x_924_;
v_l_u2082_930_ = v_a_950_;
v_k_u2082_931_ = v_x_926_;
goto v___jp_927_;
}
case 2:
{
lean_object* v_a_951_; lean_object* v_a_952_; lean_object* v_a_953_; lean_object* v_a_954_; uint8_t v___x_955_; 
v_a_951_ = lean_ctor_get(v_x_923_, 0);
v_a_952_ = lean_ctor_get(v_x_923_, 1);
v_a_953_ = lean_ctor_get(v_x_925_, 0);
v_a_954_ = lean_ctor_get(v_x_925_, 1);
v___x_955_ = lean_level_eq(v_x_923_, v_x_925_);
if (v___x_955_ == 0)
{
uint8_t v___x_956_; 
lean_dec(v_x_926_);
lean_dec(v_x_924_);
v___x_956_ = lean_level_eq(v_a_951_, v_a_953_);
if (v___x_956_ == 0)
{
lean_object* v___x_957_; 
v___x_957_ = lean_unsigned_to_nat(0u);
v_x_923_ = v_a_951_;
v_x_924_ = v___x_957_;
v_x_925_ = v_a_953_;
v_x_926_ = v___x_957_;
goto _start;
}
else
{
lean_object* v___x_959_; 
v___x_959_ = lean_unsigned_to_nat(0u);
v_x_923_ = v_a_952_;
v_x_924_ = v___x_959_;
v_x_925_ = v_a_954_;
v_x_926_ = v___x_959_;
goto _start;
}
}
else
{
uint8_t v___x_961_; 
v___x_961_ = lean_nat_dec_lt(v_x_924_, v_x_926_);
lean_dec(v_x_926_);
lean_dec(v_x_924_);
return v___x_961_;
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
lean_object* v_a_962_; 
v_a_962_ = lean_ctor_get(v_x_925_, 0);
v_l_u2081_928_ = v_x_923_;
v_k_u2081_929_ = v_x_924_;
v_l_u2082_930_ = v_a_962_;
v_k_u2082_931_ = v_x_926_;
goto v___jp_927_;
}
case 3:
{
lean_object* v_a_963_; lean_object* v_a_964_; lean_object* v_a_965_; lean_object* v_a_966_; uint8_t v___x_967_; 
v_a_963_ = lean_ctor_get(v_x_923_, 0);
v_a_964_ = lean_ctor_get(v_x_923_, 1);
v_a_965_ = lean_ctor_get(v_x_925_, 0);
v_a_966_ = lean_ctor_get(v_x_925_, 1);
v___x_967_ = lean_level_eq(v_x_923_, v_x_925_);
if (v___x_967_ == 0)
{
uint8_t v___x_968_; 
lean_dec(v_x_926_);
lean_dec(v_x_924_);
v___x_968_ = lean_level_eq(v_a_963_, v_a_965_);
if (v___x_968_ == 0)
{
lean_object* v___x_969_; 
v___x_969_ = lean_unsigned_to_nat(0u);
v_x_923_ = v_a_963_;
v_x_924_ = v___x_969_;
v_x_925_ = v_a_965_;
v_x_926_ = v___x_969_;
goto _start;
}
else
{
lean_object* v___x_971_; 
v___x_971_ = lean_unsigned_to_nat(0u);
v_x_923_ = v_a_964_;
v_x_924_ = v___x_971_;
v_x_925_ = v_a_966_;
v_x_926_ = v___x_971_;
goto _start;
}
}
else
{
uint8_t v___x_973_; 
v___x_973_ = lean_nat_dec_lt(v_x_924_, v_x_926_);
lean_dec(v_x_926_);
lean_dec(v_x_924_);
return v___x_973_;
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
lean_object* v_a_974_; 
v_a_974_ = lean_ctor_get(v_x_925_, 0);
v_l_u2081_928_ = v_x_923_;
v_k_u2081_929_ = v_x_924_;
v_l_u2082_930_ = v_a_974_;
v_k_u2082_931_ = v_x_926_;
goto v___jp_927_;
}
case 4:
{
lean_object* v_a_975_; lean_object* v_a_976_; uint8_t v___x_977_; 
v_a_975_ = lean_ctor_get(v_x_923_, 0);
v_a_976_ = lean_ctor_get(v_x_925_, 0);
v___x_977_ = lean_name_eq(v_a_975_, v_a_976_);
if (v___x_977_ == 0)
{
uint8_t v___x_978_; 
lean_dec(v_x_926_);
lean_dec(v_x_924_);
v___x_978_ = l_Lean_Name_lt(v_a_975_, v_a_976_);
return v___x_978_;
}
else
{
uint8_t v___x_979_; 
v___x_979_ = lean_nat_dec_lt(v_x_924_, v_x_926_);
lean_dec(v_x_926_);
lean_dec(v_x_924_);
return v___x_979_;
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
switch(lean_obj_tag(v_x_925_))
{
case 1:
{
lean_object* v_a_980_; 
v_a_980_ = lean_ctor_get(v_x_925_, 0);
v_l_u2081_928_ = v_x_923_;
v_k_u2081_929_ = v_x_924_;
v_l_u2082_930_ = v_a_980_;
v_k_u2082_931_ = v_x_926_;
goto v___jp_927_;
}
case 5:
{
lean_object* v_a_981_; lean_object* v_a_982_; uint8_t v___x_983_; 
v_a_981_ = lean_ctor_get(v_x_923_, 0);
v_a_982_ = lean_ctor_get(v_x_925_, 0);
v___x_983_ = lean_name_eq(v_a_981_, v_a_982_);
if (v___x_983_ == 0)
{
uint8_t v___x_984_; 
lean_dec(v_x_926_);
lean_dec(v_x_924_);
v___x_984_ = l_Lean_Name_lt(v_a_981_, v_a_982_);
return v___x_984_;
}
else
{
uint8_t v___x_985_; 
v___x_985_ = lean_nat_dec_lt(v_x_924_, v_x_926_);
lean_dec(v_x_926_);
lean_dec(v_x_924_);
return v___x_985_;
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
case 0:
{
lean_dec(v_h__6_1001_);
lean_dec(v_h__5_1000_);
lean_dec(v_h__4_999_);
lean_dec(v_h__3_998_);
lean_dec(v_h__1_996_);
switch(lean_obj_tag(v_x_994_))
{
case 0:
{
lean_object* v___x_1003_; 
lean_dec(v_h__2_997_);
v___x_1003_ = lean_apply_10(v_h__7_1002_, v_x_994_, v_x_993_, v_x_994_, v_x_995_, lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_1003_;
}
case 1:
{
lean_object* v_a_1004_; lean_object* v___x_1005_; 
lean_dec(v_h__7_1002_);
v_a_1004_ = lean_ctor_get(v_x_994_, 0);
lean_inc(v_a_1004_);
lean_dec_ref_known(v_x_994_, 1);
v___x_1005_ = lean_apply_5(v_h__2_997_, v_x_992_, v_x_993_, v_a_1004_, v_x_995_, lean_box(0));
return v___x_1005_;
}
default: 
{
lean_object* v___x_1006_; 
lean_dec(v_h__2_997_);
v___x_1006_ = lean_apply_10(v_h__7_1002_, v_x_992_, v_x_993_, v_x_994_, v_x_995_, lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_1006_;
}
}
}
case 1:
{
lean_object* v_a_1007_; lean_object* v___x_1008_; 
lean_dec(v_h__7_1002_);
lean_dec(v_h__6_1001_);
lean_dec(v_h__5_1000_);
lean_dec(v_h__4_999_);
lean_dec(v_h__3_998_);
lean_dec(v_h__2_997_);
v_a_1007_ = lean_ctor_get(v_x_992_, 0);
lean_inc(v_a_1007_);
lean_dec_ref_known(v_x_992_, 1);
v___x_1008_ = lean_apply_4(v_h__1_996_, v_a_1007_, v_x_993_, v_x_994_, v_x_995_);
return v___x_1008_;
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
lean_object* v_a_1009_; lean_object* v___x_1010_; 
lean_dec(v_h__7_1002_);
lean_dec(v_h__3_998_);
v_a_1009_ = lean_ctor_get(v_x_994_, 0);
lean_inc(v_a_1009_);
lean_dec_ref_known(v_x_994_, 1);
v___x_1010_ = lean_apply_5(v_h__2_997_, v_x_992_, v_x_993_, v_a_1009_, v_x_995_, lean_box(0));
return v___x_1010_;
}
case 2:
{
lean_object* v_a_1011_; lean_object* v_a_1012_; lean_object* v_a_1013_; lean_object* v_a_1014_; lean_object* v___x_1015_; 
lean_dec(v_h__7_1002_);
lean_dec(v_h__2_997_);
v_a_1011_ = lean_ctor_get(v_x_992_, 0);
lean_inc(v_a_1011_);
v_a_1012_ = lean_ctor_get(v_x_992_, 1);
lean_inc(v_a_1012_);
lean_dec_ref_known(v_x_992_, 2);
v_a_1013_ = lean_ctor_get(v_x_994_, 0);
lean_inc(v_a_1013_);
v_a_1014_ = lean_ctor_get(v_x_994_, 1);
lean_inc(v_a_1014_);
lean_dec_ref_known(v_x_994_, 2);
v___x_1015_ = lean_apply_6(v_h__3_998_, v_a_1011_, v_a_1012_, v_x_993_, v_a_1013_, v_a_1014_, v_x_995_);
return v___x_1015_;
}
default: 
{
lean_object* v___x_1016_; 
lean_dec(v_h__3_998_);
lean_dec(v_h__2_997_);
v___x_1016_ = lean_apply_10(v_h__7_1002_, v_x_992_, v_x_993_, v_x_994_, v_x_995_, lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_1016_;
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
lean_object* v_a_1017_; lean_object* v___x_1018_; 
lean_dec(v_h__7_1002_);
lean_dec(v_h__4_999_);
v_a_1017_ = lean_ctor_get(v_x_994_, 0);
lean_inc(v_a_1017_);
lean_dec_ref_known(v_x_994_, 1);
v___x_1018_ = lean_apply_5(v_h__2_997_, v_x_992_, v_x_993_, v_a_1017_, v_x_995_, lean_box(0));
return v___x_1018_;
}
case 3:
{
lean_object* v_a_1019_; lean_object* v_a_1020_; lean_object* v_a_1021_; lean_object* v_a_1022_; lean_object* v___x_1023_; 
lean_dec(v_h__7_1002_);
lean_dec(v_h__2_997_);
v_a_1019_ = lean_ctor_get(v_x_992_, 0);
lean_inc(v_a_1019_);
v_a_1020_ = lean_ctor_get(v_x_992_, 1);
lean_inc(v_a_1020_);
lean_dec_ref_known(v_x_992_, 2);
v_a_1021_ = lean_ctor_get(v_x_994_, 0);
lean_inc(v_a_1021_);
v_a_1022_ = lean_ctor_get(v_x_994_, 1);
lean_inc(v_a_1022_);
lean_dec_ref_known(v_x_994_, 2);
v___x_1023_ = lean_apply_6(v_h__4_999_, v_a_1019_, v_a_1020_, v_x_993_, v_a_1021_, v_a_1022_, v_x_995_);
return v___x_1023_;
}
default: 
{
lean_object* v___x_1024_; 
lean_dec(v_h__4_999_);
lean_dec(v_h__2_997_);
v___x_1024_ = lean_apply_10(v_h__7_1002_, v_x_992_, v_x_993_, v_x_994_, v_x_995_, lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_1024_;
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
lean_object* v_a_1025_; lean_object* v___x_1026_; 
lean_dec(v_h__7_1002_);
lean_dec(v_h__5_1000_);
v_a_1025_ = lean_ctor_get(v_x_994_, 0);
lean_inc(v_a_1025_);
lean_dec_ref_known(v_x_994_, 1);
v___x_1026_ = lean_apply_5(v_h__2_997_, v_x_992_, v_x_993_, v_a_1025_, v_x_995_, lean_box(0));
return v___x_1026_;
}
case 4:
{
lean_object* v_a_1027_; lean_object* v_a_1028_; lean_object* v___x_1029_; 
lean_dec(v_h__7_1002_);
lean_dec(v_h__2_997_);
v_a_1027_ = lean_ctor_get(v_x_992_, 0);
lean_inc(v_a_1027_);
lean_dec_ref_known(v_x_992_, 1);
v_a_1028_ = lean_ctor_get(v_x_994_, 0);
lean_inc(v_a_1028_);
lean_dec_ref_known(v_x_994_, 1);
v___x_1029_ = lean_apply_4(v_h__5_1000_, v_a_1027_, v_x_993_, v_a_1028_, v_x_995_);
return v___x_1029_;
}
default: 
{
lean_object* v___x_1030_; 
lean_dec(v_h__5_1000_);
lean_dec(v_h__2_997_);
v___x_1030_ = lean_apply_10(v_h__7_1002_, v_x_992_, v_x_993_, v_x_994_, v_x_995_, lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_1030_;
}
}
}
default: 
{
lean_dec(v_h__5_1000_);
lean_dec(v_h__4_999_);
lean_dec(v_h__3_998_);
lean_dec(v_h__1_996_);
switch(lean_obj_tag(v_x_994_))
{
case 1:
{
lean_object* v_a_1031_; lean_object* v___x_1032_; 
lean_dec(v_h__7_1002_);
lean_dec(v_h__6_1001_);
v_a_1031_ = lean_ctor_get(v_x_994_, 0);
lean_inc(v_a_1031_);
lean_dec_ref_known(v_x_994_, 1);
v___x_1032_ = lean_apply_5(v_h__2_997_, v_x_992_, v_x_993_, v_a_1031_, v_x_995_, lean_box(0));
return v___x_1032_;
}
case 5:
{
lean_object* v_a_1033_; lean_object* v_a_1034_; lean_object* v___x_1035_; 
lean_dec(v_h__7_1002_);
lean_dec(v_h__2_997_);
v_a_1033_ = lean_ctor_get(v_x_992_, 0);
lean_inc(v_a_1033_);
lean_dec_ref_known(v_x_992_, 1);
v_a_1034_ = lean_ctor_get(v_x_994_, 0);
lean_inc(v_a_1034_);
lean_dec_ref_known(v_x_994_, 1);
v___x_1035_ = lean_apply_4(v_h__6_1001_, v_a_1033_, v_x_993_, v_a_1034_, v_x_995_);
return v___x_1035_;
}
default: 
{
lean_object* v___x_1036_; 
lean_dec(v_h__6_1001_);
lean_dec(v_h__2_997_);
v___x_1036_ = lean_apply_10(v_h__7_1002_, v_x_992_, v_x_993_, v_x_994_, v_x_995_, lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_1036_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_normLtAux_match__1_splitter(lean_object* v_motive_1037_, lean_object* v_x_1038_, lean_object* v_x_1039_, lean_object* v_x_1040_, lean_object* v_x_1041_, lean_object* v_h__1_1042_, lean_object* v_h__2_1043_, lean_object* v_h__3_1044_, lean_object* v_h__4_1045_, lean_object* v_h__5_1046_, lean_object* v_h__6_1047_, lean_object* v_h__7_1048_){
_start:
{
switch(lean_obj_tag(v_x_1038_))
{
case 0:
{
lean_dec(v_h__6_1047_);
lean_dec(v_h__5_1046_);
lean_dec(v_h__4_1045_);
lean_dec(v_h__3_1044_);
lean_dec(v_h__1_1042_);
switch(lean_obj_tag(v_x_1040_))
{
case 0:
{
lean_object* v___x_1049_; 
lean_dec(v_h__2_1043_);
v___x_1049_ = lean_apply_10(v_h__7_1048_, v_x_1040_, v_x_1039_, v_x_1040_, v_x_1041_, lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_1049_;
}
case 1:
{
lean_object* v_a_1050_; lean_object* v___x_1051_; 
lean_dec(v_h__7_1048_);
v_a_1050_ = lean_ctor_get(v_x_1040_, 0);
lean_inc(v_a_1050_);
lean_dec_ref_known(v_x_1040_, 1);
v___x_1051_ = lean_apply_5(v_h__2_1043_, v_x_1038_, v_x_1039_, v_a_1050_, v_x_1041_, lean_box(0));
return v___x_1051_;
}
default: 
{
lean_object* v___x_1052_; 
lean_dec(v_h__2_1043_);
v___x_1052_ = lean_apply_10(v_h__7_1048_, v_x_1038_, v_x_1039_, v_x_1040_, v_x_1041_, lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_1052_;
}
}
}
case 1:
{
lean_object* v_a_1053_; lean_object* v___x_1054_; 
lean_dec(v_h__7_1048_);
lean_dec(v_h__6_1047_);
lean_dec(v_h__5_1046_);
lean_dec(v_h__4_1045_);
lean_dec(v_h__3_1044_);
lean_dec(v_h__2_1043_);
v_a_1053_ = lean_ctor_get(v_x_1038_, 0);
lean_inc(v_a_1053_);
lean_dec_ref_known(v_x_1038_, 1);
v___x_1054_ = lean_apply_4(v_h__1_1042_, v_a_1053_, v_x_1039_, v_x_1040_, v_x_1041_);
return v___x_1054_;
}
case 2:
{
lean_dec(v_h__6_1047_);
lean_dec(v_h__5_1046_);
lean_dec(v_h__4_1045_);
lean_dec(v_h__1_1042_);
switch(lean_obj_tag(v_x_1040_))
{
case 1:
{
lean_object* v_a_1055_; lean_object* v___x_1056_; 
lean_dec(v_h__7_1048_);
lean_dec(v_h__3_1044_);
v_a_1055_ = lean_ctor_get(v_x_1040_, 0);
lean_inc(v_a_1055_);
lean_dec_ref_known(v_x_1040_, 1);
v___x_1056_ = lean_apply_5(v_h__2_1043_, v_x_1038_, v_x_1039_, v_a_1055_, v_x_1041_, lean_box(0));
return v___x_1056_;
}
case 2:
{
lean_object* v_a_1057_; lean_object* v_a_1058_; lean_object* v_a_1059_; lean_object* v_a_1060_; lean_object* v___x_1061_; 
lean_dec(v_h__7_1048_);
lean_dec(v_h__2_1043_);
v_a_1057_ = lean_ctor_get(v_x_1038_, 0);
lean_inc(v_a_1057_);
v_a_1058_ = lean_ctor_get(v_x_1038_, 1);
lean_inc(v_a_1058_);
lean_dec_ref_known(v_x_1038_, 2);
v_a_1059_ = lean_ctor_get(v_x_1040_, 0);
lean_inc(v_a_1059_);
v_a_1060_ = lean_ctor_get(v_x_1040_, 1);
lean_inc(v_a_1060_);
lean_dec_ref_known(v_x_1040_, 2);
v___x_1061_ = lean_apply_6(v_h__3_1044_, v_a_1057_, v_a_1058_, v_x_1039_, v_a_1059_, v_a_1060_, v_x_1041_);
return v___x_1061_;
}
default: 
{
lean_object* v___x_1062_; 
lean_dec(v_h__3_1044_);
lean_dec(v_h__2_1043_);
v___x_1062_ = lean_apply_10(v_h__7_1048_, v_x_1038_, v_x_1039_, v_x_1040_, v_x_1041_, lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_1062_;
}
}
}
case 3:
{
lean_dec(v_h__6_1047_);
lean_dec(v_h__5_1046_);
lean_dec(v_h__3_1044_);
lean_dec(v_h__1_1042_);
switch(lean_obj_tag(v_x_1040_))
{
case 1:
{
lean_object* v_a_1063_; lean_object* v___x_1064_; 
lean_dec(v_h__7_1048_);
lean_dec(v_h__4_1045_);
v_a_1063_ = lean_ctor_get(v_x_1040_, 0);
lean_inc(v_a_1063_);
lean_dec_ref_known(v_x_1040_, 1);
v___x_1064_ = lean_apply_5(v_h__2_1043_, v_x_1038_, v_x_1039_, v_a_1063_, v_x_1041_, lean_box(0));
return v___x_1064_;
}
case 3:
{
lean_object* v_a_1065_; lean_object* v_a_1066_; lean_object* v_a_1067_; lean_object* v_a_1068_; lean_object* v___x_1069_; 
lean_dec(v_h__7_1048_);
lean_dec(v_h__2_1043_);
v_a_1065_ = lean_ctor_get(v_x_1038_, 0);
lean_inc(v_a_1065_);
v_a_1066_ = lean_ctor_get(v_x_1038_, 1);
lean_inc(v_a_1066_);
lean_dec_ref_known(v_x_1038_, 2);
v_a_1067_ = lean_ctor_get(v_x_1040_, 0);
lean_inc(v_a_1067_);
v_a_1068_ = lean_ctor_get(v_x_1040_, 1);
lean_inc(v_a_1068_);
lean_dec_ref_known(v_x_1040_, 2);
v___x_1069_ = lean_apply_6(v_h__4_1045_, v_a_1065_, v_a_1066_, v_x_1039_, v_a_1067_, v_a_1068_, v_x_1041_);
return v___x_1069_;
}
default: 
{
lean_object* v___x_1070_; 
lean_dec(v_h__4_1045_);
lean_dec(v_h__2_1043_);
v___x_1070_ = lean_apply_10(v_h__7_1048_, v_x_1038_, v_x_1039_, v_x_1040_, v_x_1041_, lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_1070_;
}
}
}
case 4:
{
lean_dec(v_h__6_1047_);
lean_dec(v_h__4_1045_);
lean_dec(v_h__3_1044_);
lean_dec(v_h__1_1042_);
switch(lean_obj_tag(v_x_1040_))
{
case 1:
{
lean_object* v_a_1071_; lean_object* v___x_1072_; 
lean_dec(v_h__7_1048_);
lean_dec(v_h__5_1046_);
v_a_1071_ = lean_ctor_get(v_x_1040_, 0);
lean_inc(v_a_1071_);
lean_dec_ref_known(v_x_1040_, 1);
v___x_1072_ = lean_apply_5(v_h__2_1043_, v_x_1038_, v_x_1039_, v_a_1071_, v_x_1041_, lean_box(0));
return v___x_1072_;
}
case 4:
{
lean_object* v_a_1073_; lean_object* v_a_1074_; lean_object* v___x_1075_; 
lean_dec(v_h__7_1048_);
lean_dec(v_h__2_1043_);
v_a_1073_ = lean_ctor_get(v_x_1038_, 0);
lean_inc(v_a_1073_);
lean_dec_ref_known(v_x_1038_, 1);
v_a_1074_ = lean_ctor_get(v_x_1040_, 0);
lean_inc(v_a_1074_);
lean_dec_ref_known(v_x_1040_, 1);
v___x_1075_ = lean_apply_4(v_h__5_1046_, v_a_1073_, v_x_1039_, v_a_1074_, v_x_1041_);
return v___x_1075_;
}
default: 
{
lean_object* v___x_1076_; 
lean_dec(v_h__5_1046_);
lean_dec(v_h__2_1043_);
v___x_1076_ = lean_apply_10(v_h__7_1048_, v_x_1038_, v_x_1039_, v_x_1040_, v_x_1041_, lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_1076_;
}
}
}
default: 
{
lean_dec(v_h__5_1046_);
lean_dec(v_h__4_1045_);
lean_dec(v_h__3_1044_);
lean_dec(v_h__1_1042_);
switch(lean_obj_tag(v_x_1040_))
{
case 1:
{
lean_object* v_a_1077_; lean_object* v___x_1078_; 
lean_dec(v_h__7_1048_);
lean_dec(v_h__6_1047_);
v_a_1077_ = lean_ctor_get(v_x_1040_, 0);
lean_inc(v_a_1077_);
lean_dec_ref_known(v_x_1040_, 1);
v___x_1078_ = lean_apply_5(v_h__2_1043_, v_x_1038_, v_x_1039_, v_a_1077_, v_x_1041_, lean_box(0));
return v___x_1078_;
}
case 5:
{
lean_object* v_a_1079_; lean_object* v_a_1080_; lean_object* v___x_1081_; 
lean_dec(v_h__7_1048_);
lean_dec(v_h__2_1043_);
v_a_1079_ = lean_ctor_get(v_x_1038_, 0);
lean_inc(v_a_1079_);
lean_dec_ref_known(v_x_1038_, 1);
v_a_1080_ = lean_ctor_get(v_x_1040_, 0);
lean_inc(v_a_1080_);
lean_dec_ref_known(v_x_1040_, 1);
v___x_1081_ = lean_apply_4(v_h__6_1047_, v_a_1079_, v_x_1039_, v_a_1080_, v_x_1041_);
return v___x_1081_;
}
default: 
{
lean_object* v___x_1082_; 
lean_dec(v_h__6_1047_);
lean_dec(v_h__2_1043_);
v___x_1082_ = lean_apply_10(v_h__7_1048_, v_x_1038_, v_x_1039_, v_x_1040_, v_x_1041_, lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_1082_;
}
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
case 1:
{
lean_object* v_a_1092_; 
v_a_1092_ = lean_ctor_get(v_x_1091_, 0);
v_x_1091_ = v_a_1092_;
goto _start;
}
case 2:
{
uint8_t v___x_1094_; 
v___x_1094_ = 0;
return v___x_1094_;
}
case 3:
{
uint8_t v___x_1095_; 
v___x_1095_ = 0;
return v___x_1095_;
}
default: 
{
uint8_t v___x_1096_; 
v___x_1096_ = 1;
return v___x_1096_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_isAlreadyNormalizedCheap___boxed(lean_object* v_x_1097_){
_start:
{
uint8_t v_res_1098_; lean_object* v_r_1099_; 
v_res_1098_ = l_Lean_Level_isAlreadyNormalizedCheap(v_x_1097_);
lean_dec(v_x_1097_);
v_r_1099_ = lean_box(v_res_1098_);
return v_r_1099_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_mkIMaxAux(lean_object* v_x_1100_, lean_object* v_x_1101_){
_start:
{
lean_object* v_u_u2081_1103_; lean_object* v_u_u2082_1104_; 
if (lean_obj_tag(v_x_1101_) == 0)
{
lean_dec(v_x_1100_);
return v_x_1101_;
}
else
{
switch(lean_obj_tag(v_x_1100_))
{
case 0:
{
return v_x_1101_;
}
case 1:
{
lean_object* v_a_1107_; 
v_a_1107_ = lean_ctor_get(v_x_1100_, 0);
if (lean_obj_tag(v_a_1107_) == 0)
{
lean_dec_ref_known(v_x_1100_, 1);
return v_x_1101_;
}
else
{
v_u_u2081_1103_ = v_x_1100_;
v_u_u2082_1104_ = v_x_1101_;
goto v___jp_1102_;
}
}
default: 
{
v_u_u2081_1103_ = v_x_1100_;
v_u_u2082_1104_ = v_x_1101_;
goto v___jp_1102_;
}
}
}
v___jp_1102_:
{
uint8_t v___x_1105_; 
v___x_1105_ = lean_level_eq(v_u_u2081_1103_, v_u_u2082_1104_);
if (v___x_1105_ == 0)
{
lean_object* v___x_1106_; 
v___x_1106_ = l_Lean_Level_imax___override(v_u_u2081_1103_, v_u_u2082_1104_);
return v___x_1106_;
}
else
{
lean_dec(v_u_u2082_1104_);
return v_u_u2081_1103_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_getMaxArgsAux(lean_object* v_normalize_1108_, lean_object* v_x_1109_, uint8_t v_x_1110_, lean_object* v_x_1111_){
_start:
{
if (lean_obj_tag(v_x_1109_) == 2)
{
lean_object* v_a_1112_; lean_object* v_a_1113_; lean_object* v___x_1114_; 
v_a_1112_ = lean_ctor_get(v_x_1109_, 0);
lean_inc(v_a_1112_);
v_a_1113_ = lean_ctor_get(v_x_1109_, 1);
lean_inc(v_a_1113_);
lean_dec_ref_known(v_x_1109_, 2);
lean_inc_ref(v_normalize_1108_);
v___x_1114_ = l___private_Lean_Level_0__Lean_Level_getMaxArgsAux(v_normalize_1108_, v_a_1112_, v_x_1110_, v_x_1111_);
v_x_1109_ = v_a_1113_;
v_x_1111_ = v___x_1114_;
goto _start;
}
else
{
if (v_x_1110_ == 0)
{
lean_object* v___x_1116_; uint8_t v___x_1117_; 
lean_inc_ref(v_normalize_1108_);
v___x_1116_ = lean_apply_1(v_normalize_1108_, v_x_1109_);
v___x_1117_ = 1;
v_x_1109_ = v___x_1116_;
v_x_1110_ = v___x_1117_;
goto _start;
}
else
{
lean_object* v___x_1119_; 
lean_dec_ref(v_normalize_1108_);
v___x_1119_ = lean_array_push(v_x_1111_, v_x_1109_);
return v___x_1119_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_getMaxArgsAux___boxed(lean_object* v_normalize_1120_, lean_object* v_x_1121_, lean_object* v_x_1122_, lean_object* v_x_1123_){
_start:
{
uint8_t v_x_62__boxed_1124_; lean_object* v_res_1125_; 
v_x_62__boxed_1124_ = lean_unbox(v_x_1122_);
v_res_1125_ = l___private_Lean_Level_0__Lean_Level_getMaxArgsAux(v_normalize_1120_, v_x_1121_, v_x_62__boxed_1124_, v_x_1123_);
return v_res_1125_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_accMax(lean_object* v_result_1126_, lean_object* v_prev_1127_, lean_object* v_offset_1128_){
_start:
{
uint8_t v___x_1129_; 
v___x_1129_ = l_Lean_Level_isZero(v_result_1126_);
if (v___x_1129_ == 0)
{
lean_object* v___x_1130_; lean_object* v___x_1131_; 
v___x_1130_ = l_Lean_Level_addOffsetAux(v_offset_1128_, v_prev_1127_);
v___x_1131_ = l_Lean_Level_max___override(v_result_1126_, v___x_1130_);
return v___x_1131_;
}
else
{
lean_object* v___x_1132_; 
lean_dec(v_result_1126_);
v___x_1132_ = l_Lean_Level_addOffsetAux(v_offset_1128_, v_prev_1127_);
return v___x_1132_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_mkMaxAux(lean_object* v_lvls_1133_, lean_object* v_extraK_1134_, lean_object* v_i_1135_, lean_object* v_prev_1136_, lean_object* v_prevK_1137_, lean_object* v_result_1138_){
_start:
{
lean_object* v___x_1139_; uint8_t v___x_1140_; 
v___x_1139_ = lean_array_get_size(v_lvls_1133_);
v___x_1140_ = lean_nat_dec_lt(v_i_1135_, v___x_1139_);
if (v___x_1140_ == 0)
{
lean_object* v___x_1141_; lean_object* v___x_1142_; 
lean_dec(v_i_1135_);
v___x_1141_ = lean_nat_add(v_extraK_1134_, v_prevK_1137_);
lean_dec(v_prevK_1137_);
v___x_1142_ = l___private_Lean_Level_0__Lean_Level_accMax(v_result_1138_, v_prev_1136_, v___x_1141_);
return v___x_1142_;
}
else
{
lean_object* v_lvl_1143_; lean_object* v_curr_1144_; lean_object* v_currK_1145_; uint8_t v___x_1146_; 
v_lvl_1143_ = lean_array_fget_borrowed(v_lvls_1133_, v_i_1135_);
v_curr_1144_ = l_Lean_Level_getLevelOffset(v_lvl_1143_);
v_currK_1145_ = l_Lean_Level_getOffset(v_lvl_1143_);
v___x_1146_ = lean_level_eq(v_curr_1144_, v_prev_1136_);
if (v___x_1146_ == 0)
{
lean_object* v___x_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; 
v___x_1147_ = lean_unsigned_to_nat(1u);
v___x_1148_ = lean_nat_add(v_i_1135_, v___x_1147_);
lean_dec(v_i_1135_);
v___x_1149_ = lean_nat_add(v_extraK_1134_, v_prevK_1137_);
lean_dec(v_prevK_1137_);
v___x_1150_ = l___private_Lean_Level_0__Lean_Level_accMax(v_result_1138_, v_prev_1136_, v___x_1149_);
v_i_1135_ = v___x_1148_;
v_prev_1136_ = v_curr_1144_;
v_prevK_1137_ = v_currK_1145_;
v_result_1138_ = v___x_1150_;
goto _start;
}
else
{
lean_object* v___x_1152_; lean_object* v___x_1153_; 
lean_dec(v_prevK_1137_);
lean_dec(v_prev_1136_);
v___x_1152_ = lean_unsigned_to_nat(1u);
v___x_1153_ = lean_nat_add(v_i_1135_, v___x_1152_);
lean_dec(v_i_1135_);
v_i_1135_ = v___x_1153_;
v_prev_1136_ = v_curr_1144_;
v_prevK_1137_ = v_currK_1145_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_mkMaxAux___boxed(lean_object* v_lvls_1155_, lean_object* v_extraK_1156_, lean_object* v_i_1157_, lean_object* v_prev_1158_, lean_object* v_prevK_1159_, lean_object* v_result_1160_){
_start:
{
lean_object* v_res_1161_; 
v_res_1161_ = l___private_Lean_Level_0__Lean_Level_mkMaxAux(v_lvls_1155_, v_extraK_1156_, v_i_1157_, v_prev_1158_, v_prevK_1159_, v_result_1160_);
lean_dec(v_extraK_1156_);
lean_dec_ref(v_lvls_1155_);
return v_res_1161_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_skipExplicit(lean_object* v_lvls_1162_, lean_object* v_i_1163_){
_start:
{
lean_object* v___x_1164_; uint8_t v___x_1165_; 
v___x_1164_ = lean_array_get_size(v_lvls_1162_);
v___x_1165_ = lean_nat_dec_lt(v_i_1163_, v___x_1164_);
if (v___x_1165_ == 0)
{
return v_i_1163_;
}
else
{
lean_object* v_lvl_1166_; lean_object* v___x_1167_; uint8_t v___x_1168_; 
v_lvl_1166_ = lean_array_fget_borrowed(v_lvls_1162_, v_i_1163_);
v___x_1167_ = l_Lean_Level_getLevelOffset(v_lvl_1166_);
v___x_1168_ = l_Lean_Level_isZero(v___x_1167_);
lean_dec(v___x_1167_);
if (v___x_1168_ == 0)
{
return v_i_1163_;
}
else
{
lean_object* v___x_1169_; lean_object* v___x_1170_; 
v___x_1169_ = lean_unsigned_to_nat(1u);
v___x_1170_ = lean_nat_add(v_i_1163_, v___x_1169_);
lean_dec(v_i_1163_);
v_i_1163_ = v___x_1170_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_skipExplicit___boxed(lean_object* v_lvls_1172_, lean_object* v_i_1173_){
_start:
{
lean_object* v_res_1174_; 
v_res_1174_ = l___private_Lean_Level_0__Lean_Level_skipExplicit(v_lvls_1172_, v_i_1173_);
lean_dec_ref(v_lvls_1172_);
return v_res_1174_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Level_0__Lean_Level_isExplicitSubsumedAux(lean_object* v_lvls_1175_, lean_object* v_maxExplicit_1176_, lean_object* v_i_1177_){
_start:
{
lean_object* v___x_1178_; uint8_t v___x_1179_; 
v___x_1178_ = lean_array_get_size(v_lvls_1175_);
v___x_1179_ = lean_nat_dec_lt(v_i_1177_, v___x_1178_);
if (v___x_1179_ == 0)
{
lean_dec(v_i_1177_);
return v___x_1179_;
}
else
{
lean_object* v_lvl_1180_; lean_object* v___x_1181_; uint8_t v___x_1182_; 
v_lvl_1180_ = lean_array_fget_borrowed(v_lvls_1175_, v_i_1177_);
v___x_1181_ = l_Lean_Level_getOffset(v_lvl_1180_);
v___x_1182_ = lean_nat_dec_le(v_maxExplicit_1176_, v___x_1181_);
lean_dec(v___x_1181_);
if (v___x_1182_ == 0)
{
lean_object* v___x_1183_; lean_object* v___x_1184_; 
v___x_1183_ = lean_unsigned_to_nat(1u);
v___x_1184_ = lean_nat_add(v_i_1177_, v___x_1183_);
lean_dec(v_i_1177_);
v_i_1177_ = v___x_1184_;
goto _start;
}
else
{
lean_dec(v_i_1177_);
return v___x_1182_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_isExplicitSubsumedAux___boxed(lean_object* v_lvls_1186_, lean_object* v_maxExplicit_1187_, lean_object* v_i_1188_){
_start:
{
uint8_t v_res_1189_; lean_object* v_r_1190_; 
v_res_1189_ = l___private_Lean_Level_0__Lean_Level_isExplicitSubsumedAux(v_lvls_1186_, v_maxExplicit_1187_, v_i_1188_);
lean_dec(v_maxExplicit_1187_);
lean_dec_ref(v_lvls_1186_);
v_r_1190_ = lean_box(v_res_1189_);
return v_r_1190_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Level_0__Lean_Level_isExplicitSubsumed(lean_object* v_lvls_1191_, lean_object* v_firstNonExplicit_1192_){
_start:
{
lean_object* v___x_1193_; uint8_t v___x_1194_; 
v___x_1193_ = lean_unsigned_to_nat(0u);
v___x_1194_ = lean_nat_dec_eq(v_firstNonExplicit_1192_, v___x_1193_);
if (v___x_1194_ == 0)
{
lean_object* v___x_1195_; lean_object* v___x_1196_; lean_object* v___x_1197_; lean_object* v___x_1198_; lean_object* v_max_1199_; uint8_t v___x_1200_; 
v___x_1195_ = lean_box(0);
v___x_1196_ = lean_unsigned_to_nat(1u);
v___x_1197_ = lean_nat_sub(v_firstNonExplicit_1192_, v___x_1196_);
v___x_1198_ = lean_array_get_borrowed(v___x_1195_, v_lvls_1191_, v___x_1197_);
lean_dec(v___x_1197_);
v_max_1199_ = l_Lean_Level_getOffset(v___x_1198_);
v___x_1200_ = l___private_Lean_Level_0__Lean_Level_isExplicitSubsumedAux(v_lvls_1191_, v_max_1199_, v_firstNonExplicit_1192_);
lean_dec(v_max_1199_);
return v___x_1200_;
}
else
{
uint8_t v___x_1201_; 
lean_dec(v_firstNonExplicit_1192_);
v___x_1201_ = 0;
return v___x_1201_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_isExplicitSubsumed___boxed(lean_object* v_lvls_1202_, lean_object* v_firstNonExplicit_1203_){
_start:
{
uint8_t v_res_1204_; lean_object* v_r_1205_; 
v_res_1204_ = l___private_Lean_Level_0__Lean_Level_isExplicitSubsumed(v_lvls_1202_, v_firstNonExplicit_1203_);
lean_dec_ref(v_lvls_1202_);
v_r_1205_ = lean_box(v_res_1204_);
return v_r_1205_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Level_normalize_spec__2(lean_object* v_msg_1206_){
_start:
{
lean_object* v___x_1207_; lean_object* v___x_1208_; 
v___x_1207_ = lean_box(0);
v___x_1208_ = lean_panic_fn_borrowed(v___x_1207_, v_msg_1206_);
return v___x_1208_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1_spec__1___redArg(lean_object* v_hi_1209_, lean_object* v_pivot_1210_, lean_object* v_as_1211_, lean_object* v_i_1212_, lean_object* v_k_1213_){
_start:
{
uint8_t v___x_1214_; 
v___x_1214_ = lean_nat_dec_lt(v_k_1213_, v_hi_1209_);
if (v___x_1214_ == 0)
{
lean_object* v___x_1215_; lean_object* v___x_1216_; 
lean_dec(v_k_1213_);
v___x_1215_ = lean_array_fswap(v_as_1211_, v_i_1212_, v_hi_1209_);
v___x_1216_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1216_, 0, v_i_1212_);
lean_ctor_set(v___x_1216_, 1, v___x_1215_);
return v___x_1216_;
}
else
{
lean_object* v___x_1217_; uint8_t v___x_1218_; 
v___x_1217_ = lean_array_fget_borrowed(v_as_1211_, v_k_1213_);
v___x_1218_ = l_Lean_Level_normLt(v___x_1217_, v_pivot_1210_);
if (v___x_1218_ == 0)
{
lean_object* v___x_1219_; lean_object* v___x_1220_; 
v___x_1219_ = lean_unsigned_to_nat(1u);
v___x_1220_ = lean_nat_add(v_k_1213_, v___x_1219_);
lean_dec(v_k_1213_);
v_k_1213_ = v___x_1220_;
goto _start;
}
else
{
lean_object* v___x_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; 
v___x_1222_ = lean_array_fswap(v_as_1211_, v_i_1212_, v_k_1213_);
v___x_1223_ = lean_unsigned_to_nat(1u);
v___x_1224_ = lean_nat_add(v_i_1212_, v___x_1223_);
lean_dec(v_i_1212_);
v___x_1225_ = lean_nat_add(v_k_1213_, v___x_1223_);
lean_dec(v_k_1213_);
v_as_1211_ = v___x_1222_;
v_i_1212_ = v___x_1224_;
v_k_1213_ = v___x_1225_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1_spec__1___redArg___boxed(lean_object* v_hi_1227_, lean_object* v_pivot_1228_, lean_object* v_as_1229_, lean_object* v_i_1230_, lean_object* v_k_1231_){
_start:
{
lean_object* v_res_1232_; 
v_res_1232_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1_spec__1___redArg(v_hi_1227_, v_pivot_1228_, v_as_1229_, v_i_1230_, v_k_1231_);
lean_dec(v_pivot_1228_);
lean_dec(v_hi_1227_);
return v_res_1232_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1___redArg(lean_object* v_n_1233_, lean_object* v_as_1234_, lean_object* v_lo_1235_, lean_object* v_hi_1236_){
_start:
{
lean_object* v___y_1238_; uint8_t v___x_1248_; 
v___x_1248_ = lean_nat_dec_lt(v_lo_1235_, v_hi_1236_);
if (v___x_1248_ == 0)
{
lean_dec(v_lo_1235_);
return v_as_1234_;
}
else
{
lean_object* v___x_1249_; lean_object* v___x_1250_; lean_object* v_mid_1251_; lean_object* v___y_1253_; lean_object* v___y_1259_; lean_object* v___x_1264_; lean_object* v___x_1265_; uint8_t v___x_1266_; 
v___x_1249_ = lean_nat_add(v_lo_1235_, v_hi_1236_);
v___x_1250_ = lean_unsigned_to_nat(1u);
v_mid_1251_ = lean_nat_shiftr(v___x_1249_, v___x_1250_);
lean_dec(v___x_1249_);
v___x_1264_ = lean_array_fget_borrowed(v_as_1234_, v_mid_1251_);
v___x_1265_ = lean_array_fget_borrowed(v_as_1234_, v_lo_1235_);
v___x_1266_ = l_Lean_Level_normLt(v___x_1264_, v___x_1265_);
if (v___x_1266_ == 0)
{
v___y_1259_ = v_as_1234_;
goto v___jp_1258_;
}
else
{
lean_object* v___x_1267_; 
v___x_1267_ = lean_array_fswap(v_as_1234_, v_lo_1235_, v_mid_1251_);
v___y_1259_ = v___x_1267_;
goto v___jp_1258_;
}
v___jp_1252_:
{
lean_object* v___x_1254_; lean_object* v___x_1255_; uint8_t v___x_1256_; 
v___x_1254_ = lean_array_fget_borrowed(v___y_1253_, v_mid_1251_);
v___x_1255_ = lean_array_fget_borrowed(v___y_1253_, v_hi_1236_);
v___x_1256_ = l_Lean_Level_normLt(v___x_1254_, v___x_1255_);
if (v___x_1256_ == 0)
{
lean_dec(v_mid_1251_);
v___y_1238_ = v___y_1253_;
goto v___jp_1237_;
}
else
{
lean_object* v___x_1257_; 
v___x_1257_ = lean_array_fswap(v___y_1253_, v_mid_1251_, v_hi_1236_);
lean_dec(v_mid_1251_);
v___y_1238_ = v___x_1257_;
goto v___jp_1237_;
}
}
v___jp_1258_:
{
lean_object* v___x_1260_; lean_object* v___x_1261_; uint8_t v___x_1262_; 
v___x_1260_ = lean_array_fget_borrowed(v___y_1259_, v_hi_1236_);
v___x_1261_ = lean_array_fget_borrowed(v___y_1259_, v_lo_1235_);
v___x_1262_ = l_Lean_Level_normLt(v___x_1260_, v___x_1261_);
if (v___x_1262_ == 0)
{
v___y_1253_ = v___y_1259_;
goto v___jp_1252_;
}
else
{
lean_object* v___x_1263_; 
v___x_1263_ = lean_array_fswap(v___y_1259_, v_lo_1235_, v_hi_1236_);
v___y_1253_ = v___x_1263_;
goto v___jp_1252_;
}
}
}
v___jp_1237_:
{
lean_object* v_pivot_1239_; lean_object* v___x_1240_; lean_object* v_fst_1241_; lean_object* v_snd_1242_; uint8_t v___x_1243_; 
v_pivot_1239_ = lean_array_fget(v___y_1238_, v_hi_1236_);
lean_inc_n(v_lo_1235_, 2);
v___x_1240_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1_spec__1___redArg(v_hi_1236_, v_pivot_1239_, v___y_1238_, v_lo_1235_, v_lo_1235_);
lean_dec(v_pivot_1239_);
v_fst_1241_ = lean_ctor_get(v___x_1240_, 0);
lean_inc(v_fst_1241_);
v_snd_1242_ = lean_ctor_get(v___x_1240_, 1);
lean_inc(v_snd_1242_);
lean_dec_ref(v___x_1240_);
v___x_1243_ = lean_nat_dec_le(v_hi_1236_, v_fst_1241_);
if (v___x_1243_ == 0)
{
lean_object* v___x_1244_; lean_object* v___x_1245_; lean_object* v___x_1246_; 
v___x_1244_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1___redArg(v_n_1233_, v_snd_1242_, v_lo_1235_, v_fst_1241_);
v___x_1245_ = lean_unsigned_to_nat(1u);
v___x_1246_ = lean_nat_add(v_fst_1241_, v___x_1245_);
lean_dec(v_fst_1241_);
v_as_1234_ = v___x_1244_;
v_lo_1235_ = v___x_1246_;
goto _start;
}
else
{
lean_dec(v_fst_1241_);
lean_dec(v_lo_1235_);
return v_snd_1242_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1___redArg___boxed(lean_object* v_n_1268_, lean_object* v_as_1269_, lean_object* v_lo_1270_, lean_object* v_hi_1271_){
_start:
{
lean_object* v_res_1272_; 
v_res_1272_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1___redArg(v_n_1268_, v_as_1269_, v_lo_1270_, v_hi_1271_);
lean_dec(v_hi_1271_);
lean_dec(v_n_1268_);
return v_res_1272_;
}
}
static lean_object* _init_l_Lean_Level_normalize___closed__3(void){
_start:
{
lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; 
v___x_1277_ = ((lean_object*)(l_Lean_Level_normalize___closed__2));
v___x_1278_ = lean_unsigned_to_nat(11u);
v___x_1279_ = lean_unsigned_to_nat(403u);
v___x_1280_ = ((lean_object*)(l_Lean_Level_normalize___closed__1));
v___x_1281_ = ((lean_object*)(l_Lean_Level_mvarId_x21___closed__0));
v___x_1282_ = l_mkPanicMessageWithDecl(v___x_1281_, v___x_1280_, v___x_1279_, v___x_1278_, v___x_1277_);
return v___x_1282_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_normalize(lean_object* v_l_1283_){
_start:
{
uint8_t v___x_1284_; 
v___x_1284_ = l_Lean_Level_isAlreadyNormalizedCheap(v_l_1283_);
if (v___x_1284_ == 0)
{
lean_object* v_k_1285_; lean_object* v_u_1286_; 
v_k_1285_ = l_Lean_Level_getOffset(v_l_1283_);
v_u_1286_ = l_Lean_Level_getLevelOffset(v_l_1283_);
switch(lean_obj_tag(v_u_1286_))
{
case 2:
{
lean_object* v_a_1287_; lean_object* v_a_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v_lvls_1292_; lean_object* v_lvls_1293_; lean_object* v___x_1294_; lean_object* v___y_1296_; lean_object* v___y_1297_; lean_object* v___y_1304_; lean_object* v___x_1308_; lean_object* v___y_1310_; lean_object* v___y_1311_; uint8_t v___x_1313_; 
v_a_1287_ = lean_ctor_get(v_u_1286_, 0);
lean_inc(v_a_1287_);
v_a_1288_ = lean_ctor_get(v_u_1286_, 1);
lean_inc(v_a_1288_);
lean_dec_ref_known(v_u_1286_, 2);
v___x_1289_ = lean_box(0);
v___x_1290_ = lean_unsigned_to_nat(0u);
v___x_1291_ = ((lean_object*)(l_Lean_Level_normalize___closed__0));
v_lvls_1292_ = l___private_Lean_Level_0__Lean_Level_getMaxArgsAux___at___00Lean_Level_normalize_spec__0(v_a_1287_, v___x_1284_, v___x_1291_);
v_lvls_1293_ = l___private_Lean_Level_0__Lean_Level_getMaxArgsAux___at___00Lean_Level_normalize_spec__0(v_a_1288_, v___x_1284_, v_lvls_1292_);
v___x_1294_ = lean_unsigned_to_nat(1u);
v___x_1308_ = lean_array_get_size(v_lvls_1293_);
v___x_1313_ = lean_nat_dec_eq(v___x_1308_, v___x_1290_);
if (v___x_1313_ == 0)
{
lean_object* v___x_1314_; lean_object* v___y_1316_; uint8_t v___x_1318_; 
v___x_1314_ = lean_nat_sub(v___x_1308_, v___x_1294_);
v___x_1318_ = lean_nat_dec_le(v___x_1290_, v___x_1314_);
if (v___x_1318_ == 0)
{
lean_inc(v___x_1314_);
v___y_1316_ = v___x_1314_;
goto v___jp_1315_;
}
else
{
v___y_1316_ = v___x_1290_;
goto v___jp_1315_;
}
v___jp_1315_:
{
uint8_t v___x_1317_; 
v___x_1317_ = lean_nat_dec_le(v___y_1316_, v___x_1314_);
if (v___x_1317_ == 0)
{
lean_dec(v___x_1314_);
lean_inc(v___y_1316_);
v___y_1310_ = v___y_1316_;
v___y_1311_ = v___y_1316_;
goto v___jp_1309_;
}
else
{
v___y_1310_ = v___y_1316_;
v___y_1311_ = v___x_1314_;
goto v___jp_1309_;
}
}
}
else
{
v___y_1304_ = v_lvls_1293_;
goto v___jp_1303_;
}
v___jp_1295_:
{
lean_object* v_lvl_u2081_1298_; lean_object* v_prev_1299_; lean_object* v_prevK_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; 
v_lvl_u2081_1298_ = lean_array_get_borrowed(v___x_1289_, v___y_1296_, v___y_1297_);
v_prev_1299_ = l_Lean_Level_getLevelOffset(v_lvl_u2081_1298_);
v_prevK_1300_ = l_Lean_Level_getOffset(v_lvl_u2081_1298_);
v___x_1301_ = lean_nat_add(v___y_1297_, v___x_1294_);
lean_dec(v___y_1297_);
v___x_1302_ = l___private_Lean_Level_0__Lean_Level_mkMaxAux(v___y_1296_, v_k_1285_, v___x_1301_, v_prev_1299_, v_prevK_1300_, v___x_1289_);
lean_dec(v_k_1285_);
lean_dec_ref(v___y_1296_);
return v___x_1302_;
}
v___jp_1303_:
{
lean_object* v_firstNonExplicit_1305_; uint8_t v___x_1306_; 
v_firstNonExplicit_1305_ = l___private_Lean_Level_0__Lean_Level_skipExplicit(v___y_1304_, v___x_1290_);
lean_inc(v_firstNonExplicit_1305_);
v___x_1306_ = l___private_Lean_Level_0__Lean_Level_isExplicitSubsumed(v___y_1304_, v_firstNonExplicit_1305_);
if (v___x_1306_ == 0)
{
lean_object* v___x_1307_; 
v___x_1307_ = lean_nat_sub(v_firstNonExplicit_1305_, v___x_1294_);
lean_dec(v_firstNonExplicit_1305_);
v___y_1296_ = v___y_1304_;
v___y_1297_ = v___x_1307_;
goto v___jp_1295_;
}
else
{
v___y_1296_ = v___y_1304_;
v___y_1297_ = v_firstNonExplicit_1305_;
goto v___jp_1295_;
}
}
v___jp_1309_:
{
lean_object* v___x_1312_; 
v___x_1312_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1___redArg(v___x_1308_, v_lvls_1293_, v___y_1310_, v___y_1311_);
lean_dec(v___y_1311_);
v___y_1304_ = v___x_1312_;
goto v___jp_1303_;
}
}
case 3:
{
lean_object* v_a_1319_; lean_object* v_a_1320_; uint8_t v___x_1321_; 
v_a_1319_ = lean_ctor_get(v_u_1286_, 0);
lean_inc(v_a_1319_);
v_a_1320_ = lean_ctor_get(v_u_1286_, 1);
lean_inc(v_a_1320_);
lean_dec_ref_known(v_u_1286_, 2);
v___x_1321_ = l_Lean_Level_isNeverZero(v_a_1320_);
if (v___x_1321_ == 0)
{
lean_object* v_l_u2081_1322_; lean_object* v_l_u2082_1323_; lean_object* v___x_1324_; lean_object* v___x_1325_; 
v_l_u2081_1322_ = l_Lean_Level_normalize(v_a_1319_);
lean_dec(v_a_1319_);
v_l_u2082_1323_ = l_Lean_Level_normalize(v_a_1320_);
lean_dec(v_a_1320_);
v___x_1324_ = l___private_Lean_Level_0__Lean_Level_mkIMaxAux(v_l_u2081_1322_, v_l_u2082_1323_);
v___x_1325_ = l_Lean_Level_addOffsetAux(v_k_1285_, v___x_1324_);
return v___x_1325_;
}
else
{
lean_object* v___x_1326_; lean_object* v___x_1327_; lean_object* v___x_1328_; 
v___x_1326_ = l_Lean_Level_max___override(v_a_1319_, v_a_1320_);
v___x_1327_ = l_Lean_Level_normalize(v___x_1326_);
lean_dec(v___x_1326_);
v___x_1328_ = l_Lean_Level_addOffsetAux(v_k_1285_, v___x_1327_);
return v___x_1328_;
}
}
default: 
{
lean_object* v___x_1329_; lean_object* v___x_1330_; 
lean_dec(v_u_1286_);
lean_dec(v_k_1285_);
v___x_1329_ = lean_obj_once(&l_Lean_Level_normalize___closed__3, &l_Lean_Level_normalize___closed__3_once, _init_l_Lean_Level_normalize___closed__3);
v___x_1330_ = l_panic___at___00Lean_Level_normalize_spec__2(v___x_1329_);
return v___x_1330_;
}
}
}
else
{
lean_inc(v_l_1283_);
return v_l_1283_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_getMaxArgsAux___at___00Lean_Level_normalize_spec__0(lean_object* v_x_1331_, uint8_t v_x_1332_, lean_object* v_x_1333_){
_start:
{
if (lean_obj_tag(v_x_1331_) == 2)
{
lean_object* v_a_1334_; lean_object* v_a_1335_; lean_object* v___x_1336_; 
v_a_1334_ = lean_ctor_get(v_x_1331_, 0);
lean_inc(v_a_1334_);
v_a_1335_ = lean_ctor_get(v_x_1331_, 1);
lean_inc(v_a_1335_);
lean_dec_ref_known(v_x_1331_, 2);
v___x_1336_ = l___private_Lean_Level_0__Lean_Level_getMaxArgsAux___at___00Lean_Level_normalize_spec__0(v_a_1334_, v_x_1332_, v_x_1333_);
v_x_1331_ = v_a_1335_;
v_x_1333_ = v___x_1336_;
goto _start;
}
else
{
if (v_x_1332_ == 0)
{
lean_object* v___x_1338_; uint8_t v___x_1339_; 
v___x_1338_ = l_Lean_Level_normalize(v_x_1331_);
lean_dec(v_x_1331_);
v___x_1339_ = 1;
v_x_1331_ = v___x_1338_;
v_x_1332_ = v___x_1339_;
goto _start;
}
else
{
lean_object* v___x_1341_; 
v___x_1341_ = lean_array_push(v_x_1333_, v_x_1331_);
return v___x_1341_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_getMaxArgsAux___at___00Lean_Level_normalize_spec__0___boxed(lean_object* v_x_1342_, lean_object* v_x_1343_, lean_object* v_x_1344_){
_start:
{
uint8_t v_x_493__boxed_1345_; lean_object* v_res_1346_; 
v_x_493__boxed_1345_ = lean_unbox(v_x_1343_);
v_res_1346_ = l___private_Lean_Level_0__Lean_Level_getMaxArgsAux___at___00Lean_Level_normalize_spec__0(v_x_1342_, v_x_493__boxed_1345_, v_x_1344_);
return v_res_1346_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_normalize___boxed(lean_object* v_l_1347_){
_start:
{
lean_object* v_res_1348_; 
v_res_1348_ = l_Lean_Level_normalize(v_l_1347_);
lean_dec(v_l_1347_);
return v_res_1348_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1(lean_object* v_n_1349_, lean_object* v_as_1350_, lean_object* v_lo_1351_, lean_object* v_hi_1352_, lean_object* v_w_1353_, lean_object* v_hlo_1354_, lean_object* v_hhi_1355_){
_start:
{
lean_object* v___x_1356_; 
v___x_1356_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1___redArg(v_n_1349_, v_as_1350_, v_lo_1351_, v_hi_1352_);
return v___x_1356_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1___boxed(lean_object* v_n_1357_, lean_object* v_as_1358_, lean_object* v_lo_1359_, lean_object* v_hi_1360_, lean_object* v_w_1361_, lean_object* v_hlo_1362_, lean_object* v_hhi_1363_){
_start:
{
lean_object* v_res_1364_; 
v_res_1364_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1(v_n_1357_, v_as_1358_, v_lo_1359_, v_hi_1360_, v_w_1361_, v_hlo_1362_, v_hhi_1363_);
lean_dec(v_hi_1360_);
lean_dec(v_n_1357_);
return v_res_1364_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1_spec__1(lean_object* v_n_1365_, lean_object* v_lo_1366_, lean_object* v_hi_1367_, lean_object* v_hhi_1368_, lean_object* v_pivot_1369_, lean_object* v_as_1370_, lean_object* v_i_1371_, lean_object* v_k_1372_, lean_object* v_ilo_1373_, lean_object* v_ik_1374_, lean_object* v_w_1375_){
_start:
{
lean_object* v___x_1376_; 
v___x_1376_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1_spec__1___redArg(v_hi_1367_, v_pivot_1369_, v_as_1370_, v_i_1371_, v_k_1372_);
return v___x_1376_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1_spec__1___boxed(lean_object* v_n_1377_, lean_object* v_lo_1378_, lean_object* v_hi_1379_, lean_object* v_hhi_1380_, lean_object* v_pivot_1381_, lean_object* v_as_1382_, lean_object* v_i_1383_, lean_object* v_k_1384_, lean_object* v_ilo_1385_, lean_object* v_ik_1386_, lean_object* v_w_1387_){
_start:
{
lean_object* v_res_1388_; 
v_res_1388_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Level_normalize_spec__1_spec__1(v_n_1377_, v_lo_1378_, v_hi_1379_, v_hhi_1380_, v_pivot_1381_, v_as_1382_, v_i_1383_, v_k_1384_, v_ilo_1385_, v_ik_1386_, v_w_1387_);
lean_dec(v_pivot_1381_);
lean_dec(v_hi_1379_);
lean_dec(v_lo_1378_);
lean_dec(v_n_1377_);
return v_res_1388_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_instBEqVarNode_beq(lean_object* v_x_1391_, lean_object* v_x_1392_){
_start:
{
lean_object* v_var_1393_; lean_object* v_offset_1394_; lean_object* v_var_1395_; lean_object* v_offset_1396_; uint8_t v___x_1397_; 
v_var_1393_ = lean_ctor_get(v_x_1391_, 0);
v_offset_1394_ = lean_ctor_get(v_x_1391_, 1);
v_var_1395_ = lean_ctor_get(v_x_1392_, 0);
v_offset_1396_ = lean_ctor_get(v_x_1392_, 1);
v___x_1397_ = lean_name_eq(v_var_1393_, v_var_1395_);
if (v___x_1397_ == 0)
{
return v___x_1397_;
}
else
{
uint8_t v___x_1398_; 
v___x_1398_ = lean_nat_dec_eq(v_offset_1394_, v_offset_1396_);
return v___x_1398_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instBEqVarNode_beq___boxed(lean_object* v_x_1399_, lean_object* v_x_1400_){
_start:
{
uint8_t v_res_1401_; lean_object* v_r_1402_; 
v_res_1401_ = l_Lean_Level_Canonical_instBEqVarNode_beq(v_x_1399_, v_x_1400_);
lean_dec_ref(v_x_1400_);
lean_dec_ref(v_x_1399_);
v_r_1402_ = lean_box(v_res_1401_);
return v_r_1402_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_instOrdVarNode_ord(lean_object* v_x_1405_, lean_object* v_x_1406_){
_start:
{
lean_object* v_var_1407_; lean_object* v_offset_1408_; lean_object* v_var_1409_; lean_object* v_offset_1410_; uint8_t v___x_1411_; 
v_var_1407_ = lean_ctor_get(v_x_1405_, 0);
v_offset_1408_ = lean_ctor_get(v_x_1405_, 1);
v_var_1409_ = lean_ctor_get(v_x_1406_, 0);
v_offset_1410_ = lean_ctor_get(v_x_1406_, 1);
v___x_1411_ = l_Lean_Name_cmp(v_var_1407_, v_var_1409_);
if (v___x_1411_ == 1)
{
uint8_t v___x_1412_; 
v___x_1412_ = lean_nat_dec_lt(v_offset_1408_, v_offset_1410_);
if (v___x_1412_ == 0)
{
uint8_t v___x_1413_; 
v___x_1413_ = lean_nat_dec_eq(v_offset_1408_, v_offset_1410_);
if (v___x_1413_ == 0)
{
uint8_t v___x_1414_; 
v___x_1414_ = 2;
return v___x_1414_;
}
else
{
return v___x_1411_;
}
}
else
{
uint8_t v___x_1415_; 
v___x_1415_ = 0;
return v___x_1415_;
}
}
else
{
return v___x_1411_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instOrdVarNode_ord___boxed(lean_object* v_x_1416_, lean_object* v_x_1417_){
_start:
{
uint8_t v_res_1418_; lean_object* v_r_1419_; 
v_res_1418_ = l_Lean_Level_Canonical_instOrdVarNode_ord(v_x_1416_, v_x_1417_);
lean_dec_ref(v_x_1417_);
lean_dec_ref(v_x_1416_);
v_r_1419_ = lean_box(v_res_1418_);
return v_r_1419_;
}
}
static lean_object* _init_l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__4(void){
_start:
{
lean_object* v___x_1431_; lean_object* v___x_1432_; 
v___x_1431_ = lean_unsigned_to_nat(7u);
v___x_1432_ = lean_nat_to_int(v___x_1431_);
return v___x_1432_;
}
}
static lean_object* _init_l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__9(void){
_start:
{
lean_object* v___x_1439_; lean_object* v___x_1440_; 
v___x_1439_ = lean_unsigned_to_nat(10u);
v___x_1440_ = lean_nat_to_int(v___x_1439_);
return v___x_1440_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instReprVarNode_repr___redArg(lean_object* v_x_1441_){
_start:
{
lean_object* v_var_1442_; lean_object* v_offset_1443_; lean_object* v___x_1445_; uint8_t v_isShared_1446_; uint8_t v_isSharedCheck_1478_; 
v_var_1442_ = lean_ctor_get(v_x_1441_, 0);
v_offset_1443_ = lean_ctor_get(v_x_1441_, 1);
v_isSharedCheck_1478_ = !lean_is_exclusive(v_x_1441_);
if (v_isSharedCheck_1478_ == 0)
{
v___x_1445_ = v_x_1441_;
v_isShared_1446_ = v_isSharedCheck_1478_;
goto v_resetjp_1444_;
}
else
{
lean_inc(v_offset_1443_);
lean_inc(v_var_1442_);
lean_dec(v_x_1441_);
v___x_1445_ = lean_box(0);
v_isShared_1446_ = v_isSharedCheck_1478_;
goto v_resetjp_1444_;
}
v_resetjp_1444_:
{
lean_object* v___x_1447_; lean_object* v___x_1448_; lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v___x_1451_; lean_object* v___x_1453_; 
v___x_1447_ = ((lean_object*)(l_Lean_instReprLevelMVarId_repr___redArg___closed__5));
v___x_1448_ = ((lean_object*)(l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__3));
v___x_1449_ = lean_obj_once(&l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__4, &l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__4_once, _init_l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__4);
v___x_1450_ = lean_unsigned_to_nat(0u);
v___x_1451_ = l_Lean_Name_reprPrec(v_var_1442_, v___x_1450_);
if (v_isShared_1446_ == 0)
{
lean_ctor_set_tag(v___x_1445_, 4);
lean_ctor_set(v___x_1445_, 1, v___x_1451_);
lean_ctor_set(v___x_1445_, 0, v___x_1449_);
v___x_1453_ = v___x_1445_;
goto v_reusejp_1452_;
}
else
{
lean_object* v_reuseFailAlloc_1477_; 
v_reuseFailAlloc_1477_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1477_, 0, v___x_1449_);
lean_ctor_set(v_reuseFailAlloc_1477_, 1, v___x_1451_);
v___x_1453_ = v_reuseFailAlloc_1477_;
goto v_reusejp_1452_;
}
v_reusejp_1452_:
{
uint8_t v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; lean_object* v___x_1459_; lean_object* v___x_1460_; lean_object* v___x_1461_; lean_object* v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; lean_object* v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; 
v___x_1454_ = 0;
v___x_1455_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1455_, 0, v___x_1453_);
lean_ctor_set_uint8(v___x_1455_, sizeof(void*)*1, v___x_1454_);
v___x_1456_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1456_, 0, v___x_1448_);
lean_ctor_set(v___x_1456_, 1, v___x_1455_);
v___x_1457_ = ((lean_object*)(l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__6));
v___x_1458_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1458_, 0, v___x_1456_);
lean_ctor_set(v___x_1458_, 1, v___x_1457_);
v___x_1459_ = lean_box(1);
v___x_1460_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1460_, 0, v___x_1458_);
lean_ctor_set(v___x_1460_, 1, v___x_1459_);
v___x_1461_ = ((lean_object*)(l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__8));
v___x_1462_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1462_, 0, v___x_1460_);
lean_ctor_set(v___x_1462_, 1, v___x_1461_);
v___x_1463_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1463_, 0, v___x_1462_);
lean_ctor_set(v___x_1463_, 1, v___x_1447_);
v___x_1464_ = lean_obj_once(&l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__9, &l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__9_once, _init_l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__9);
v___x_1465_ = l_Nat_reprFast(v_offset_1443_);
lean_dec(v_offset_1443_);
v___x_1466_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1466_, 0, v___x_1465_);
v___x_1467_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1467_, 0, v___x_1464_);
lean_ctor_set(v___x_1467_, 1, v___x_1466_);
v___x_1468_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1468_, 0, v___x_1467_);
lean_ctor_set_uint8(v___x_1468_, sizeof(void*)*1, v___x_1454_);
v___x_1469_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1469_, 0, v___x_1463_);
lean_ctor_set(v___x_1469_, 1, v___x_1468_);
v___x_1470_ = lean_obj_once(&l_Lean_instReprLevelMVarId_repr___redArg___closed__10, &l_Lean_instReprLevelMVarId_repr___redArg___closed__10_once, _init_l_Lean_instReprLevelMVarId_repr___redArg___closed__10);
v___x_1471_ = ((lean_object*)(l_Lean_instReprLevelMVarId_repr___redArg___closed__11));
v___x_1472_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1472_, 0, v___x_1471_);
lean_ctor_set(v___x_1472_, 1, v___x_1469_);
v___x_1473_ = ((lean_object*)(l_Lean_instReprLevelMVarId_repr___redArg___closed__12));
v___x_1474_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1474_, 0, v___x_1472_);
lean_ctor_set(v___x_1474_, 1, v___x_1473_);
v___x_1475_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1475_, 0, v___x_1470_);
lean_ctor_set(v___x_1475_, 1, v___x_1474_);
v___x_1476_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1476_, 0, v___x_1475_);
lean_ctor_set_uint8(v___x_1476_, sizeof(void*)*1, v___x_1454_);
return v___x_1476_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instReprVarNode_repr(lean_object* v_x_1479_, lean_object* v_prec_1480_){
_start:
{
lean_object* v___x_1481_; 
v___x_1481_ = l_Lean_Level_Canonical_instReprVarNode_repr___redArg(v_x_1479_);
return v___x_1481_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instReprVarNode_repr___boxed(lean_object* v_x_1482_, lean_object* v_prec_1483_){
_start:
{
lean_object* v_res_1484_; 
v_res_1484_ = l_Lean_Level_Canonical_instReprVarNode_repr(v_x_1482_, v_prec_1483_);
lean_dec(v_prec_1483_);
return v_res_1484_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0_spec__0_spec__1_spec__2(lean_object* v_x_1487_, lean_object* v_x_1488_, lean_object* v_x_1489_){
_start:
{
if (lean_obj_tag(v_x_1489_) == 0)
{
lean_dec(v_x_1487_);
return v_x_1488_;
}
else
{
lean_object* v_head_1490_; lean_object* v_tail_1491_; lean_object* v___x_1493_; uint8_t v_isShared_1494_; uint8_t v_isSharedCheck_1501_; 
v_head_1490_ = lean_ctor_get(v_x_1489_, 0);
v_tail_1491_ = lean_ctor_get(v_x_1489_, 1);
v_isSharedCheck_1501_ = !lean_is_exclusive(v_x_1489_);
if (v_isSharedCheck_1501_ == 0)
{
v___x_1493_ = v_x_1489_;
v_isShared_1494_ = v_isSharedCheck_1501_;
goto v_resetjp_1492_;
}
else
{
lean_inc(v_tail_1491_);
lean_inc(v_head_1490_);
lean_dec(v_x_1489_);
v___x_1493_ = lean_box(0);
v_isShared_1494_ = v_isSharedCheck_1501_;
goto v_resetjp_1492_;
}
v_resetjp_1492_:
{
lean_object* v___x_1496_; 
lean_inc(v_x_1487_);
if (v_isShared_1494_ == 0)
{
lean_ctor_set_tag(v___x_1493_, 5);
lean_ctor_set(v___x_1493_, 1, v_x_1487_);
lean_ctor_set(v___x_1493_, 0, v_x_1488_);
v___x_1496_ = v___x_1493_;
goto v_reusejp_1495_;
}
else
{
lean_object* v_reuseFailAlloc_1500_; 
v_reuseFailAlloc_1500_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1500_, 0, v_x_1488_);
lean_ctor_set(v_reuseFailAlloc_1500_, 1, v_x_1487_);
v___x_1496_ = v_reuseFailAlloc_1500_;
goto v_reusejp_1495_;
}
v_reusejp_1495_:
{
lean_object* v___x_1497_; lean_object* v___x_1498_; 
v___x_1497_ = l_Lean_Level_Canonical_instReprVarNode_repr___redArg(v_head_1490_);
v___x_1498_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1498_, 0, v___x_1496_);
lean_ctor_set(v___x_1498_, 1, v___x_1497_);
v_x_1488_ = v___x_1498_;
v_x_1489_ = v_tail_1491_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0_spec__0_spec__1(lean_object* v_x_1502_, lean_object* v_x_1503_, lean_object* v_x_1504_){
_start:
{
if (lean_obj_tag(v_x_1504_) == 0)
{
lean_dec(v_x_1502_);
return v_x_1503_;
}
else
{
lean_object* v_head_1505_; lean_object* v_tail_1506_; lean_object* v___x_1508_; uint8_t v_isShared_1509_; uint8_t v_isSharedCheck_1516_; 
v_head_1505_ = lean_ctor_get(v_x_1504_, 0);
v_tail_1506_ = lean_ctor_get(v_x_1504_, 1);
v_isSharedCheck_1516_ = !lean_is_exclusive(v_x_1504_);
if (v_isSharedCheck_1516_ == 0)
{
v___x_1508_ = v_x_1504_;
v_isShared_1509_ = v_isSharedCheck_1516_;
goto v_resetjp_1507_;
}
else
{
lean_inc(v_tail_1506_);
lean_inc(v_head_1505_);
lean_dec(v_x_1504_);
v___x_1508_ = lean_box(0);
v_isShared_1509_ = v_isSharedCheck_1516_;
goto v_resetjp_1507_;
}
v_resetjp_1507_:
{
lean_object* v___x_1511_; 
lean_inc(v_x_1502_);
if (v_isShared_1509_ == 0)
{
lean_ctor_set_tag(v___x_1508_, 5);
lean_ctor_set(v___x_1508_, 1, v_x_1502_);
lean_ctor_set(v___x_1508_, 0, v_x_1503_);
v___x_1511_ = v___x_1508_;
goto v_reusejp_1510_;
}
else
{
lean_object* v_reuseFailAlloc_1515_; 
v_reuseFailAlloc_1515_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1515_, 0, v_x_1503_);
lean_ctor_set(v_reuseFailAlloc_1515_, 1, v_x_1502_);
v___x_1511_ = v_reuseFailAlloc_1515_;
goto v_reusejp_1510_;
}
v_reusejp_1510_:
{
lean_object* v___x_1512_; lean_object* v___x_1513_; lean_object* v___x_1514_; 
v___x_1512_ = l_Lean_Level_Canonical_instReprVarNode_repr___redArg(v_head_1505_);
v___x_1513_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1513_, 0, v___x_1511_);
lean_ctor_set(v___x_1513_, 1, v___x_1512_);
v___x_1514_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0_spec__0_spec__1_spec__2(v_x_1502_, v___x_1513_, v_tail_1506_);
return v___x_1514_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0_spec__0(lean_object* v_x_1517_, lean_object* v_x_1518_){
_start:
{
if (lean_obj_tag(v_x_1517_) == 0)
{
lean_object* v___x_1519_; 
lean_dec(v_x_1518_);
v___x_1519_ = lean_box(0);
return v___x_1519_;
}
else
{
lean_object* v_tail_1520_; 
v_tail_1520_ = lean_ctor_get(v_x_1517_, 1);
if (lean_obj_tag(v_tail_1520_) == 0)
{
lean_object* v_head_1521_; lean_object* v___x_1522_; 
lean_dec(v_x_1518_);
v_head_1521_ = lean_ctor_get(v_x_1517_, 0);
lean_inc(v_head_1521_);
lean_dec_ref_known(v_x_1517_, 2);
v___x_1522_ = l_Lean_Level_Canonical_instReprVarNode_repr___redArg(v_head_1521_);
return v___x_1522_;
}
else
{
lean_object* v_head_1523_; lean_object* v___x_1524_; lean_object* v___x_1525_; 
lean_inc_ref(v_tail_1520_);
v_head_1523_ = lean_ctor_get(v_x_1517_, 0);
lean_inc(v_head_1523_);
lean_dec_ref_known(v_x_1517_, 2);
v___x_1524_ = l_Lean_Level_Canonical_instReprVarNode_repr___redArg(v_head_1523_);
v___x_1525_ = l_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0_spec__0_spec__1(v_x_1518_, v___x_1524_, v_tail_1520_);
return v___x_1525_;
}
}
}
}
static lean_object* _init_l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__5(void){
_start:
{
lean_object* v___x_1534_; lean_object* v___x_1535_; 
v___x_1534_ = ((lean_object*)(l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__2));
v___x_1535_ = lean_string_length(v___x_1534_);
return v___x_1535_;
}
}
static lean_object* _init_l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__6(void){
_start:
{
lean_object* v___x_1536_; lean_object* v___x_1537_; 
v___x_1536_ = lean_obj_once(&l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__5, &l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__5_once, _init_l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__5);
v___x_1537_ = lean_nat_to_int(v___x_1536_);
return v___x_1537_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg(lean_object* v_a_1542_){
_start:
{
if (lean_obj_tag(v_a_1542_) == 0)
{
lean_object* v___x_1543_; 
v___x_1543_ = ((lean_object*)(l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__1));
return v___x_1543_;
}
else
{
lean_object* v___x_1544_; lean_object* v___x_1545_; lean_object* v___x_1546_; lean_object* v___x_1547_; lean_object* v___x_1548_; lean_object* v___x_1549_; lean_object* v___x_1550_; lean_object* v___x_1551_; uint8_t v___x_1552_; lean_object* v___x_1553_; 
v___x_1544_ = ((lean_object*)(l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__3));
v___x_1545_ = l_Std_Format_joinSep___at___00List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0_spec__0(v_a_1542_, v___x_1544_);
v___x_1546_ = lean_obj_once(&l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__6, &l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__6_once, _init_l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__6);
v___x_1547_ = ((lean_object*)(l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__7));
v___x_1548_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1548_, 0, v___x_1547_);
lean_ctor_set(v___x_1548_, 1, v___x_1545_);
v___x_1549_ = ((lean_object*)(l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg___closed__8));
v___x_1550_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1550_, 0, v___x_1548_);
lean_ctor_set(v___x_1550_, 1, v___x_1549_);
v___x_1551_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1551_, 0, v___x_1546_);
lean_ctor_set(v___x_1551_, 1, v___x_1550_);
v___x_1552_ = 0;
v___x_1553_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1553_, 0, v___x_1551_);
lean_ctor_set_uint8(v___x_1553_, sizeof(void*)*1, v___x_1552_);
return v___x_1553_;
}
}
}
static lean_object* _init_l_Lean_Level_Canonical_instReprNode_repr___redArg___closed__4(void){
_start:
{
lean_object* v___x_1563_; lean_object* v___x_1564_; 
v___x_1563_ = lean_unsigned_to_nat(9u);
v___x_1564_ = lean_nat_to_int(v___x_1563_);
return v___x_1564_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instReprNode_repr___redArg(lean_object* v_x_1565_){
_start:
{
lean_object* v_const_1566_; lean_object* v_var_1567_; lean_object* v___x_1569_; uint8_t v_isShared_1570_; uint8_t v_isSharedCheck_1601_; 
v_const_1566_ = lean_ctor_get(v_x_1565_, 0);
v_var_1567_ = lean_ctor_get(v_x_1565_, 1);
v_isSharedCheck_1601_ = !lean_is_exclusive(v_x_1565_);
if (v_isSharedCheck_1601_ == 0)
{
v___x_1569_ = v_x_1565_;
v_isShared_1570_ = v_isSharedCheck_1601_;
goto v_resetjp_1568_;
}
else
{
lean_inc(v_var_1567_);
lean_inc(v_const_1566_);
lean_dec(v_x_1565_);
v___x_1569_ = lean_box(0);
v_isShared_1570_ = v_isSharedCheck_1601_;
goto v_resetjp_1568_;
}
v_resetjp_1568_:
{
lean_object* v___x_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; lean_object* v___x_1577_; 
v___x_1571_ = ((lean_object*)(l_Lean_instReprLevelMVarId_repr___redArg___closed__5));
v___x_1572_ = ((lean_object*)(l_Lean_Level_Canonical_instReprNode_repr___redArg___closed__3));
v___x_1573_ = lean_obj_once(&l_Lean_Level_Canonical_instReprNode_repr___redArg___closed__4, &l_Lean_Level_Canonical_instReprNode_repr___redArg___closed__4_once, _init_l_Lean_Level_Canonical_instReprNode_repr___redArg___closed__4);
v___x_1574_ = l_Nat_reprFast(v_const_1566_);
lean_dec(v_const_1566_);
v___x_1575_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1575_, 0, v___x_1574_);
if (v_isShared_1570_ == 0)
{
lean_ctor_set_tag(v___x_1569_, 4);
lean_ctor_set(v___x_1569_, 1, v___x_1575_);
lean_ctor_set(v___x_1569_, 0, v___x_1573_);
v___x_1577_ = v___x_1569_;
goto v_reusejp_1576_;
}
else
{
lean_object* v_reuseFailAlloc_1600_; 
v_reuseFailAlloc_1600_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1600_, 0, v___x_1573_);
lean_ctor_set(v_reuseFailAlloc_1600_, 1, v___x_1575_);
v___x_1577_ = v_reuseFailAlloc_1600_;
goto v_reusejp_1576_;
}
v_reusejp_1576_:
{
uint8_t v___x_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; lean_object* v___x_1581_; lean_object* v___x_1582_; lean_object* v___x_1583_; lean_object* v___x_1584_; lean_object* v___x_1585_; lean_object* v___x_1586_; lean_object* v___x_1587_; lean_object* v___x_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; lean_object* v___x_1593_; lean_object* v___x_1594_; lean_object* v___x_1595_; lean_object* v___x_1596_; lean_object* v___x_1597_; lean_object* v___x_1598_; lean_object* v___x_1599_; 
v___x_1578_ = 0;
v___x_1579_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1579_, 0, v___x_1577_);
lean_ctor_set_uint8(v___x_1579_, sizeof(void*)*1, v___x_1578_);
v___x_1580_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1580_, 0, v___x_1572_);
lean_ctor_set(v___x_1580_, 1, v___x_1579_);
v___x_1581_ = ((lean_object*)(l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__6));
v___x_1582_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1582_, 0, v___x_1580_);
lean_ctor_set(v___x_1582_, 1, v___x_1581_);
v___x_1583_ = lean_box(1);
v___x_1584_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1584_, 0, v___x_1582_);
lean_ctor_set(v___x_1584_, 1, v___x_1583_);
v___x_1585_ = ((lean_object*)(l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__1));
v___x_1586_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1586_, 0, v___x_1584_);
lean_ctor_set(v___x_1586_, 1, v___x_1585_);
v___x_1587_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1587_, 0, v___x_1586_);
lean_ctor_set(v___x_1587_, 1, v___x_1571_);
v___x_1588_ = lean_obj_once(&l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__4, &l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__4_once, _init_l_Lean_Level_Canonical_instReprVarNode_repr___redArg___closed__4);
v___x_1589_ = l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg(v_var_1567_);
v___x_1590_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1590_, 0, v___x_1588_);
lean_ctor_set(v___x_1590_, 1, v___x_1589_);
v___x_1591_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1591_, 0, v___x_1590_);
lean_ctor_set_uint8(v___x_1591_, sizeof(void*)*1, v___x_1578_);
v___x_1592_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1592_, 0, v___x_1587_);
lean_ctor_set(v___x_1592_, 1, v___x_1591_);
v___x_1593_ = lean_obj_once(&l_Lean_instReprLevelMVarId_repr___redArg___closed__10, &l_Lean_instReprLevelMVarId_repr___redArg___closed__10_once, _init_l_Lean_instReprLevelMVarId_repr___redArg___closed__10);
v___x_1594_ = ((lean_object*)(l_Lean_instReprLevelMVarId_repr___redArg___closed__11));
v___x_1595_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1595_, 0, v___x_1594_);
lean_ctor_set(v___x_1595_, 1, v___x_1592_);
v___x_1596_ = ((lean_object*)(l_Lean_instReprLevelMVarId_repr___redArg___closed__12));
v___x_1597_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1597_, 0, v___x_1595_);
lean_ctor_set(v___x_1597_, 1, v___x_1596_);
v___x_1598_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1598_, 0, v___x_1593_);
lean_ctor_set(v___x_1598_, 1, v___x_1597_);
v___x_1599_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1599_, 0, v___x_1598_);
lean_ctor_set_uint8(v___x_1599_, sizeof(void*)*1, v___x_1578_);
return v___x_1599_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instReprNode_repr(lean_object* v_x_1602_, lean_object* v_prec_1603_){
_start:
{
lean_object* v___x_1604_; 
v___x_1604_ = l_Lean_Level_Canonical_instReprNode_repr___redArg(v_x_1602_);
return v___x_1604_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instReprNode_repr___boxed(lean_object* v_x_1605_, lean_object* v_prec_1606_){
_start:
{
lean_object* v_res_1607_; 
v_res_1607_ = l_Lean_Level_Canonical_instReprNode_repr(v_x_1605_, v_prec_1606_);
lean_dec(v_prec_1606_);
return v_res_1607_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0(lean_object* v_a_1608_, lean_object* v_n_1609_){
_start:
{
lean_object* v___x_1610_; 
v___x_1610_ = l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___redArg(v_a_1608_);
return v___x_1610_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0___boxed(lean_object* v_a_1611_, lean_object* v_n_1612_){
_start:
{
lean_object* v_res_1613_; 
v_res_1613_ = l_List_repr___at___00Lean_Level_Canonical_instReprNode_repr_spec__0(v_a_1611_, v_n_1612_);
lean_dec(v_n_1612_);
return v_res_1613_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_instBEqNode___lam__0(lean_object* v___x_1621_, lean_object* v_n_u2081_1622_, lean_object* v_n_u2082_1623_){
_start:
{
lean_object* v_const_1624_; lean_object* v_var_1625_; lean_object* v_const_1626_; lean_object* v_var_1627_; uint8_t v___x_1628_; 
v_const_1624_ = lean_ctor_get(v_n_u2081_1622_, 0);
lean_inc(v_const_1624_);
v_var_1625_ = lean_ctor_get(v_n_u2081_1622_, 1);
lean_inc(v_var_1625_);
lean_dec_ref(v_n_u2081_1622_);
v_const_1626_ = lean_ctor_get(v_n_u2082_1623_, 0);
lean_inc(v_const_1626_);
v_var_1627_ = lean_ctor_get(v_n_u2082_1623_, 1);
lean_inc(v_var_1627_);
lean_dec_ref(v_n_u2082_1623_);
v___x_1628_ = lean_nat_dec_eq(v_const_1624_, v_const_1626_);
lean_dec(v_const_1626_);
lean_dec(v_const_1624_);
if (v___x_1628_ == 0)
{
lean_dec(v_var_1627_);
lean_dec(v_var_1625_);
lean_dec_ref(v___x_1621_);
return v___x_1628_;
}
else
{
uint8_t v___x_1629_; 
v___x_1629_ = l_List_beq___redArg(v___x_1621_, v_var_1625_, v_var_1627_);
return v___x_1629_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instBEqNode___lam__0___boxed(lean_object* v___x_1630_, lean_object* v_n_u2081_1631_, lean_object* v_n_u2082_1632_){
_start:
{
uint8_t v_res_1633_; lean_object* v_r_1634_; 
v_res_1633_ = l_Lean_Level_Canonical_instBEqNode___lam__0(v___x_1630_, v_n_u2081_1631_, v_n_u2082_1632_);
v_r_1634_ = lean_box(v_res_1633_);
return v_r_1634_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_instOrdNode___lam__0(lean_object* v_n_u2081_1638_, lean_object* v_n_u2082_1639_){
_start:
{
lean_object* v_const_1640_; lean_object* v_var_1641_; lean_object* v_const_1642_; lean_object* v_var_1643_; uint8_t v___x_1644_; 
v_const_1640_ = lean_ctor_get(v_n_u2081_1638_, 0);
lean_inc(v_const_1640_);
v_var_1641_ = lean_ctor_get(v_n_u2081_1638_, 1);
lean_inc(v_var_1641_);
lean_dec_ref(v_n_u2081_1638_);
v_const_1642_ = lean_ctor_get(v_n_u2082_1639_, 0);
lean_inc(v_const_1642_);
v_var_1643_ = lean_ctor_get(v_n_u2082_1639_, 1);
lean_inc(v_var_1643_);
lean_dec_ref(v_n_u2082_1639_);
v___x_1644_ = lean_nat_dec_lt(v_const_1640_, v_const_1642_);
if (v___x_1644_ == 0)
{
uint8_t v___x_1645_; 
v___x_1645_ = lean_nat_dec_eq(v_const_1640_, v_const_1642_);
lean_dec(v_const_1642_);
lean_dec(v_const_1640_);
if (v___x_1645_ == 0)
{
uint8_t v___x_1646_; 
lean_dec(v_var_1643_);
lean_dec(v_var_1641_);
v___x_1646_ = 2;
return v___x_1646_;
}
else
{
lean_object* v___x_1647_; uint8_t v___x_1648_; 
v___x_1647_ = ((lean_object*)(l_Lean_Level_Canonical_instOrdVarNode___closed__0));
v___x_1648_ = l_List_compareLex___redArg(v___x_1647_, v_var_1641_, v_var_1643_);
return v___x_1648_;
}
}
else
{
uint8_t v___x_1649_; 
lean_dec(v_var_1643_);
lean_dec(v_const_1642_);
lean_dec(v_var_1641_);
lean_dec(v_const_1640_);
v___x_1649_ = 0;
return v___x_1649_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instOrdNode___lam__0___boxed(lean_object* v_n_u2081_1650_, lean_object* v_n_u2082_1651_){
_start:
{
uint8_t v_res_1652_; lean_object* v_r_1653_; 
v_res_1652_ = l_Lean_Level_Canonical_instOrdNode___lam__0(v_n_u2081_1650_, v_n_u2082_1651_);
v_r_1653_ = lean_box(v_res_1652_);
return v_r_1653_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_Node_isEmpty(lean_object* v_n_1656_){
_start:
{
lean_object* v_const_1657_; lean_object* v_var_1658_; lean_object* v___x_1659_; uint8_t v___x_1660_; 
v_const_1657_ = lean_ctor_get(v_n_1656_, 0);
v_var_1658_ = lean_ctor_get(v_n_1656_, 1);
v___x_1659_ = lean_unsigned_to_nat(0u);
v___x_1660_ = lean_nat_dec_eq(v_const_1657_, v___x_1659_);
if (v___x_1660_ == 0)
{
return v___x_1660_;
}
else
{
uint8_t v___x_1661_; 
v___x_1661_ = l_List_isEmpty___redArg(v_var_1658_);
return v___x_1661_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_Node_isEmpty___boxed(lean_object* v_n_1662_){
_start:
{
uint8_t v_res_1663_; lean_object* v_r_1664_; 
v_res_1663_ = l_Lean_Level_Canonical_Node_isEmpty(v_n_1662_);
lean_dec_ref(v_n_1662_);
v_r_1664_ = lean_box(v_res_1663_);
return v_r_1664_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_subset___redArg(lean_object* v_cmp_1665_, lean_object* v_x_1666_, lean_object* v_x_1667_){
_start:
{
if (lean_obj_tag(v_x_1666_) == 0)
{
uint8_t v___x_1668_; 
lean_dec(v_x_1667_);
lean_dec_ref(v_cmp_1665_);
v___x_1668_ = 1;
return v___x_1668_;
}
else
{
if (lean_obj_tag(v_x_1667_) == 0)
{
uint8_t v___x_1669_; 
lean_dec_ref_known(v_x_1666_, 2);
lean_dec_ref(v_cmp_1665_);
v___x_1669_ = 0;
return v___x_1669_;
}
else
{
lean_object* v_head_1670_; lean_object* v_tail_1671_; lean_object* v_head_1672_; lean_object* v_tail_1673_; lean_object* v___x_1674_; uint8_t v___x_1675_; 
v_head_1670_ = lean_ctor_get(v_x_1666_, 0);
v_tail_1671_ = lean_ctor_get(v_x_1666_, 1);
v_head_1672_ = lean_ctor_get(v_x_1667_, 0);
lean_inc(v_head_1672_);
v_tail_1673_ = lean_ctor_get(v_x_1667_, 1);
lean_inc(v_tail_1673_);
lean_dec_ref_known(v_x_1667_, 2);
lean_inc_ref(v_cmp_1665_);
lean_inc(v_head_1670_);
v___x_1674_ = lean_apply_2(v_cmp_1665_, v_head_1670_, v_head_1672_);
v___x_1675_ = lean_unbox(v___x_1674_);
switch(v___x_1675_)
{
case 0:
{
uint8_t v___x_1676_; 
lean_dec(v_tail_1673_);
lean_dec_ref_known(v_x_1666_, 2);
lean_dec_ref(v_cmp_1665_);
v___x_1676_ = 0;
return v___x_1676_;
}
case 1:
{
lean_inc(v_tail_1671_);
lean_dec_ref_known(v_x_1666_, 2);
v_x_1666_ = v_tail_1671_;
v_x_1667_ = v_tail_1673_;
goto _start;
}
default: 
{
v_x_1667_ = v_tail_1673_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_subset___redArg___boxed(lean_object* v_cmp_1679_, lean_object* v_x_1680_, lean_object* v_x_1681_){
_start:
{
uint8_t v_res_1682_; lean_object* v_r_1683_; 
v_res_1682_ = l_Lean_Level_Canonical_subset___redArg(v_cmp_1679_, v_x_1680_, v_x_1681_);
v_r_1683_ = lean_box(v_res_1682_);
return v_r_1683_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_subset(lean_object* v_00_u03b1_1684_, lean_object* v_cmp_1685_, lean_object* v_x_1686_, lean_object* v_x_1687_){
_start:
{
uint8_t v___x_1688_; 
v___x_1688_ = l_Lean_Level_Canonical_subset___redArg(v_cmp_1685_, v_x_1686_, v_x_1687_);
return v___x_1688_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_subset___boxed(lean_object* v_00_u03b1_1689_, lean_object* v_cmp_1690_, lean_object* v_x_1691_, lean_object* v_x_1692_){
_start:
{
uint8_t v_res_1693_; lean_object* v_r_1694_; 
v_res_1693_ = l_Lean_Level_Canonical_subset(v_00_u03b1_1689_, v_cmp_1690_, v_x_1691_, v_x_1692_);
v_r_1694_ = lean_box(v_res_1693_);
return v_r_1694_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_orderedInsert___redArg(lean_object* v_cmp_1695_, lean_object* v_a_1696_, lean_object* v_x_1697_){
_start:
{
if (lean_obj_tag(v_x_1697_) == 0)
{
lean_object* v___x_1698_; lean_object* v___x_1699_; 
lean_dec_ref(v_cmp_1695_);
v___x_1698_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1698_, 0, v_a_1696_);
lean_ctor_set(v___x_1698_, 1, v_x_1697_);
v___x_1699_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1699_, 0, v___x_1698_);
return v___x_1699_;
}
else
{
lean_object* v_head_1700_; lean_object* v_tail_1701_; lean_object* v___x_1702_; uint8_t v___x_1703_; 
v_head_1700_ = lean_ctor_get(v_x_1697_, 0);
v_tail_1701_ = lean_ctor_get(v_x_1697_, 1);
lean_inc_ref(v_cmp_1695_);
lean_inc(v_head_1700_);
lean_inc(v_a_1696_);
v___x_1702_ = lean_apply_2(v_cmp_1695_, v_a_1696_, v_head_1700_);
v___x_1703_ = lean_unbox(v___x_1702_);
switch(v___x_1703_)
{
case 0:
{
lean_object* v___x_1704_; lean_object* v___x_1705_; 
lean_dec_ref(v_cmp_1695_);
v___x_1704_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1704_, 0, v_a_1696_);
lean_ctor_set(v___x_1704_, 1, v_x_1697_);
v___x_1705_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1705_, 0, v___x_1704_);
return v___x_1705_;
}
case 1:
{
lean_object* v___x_1706_; 
lean_dec_ref_known(v_x_1697_, 2);
lean_dec(v_a_1696_);
lean_dec_ref(v_cmp_1695_);
v___x_1706_ = lean_box(0);
return v___x_1706_;
}
default: 
{
lean_object* v___x_1708_; uint8_t v_isShared_1709_; uint8_t v_isSharedCheck_1722_; 
lean_inc(v_tail_1701_);
lean_inc(v_head_1700_);
v_isSharedCheck_1722_ = !lean_is_exclusive(v_x_1697_);
if (v_isSharedCheck_1722_ == 0)
{
lean_object* v_unused_1723_; lean_object* v_unused_1724_; 
v_unused_1723_ = lean_ctor_get(v_x_1697_, 1);
lean_dec(v_unused_1723_);
v_unused_1724_ = lean_ctor_get(v_x_1697_, 0);
lean_dec(v_unused_1724_);
v___x_1708_ = v_x_1697_;
v_isShared_1709_ = v_isSharedCheck_1722_;
goto v_resetjp_1707_;
}
else
{
lean_dec(v_x_1697_);
v___x_1708_ = lean_box(0);
v_isShared_1709_ = v_isSharedCheck_1722_;
goto v_resetjp_1707_;
}
v_resetjp_1707_:
{
lean_object* v___x_1710_; 
v___x_1710_ = l_Lean_Level_Canonical_orderedInsert___redArg(v_cmp_1695_, v_a_1696_, v_tail_1701_);
if (lean_obj_tag(v___x_1710_) == 0)
{
lean_del_object(v___x_1708_);
lean_dec(v_head_1700_);
return v___x_1710_;
}
else
{
lean_object* v_val_1711_; lean_object* v___x_1713_; uint8_t v_isShared_1714_; uint8_t v_isSharedCheck_1721_; 
v_val_1711_ = lean_ctor_get(v___x_1710_, 0);
v_isSharedCheck_1721_ = !lean_is_exclusive(v___x_1710_);
if (v_isSharedCheck_1721_ == 0)
{
v___x_1713_ = v___x_1710_;
v_isShared_1714_ = v_isSharedCheck_1721_;
goto v_resetjp_1712_;
}
else
{
lean_inc(v_val_1711_);
lean_dec(v___x_1710_);
v___x_1713_ = lean_box(0);
v_isShared_1714_ = v_isSharedCheck_1721_;
goto v_resetjp_1712_;
}
v_resetjp_1712_:
{
lean_object* v___x_1716_; 
if (v_isShared_1709_ == 0)
{
lean_ctor_set(v___x_1708_, 1, v_val_1711_);
v___x_1716_ = v___x_1708_;
goto v_reusejp_1715_;
}
else
{
lean_object* v_reuseFailAlloc_1720_; 
v_reuseFailAlloc_1720_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1720_, 0, v_head_1700_);
lean_ctor_set(v_reuseFailAlloc_1720_, 1, v_val_1711_);
v___x_1716_ = v_reuseFailAlloc_1720_;
goto v_reusejp_1715_;
}
v_reusejp_1715_:
{
lean_object* v___x_1718_; 
if (v_isShared_1714_ == 0)
{
lean_ctor_set(v___x_1713_, 0, v___x_1716_);
v___x_1718_ = v___x_1713_;
goto v_reusejp_1717_;
}
else
{
lean_object* v_reuseFailAlloc_1719_; 
v_reuseFailAlloc_1719_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1719_, 0, v___x_1716_);
v___x_1718_ = v_reuseFailAlloc_1719_;
goto v_reusejp_1717_;
}
v_reusejp_1717_:
{
return v___x_1718_;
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
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_orderedInsert(lean_object* v_00_u03b1_1725_, lean_object* v_cmp_1726_, lean_object* v_a_1727_, lean_object* v_x_1728_){
_start:
{
lean_object* v___x_1729_; 
v___x_1729_ = l_Lean_Level_Canonical_orderedInsert___redArg(v_cmp_1726_, v_a_1727_, v_x_1728_);
return v___x_1729_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instBEqNormLevel___lam__0(lean_object* v___x_1730_, lean_object* v_l_u2081_1731_, lean_object* v___x_1732_, lean_object* v___x_1733_, lean_object* v___x_1734_, lean_object* v_a_1735_, lean_object* v_b_1736_, lean_object* v_acc_1737_){
_start:
{
lean_object* v___x_1738_; lean_object* v___x_1739_; uint8_t v___x_1740_; 
v___x_1738_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(v___x_1730_, v_l_u2081_1731_, v_a_1735_);
v___x_1739_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1739_, 0, v_b_1736_);
v___x_1740_ = l_instBEqOption_beq___redArg(v___x_1732_, v___x_1738_, v___x_1739_);
if (v___x_1740_ == 0)
{
lean_object* v___x_1741_; lean_object* v___x_1742_; lean_object* v___x_1743_; lean_object* v___x_1744_; 
lean_dec_ref(v___x_1734_);
v___x_1741_ = lean_box(v___x_1740_);
v___x_1742_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1742_, 0, v___x_1741_);
v___x_1743_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1743_, 0, v___x_1742_);
lean_ctor_set(v___x_1743_, 1, v___x_1733_);
v___x_1744_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1744_, 0, v___x_1743_);
return v___x_1744_;
}
else
{
lean_object* v___x_1745_; 
v___x_1745_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1745_, 0, v___x_1734_);
return v___x_1745_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instBEqNormLevel___lam__0___boxed(lean_object* v___x_1746_, lean_object* v_l_u2081_1747_, lean_object* v___x_1748_, lean_object* v___x_1749_, lean_object* v___x_1750_, lean_object* v_a_1751_, lean_object* v_b_1752_, lean_object* v_acc_1753_){
_start:
{
lean_object* v_res_1754_; 
v_res_1754_ = l_Lean_Level_Canonical_instBEqNormLevel___lam__0(v___x_1746_, v_l_u2081_1747_, v___x_1748_, v___x_1749_, v___x_1750_, v_a_1751_, v_b_1752_, v_acc_1753_);
lean_dec_ref(v_acc_1753_);
return v_res_1754_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instBEqNormLevel___lam__1(lean_object* v___x_1755_, lean_object* v_l_u2082_1756_, lean_object* v___x_1757_, lean_object* v___x_1758_, lean_object* v___x_1759_, lean_object* v_a_1760_, lean_object* v_b_1761_, lean_object* v_acc_1762_){
_start:
{
lean_object* v___x_1763_; lean_object* v___x_1764_; uint8_t v___x_1765_; 
v___x_1763_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(v___x_1755_, v_l_u2082_1756_, v_a_1760_);
v___x_1764_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1764_, 0, v_b_1761_);
v___x_1765_ = l_instBEqOption_beq___redArg(v___x_1757_, v___x_1763_, v___x_1764_);
if (v___x_1765_ == 0)
{
lean_object* v___x_1766_; lean_object* v___x_1767_; lean_object* v___x_1768_; lean_object* v___x_1769_; 
lean_dec_ref(v___x_1759_);
v___x_1766_ = lean_box(v___x_1765_);
v___x_1767_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1767_, 0, v___x_1766_);
v___x_1768_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1768_, 0, v___x_1767_);
lean_ctor_set(v___x_1768_, 1, v___x_1758_);
v___x_1769_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1769_, 0, v___x_1768_);
return v___x_1769_;
}
else
{
lean_object* v___x_1770_; 
v___x_1770_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1770_, 0, v___x_1759_);
return v___x_1770_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instBEqNormLevel___lam__1___boxed(lean_object* v___x_1771_, lean_object* v_l_u2082_1772_, lean_object* v___x_1773_, lean_object* v___x_1774_, lean_object* v___x_1775_, lean_object* v_a_1776_, lean_object* v_b_1777_, lean_object* v_acc_1778_){
_start:
{
lean_object* v_res_1779_; 
v_res_1779_ = l_Lean_Level_Canonical_instBEqNormLevel___lam__1(v___x_1771_, v_l_u2082_1772_, v___x_1773_, v___x_1774_, v___x_1775_, v_a_1776_, v_b_1777_, v_acc_1778_);
lean_dec_ref(v_acc_1778_);
return v_res_1779_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_instBEqNormLevel___lam__2(lean_object* v___x_1804_, lean_object* v_l_u2081_1805_, lean_object* v_l_u2082_1806_){
_start:
{
lean_object* v___y_1808_; lean_object* v___y_1822_; lean_object* v___x_1827_; lean_object* v___x_1828_; lean_object* v___x_1829_; lean_object* v___x_1830_; lean_object* v___f_1831_; lean_object* v___x_1832_; lean_object* v_a_1833_; 
v___x_1827_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__0));
v___x_1828_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__10));
v___x_1829_ = lean_box(0);
v___x_1830_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__11));
lean_inc_ref(v___x_1804_);
lean_inc(v_l_u2082_1806_);
v___f_1831_ = lean_alloc_closure((void*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__1___boxed), 8, 5);
lean_closure_set(v___f_1831_, 0, v___x_1827_);
lean_closure_set(v___f_1831_, 1, v_l_u2082_1806_);
lean_closure_set(v___f_1831_, 2, v___x_1804_);
lean_closure_set(v___f_1831_, 3, v___x_1829_);
lean_closure_set(v___f_1831_, 4, v___x_1830_);
lean_inc(v_l_u2081_1805_);
v___x_1832_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v___x_1828_, v___f_1831_, v___x_1830_, v_l_u2081_1805_);
v_a_1833_ = lean_ctor_get(v___x_1832_, 0);
lean_inc(v_a_1833_);
lean_dec(v___x_1832_);
v___y_1822_ = v_a_1833_;
goto v___jp_1821_;
v___jp_1807_:
{
lean_object* v_fst_1809_; 
v_fst_1809_ = lean_ctor_get(v___y_1808_, 0);
lean_inc(v_fst_1809_);
lean_dec_ref(v___y_1808_);
if (lean_obj_tag(v_fst_1809_) == 0)
{
uint8_t v___x_1810_; 
v___x_1810_ = 1;
return v___x_1810_;
}
else
{
lean_object* v_val_1811_; uint8_t v___x_1812_; 
v_val_1811_ = lean_ctor_get(v_fst_1809_, 0);
lean_inc(v_val_1811_);
lean_dec_ref_known(v_fst_1809_, 1);
v___x_1812_ = lean_unbox(v_val_1811_);
lean_dec(v_val_1811_);
return v___x_1812_;
}
}
v___jp_1813_:
{
lean_object* v___x_1814_; lean_object* v___x_1815_; lean_object* v___x_1816_; lean_object* v___x_1817_; lean_object* v___f_1818_; lean_object* v___x_1819_; lean_object* v_a_1820_; 
v___x_1814_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__0));
v___x_1815_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__10));
v___x_1816_ = lean_box(0);
v___x_1817_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__11));
v___f_1818_ = lean_alloc_closure((void*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__0___boxed), 8, 5);
lean_closure_set(v___f_1818_, 0, v___x_1814_);
lean_closure_set(v___f_1818_, 1, v_l_u2081_1805_);
lean_closure_set(v___f_1818_, 2, v___x_1804_);
lean_closure_set(v___f_1818_, 3, v___x_1816_);
lean_closure_set(v___f_1818_, 4, v___x_1817_);
v___x_1819_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v___x_1815_, v___f_1818_, v___x_1817_, v_l_u2082_1806_);
v_a_1820_ = lean_ctor_get(v___x_1819_, 0);
lean_inc(v_a_1820_);
lean_dec(v___x_1819_);
v___y_1808_ = v_a_1820_;
goto v___jp_1807_;
}
v___jp_1821_:
{
lean_object* v_fst_1823_; 
v_fst_1823_ = lean_ctor_get(v___y_1822_, 0);
lean_inc(v_fst_1823_);
lean_dec_ref(v___y_1822_);
if (lean_obj_tag(v_fst_1823_) == 0)
{
goto v___jp_1813_;
}
else
{
lean_object* v_val_1824_; uint8_t v___x_1825_; 
v_val_1824_ = lean_ctor_get(v_fst_1823_, 0);
lean_inc(v_val_1824_);
lean_dec_ref_known(v_fst_1823_, 1);
v___x_1825_ = lean_unbox(v_val_1824_);
if (v___x_1825_ == 0)
{
uint8_t v___x_1826_; 
lean_dec(v_l_u2082_1806_);
lean_dec(v_l_u2081_1805_);
lean_dec_ref(v___x_1804_);
v___x_1826_ = lean_unbox(v_val_1824_);
lean_dec(v_val_1824_);
return v___x_1826_;
}
else
{
lean_dec(v_val_1824_);
goto v___jp_1813_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_instBEqNormLevel___lam__2___boxed(lean_object* v___x_1834_, lean_object* v_l_u2081_1835_, lean_object* v_l_u2082_1836_){
_start:
{
uint8_t v_res_1837_; lean_object* v_r_1838_; 
v_res_1837_ = l_Lean_Level_Canonical_instBEqNormLevel___lam__2(v___x_1834_, v_l_u2081_1835_, v_l_u2082_1836_);
v_r_1838_ = lean_box(v_res_1837_);
return v_r_1838_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_VarNode_addVar(lean_object* v_v_1842_, lean_object* v_k_1843_, lean_object* v_x_1844_){
_start:
{
if (lean_obj_tag(v_x_1844_) == 0)
{
lean_object* v___x_1845_; lean_object* v___x_1846_; 
v___x_1845_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1845_, 0, v_v_1842_);
lean_ctor_set(v___x_1845_, 1, v_k_1843_);
v___x_1846_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1846_, 0, v___x_1845_);
lean_ctor_set(v___x_1846_, 1, v_x_1844_);
return v___x_1846_;
}
else
{
lean_object* v_head_1847_; lean_object* v_tail_1848_; lean_object* v___y_1850_; lean_object* v_var_1853_; lean_object* v_offset_1854_; uint8_t v___x_1855_; 
v_head_1847_ = lean_ctor_get(v_x_1844_, 0);
lean_inc(v_head_1847_);
v_tail_1848_ = lean_ctor_get(v_x_1844_, 1);
v_var_1853_ = lean_ctor_get(v_head_1847_, 0);
v_offset_1854_ = lean_ctor_get(v_head_1847_, 1);
v___x_1855_ = l_Lean_Name_cmp(v_v_1842_, v_var_1853_);
switch(v___x_1855_)
{
case 0:
{
lean_object* v___x_1857_; uint8_t v_isShared_1858_; uint8_t v_isSharedCheck_1863_; 
v_isSharedCheck_1863_ = !lean_is_exclusive(v_head_1847_);
if (v_isSharedCheck_1863_ == 0)
{
lean_object* v_unused_1864_; lean_object* v_unused_1865_; 
v_unused_1864_ = lean_ctor_get(v_head_1847_, 1);
lean_dec(v_unused_1864_);
v_unused_1865_ = lean_ctor_get(v_head_1847_, 0);
lean_dec(v_unused_1865_);
v___x_1857_ = v_head_1847_;
v_isShared_1858_ = v_isSharedCheck_1863_;
goto v_resetjp_1856_;
}
else
{
lean_dec(v_head_1847_);
v___x_1857_ = lean_box(0);
v_isShared_1858_ = v_isSharedCheck_1863_;
goto v_resetjp_1856_;
}
v_resetjp_1856_:
{
lean_object* v___x_1860_; 
if (v_isShared_1858_ == 0)
{
lean_ctor_set(v___x_1857_, 1, v_k_1843_);
lean_ctor_set(v___x_1857_, 0, v_v_1842_);
v___x_1860_ = v___x_1857_;
goto v_reusejp_1859_;
}
else
{
lean_object* v_reuseFailAlloc_1862_; 
v_reuseFailAlloc_1862_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1862_, 0, v_v_1842_);
lean_ctor_set(v_reuseFailAlloc_1862_, 1, v_k_1843_);
v___x_1860_ = v_reuseFailAlloc_1862_;
goto v_reusejp_1859_;
}
v_reusejp_1859_:
{
lean_object* v___x_1861_; 
v___x_1861_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1861_, 0, v___x_1860_);
lean_ctor_set(v___x_1861_, 1, v_x_1844_);
return v___x_1861_;
}
}
}
case 1:
{
uint8_t v___x_1866_; 
lean_inc(v_offset_1854_);
lean_inc(v_tail_1848_);
lean_dec_ref_known(v_x_1844_, 2);
lean_dec(v_head_1847_);
v___x_1866_ = lean_nat_dec_le(v_offset_1854_, v_k_1843_);
if (v___x_1866_ == 0)
{
lean_dec(v_k_1843_);
v___y_1850_ = v_offset_1854_;
goto v___jp_1849_;
}
else
{
lean_dec(v_offset_1854_);
v___y_1850_ = v_k_1843_;
goto v___jp_1849_;
}
}
default: 
{
lean_object* v___x_1868_; uint8_t v_isShared_1869_; uint8_t v_isSharedCheck_1874_; 
lean_inc(v_tail_1848_);
v_isSharedCheck_1874_ = !lean_is_exclusive(v_x_1844_);
if (v_isSharedCheck_1874_ == 0)
{
lean_object* v_unused_1875_; lean_object* v_unused_1876_; 
v_unused_1875_ = lean_ctor_get(v_x_1844_, 1);
lean_dec(v_unused_1875_);
v_unused_1876_ = lean_ctor_get(v_x_1844_, 0);
lean_dec(v_unused_1876_);
v___x_1868_ = v_x_1844_;
v_isShared_1869_ = v_isSharedCheck_1874_;
goto v_resetjp_1867_;
}
else
{
lean_dec(v_x_1844_);
v___x_1868_ = lean_box(0);
v_isShared_1869_ = v_isSharedCheck_1874_;
goto v_resetjp_1867_;
}
v_resetjp_1867_:
{
lean_object* v___x_1870_; lean_object* v___x_1872_; 
v___x_1870_ = l_Lean_Level_Canonical_VarNode_addVar(v_v_1842_, v_k_1843_, v_tail_1848_);
if (v_isShared_1869_ == 0)
{
lean_ctor_set(v___x_1868_, 1, v___x_1870_);
v___x_1872_ = v___x_1868_;
goto v_reusejp_1871_;
}
else
{
lean_object* v_reuseFailAlloc_1873_; 
v_reuseFailAlloc_1873_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1873_, 0, v_head_1847_);
lean_ctor_set(v_reuseFailAlloc_1873_, 1, v___x_1870_);
v___x_1872_ = v_reuseFailAlloc_1873_;
goto v_reusejp_1871_;
}
v_reusejp_1871_:
{
return v___x_1872_;
}
}
}
}
v___jp_1849_:
{
lean_object* v___x_1851_; lean_object* v___x_1852_; 
v___x_1851_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1851_, 0, v_v_1842_);
lean_ctor_set(v___x_1851_, 1, v___y_1850_);
v___x_1852_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1852_, 0, v___x_1851_);
lean_ctor_set(v___x_1852_, 1, v_tail_1848_);
return v___x_1852_;
}
}
}
}
LEAN_EXPORT uint8_t l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0(lean_object* v_x_1877_, lean_object* v_x_1878_){
_start:
{
if (lean_obj_tag(v_x_1877_) == 0)
{
if (lean_obj_tag(v_x_1878_) == 0)
{
uint8_t v___x_1879_; 
v___x_1879_ = 1;
return v___x_1879_;
}
else
{
uint8_t v___x_1880_; 
v___x_1880_ = 0;
return v___x_1880_;
}
}
else
{
if (lean_obj_tag(v_x_1878_) == 0)
{
uint8_t v___x_1881_; 
v___x_1881_ = 2;
return v___x_1881_;
}
else
{
lean_object* v_head_1882_; lean_object* v_tail_1883_; lean_object* v_head_1884_; lean_object* v_tail_1885_; uint8_t v___x_1886_; 
v_head_1882_ = lean_ctor_get(v_x_1877_, 0);
v_tail_1883_ = lean_ctor_get(v_x_1877_, 1);
v_head_1884_ = lean_ctor_get(v_x_1878_, 0);
v_tail_1885_ = lean_ctor_get(v_x_1878_, 1);
v___x_1886_ = l_Lean_Name_cmp(v_head_1882_, v_head_1884_);
if (v___x_1886_ == 1)
{
v_x_1877_ = v_tail_1883_;
v_x_1878_ = v_tail_1885_;
goto _start;
}
else
{
return v___x_1886_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0___boxed(lean_object* v_x_1888_, lean_object* v_x_1889_){
_start:
{
uint8_t v_res_1890_; lean_object* v_r_1891_; 
v_res_1890_ = l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0(v_x_1888_, v_x_1889_);
lean_dec(v_x_1889_);
lean_dec(v_x_1888_);
v_r_1891_ = lean_box(v_res_1890_);
return v_r_1891_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Lean_Level_Canonical_NormLevel_addVar_spec__1(lean_object* v_v_1892_, lean_object* v_k_1893_, lean_object* v_k_1894_, lean_object* v_t_1895_){
_start:
{
if (lean_obj_tag(v_t_1895_) == 0)
{
lean_object* v_size_1896_; lean_object* v_k_1897_; lean_object* v_v_1898_; lean_object* v_l_1899_; lean_object* v_r_1900_; lean_object* v___x_1902_; uint8_t v_isShared_1903_; uint8_t v_isSharedCheck_1926_; 
v_size_1896_ = lean_ctor_get(v_t_1895_, 0);
v_k_1897_ = lean_ctor_get(v_t_1895_, 1);
v_v_1898_ = lean_ctor_get(v_t_1895_, 2);
v_l_1899_ = lean_ctor_get(v_t_1895_, 3);
v_r_1900_ = lean_ctor_get(v_t_1895_, 4);
v_isSharedCheck_1926_ = !lean_is_exclusive(v_t_1895_);
if (v_isSharedCheck_1926_ == 0)
{
v___x_1902_ = v_t_1895_;
v_isShared_1903_ = v_isSharedCheck_1926_;
goto v_resetjp_1901_;
}
else
{
lean_inc(v_r_1900_);
lean_inc(v_l_1899_);
lean_inc(v_v_1898_);
lean_inc(v_k_1897_);
lean_inc(v_size_1896_);
lean_dec(v_t_1895_);
v___x_1902_ = lean_box(0);
v_isShared_1903_ = v_isSharedCheck_1926_;
goto v_resetjp_1901_;
}
v_resetjp_1901_:
{
uint8_t v___x_1904_; 
v___x_1904_ = l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0(v_k_1894_, v_k_1897_);
switch(v___x_1904_)
{
case 0:
{
lean_object* v___x_1905_; lean_object* v___x_1907_; 
v___x_1905_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Lean_Level_Canonical_NormLevel_addVar_spec__1(v_v_1892_, v_k_1893_, v_k_1894_, v_l_1899_);
if (v_isShared_1903_ == 0)
{
lean_ctor_set(v___x_1902_, 3, v___x_1905_);
v___x_1907_ = v___x_1902_;
goto v_reusejp_1906_;
}
else
{
lean_object* v_reuseFailAlloc_1908_; 
v_reuseFailAlloc_1908_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1908_, 0, v_size_1896_);
lean_ctor_set(v_reuseFailAlloc_1908_, 1, v_k_1897_);
lean_ctor_set(v_reuseFailAlloc_1908_, 2, v_v_1898_);
lean_ctor_set(v_reuseFailAlloc_1908_, 3, v___x_1905_);
lean_ctor_set(v_reuseFailAlloc_1908_, 4, v_r_1900_);
v___x_1907_ = v_reuseFailAlloc_1908_;
goto v_reusejp_1906_;
}
v_reusejp_1906_:
{
return v___x_1907_;
}
}
case 1:
{
lean_object* v_const_1909_; lean_object* v_var_1910_; lean_object* v___x_1912_; uint8_t v_isShared_1913_; uint8_t v_isSharedCheck_1921_; 
lean_dec(v_k_1897_);
v_const_1909_ = lean_ctor_get(v_v_1898_, 0);
v_var_1910_ = lean_ctor_get(v_v_1898_, 1);
v_isSharedCheck_1921_ = !lean_is_exclusive(v_v_1898_);
if (v_isSharedCheck_1921_ == 0)
{
v___x_1912_ = v_v_1898_;
v_isShared_1913_ = v_isSharedCheck_1921_;
goto v_resetjp_1911_;
}
else
{
lean_inc(v_var_1910_);
lean_inc(v_const_1909_);
lean_dec(v_v_1898_);
v___x_1912_ = lean_box(0);
v_isShared_1913_ = v_isSharedCheck_1921_;
goto v_resetjp_1911_;
}
v_resetjp_1911_:
{
lean_object* v___x_1914_; lean_object* v___x_1916_; 
v___x_1914_ = l_Lean_Level_Canonical_VarNode_addVar(v_v_1892_, v_k_1893_, v_var_1910_);
if (v_isShared_1913_ == 0)
{
lean_ctor_set(v___x_1912_, 1, v___x_1914_);
v___x_1916_ = v___x_1912_;
goto v_reusejp_1915_;
}
else
{
lean_object* v_reuseFailAlloc_1920_; 
v_reuseFailAlloc_1920_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1920_, 0, v_const_1909_);
lean_ctor_set(v_reuseFailAlloc_1920_, 1, v___x_1914_);
v___x_1916_ = v_reuseFailAlloc_1920_;
goto v_reusejp_1915_;
}
v_reusejp_1915_:
{
lean_object* v___x_1918_; 
if (v_isShared_1903_ == 0)
{
lean_ctor_set(v___x_1902_, 2, v___x_1916_);
lean_ctor_set(v___x_1902_, 1, v_k_1894_);
v___x_1918_ = v___x_1902_;
goto v_reusejp_1917_;
}
else
{
lean_object* v_reuseFailAlloc_1919_; 
v_reuseFailAlloc_1919_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1919_, 0, v_size_1896_);
lean_ctor_set(v_reuseFailAlloc_1919_, 1, v_k_1894_);
lean_ctor_set(v_reuseFailAlloc_1919_, 2, v___x_1916_);
lean_ctor_set(v_reuseFailAlloc_1919_, 3, v_l_1899_);
lean_ctor_set(v_reuseFailAlloc_1919_, 4, v_r_1900_);
v___x_1918_ = v_reuseFailAlloc_1919_;
goto v_reusejp_1917_;
}
v_reusejp_1917_:
{
return v___x_1918_;
}
}
}
}
default: 
{
lean_object* v___x_1922_; lean_object* v___x_1924_; 
v___x_1922_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Lean_Level_Canonical_NormLevel_addVar_spec__1(v_v_1892_, v_k_1893_, v_k_1894_, v_r_1900_);
if (v_isShared_1903_ == 0)
{
lean_ctor_set(v___x_1902_, 4, v___x_1922_);
v___x_1924_ = v___x_1902_;
goto v_reusejp_1923_;
}
else
{
lean_object* v_reuseFailAlloc_1925_; 
v_reuseFailAlloc_1925_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1925_, 0, v_size_1896_);
lean_ctor_set(v_reuseFailAlloc_1925_, 1, v_k_1897_);
lean_ctor_set(v_reuseFailAlloc_1925_, 2, v_v_1898_);
lean_ctor_set(v_reuseFailAlloc_1925_, 3, v_l_1899_);
lean_ctor_set(v_reuseFailAlloc_1925_, 4, v___x_1922_);
v___x_1924_ = v_reuseFailAlloc_1925_;
goto v_reusejp_1923_;
}
v_reusejp_1923_:
{
return v___x_1924_;
}
}
}
}
}
else
{
lean_dec(v_k_1894_);
lean_dec(v_k_1893_);
lean_dec(v_v_1892_);
return v_t_1895_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_NormLevel_addVar(lean_object* v_v_1927_, lean_object* v_k_1928_, lean_object* v_path_x27_1929_, lean_object* v_s_1930_){
_start:
{
lean_object* v___x_1931_; 
v___x_1931_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Lean_Level_Canonical_NormLevel_addVar_spec__1(v_v_1927_, v_k_1928_, v_path_x27_1929_, v_s_1930_);
return v___x_1931_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg___lam__0(lean_object* v_v_1932_, lean_object* v_k_1933_, lean_object* v_x_1934_){
_start:
{
if (lean_obj_tag(v_x_1934_) == 0)
{
lean_object* v___x_1935_; lean_object* v___x_1936_; lean_object* v___x_1937_; lean_object* v___x_1938_; lean_object* v___x_1939_; lean_object* v___x_1940_; 
v___x_1935_ = lean_unsigned_to_nat(0u);
v___x_1936_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1936_, 0, v_v_1932_);
lean_ctor_set(v___x_1936_, 1, v_k_1933_);
v___x_1937_ = lean_box(0);
v___x_1938_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1938_, 0, v___x_1936_);
lean_ctor_set(v___x_1938_, 1, v___x_1937_);
v___x_1939_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1939_, 0, v___x_1935_);
lean_ctor_set(v___x_1939_, 1, v___x_1938_);
v___x_1940_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1940_, 0, v___x_1939_);
return v___x_1940_;
}
else
{
lean_object* v_val_1941_; lean_object* v___x_1943_; uint8_t v_isShared_1944_; uint8_t v_isSharedCheck_1958_; 
v_val_1941_ = lean_ctor_get(v_x_1934_, 0);
v_isSharedCheck_1958_ = !lean_is_exclusive(v_x_1934_);
if (v_isSharedCheck_1958_ == 0)
{
v___x_1943_ = v_x_1934_;
v_isShared_1944_ = v_isSharedCheck_1958_;
goto v_resetjp_1942_;
}
else
{
lean_inc(v_val_1941_);
lean_dec(v_x_1934_);
v___x_1943_ = lean_box(0);
v_isShared_1944_ = v_isSharedCheck_1958_;
goto v_resetjp_1942_;
}
v_resetjp_1942_:
{
lean_object* v_const_1945_; lean_object* v_var_1946_; lean_object* v___x_1948_; uint8_t v_isShared_1949_; uint8_t v_isSharedCheck_1957_; 
v_const_1945_ = lean_ctor_get(v_val_1941_, 0);
v_var_1946_ = lean_ctor_get(v_val_1941_, 1);
v_isSharedCheck_1957_ = !lean_is_exclusive(v_val_1941_);
if (v_isSharedCheck_1957_ == 0)
{
v___x_1948_ = v_val_1941_;
v_isShared_1949_ = v_isSharedCheck_1957_;
goto v_resetjp_1947_;
}
else
{
lean_inc(v_var_1946_);
lean_inc(v_const_1945_);
lean_dec(v_val_1941_);
v___x_1948_ = lean_box(0);
v_isShared_1949_ = v_isSharedCheck_1957_;
goto v_resetjp_1947_;
}
v_resetjp_1947_:
{
lean_object* v___x_1950_; lean_object* v___x_1952_; 
v___x_1950_ = l_Lean_Level_Canonical_VarNode_addVar(v_v_1932_, v_k_1933_, v_var_1946_);
if (v_isShared_1949_ == 0)
{
lean_ctor_set(v___x_1948_, 1, v___x_1950_);
v___x_1952_ = v___x_1948_;
goto v_reusejp_1951_;
}
else
{
lean_object* v_reuseFailAlloc_1956_; 
v_reuseFailAlloc_1956_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1956_, 0, v_const_1945_);
lean_ctor_set(v_reuseFailAlloc_1956_, 1, v___x_1950_);
v___x_1952_ = v_reuseFailAlloc_1956_;
goto v_reusejp_1951_;
}
v_reusejp_1951_:
{
lean_object* v___x_1954_; 
if (v_isShared_1944_ == 0)
{
lean_ctor_set(v___x_1943_, 0, v___x_1952_);
v___x_1954_ = v___x_1943_;
goto v_reusejp_1953_;
}
else
{
lean_object* v_reuseFailAlloc_1955_; 
v_reuseFailAlloc_1955_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1955_, 0, v___x_1952_);
v___x_1954_ = v_reuseFailAlloc_1955_;
goto v_reusejp_1953_;
}
v_reusejp_1953_:
{
return v___x_1954_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg(lean_object* v_v_1959_, lean_object* v_k_1960_, lean_object* v_k_1961_, lean_object* v_t_1962_){
_start:
{
if (lean_obj_tag(v_t_1962_) == 0)
{
lean_object* v_size_1963_; lean_object* v_k_1964_; lean_object* v_v_1965_; lean_object* v_l_1966_; lean_object* v_r_1967_; lean_object* v___x_1969_; uint8_t v_isShared_1970_; uint8_t v_isSharedCheck_1982_; 
v_size_1963_ = lean_ctor_get(v_t_1962_, 0);
v_k_1964_ = lean_ctor_get(v_t_1962_, 1);
v_v_1965_ = lean_ctor_get(v_t_1962_, 2);
v_l_1966_ = lean_ctor_get(v_t_1962_, 3);
v_r_1967_ = lean_ctor_get(v_t_1962_, 4);
v_isSharedCheck_1982_ = !lean_is_exclusive(v_t_1962_);
if (v_isSharedCheck_1982_ == 0)
{
v___x_1969_ = v_t_1962_;
v_isShared_1970_ = v_isSharedCheck_1982_;
goto v_resetjp_1968_;
}
else
{
lean_inc(v_r_1967_);
lean_inc(v_l_1966_);
lean_inc(v_v_1965_);
lean_inc(v_k_1964_);
lean_inc(v_size_1963_);
lean_dec(v_t_1962_);
v___x_1969_ = lean_box(0);
v_isShared_1970_ = v_isSharedCheck_1982_;
goto v_resetjp_1968_;
}
v_resetjp_1968_:
{
uint8_t v___x_1971_; 
v___x_1971_ = l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0(v_k_1961_, v_k_1964_);
switch(v___x_1971_)
{
case 0:
{
lean_object* v_impl_1972_; lean_object* v___x_1973_; 
lean_del_object(v___x_1969_);
lean_dec(v_size_1963_);
v_impl_1972_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg(v_v_1959_, v_k_1960_, v_k_1961_, v_l_1966_);
v___x_1973_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_1964_, v_v_1965_, v_impl_1972_, v_r_1967_);
return v___x_1973_;
}
case 1:
{
lean_object* v___x_1974_; lean_object* v___x_1975_; lean_object* v_val_1976_; lean_object* v___x_1978_; 
lean_dec(v_k_1964_);
v___x_1974_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1974_, 0, v_v_1965_);
v___x_1975_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg___lam__0(v_v_1959_, v_k_1960_, v___x_1974_);
v_val_1976_ = lean_ctor_get(v___x_1975_, 0);
lean_inc(v_val_1976_);
lean_dec(v___x_1975_);
if (v_isShared_1970_ == 0)
{
lean_ctor_set(v___x_1969_, 2, v_val_1976_);
lean_ctor_set(v___x_1969_, 1, v_k_1961_);
v___x_1978_ = v___x_1969_;
goto v_reusejp_1977_;
}
else
{
lean_object* v_reuseFailAlloc_1979_; 
v_reuseFailAlloc_1979_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1979_, 0, v_size_1963_);
lean_ctor_set(v_reuseFailAlloc_1979_, 1, v_k_1961_);
lean_ctor_set(v_reuseFailAlloc_1979_, 2, v_val_1976_);
lean_ctor_set(v_reuseFailAlloc_1979_, 3, v_l_1966_);
lean_ctor_set(v_reuseFailAlloc_1979_, 4, v_r_1967_);
v___x_1978_ = v_reuseFailAlloc_1979_;
goto v_reusejp_1977_;
}
v_reusejp_1977_:
{
return v___x_1978_;
}
}
default: 
{
lean_object* v_impl_1980_; lean_object* v___x_1981_; 
lean_del_object(v___x_1969_);
lean_dec(v_size_1963_);
v_impl_1980_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg(v_v_1959_, v_k_1960_, v_k_1961_, v_r_1967_);
v___x_1981_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_1964_, v_v_1965_, v_l_1966_, v_impl_1980_);
return v___x_1981_;
}
}
}
}
else
{
lean_object* v___x_1983_; lean_object* v___x_1984_; lean_object* v_val_1985_; lean_object* v___x_1986_; lean_object* v___x_1987_; 
v___x_1983_ = lean_box(0);
v___x_1984_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg___lam__0(v_v_1959_, v_k_1960_, v___x_1983_);
v_val_1985_ = lean_ctor_get(v___x_1984_, 0);
lean_inc(v_val_1985_);
lean_dec(v___x_1984_);
v___x_1986_ = lean_unsigned_to_nat(1u);
v___x_1987_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1987_, 0, v___x_1986_);
lean_ctor_set(v___x_1987_, 1, v_k_1961_);
lean_ctor_set(v___x_1987_, 2, v_val_1985_);
lean_ctor_set(v___x_1987_, 3, v_t_1962_);
lean_ctor_set(v___x_1987_, 4, v_t_1962_);
return v___x_1987_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_NormLevel_addNode(lean_object* v_v_1988_, lean_object* v_k_1989_, lean_object* v_path_x27_1990_, lean_object* v_s_1991_){
_start:
{
lean_object* v___x_1992_; 
v___x_1992_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg(v_v_1988_, v_k_1989_, v_path_x27_1990_, v_s_1991_);
return v___x_1992_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0(lean_object* v_v_1993_, lean_object* v_k_1994_, lean_object* v_k_1995_, lean_object* v_t_1996_, lean_object* v_hl_1997_){
_start:
{
lean_object* v___x_1998_; 
v___x_1998_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg(v_v_1993_, v_k_1994_, v_k_1995_, v_t_1996_);
return v___x_1998_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg___lam__0(lean_object* v_k_1999_, lean_object* v_x_2000_){
_start:
{
if (lean_obj_tag(v_x_2000_) == 0)
{
lean_object* v___x_2001_; lean_object* v___x_2002_; lean_object* v___x_2003_; 
v___x_2001_ = lean_box(0);
v___x_2002_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2002_, 0, v_k_1999_);
lean_ctor_set(v___x_2002_, 1, v___x_2001_);
v___x_2003_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2003_, 0, v___x_2002_);
return v___x_2003_;
}
else
{
lean_object* v_val_2004_; lean_object* v___x_2006_; uint8_t v_isShared_2007_; uint8_t v_isSharedCheck_2023_; 
v_val_2004_ = lean_ctor_get(v_x_2000_, 0);
v_isSharedCheck_2023_ = !lean_is_exclusive(v_x_2000_);
if (v_isSharedCheck_2023_ == 0)
{
v___x_2006_ = v_x_2000_;
v_isShared_2007_ = v_isSharedCheck_2023_;
goto v_resetjp_2005_;
}
else
{
lean_inc(v_val_2004_);
lean_dec(v_x_2000_);
v___x_2006_ = lean_box(0);
v_isShared_2007_ = v_isSharedCheck_2023_;
goto v_resetjp_2005_;
}
v_resetjp_2005_:
{
lean_object* v_const_2008_; lean_object* v_var_2009_; lean_object* v___x_2011_; uint8_t v_isShared_2012_; uint8_t v_isSharedCheck_2022_; 
v_const_2008_ = lean_ctor_get(v_val_2004_, 0);
v_var_2009_ = lean_ctor_get(v_val_2004_, 1);
v_isSharedCheck_2022_ = !lean_is_exclusive(v_val_2004_);
if (v_isSharedCheck_2022_ == 0)
{
v___x_2011_ = v_val_2004_;
v_isShared_2012_ = v_isSharedCheck_2022_;
goto v_resetjp_2010_;
}
else
{
lean_inc(v_var_2009_);
lean_inc(v_const_2008_);
lean_dec(v_val_2004_);
v___x_2011_ = lean_box(0);
v_isShared_2012_ = v_isSharedCheck_2022_;
goto v_resetjp_2010_;
}
v_resetjp_2010_:
{
lean_object* v___y_2014_; uint8_t v___x_2021_; 
v___x_2021_ = lean_nat_dec_le(v_k_1999_, v_const_2008_);
if (v___x_2021_ == 0)
{
lean_dec(v_const_2008_);
v___y_2014_ = v_k_1999_;
goto v___jp_2013_;
}
else
{
lean_dec(v_k_1999_);
v___y_2014_ = v_const_2008_;
goto v___jp_2013_;
}
v___jp_2013_:
{
lean_object* v___x_2016_; 
if (v_isShared_2012_ == 0)
{
lean_ctor_set(v___x_2011_, 0, v___y_2014_);
v___x_2016_ = v___x_2011_;
goto v_reusejp_2015_;
}
else
{
lean_object* v_reuseFailAlloc_2020_; 
v_reuseFailAlloc_2020_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2020_, 0, v___y_2014_);
lean_ctor_set(v_reuseFailAlloc_2020_, 1, v_var_2009_);
v___x_2016_ = v_reuseFailAlloc_2020_;
goto v_reusejp_2015_;
}
v_reusejp_2015_:
{
lean_object* v___x_2018_; 
if (v_isShared_2007_ == 0)
{
lean_ctor_set(v___x_2006_, 0, v___x_2016_);
v___x_2018_ = v___x_2006_;
goto v_reusejp_2017_;
}
else
{
lean_object* v_reuseFailAlloc_2019_; 
v_reuseFailAlloc_2019_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2019_, 0, v___x_2016_);
v___x_2018_ = v_reuseFailAlloc_2019_;
goto v_reusejp_2017_;
}
v_reusejp_2017_:
{
return v___x_2018_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg(lean_object* v_k_2024_, lean_object* v_k_2025_, lean_object* v_t_2026_){
_start:
{
if (lean_obj_tag(v_t_2026_) == 0)
{
lean_object* v_size_2027_; lean_object* v_k_2028_; lean_object* v_v_2029_; lean_object* v_l_2030_; lean_object* v_r_2031_; lean_object* v___x_2033_; uint8_t v_isShared_2034_; uint8_t v_isSharedCheck_2046_; 
v_size_2027_ = lean_ctor_get(v_t_2026_, 0);
v_k_2028_ = lean_ctor_get(v_t_2026_, 1);
v_v_2029_ = lean_ctor_get(v_t_2026_, 2);
v_l_2030_ = lean_ctor_get(v_t_2026_, 3);
v_r_2031_ = lean_ctor_get(v_t_2026_, 4);
v_isSharedCheck_2046_ = !lean_is_exclusive(v_t_2026_);
if (v_isSharedCheck_2046_ == 0)
{
v___x_2033_ = v_t_2026_;
v_isShared_2034_ = v_isSharedCheck_2046_;
goto v_resetjp_2032_;
}
else
{
lean_inc(v_r_2031_);
lean_inc(v_l_2030_);
lean_inc(v_v_2029_);
lean_inc(v_k_2028_);
lean_inc(v_size_2027_);
lean_dec(v_t_2026_);
v___x_2033_ = lean_box(0);
v_isShared_2034_ = v_isSharedCheck_2046_;
goto v_resetjp_2032_;
}
v_resetjp_2032_:
{
uint8_t v___x_2035_; 
v___x_2035_ = l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0(v_k_2025_, v_k_2028_);
switch(v___x_2035_)
{
case 0:
{
lean_object* v_impl_2036_; lean_object* v___x_2037_; 
lean_del_object(v___x_2033_);
lean_dec(v_size_2027_);
v_impl_2036_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg(v_k_2024_, v_k_2025_, v_l_2030_);
v___x_2037_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_2028_, v_v_2029_, v_impl_2036_, v_r_2031_);
return v___x_2037_;
}
case 1:
{
lean_object* v___x_2038_; lean_object* v___x_2039_; lean_object* v_val_2040_; lean_object* v___x_2042_; 
lean_dec(v_k_2028_);
v___x_2038_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2038_, 0, v_v_2029_);
v___x_2039_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg___lam__0(v_k_2024_, v___x_2038_);
v_val_2040_ = lean_ctor_get(v___x_2039_, 0);
lean_inc(v_val_2040_);
lean_dec(v___x_2039_);
if (v_isShared_2034_ == 0)
{
lean_ctor_set(v___x_2033_, 2, v_val_2040_);
lean_ctor_set(v___x_2033_, 1, v_k_2025_);
v___x_2042_ = v___x_2033_;
goto v_reusejp_2041_;
}
else
{
lean_object* v_reuseFailAlloc_2043_; 
v_reuseFailAlloc_2043_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2043_, 0, v_size_2027_);
lean_ctor_set(v_reuseFailAlloc_2043_, 1, v_k_2025_);
lean_ctor_set(v_reuseFailAlloc_2043_, 2, v_val_2040_);
lean_ctor_set(v_reuseFailAlloc_2043_, 3, v_l_2030_);
lean_ctor_set(v_reuseFailAlloc_2043_, 4, v_r_2031_);
v___x_2042_ = v_reuseFailAlloc_2043_;
goto v_reusejp_2041_;
}
v_reusejp_2041_:
{
return v___x_2042_;
}
}
default: 
{
lean_object* v_impl_2044_; lean_object* v___x_2045_; 
lean_del_object(v___x_2033_);
lean_dec(v_size_2027_);
v_impl_2044_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg(v_k_2024_, v_k_2025_, v_r_2031_);
v___x_2045_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_2028_, v_v_2029_, v_l_2030_, v_impl_2044_);
return v___x_2045_;
}
}
}
}
else
{
lean_object* v___x_2047_; lean_object* v___x_2048_; lean_object* v_val_2049_; lean_object* v___x_2050_; lean_object* v___x_2051_; 
v___x_2047_ = lean_box(0);
v___x_2048_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg___lam__0(v_k_2024_, v___x_2047_);
v_val_2049_ = lean_ctor_get(v___x_2048_, 0);
lean_inc(v_val_2049_);
lean_dec(v___x_2048_);
v___x_2050_ = lean_unsigned_to_nat(1u);
v___x_2051_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2051_, 0, v___x_2050_);
lean_ctor_set(v___x_2051_, 1, v_k_2025_);
lean_ctor_set(v___x_2051_, 2, v_val_2049_);
lean_ctor_set(v___x_2051_, 3, v_t_2026_);
lean_ctor_set(v___x_2051_, 4, v_t_2026_);
return v___x_2051_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_NormLevel_addConst(lean_object* v_k_2052_, lean_object* v_path_2053_, lean_object* v_acc_2054_){
_start:
{
lean_object* v___x_2055_; uint8_t v___x_2056_; 
v___x_2055_ = lean_unsigned_to_nat(0u);
v___x_2056_ = lean_nat_dec_eq(v_k_2052_, v___x_2055_);
if (v___x_2056_ == 0)
{
lean_object* v___x_2057_; uint8_t v___x_2058_; 
v___x_2057_ = lean_unsigned_to_nat(1u);
v___x_2058_ = lean_nat_dec_eq(v_k_2052_, v___x_2057_);
if (v___x_2058_ == 0)
{
lean_object* v___x_2059_; 
v___x_2059_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg(v_k_2052_, v_path_2053_, v_acc_2054_);
return v___x_2059_;
}
else
{
uint8_t v___x_2060_; 
v___x_2060_ = l_List_isEmpty___redArg(v_path_2053_);
if (v___x_2060_ == 0)
{
lean_dec(v_path_2053_);
lean_dec(v_k_2052_);
return v_acc_2054_;
}
else
{
lean_object* v___x_2061_; 
v___x_2061_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg(v_k_2052_, v_path_2053_, v_acc_2054_);
return v___x_2061_;
}
}
}
else
{
lean_dec(v_path_2053_);
lean_dec(v_k_2052_);
return v_acc_2054_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0(lean_object* v_k_2062_, lean_object* v_k_2063_, lean_object* v_t_2064_, lean_object* v_hl_2065_){
_start:
{
lean_object* v___x_2066_; 
v___x_2066_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addConst_spec__0___redArg(v_k_2062_, v_k_2063_, v_t_2064_);
return v___x_2066_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_normalizeAux(lean_object* v_l_2067_, lean_object* v_path_2068_, lean_object* v_k_2069_, lean_object* v_acc_2070_){
_start:
{
lean_object* v_v_2072_; 
switch(lean_obj_tag(v_l_2067_))
{
case 0:
{
lean_object* v___x_2081_; 
v___x_2081_ = l_Lean_Level_Canonical_NormLevel_addConst(v_k_2069_, v_path_2068_, v_acc_2070_);
return v___x_2081_;
}
case 1:
{
lean_object* v_a_2082_; lean_object* v___x_2083_; lean_object* v___x_2084_; 
v_a_2082_ = lean_ctor_get(v_l_2067_, 0);
lean_inc(v_a_2082_);
lean_dec_ref_known(v_l_2067_, 1);
v___x_2083_ = lean_unsigned_to_nat(1u);
v___x_2084_ = lean_nat_add(v_k_2069_, v___x_2083_);
lean_dec(v_k_2069_);
v_l_2067_ = v_a_2082_;
v_k_2069_ = v___x_2084_;
goto _start;
}
case 2:
{
lean_object* v_a_2086_; lean_object* v_a_2087_; lean_object* v___x_2088_; 
v_a_2086_ = lean_ctor_get(v_l_2067_, 0);
lean_inc(v_a_2086_);
v_a_2087_ = lean_ctor_get(v_l_2067_, 1);
lean_inc(v_a_2087_);
lean_dec_ref_known(v_l_2067_, 2);
lean_inc(v_k_2069_);
lean_inc(v_path_2068_);
v___x_2088_ = l_Lean_Level_Canonical_normalizeAux(v_a_2086_, v_path_2068_, v_k_2069_, v_acc_2070_);
v_l_2067_ = v_a_2087_;
v_acc_2070_ = v___x_2088_;
goto _start;
}
case 3:
{
lean_object* v_a_2090_; lean_object* v_a_2091_; lean_object* v_v_2093_; 
v_a_2090_ = lean_ctor_get(v_l_2067_, 0);
lean_inc(v_a_2090_);
v_a_2091_ = lean_ctor_get(v_l_2067_, 1);
lean_inc(v_a_2091_);
lean_dec_ref_known(v_l_2067_, 2);
switch(lean_obj_tag(v_a_2091_))
{
case 0:
{
lean_object* v___x_2105_; 
lean_dec(v_a_2090_);
v___x_2105_ = l_Lean_Level_Canonical_NormLevel_addConst(v_k_2069_, v_path_2068_, v_acc_2070_);
return v___x_2105_;
}
case 1:
{
lean_object* v_a_2106_; lean_object* v___x_2107_; lean_object* v___x_2108_; lean_object* v___x_2109_; 
v_a_2106_ = lean_ctor_get(v_a_2091_, 0);
lean_inc(v_a_2106_);
lean_dec_ref_known(v_a_2091_, 1);
v___x_2107_ = lean_unsigned_to_nat(1u);
v___x_2108_ = lean_nat_add(v_k_2069_, v___x_2107_);
lean_inc(v_path_2068_);
v___x_2109_ = l_Lean_Level_Canonical_normalizeAux(v_a_2090_, v_path_2068_, v_k_2069_, v_acc_2070_);
v_l_2067_ = v_a_2106_;
v_k_2069_ = v___x_2108_;
v_acc_2070_ = v___x_2109_;
goto _start;
}
case 2:
{
lean_object* v_a_2111_; lean_object* v_a_2112_; lean_object* v___x_2113_; lean_object* v___x_2114_; lean_object* v___x_2115_; 
v_a_2111_ = lean_ctor_get(v_a_2091_, 0);
lean_inc(v_a_2111_);
v_a_2112_ = lean_ctor_get(v_a_2091_, 1);
lean_inc(v_a_2112_);
lean_dec_ref_known(v_a_2091_, 2);
lean_inc(v_a_2090_);
v___x_2113_ = l_Lean_Level_imax___override(v_a_2090_, v_a_2112_);
v___x_2114_ = l_Lean_Level_imax___override(v_a_2090_, v_a_2111_);
lean_inc(v_k_2069_);
lean_inc(v_path_2068_);
v___x_2115_ = l_Lean_Level_Canonical_normalizeAux(v___x_2114_, v_path_2068_, v_k_2069_, v_acc_2070_);
v_l_2067_ = v___x_2113_;
v_acc_2070_ = v___x_2115_;
goto _start;
}
case 3:
{
lean_object* v_a_2117_; lean_object* v___x_2118_; lean_object* v___x_2119_; 
v_a_2117_ = lean_ctor_get(v_a_2091_, 1);
lean_inc(v_a_2117_);
v___x_2118_ = l_Lean_Level_imax___override(v_a_2090_, v_a_2117_);
lean_inc(v_k_2069_);
lean_inc(v_path_2068_);
v___x_2119_ = l_Lean_Level_Canonical_normalizeAux(v___x_2118_, v_path_2068_, v_k_2069_, v_acc_2070_);
v_l_2067_ = v_a_2091_;
v_acc_2070_ = v___x_2119_;
goto _start;
}
default: 
{
lean_object* v_a_2121_; 
v_a_2121_ = lean_ctor_get(v_a_2091_, 0);
lean_inc(v_a_2121_);
lean_dec(v_a_2091_);
v_v_2093_ = v_a_2121_;
goto v___jp_2092_;
}
}
v___jp_2092_:
{
lean_object* v___x_2094_; lean_object* v___x_2095_; 
v___x_2094_ = ((lean_object*)(l_Lean_Level_Canonical_instOrdName___closed__0));
lean_inc(v_path_2068_);
lean_inc(v_v_2093_);
v___x_2095_ = l_Lean_Level_Canonical_orderedInsert___redArg(v___x_2094_, v_v_2093_, v_path_2068_);
if (lean_obj_tag(v___x_2095_) == 0)
{
lean_object* v___x_2096_; uint8_t v___x_2097_; 
v___x_2096_ = lean_unsigned_to_nat(0u);
v___x_2097_ = lean_nat_dec_eq(v_k_2069_, v___x_2096_);
if (v___x_2097_ == 0)
{
lean_object* v___x_2098_; 
lean_inc(v_path_2068_);
lean_inc(v_k_2069_);
v___x_2098_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Lean_Level_Canonical_NormLevel_addVar_spec__1(v_v_2093_, v_k_2069_, v_path_2068_, v_acc_2070_);
v_l_2067_ = v_a_2090_;
v_acc_2070_ = v___x_2098_;
goto _start;
}
else
{
lean_dec(v_v_2093_);
v_l_2067_ = v_a_2090_;
goto _start;
}
}
else
{
lean_object* v_val_2101_; lean_object* v___x_2102_; lean_object* v___x_2103_; 
v_val_2101_ = lean_ctor_get(v___x_2095_, 0);
lean_inc_n(v_val_2101_, 2);
lean_dec_ref_known(v___x_2095_, 1);
lean_inc_n(v_k_2069_, 2);
v___x_2102_ = l_Lean_Level_Canonical_NormLevel_addConst(v_k_2069_, v_path_2068_, v_acc_2070_);
v___x_2103_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg(v_v_2093_, v_k_2069_, v_val_2101_, v___x_2102_);
v_l_2067_ = v_a_2090_;
v_path_2068_ = v_val_2101_;
v_acc_2070_ = v___x_2103_;
goto _start;
}
}
}
default: 
{
lean_object* v_a_2122_; 
v_a_2122_ = lean_ctor_get(v_l_2067_, 0);
lean_inc(v_a_2122_);
lean_dec(v_l_2067_);
v_v_2072_ = v_a_2122_;
goto v___jp_2071_;
}
}
v___jp_2071_:
{
lean_object* v___x_2073_; lean_object* v___x_2074_; 
v___x_2073_ = ((lean_object*)(l_Lean_Level_Canonical_instOrdName___closed__0));
lean_inc(v_path_2068_);
lean_inc(v_v_2072_);
v___x_2074_ = l_Lean_Level_Canonical_orderedInsert___redArg(v___x_2073_, v_v_2072_, v_path_2068_);
if (lean_obj_tag(v___x_2074_) == 0)
{
lean_object* v___x_2075_; uint8_t v___x_2076_; 
v___x_2075_ = lean_unsigned_to_nat(0u);
v___x_2076_ = lean_nat_dec_eq(v_k_2069_, v___x_2075_);
if (v___x_2076_ == 0)
{
lean_object* v___x_2077_; 
v___x_2077_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00Lean_Level_Canonical_NormLevel_addVar_spec__1(v_v_2072_, v_k_2069_, v_path_2068_, v_acc_2070_);
return v___x_2077_;
}
else
{
lean_dec(v_v_2072_);
lean_dec(v_k_2069_);
lean_dec(v_path_2068_);
return v_acc_2070_;
}
}
else
{
lean_object* v_val_2078_; lean_object* v___x_2079_; lean_object* v___x_2080_; 
v_val_2078_ = lean_ctor_get(v___x_2074_, 0);
lean_inc(v_val_2078_);
lean_dec_ref_known(v___x_2074_, 1);
lean_inc(v_k_2069_);
v___x_2079_ = l_Lean_Level_Canonical_NormLevel_addConst(v_k_2069_, v_path_2068_, v_acc_2070_);
v___x_2080_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Level_Canonical_NormLevel_addNode_spec__0___redArg(v_v_2072_, v_k_2069_, v_val_2078_, v___x_2079_);
return v___x_2080_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_Canonical_normalizeAux_match__3_splitter___redArg(lean_object* v_l_2123_, lean_object* v_h__1_2124_, lean_object* v_h__2_2125_, lean_object* v_h__3_2126_, lean_object* v_h__4_2127_, lean_object* v_h__5_2128_, lean_object* v_h__6_2129_, lean_object* v_h__7_2130_, lean_object* v_h__8_2131_, lean_object* v_h__9_2132_, lean_object* v_h__10_2133_, lean_object* v_h__11_2134_){
_start:
{
switch(lean_obj_tag(v_l_2123_))
{
case 0:
{
lean_object* v___x_2135_; lean_object* v___x_2136_; 
lean_dec(v_h__11_2134_);
lean_dec(v_h__10_2133_);
lean_dec(v_h__9_2132_);
lean_dec(v_h__8_2131_);
lean_dec(v_h__7_2130_);
lean_dec(v_h__6_2129_);
lean_dec(v_h__5_2128_);
lean_dec(v_h__4_2127_);
lean_dec(v_h__3_2126_);
lean_dec(v_h__2_2125_);
v___x_2135_ = lean_box(0);
v___x_2136_ = lean_apply_1(v_h__1_2124_, v___x_2135_);
return v___x_2136_;
}
case 1:
{
lean_object* v_a_2137_; lean_object* v___x_2138_; 
lean_dec(v_h__11_2134_);
lean_dec(v_h__10_2133_);
lean_dec(v_h__9_2132_);
lean_dec(v_h__8_2131_);
lean_dec(v_h__7_2130_);
lean_dec(v_h__6_2129_);
lean_dec(v_h__5_2128_);
lean_dec(v_h__4_2127_);
lean_dec(v_h__2_2125_);
lean_dec(v_h__1_2124_);
v_a_2137_ = lean_ctor_get(v_l_2123_, 0);
lean_inc(v_a_2137_);
lean_dec_ref_known(v_l_2123_, 1);
v___x_2138_ = lean_apply_1(v_h__3_2126_, v_a_2137_);
return v___x_2138_;
}
case 2:
{
lean_object* v_a_2139_; lean_object* v_a_2140_; lean_object* v___x_2141_; 
lean_dec(v_h__11_2134_);
lean_dec(v_h__10_2133_);
lean_dec(v_h__9_2132_);
lean_dec(v_h__8_2131_);
lean_dec(v_h__7_2130_);
lean_dec(v_h__6_2129_);
lean_dec(v_h__5_2128_);
lean_dec(v_h__3_2126_);
lean_dec(v_h__2_2125_);
lean_dec(v_h__1_2124_);
v_a_2139_ = lean_ctor_get(v_l_2123_, 0);
lean_inc(v_a_2139_);
v_a_2140_ = lean_ctor_get(v_l_2123_, 1);
lean_inc(v_a_2140_);
lean_dec_ref_known(v_l_2123_, 2);
v___x_2141_ = lean_apply_2(v_h__4_2127_, v_a_2139_, v_a_2140_);
return v___x_2141_;
}
case 3:
{
lean_object* v_a_2142_; 
lean_dec(v_h__11_2134_);
lean_dec(v_h__10_2133_);
lean_dec(v_h__4_2127_);
lean_dec(v_h__3_2126_);
lean_dec(v_h__1_2124_);
v_a_2142_ = lean_ctor_get(v_l_2123_, 1);
switch(lean_obj_tag(v_a_2142_))
{
case 0:
{
lean_object* v_a_2143_; lean_object* v___x_2144_; 
lean_dec(v_h__9_2132_);
lean_dec(v_h__8_2131_);
lean_dec(v_h__7_2130_);
lean_dec(v_h__6_2129_);
lean_dec(v_h__5_2128_);
v_a_2143_ = lean_ctor_get(v_l_2123_, 0);
lean_inc(v_a_2143_);
lean_dec_ref_known(v_l_2123_, 2);
v___x_2144_ = lean_apply_1(v_h__2_2125_, v_a_2143_);
return v___x_2144_;
}
case 1:
{
lean_object* v_a_2145_; lean_object* v_a_2146_; lean_object* v___x_2147_; 
lean_inc_ref(v_a_2142_);
lean_dec(v_h__9_2132_);
lean_dec(v_h__8_2131_);
lean_dec(v_h__7_2130_);
lean_dec(v_h__6_2129_);
lean_dec(v_h__2_2125_);
v_a_2145_ = lean_ctor_get(v_l_2123_, 0);
lean_inc(v_a_2145_);
lean_dec_ref_known(v_l_2123_, 2);
v_a_2146_ = lean_ctor_get(v_a_2142_, 0);
lean_inc(v_a_2146_);
lean_dec_ref_known(v_a_2142_, 1);
v___x_2147_ = lean_apply_2(v_h__5_2128_, v_a_2145_, v_a_2146_);
return v___x_2147_;
}
case 2:
{
lean_object* v_a_2148_; lean_object* v_a_2149_; lean_object* v_a_2150_; lean_object* v___x_2151_; 
lean_inc_ref(v_a_2142_);
lean_dec(v_h__9_2132_);
lean_dec(v_h__8_2131_);
lean_dec(v_h__7_2130_);
lean_dec(v_h__5_2128_);
lean_dec(v_h__2_2125_);
v_a_2148_ = lean_ctor_get(v_l_2123_, 0);
lean_inc(v_a_2148_);
lean_dec_ref_known(v_l_2123_, 2);
v_a_2149_ = lean_ctor_get(v_a_2142_, 0);
lean_inc(v_a_2149_);
v_a_2150_ = lean_ctor_get(v_a_2142_, 1);
lean_inc(v_a_2150_);
lean_dec_ref_known(v_a_2142_, 2);
v___x_2151_ = lean_apply_3(v_h__6_2129_, v_a_2148_, v_a_2149_, v_a_2150_);
return v___x_2151_;
}
case 3:
{
lean_object* v_a_2152_; lean_object* v_a_2153_; lean_object* v_a_2154_; lean_object* v___x_2155_; 
lean_inc_ref(v_a_2142_);
lean_dec(v_h__9_2132_);
lean_dec(v_h__8_2131_);
lean_dec(v_h__6_2129_);
lean_dec(v_h__5_2128_);
lean_dec(v_h__2_2125_);
v_a_2152_ = lean_ctor_get(v_l_2123_, 0);
lean_inc(v_a_2152_);
lean_dec_ref_known(v_l_2123_, 2);
v_a_2153_ = lean_ctor_get(v_a_2142_, 0);
lean_inc(v_a_2153_);
v_a_2154_ = lean_ctor_get(v_a_2142_, 1);
lean_inc(v_a_2154_);
lean_dec_ref_known(v_a_2142_, 2);
v___x_2155_ = lean_apply_3(v_h__7_2130_, v_a_2152_, v_a_2153_, v_a_2154_);
return v___x_2155_;
}
case 4:
{
lean_object* v_a_2156_; lean_object* v_a_2157_; lean_object* v___x_2158_; 
lean_inc_ref(v_a_2142_);
lean_dec(v_h__9_2132_);
lean_dec(v_h__7_2130_);
lean_dec(v_h__6_2129_);
lean_dec(v_h__5_2128_);
lean_dec(v_h__2_2125_);
v_a_2156_ = lean_ctor_get(v_l_2123_, 0);
lean_inc(v_a_2156_);
lean_dec_ref_known(v_l_2123_, 2);
v_a_2157_ = lean_ctor_get(v_a_2142_, 0);
lean_inc(v_a_2157_);
lean_dec_ref_known(v_a_2142_, 1);
v___x_2158_ = lean_apply_2(v_h__8_2131_, v_a_2156_, v_a_2157_);
return v___x_2158_;
}
default: 
{
lean_object* v_a_2159_; lean_object* v_a_2160_; lean_object* v___x_2161_; 
lean_inc_ref(v_a_2142_);
lean_dec(v_h__8_2131_);
lean_dec(v_h__7_2130_);
lean_dec(v_h__6_2129_);
lean_dec(v_h__5_2128_);
lean_dec(v_h__2_2125_);
v_a_2159_ = lean_ctor_get(v_l_2123_, 0);
lean_inc(v_a_2159_);
lean_dec_ref_known(v_l_2123_, 2);
v_a_2160_ = lean_ctor_get(v_a_2142_, 0);
lean_inc(v_a_2160_);
lean_dec_ref_known(v_a_2142_, 1);
v___x_2161_ = lean_apply_2(v_h__9_2132_, v_a_2159_, v_a_2160_);
return v___x_2161_;
}
}
}
case 4:
{
lean_object* v_a_2162_; lean_object* v___x_2163_; 
lean_dec(v_h__10_2133_);
lean_dec(v_h__9_2132_);
lean_dec(v_h__8_2131_);
lean_dec(v_h__7_2130_);
lean_dec(v_h__6_2129_);
lean_dec(v_h__5_2128_);
lean_dec(v_h__4_2127_);
lean_dec(v_h__3_2126_);
lean_dec(v_h__2_2125_);
lean_dec(v_h__1_2124_);
v_a_2162_ = lean_ctor_get(v_l_2123_, 0);
lean_inc(v_a_2162_);
lean_dec_ref_known(v_l_2123_, 1);
v___x_2163_ = lean_apply_1(v_h__11_2134_, v_a_2162_);
return v___x_2163_;
}
default: 
{
lean_object* v_a_2164_; lean_object* v___x_2165_; 
lean_dec(v_h__11_2134_);
lean_dec(v_h__9_2132_);
lean_dec(v_h__8_2131_);
lean_dec(v_h__7_2130_);
lean_dec(v_h__6_2129_);
lean_dec(v_h__5_2128_);
lean_dec(v_h__4_2127_);
lean_dec(v_h__3_2126_);
lean_dec(v_h__2_2125_);
lean_dec(v_h__1_2124_);
v_a_2164_ = lean_ctor_get(v_l_2123_, 0);
lean_inc(v_a_2164_);
lean_dec_ref_known(v_l_2123_, 1);
v___x_2165_ = lean_apply_1(v_h__10_2133_, v_a_2164_);
return v___x_2165_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_Canonical_normalizeAux_match__3_splitter(lean_object* v_motive_2166_, lean_object* v_l_2167_, lean_object* v_h__1_2168_, lean_object* v_h__2_2169_, lean_object* v_h__3_2170_, lean_object* v_h__4_2171_, lean_object* v_h__5_2172_, lean_object* v_h__6_2173_, lean_object* v_h__7_2174_, lean_object* v_h__8_2175_, lean_object* v_h__9_2176_, lean_object* v_h__10_2177_, lean_object* v_h__11_2178_){
_start:
{
switch(lean_obj_tag(v_l_2167_))
{
case 0:
{
lean_object* v___x_2179_; lean_object* v___x_2180_; 
lean_dec(v_h__11_2178_);
lean_dec(v_h__10_2177_);
lean_dec(v_h__9_2176_);
lean_dec(v_h__8_2175_);
lean_dec(v_h__7_2174_);
lean_dec(v_h__6_2173_);
lean_dec(v_h__5_2172_);
lean_dec(v_h__4_2171_);
lean_dec(v_h__3_2170_);
lean_dec(v_h__2_2169_);
v___x_2179_ = lean_box(0);
v___x_2180_ = lean_apply_1(v_h__1_2168_, v___x_2179_);
return v___x_2180_;
}
case 1:
{
lean_object* v_a_2181_; lean_object* v___x_2182_; 
lean_dec(v_h__11_2178_);
lean_dec(v_h__10_2177_);
lean_dec(v_h__9_2176_);
lean_dec(v_h__8_2175_);
lean_dec(v_h__7_2174_);
lean_dec(v_h__6_2173_);
lean_dec(v_h__5_2172_);
lean_dec(v_h__4_2171_);
lean_dec(v_h__2_2169_);
lean_dec(v_h__1_2168_);
v_a_2181_ = lean_ctor_get(v_l_2167_, 0);
lean_inc(v_a_2181_);
lean_dec_ref_known(v_l_2167_, 1);
v___x_2182_ = lean_apply_1(v_h__3_2170_, v_a_2181_);
return v___x_2182_;
}
case 2:
{
lean_object* v_a_2183_; lean_object* v_a_2184_; lean_object* v___x_2185_; 
lean_dec(v_h__11_2178_);
lean_dec(v_h__10_2177_);
lean_dec(v_h__9_2176_);
lean_dec(v_h__8_2175_);
lean_dec(v_h__7_2174_);
lean_dec(v_h__6_2173_);
lean_dec(v_h__5_2172_);
lean_dec(v_h__3_2170_);
lean_dec(v_h__2_2169_);
lean_dec(v_h__1_2168_);
v_a_2183_ = lean_ctor_get(v_l_2167_, 0);
lean_inc(v_a_2183_);
v_a_2184_ = lean_ctor_get(v_l_2167_, 1);
lean_inc(v_a_2184_);
lean_dec_ref_known(v_l_2167_, 2);
v___x_2185_ = lean_apply_2(v_h__4_2171_, v_a_2183_, v_a_2184_);
return v___x_2185_;
}
case 3:
{
lean_object* v_a_2186_; 
lean_dec(v_h__11_2178_);
lean_dec(v_h__10_2177_);
lean_dec(v_h__4_2171_);
lean_dec(v_h__3_2170_);
lean_dec(v_h__1_2168_);
v_a_2186_ = lean_ctor_get(v_l_2167_, 1);
switch(lean_obj_tag(v_a_2186_))
{
case 0:
{
lean_object* v_a_2187_; lean_object* v___x_2188_; 
lean_dec(v_h__9_2176_);
lean_dec(v_h__8_2175_);
lean_dec(v_h__7_2174_);
lean_dec(v_h__6_2173_);
lean_dec(v_h__5_2172_);
v_a_2187_ = lean_ctor_get(v_l_2167_, 0);
lean_inc(v_a_2187_);
lean_dec_ref_known(v_l_2167_, 2);
v___x_2188_ = lean_apply_1(v_h__2_2169_, v_a_2187_);
return v___x_2188_;
}
case 1:
{
lean_object* v_a_2189_; lean_object* v_a_2190_; lean_object* v___x_2191_; 
lean_inc_ref(v_a_2186_);
lean_dec(v_h__9_2176_);
lean_dec(v_h__8_2175_);
lean_dec(v_h__7_2174_);
lean_dec(v_h__6_2173_);
lean_dec(v_h__2_2169_);
v_a_2189_ = lean_ctor_get(v_l_2167_, 0);
lean_inc(v_a_2189_);
lean_dec_ref_known(v_l_2167_, 2);
v_a_2190_ = lean_ctor_get(v_a_2186_, 0);
lean_inc(v_a_2190_);
lean_dec_ref_known(v_a_2186_, 1);
v___x_2191_ = lean_apply_2(v_h__5_2172_, v_a_2189_, v_a_2190_);
return v___x_2191_;
}
case 2:
{
lean_object* v_a_2192_; lean_object* v_a_2193_; lean_object* v_a_2194_; lean_object* v___x_2195_; 
lean_inc_ref(v_a_2186_);
lean_dec(v_h__9_2176_);
lean_dec(v_h__8_2175_);
lean_dec(v_h__7_2174_);
lean_dec(v_h__5_2172_);
lean_dec(v_h__2_2169_);
v_a_2192_ = lean_ctor_get(v_l_2167_, 0);
lean_inc(v_a_2192_);
lean_dec_ref_known(v_l_2167_, 2);
v_a_2193_ = lean_ctor_get(v_a_2186_, 0);
lean_inc(v_a_2193_);
v_a_2194_ = lean_ctor_get(v_a_2186_, 1);
lean_inc(v_a_2194_);
lean_dec_ref_known(v_a_2186_, 2);
v___x_2195_ = lean_apply_3(v_h__6_2173_, v_a_2192_, v_a_2193_, v_a_2194_);
return v___x_2195_;
}
case 3:
{
lean_object* v_a_2196_; lean_object* v_a_2197_; lean_object* v_a_2198_; lean_object* v___x_2199_; 
lean_inc_ref(v_a_2186_);
lean_dec(v_h__9_2176_);
lean_dec(v_h__8_2175_);
lean_dec(v_h__6_2173_);
lean_dec(v_h__5_2172_);
lean_dec(v_h__2_2169_);
v_a_2196_ = lean_ctor_get(v_l_2167_, 0);
lean_inc(v_a_2196_);
lean_dec_ref_known(v_l_2167_, 2);
v_a_2197_ = lean_ctor_get(v_a_2186_, 0);
lean_inc(v_a_2197_);
v_a_2198_ = lean_ctor_get(v_a_2186_, 1);
lean_inc(v_a_2198_);
lean_dec_ref_known(v_a_2186_, 2);
v___x_2199_ = lean_apply_3(v_h__7_2174_, v_a_2196_, v_a_2197_, v_a_2198_);
return v___x_2199_;
}
case 4:
{
lean_object* v_a_2200_; lean_object* v_a_2201_; lean_object* v___x_2202_; 
lean_inc_ref(v_a_2186_);
lean_dec(v_h__9_2176_);
lean_dec(v_h__7_2174_);
lean_dec(v_h__6_2173_);
lean_dec(v_h__5_2172_);
lean_dec(v_h__2_2169_);
v_a_2200_ = lean_ctor_get(v_l_2167_, 0);
lean_inc(v_a_2200_);
lean_dec_ref_known(v_l_2167_, 2);
v_a_2201_ = lean_ctor_get(v_a_2186_, 0);
lean_inc(v_a_2201_);
lean_dec_ref_known(v_a_2186_, 1);
v___x_2202_ = lean_apply_2(v_h__8_2175_, v_a_2200_, v_a_2201_);
return v___x_2202_;
}
default: 
{
lean_object* v_a_2203_; lean_object* v_a_2204_; lean_object* v___x_2205_; 
lean_inc_ref(v_a_2186_);
lean_dec(v_h__8_2175_);
lean_dec(v_h__7_2174_);
lean_dec(v_h__6_2173_);
lean_dec(v_h__5_2172_);
lean_dec(v_h__2_2169_);
v_a_2203_ = lean_ctor_get(v_l_2167_, 0);
lean_inc(v_a_2203_);
lean_dec_ref_known(v_l_2167_, 2);
v_a_2204_ = lean_ctor_get(v_a_2186_, 0);
lean_inc(v_a_2204_);
lean_dec_ref_known(v_a_2186_, 1);
v___x_2205_ = lean_apply_2(v_h__9_2176_, v_a_2203_, v_a_2204_);
return v___x_2205_;
}
}
}
case 4:
{
lean_object* v_a_2206_; lean_object* v___x_2207_; 
lean_dec(v_h__10_2177_);
lean_dec(v_h__9_2176_);
lean_dec(v_h__8_2175_);
lean_dec(v_h__7_2174_);
lean_dec(v_h__6_2173_);
lean_dec(v_h__5_2172_);
lean_dec(v_h__4_2171_);
lean_dec(v_h__3_2170_);
lean_dec(v_h__2_2169_);
lean_dec(v_h__1_2168_);
v_a_2206_ = lean_ctor_get(v_l_2167_, 0);
lean_inc(v_a_2206_);
lean_dec_ref_known(v_l_2167_, 1);
v___x_2207_ = lean_apply_1(v_h__11_2178_, v_a_2206_);
return v___x_2207_;
}
default: 
{
lean_object* v_a_2208_; lean_object* v___x_2209_; 
lean_dec(v_h__11_2178_);
lean_dec(v_h__9_2176_);
lean_dec(v_h__8_2175_);
lean_dec(v_h__7_2174_);
lean_dec(v_h__6_2173_);
lean_dec(v_h__5_2172_);
lean_dec(v_h__4_2171_);
lean_dec(v_h__3_2170_);
lean_dec(v_h__2_2169_);
lean_dec(v_h__1_2168_);
v_a_2208_ = lean_ctor_get(v_l_2167_, 0);
lean_inc(v_a_2208_);
lean_dec_ref_known(v_l_2167_, 1);
v___x_2209_ = lean_apply_1(v_h__10_2177_, v_a_2208_);
return v___x_2209_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_Canonical_normalizeAux_match__1_splitter___redArg(lean_object* v_x_2210_, lean_object* v_h__1_2211_, lean_object* v_h__2_2212_){
_start:
{
if (lean_obj_tag(v_x_2210_) == 0)
{
lean_object* v___x_2213_; lean_object* v___x_2214_; 
lean_dec(v_h__1_2211_);
v___x_2213_ = lean_box(0);
v___x_2214_ = lean_apply_1(v_h__2_2212_, v___x_2213_);
return v___x_2214_;
}
else
{
lean_object* v_val_2215_; lean_object* v___x_2216_; 
lean_dec(v_h__2_2212_);
v_val_2215_ = lean_ctor_get(v_x_2210_, 0);
lean_inc(v_val_2215_);
lean_dec_ref_known(v_x_2210_, 1);
v___x_2216_ = lean_apply_1(v_h__1_2211_, v_val_2215_);
return v___x_2216_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_Canonical_normalizeAux_match__1_splitter(lean_object* v_motive_2217_, lean_object* v_x_2218_, lean_object* v_h__1_2219_, lean_object* v_h__2_2220_){
_start:
{
if (lean_obj_tag(v_x_2218_) == 0)
{
lean_object* v___x_2221_; lean_object* v___x_2222_; 
lean_dec(v_h__1_2219_);
v___x_2221_ = lean_box(0);
v___x_2222_ = lean_apply_1(v_h__2_2220_, v___x_2221_);
return v___x_2222_;
}
else
{
lean_object* v_val_2223_; lean_object* v___x_2224_; 
lean_dec(v_h__2_2220_);
v_val_2223_ = lean_ctor_get(v_x_2218_, 0);
lean_inc(v_val_2223_);
lean_dec_ref_known(v_x_2218_, 1);
v___x_2224_ = lean_apply_1(v_h__1_2219_, v_val_2223_);
return v___x_2224_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_subsumeVars(lean_object* v_x_2225_, lean_object* v_x_2226_){
_start:
{
if (lean_obj_tag(v_x_2225_) == 0)
{
lean_dec(v_x_2226_);
return v_x_2225_;
}
else
{
if (lean_obj_tag(v_x_2226_) == 0)
{
return v_x_2225_;
}
else
{
lean_object* v_head_2227_; lean_object* v_head_2228_; lean_object* v_tail_2229_; lean_object* v_tail_2230_; lean_object* v_var_2231_; lean_object* v_offset_2232_; lean_object* v_var_2233_; lean_object* v_offset_2234_; uint8_t v___x_2235_; 
v_head_2227_ = lean_ctor_get(v_x_2225_, 0);
v_head_2228_ = lean_ctor_get(v_x_2226_, 0);
v_tail_2229_ = lean_ctor_get(v_x_2225_, 1);
v_tail_2230_ = lean_ctor_get(v_x_2226_, 1);
v_var_2231_ = lean_ctor_get(v_head_2227_, 0);
v_offset_2232_ = lean_ctor_get(v_head_2227_, 1);
v_var_2233_ = lean_ctor_get(v_head_2228_, 0);
v_offset_2234_ = lean_ctor_get(v_head_2228_, 1);
v___x_2235_ = l_Lean_Name_cmp(v_var_2231_, v_var_2233_);
switch(v___x_2235_)
{
case 0:
{
lean_object* v___x_2237_; uint8_t v_isShared_2238_; uint8_t v_isSharedCheck_2243_; 
lean_inc(v_tail_2229_);
lean_inc(v_head_2227_);
v_isSharedCheck_2243_ = !lean_is_exclusive(v_x_2225_);
if (v_isSharedCheck_2243_ == 0)
{
lean_object* v_unused_2244_; lean_object* v_unused_2245_; 
v_unused_2244_ = lean_ctor_get(v_x_2225_, 1);
lean_dec(v_unused_2244_);
v_unused_2245_ = lean_ctor_get(v_x_2225_, 0);
lean_dec(v_unused_2245_);
v___x_2237_ = v_x_2225_;
v_isShared_2238_ = v_isSharedCheck_2243_;
goto v_resetjp_2236_;
}
else
{
lean_dec(v_x_2225_);
v___x_2237_ = lean_box(0);
v_isShared_2238_ = v_isSharedCheck_2243_;
goto v_resetjp_2236_;
}
v_resetjp_2236_:
{
lean_object* v___x_2239_; lean_object* v___x_2241_; 
v___x_2239_ = l_Lean_Level_Canonical_subsumeVars(v_tail_2229_, v_x_2226_);
if (v_isShared_2238_ == 0)
{
lean_ctor_set(v___x_2237_, 1, v___x_2239_);
v___x_2241_ = v___x_2237_;
goto v_reusejp_2240_;
}
else
{
lean_object* v_reuseFailAlloc_2242_; 
v_reuseFailAlloc_2242_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2242_, 0, v_head_2227_);
lean_ctor_set(v_reuseFailAlloc_2242_, 1, v___x_2239_);
v___x_2241_ = v_reuseFailAlloc_2242_;
goto v_reusejp_2240_;
}
v_reusejp_2240_:
{
return v___x_2241_;
}
}
}
case 1:
{
lean_object* v___x_2247_; uint8_t v_isShared_2248_; uint8_t v_isSharedCheck_2255_; 
lean_inc(v_offset_2234_);
lean_inc(v_tail_2230_);
lean_inc(v_tail_2229_);
lean_inc(v_head_2227_);
lean_dec_ref_known(v_x_2225_, 2);
v_isSharedCheck_2255_ = !lean_is_exclusive(v_x_2226_);
if (v_isSharedCheck_2255_ == 0)
{
lean_object* v_unused_2256_; lean_object* v_unused_2257_; 
v_unused_2256_ = lean_ctor_get(v_x_2226_, 1);
lean_dec(v_unused_2256_);
v_unused_2257_ = lean_ctor_get(v_x_2226_, 0);
lean_dec(v_unused_2257_);
v___x_2247_ = v_x_2226_;
v_isShared_2248_ = v_isSharedCheck_2255_;
goto v_resetjp_2246_;
}
else
{
lean_dec(v_x_2226_);
v___x_2247_ = lean_box(0);
v_isShared_2248_ = v_isSharedCheck_2255_;
goto v_resetjp_2246_;
}
v_resetjp_2246_:
{
uint8_t v___x_2249_; 
v___x_2249_ = lean_nat_dec_le(v_offset_2232_, v_offset_2234_);
lean_dec(v_offset_2234_);
if (v___x_2249_ == 0)
{
lean_object* v___x_2250_; lean_object* v___x_2252_; 
v___x_2250_ = l_Lean_Level_Canonical_subsumeVars(v_tail_2229_, v_tail_2230_);
if (v_isShared_2248_ == 0)
{
lean_ctor_set(v___x_2247_, 1, v___x_2250_);
lean_ctor_set(v___x_2247_, 0, v_head_2227_);
v___x_2252_ = v___x_2247_;
goto v_reusejp_2251_;
}
else
{
lean_object* v_reuseFailAlloc_2253_; 
v_reuseFailAlloc_2253_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2253_, 0, v_head_2227_);
lean_ctor_set(v_reuseFailAlloc_2253_, 1, v___x_2250_);
v___x_2252_ = v_reuseFailAlloc_2253_;
goto v_reusejp_2251_;
}
v_reusejp_2251_:
{
return v___x_2252_;
}
}
else
{
lean_del_object(v___x_2247_);
lean_dec(v_head_2227_);
v_x_2225_ = v_tail_2229_;
v_x_2226_ = v_tail_2230_;
goto _start;
}
}
}
default: 
{
lean_inc(v_tail_2230_);
lean_dec_ref_known(v_x_2226_, 2);
v_x_2226_ = v_tail_2230_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_Canonical_subsumeVars_match__1_splitter___redArg(lean_object* v_x_2259_, lean_object* v_x_2260_, lean_object* v_h__1_2261_, lean_object* v_h__2_2262_, lean_object* v_h__3_2263_){
_start:
{
if (lean_obj_tag(v_x_2259_) == 0)
{
lean_object* v___x_2264_; 
lean_dec(v_h__3_2263_);
lean_dec(v_h__2_2262_);
v___x_2264_ = lean_apply_1(v_h__1_2261_, v_x_2260_);
return v___x_2264_;
}
else
{
lean_dec(v_h__1_2261_);
if (lean_obj_tag(v_x_2260_) == 0)
{
lean_object* v___x_2265_; 
lean_dec(v_h__3_2263_);
v___x_2265_ = lean_apply_2(v_h__2_2262_, v_x_2259_, lean_box(0));
return v___x_2265_;
}
else
{
lean_object* v_head_2266_; lean_object* v_tail_2267_; lean_object* v_head_2268_; lean_object* v_tail_2269_; lean_object* v___x_2270_; 
lean_dec(v_h__2_2262_);
v_head_2266_ = lean_ctor_get(v_x_2259_, 0);
lean_inc(v_head_2266_);
v_tail_2267_ = lean_ctor_get(v_x_2259_, 1);
lean_inc(v_tail_2267_);
lean_dec_ref_known(v_x_2259_, 2);
v_head_2268_ = lean_ctor_get(v_x_2260_, 0);
lean_inc(v_head_2268_);
v_tail_2269_ = lean_ctor_get(v_x_2260_, 1);
lean_inc(v_tail_2269_);
lean_dec_ref_known(v_x_2260_, 2);
v___x_2270_ = lean_apply_4(v_h__3_2263_, v_head_2266_, v_tail_2267_, v_head_2268_, v_tail_2269_);
return v___x_2270_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_Canonical_subsumeVars_match__1_splitter(lean_object* v_motive_2271_, lean_object* v_x_2272_, lean_object* v_x_2273_, lean_object* v_h__1_2274_, lean_object* v_h__2_2275_, lean_object* v_h__3_2276_){
_start:
{
if (lean_obj_tag(v_x_2272_) == 0)
{
lean_object* v___x_2277_; 
lean_dec(v_h__3_2276_);
lean_dec(v_h__2_2275_);
v___x_2277_ = lean_apply_1(v_h__1_2274_, v_x_2273_);
return v___x_2277_;
}
else
{
lean_dec(v_h__1_2274_);
if (lean_obj_tag(v_x_2273_) == 0)
{
lean_object* v___x_2278_; 
lean_dec(v_h__3_2276_);
v___x_2278_ = lean_apply_2(v_h__2_2275_, v_x_2272_, lean_box(0));
return v___x_2278_;
}
else
{
lean_object* v_head_2279_; lean_object* v_tail_2280_; lean_object* v_head_2281_; lean_object* v_tail_2282_; lean_object* v___x_2283_; 
lean_dec(v_h__2_2275_);
v_head_2279_ = lean_ctor_get(v_x_2272_, 0);
lean_inc(v_head_2279_);
v_tail_2280_ = lean_ctor_get(v_x_2272_, 1);
lean_inc(v_tail_2280_);
lean_dec_ref_known(v_x_2272_, 2);
v_head_2281_ = lean_ctor_get(v_x_2273_, 0);
lean_inc(v_head_2281_);
v_tail_2282_ = lean_ctor_get(v_x_2273_, 1);
lean_inc(v_tail_2282_);
lean_dec_ref_known(v_x_2273_, 2);
v___x_2283_ = lean_apply_4(v_h__3_2276_, v_head_2279_, v_tail_2280_, v_head_2281_, v_tail_2282_);
return v___x_2283_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_Canonical_subset_match__1_splitter___redArg(uint8_t v_x_2284_, lean_object* v_h__1_2285_, lean_object* v_h__2_2286_, lean_object* v_h__3_2287_){
_start:
{
switch(v_x_2284_)
{
case 0:
{
lean_object* v___x_2288_; lean_object* v___x_2289_; 
lean_dec(v_h__3_2287_);
lean_dec(v_h__2_2286_);
v___x_2288_ = lean_box(0);
v___x_2289_ = lean_apply_1(v_h__1_2285_, v___x_2288_);
return v___x_2289_;
}
case 1:
{
lean_object* v___x_2290_; lean_object* v___x_2291_; 
lean_dec(v_h__3_2287_);
lean_dec(v_h__1_2285_);
v___x_2290_ = lean_box(0);
v___x_2291_ = lean_apply_1(v_h__2_2286_, v___x_2290_);
return v___x_2291_;
}
default: 
{
lean_object* v___x_2292_; lean_object* v___x_2293_; 
lean_dec(v_h__2_2286_);
lean_dec(v_h__1_2285_);
v___x_2292_ = lean_box(0);
v___x_2293_ = lean_apply_1(v_h__3_2287_, v___x_2292_);
return v___x_2293_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_Canonical_subset_match__1_splitter___redArg___boxed(lean_object* v_x_2294_, lean_object* v_h__1_2295_, lean_object* v_h__2_2296_, lean_object* v_h__3_2297_){
_start:
{
uint8_t v_x_33__boxed_2298_; lean_object* v_res_2299_; 
v_x_33__boxed_2298_ = lean_unbox(v_x_2294_);
v_res_2299_ = l___private_Lean_Level_0__Lean_Level_Canonical_subset_match__1_splitter___redArg(v_x_33__boxed_2298_, v_h__1_2295_, v_h__2_2296_, v_h__3_2297_);
return v_res_2299_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_Canonical_subset_match__1_splitter(lean_object* v_motive_2300_, uint8_t v_x_2301_, lean_object* v_h__1_2302_, lean_object* v_h__2_2303_, lean_object* v_h__3_2304_){
_start:
{
switch(v_x_2301_)
{
case 0:
{
lean_object* v___x_2305_; lean_object* v___x_2306_; 
lean_dec(v_h__3_2304_);
lean_dec(v_h__2_2303_);
v___x_2305_ = lean_box(0);
v___x_2306_ = lean_apply_1(v_h__1_2302_, v___x_2305_);
return v___x_2306_;
}
case 1:
{
lean_object* v___x_2307_; lean_object* v___x_2308_; 
lean_dec(v_h__3_2304_);
lean_dec(v_h__1_2302_);
v___x_2307_ = lean_box(0);
v___x_2308_ = lean_apply_1(v_h__2_2303_, v___x_2307_);
return v___x_2308_;
}
default: 
{
lean_object* v___x_2309_; lean_object* v___x_2310_; 
lean_dec(v_h__2_2303_);
lean_dec(v_h__1_2302_);
v___x_2309_ = lean_box(0);
v___x_2310_ = lean_apply_1(v_h__3_2304_, v___x_2309_);
return v___x_2310_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_Canonical_subset_match__1_splitter___boxed(lean_object* v_motive_2311_, lean_object* v_x_2312_, lean_object* v_h__1_2313_, lean_object* v_h__2_2314_, lean_object* v_h__3_2315_){
_start:
{
uint8_t v_x_48__boxed_2316_; lean_object* v_res_2317_; 
v_x_48__boxed_2316_ = lean_unbox(v_x_2312_);
v_res_2317_ = l___private_Lean_Level_0__Lean_Level_Canonical_subset_match__1_splitter(v_motive_2311_, v_x_48__boxed_2316_, v_h__1_2313_, v_h__2_2314_, v_h__3_2315_);
return v_res_2317_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Level_Canonical_Node_subsumeBy_spec__0(lean_object* v_x_2318_, lean_object* v_x_2319_){
_start:
{
if (lean_obj_tag(v_x_2319_) == 0)
{
lean_inc(v_x_2318_);
return v_x_2318_;
}
else
{
lean_object* v_head_2320_; lean_object* v_tail_2321_; lean_object* v_offset_2322_; uint8_t v___x_2323_; 
v_head_2320_ = lean_ctor_get(v_x_2319_, 0);
v_tail_2321_ = lean_ctor_get(v_x_2319_, 1);
v_offset_2322_ = lean_ctor_get(v_head_2320_, 1);
v___x_2323_ = lean_nat_dec_le(v_x_2318_, v_offset_2322_);
if (v___x_2323_ == 0)
{
v_x_2319_ = v_tail_2321_;
goto _start;
}
else
{
v_x_2318_ = v_offset_2322_;
v_x_2319_ = v_tail_2321_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Level_Canonical_Node_subsumeBy_spec__0___boxed(lean_object* v_x_2326_, lean_object* v_x_2327_){
_start:
{
lean_object* v_res_2328_; 
v_res_2328_ = l_List_foldl___at___00Lean_Level_Canonical_Node_subsumeBy_spec__0(v_x_2326_, v_x_2327_);
lean_dec(v_x_2327_);
lean_dec(v_x_2326_);
return v_res_2328_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_Node_subsumeBy(uint8_t v_same_2329_, lean_object* v_n_u2081_2330_, lean_object* v_n_u2082_2331_){
_start:
{
lean_object* v___y_2333_; lean_object* v_const_2346_; lean_object* v_var_2347_; lean_object* v___x_2348_; uint8_t v___x_2358_; 
v_const_2346_ = lean_ctor_get(v_n_u2081_2330_, 0);
v_var_2347_ = lean_ctor_get(v_n_u2081_2330_, 1);
v___x_2348_ = lean_unsigned_to_nat(0u);
v___x_2358_ = lean_nat_dec_eq(v_const_2346_, v___x_2348_);
if (v___x_2358_ == 0)
{
if (v_same_2329_ == 0)
{
lean_object* v_const_2359_; uint8_t v___x_2360_; 
v_const_2359_ = lean_ctor_get(v_n_u2082_2331_, 0);
v___x_2360_ = lean_nat_dec_lt(v_const_2359_, v_const_2346_);
if (v___x_2360_ == 0)
{
lean_inc(v_var_2347_);
lean_dec_ref(v_n_u2081_2330_);
goto v___jp_2349_;
}
else
{
goto v___jp_2351_;
}
}
else
{
goto v___jp_2351_;
}
}
else
{
v___y_2333_ = v_n_u2081_2330_;
goto v___jp_2332_;
}
v___jp_2332_:
{
if (v_same_2329_ == 0)
{
lean_object* v_var_2334_; uint8_t v___x_2335_; 
v_var_2334_ = lean_ctor_get(v_n_u2082_2331_, 1);
lean_inc(v_var_2334_);
lean_dec_ref(v_n_u2082_2331_);
v___x_2335_ = l_List_isEmpty___redArg(v_var_2334_);
if (v___x_2335_ == 0)
{
lean_object* v_const_2336_; lean_object* v_var_2337_; lean_object* v___x_2339_; uint8_t v_isShared_2340_; uint8_t v_isSharedCheck_2345_; 
v_const_2336_ = lean_ctor_get(v___y_2333_, 0);
v_var_2337_ = lean_ctor_get(v___y_2333_, 1);
v_isSharedCheck_2345_ = !lean_is_exclusive(v___y_2333_);
if (v_isSharedCheck_2345_ == 0)
{
v___x_2339_ = v___y_2333_;
v_isShared_2340_ = v_isSharedCheck_2345_;
goto v_resetjp_2338_;
}
else
{
lean_inc(v_var_2337_);
lean_inc(v_const_2336_);
lean_dec(v___y_2333_);
v___x_2339_ = lean_box(0);
v_isShared_2340_ = v_isSharedCheck_2345_;
goto v_resetjp_2338_;
}
v_resetjp_2338_:
{
lean_object* v___x_2341_; lean_object* v___x_2343_; 
v___x_2341_ = l_Lean_Level_Canonical_subsumeVars(v_var_2337_, v_var_2334_);
if (v_isShared_2340_ == 0)
{
lean_ctor_set(v___x_2339_, 1, v___x_2341_);
v___x_2343_ = v___x_2339_;
goto v_reusejp_2342_;
}
else
{
lean_object* v_reuseFailAlloc_2344_; 
v_reuseFailAlloc_2344_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2344_, 0, v_const_2336_);
lean_ctor_set(v_reuseFailAlloc_2344_, 1, v___x_2341_);
v___x_2343_ = v_reuseFailAlloc_2344_;
goto v_reusejp_2342_;
}
v_reusejp_2342_:
{
return v___x_2343_;
}
}
}
else
{
lean_dec(v_var_2334_);
return v___y_2333_;
}
}
else
{
lean_dec_ref(v_n_u2082_2331_);
return v___y_2333_;
}
}
v___jp_2349_:
{
lean_object* v___x_2350_; 
v___x_2350_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2350_, 0, v___x_2348_);
lean_ctor_set(v___x_2350_, 1, v_var_2347_);
v___y_2333_ = v___x_2350_;
goto v___jp_2332_;
}
v___jp_2351_:
{
lean_object* v_var_2352_; uint8_t v___x_2353_; 
v_var_2352_ = lean_ctor_get(v_n_u2082_2331_, 1);
v___x_2353_ = l_List_isEmpty___redArg(v_var_2352_);
if (v___x_2353_ == 0)
{
lean_object* v___x_2354_; lean_object* v___x_2355_; lean_object* v___x_2356_; uint8_t v___x_2357_; 
v___x_2354_ = l_List_foldl___at___00Lean_Level_Canonical_Node_subsumeBy_spec__0(v___x_2348_, v_var_2352_);
v___x_2355_ = lean_unsigned_to_nat(1u);
v___x_2356_ = lean_nat_add(v___x_2354_, v___x_2355_);
lean_dec(v___x_2354_);
v___x_2357_ = lean_nat_dec_lt(v___x_2356_, v_const_2346_);
lean_dec(v___x_2356_);
if (v___x_2357_ == 0)
{
lean_inc(v_var_2347_);
lean_dec_ref(v_n_u2081_2330_);
goto v___jp_2349_;
}
else
{
v___y_2333_ = v_n_u2081_2330_;
goto v___jp_2332_;
}
}
else
{
v___y_2333_ = v_n_u2081_2330_;
goto v___jp_2332_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_Node_subsumeBy___boxed(lean_object* v_same_2361_, lean_object* v_n_u2081_2362_, lean_object* v_n_u2082_2363_){
_start:
{
uint8_t v_same_boxed_2364_; lean_object* v_res_2365_; 
v_same_boxed_2364_ = lean_unbox(v_same_2361_);
v_res_2365_ = l_Lean_Level_Canonical_Node_subsumeBy(v_same_boxed_2364_, v_n_u2081_2362_, v_n_u2082_2363_);
return v_res_2365_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_Node_subsume(lean_object* v_p_u2081_2366_, lean_object* v_n_u2081_2367_, lean_object* v_p_u2082_2368_, lean_object* v_n_u2082_2369_){
_start:
{
lean_object* v___x_2370_; uint8_t v___x_2371_; 
v___x_2370_ = ((lean_object*)(l_Lean_Level_Canonical_instOrdName___closed__0));
lean_inc(v_p_u2081_2366_);
lean_inc(v_p_u2082_2368_);
v___x_2371_ = l_Lean_Level_Canonical_subset___redArg(v___x_2370_, v_p_u2082_2368_, v_p_u2081_2366_);
if (v___x_2371_ == 0)
{
lean_dec_ref(v_n_u2082_2369_);
lean_dec(v_p_u2082_2368_);
lean_dec(v_p_u2081_2366_);
return v_n_u2081_2367_;
}
else
{
lean_object* v___x_2372_; lean_object* v___x_2373_; uint8_t v___x_2374_; lean_object* v___x_2375_; 
v___x_2372_ = l_List_lengthTR___redArg(v_p_u2081_2366_);
lean_dec(v_p_u2081_2366_);
v___x_2373_ = l_List_lengthTR___redArg(v_p_u2082_2368_);
lean_dec(v_p_u2082_2368_);
v___x_2374_ = lean_nat_dec_eq(v___x_2372_, v___x_2373_);
lean_dec(v___x_2373_);
lean_dec(v___x_2372_);
v___x_2375_ = l_Lean_Level_Canonical_Node_subsumeBy(v___x_2374_, v_n_u2081_2367_, v_n_u2082_2369_);
return v___x_2375_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_minimize_spec__0_spec__0(lean_object* v_p_u2081_2376_, lean_object* v_init_2377_, lean_object* v_x_2378_){
_start:
{
if (lean_obj_tag(v_x_2378_) == 0)
{
lean_object* v_k_2379_; lean_object* v_v_2380_; lean_object* v_l_2381_; lean_object* v_r_2382_; lean_object* v___x_2383_; lean_object* v___x_2384_; 
v_k_2379_ = lean_ctor_get(v_x_2378_, 1);
lean_inc(v_k_2379_);
v_v_2380_ = lean_ctor_get(v_x_2378_, 2);
lean_inc(v_v_2380_);
v_l_2381_ = lean_ctor_get(v_x_2378_, 3);
lean_inc(v_l_2381_);
v_r_2382_ = lean_ctor_get(v_x_2378_, 4);
lean_inc(v_r_2382_);
lean_dec_ref_known(v_x_2378_, 5);
lean_inc_n(v_p_u2081_2376_, 2);
v___x_2383_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_minimize_spec__0_spec__0(v_p_u2081_2376_, v_init_2377_, v_l_2381_);
v___x_2384_ = l_Lean_Level_Canonical_Node_subsume(v_p_u2081_2376_, v___x_2383_, v_k_2379_, v_v_2380_);
v_init_2377_ = v___x_2384_;
v_x_2378_ = v_r_2382_;
goto _start;
}
else
{
lean_dec(v_p_u2081_2376_);
return v_init_2377_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_NormLevel_minimize(lean_object* v_acc_2386_, lean_object* v_p_u2081_2387_, lean_object* v_n_u2081_2388_){
_start:
{
lean_object* v___x_2389_; 
v___x_2389_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_minimize_spec__0_spec__0(v_p_u2081_2387_, v_n_u2081_2388_, v_acc_2386_);
return v___x_2389_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_minimize_spec__0(lean_object* v_p_u2081_2390_, lean_object* v_init_2391_, lean_object* v_t_2392_){
_start:
{
lean_object* v___x_2393_; 
v___x_2393_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_minimize_spec__0_spec__0(v_p_u2081_2390_, v_init_2391_, v_t_2392_);
return v___x_2393_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__0___redArg(lean_object* v_k_2394_, lean_object* v_v_2395_, lean_object* v_t_2396_){
_start:
{
if (lean_obj_tag(v_t_2396_) == 0)
{
lean_object* v_size_2397_; lean_object* v_k_2398_; lean_object* v_v_2399_; lean_object* v_l_2400_; lean_object* v_r_2401_; lean_object* v___x_2403_; uint8_t v_isShared_2404_; uint8_t v_isSharedCheck_2681_; 
v_size_2397_ = lean_ctor_get(v_t_2396_, 0);
v_k_2398_ = lean_ctor_get(v_t_2396_, 1);
v_v_2399_ = lean_ctor_get(v_t_2396_, 2);
v_l_2400_ = lean_ctor_get(v_t_2396_, 3);
v_r_2401_ = lean_ctor_get(v_t_2396_, 4);
v_isSharedCheck_2681_ = !lean_is_exclusive(v_t_2396_);
if (v_isSharedCheck_2681_ == 0)
{
v___x_2403_ = v_t_2396_;
v_isShared_2404_ = v_isSharedCheck_2681_;
goto v_resetjp_2402_;
}
else
{
lean_inc(v_r_2401_);
lean_inc(v_l_2400_);
lean_inc(v_v_2399_);
lean_inc(v_k_2398_);
lean_inc(v_size_2397_);
lean_dec(v_t_2396_);
v___x_2403_ = lean_box(0);
v_isShared_2404_ = v_isSharedCheck_2681_;
goto v_resetjp_2402_;
}
v_resetjp_2402_:
{
uint8_t v___x_2405_; 
v___x_2405_ = l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0(v_k_2394_, v_k_2398_);
switch(v___x_2405_)
{
case 0:
{
lean_object* v_impl_2406_; lean_object* v___x_2407_; 
lean_dec(v_size_2397_);
v_impl_2406_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__0___redArg(v_k_2394_, v_v_2395_, v_l_2400_);
v___x_2407_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_r_2401_) == 0)
{
lean_object* v_size_2408_; lean_object* v_size_2409_; lean_object* v_k_2410_; lean_object* v_v_2411_; lean_object* v_l_2412_; lean_object* v_r_2413_; lean_object* v___x_2414_; lean_object* v___x_2415_; uint8_t v___x_2416_; 
v_size_2408_ = lean_ctor_get(v_r_2401_, 0);
v_size_2409_ = lean_ctor_get(v_impl_2406_, 0);
v_k_2410_ = lean_ctor_get(v_impl_2406_, 1);
v_v_2411_ = lean_ctor_get(v_impl_2406_, 2);
v_l_2412_ = lean_ctor_get(v_impl_2406_, 3);
v_r_2413_ = lean_ctor_get(v_impl_2406_, 4);
lean_inc(v_r_2413_);
v___x_2414_ = lean_unsigned_to_nat(3u);
v___x_2415_ = lean_nat_mul(v___x_2414_, v_size_2408_);
v___x_2416_ = lean_nat_dec_lt(v___x_2415_, v_size_2409_);
lean_dec(v___x_2415_);
if (v___x_2416_ == 0)
{
lean_object* v___x_2417_; lean_object* v___x_2418_; lean_object* v___x_2420_; 
lean_dec(v_r_2413_);
v___x_2417_ = lean_nat_add(v___x_2407_, v_size_2409_);
v___x_2418_ = lean_nat_add(v___x_2417_, v_size_2408_);
lean_dec(v___x_2417_);
if (v_isShared_2404_ == 0)
{
lean_ctor_set(v___x_2403_, 3, v_impl_2406_);
lean_ctor_set(v___x_2403_, 0, v___x_2418_);
v___x_2420_ = v___x_2403_;
goto v_reusejp_2419_;
}
else
{
lean_object* v_reuseFailAlloc_2421_; 
v_reuseFailAlloc_2421_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2421_, 0, v___x_2418_);
lean_ctor_set(v_reuseFailAlloc_2421_, 1, v_k_2398_);
lean_ctor_set(v_reuseFailAlloc_2421_, 2, v_v_2399_);
lean_ctor_set(v_reuseFailAlloc_2421_, 3, v_impl_2406_);
lean_ctor_set(v_reuseFailAlloc_2421_, 4, v_r_2401_);
v___x_2420_ = v_reuseFailAlloc_2421_;
goto v_reusejp_2419_;
}
v_reusejp_2419_:
{
return v___x_2420_;
}
}
else
{
lean_object* v___x_2423_; uint8_t v_isShared_2424_; uint8_t v_isSharedCheck_2487_; 
lean_inc(v_l_2412_);
lean_inc(v_v_2411_);
lean_inc(v_k_2410_);
lean_inc(v_size_2409_);
v_isSharedCheck_2487_ = !lean_is_exclusive(v_impl_2406_);
if (v_isSharedCheck_2487_ == 0)
{
lean_object* v_unused_2488_; lean_object* v_unused_2489_; lean_object* v_unused_2490_; lean_object* v_unused_2491_; lean_object* v_unused_2492_; 
v_unused_2488_ = lean_ctor_get(v_impl_2406_, 4);
lean_dec(v_unused_2488_);
v_unused_2489_ = lean_ctor_get(v_impl_2406_, 3);
lean_dec(v_unused_2489_);
v_unused_2490_ = lean_ctor_get(v_impl_2406_, 2);
lean_dec(v_unused_2490_);
v_unused_2491_ = lean_ctor_get(v_impl_2406_, 1);
lean_dec(v_unused_2491_);
v_unused_2492_ = lean_ctor_get(v_impl_2406_, 0);
lean_dec(v_unused_2492_);
v___x_2423_ = v_impl_2406_;
v_isShared_2424_ = v_isSharedCheck_2487_;
goto v_resetjp_2422_;
}
else
{
lean_dec(v_impl_2406_);
v___x_2423_ = lean_box(0);
v_isShared_2424_ = v_isSharedCheck_2487_;
goto v_resetjp_2422_;
}
v_resetjp_2422_:
{
lean_object* v_size_2425_; lean_object* v_size_2426_; lean_object* v_k_2427_; lean_object* v_v_2428_; lean_object* v_l_2429_; lean_object* v_r_2430_; lean_object* v___x_2431_; lean_object* v___x_2432_; uint8_t v___x_2433_; 
v_size_2425_ = lean_ctor_get(v_l_2412_, 0);
v_size_2426_ = lean_ctor_get(v_r_2413_, 0);
v_k_2427_ = lean_ctor_get(v_r_2413_, 1);
v_v_2428_ = lean_ctor_get(v_r_2413_, 2);
v_l_2429_ = lean_ctor_get(v_r_2413_, 3);
v_r_2430_ = lean_ctor_get(v_r_2413_, 4);
v___x_2431_ = lean_unsigned_to_nat(2u);
v___x_2432_ = lean_nat_mul(v___x_2431_, v_size_2425_);
v___x_2433_ = lean_nat_dec_lt(v_size_2426_, v___x_2432_);
lean_dec(v___x_2432_);
if (v___x_2433_ == 0)
{
lean_object* v___x_2435_; uint8_t v_isShared_2436_; uint8_t v_isSharedCheck_2462_; 
lean_inc(v_r_2430_);
lean_inc(v_l_2429_);
lean_inc(v_v_2428_);
lean_inc(v_k_2427_);
v_isSharedCheck_2462_ = !lean_is_exclusive(v_r_2413_);
if (v_isSharedCheck_2462_ == 0)
{
lean_object* v_unused_2463_; lean_object* v_unused_2464_; lean_object* v_unused_2465_; lean_object* v_unused_2466_; lean_object* v_unused_2467_; 
v_unused_2463_ = lean_ctor_get(v_r_2413_, 4);
lean_dec(v_unused_2463_);
v_unused_2464_ = lean_ctor_get(v_r_2413_, 3);
lean_dec(v_unused_2464_);
v_unused_2465_ = lean_ctor_get(v_r_2413_, 2);
lean_dec(v_unused_2465_);
v_unused_2466_ = lean_ctor_get(v_r_2413_, 1);
lean_dec(v_unused_2466_);
v_unused_2467_ = lean_ctor_get(v_r_2413_, 0);
lean_dec(v_unused_2467_);
v___x_2435_ = v_r_2413_;
v_isShared_2436_ = v_isSharedCheck_2462_;
goto v_resetjp_2434_;
}
else
{
lean_dec(v_r_2413_);
v___x_2435_ = lean_box(0);
v_isShared_2436_ = v_isSharedCheck_2462_;
goto v_resetjp_2434_;
}
v_resetjp_2434_:
{
lean_object* v___x_2437_; lean_object* v___x_2438_; lean_object* v___y_2440_; lean_object* v___y_2441_; lean_object* v___y_2442_; lean_object* v___x_2450_; lean_object* v___y_2452_; 
v___x_2437_ = lean_nat_add(v___x_2407_, v_size_2409_);
lean_dec(v_size_2409_);
v___x_2438_ = lean_nat_add(v___x_2437_, v_size_2408_);
lean_dec(v___x_2437_);
v___x_2450_ = lean_nat_add(v___x_2407_, v_size_2425_);
if (lean_obj_tag(v_l_2429_) == 0)
{
lean_object* v_size_2460_; 
v_size_2460_ = lean_ctor_get(v_l_2429_, 0);
lean_inc(v_size_2460_);
v___y_2452_ = v_size_2460_;
goto v___jp_2451_;
}
else
{
lean_object* v___x_2461_; 
v___x_2461_ = lean_unsigned_to_nat(0u);
v___y_2452_ = v___x_2461_;
goto v___jp_2451_;
}
v___jp_2439_:
{
lean_object* v___x_2443_; lean_object* v___x_2445_; 
v___x_2443_ = lean_nat_add(v___y_2441_, v___y_2442_);
lean_dec(v___y_2442_);
lean_dec(v___y_2441_);
if (v_isShared_2436_ == 0)
{
lean_ctor_set(v___x_2435_, 4, v_r_2401_);
lean_ctor_set(v___x_2435_, 3, v_r_2430_);
lean_ctor_set(v___x_2435_, 2, v_v_2399_);
lean_ctor_set(v___x_2435_, 1, v_k_2398_);
lean_ctor_set(v___x_2435_, 0, v___x_2443_);
v___x_2445_ = v___x_2435_;
goto v_reusejp_2444_;
}
else
{
lean_object* v_reuseFailAlloc_2449_; 
v_reuseFailAlloc_2449_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2449_, 0, v___x_2443_);
lean_ctor_set(v_reuseFailAlloc_2449_, 1, v_k_2398_);
lean_ctor_set(v_reuseFailAlloc_2449_, 2, v_v_2399_);
lean_ctor_set(v_reuseFailAlloc_2449_, 3, v_r_2430_);
lean_ctor_set(v_reuseFailAlloc_2449_, 4, v_r_2401_);
v___x_2445_ = v_reuseFailAlloc_2449_;
goto v_reusejp_2444_;
}
v_reusejp_2444_:
{
lean_object* v___x_2447_; 
if (v_isShared_2424_ == 0)
{
lean_ctor_set(v___x_2423_, 4, v___x_2445_);
lean_ctor_set(v___x_2423_, 3, v___y_2440_);
lean_ctor_set(v___x_2423_, 2, v_v_2428_);
lean_ctor_set(v___x_2423_, 1, v_k_2427_);
lean_ctor_set(v___x_2423_, 0, v___x_2438_);
v___x_2447_ = v___x_2423_;
goto v_reusejp_2446_;
}
else
{
lean_object* v_reuseFailAlloc_2448_; 
v_reuseFailAlloc_2448_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2448_, 0, v___x_2438_);
lean_ctor_set(v_reuseFailAlloc_2448_, 1, v_k_2427_);
lean_ctor_set(v_reuseFailAlloc_2448_, 2, v_v_2428_);
lean_ctor_set(v_reuseFailAlloc_2448_, 3, v___y_2440_);
lean_ctor_set(v_reuseFailAlloc_2448_, 4, v___x_2445_);
v___x_2447_ = v_reuseFailAlloc_2448_;
goto v_reusejp_2446_;
}
v_reusejp_2446_:
{
return v___x_2447_;
}
}
}
v___jp_2451_:
{
lean_object* v___x_2453_; lean_object* v___x_2455_; 
v___x_2453_ = lean_nat_add(v___x_2450_, v___y_2452_);
lean_dec(v___y_2452_);
lean_dec(v___x_2450_);
if (v_isShared_2404_ == 0)
{
lean_ctor_set(v___x_2403_, 4, v_l_2429_);
lean_ctor_set(v___x_2403_, 3, v_l_2412_);
lean_ctor_set(v___x_2403_, 2, v_v_2411_);
lean_ctor_set(v___x_2403_, 1, v_k_2410_);
lean_ctor_set(v___x_2403_, 0, v___x_2453_);
v___x_2455_ = v___x_2403_;
goto v_reusejp_2454_;
}
else
{
lean_object* v_reuseFailAlloc_2459_; 
v_reuseFailAlloc_2459_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2459_, 0, v___x_2453_);
lean_ctor_set(v_reuseFailAlloc_2459_, 1, v_k_2410_);
lean_ctor_set(v_reuseFailAlloc_2459_, 2, v_v_2411_);
lean_ctor_set(v_reuseFailAlloc_2459_, 3, v_l_2412_);
lean_ctor_set(v_reuseFailAlloc_2459_, 4, v_l_2429_);
v___x_2455_ = v_reuseFailAlloc_2459_;
goto v_reusejp_2454_;
}
v_reusejp_2454_:
{
lean_object* v___x_2456_; 
v___x_2456_ = lean_nat_add(v___x_2407_, v_size_2408_);
if (lean_obj_tag(v_r_2430_) == 0)
{
lean_object* v_size_2457_; 
v_size_2457_ = lean_ctor_get(v_r_2430_, 0);
lean_inc(v_size_2457_);
v___y_2440_ = v___x_2455_;
v___y_2441_ = v___x_2456_;
v___y_2442_ = v_size_2457_;
goto v___jp_2439_;
}
else
{
lean_object* v___x_2458_; 
v___x_2458_ = lean_unsigned_to_nat(0u);
v___y_2440_ = v___x_2455_;
v___y_2441_ = v___x_2456_;
v___y_2442_ = v___x_2458_;
goto v___jp_2439_;
}
}
}
}
}
else
{
lean_object* v___x_2468_; lean_object* v___x_2469_; lean_object* v___x_2470_; lean_object* v___x_2471_; lean_object* v___x_2473_; 
lean_del_object(v___x_2403_);
v___x_2468_ = lean_nat_add(v___x_2407_, v_size_2409_);
lean_dec(v_size_2409_);
v___x_2469_ = lean_nat_add(v___x_2468_, v_size_2408_);
lean_dec(v___x_2468_);
v___x_2470_ = lean_nat_add(v___x_2407_, v_size_2408_);
v___x_2471_ = lean_nat_add(v___x_2470_, v_size_2426_);
lean_dec(v___x_2470_);
lean_inc_ref(v_r_2401_);
if (v_isShared_2424_ == 0)
{
lean_ctor_set(v___x_2423_, 4, v_r_2401_);
lean_ctor_set(v___x_2423_, 3, v_r_2413_);
lean_ctor_set(v___x_2423_, 2, v_v_2399_);
lean_ctor_set(v___x_2423_, 1, v_k_2398_);
lean_ctor_set(v___x_2423_, 0, v___x_2471_);
v___x_2473_ = v___x_2423_;
goto v_reusejp_2472_;
}
else
{
lean_object* v_reuseFailAlloc_2486_; 
v_reuseFailAlloc_2486_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2486_, 0, v___x_2471_);
lean_ctor_set(v_reuseFailAlloc_2486_, 1, v_k_2398_);
lean_ctor_set(v_reuseFailAlloc_2486_, 2, v_v_2399_);
lean_ctor_set(v_reuseFailAlloc_2486_, 3, v_r_2413_);
lean_ctor_set(v_reuseFailAlloc_2486_, 4, v_r_2401_);
v___x_2473_ = v_reuseFailAlloc_2486_;
goto v_reusejp_2472_;
}
v_reusejp_2472_:
{
lean_object* v___x_2475_; uint8_t v_isShared_2476_; uint8_t v_isSharedCheck_2480_; 
v_isSharedCheck_2480_ = !lean_is_exclusive(v_r_2401_);
if (v_isSharedCheck_2480_ == 0)
{
lean_object* v_unused_2481_; lean_object* v_unused_2482_; lean_object* v_unused_2483_; lean_object* v_unused_2484_; lean_object* v_unused_2485_; 
v_unused_2481_ = lean_ctor_get(v_r_2401_, 4);
lean_dec(v_unused_2481_);
v_unused_2482_ = lean_ctor_get(v_r_2401_, 3);
lean_dec(v_unused_2482_);
v_unused_2483_ = lean_ctor_get(v_r_2401_, 2);
lean_dec(v_unused_2483_);
v_unused_2484_ = lean_ctor_get(v_r_2401_, 1);
lean_dec(v_unused_2484_);
v_unused_2485_ = lean_ctor_get(v_r_2401_, 0);
lean_dec(v_unused_2485_);
v___x_2475_ = v_r_2401_;
v_isShared_2476_ = v_isSharedCheck_2480_;
goto v_resetjp_2474_;
}
else
{
lean_dec(v_r_2401_);
v___x_2475_ = lean_box(0);
v_isShared_2476_ = v_isSharedCheck_2480_;
goto v_resetjp_2474_;
}
v_resetjp_2474_:
{
lean_object* v___x_2478_; 
if (v_isShared_2476_ == 0)
{
lean_ctor_set(v___x_2475_, 4, v___x_2473_);
lean_ctor_set(v___x_2475_, 3, v_l_2412_);
lean_ctor_set(v___x_2475_, 2, v_v_2411_);
lean_ctor_set(v___x_2475_, 1, v_k_2410_);
lean_ctor_set(v___x_2475_, 0, v___x_2469_);
v___x_2478_ = v___x_2475_;
goto v_reusejp_2477_;
}
else
{
lean_object* v_reuseFailAlloc_2479_; 
v_reuseFailAlloc_2479_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2479_, 0, v___x_2469_);
lean_ctor_set(v_reuseFailAlloc_2479_, 1, v_k_2410_);
lean_ctor_set(v_reuseFailAlloc_2479_, 2, v_v_2411_);
lean_ctor_set(v_reuseFailAlloc_2479_, 3, v_l_2412_);
lean_ctor_set(v_reuseFailAlloc_2479_, 4, v___x_2473_);
v___x_2478_ = v_reuseFailAlloc_2479_;
goto v_reusejp_2477_;
}
v_reusejp_2477_:
{
return v___x_2478_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_2493_; 
v_l_2493_ = lean_ctor_get(v_impl_2406_, 3);
if (lean_obj_tag(v_l_2493_) == 0)
{
lean_object* v_r_2494_; lean_object* v_k_2495_; lean_object* v_v_2496_; lean_object* v___x_2498_; uint8_t v_isShared_2499_; uint8_t v_isSharedCheck_2507_; 
lean_inc_ref(v_l_2493_);
v_r_2494_ = lean_ctor_get(v_impl_2406_, 4);
v_k_2495_ = lean_ctor_get(v_impl_2406_, 1);
v_v_2496_ = lean_ctor_get(v_impl_2406_, 2);
v_isSharedCheck_2507_ = !lean_is_exclusive(v_impl_2406_);
if (v_isSharedCheck_2507_ == 0)
{
lean_object* v_unused_2508_; lean_object* v_unused_2509_; 
v_unused_2508_ = lean_ctor_get(v_impl_2406_, 3);
lean_dec(v_unused_2508_);
v_unused_2509_ = lean_ctor_get(v_impl_2406_, 0);
lean_dec(v_unused_2509_);
v___x_2498_ = v_impl_2406_;
v_isShared_2499_ = v_isSharedCheck_2507_;
goto v_resetjp_2497_;
}
else
{
lean_inc(v_r_2494_);
lean_inc(v_v_2496_);
lean_inc(v_k_2495_);
lean_dec(v_impl_2406_);
v___x_2498_ = lean_box(0);
v_isShared_2499_ = v_isSharedCheck_2507_;
goto v_resetjp_2497_;
}
v_resetjp_2497_:
{
lean_object* v___x_2500_; lean_object* v___x_2502_; 
v___x_2500_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_2494_);
if (v_isShared_2499_ == 0)
{
lean_ctor_set(v___x_2498_, 3, v_r_2494_);
lean_ctor_set(v___x_2498_, 2, v_v_2399_);
lean_ctor_set(v___x_2498_, 1, v_k_2398_);
lean_ctor_set(v___x_2498_, 0, v___x_2407_);
v___x_2502_ = v___x_2498_;
goto v_reusejp_2501_;
}
else
{
lean_object* v_reuseFailAlloc_2506_; 
v_reuseFailAlloc_2506_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2506_, 0, v___x_2407_);
lean_ctor_set(v_reuseFailAlloc_2506_, 1, v_k_2398_);
lean_ctor_set(v_reuseFailAlloc_2506_, 2, v_v_2399_);
lean_ctor_set(v_reuseFailAlloc_2506_, 3, v_r_2494_);
lean_ctor_set(v_reuseFailAlloc_2506_, 4, v_r_2494_);
v___x_2502_ = v_reuseFailAlloc_2506_;
goto v_reusejp_2501_;
}
v_reusejp_2501_:
{
lean_object* v___x_2504_; 
if (v_isShared_2404_ == 0)
{
lean_ctor_set(v___x_2403_, 4, v___x_2502_);
lean_ctor_set(v___x_2403_, 3, v_l_2493_);
lean_ctor_set(v___x_2403_, 2, v_v_2496_);
lean_ctor_set(v___x_2403_, 1, v_k_2495_);
lean_ctor_set(v___x_2403_, 0, v___x_2500_);
v___x_2504_ = v___x_2403_;
goto v_reusejp_2503_;
}
else
{
lean_object* v_reuseFailAlloc_2505_; 
v_reuseFailAlloc_2505_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2505_, 0, v___x_2500_);
lean_ctor_set(v_reuseFailAlloc_2505_, 1, v_k_2495_);
lean_ctor_set(v_reuseFailAlloc_2505_, 2, v_v_2496_);
lean_ctor_set(v_reuseFailAlloc_2505_, 3, v_l_2493_);
lean_ctor_set(v_reuseFailAlloc_2505_, 4, v___x_2502_);
v___x_2504_ = v_reuseFailAlloc_2505_;
goto v_reusejp_2503_;
}
v_reusejp_2503_:
{
return v___x_2504_;
}
}
}
}
else
{
lean_object* v_r_2510_; 
v_r_2510_ = lean_ctor_get(v_impl_2406_, 4);
lean_inc(v_r_2510_);
if (lean_obj_tag(v_r_2510_) == 0)
{
lean_object* v_k_2511_; lean_object* v_v_2512_; lean_object* v___x_2514_; uint8_t v_isShared_2515_; uint8_t v_isSharedCheck_2535_; 
lean_inc(v_l_2493_);
v_k_2511_ = lean_ctor_get(v_impl_2406_, 1);
v_v_2512_ = lean_ctor_get(v_impl_2406_, 2);
v_isSharedCheck_2535_ = !lean_is_exclusive(v_impl_2406_);
if (v_isSharedCheck_2535_ == 0)
{
lean_object* v_unused_2536_; lean_object* v_unused_2537_; lean_object* v_unused_2538_; 
v_unused_2536_ = lean_ctor_get(v_impl_2406_, 4);
lean_dec(v_unused_2536_);
v_unused_2537_ = lean_ctor_get(v_impl_2406_, 3);
lean_dec(v_unused_2537_);
v_unused_2538_ = lean_ctor_get(v_impl_2406_, 0);
lean_dec(v_unused_2538_);
v___x_2514_ = v_impl_2406_;
v_isShared_2515_ = v_isSharedCheck_2535_;
goto v_resetjp_2513_;
}
else
{
lean_inc(v_v_2512_);
lean_inc(v_k_2511_);
lean_dec(v_impl_2406_);
v___x_2514_ = lean_box(0);
v_isShared_2515_ = v_isSharedCheck_2535_;
goto v_resetjp_2513_;
}
v_resetjp_2513_:
{
lean_object* v_k_2516_; lean_object* v_v_2517_; lean_object* v___x_2519_; uint8_t v_isShared_2520_; uint8_t v_isSharedCheck_2531_; 
v_k_2516_ = lean_ctor_get(v_r_2510_, 1);
v_v_2517_ = lean_ctor_get(v_r_2510_, 2);
v_isSharedCheck_2531_ = !lean_is_exclusive(v_r_2510_);
if (v_isSharedCheck_2531_ == 0)
{
lean_object* v_unused_2532_; lean_object* v_unused_2533_; lean_object* v_unused_2534_; 
v_unused_2532_ = lean_ctor_get(v_r_2510_, 4);
lean_dec(v_unused_2532_);
v_unused_2533_ = lean_ctor_get(v_r_2510_, 3);
lean_dec(v_unused_2533_);
v_unused_2534_ = lean_ctor_get(v_r_2510_, 0);
lean_dec(v_unused_2534_);
v___x_2519_ = v_r_2510_;
v_isShared_2520_ = v_isSharedCheck_2531_;
goto v_resetjp_2518_;
}
else
{
lean_inc(v_v_2517_);
lean_inc(v_k_2516_);
lean_dec(v_r_2510_);
v___x_2519_ = lean_box(0);
v_isShared_2520_ = v_isSharedCheck_2531_;
goto v_resetjp_2518_;
}
v_resetjp_2518_:
{
lean_object* v___x_2521_; lean_object* v___x_2523_; 
v___x_2521_ = lean_unsigned_to_nat(3u);
if (v_isShared_2520_ == 0)
{
lean_ctor_set(v___x_2519_, 4, v_l_2493_);
lean_ctor_set(v___x_2519_, 3, v_l_2493_);
lean_ctor_set(v___x_2519_, 2, v_v_2512_);
lean_ctor_set(v___x_2519_, 1, v_k_2511_);
lean_ctor_set(v___x_2519_, 0, v___x_2407_);
v___x_2523_ = v___x_2519_;
goto v_reusejp_2522_;
}
else
{
lean_object* v_reuseFailAlloc_2530_; 
v_reuseFailAlloc_2530_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2530_, 0, v___x_2407_);
lean_ctor_set(v_reuseFailAlloc_2530_, 1, v_k_2511_);
lean_ctor_set(v_reuseFailAlloc_2530_, 2, v_v_2512_);
lean_ctor_set(v_reuseFailAlloc_2530_, 3, v_l_2493_);
lean_ctor_set(v_reuseFailAlloc_2530_, 4, v_l_2493_);
v___x_2523_ = v_reuseFailAlloc_2530_;
goto v_reusejp_2522_;
}
v_reusejp_2522_:
{
lean_object* v___x_2525_; 
if (v_isShared_2515_ == 0)
{
lean_ctor_set(v___x_2514_, 4, v_l_2493_);
lean_ctor_set(v___x_2514_, 2, v_v_2399_);
lean_ctor_set(v___x_2514_, 1, v_k_2398_);
lean_ctor_set(v___x_2514_, 0, v___x_2407_);
v___x_2525_ = v___x_2514_;
goto v_reusejp_2524_;
}
else
{
lean_object* v_reuseFailAlloc_2529_; 
v_reuseFailAlloc_2529_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2529_, 0, v___x_2407_);
lean_ctor_set(v_reuseFailAlloc_2529_, 1, v_k_2398_);
lean_ctor_set(v_reuseFailAlloc_2529_, 2, v_v_2399_);
lean_ctor_set(v_reuseFailAlloc_2529_, 3, v_l_2493_);
lean_ctor_set(v_reuseFailAlloc_2529_, 4, v_l_2493_);
v___x_2525_ = v_reuseFailAlloc_2529_;
goto v_reusejp_2524_;
}
v_reusejp_2524_:
{
lean_object* v___x_2527_; 
if (v_isShared_2404_ == 0)
{
lean_ctor_set(v___x_2403_, 4, v___x_2525_);
lean_ctor_set(v___x_2403_, 3, v___x_2523_);
lean_ctor_set(v___x_2403_, 2, v_v_2517_);
lean_ctor_set(v___x_2403_, 1, v_k_2516_);
lean_ctor_set(v___x_2403_, 0, v___x_2521_);
v___x_2527_ = v___x_2403_;
goto v_reusejp_2526_;
}
else
{
lean_object* v_reuseFailAlloc_2528_; 
v_reuseFailAlloc_2528_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2528_, 0, v___x_2521_);
lean_ctor_set(v_reuseFailAlloc_2528_, 1, v_k_2516_);
lean_ctor_set(v_reuseFailAlloc_2528_, 2, v_v_2517_);
lean_ctor_set(v_reuseFailAlloc_2528_, 3, v___x_2523_);
lean_ctor_set(v_reuseFailAlloc_2528_, 4, v___x_2525_);
v___x_2527_ = v_reuseFailAlloc_2528_;
goto v_reusejp_2526_;
}
v_reusejp_2526_:
{
return v___x_2527_;
}
}
}
}
}
}
else
{
lean_object* v___x_2539_; lean_object* v___x_2541_; 
v___x_2539_ = lean_unsigned_to_nat(2u);
if (v_isShared_2404_ == 0)
{
lean_ctor_set(v___x_2403_, 4, v_r_2510_);
lean_ctor_set(v___x_2403_, 3, v_impl_2406_);
lean_ctor_set(v___x_2403_, 0, v___x_2539_);
v___x_2541_ = v___x_2403_;
goto v_reusejp_2540_;
}
else
{
lean_object* v_reuseFailAlloc_2542_; 
v_reuseFailAlloc_2542_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2542_, 0, v___x_2539_);
lean_ctor_set(v_reuseFailAlloc_2542_, 1, v_k_2398_);
lean_ctor_set(v_reuseFailAlloc_2542_, 2, v_v_2399_);
lean_ctor_set(v_reuseFailAlloc_2542_, 3, v_impl_2406_);
lean_ctor_set(v_reuseFailAlloc_2542_, 4, v_r_2510_);
v___x_2541_ = v_reuseFailAlloc_2542_;
goto v_reusejp_2540_;
}
v_reusejp_2540_:
{
return v___x_2541_;
}
}
}
}
}
case 1:
{
lean_object* v___x_2544_; 
lean_dec(v_v_2399_);
lean_dec(v_k_2398_);
if (v_isShared_2404_ == 0)
{
lean_ctor_set(v___x_2403_, 2, v_v_2395_);
lean_ctor_set(v___x_2403_, 1, v_k_2394_);
v___x_2544_ = v___x_2403_;
goto v_reusejp_2543_;
}
else
{
lean_object* v_reuseFailAlloc_2545_; 
v_reuseFailAlloc_2545_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2545_, 0, v_size_2397_);
lean_ctor_set(v_reuseFailAlloc_2545_, 1, v_k_2394_);
lean_ctor_set(v_reuseFailAlloc_2545_, 2, v_v_2395_);
lean_ctor_set(v_reuseFailAlloc_2545_, 3, v_l_2400_);
lean_ctor_set(v_reuseFailAlloc_2545_, 4, v_r_2401_);
v___x_2544_ = v_reuseFailAlloc_2545_;
goto v_reusejp_2543_;
}
v_reusejp_2543_:
{
return v___x_2544_;
}
}
default: 
{
lean_object* v_impl_2546_; lean_object* v___x_2547_; 
lean_dec(v_size_2397_);
v_impl_2546_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__0___redArg(v_k_2394_, v_v_2395_, v_r_2401_);
v___x_2547_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_l_2400_) == 0)
{
lean_object* v_size_2548_; lean_object* v_size_2549_; lean_object* v_k_2550_; lean_object* v_v_2551_; lean_object* v_l_2552_; lean_object* v_r_2553_; lean_object* v___x_2554_; lean_object* v___x_2555_; uint8_t v___x_2556_; 
v_size_2548_ = lean_ctor_get(v_l_2400_, 0);
v_size_2549_ = lean_ctor_get(v_impl_2546_, 0);
v_k_2550_ = lean_ctor_get(v_impl_2546_, 1);
v_v_2551_ = lean_ctor_get(v_impl_2546_, 2);
v_l_2552_ = lean_ctor_get(v_impl_2546_, 3);
lean_inc(v_l_2552_);
v_r_2553_ = lean_ctor_get(v_impl_2546_, 4);
v___x_2554_ = lean_unsigned_to_nat(3u);
v___x_2555_ = lean_nat_mul(v___x_2554_, v_size_2548_);
v___x_2556_ = lean_nat_dec_lt(v___x_2555_, v_size_2549_);
lean_dec(v___x_2555_);
if (v___x_2556_ == 0)
{
lean_object* v___x_2557_; lean_object* v___x_2558_; lean_object* v___x_2560_; 
lean_dec(v_l_2552_);
v___x_2557_ = lean_nat_add(v___x_2547_, v_size_2548_);
v___x_2558_ = lean_nat_add(v___x_2557_, v_size_2549_);
lean_dec(v___x_2557_);
if (v_isShared_2404_ == 0)
{
lean_ctor_set(v___x_2403_, 4, v_impl_2546_);
lean_ctor_set(v___x_2403_, 0, v___x_2558_);
v___x_2560_ = v___x_2403_;
goto v_reusejp_2559_;
}
else
{
lean_object* v_reuseFailAlloc_2561_; 
v_reuseFailAlloc_2561_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2561_, 0, v___x_2558_);
lean_ctor_set(v_reuseFailAlloc_2561_, 1, v_k_2398_);
lean_ctor_set(v_reuseFailAlloc_2561_, 2, v_v_2399_);
lean_ctor_set(v_reuseFailAlloc_2561_, 3, v_l_2400_);
lean_ctor_set(v_reuseFailAlloc_2561_, 4, v_impl_2546_);
v___x_2560_ = v_reuseFailAlloc_2561_;
goto v_reusejp_2559_;
}
v_reusejp_2559_:
{
return v___x_2560_;
}
}
else
{
lean_object* v___x_2563_; uint8_t v_isShared_2564_; uint8_t v_isSharedCheck_2625_; 
lean_inc(v_r_2553_);
lean_inc(v_v_2551_);
lean_inc(v_k_2550_);
lean_inc(v_size_2549_);
v_isSharedCheck_2625_ = !lean_is_exclusive(v_impl_2546_);
if (v_isSharedCheck_2625_ == 0)
{
lean_object* v_unused_2626_; lean_object* v_unused_2627_; lean_object* v_unused_2628_; lean_object* v_unused_2629_; lean_object* v_unused_2630_; 
v_unused_2626_ = lean_ctor_get(v_impl_2546_, 4);
lean_dec(v_unused_2626_);
v_unused_2627_ = lean_ctor_get(v_impl_2546_, 3);
lean_dec(v_unused_2627_);
v_unused_2628_ = lean_ctor_get(v_impl_2546_, 2);
lean_dec(v_unused_2628_);
v_unused_2629_ = lean_ctor_get(v_impl_2546_, 1);
lean_dec(v_unused_2629_);
v_unused_2630_ = lean_ctor_get(v_impl_2546_, 0);
lean_dec(v_unused_2630_);
v___x_2563_ = v_impl_2546_;
v_isShared_2564_ = v_isSharedCheck_2625_;
goto v_resetjp_2562_;
}
else
{
lean_dec(v_impl_2546_);
v___x_2563_ = lean_box(0);
v_isShared_2564_ = v_isSharedCheck_2625_;
goto v_resetjp_2562_;
}
v_resetjp_2562_:
{
lean_object* v_size_2565_; lean_object* v_k_2566_; lean_object* v_v_2567_; lean_object* v_l_2568_; lean_object* v_r_2569_; lean_object* v_size_2570_; lean_object* v___x_2571_; lean_object* v___x_2572_; uint8_t v___x_2573_; 
v_size_2565_ = lean_ctor_get(v_l_2552_, 0);
v_k_2566_ = lean_ctor_get(v_l_2552_, 1);
v_v_2567_ = lean_ctor_get(v_l_2552_, 2);
v_l_2568_ = lean_ctor_get(v_l_2552_, 3);
v_r_2569_ = lean_ctor_get(v_l_2552_, 4);
v_size_2570_ = lean_ctor_get(v_r_2553_, 0);
v___x_2571_ = lean_unsigned_to_nat(2u);
v___x_2572_ = lean_nat_mul(v___x_2571_, v_size_2570_);
v___x_2573_ = lean_nat_dec_lt(v_size_2565_, v___x_2572_);
lean_dec(v___x_2572_);
if (v___x_2573_ == 0)
{
lean_object* v___x_2575_; uint8_t v_isShared_2576_; uint8_t v_isSharedCheck_2601_; 
lean_inc(v_r_2569_);
lean_inc(v_l_2568_);
lean_inc(v_v_2567_);
lean_inc(v_k_2566_);
v_isSharedCheck_2601_ = !lean_is_exclusive(v_l_2552_);
if (v_isSharedCheck_2601_ == 0)
{
lean_object* v_unused_2602_; lean_object* v_unused_2603_; lean_object* v_unused_2604_; lean_object* v_unused_2605_; lean_object* v_unused_2606_; 
v_unused_2602_ = lean_ctor_get(v_l_2552_, 4);
lean_dec(v_unused_2602_);
v_unused_2603_ = lean_ctor_get(v_l_2552_, 3);
lean_dec(v_unused_2603_);
v_unused_2604_ = lean_ctor_get(v_l_2552_, 2);
lean_dec(v_unused_2604_);
v_unused_2605_ = lean_ctor_get(v_l_2552_, 1);
lean_dec(v_unused_2605_);
v_unused_2606_ = lean_ctor_get(v_l_2552_, 0);
lean_dec(v_unused_2606_);
v___x_2575_ = v_l_2552_;
v_isShared_2576_ = v_isSharedCheck_2601_;
goto v_resetjp_2574_;
}
else
{
lean_dec(v_l_2552_);
v___x_2575_ = lean_box(0);
v_isShared_2576_ = v_isSharedCheck_2601_;
goto v_resetjp_2574_;
}
v_resetjp_2574_:
{
lean_object* v___x_2577_; lean_object* v___x_2578_; lean_object* v___y_2580_; lean_object* v___y_2581_; lean_object* v___y_2582_; lean_object* v___y_2591_; 
v___x_2577_ = lean_nat_add(v___x_2547_, v_size_2548_);
v___x_2578_ = lean_nat_add(v___x_2577_, v_size_2549_);
lean_dec(v_size_2549_);
if (lean_obj_tag(v_l_2568_) == 0)
{
lean_object* v_size_2599_; 
v_size_2599_ = lean_ctor_get(v_l_2568_, 0);
lean_inc(v_size_2599_);
v___y_2591_ = v_size_2599_;
goto v___jp_2590_;
}
else
{
lean_object* v___x_2600_; 
v___x_2600_ = lean_unsigned_to_nat(0u);
v___y_2591_ = v___x_2600_;
goto v___jp_2590_;
}
v___jp_2579_:
{
lean_object* v___x_2583_; lean_object* v___x_2585_; 
v___x_2583_ = lean_nat_add(v___y_2581_, v___y_2582_);
lean_dec(v___y_2582_);
lean_dec(v___y_2581_);
if (v_isShared_2576_ == 0)
{
lean_ctor_set(v___x_2575_, 4, v_r_2553_);
lean_ctor_set(v___x_2575_, 3, v_r_2569_);
lean_ctor_set(v___x_2575_, 2, v_v_2551_);
lean_ctor_set(v___x_2575_, 1, v_k_2550_);
lean_ctor_set(v___x_2575_, 0, v___x_2583_);
v___x_2585_ = v___x_2575_;
goto v_reusejp_2584_;
}
else
{
lean_object* v_reuseFailAlloc_2589_; 
v_reuseFailAlloc_2589_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2589_, 0, v___x_2583_);
lean_ctor_set(v_reuseFailAlloc_2589_, 1, v_k_2550_);
lean_ctor_set(v_reuseFailAlloc_2589_, 2, v_v_2551_);
lean_ctor_set(v_reuseFailAlloc_2589_, 3, v_r_2569_);
lean_ctor_set(v_reuseFailAlloc_2589_, 4, v_r_2553_);
v___x_2585_ = v_reuseFailAlloc_2589_;
goto v_reusejp_2584_;
}
v_reusejp_2584_:
{
lean_object* v___x_2587_; 
if (v_isShared_2564_ == 0)
{
lean_ctor_set(v___x_2563_, 4, v___x_2585_);
lean_ctor_set(v___x_2563_, 3, v___y_2580_);
lean_ctor_set(v___x_2563_, 2, v_v_2567_);
lean_ctor_set(v___x_2563_, 1, v_k_2566_);
lean_ctor_set(v___x_2563_, 0, v___x_2578_);
v___x_2587_ = v___x_2563_;
goto v_reusejp_2586_;
}
else
{
lean_object* v_reuseFailAlloc_2588_; 
v_reuseFailAlloc_2588_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2588_, 0, v___x_2578_);
lean_ctor_set(v_reuseFailAlloc_2588_, 1, v_k_2566_);
lean_ctor_set(v_reuseFailAlloc_2588_, 2, v_v_2567_);
lean_ctor_set(v_reuseFailAlloc_2588_, 3, v___y_2580_);
lean_ctor_set(v_reuseFailAlloc_2588_, 4, v___x_2585_);
v___x_2587_ = v_reuseFailAlloc_2588_;
goto v_reusejp_2586_;
}
v_reusejp_2586_:
{
return v___x_2587_;
}
}
}
v___jp_2590_:
{
lean_object* v___x_2592_; lean_object* v___x_2594_; 
v___x_2592_ = lean_nat_add(v___x_2577_, v___y_2591_);
lean_dec(v___y_2591_);
lean_dec(v___x_2577_);
if (v_isShared_2404_ == 0)
{
lean_ctor_set(v___x_2403_, 4, v_l_2568_);
lean_ctor_set(v___x_2403_, 0, v___x_2592_);
v___x_2594_ = v___x_2403_;
goto v_reusejp_2593_;
}
else
{
lean_object* v_reuseFailAlloc_2598_; 
v_reuseFailAlloc_2598_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2598_, 0, v___x_2592_);
lean_ctor_set(v_reuseFailAlloc_2598_, 1, v_k_2398_);
lean_ctor_set(v_reuseFailAlloc_2598_, 2, v_v_2399_);
lean_ctor_set(v_reuseFailAlloc_2598_, 3, v_l_2400_);
lean_ctor_set(v_reuseFailAlloc_2598_, 4, v_l_2568_);
v___x_2594_ = v_reuseFailAlloc_2598_;
goto v_reusejp_2593_;
}
v_reusejp_2593_:
{
lean_object* v___x_2595_; 
v___x_2595_ = lean_nat_add(v___x_2547_, v_size_2570_);
if (lean_obj_tag(v_r_2569_) == 0)
{
lean_object* v_size_2596_; 
v_size_2596_ = lean_ctor_get(v_r_2569_, 0);
lean_inc(v_size_2596_);
v___y_2580_ = v___x_2594_;
v___y_2581_ = v___x_2595_;
v___y_2582_ = v_size_2596_;
goto v___jp_2579_;
}
else
{
lean_object* v___x_2597_; 
v___x_2597_ = lean_unsigned_to_nat(0u);
v___y_2580_ = v___x_2594_;
v___y_2581_ = v___x_2595_;
v___y_2582_ = v___x_2597_;
goto v___jp_2579_;
}
}
}
}
}
else
{
lean_object* v___x_2607_; lean_object* v___x_2608_; lean_object* v___x_2609_; lean_object* v___x_2611_; 
lean_del_object(v___x_2403_);
v___x_2607_ = lean_nat_add(v___x_2547_, v_size_2548_);
v___x_2608_ = lean_nat_add(v___x_2607_, v_size_2549_);
lean_dec(v_size_2549_);
v___x_2609_ = lean_nat_add(v___x_2607_, v_size_2565_);
lean_dec(v___x_2607_);
lean_inc_ref(v_l_2400_);
if (v_isShared_2564_ == 0)
{
lean_ctor_set(v___x_2563_, 4, v_l_2552_);
lean_ctor_set(v___x_2563_, 3, v_l_2400_);
lean_ctor_set(v___x_2563_, 2, v_v_2399_);
lean_ctor_set(v___x_2563_, 1, v_k_2398_);
lean_ctor_set(v___x_2563_, 0, v___x_2609_);
v___x_2611_ = v___x_2563_;
goto v_reusejp_2610_;
}
else
{
lean_object* v_reuseFailAlloc_2624_; 
v_reuseFailAlloc_2624_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2624_, 0, v___x_2609_);
lean_ctor_set(v_reuseFailAlloc_2624_, 1, v_k_2398_);
lean_ctor_set(v_reuseFailAlloc_2624_, 2, v_v_2399_);
lean_ctor_set(v_reuseFailAlloc_2624_, 3, v_l_2400_);
lean_ctor_set(v_reuseFailAlloc_2624_, 4, v_l_2552_);
v___x_2611_ = v_reuseFailAlloc_2624_;
goto v_reusejp_2610_;
}
v_reusejp_2610_:
{
lean_object* v___x_2613_; uint8_t v_isShared_2614_; uint8_t v_isSharedCheck_2618_; 
v_isSharedCheck_2618_ = !lean_is_exclusive(v_l_2400_);
if (v_isSharedCheck_2618_ == 0)
{
lean_object* v_unused_2619_; lean_object* v_unused_2620_; lean_object* v_unused_2621_; lean_object* v_unused_2622_; lean_object* v_unused_2623_; 
v_unused_2619_ = lean_ctor_get(v_l_2400_, 4);
lean_dec(v_unused_2619_);
v_unused_2620_ = lean_ctor_get(v_l_2400_, 3);
lean_dec(v_unused_2620_);
v_unused_2621_ = lean_ctor_get(v_l_2400_, 2);
lean_dec(v_unused_2621_);
v_unused_2622_ = lean_ctor_get(v_l_2400_, 1);
lean_dec(v_unused_2622_);
v_unused_2623_ = lean_ctor_get(v_l_2400_, 0);
lean_dec(v_unused_2623_);
v___x_2613_ = v_l_2400_;
v_isShared_2614_ = v_isSharedCheck_2618_;
goto v_resetjp_2612_;
}
else
{
lean_dec(v_l_2400_);
v___x_2613_ = lean_box(0);
v_isShared_2614_ = v_isSharedCheck_2618_;
goto v_resetjp_2612_;
}
v_resetjp_2612_:
{
lean_object* v___x_2616_; 
if (v_isShared_2614_ == 0)
{
lean_ctor_set(v___x_2613_, 4, v_r_2553_);
lean_ctor_set(v___x_2613_, 3, v___x_2611_);
lean_ctor_set(v___x_2613_, 2, v_v_2551_);
lean_ctor_set(v___x_2613_, 1, v_k_2550_);
lean_ctor_set(v___x_2613_, 0, v___x_2608_);
v___x_2616_ = v___x_2613_;
goto v_reusejp_2615_;
}
else
{
lean_object* v_reuseFailAlloc_2617_; 
v_reuseFailAlloc_2617_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2617_, 0, v___x_2608_);
lean_ctor_set(v_reuseFailAlloc_2617_, 1, v_k_2550_);
lean_ctor_set(v_reuseFailAlloc_2617_, 2, v_v_2551_);
lean_ctor_set(v_reuseFailAlloc_2617_, 3, v___x_2611_);
lean_ctor_set(v_reuseFailAlloc_2617_, 4, v_r_2553_);
v___x_2616_ = v_reuseFailAlloc_2617_;
goto v_reusejp_2615_;
}
v_reusejp_2615_:
{
return v___x_2616_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_2631_; 
v_l_2631_ = lean_ctor_get(v_impl_2546_, 3);
lean_inc(v_l_2631_);
if (lean_obj_tag(v_l_2631_) == 0)
{
lean_object* v_r_2632_; lean_object* v_k_2633_; lean_object* v_v_2634_; lean_object* v___x_2636_; uint8_t v_isShared_2637_; uint8_t v_isSharedCheck_2657_; 
v_r_2632_ = lean_ctor_get(v_impl_2546_, 4);
v_k_2633_ = lean_ctor_get(v_impl_2546_, 1);
v_v_2634_ = lean_ctor_get(v_impl_2546_, 2);
v_isSharedCheck_2657_ = !lean_is_exclusive(v_impl_2546_);
if (v_isSharedCheck_2657_ == 0)
{
lean_object* v_unused_2658_; lean_object* v_unused_2659_; 
v_unused_2658_ = lean_ctor_get(v_impl_2546_, 3);
lean_dec(v_unused_2658_);
v_unused_2659_ = lean_ctor_get(v_impl_2546_, 0);
lean_dec(v_unused_2659_);
v___x_2636_ = v_impl_2546_;
v_isShared_2637_ = v_isSharedCheck_2657_;
goto v_resetjp_2635_;
}
else
{
lean_inc(v_r_2632_);
lean_inc(v_v_2634_);
lean_inc(v_k_2633_);
lean_dec(v_impl_2546_);
v___x_2636_ = lean_box(0);
v_isShared_2637_ = v_isSharedCheck_2657_;
goto v_resetjp_2635_;
}
v_resetjp_2635_:
{
lean_object* v_k_2638_; lean_object* v_v_2639_; lean_object* v___x_2641_; uint8_t v_isShared_2642_; uint8_t v_isSharedCheck_2653_; 
v_k_2638_ = lean_ctor_get(v_l_2631_, 1);
v_v_2639_ = lean_ctor_get(v_l_2631_, 2);
v_isSharedCheck_2653_ = !lean_is_exclusive(v_l_2631_);
if (v_isSharedCheck_2653_ == 0)
{
lean_object* v_unused_2654_; lean_object* v_unused_2655_; lean_object* v_unused_2656_; 
v_unused_2654_ = lean_ctor_get(v_l_2631_, 4);
lean_dec(v_unused_2654_);
v_unused_2655_ = lean_ctor_get(v_l_2631_, 3);
lean_dec(v_unused_2655_);
v_unused_2656_ = lean_ctor_get(v_l_2631_, 0);
lean_dec(v_unused_2656_);
v___x_2641_ = v_l_2631_;
v_isShared_2642_ = v_isSharedCheck_2653_;
goto v_resetjp_2640_;
}
else
{
lean_inc(v_v_2639_);
lean_inc(v_k_2638_);
lean_dec(v_l_2631_);
v___x_2641_ = lean_box(0);
v_isShared_2642_ = v_isSharedCheck_2653_;
goto v_resetjp_2640_;
}
v_resetjp_2640_:
{
lean_object* v___x_2643_; lean_object* v___x_2645_; 
v___x_2643_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_2632_, 2);
if (v_isShared_2642_ == 0)
{
lean_ctor_set(v___x_2641_, 4, v_r_2632_);
lean_ctor_set(v___x_2641_, 3, v_r_2632_);
lean_ctor_set(v___x_2641_, 2, v_v_2399_);
lean_ctor_set(v___x_2641_, 1, v_k_2398_);
lean_ctor_set(v___x_2641_, 0, v___x_2547_);
v___x_2645_ = v___x_2641_;
goto v_reusejp_2644_;
}
else
{
lean_object* v_reuseFailAlloc_2652_; 
v_reuseFailAlloc_2652_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2652_, 0, v___x_2547_);
lean_ctor_set(v_reuseFailAlloc_2652_, 1, v_k_2398_);
lean_ctor_set(v_reuseFailAlloc_2652_, 2, v_v_2399_);
lean_ctor_set(v_reuseFailAlloc_2652_, 3, v_r_2632_);
lean_ctor_set(v_reuseFailAlloc_2652_, 4, v_r_2632_);
v___x_2645_ = v_reuseFailAlloc_2652_;
goto v_reusejp_2644_;
}
v_reusejp_2644_:
{
lean_object* v___x_2647_; 
lean_inc(v_r_2632_);
if (v_isShared_2637_ == 0)
{
lean_ctor_set(v___x_2636_, 3, v_r_2632_);
lean_ctor_set(v___x_2636_, 0, v___x_2547_);
v___x_2647_ = v___x_2636_;
goto v_reusejp_2646_;
}
else
{
lean_object* v_reuseFailAlloc_2651_; 
v_reuseFailAlloc_2651_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2651_, 0, v___x_2547_);
lean_ctor_set(v_reuseFailAlloc_2651_, 1, v_k_2633_);
lean_ctor_set(v_reuseFailAlloc_2651_, 2, v_v_2634_);
lean_ctor_set(v_reuseFailAlloc_2651_, 3, v_r_2632_);
lean_ctor_set(v_reuseFailAlloc_2651_, 4, v_r_2632_);
v___x_2647_ = v_reuseFailAlloc_2651_;
goto v_reusejp_2646_;
}
v_reusejp_2646_:
{
lean_object* v___x_2649_; 
if (v_isShared_2404_ == 0)
{
lean_ctor_set(v___x_2403_, 4, v___x_2647_);
lean_ctor_set(v___x_2403_, 3, v___x_2645_);
lean_ctor_set(v___x_2403_, 2, v_v_2639_);
lean_ctor_set(v___x_2403_, 1, v_k_2638_);
lean_ctor_set(v___x_2403_, 0, v___x_2643_);
v___x_2649_ = v___x_2403_;
goto v_reusejp_2648_;
}
else
{
lean_object* v_reuseFailAlloc_2650_; 
v_reuseFailAlloc_2650_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2650_, 0, v___x_2643_);
lean_ctor_set(v_reuseFailAlloc_2650_, 1, v_k_2638_);
lean_ctor_set(v_reuseFailAlloc_2650_, 2, v_v_2639_);
lean_ctor_set(v_reuseFailAlloc_2650_, 3, v___x_2645_);
lean_ctor_set(v_reuseFailAlloc_2650_, 4, v___x_2647_);
v___x_2649_ = v_reuseFailAlloc_2650_;
goto v_reusejp_2648_;
}
v_reusejp_2648_:
{
return v___x_2649_;
}
}
}
}
}
}
else
{
lean_object* v_r_2660_; 
v_r_2660_ = lean_ctor_get(v_impl_2546_, 4);
lean_inc(v_r_2660_);
if (lean_obj_tag(v_r_2660_) == 0)
{
lean_object* v_k_2661_; lean_object* v_v_2662_; lean_object* v___x_2664_; uint8_t v_isShared_2665_; uint8_t v_isSharedCheck_2673_; 
v_k_2661_ = lean_ctor_get(v_impl_2546_, 1);
v_v_2662_ = lean_ctor_get(v_impl_2546_, 2);
v_isSharedCheck_2673_ = !lean_is_exclusive(v_impl_2546_);
if (v_isSharedCheck_2673_ == 0)
{
lean_object* v_unused_2674_; lean_object* v_unused_2675_; lean_object* v_unused_2676_; 
v_unused_2674_ = lean_ctor_get(v_impl_2546_, 4);
lean_dec(v_unused_2674_);
v_unused_2675_ = lean_ctor_get(v_impl_2546_, 3);
lean_dec(v_unused_2675_);
v_unused_2676_ = lean_ctor_get(v_impl_2546_, 0);
lean_dec(v_unused_2676_);
v___x_2664_ = v_impl_2546_;
v_isShared_2665_ = v_isSharedCheck_2673_;
goto v_resetjp_2663_;
}
else
{
lean_inc(v_v_2662_);
lean_inc(v_k_2661_);
lean_dec(v_impl_2546_);
v___x_2664_ = lean_box(0);
v_isShared_2665_ = v_isSharedCheck_2673_;
goto v_resetjp_2663_;
}
v_resetjp_2663_:
{
lean_object* v___x_2666_; lean_object* v___x_2668_; 
v___x_2666_ = lean_unsigned_to_nat(3u);
if (v_isShared_2665_ == 0)
{
lean_ctor_set(v___x_2664_, 4, v_l_2631_);
lean_ctor_set(v___x_2664_, 2, v_v_2399_);
lean_ctor_set(v___x_2664_, 1, v_k_2398_);
lean_ctor_set(v___x_2664_, 0, v___x_2547_);
v___x_2668_ = v___x_2664_;
goto v_reusejp_2667_;
}
else
{
lean_object* v_reuseFailAlloc_2672_; 
v_reuseFailAlloc_2672_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2672_, 0, v___x_2547_);
lean_ctor_set(v_reuseFailAlloc_2672_, 1, v_k_2398_);
lean_ctor_set(v_reuseFailAlloc_2672_, 2, v_v_2399_);
lean_ctor_set(v_reuseFailAlloc_2672_, 3, v_l_2631_);
lean_ctor_set(v_reuseFailAlloc_2672_, 4, v_l_2631_);
v___x_2668_ = v_reuseFailAlloc_2672_;
goto v_reusejp_2667_;
}
v_reusejp_2667_:
{
lean_object* v___x_2670_; 
if (v_isShared_2404_ == 0)
{
lean_ctor_set(v___x_2403_, 4, v_r_2660_);
lean_ctor_set(v___x_2403_, 3, v___x_2668_);
lean_ctor_set(v___x_2403_, 2, v_v_2662_);
lean_ctor_set(v___x_2403_, 1, v_k_2661_);
lean_ctor_set(v___x_2403_, 0, v___x_2666_);
v___x_2670_ = v___x_2403_;
goto v_reusejp_2669_;
}
else
{
lean_object* v_reuseFailAlloc_2671_; 
v_reuseFailAlloc_2671_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2671_, 0, v___x_2666_);
lean_ctor_set(v_reuseFailAlloc_2671_, 1, v_k_2661_);
lean_ctor_set(v_reuseFailAlloc_2671_, 2, v_v_2662_);
lean_ctor_set(v_reuseFailAlloc_2671_, 3, v___x_2668_);
lean_ctor_set(v_reuseFailAlloc_2671_, 4, v_r_2660_);
v___x_2670_ = v_reuseFailAlloc_2671_;
goto v_reusejp_2669_;
}
v_reusejp_2669_:
{
return v___x_2670_;
}
}
}
}
else
{
lean_object* v___x_2677_; lean_object* v___x_2679_; 
v___x_2677_ = lean_unsigned_to_nat(2u);
if (v_isShared_2404_ == 0)
{
lean_ctor_set(v___x_2403_, 4, v_impl_2546_);
lean_ctor_set(v___x_2403_, 3, v_r_2660_);
lean_ctor_set(v___x_2403_, 0, v___x_2677_);
v___x_2679_ = v___x_2403_;
goto v_reusejp_2678_;
}
else
{
lean_object* v_reuseFailAlloc_2680_; 
v_reuseFailAlloc_2680_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2680_, 0, v___x_2677_);
lean_ctor_set(v_reuseFailAlloc_2680_, 1, v_k_2398_);
lean_ctor_set(v_reuseFailAlloc_2680_, 2, v_v_2399_);
lean_ctor_set(v_reuseFailAlloc_2680_, 3, v_r_2660_);
lean_ctor_set(v_reuseFailAlloc_2680_, 4, v_impl_2546_);
v___x_2679_ = v_reuseFailAlloc_2680_;
goto v_reusejp_2678_;
}
v_reusejp_2678_:
{
return v___x_2679_;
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
lean_object* v___x_2682_; lean_object* v___x_2683_; 
v___x_2682_ = lean_unsigned_to_nat(1u);
v___x_2683_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2683_, 0, v___x_2682_);
lean_ctor_set(v___x_2683_, 1, v_k_2394_);
lean_ctor_set(v___x_2683_, 2, v_v_2395_);
lean_ctor_set(v___x_2683_, 3, v_t_2396_);
lean_ctor_set(v___x_2683_, 4, v_t_2396_);
return v___x_2683_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1___redArg(lean_object* v_k_2684_, lean_object* v_t_2685_){
_start:
{
if (lean_obj_tag(v_t_2685_) == 0)
{
lean_object* v_k_2686_; lean_object* v_v_2687_; lean_object* v_l_2688_; lean_object* v_r_2689_; lean_object* v___x_2691_; uint8_t v_isShared_2692_; uint8_t v_isSharedCheck_3343_; 
v_k_2686_ = lean_ctor_get(v_t_2685_, 1);
v_v_2687_ = lean_ctor_get(v_t_2685_, 2);
v_l_2688_ = lean_ctor_get(v_t_2685_, 3);
v_r_2689_ = lean_ctor_get(v_t_2685_, 4);
v_isSharedCheck_3343_ = !lean_is_exclusive(v_t_2685_);
if (v_isSharedCheck_3343_ == 0)
{
lean_object* v_unused_3344_; 
v_unused_3344_ = lean_ctor_get(v_t_2685_, 0);
lean_dec(v_unused_3344_);
v___x_2691_ = v_t_2685_;
v_isShared_2692_ = v_isSharedCheck_3343_;
goto v_resetjp_2690_;
}
else
{
lean_inc(v_r_2689_);
lean_inc(v_l_2688_);
lean_inc(v_v_2687_);
lean_inc(v_k_2686_);
lean_dec(v_t_2685_);
v___x_2691_ = lean_box(0);
v_isShared_2692_ = v_isSharedCheck_3343_;
goto v_resetjp_2690_;
}
v_resetjp_2690_:
{
uint8_t v___x_2693_; 
v___x_2693_ = l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0(v_k_2684_, v_k_2686_);
switch(v___x_2693_)
{
case 0:
{
lean_object* v_impl_2694_; lean_object* v___x_2695_; 
v_impl_2694_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1___redArg(v_k_2684_, v_l_2688_);
v___x_2695_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_impl_2694_) == 0)
{
if (lean_obj_tag(v_r_2689_) == 0)
{
lean_object* v_size_2696_; lean_object* v_size_2697_; lean_object* v_k_2698_; lean_object* v_v_2699_; lean_object* v_l_2700_; lean_object* v_r_2701_; lean_object* v___x_2702_; lean_object* v___x_2703_; uint8_t v___x_2704_; 
v_size_2696_ = lean_ctor_get(v_impl_2694_, 0);
v_size_2697_ = lean_ctor_get(v_r_2689_, 0);
v_k_2698_ = lean_ctor_get(v_r_2689_, 1);
v_v_2699_ = lean_ctor_get(v_r_2689_, 2);
v_l_2700_ = lean_ctor_get(v_r_2689_, 3);
lean_inc(v_l_2700_);
v_r_2701_ = lean_ctor_get(v_r_2689_, 4);
v___x_2702_ = lean_unsigned_to_nat(3u);
v___x_2703_ = lean_nat_mul(v___x_2702_, v_size_2696_);
v___x_2704_ = lean_nat_dec_lt(v___x_2703_, v_size_2697_);
lean_dec(v___x_2703_);
if (v___x_2704_ == 0)
{
lean_object* v___x_2705_; lean_object* v___x_2706_; lean_object* v___x_2708_; 
lean_dec(v_l_2700_);
v___x_2705_ = lean_nat_add(v___x_2695_, v_size_2696_);
v___x_2706_ = lean_nat_add(v___x_2705_, v_size_2697_);
lean_dec(v___x_2705_);
if (v_isShared_2692_ == 0)
{
lean_ctor_set(v___x_2691_, 3, v_impl_2694_);
lean_ctor_set(v___x_2691_, 0, v___x_2706_);
v___x_2708_ = v___x_2691_;
goto v_reusejp_2707_;
}
else
{
lean_object* v_reuseFailAlloc_2709_; 
v_reuseFailAlloc_2709_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2709_, 0, v___x_2706_);
lean_ctor_set(v_reuseFailAlloc_2709_, 1, v_k_2686_);
lean_ctor_set(v_reuseFailAlloc_2709_, 2, v_v_2687_);
lean_ctor_set(v_reuseFailAlloc_2709_, 3, v_impl_2694_);
lean_ctor_set(v_reuseFailAlloc_2709_, 4, v_r_2689_);
v___x_2708_ = v_reuseFailAlloc_2709_;
goto v_reusejp_2707_;
}
v_reusejp_2707_:
{
return v___x_2708_;
}
}
else
{
lean_object* v___x_2711_; uint8_t v_isShared_2712_; uint8_t v_isSharedCheck_2773_; 
lean_inc(v_r_2701_);
lean_inc(v_v_2699_);
lean_inc(v_k_2698_);
lean_inc(v_size_2697_);
v_isSharedCheck_2773_ = !lean_is_exclusive(v_r_2689_);
if (v_isSharedCheck_2773_ == 0)
{
lean_object* v_unused_2774_; lean_object* v_unused_2775_; lean_object* v_unused_2776_; lean_object* v_unused_2777_; lean_object* v_unused_2778_; 
v_unused_2774_ = lean_ctor_get(v_r_2689_, 4);
lean_dec(v_unused_2774_);
v_unused_2775_ = lean_ctor_get(v_r_2689_, 3);
lean_dec(v_unused_2775_);
v_unused_2776_ = lean_ctor_get(v_r_2689_, 2);
lean_dec(v_unused_2776_);
v_unused_2777_ = lean_ctor_get(v_r_2689_, 1);
lean_dec(v_unused_2777_);
v_unused_2778_ = lean_ctor_get(v_r_2689_, 0);
lean_dec(v_unused_2778_);
v___x_2711_ = v_r_2689_;
v_isShared_2712_ = v_isSharedCheck_2773_;
goto v_resetjp_2710_;
}
else
{
lean_dec(v_r_2689_);
v___x_2711_ = lean_box(0);
v_isShared_2712_ = v_isSharedCheck_2773_;
goto v_resetjp_2710_;
}
v_resetjp_2710_:
{
lean_object* v_size_2713_; lean_object* v_k_2714_; lean_object* v_v_2715_; lean_object* v_l_2716_; lean_object* v_r_2717_; lean_object* v_size_2718_; lean_object* v___x_2719_; lean_object* v___x_2720_; uint8_t v___x_2721_; 
v_size_2713_ = lean_ctor_get(v_l_2700_, 0);
v_k_2714_ = lean_ctor_get(v_l_2700_, 1);
v_v_2715_ = lean_ctor_get(v_l_2700_, 2);
v_l_2716_ = lean_ctor_get(v_l_2700_, 3);
v_r_2717_ = lean_ctor_get(v_l_2700_, 4);
v_size_2718_ = lean_ctor_get(v_r_2701_, 0);
v___x_2719_ = lean_unsigned_to_nat(2u);
v___x_2720_ = lean_nat_mul(v___x_2719_, v_size_2718_);
v___x_2721_ = lean_nat_dec_lt(v_size_2713_, v___x_2720_);
lean_dec(v___x_2720_);
if (v___x_2721_ == 0)
{
lean_object* v___x_2723_; uint8_t v_isShared_2724_; uint8_t v_isSharedCheck_2749_; 
lean_inc(v_r_2717_);
lean_inc(v_l_2716_);
lean_inc(v_v_2715_);
lean_inc(v_k_2714_);
v_isSharedCheck_2749_ = !lean_is_exclusive(v_l_2700_);
if (v_isSharedCheck_2749_ == 0)
{
lean_object* v_unused_2750_; lean_object* v_unused_2751_; lean_object* v_unused_2752_; lean_object* v_unused_2753_; lean_object* v_unused_2754_; 
v_unused_2750_ = lean_ctor_get(v_l_2700_, 4);
lean_dec(v_unused_2750_);
v_unused_2751_ = lean_ctor_get(v_l_2700_, 3);
lean_dec(v_unused_2751_);
v_unused_2752_ = lean_ctor_get(v_l_2700_, 2);
lean_dec(v_unused_2752_);
v_unused_2753_ = lean_ctor_get(v_l_2700_, 1);
lean_dec(v_unused_2753_);
v_unused_2754_ = lean_ctor_get(v_l_2700_, 0);
lean_dec(v_unused_2754_);
v___x_2723_ = v_l_2700_;
v_isShared_2724_ = v_isSharedCheck_2749_;
goto v_resetjp_2722_;
}
else
{
lean_dec(v_l_2700_);
v___x_2723_ = lean_box(0);
v_isShared_2724_ = v_isSharedCheck_2749_;
goto v_resetjp_2722_;
}
v_resetjp_2722_:
{
lean_object* v___x_2725_; lean_object* v___x_2726_; lean_object* v___y_2728_; lean_object* v___y_2729_; lean_object* v___y_2730_; lean_object* v___y_2739_; 
v___x_2725_ = lean_nat_add(v___x_2695_, v_size_2696_);
v___x_2726_ = lean_nat_add(v___x_2725_, v_size_2697_);
lean_dec(v_size_2697_);
if (lean_obj_tag(v_l_2716_) == 0)
{
lean_object* v_size_2747_; 
v_size_2747_ = lean_ctor_get(v_l_2716_, 0);
lean_inc(v_size_2747_);
v___y_2739_ = v_size_2747_;
goto v___jp_2738_;
}
else
{
lean_object* v___x_2748_; 
v___x_2748_ = lean_unsigned_to_nat(0u);
v___y_2739_ = v___x_2748_;
goto v___jp_2738_;
}
v___jp_2727_:
{
lean_object* v___x_2731_; lean_object* v___x_2733_; 
v___x_2731_ = lean_nat_add(v___y_2728_, v___y_2730_);
lean_dec(v___y_2730_);
lean_dec(v___y_2728_);
if (v_isShared_2724_ == 0)
{
lean_ctor_set(v___x_2723_, 4, v_r_2701_);
lean_ctor_set(v___x_2723_, 3, v_r_2717_);
lean_ctor_set(v___x_2723_, 2, v_v_2699_);
lean_ctor_set(v___x_2723_, 1, v_k_2698_);
lean_ctor_set(v___x_2723_, 0, v___x_2731_);
v___x_2733_ = v___x_2723_;
goto v_reusejp_2732_;
}
else
{
lean_object* v_reuseFailAlloc_2737_; 
v_reuseFailAlloc_2737_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2737_, 0, v___x_2731_);
lean_ctor_set(v_reuseFailAlloc_2737_, 1, v_k_2698_);
lean_ctor_set(v_reuseFailAlloc_2737_, 2, v_v_2699_);
lean_ctor_set(v_reuseFailAlloc_2737_, 3, v_r_2717_);
lean_ctor_set(v_reuseFailAlloc_2737_, 4, v_r_2701_);
v___x_2733_ = v_reuseFailAlloc_2737_;
goto v_reusejp_2732_;
}
v_reusejp_2732_:
{
lean_object* v___x_2735_; 
if (v_isShared_2712_ == 0)
{
lean_ctor_set(v___x_2711_, 4, v___x_2733_);
lean_ctor_set(v___x_2711_, 3, v___y_2729_);
lean_ctor_set(v___x_2711_, 2, v_v_2715_);
lean_ctor_set(v___x_2711_, 1, v_k_2714_);
lean_ctor_set(v___x_2711_, 0, v___x_2726_);
v___x_2735_ = v___x_2711_;
goto v_reusejp_2734_;
}
else
{
lean_object* v_reuseFailAlloc_2736_; 
v_reuseFailAlloc_2736_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2736_, 0, v___x_2726_);
lean_ctor_set(v_reuseFailAlloc_2736_, 1, v_k_2714_);
lean_ctor_set(v_reuseFailAlloc_2736_, 2, v_v_2715_);
lean_ctor_set(v_reuseFailAlloc_2736_, 3, v___y_2729_);
lean_ctor_set(v_reuseFailAlloc_2736_, 4, v___x_2733_);
v___x_2735_ = v_reuseFailAlloc_2736_;
goto v_reusejp_2734_;
}
v_reusejp_2734_:
{
return v___x_2735_;
}
}
}
v___jp_2738_:
{
lean_object* v___x_2740_; lean_object* v___x_2742_; 
v___x_2740_ = lean_nat_add(v___x_2725_, v___y_2739_);
lean_dec(v___y_2739_);
lean_dec(v___x_2725_);
if (v_isShared_2692_ == 0)
{
lean_ctor_set(v___x_2691_, 4, v_l_2716_);
lean_ctor_set(v___x_2691_, 3, v_impl_2694_);
lean_ctor_set(v___x_2691_, 0, v___x_2740_);
v___x_2742_ = v___x_2691_;
goto v_reusejp_2741_;
}
else
{
lean_object* v_reuseFailAlloc_2746_; 
v_reuseFailAlloc_2746_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2746_, 0, v___x_2740_);
lean_ctor_set(v_reuseFailAlloc_2746_, 1, v_k_2686_);
lean_ctor_set(v_reuseFailAlloc_2746_, 2, v_v_2687_);
lean_ctor_set(v_reuseFailAlloc_2746_, 3, v_impl_2694_);
lean_ctor_set(v_reuseFailAlloc_2746_, 4, v_l_2716_);
v___x_2742_ = v_reuseFailAlloc_2746_;
goto v_reusejp_2741_;
}
v_reusejp_2741_:
{
lean_object* v___x_2743_; 
v___x_2743_ = lean_nat_add(v___x_2695_, v_size_2718_);
if (lean_obj_tag(v_r_2717_) == 0)
{
lean_object* v_size_2744_; 
v_size_2744_ = lean_ctor_get(v_r_2717_, 0);
lean_inc(v_size_2744_);
v___y_2728_ = v___x_2743_;
v___y_2729_ = v___x_2742_;
v___y_2730_ = v_size_2744_;
goto v___jp_2727_;
}
else
{
lean_object* v___x_2745_; 
v___x_2745_ = lean_unsigned_to_nat(0u);
v___y_2728_ = v___x_2743_;
v___y_2729_ = v___x_2742_;
v___y_2730_ = v___x_2745_;
goto v___jp_2727_;
}
}
}
}
}
else
{
lean_object* v___x_2755_; lean_object* v___x_2756_; lean_object* v___x_2757_; lean_object* v___x_2759_; 
lean_del_object(v___x_2691_);
v___x_2755_ = lean_nat_add(v___x_2695_, v_size_2696_);
v___x_2756_ = lean_nat_add(v___x_2755_, v_size_2697_);
lean_dec(v_size_2697_);
v___x_2757_ = lean_nat_add(v___x_2755_, v_size_2713_);
lean_dec(v___x_2755_);
lean_inc_ref(v_impl_2694_);
if (v_isShared_2712_ == 0)
{
lean_ctor_set(v___x_2711_, 4, v_l_2700_);
lean_ctor_set(v___x_2711_, 3, v_impl_2694_);
lean_ctor_set(v___x_2711_, 2, v_v_2687_);
lean_ctor_set(v___x_2711_, 1, v_k_2686_);
lean_ctor_set(v___x_2711_, 0, v___x_2757_);
v___x_2759_ = v___x_2711_;
goto v_reusejp_2758_;
}
else
{
lean_object* v_reuseFailAlloc_2772_; 
v_reuseFailAlloc_2772_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2772_, 0, v___x_2757_);
lean_ctor_set(v_reuseFailAlloc_2772_, 1, v_k_2686_);
lean_ctor_set(v_reuseFailAlloc_2772_, 2, v_v_2687_);
lean_ctor_set(v_reuseFailAlloc_2772_, 3, v_impl_2694_);
lean_ctor_set(v_reuseFailAlloc_2772_, 4, v_l_2700_);
v___x_2759_ = v_reuseFailAlloc_2772_;
goto v_reusejp_2758_;
}
v_reusejp_2758_:
{
lean_object* v___x_2761_; uint8_t v_isShared_2762_; uint8_t v_isSharedCheck_2766_; 
v_isSharedCheck_2766_ = !lean_is_exclusive(v_impl_2694_);
if (v_isSharedCheck_2766_ == 0)
{
lean_object* v_unused_2767_; lean_object* v_unused_2768_; lean_object* v_unused_2769_; lean_object* v_unused_2770_; lean_object* v_unused_2771_; 
v_unused_2767_ = lean_ctor_get(v_impl_2694_, 4);
lean_dec(v_unused_2767_);
v_unused_2768_ = lean_ctor_get(v_impl_2694_, 3);
lean_dec(v_unused_2768_);
v_unused_2769_ = lean_ctor_get(v_impl_2694_, 2);
lean_dec(v_unused_2769_);
v_unused_2770_ = lean_ctor_get(v_impl_2694_, 1);
lean_dec(v_unused_2770_);
v_unused_2771_ = lean_ctor_get(v_impl_2694_, 0);
lean_dec(v_unused_2771_);
v___x_2761_ = v_impl_2694_;
v_isShared_2762_ = v_isSharedCheck_2766_;
goto v_resetjp_2760_;
}
else
{
lean_dec(v_impl_2694_);
v___x_2761_ = lean_box(0);
v_isShared_2762_ = v_isSharedCheck_2766_;
goto v_resetjp_2760_;
}
v_resetjp_2760_:
{
lean_object* v___x_2764_; 
if (v_isShared_2762_ == 0)
{
lean_ctor_set(v___x_2761_, 4, v_r_2701_);
lean_ctor_set(v___x_2761_, 3, v___x_2759_);
lean_ctor_set(v___x_2761_, 2, v_v_2699_);
lean_ctor_set(v___x_2761_, 1, v_k_2698_);
lean_ctor_set(v___x_2761_, 0, v___x_2756_);
v___x_2764_ = v___x_2761_;
goto v_reusejp_2763_;
}
else
{
lean_object* v_reuseFailAlloc_2765_; 
v_reuseFailAlloc_2765_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2765_, 0, v___x_2756_);
lean_ctor_set(v_reuseFailAlloc_2765_, 1, v_k_2698_);
lean_ctor_set(v_reuseFailAlloc_2765_, 2, v_v_2699_);
lean_ctor_set(v_reuseFailAlloc_2765_, 3, v___x_2759_);
lean_ctor_set(v_reuseFailAlloc_2765_, 4, v_r_2701_);
v___x_2764_ = v_reuseFailAlloc_2765_;
goto v_reusejp_2763_;
}
v_reusejp_2763_:
{
return v___x_2764_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_2779_; lean_object* v___x_2780_; lean_object* v___x_2782_; 
v_size_2779_ = lean_ctor_get(v_impl_2694_, 0);
v___x_2780_ = lean_nat_add(v___x_2695_, v_size_2779_);
if (v_isShared_2692_ == 0)
{
lean_ctor_set(v___x_2691_, 3, v_impl_2694_);
lean_ctor_set(v___x_2691_, 0, v___x_2780_);
v___x_2782_ = v___x_2691_;
goto v_reusejp_2781_;
}
else
{
lean_object* v_reuseFailAlloc_2783_; 
v_reuseFailAlloc_2783_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2783_, 0, v___x_2780_);
lean_ctor_set(v_reuseFailAlloc_2783_, 1, v_k_2686_);
lean_ctor_set(v_reuseFailAlloc_2783_, 2, v_v_2687_);
lean_ctor_set(v_reuseFailAlloc_2783_, 3, v_impl_2694_);
lean_ctor_set(v_reuseFailAlloc_2783_, 4, v_r_2689_);
v___x_2782_ = v_reuseFailAlloc_2783_;
goto v_reusejp_2781_;
}
v_reusejp_2781_:
{
return v___x_2782_;
}
}
}
else
{
if (lean_obj_tag(v_r_2689_) == 0)
{
lean_object* v_l_2784_; 
v_l_2784_ = lean_ctor_get(v_r_2689_, 3);
lean_inc(v_l_2784_);
if (lean_obj_tag(v_l_2784_) == 0)
{
lean_object* v_r_2785_; 
v_r_2785_ = lean_ctor_get(v_r_2689_, 4);
lean_inc(v_r_2785_);
if (lean_obj_tag(v_r_2785_) == 0)
{
lean_object* v_size_2786_; lean_object* v_k_2787_; lean_object* v_v_2788_; lean_object* v___x_2790_; uint8_t v_isShared_2791_; uint8_t v_isSharedCheck_2801_; 
v_size_2786_ = lean_ctor_get(v_r_2689_, 0);
v_k_2787_ = lean_ctor_get(v_r_2689_, 1);
v_v_2788_ = lean_ctor_get(v_r_2689_, 2);
v_isSharedCheck_2801_ = !lean_is_exclusive(v_r_2689_);
if (v_isSharedCheck_2801_ == 0)
{
lean_object* v_unused_2802_; lean_object* v_unused_2803_; 
v_unused_2802_ = lean_ctor_get(v_r_2689_, 4);
lean_dec(v_unused_2802_);
v_unused_2803_ = lean_ctor_get(v_r_2689_, 3);
lean_dec(v_unused_2803_);
v___x_2790_ = v_r_2689_;
v_isShared_2791_ = v_isSharedCheck_2801_;
goto v_resetjp_2789_;
}
else
{
lean_inc(v_v_2788_);
lean_inc(v_k_2787_);
lean_inc(v_size_2786_);
lean_dec(v_r_2689_);
v___x_2790_ = lean_box(0);
v_isShared_2791_ = v_isSharedCheck_2801_;
goto v_resetjp_2789_;
}
v_resetjp_2789_:
{
lean_object* v_size_2792_; lean_object* v___x_2793_; lean_object* v___x_2794_; lean_object* v___x_2796_; 
v_size_2792_ = lean_ctor_get(v_l_2784_, 0);
v___x_2793_ = lean_nat_add(v___x_2695_, v_size_2786_);
lean_dec(v_size_2786_);
v___x_2794_ = lean_nat_add(v___x_2695_, v_size_2792_);
if (v_isShared_2791_ == 0)
{
lean_ctor_set(v___x_2790_, 4, v_l_2784_);
lean_ctor_set(v___x_2790_, 3, v_impl_2694_);
lean_ctor_set(v___x_2790_, 2, v_v_2687_);
lean_ctor_set(v___x_2790_, 1, v_k_2686_);
lean_ctor_set(v___x_2790_, 0, v___x_2794_);
v___x_2796_ = v___x_2790_;
goto v_reusejp_2795_;
}
else
{
lean_object* v_reuseFailAlloc_2800_; 
v_reuseFailAlloc_2800_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2800_, 0, v___x_2794_);
lean_ctor_set(v_reuseFailAlloc_2800_, 1, v_k_2686_);
lean_ctor_set(v_reuseFailAlloc_2800_, 2, v_v_2687_);
lean_ctor_set(v_reuseFailAlloc_2800_, 3, v_impl_2694_);
lean_ctor_set(v_reuseFailAlloc_2800_, 4, v_l_2784_);
v___x_2796_ = v_reuseFailAlloc_2800_;
goto v_reusejp_2795_;
}
v_reusejp_2795_:
{
lean_object* v___x_2798_; 
if (v_isShared_2692_ == 0)
{
lean_ctor_set(v___x_2691_, 4, v_r_2785_);
lean_ctor_set(v___x_2691_, 3, v___x_2796_);
lean_ctor_set(v___x_2691_, 2, v_v_2788_);
lean_ctor_set(v___x_2691_, 1, v_k_2787_);
lean_ctor_set(v___x_2691_, 0, v___x_2793_);
v___x_2798_ = v___x_2691_;
goto v_reusejp_2797_;
}
else
{
lean_object* v_reuseFailAlloc_2799_; 
v_reuseFailAlloc_2799_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2799_, 0, v___x_2793_);
lean_ctor_set(v_reuseFailAlloc_2799_, 1, v_k_2787_);
lean_ctor_set(v_reuseFailAlloc_2799_, 2, v_v_2788_);
lean_ctor_set(v_reuseFailAlloc_2799_, 3, v___x_2796_);
lean_ctor_set(v_reuseFailAlloc_2799_, 4, v_r_2785_);
v___x_2798_ = v_reuseFailAlloc_2799_;
goto v_reusejp_2797_;
}
v_reusejp_2797_:
{
return v___x_2798_;
}
}
}
}
else
{
lean_object* v_k_2804_; lean_object* v_v_2805_; lean_object* v___x_2807_; uint8_t v_isShared_2808_; uint8_t v_isSharedCheck_2828_; 
v_k_2804_ = lean_ctor_get(v_r_2689_, 1);
v_v_2805_ = lean_ctor_get(v_r_2689_, 2);
v_isSharedCheck_2828_ = !lean_is_exclusive(v_r_2689_);
if (v_isSharedCheck_2828_ == 0)
{
lean_object* v_unused_2829_; lean_object* v_unused_2830_; lean_object* v_unused_2831_; 
v_unused_2829_ = lean_ctor_get(v_r_2689_, 4);
lean_dec(v_unused_2829_);
v_unused_2830_ = lean_ctor_get(v_r_2689_, 3);
lean_dec(v_unused_2830_);
v_unused_2831_ = lean_ctor_get(v_r_2689_, 0);
lean_dec(v_unused_2831_);
v___x_2807_ = v_r_2689_;
v_isShared_2808_ = v_isSharedCheck_2828_;
goto v_resetjp_2806_;
}
else
{
lean_inc(v_v_2805_);
lean_inc(v_k_2804_);
lean_dec(v_r_2689_);
v___x_2807_ = lean_box(0);
v_isShared_2808_ = v_isSharedCheck_2828_;
goto v_resetjp_2806_;
}
v_resetjp_2806_:
{
lean_object* v_k_2809_; lean_object* v_v_2810_; lean_object* v___x_2812_; uint8_t v_isShared_2813_; uint8_t v_isSharedCheck_2824_; 
v_k_2809_ = lean_ctor_get(v_l_2784_, 1);
v_v_2810_ = lean_ctor_get(v_l_2784_, 2);
v_isSharedCheck_2824_ = !lean_is_exclusive(v_l_2784_);
if (v_isSharedCheck_2824_ == 0)
{
lean_object* v_unused_2825_; lean_object* v_unused_2826_; lean_object* v_unused_2827_; 
v_unused_2825_ = lean_ctor_get(v_l_2784_, 4);
lean_dec(v_unused_2825_);
v_unused_2826_ = lean_ctor_get(v_l_2784_, 3);
lean_dec(v_unused_2826_);
v_unused_2827_ = lean_ctor_get(v_l_2784_, 0);
lean_dec(v_unused_2827_);
v___x_2812_ = v_l_2784_;
v_isShared_2813_ = v_isSharedCheck_2824_;
goto v_resetjp_2811_;
}
else
{
lean_inc(v_v_2810_);
lean_inc(v_k_2809_);
lean_dec(v_l_2784_);
v___x_2812_ = lean_box(0);
v_isShared_2813_ = v_isSharedCheck_2824_;
goto v_resetjp_2811_;
}
v_resetjp_2811_:
{
lean_object* v___x_2814_; lean_object* v___x_2816_; 
v___x_2814_ = lean_unsigned_to_nat(3u);
if (v_isShared_2813_ == 0)
{
lean_ctor_set(v___x_2812_, 4, v_r_2785_);
lean_ctor_set(v___x_2812_, 3, v_r_2785_);
lean_ctor_set(v___x_2812_, 2, v_v_2687_);
lean_ctor_set(v___x_2812_, 1, v_k_2686_);
lean_ctor_set(v___x_2812_, 0, v___x_2695_);
v___x_2816_ = v___x_2812_;
goto v_reusejp_2815_;
}
else
{
lean_object* v_reuseFailAlloc_2823_; 
v_reuseFailAlloc_2823_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2823_, 0, v___x_2695_);
lean_ctor_set(v_reuseFailAlloc_2823_, 1, v_k_2686_);
lean_ctor_set(v_reuseFailAlloc_2823_, 2, v_v_2687_);
lean_ctor_set(v_reuseFailAlloc_2823_, 3, v_r_2785_);
lean_ctor_set(v_reuseFailAlloc_2823_, 4, v_r_2785_);
v___x_2816_ = v_reuseFailAlloc_2823_;
goto v_reusejp_2815_;
}
v_reusejp_2815_:
{
lean_object* v___x_2818_; 
if (v_isShared_2808_ == 0)
{
lean_ctor_set(v___x_2807_, 3, v_r_2785_);
lean_ctor_set(v___x_2807_, 0, v___x_2695_);
v___x_2818_ = v___x_2807_;
goto v_reusejp_2817_;
}
else
{
lean_object* v_reuseFailAlloc_2822_; 
v_reuseFailAlloc_2822_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2822_, 0, v___x_2695_);
lean_ctor_set(v_reuseFailAlloc_2822_, 1, v_k_2804_);
lean_ctor_set(v_reuseFailAlloc_2822_, 2, v_v_2805_);
lean_ctor_set(v_reuseFailAlloc_2822_, 3, v_r_2785_);
lean_ctor_set(v_reuseFailAlloc_2822_, 4, v_r_2785_);
v___x_2818_ = v_reuseFailAlloc_2822_;
goto v_reusejp_2817_;
}
v_reusejp_2817_:
{
lean_object* v___x_2820_; 
if (v_isShared_2692_ == 0)
{
lean_ctor_set(v___x_2691_, 4, v___x_2818_);
lean_ctor_set(v___x_2691_, 3, v___x_2816_);
lean_ctor_set(v___x_2691_, 2, v_v_2810_);
lean_ctor_set(v___x_2691_, 1, v_k_2809_);
lean_ctor_set(v___x_2691_, 0, v___x_2814_);
v___x_2820_ = v___x_2691_;
goto v_reusejp_2819_;
}
else
{
lean_object* v_reuseFailAlloc_2821_; 
v_reuseFailAlloc_2821_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2821_, 0, v___x_2814_);
lean_ctor_set(v_reuseFailAlloc_2821_, 1, v_k_2809_);
lean_ctor_set(v_reuseFailAlloc_2821_, 2, v_v_2810_);
lean_ctor_set(v_reuseFailAlloc_2821_, 3, v___x_2816_);
lean_ctor_set(v_reuseFailAlloc_2821_, 4, v___x_2818_);
v___x_2820_ = v_reuseFailAlloc_2821_;
goto v_reusejp_2819_;
}
v_reusejp_2819_:
{
return v___x_2820_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_2832_; 
v_r_2832_ = lean_ctor_get(v_r_2689_, 4);
lean_inc(v_r_2832_);
if (lean_obj_tag(v_r_2832_) == 0)
{
lean_object* v_k_2833_; lean_object* v_v_2834_; lean_object* v___x_2836_; uint8_t v_isShared_2837_; uint8_t v_isSharedCheck_2845_; 
v_k_2833_ = lean_ctor_get(v_r_2689_, 1);
v_v_2834_ = lean_ctor_get(v_r_2689_, 2);
v_isSharedCheck_2845_ = !lean_is_exclusive(v_r_2689_);
if (v_isSharedCheck_2845_ == 0)
{
lean_object* v_unused_2846_; lean_object* v_unused_2847_; lean_object* v_unused_2848_; 
v_unused_2846_ = lean_ctor_get(v_r_2689_, 4);
lean_dec(v_unused_2846_);
v_unused_2847_ = lean_ctor_get(v_r_2689_, 3);
lean_dec(v_unused_2847_);
v_unused_2848_ = lean_ctor_get(v_r_2689_, 0);
lean_dec(v_unused_2848_);
v___x_2836_ = v_r_2689_;
v_isShared_2837_ = v_isSharedCheck_2845_;
goto v_resetjp_2835_;
}
else
{
lean_inc(v_v_2834_);
lean_inc(v_k_2833_);
lean_dec(v_r_2689_);
v___x_2836_ = lean_box(0);
v_isShared_2837_ = v_isSharedCheck_2845_;
goto v_resetjp_2835_;
}
v_resetjp_2835_:
{
lean_object* v___x_2838_; lean_object* v___x_2840_; 
v___x_2838_ = lean_unsigned_to_nat(3u);
if (v_isShared_2837_ == 0)
{
lean_ctor_set(v___x_2836_, 4, v_l_2784_);
lean_ctor_set(v___x_2836_, 2, v_v_2687_);
lean_ctor_set(v___x_2836_, 1, v_k_2686_);
lean_ctor_set(v___x_2836_, 0, v___x_2695_);
v___x_2840_ = v___x_2836_;
goto v_reusejp_2839_;
}
else
{
lean_object* v_reuseFailAlloc_2844_; 
v_reuseFailAlloc_2844_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2844_, 0, v___x_2695_);
lean_ctor_set(v_reuseFailAlloc_2844_, 1, v_k_2686_);
lean_ctor_set(v_reuseFailAlloc_2844_, 2, v_v_2687_);
lean_ctor_set(v_reuseFailAlloc_2844_, 3, v_l_2784_);
lean_ctor_set(v_reuseFailAlloc_2844_, 4, v_l_2784_);
v___x_2840_ = v_reuseFailAlloc_2844_;
goto v_reusejp_2839_;
}
v_reusejp_2839_:
{
lean_object* v___x_2842_; 
if (v_isShared_2692_ == 0)
{
lean_ctor_set(v___x_2691_, 4, v_r_2832_);
lean_ctor_set(v___x_2691_, 3, v___x_2840_);
lean_ctor_set(v___x_2691_, 2, v_v_2834_);
lean_ctor_set(v___x_2691_, 1, v_k_2833_);
lean_ctor_set(v___x_2691_, 0, v___x_2838_);
v___x_2842_ = v___x_2691_;
goto v_reusejp_2841_;
}
else
{
lean_object* v_reuseFailAlloc_2843_; 
v_reuseFailAlloc_2843_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2843_, 0, v___x_2838_);
lean_ctor_set(v_reuseFailAlloc_2843_, 1, v_k_2833_);
lean_ctor_set(v_reuseFailAlloc_2843_, 2, v_v_2834_);
lean_ctor_set(v_reuseFailAlloc_2843_, 3, v___x_2840_);
lean_ctor_set(v_reuseFailAlloc_2843_, 4, v_r_2832_);
v___x_2842_ = v_reuseFailAlloc_2843_;
goto v_reusejp_2841_;
}
v_reusejp_2841_:
{
return v___x_2842_;
}
}
}
}
else
{
lean_object* v_size_2849_; lean_object* v_k_2850_; lean_object* v_v_2851_; lean_object* v___x_2853_; uint8_t v_isShared_2854_; uint8_t v_isSharedCheck_2862_; 
v_size_2849_ = lean_ctor_get(v_r_2689_, 0);
v_k_2850_ = lean_ctor_get(v_r_2689_, 1);
v_v_2851_ = lean_ctor_get(v_r_2689_, 2);
v_isSharedCheck_2862_ = !lean_is_exclusive(v_r_2689_);
if (v_isSharedCheck_2862_ == 0)
{
lean_object* v_unused_2863_; lean_object* v_unused_2864_; 
v_unused_2863_ = lean_ctor_get(v_r_2689_, 4);
lean_dec(v_unused_2863_);
v_unused_2864_ = lean_ctor_get(v_r_2689_, 3);
lean_dec(v_unused_2864_);
v___x_2853_ = v_r_2689_;
v_isShared_2854_ = v_isSharedCheck_2862_;
goto v_resetjp_2852_;
}
else
{
lean_inc(v_v_2851_);
lean_inc(v_k_2850_);
lean_inc(v_size_2849_);
lean_dec(v_r_2689_);
v___x_2853_ = lean_box(0);
v_isShared_2854_ = v_isSharedCheck_2862_;
goto v_resetjp_2852_;
}
v_resetjp_2852_:
{
lean_object* v___x_2856_; 
if (v_isShared_2854_ == 0)
{
lean_ctor_set(v___x_2853_, 3, v_r_2832_);
v___x_2856_ = v___x_2853_;
goto v_reusejp_2855_;
}
else
{
lean_object* v_reuseFailAlloc_2861_; 
v_reuseFailAlloc_2861_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2861_, 0, v_size_2849_);
lean_ctor_set(v_reuseFailAlloc_2861_, 1, v_k_2850_);
lean_ctor_set(v_reuseFailAlloc_2861_, 2, v_v_2851_);
lean_ctor_set(v_reuseFailAlloc_2861_, 3, v_r_2832_);
lean_ctor_set(v_reuseFailAlloc_2861_, 4, v_r_2832_);
v___x_2856_ = v_reuseFailAlloc_2861_;
goto v_reusejp_2855_;
}
v_reusejp_2855_:
{
lean_object* v___x_2857_; lean_object* v___x_2859_; 
v___x_2857_ = lean_unsigned_to_nat(2u);
if (v_isShared_2692_ == 0)
{
lean_ctor_set(v___x_2691_, 4, v___x_2856_);
lean_ctor_set(v___x_2691_, 3, v_r_2832_);
lean_ctor_set(v___x_2691_, 0, v___x_2857_);
v___x_2859_ = v___x_2691_;
goto v_reusejp_2858_;
}
else
{
lean_object* v_reuseFailAlloc_2860_; 
v_reuseFailAlloc_2860_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2860_, 0, v___x_2857_);
lean_ctor_set(v_reuseFailAlloc_2860_, 1, v_k_2686_);
lean_ctor_set(v_reuseFailAlloc_2860_, 2, v_v_2687_);
lean_ctor_set(v_reuseFailAlloc_2860_, 3, v_r_2832_);
lean_ctor_set(v_reuseFailAlloc_2860_, 4, v___x_2856_);
v___x_2859_ = v_reuseFailAlloc_2860_;
goto v_reusejp_2858_;
}
v_reusejp_2858_:
{
return v___x_2859_;
}
}
}
}
}
}
else
{
lean_object* v___x_2866_; 
if (v_isShared_2692_ == 0)
{
lean_ctor_set(v___x_2691_, 3, v_r_2689_);
lean_ctor_set(v___x_2691_, 0, v___x_2695_);
v___x_2866_ = v___x_2691_;
goto v_reusejp_2865_;
}
else
{
lean_object* v_reuseFailAlloc_2867_; 
v_reuseFailAlloc_2867_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2867_, 0, v___x_2695_);
lean_ctor_set(v_reuseFailAlloc_2867_, 1, v_k_2686_);
lean_ctor_set(v_reuseFailAlloc_2867_, 2, v_v_2687_);
lean_ctor_set(v_reuseFailAlloc_2867_, 3, v_r_2689_);
lean_ctor_set(v_reuseFailAlloc_2867_, 4, v_r_2689_);
v___x_2866_ = v_reuseFailAlloc_2867_;
goto v_reusejp_2865_;
}
v_reusejp_2865_:
{
return v___x_2866_;
}
}
}
}
case 1:
{
lean_del_object(v___x_2691_);
lean_dec(v_v_2687_);
lean_dec(v_k_2686_);
if (lean_obj_tag(v_l_2688_) == 0)
{
if (lean_obj_tag(v_r_2689_) == 0)
{
lean_object* v_size_2868_; lean_object* v_k_2869_; lean_object* v_v_2870_; lean_object* v_l_2871_; lean_object* v_r_2872_; lean_object* v_size_2873_; lean_object* v_k_2874_; lean_object* v_v_2875_; lean_object* v_l_2876_; lean_object* v_r_2877_; lean_object* v___x_2878_; uint8_t v___x_2879_; 
v_size_2868_ = lean_ctor_get(v_l_2688_, 0);
v_k_2869_ = lean_ctor_get(v_l_2688_, 1);
v_v_2870_ = lean_ctor_get(v_l_2688_, 2);
v_l_2871_ = lean_ctor_get(v_l_2688_, 3);
v_r_2872_ = lean_ctor_get(v_l_2688_, 4);
lean_inc(v_r_2872_);
v_size_2873_ = lean_ctor_get(v_r_2689_, 0);
v_k_2874_ = lean_ctor_get(v_r_2689_, 1);
v_v_2875_ = lean_ctor_get(v_r_2689_, 2);
v_l_2876_ = lean_ctor_get(v_r_2689_, 3);
lean_inc(v_l_2876_);
v_r_2877_ = lean_ctor_get(v_r_2689_, 4);
v___x_2878_ = lean_unsigned_to_nat(1u);
v___x_2879_ = lean_nat_dec_lt(v_size_2868_, v_size_2873_);
if (v___x_2879_ == 0)
{
lean_object* v___x_2881_; uint8_t v_isShared_2882_; uint8_t v_isSharedCheck_3015_; 
lean_inc(v_l_2871_);
lean_inc(v_v_2870_);
lean_inc(v_k_2869_);
v_isSharedCheck_3015_ = !lean_is_exclusive(v_l_2688_);
if (v_isSharedCheck_3015_ == 0)
{
lean_object* v_unused_3016_; lean_object* v_unused_3017_; lean_object* v_unused_3018_; lean_object* v_unused_3019_; lean_object* v_unused_3020_; 
v_unused_3016_ = lean_ctor_get(v_l_2688_, 4);
lean_dec(v_unused_3016_);
v_unused_3017_ = lean_ctor_get(v_l_2688_, 3);
lean_dec(v_unused_3017_);
v_unused_3018_ = lean_ctor_get(v_l_2688_, 2);
lean_dec(v_unused_3018_);
v_unused_3019_ = lean_ctor_get(v_l_2688_, 1);
lean_dec(v_unused_3019_);
v_unused_3020_ = lean_ctor_get(v_l_2688_, 0);
lean_dec(v_unused_3020_);
v___x_2881_ = v_l_2688_;
v_isShared_2882_ = v_isSharedCheck_3015_;
goto v_resetjp_2880_;
}
else
{
lean_dec(v_l_2688_);
v___x_2881_ = lean_box(0);
v_isShared_2882_ = v_isSharedCheck_3015_;
goto v_resetjp_2880_;
}
v_resetjp_2880_:
{
lean_object* v___x_2883_; lean_object* v_tree_2884_; 
v___x_2883_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_2869_, v_v_2870_, v_l_2871_, v_r_2872_);
v_tree_2884_ = lean_ctor_get(v___x_2883_, 2);
if (lean_obj_tag(v_tree_2884_) == 0)
{
lean_object* v_k_2885_; lean_object* v_v_2886_; lean_object* v_size_2887_; lean_object* v___x_2888_; lean_object* v___x_2889_; uint8_t v___x_2890_; 
lean_inc_ref(v_tree_2884_);
v_k_2885_ = lean_ctor_get(v___x_2883_, 0);
lean_inc(v_k_2885_);
v_v_2886_ = lean_ctor_get(v___x_2883_, 1);
lean_inc(v_v_2886_);
lean_dec_ref(v___x_2883_);
v_size_2887_ = lean_ctor_get(v_tree_2884_, 0);
v___x_2888_ = lean_unsigned_to_nat(3u);
v___x_2889_ = lean_nat_mul(v___x_2888_, v_size_2887_);
v___x_2890_ = lean_nat_dec_lt(v___x_2889_, v_size_2873_);
lean_dec(v___x_2889_);
if (v___x_2890_ == 0)
{
lean_object* v___x_2891_; lean_object* v___x_2892_; lean_object* v___x_2894_; 
lean_dec(v_l_2876_);
v___x_2891_ = lean_nat_add(v___x_2878_, v_size_2887_);
v___x_2892_ = lean_nat_add(v___x_2891_, v_size_2873_);
lean_dec(v___x_2891_);
if (v_isShared_2882_ == 0)
{
lean_ctor_set(v___x_2881_, 4, v_r_2689_);
lean_ctor_set(v___x_2881_, 3, v_tree_2884_);
lean_ctor_set(v___x_2881_, 2, v_v_2886_);
lean_ctor_set(v___x_2881_, 1, v_k_2885_);
lean_ctor_set(v___x_2881_, 0, v___x_2892_);
v___x_2894_ = v___x_2881_;
goto v_reusejp_2893_;
}
else
{
lean_object* v_reuseFailAlloc_2895_; 
v_reuseFailAlloc_2895_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2895_, 0, v___x_2892_);
lean_ctor_set(v_reuseFailAlloc_2895_, 1, v_k_2885_);
lean_ctor_set(v_reuseFailAlloc_2895_, 2, v_v_2886_);
lean_ctor_set(v_reuseFailAlloc_2895_, 3, v_tree_2884_);
lean_ctor_set(v_reuseFailAlloc_2895_, 4, v_r_2689_);
v___x_2894_ = v_reuseFailAlloc_2895_;
goto v_reusejp_2893_;
}
v_reusejp_2893_:
{
return v___x_2894_;
}
}
else
{
lean_object* v___x_2897_; uint8_t v_isShared_2898_; uint8_t v_isSharedCheck_2950_; 
lean_inc(v_r_2877_);
lean_inc(v_v_2875_);
lean_inc(v_k_2874_);
lean_inc(v_size_2873_);
v_isSharedCheck_2950_ = !lean_is_exclusive(v_r_2689_);
if (v_isSharedCheck_2950_ == 0)
{
lean_object* v_unused_2951_; lean_object* v_unused_2952_; lean_object* v_unused_2953_; lean_object* v_unused_2954_; lean_object* v_unused_2955_; 
v_unused_2951_ = lean_ctor_get(v_r_2689_, 4);
lean_dec(v_unused_2951_);
v_unused_2952_ = lean_ctor_get(v_r_2689_, 3);
lean_dec(v_unused_2952_);
v_unused_2953_ = lean_ctor_get(v_r_2689_, 2);
lean_dec(v_unused_2953_);
v_unused_2954_ = lean_ctor_get(v_r_2689_, 1);
lean_dec(v_unused_2954_);
v_unused_2955_ = lean_ctor_get(v_r_2689_, 0);
lean_dec(v_unused_2955_);
v___x_2897_ = v_r_2689_;
v_isShared_2898_ = v_isSharedCheck_2950_;
goto v_resetjp_2896_;
}
else
{
lean_dec(v_r_2689_);
v___x_2897_ = lean_box(0);
v_isShared_2898_ = v_isSharedCheck_2950_;
goto v_resetjp_2896_;
}
v_resetjp_2896_:
{
lean_object* v_size_2899_; lean_object* v_k_2900_; lean_object* v_v_2901_; lean_object* v_l_2902_; lean_object* v_r_2903_; lean_object* v_size_2904_; lean_object* v___x_2905_; lean_object* v___x_2906_; uint8_t v___x_2907_; 
v_size_2899_ = lean_ctor_get(v_l_2876_, 0);
v_k_2900_ = lean_ctor_get(v_l_2876_, 1);
v_v_2901_ = lean_ctor_get(v_l_2876_, 2);
v_l_2902_ = lean_ctor_get(v_l_2876_, 3);
v_r_2903_ = lean_ctor_get(v_l_2876_, 4);
v_size_2904_ = lean_ctor_get(v_r_2877_, 0);
v___x_2905_ = lean_unsigned_to_nat(2u);
v___x_2906_ = lean_nat_mul(v___x_2905_, v_size_2904_);
v___x_2907_ = lean_nat_dec_lt(v_size_2899_, v___x_2906_);
lean_dec(v___x_2906_);
if (v___x_2907_ == 0)
{
lean_object* v___x_2909_; uint8_t v_isShared_2910_; uint8_t v_isSharedCheck_2935_; 
lean_inc(v_r_2903_);
lean_inc(v_l_2902_);
lean_inc(v_v_2901_);
lean_inc(v_k_2900_);
v_isSharedCheck_2935_ = !lean_is_exclusive(v_l_2876_);
if (v_isSharedCheck_2935_ == 0)
{
lean_object* v_unused_2936_; lean_object* v_unused_2937_; lean_object* v_unused_2938_; lean_object* v_unused_2939_; lean_object* v_unused_2940_; 
v_unused_2936_ = lean_ctor_get(v_l_2876_, 4);
lean_dec(v_unused_2936_);
v_unused_2937_ = lean_ctor_get(v_l_2876_, 3);
lean_dec(v_unused_2937_);
v_unused_2938_ = lean_ctor_get(v_l_2876_, 2);
lean_dec(v_unused_2938_);
v_unused_2939_ = lean_ctor_get(v_l_2876_, 1);
lean_dec(v_unused_2939_);
v_unused_2940_ = lean_ctor_get(v_l_2876_, 0);
lean_dec(v_unused_2940_);
v___x_2909_ = v_l_2876_;
v_isShared_2910_ = v_isSharedCheck_2935_;
goto v_resetjp_2908_;
}
else
{
lean_dec(v_l_2876_);
v___x_2909_ = lean_box(0);
v_isShared_2910_ = v_isSharedCheck_2935_;
goto v_resetjp_2908_;
}
v_resetjp_2908_:
{
lean_object* v___x_2911_; lean_object* v___x_2912_; lean_object* v___y_2914_; lean_object* v___y_2915_; lean_object* v___y_2916_; lean_object* v___y_2925_; 
v___x_2911_ = lean_nat_add(v___x_2878_, v_size_2887_);
v___x_2912_ = lean_nat_add(v___x_2911_, v_size_2873_);
lean_dec(v_size_2873_);
if (lean_obj_tag(v_l_2902_) == 0)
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
v___jp_2913_:
{
lean_object* v___x_2917_; lean_object* v___x_2919_; 
v___x_2917_ = lean_nat_add(v___y_2915_, v___y_2916_);
lean_dec(v___y_2916_);
lean_dec(v___y_2915_);
if (v_isShared_2910_ == 0)
{
lean_ctor_set(v___x_2909_, 4, v_r_2877_);
lean_ctor_set(v___x_2909_, 3, v_r_2903_);
lean_ctor_set(v___x_2909_, 2, v_v_2875_);
lean_ctor_set(v___x_2909_, 1, v_k_2874_);
lean_ctor_set(v___x_2909_, 0, v___x_2917_);
v___x_2919_ = v___x_2909_;
goto v_reusejp_2918_;
}
else
{
lean_object* v_reuseFailAlloc_2923_; 
v_reuseFailAlloc_2923_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2923_, 0, v___x_2917_);
lean_ctor_set(v_reuseFailAlloc_2923_, 1, v_k_2874_);
lean_ctor_set(v_reuseFailAlloc_2923_, 2, v_v_2875_);
lean_ctor_set(v_reuseFailAlloc_2923_, 3, v_r_2903_);
lean_ctor_set(v_reuseFailAlloc_2923_, 4, v_r_2877_);
v___x_2919_ = v_reuseFailAlloc_2923_;
goto v_reusejp_2918_;
}
v_reusejp_2918_:
{
lean_object* v___x_2921_; 
if (v_isShared_2898_ == 0)
{
lean_ctor_set(v___x_2897_, 4, v___x_2919_);
lean_ctor_set(v___x_2897_, 3, v___y_2914_);
lean_ctor_set(v___x_2897_, 2, v_v_2901_);
lean_ctor_set(v___x_2897_, 1, v_k_2900_);
lean_ctor_set(v___x_2897_, 0, v___x_2912_);
v___x_2921_ = v___x_2897_;
goto v_reusejp_2920_;
}
else
{
lean_object* v_reuseFailAlloc_2922_; 
v_reuseFailAlloc_2922_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2922_, 0, v___x_2912_);
lean_ctor_set(v_reuseFailAlloc_2922_, 1, v_k_2900_);
lean_ctor_set(v_reuseFailAlloc_2922_, 2, v_v_2901_);
lean_ctor_set(v_reuseFailAlloc_2922_, 3, v___y_2914_);
lean_ctor_set(v_reuseFailAlloc_2922_, 4, v___x_2919_);
v___x_2921_ = v_reuseFailAlloc_2922_;
goto v_reusejp_2920_;
}
v_reusejp_2920_:
{
return v___x_2921_;
}
}
}
v___jp_2924_:
{
lean_object* v___x_2926_; lean_object* v___x_2928_; 
v___x_2926_ = lean_nat_add(v___x_2911_, v___y_2925_);
lean_dec(v___y_2925_);
lean_dec(v___x_2911_);
if (v_isShared_2882_ == 0)
{
lean_ctor_set(v___x_2881_, 4, v_l_2902_);
lean_ctor_set(v___x_2881_, 3, v_tree_2884_);
lean_ctor_set(v___x_2881_, 2, v_v_2886_);
lean_ctor_set(v___x_2881_, 1, v_k_2885_);
lean_ctor_set(v___x_2881_, 0, v___x_2926_);
v___x_2928_ = v___x_2881_;
goto v_reusejp_2927_;
}
else
{
lean_object* v_reuseFailAlloc_2932_; 
v_reuseFailAlloc_2932_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2932_, 0, v___x_2926_);
lean_ctor_set(v_reuseFailAlloc_2932_, 1, v_k_2885_);
lean_ctor_set(v_reuseFailAlloc_2932_, 2, v_v_2886_);
lean_ctor_set(v_reuseFailAlloc_2932_, 3, v_tree_2884_);
lean_ctor_set(v_reuseFailAlloc_2932_, 4, v_l_2902_);
v___x_2928_ = v_reuseFailAlloc_2932_;
goto v_reusejp_2927_;
}
v_reusejp_2927_:
{
lean_object* v___x_2929_; 
v___x_2929_ = lean_nat_add(v___x_2878_, v_size_2904_);
if (lean_obj_tag(v_r_2903_) == 0)
{
lean_object* v_size_2930_; 
v_size_2930_ = lean_ctor_get(v_r_2903_, 0);
lean_inc(v_size_2930_);
v___y_2914_ = v___x_2928_;
v___y_2915_ = v___x_2929_;
v___y_2916_ = v_size_2930_;
goto v___jp_2913_;
}
else
{
lean_object* v___x_2931_; 
v___x_2931_ = lean_unsigned_to_nat(0u);
v___y_2914_ = v___x_2928_;
v___y_2915_ = v___x_2929_;
v___y_2916_ = v___x_2931_;
goto v___jp_2913_;
}
}
}
}
}
else
{
lean_object* v___x_2941_; lean_object* v___x_2942_; lean_object* v___x_2943_; lean_object* v___x_2945_; 
v___x_2941_ = lean_nat_add(v___x_2878_, v_size_2887_);
v___x_2942_ = lean_nat_add(v___x_2941_, v_size_2873_);
lean_dec(v_size_2873_);
v___x_2943_ = lean_nat_add(v___x_2941_, v_size_2899_);
lean_dec(v___x_2941_);
if (v_isShared_2898_ == 0)
{
lean_ctor_set(v___x_2897_, 4, v_l_2876_);
lean_ctor_set(v___x_2897_, 3, v_tree_2884_);
lean_ctor_set(v___x_2897_, 2, v_v_2886_);
lean_ctor_set(v___x_2897_, 1, v_k_2885_);
lean_ctor_set(v___x_2897_, 0, v___x_2943_);
v___x_2945_ = v___x_2897_;
goto v_reusejp_2944_;
}
else
{
lean_object* v_reuseFailAlloc_2949_; 
v_reuseFailAlloc_2949_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2949_, 0, v___x_2943_);
lean_ctor_set(v_reuseFailAlloc_2949_, 1, v_k_2885_);
lean_ctor_set(v_reuseFailAlloc_2949_, 2, v_v_2886_);
lean_ctor_set(v_reuseFailAlloc_2949_, 3, v_tree_2884_);
lean_ctor_set(v_reuseFailAlloc_2949_, 4, v_l_2876_);
v___x_2945_ = v_reuseFailAlloc_2949_;
goto v_reusejp_2944_;
}
v_reusejp_2944_:
{
lean_object* v___x_2947_; 
if (v_isShared_2882_ == 0)
{
lean_ctor_set(v___x_2881_, 4, v_r_2877_);
lean_ctor_set(v___x_2881_, 3, v___x_2945_);
lean_ctor_set(v___x_2881_, 2, v_v_2875_);
lean_ctor_set(v___x_2881_, 1, v_k_2874_);
lean_ctor_set(v___x_2881_, 0, v___x_2942_);
v___x_2947_ = v___x_2881_;
goto v_reusejp_2946_;
}
else
{
lean_object* v_reuseFailAlloc_2948_; 
v_reuseFailAlloc_2948_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2948_, 0, v___x_2942_);
lean_ctor_set(v_reuseFailAlloc_2948_, 1, v_k_2874_);
lean_ctor_set(v_reuseFailAlloc_2948_, 2, v_v_2875_);
lean_ctor_set(v_reuseFailAlloc_2948_, 3, v___x_2945_);
lean_ctor_set(v_reuseFailAlloc_2948_, 4, v_r_2877_);
v___x_2947_ = v_reuseFailAlloc_2948_;
goto v_reusejp_2946_;
}
v_reusejp_2946_:
{
return v___x_2947_;
}
}
}
}
}
}
else
{
lean_object* v___x_2957_; uint8_t v_isShared_2958_; uint8_t v_isSharedCheck_3009_; 
lean_inc(v_r_2877_);
lean_inc(v_v_2875_);
lean_inc(v_k_2874_);
lean_inc(v_size_2873_);
v_isSharedCheck_3009_ = !lean_is_exclusive(v_r_2689_);
if (v_isSharedCheck_3009_ == 0)
{
lean_object* v_unused_3010_; lean_object* v_unused_3011_; lean_object* v_unused_3012_; lean_object* v_unused_3013_; lean_object* v_unused_3014_; 
v_unused_3010_ = lean_ctor_get(v_r_2689_, 4);
lean_dec(v_unused_3010_);
v_unused_3011_ = lean_ctor_get(v_r_2689_, 3);
lean_dec(v_unused_3011_);
v_unused_3012_ = lean_ctor_get(v_r_2689_, 2);
lean_dec(v_unused_3012_);
v_unused_3013_ = lean_ctor_get(v_r_2689_, 1);
lean_dec(v_unused_3013_);
v_unused_3014_ = lean_ctor_get(v_r_2689_, 0);
lean_dec(v_unused_3014_);
v___x_2957_ = v_r_2689_;
v_isShared_2958_ = v_isSharedCheck_3009_;
goto v_resetjp_2956_;
}
else
{
lean_dec(v_r_2689_);
v___x_2957_ = lean_box(0);
v_isShared_2958_ = v_isSharedCheck_3009_;
goto v_resetjp_2956_;
}
v_resetjp_2956_:
{
if (lean_obj_tag(v_l_2876_) == 0)
{
if (lean_obj_tag(v_r_2877_) == 0)
{
lean_object* v_k_2959_; lean_object* v_v_2960_; lean_object* v_size_2961_; lean_object* v___x_2962_; lean_object* v___x_2963_; lean_object* v___x_2965_; 
lean_inc(v_tree_2884_);
v_k_2959_ = lean_ctor_get(v___x_2883_, 0);
lean_inc(v_k_2959_);
v_v_2960_ = lean_ctor_get(v___x_2883_, 1);
lean_inc(v_v_2960_);
lean_dec_ref(v___x_2883_);
v_size_2961_ = lean_ctor_get(v_l_2876_, 0);
v___x_2962_ = lean_nat_add(v___x_2878_, v_size_2873_);
lean_dec(v_size_2873_);
v___x_2963_ = lean_nat_add(v___x_2878_, v_size_2961_);
if (v_isShared_2958_ == 0)
{
lean_ctor_set(v___x_2957_, 4, v_l_2876_);
lean_ctor_set(v___x_2957_, 3, v_tree_2884_);
lean_ctor_set(v___x_2957_, 2, v_v_2960_);
lean_ctor_set(v___x_2957_, 1, v_k_2959_);
lean_ctor_set(v___x_2957_, 0, v___x_2963_);
v___x_2965_ = v___x_2957_;
goto v_reusejp_2964_;
}
else
{
lean_object* v_reuseFailAlloc_2969_; 
v_reuseFailAlloc_2969_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2969_, 0, v___x_2963_);
lean_ctor_set(v_reuseFailAlloc_2969_, 1, v_k_2959_);
lean_ctor_set(v_reuseFailAlloc_2969_, 2, v_v_2960_);
lean_ctor_set(v_reuseFailAlloc_2969_, 3, v_tree_2884_);
lean_ctor_set(v_reuseFailAlloc_2969_, 4, v_l_2876_);
v___x_2965_ = v_reuseFailAlloc_2969_;
goto v_reusejp_2964_;
}
v_reusejp_2964_:
{
lean_object* v___x_2967_; 
if (v_isShared_2882_ == 0)
{
lean_ctor_set(v___x_2881_, 4, v_r_2877_);
lean_ctor_set(v___x_2881_, 3, v___x_2965_);
lean_ctor_set(v___x_2881_, 2, v_v_2875_);
lean_ctor_set(v___x_2881_, 1, v_k_2874_);
lean_ctor_set(v___x_2881_, 0, v___x_2962_);
v___x_2967_ = v___x_2881_;
goto v_reusejp_2966_;
}
else
{
lean_object* v_reuseFailAlloc_2968_; 
v_reuseFailAlloc_2968_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2968_, 0, v___x_2962_);
lean_ctor_set(v_reuseFailAlloc_2968_, 1, v_k_2874_);
lean_ctor_set(v_reuseFailAlloc_2968_, 2, v_v_2875_);
lean_ctor_set(v_reuseFailAlloc_2968_, 3, v___x_2965_);
lean_ctor_set(v_reuseFailAlloc_2968_, 4, v_r_2877_);
v___x_2967_ = v_reuseFailAlloc_2968_;
goto v_reusejp_2966_;
}
v_reusejp_2966_:
{
return v___x_2967_;
}
}
}
else
{
lean_object* v_k_2970_; lean_object* v_v_2971_; lean_object* v_k_2972_; lean_object* v_v_2973_; lean_object* v___x_2975_; uint8_t v_isShared_2976_; uint8_t v_isSharedCheck_2987_; 
lean_dec(v_size_2873_);
v_k_2970_ = lean_ctor_get(v___x_2883_, 0);
lean_inc(v_k_2970_);
v_v_2971_ = lean_ctor_get(v___x_2883_, 1);
lean_inc(v_v_2971_);
lean_dec_ref(v___x_2883_);
v_k_2972_ = lean_ctor_get(v_l_2876_, 1);
v_v_2973_ = lean_ctor_get(v_l_2876_, 2);
v_isSharedCheck_2987_ = !lean_is_exclusive(v_l_2876_);
if (v_isSharedCheck_2987_ == 0)
{
lean_object* v_unused_2988_; lean_object* v_unused_2989_; lean_object* v_unused_2990_; 
v_unused_2988_ = lean_ctor_get(v_l_2876_, 4);
lean_dec(v_unused_2988_);
v_unused_2989_ = lean_ctor_get(v_l_2876_, 3);
lean_dec(v_unused_2989_);
v_unused_2990_ = lean_ctor_get(v_l_2876_, 0);
lean_dec(v_unused_2990_);
v___x_2975_ = v_l_2876_;
v_isShared_2976_ = v_isSharedCheck_2987_;
goto v_resetjp_2974_;
}
else
{
lean_inc(v_v_2973_);
lean_inc(v_k_2972_);
lean_dec(v_l_2876_);
v___x_2975_ = lean_box(0);
v_isShared_2976_ = v_isSharedCheck_2987_;
goto v_resetjp_2974_;
}
v_resetjp_2974_:
{
lean_object* v___x_2977_; lean_object* v___x_2979_; 
v___x_2977_ = lean_unsigned_to_nat(3u);
if (v_isShared_2976_ == 0)
{
lean_ctor_set(v___x_2975_, 4, v_r_2877_);
lean_ctor_set(v___x_2975_, 3, v_r_2877_);
lean_ctor_set(v___x_2975_, 2, v_v_2971_);
lean_ctor_set(v___x_2975_, 1, v_k_2970_);
lean_ctor_set(v___x_2975_, 0, v___x_2878_);
v___x_2979_ = v___x_2975_;
goto v_reusejp_2978_;
}
else
{
lean_object* v_reuseFailAlloc_2986_; 
v_reuseFailAlloc_2986_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2986_, 0, v___x_2878_);
lean_ctor_set(v_reuseFailAlloc_2986_, 1, v_k_2970_);
lean_ctor_set(v_reuseFailAlloc_2986_, 2, v_v_2971_);
lean_ctor_set(v_reuseFailAlloc_2986_, 3, v_r_2877_);
lean_ctor_set(v_reuseFailAlloc_2986_, 4, v_r_2877_);
v___x_2979_ = v_reuseFailAlloc_2986_;
goto v_reusejp_2978_;
}
v_reusejp_2978_:
{
lean_object* v___x_2981_; 
if (v_isShared_2958_ == 0)
{
lean_ctor_set(v___x_2957_, 3, v_r_2877_);
lean_ctor_set(v___x_2957_, 0, v___x_2878_);
v___x_2981_ = v___x_2957_;
goto v_reusejp_2980_;
}
else
{
lean_object* v_reuseFailAlloc_2985_; 
v_reuseFailAlloc_2985_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2985_, 0, v___x_2878_);
lean_ctor_set(v_reuseFailAlloc_2985_, 1, v_k_2874_);
lean_ctor_set(v_reuseFailAlloc_2985_, 2, v_v_2875_);
lean_ctor_set(v_reuseFailAlloc_2985_, 3, v_r_2877_);
lean_ctor_set(v_reuseFailAlloc_2985_, 4, v_r_2877_);
v___x_2981_ = v_reuseFailAlloc_2985_;
goto v_reusejp_2980_;
}
v_reusejp_2980_:
{
lean_object* v___x_2983_; 
if (v_isShared_2882_ == 0)
{
lean_ctor_set(v___x_2881_, 4, v___x_2981_);
lean_ctor_set(v___x_2881_, 3, v___x_2979_);
lean_ctor_set(v___x_2881_, 2, v_v_2973_);
lean_ctor_set(v___x_2881_, 1, v_k_2972_);
lean_ctor_set(v___x_2881_, 0, v___x_2977_);
v___x_2983_ = v___x_2881_;
goto v_reusejp_2982_;
}
else
{
lean_object* v_reuseFailAlloc_2984_; 
v_reuseFailAlloc_2984_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2984_, 0, v___x_2977_);
lean_ctor_set(v_reuseFailAlloc_2984_, 1, v_k_2972_);
lean_ctor_set(v_reuseFailAlloc_2984_, 2, v_v_2973_);
lean_ctor_set(v_reuseFailAlloc_2984_, 3, v___x_2979_);
lean_ctor_set(v_reuseFailAlloc_2984_, 4, v___x_2981_);
v___x_2983_ = v_reuseFailAlloc_2984_;
goto v_reusejp_2982_;
}
v_reusejp_2982_:
{
return v___x_2983_;
}
}
}
}
}
}
else
{
if (lean_obj_tag(v_r_2877_) == 0)
{
lean_object* v_k_2991_; lean_object* v_v_2992_; lean_object* v___x_2993_; lean_object* v___x_2995_; 
lean_dec(v_size_2873_);
v_k_2991_ = lean_ctor_get(v___x_2883_, 0);
lean_inc(v_k_2991_);
v_v_2992_ = lean_ctor_get(v___x_2883_, 1);
lean_inc(v_v_2992_);
lean_dec_ref(v___x_2883_);
v___x_2993_ = lean_unsigned_to_nat(3u);
if (v_isShared_2958_ == 0)
{
lean_ctor_set(v___x_2957_, 4, v_l_2876_);
lean_ctor_set(v___x_2957_, 2, v_v_2992_);
lean_ctor_set(v___x_2957_, 1, v_k_2991_);
lean_ctor_set(v___x_2957_, 0, v___x_2878_);
v___x_2995_ = v___x_2957_;
goto v_reusejp_2994_;
}
else
{
lean_object* v_reuseFailAlloc_2999_; 
v_reuseFailAlloc_2999_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2999_, 0, v___x_2878_);
lean_ctor_set(v_reuseFailAlloc_2999_, 1, v_k_2991_);
lean_ctor_set(v_reuseFailAlloc_2999_, 2, v_v_2992_);
lean_ctor_set(v_reuseFailAlloc_2999_, 3, v_l_2876_);
lean_ctor_set(v_reuseFailAlloc_2999_, 4, v_l_2876_);
v___x_2995_ = v_reuseFailAlloc_2999_;
goto v_reusejp_2994_;
}
v_reusejp_2994_:
{
lean_object* v___x_2997_; 
if (v_isShared_2882_ == 0)
{
lean_ctor_set(v___x_2881_, 4, v_r_2877_);
lean_ctor_set(v___x_2881_, 3, v___x_2995_);
lean_ctor_set(v___x_2881_, 2, v_v_2875_);
lean_ctor_set(v___x_2881_, 1, v_k_2874_);
lean_ctor_set(v___x_2881_, 0, v___x_2993_);
v___x_2997_ = v___x_2881_;
goto v_reusejp_2996_;
}
else
{
lean_object* v_reuseFailAlloc_2998_; 
v_reuseFailAlloc_2998_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2998_, 0, v___x_2993_);
lean_ctor_set(v_reuseFailAlloc_2998_, 1, v_k_2874_);
lean_ctor_set(v_reuseFailAlloc_2998_, 2, v_v_2875_);
lean_ctor_set(v_reuseFailAlloc_2998_, 3, v___x_2995_);
lean_ctor_set(v_reuseFailAlloc_2998_, 4, v_r_2877_);
v___x_2997_ = v_reuseFailAlloc_2998_;
goto v_reusejp_2996_;
}
v_reusejp_2996_:
{
return v___x_2997_;
}
}
}
else
{
lean_object* v_k_3000_; lean_object* v_v_3001_; lean_object* v___x_3003_; 
v_k_3000_ = lean_ctor_get(v___x_2883_, 0);
lean_inc(v_k_3000_);
v_v_3001_ = lean_ctor_get(v___x_2883_, 1);
lean_inc(v_v_3001_);
lean_dec_ref(v___x_2883_);
if (v_isShared_2958_ == 0)
{
lean_ctor_set(v___x_2957_, 3, v_r_2877_);
v___x_3003_ = v___x_2957_;
goto v_reusejp_3002_;
}
else
{
lean_object* v_reuseFailAlloc_3008_; 
v_reuseFailAlloc_3008_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3008_, 0, v_size_2873_);
lean_ctor_set(v_reuseFailAlloc_3008_, 1, v_k_2874_);
lean_ctor_set(v_reuseFailAlloc_3008_, 2, v_v_2875_);
lean_ctor_set(v_reuseFailAlloc_3008_, 3, v_r_2877_);
lean_ctor_set(v_reuseFailAlloc_3008_, 4, v_r_2877_);
v___x_3003_ = v_reuseFailAlloc_3008_;
goto v_reusejp_3002_;
}
v_reusejp_3002_:
{
lean_object* v___x_3004_; lean_object* v___x_3006_; 
v___x_3004_ = lean_unsigned_to_nat(2u);
if (v_isShared_2882_ == 0)
{
lean_ctor_set(v___x_2881_, 4, v___x_3003_);
lean_ctor_set(v___x_2881_, 3, v_r_2877_);
lean_ctor_set(v___x_2881_, 2, v_v_3001_);
lean_ctor_set(v___x_2881_, 1, v_k_3000_);
lean_ctor_set(v___x_2881_, 0, v___x_3004_);
v___x_3006_ = v___x_2881_;
goto v_reusejp_3005_;
}
else
{
lean_object* v_reuseFailAlloc_3007_; 
v_reuseFailAlloc_3007_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3007_, 0, v___x_3004_);
lean_ctor_set(v_reuseFailAlloc_3007_, 1, v_k_3000_);
lean_ctor_set(v_reuseFailAlloc_3007_, 2, v_v_3001_);
lean_ctor_set(v_reuseFailAlloc_3007_, 3, v_r_2877_);
lean_ctor_set(v_reuseFailAlloc_3007_, 4, v___x_3003_);
v___x_3006_ = v_reuseFailAlloc_3007_;
goto v_reusejp_3005_;
}
v_reusejp_3005_:
{
return v___x_3006_;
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
lean_object* v___x_3022_; uint8_t v_isShared_3023_; uint8_t v_isSharedCheck_3173_; 
lean_inc(v_r_2877_);
lean_inc(v_v_2875_);
lean_inc(v_k_2874_);
v_isSharedCheck_3173_ = !lean_is_exclusive(v_r_2689_);
if (v_isSharedCheck_3173_ == 0)
{
lean_object* v_unused_3174_; lean_object* v_unused_3175_; lean_object* v_unused_3176_; lean_object* v_unused_3177_; lean_object* v_unused_3178_; 
v_unused_3174_ = lean_ctor_get(v_r_2689_, 4);
lean_dec(v_unused_3174_);
v_unused_3175_ = lean_ctor_get(v_r_2689_, 3);
lean_dec(v_unused_3175_);
v_unused_3176_ = lean_ctor_get(v_r_2689_, 2);
lean_dec(v_unused_3176_);
v_unused_3177_ = lean_ctor_get(v_r_2689_, 1);
lean_dec(v_unused_3177_);
v_unused_3178_ = lean_ctor_get(v_r_2689_, 0);
lean_dec(v_unused_3178_);
v___x_3022_ = v_r_2689_;
v_isShared_3023_ = v_isSharedCheck_3173_;
goto v_resetjp_3021_;
}
else
{
lean_dec(v_r_2689_);
v___x_3022_ = lean_box(0);
v_isShared_3023_ = v_isSharedCheck_3173_;
goto v_resetjp_3021_;
}
v_resetjp_3021_:
{
lean_object* v___x_3024_; lean_object* v_tree_3025_; 
v___x_3024_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_2874_, v_v_2875_, v_l_2876_, v_r_2877_);
v_tree_3025_ = lean_ctor_get(v___x_3024_, 2);
lean_inc(v_tree_3025_);
if (lean_obj_tag(v_tree_3025_) == 0)
{
lean_object* v_k_3026_; lean_object* v_v_3027_; lean_object* v_size_3028_; lean_object* v___x_3029_; lean_object* v___x_3030_; uint8_t v___x_3031_; 
v_k_3026_ = lean_ctor_get(v___x_3024_, 0);
lean_inc(v_k_3026_);
v_v_3027_ = lean_ctor_get(v___x_3024_, 1);
lean_inc(v_v_3027_);
lean_dec_ref(v___x_3024_);
v_size_3028_ = lean_ctor_get(v_tree_3025_, 0);
v___x_3029_ = lean_unsigned_to_nat(3u);
v___x_3030_ = lean_nat_mul(v___x_3029_, v_size_3028_);
v___x_3031_ = lean_nat_dec_lt(v___x_3030_, v_size_2868_);
lean_dec(v___x_3030_);
if (v___x_3031_ == 0)
{
lean_object* v___x_3032_; lean_object* v___x_3033_; lean_object* v___x_3035_; 
lean_dec(v_r_2872_);
v___x_3032_ = lean_nat_add(v___x_2878_, v_size_2868_);
v___x_3033_ = lean_nat_add(v___x_3032_, v_size_3028_);
lean_dec(v___x_3032_);
if (v_isShared_3023_ == 0)
{
lean_ctor_set(v___x_3022_, 4, v_tree_3025_);
lean_ctor_set(v___x_3022_, 3, v_l_2688_);
lean_ctor_set(v___x_3022_, 2, v_v_3027_);
lean_ctor_set(v___x_3022_, 1, v_k_3026_);
lean_ctor_set(v___x_3022_, 0, v___x_3033_);
v___x_3035_ = v___x_3022_;
goto v_reusejp_3034_;
}
else
{
lean_object* v_reuseFailAlloc_3036_; 
v_reuseFailAlloc_3036_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3036_, 0, v___x_3033_);
lean_ctor_set(v_reuseFailAlloc_3036_, 1, v_k_3026_);
lean_ctor_set(v_reuseFailAlloc_3036_, 2, v_v_3027_);
lean_ctor_set(v_reuseFailAlloc_3036_, 3, v_l_2688_);
lean_ctor_set(v_reuseFailAlloc_3036_, 4, v_tree_3025_);
v___x_3035_ = v_reuseFailAlloc_3036_;
goto v_reusejp_3034_;
}
v_reusejp_3034_:
{
return v___x_3035_;
}
}
else
{
lean_object* v___x_3038_; uint8_t v_isShared_3039_; uint8_t v_isSharedCheck_3102_; 
lean_inc(v_l_2871_);
lean_inc(v_v_2870_);
lean_inc(v_k_2869_);
lean_inc(v_size_2868_);
v_isSharedCheck_3102_ = !lean_is_exclusive(v_l_2688_);
if (v_isSharedCheck_3102_ == 0)
{
lean_object* v_unused_3103_; lean_object* v_unused_3104_; lean_object* v_unused_3105_; lean_object* v_unused_3106_; lean_object* v_unused_3107_; 
v_unused_3103_ = lean_ctor_get(v_l_2688_, 4);
lean_dec(v_unused_3103_);
v_unused_3104_ = lean_ctor_get(v_l_2688_, 3);
lean_dec(v_unused_3104_);
v_unused_3105_ = lean_ctor_get(v_l_2688_, 2);
lean_dec(v_unused_3105_);
v_unused_3106_ = lean_ctor_get(v_l_2688_, 1);
lean_dec(v_unused_3106_);
v_unused_3107_ = lean_ctor_get(v_l_2688_, 0);
lean_dec(v_unused_3107_);
v___x_3038_ = v_l_2688_;
v_isShared_3039_ = v_isSharedCheck_3102_;
goto v_resetjp_3037_;
}
else
{
lean_dec(v_l_2688_);
v___x_3038_ = lean_box(0);
v_isShared_3039_ = v_isSharedCheck_3102_;
goto v_resetjp_3037_;
}
v_resetjp_3037_:
{
lean_object* v_size_3040_; lean_object* v_size_3041_; lean_object* v_k_3042_; lean_object* v_v_3043_; lean_object* v_l_3044_; lean_object* v_r_3045_; lean_object* v___x_3046_; lean_object* v___x_3047_; uint8_t v___x_3048_; 
v_size_3040_ = lean_ctor_get(v_l_2871_, 0);
v_size_3041_ = lean_ctor_get(v_r_2872_, 0);
v_k_3042_ = lean_ctor_get(v_r_2872_, 1);
v_v_3043_ = lean_ctor_get(v_r_2872_, 2);
v_l_3044_ = lean_ctor_get(v_r_2872_, 3);
v_r_3045_ = lean_ctor_get(v_r_2872_, 4);
v___x_3046_ = lean_unsigned_to_nat(2u);
v___x_3047_ = lean_nat_mul(v___x_3046_, v_size_3040_);
v___x_3048_ = lean_nat_dec_lt(v_size_3041_, v___x_3047_);
lean_dec(v___x_3047_);
if (v___x_3048_ == 0)
{
lean_object* v___x_3050_; uint8_t v_isShared_3051_; uint8_t v_isSharedCheck_3086_; 
lean_inc(v_r_3045_);
lean_inc(v_l_3044_);
lean_inc(v_v_3043_);
lean_inc(v_k_3042_);
lean_del_object(v___x_3038_);
v_isSharedCheck_3086_ = !lean_is_exclusive(v_r_2872_);
if (v_isSharedCheck_3086_ == 0)
{
lean_object* v_unused_3087_; lean_object* v_unused_3088_; lean_object* v_unused_3089_; lean_object* v_unused_3090_; lean_object* v_unused_3091_; 
v_unused_3087_ = lean_ctor_get(v_r_2872_, 4);
lean_dec(v_unused_3087_);
v_unused_3088_ = lean_ctor_get(v_r_2872_, 3);
lean_dec(v_unused_3088_);
v_unused_3089_ = lean_ctor_get(v_r_2872_, 2);
lean_dec(v_unused_3089_);
v_unused_3090_ = lean_ctor_get(v_r_2872_, 1);
lean_dec(v_unused_3090_);
v_unused_3091_ = lean_ctor_get(v_r_2872_, 0);
lean_dec(v_unused_3091_);
v___x_3050_ = v_r_2872_;
v_isShared_3051_ = v_isSharedCheck_3086_;
goto v_resetjp_3049_;
}
else
{
lean_dec(v_r_2872_);
v___x_3050_ = lean_box(0);
v_isShared_3051_ = v_isSharedCheck_3086_;
goto v_resetjp_3049_;
}
v_resetjp_3049_:
{
lean_object* v___x_3052_; lean_object* v___x_3053_; lean_object* v___y_3055_; lean_object* v___y_3056_; lean_object* v___y_3057_; lean_object* v___x_3074_; lean_object* v___y_3076_; 
v___x_3052_ = lean_nat_add(v___x_2878_, v_size_2868_);
lean_dec(v_size_2868_);
v___x_3053_ = lean_nat_add(v___x_3052_, v_size_3028_);
lean_dec(v___x_3052_);
v___x_3074_ = lean_nat_add(v___x_2878_, v_size_3040_);
if (lean_obj_tag(v_l_3044_) == 0)
{
lean_object* v_size_3084_; 
v_size_3084_ = lean_ctor_get(v_l_3044_, 0);
lean_inc(v_size_3084_);
v___y_3076_ = v_size_3084_;
goto v___jp_3075_;
}
else
{
lean_object* v___x_3085_; 
v___x_3085_ = lean_unsigned_to_nat(0u);
v___y_3076_ = v___x_3085_;
goto v___jp_3075_;
}
v___jp_3054_:
{
lean_object* v___x_3058_; lean_object* v___x_3060_; 
v___x_3058_ = lean_nat_add(v___y_3056_, v___y_3057_);
lean_dec(v___y_3057_);
lean_dec(v___y_3056_);
lean_inc_ref(v_tree_3025_);
if (v_isShared_3051_ == 0)
{
lean_ctor_set(v___x_3050_, 4, v_tree_3025_);
lean_ctor_set(v___x_3050_, 3, v_r_3045_);
lean_ctor_set(v___x_3050_, 2, v_v_3027_);
lean_ctor_set(v___x_3050_, 1, v_k_3026_);
lean_ctor_set(v___x_3050_, 0, v___x_3058_);
v___x_3060_ = v___x_3050_;
goto v_reusejp_3059_;
}
else
{
lean_object* v_reuseFailAlloc_3073_; 
v_reuseFailAlloc_3073_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3073_, 0, v___x_3058_);
lean_ctor_set(v_reuseFailAlloc_3073_, 1, v_k_3026_);
lean_ctor_set(v_reuseFailAlloc_3073_, 2, v_v_3027_);
lean_ctor_set(v_reuseFailAlloc_3073_, 3, v_r_3045_);
lean_ctor_set(v_reuseFailAlloc_3073_, 4, v_tree_3025_);
v___x_3060_ = v_reuseFailAlloc_3073_;
goto v_reusejp_3059_;
}
v_reusejp_3059_:
{
lean_object* v___x_3062_; uint8_t v_isShared_3063_; uint8_t v_isSharedCheck_3067_; 
v_isSharedCheck_3067_ = !lean_is_exclusive(v_tree_3025_);
if (v_isSharedCheck_3067_ == 0)
{
lean_object* v_unused_3068_; lean_object* v_unused_3069_; lean_object* v_unused_3070_; lean_object* v_unused_3071_; lean_object* v_unused_3072_; 
v_unused_3068_ = lean_ctor_get(v_tree_3025_, 4);
lean_dec(v_unused_3068_);
v_unused_3069_ = lean_ctor_get(v_tree_3025_, 3);
lean_dec(v_unused_3069_);
v_unused_3070_ = lean_ctor_get(v_tree_3025_, 2);
lean_dec(v_unused_3070_);
v_unused_3071_ = lean_ctor_get(v_tree_3025_, 1);
lean_dec(v_unused_3071_);
v_unused_3072_ = lean_ctor_get(v_tree_3025_, 0);
lean_dec(v_unused_3072_);
v___x_3062_ = v_tree_3025_;
v_isShared_3063_ = v_isSharedCheck_3067_;
goto v_resetjp_3061_;
}
else
{
lean_dec(v_tree_3025_);
v___x_3062_ = lean_box(0);
v_isShared_3063_ = v_isSharedCheck_3067_;
goto v_resetjp_3061_;
}
v_resetjp_3061_:
{
lean_object* v___x_3065_; 
if (v_isShared_3063_ == 0)
{
lean_ctor_set(v___x_3062_, 4, v___x_3060_);
lean_ctor_set(v___x_3062_, 3, v___y_3055_);
lean_ctor_set(v___x_3062_, 2, v_v_3043_);
lean_ctor_set(v___x_3062_, 1, v_k_3042_);
lean_ctor_set(v___x_3062_, 0, v___x_3053_);
v___x_3065_ = v___x_3062_;
goto v_reusejp_3064_;
}
else
{
lean_object* v_reuseFailAlloc_3066_; 
v_reuseFailAlloc_3066_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3066_, 0, v___x_3053_);
lean_ctor_set(v_reuseFailAlloc_3066_, 1, v_k_3042_);
lean_ctor_set(v_reuseFailAlloc_3066_, 2, v_v_3043_);
lean_ctor_set(v_reuseFailAlloc_3066_, 3, v___y_3055_);
lean_ctor_set(v_reuseFailAlloc_3066_, 4, v___x_3060_);
v___x_3065_ = v_reuseFailAlloc_3066_;
goto v_reusejp_3064_;
}
v_reusejp_3064_:
{
return v___x_3065_;
}
}
}
}
v___jp_3075_:
{
lean_object* v___x_3077_; lean_object* v___x_3079_; 
v___x_3077_ = lean_nat_add(v___x_3074_, v___y_3076_);
lean_dec(v___y_3076_);
lean_dec(v___x_3074_);
if (v_isShared_3023_ == 0)
{
lean_ctor_set(v___x_3022_, 4, v_l_3044_);
lean_ctor_set(v___x_3022_, 3, v_l_2871_);
lean_ctor_set(v___x_3022_, 2, v_v_2870_);
lean_ctor_set(v___x_3022_, 1, v_k_2869_);
lean_ctor_set(v___x_3022_, 0, v___x_3077_);
v___x_3079_ = v___x_3022_;
goto v_reusejp_3078_;
}
else
{
lean_object* v_reuseFailAlloc_3083_; 
v_reuseFailAlloc_3083_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3083_, 0, v___x_3077_);
lean_ctor_set(v_reuseFailAlloc_3083_, 1, v_k_2869_);
lean_ctor_set(v_reuseFailAlloc_3083_, 2, v_v_2870_);
lean_ctor_set(v_reuseFailAlloc_3083_, 3, v_l_2871_);
lean_ctor_set(v_reuseFailAlloc_3083_, 4, v_l_3044_);
v___x_3079_ = v_reuseFailAlloc_3083_;
goto v_reusejp_3078_;
}
v_reusejp_3078_:
{
lean_object* v___x_3080_; 
v___x_3080_ = lean_nat_add(v___x_2878_, v_size_3028_);
if (lean_obj_tag(v_r_3045_) == 0)
{
lean_object* v_size_3081_; 
v_size_3081_ = lean_ctor_get(v_r_3045_, 0);
lean_inc(v_size_3081_);
v___y_3055_ = v___x_3079_;
v___y_3056_ = v___x_3080_;
v___y_3057_ = v_size_3081_;
goto v___jp_3054_;
}
else
{
lean_object* v___x_3082_; 
v___x_3082_ = lean_unsigned_to_nat(0u);
v___y_3055_ = v___x_3079_;
v___y_3056_ = v___x_3080_;
v___y_3057_ = v___x_3082_;
goto v___jp_3054_;
}
}
}
}
}
else
{
lean_object* v___x_3092_; lean_object* v___x_3093_; lean_object* v___x_3094_; lean_object* v___x_3095_; lean_object* v___x_3097_; 
v___x_3092_ = lean_nat_add(v___x_2878_, v_size_2868_);
lean_dec(v_size_2868_);
v___x_3093_ = lean_nat_add(v___x_3092_, v_size_3028_);
lean_dec(v___x_3092_);
v___x_3094_ = lean_nat_add(v___x_2878_, v_size_3028_);
v___x_3095_ = lean_nat_add(v___x_3094_, v_size_3041_);
lean_dec(v___x_3094_);
if (v_isShared_3023_ == 0)
{
lean_ctor_set(v___x_3022_, 4, v_tree_3025_);
lean_ctor_set(v___x_3022_, 3, v_r_2872_);
lean_ctor_set(v___x_3022_, 2, v_v_3027_);
lean_ctor_set(v___x_3022_, 1, v_k_3026_);
lean_ctor_set(v___x_3022_, 0, v___x_3095_);
v___x_3097_ = v___x_3022_;
goto v_reusejp_3096_;
}
else
{
lean_object* v_reuseFailAlloc_3101_; 
v_reuseFailAlloc_3101_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3101_, 0, v___x_3095_);
lean_ctor_set(v_reuseFailAlloc_3101_, 1, v_k_3026_);
lean_ctor_set(v_reuseFailAlloc_3101_, 2, v_v_3027_);
lean_ctor_set(v_reuseFailAlloc_3101_, 3, v_r_2872_);
lean_ctor_set(v_reuseFailAlloc_3101_, 4, v_tree_3025_);
v___x_3097_ = v_reuseFailAlloc_3101_;
goto v_reusejp_3096_;
}
v_reusejp_3096_:
{
lean_object* v___x_3099_; 
if (v_isShared_3039_ == 0)
{
lean_ctor_set(v___x_3038_, 4, v___x_3097_);
lean_ctor_set(v___x_3038_, 0, v___x_3093_);
v___x_3099_ = v___x_3038_;
goto v_reusejp_3098_;
}
else
{
lean_object* v_reuseFailAlloc_3100_; 
v_reuseFailAlloc_3100_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3100_, 0, v___x_3093_);
lean_ctor_set(v_reuseFailAlloc_3100_, 1, v_k_2869_);
lean_ctor_set(v_reuseFailAlloc_3100_, 2, v_v_2870_);
lean_ctor_set(v_reuseFailAlloc_3100_, 3, v_l_2871_);
lean_ctor_set(v_reuseFailAlloc_3100_, 4, v___x_3097_);
v___x_3099_ = v_reuseFailAlloc_3100_;
goto v_reusejp_3098_;
}
v_reusejp_3098_:
{
return v___x_3099_;
}
}
}
}
}
}
else
{
if (lean_obj_tag(v_l_2871_) == 0)
{
lean_object* v___x_3109_; uint8_t v_isShared_3110_; uint8_t v_isSharedCheck_3131_; 
lean_inc_ref(v_l_2871_);
lean_inc(v_v_2870_);
lean_inc(v_k_2869_);
lean_inc(v_size_2868_);
v_isSharedCheck_3131_ = !lean_is_exclusive(v_l_2688_);
if (v_isSharedCheck_3131_ == 0)
{
lean_object* v_unused_3132_; lean_object* v_unused_3133_; lean_object* v_unused_3134_; lean_object* v_unused_3135_; lean_object* v_unused_3136_; 
v_unused_3132_ = lean_ctor_get(v_l_2688_, 4);
lean_dec(v_unused_3132_);
v_unused_3133_ = lean_ctor_get(v_l_2688_, 3);
lean_dec(v_unused_3133_);
v_unused_3134_ = lean_ctor_get(v_l_2688_, 2);
lean_dec(v_unused_3134_);
v_unused_3135_ = lean_ctor_get(v_l_2688_, 1);
lean_dec(v_unused_3135_);
v_unused_3136_ = lean_ctor_get(v_l_2688_, 0);
lean_dec(v_unused_3136_);
v___x_3109_ = v_l_2688_;
v_isShared_3110_ = v_isSharedCheck_3131_;
goto v_resetjp_3108_;
}
else
{
lean_dec(v_l_2688_);
v___x_3109_ = lean_box(0);
v_isShared_3110_ = v_isSharedCheck_3131_;
goto v_resetjp_3108_;
}
v_resetjp_3108_:
{
if (lean_obj_tag(v_r_2872_) == 0)
{
lean_object* v_k_3111_; lean_object* v_v_3112_; lean_object* v_size_3113_; lean_object* v___x_3114_; lean_object* v___x_3115_; lean_object* v___x_3117_; 
v_k_3111_ = lean_ctor_get(v___x_3024_, 0);
lean_inc(v_k_3111_);
v_v_3112_ = lean_ctor_get(v___x_3024_, 1);
lean_inc(v_v_3112_);
lean_dec_ref(v___x_3024_);
v_size_3113_ = lean_ctor_get(v_r_2872_, 0);
v___x_3114_ = lean_nat_add(v___x_2878_, v_size_2868_);
lean_dec(v_size_2868_);
v___x_3115_ = lean_nat_add(v___x_2878_, v_size_3113_);
if (v_isShared_3023_ == 0)
{
lean_ctor_set(v___x_3022_, 4, v_tree_3025_);
lean_ctor_set(v___x_3022_, 3, v_r_2872_);
lean_ctor_set(v___x_3022_, 2, v_v_3112_);
lean_ctor_set(v___x_3022_, 1, v_k_3111_);
lean_ctor_set(v___x_3022_, 0, v___x_3115_);
v___x_3117_ = v___x_3022_;
goto v_reusejp_3116_;
}
else
{
lean_object* v_reuseFailAlloc_3121_; 
v_reuseFailAlloc_3121_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3121_, 0, v___x_3115_);
lean_ctor_set(v_reuseFailAlloc_3121_, 1, v_k_3111_);
lean_ctor_set(v_reuseFailAlloc_3121_, 2, v_v_3112_);
lean_ctor_set(v_reuseFailAlloc_3121_, 3, v_r_2872_);
lean_ctor_set(v_reuseFailAlloc_3121_, 4, v_tree_3025_);
v___x_3117_ = v_reuseFailAlloc_3121_;
goto v_reusejp_3116_;
}
v_reusejp_3116_:
{
lean_object* v___x_3119_; 
if (v_isShared_3110_ == 0)
{
lean_ctor_set(v___x_3109_, 4, v___x_3117_);
lean_ctor_set(v___x_3109_, 0, v___x_3114_);
v___x_3119_ = v___x_3109_;
goto v_reusejp_3118_;
}
else
{
lean_object* v_reuseFailAlloc_3120_; 
v_reuseFailAlloc_3120_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3120_, 0, v___x_3114_);
lean_ctor_set(v_reuseFailAlloc_3120_, 1, v_k_2869_);
lean_ctor_set(v_reuseFailAlloc_3120_, 2, v_v_2870_);
lean_ctor_set(v_reuseFailAlloc_3120_, 3, v_l_2871_);
lean_ctor_set(v_reuseFailAlloc_3120_, 4, v___x_3117_);
v___x_3119_ = v_reuseFailAlloc_3120_;
goto v_reusejp_3118_;
}
v_reusejp_3118_:
{
return v___x_3119_;
}
}
}
else
{
lean_object* v_k_3122_; lean_object* v_v_3123_; lean_object* v___x_3124_; lean_object* v___x_3126_; 
lean_dec(v_size_2868_);
v_k_3122_ = lean_ctor_get(v___x_3024_, 0);
lean_inc(v_k_3122_);
v_v_3123_ = lean_ctor_get(v___x_3024_, 1);
lean_inc(v_v_3123_);
lean_dec_ref(v___x_3024_);
v___x_3124_ = lean_unsigned_to_nat(3u);
if (v_isShared_3023_ == 0)
{
lean_ctor_set(v___x_3022_, 4, v_r_2872_);
lean_ctor_set(v___x_3022_, 3, v_r_2872_);
lean_ctor_set(v___x_3022_, 2, v_v_3123_);
lean_ctor_set(v___x_3022_, 1, v_k_3122_);
lean_ctor_set(v___x_3022_, 0, v___x_2878_);
v___x_3126_ = v___x_3022_;
goto v_reusejp_3125_;
}
else
{
lean_object* v_reuseFailAlloc_3130_; 
v_reuseFailAlloc_3130_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3130_, 0, v___x_2878_);
lean_ctor_set(v_reuseFailAlloc_3130_, 1, v_k_3122_);
lean_ctor_set(v_reuseFailAlloc_3130_, 2, v_v_3123_);
lean_ctor_set(v_reuseFailAlloc_3130_, 3, v_r_2872_);
lean_ctor_set(v_reuseFailAlloc_3130_, 4, v_r_2872_);
v___x_3126_ = v_reuseFailAlloc_3130_;
goto v_reusejp_3125_;
}
v_reusejp_3125_:
{
lean_object* v___x_3128_; 
if (v_isShared_3110_ == 0)
{
lean_ctor_set(v___x_3109_, 4, v___x_3126_);
lean_ctor_set(v___x_3109_, 0, v___x_3124_);
v___x_3128_ = v___x_3109_;
goto v_reusejp_3127_;
}
else
{
lean_object* v_reuseFailAlloc_3129_; 
v_reuseFailAlloc_3129_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3129_, 0, v___x_3124_);
lean_ctor_set(v_reuseFailAlloc_3129_, 1, v_k_2869_);
lean_ctor_set(v_reuseFailAlloc_3129_, 2, v_v_2870_);
lean_ctor_set(v_reuseFailAlloc_3129_, 3, v_l_2871_);
lean_ctor_set(v_reuseFailAlloc_3129_, 4, v___x_3126_);
v___x_3128_ = v_reuseFailAlloc_3129_;
goto v_reusejp_3127_;
}
v_reusejp_3127_:
{
return v___x_3128_;
}
}
}
}
}
else
{
if (lean_obj_tag(v_r_2872_) == 0)
{
lean_object* v___x_3138_; uint8_t v_isShared_3139_; uint8_t v_isSharedCheck_3161_; 
lean_inc(v_l_2871_);
lean_inc(v_v_2870_);
lean_inc(v_k_2869_);
v_isSharedCheck_3161_ = !lean_is_exclusive(v_l_2688_);
if (v_isSharedCheck_3161_ == 0)
{
lean_object* v_unused_3162_; lean_object* v_unused_3163_; lean_object* v_unused_3164_; lean_object* v_unused_3165_; lean_object* v_unused_3166_; 
v_unused_3162_ = lean_ctor_get(v_l_2688_, 4);
lean_dec(v_unused_3162_);
v_unused_3163_ = lean_ctor_get(v_l_2688_, 3);
lean_dec(v_unused_3163_);
v_unused_3164_ = lean_ctor_get(v_l_2688_, 2);
lean_dec(v_unused_3164_);
v_unused_3165_ = lean_ctor_get(v_l_2688_, 1);
lean_dec(v_unused_3165_);
v_unused_3166_ = lean_ctor_get(v_l_2688_, 0);
lean_dec(v_unused_3166_);
v___x_3138_ = v_l_2688_;
v_isShared_3139_ = v_isSharedCheck_3161_;
goto v_resetjp_3137_;
}
else
{
lean_dec(v_l_2688_);
v___x_3138_ = lean_box(0);
v_isShared_3139_ = v_isSharedCheck_3161_;
goto v_resetjp_3137_;
}
v_resetjp_3137_:
{
lean_object* v_k_3140_; lean_object* v_v_3141_; lean_object* v_k_3142_; lean_object* v_v_3143_; lean_object* v___x_3145_; uint8_t v_isShared_3146_; uint8_t v_isSharedCheck_3157_; 
v_k_3140_ = lean_ctor_get(v___x_3024_, 0);
lean_inc(v_k_3140_);
v_v_3141_ = lean_ctor_get(v___x_3024_, 1);
lean_inc(v_v_3141_);
lean_dec_ref(v___x_3024_);
v_k_3142_ = lean_ctor_get(v_r_2872_, 1);
v_v_3143_ = lean_ctor_get(v_r_2872_, 2);
v_isSharedCheck_3157_ = !lean_is_exclusive(v_r_2872_);
if (v_isSharedCheck_3157_ == 0)
{
lean_object* v_unused_3158_; lean_object* v_unused_3159_; lean_object* v_unused_3160_; 
v_unused_3158_ = lean_ctor_get(v_r_2872_, 4);
lean_dec(v_unused_3158_);
v_unused_3159_ = lean_ctor_get(v_r_2872_, 3);
lean_dec(v_unused_3159_);
v_unused_3160_ = lean_ctor_get(v_r_2872_, 0);
lean_dec(v_unused_3160_);
v___x_3145_ = v_r_2872_;
v_isShared_3146_ = v_isSharedCheck_3157_;
goto v_resetjp_3144_;
}
else
{
lean_inc(v_v_3143_);
lean_inc(v_k_3142_);
lean_dec(v_r_2872_);
v___x_3145_ = lean_box(0);
v_isShared_3146_ = v_isSharedCheck_3157_;
goto v_resetjp_3144_;
}
v_resetjp_3144_:
{
lean_object* v___x_3147_; lean_object* v___x_3149_; 
v___x_3147_ = lean_unsigned_to_nat(3u);
if (v_isShared_3146_ == 0)
{
lean_ctor_set(v___x_3145_, 4, v_l_2871_);
lean_ctor_set(v___x_3145_, 3, v_l_2871_);
lean_ctor_set(v___x_3145_, 2, v_v_2870_);
lean_ctor_set(v___x_3145_, 1, v_k_2869_);
lean_ctor_set(v___x_3145_, 0, v___x_2878_);
v___x_3149_ = v___x_3145_;
goto v_reusejp_3148_;
}
else
{
lean_object* v_reuseFailAlloc_3156_; 
v_reuseFailAlloc_3156_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3156_, 0, v___x_2878_);
lean_ctor_set(v_reuseFailAlloc_3156_, 1, v_k_2869_);
lean_ctor_set(v_reuseFailAlloc_3156_, 2, v_v_2870_);
lean_ctor_set(v_reuseFailAlloc_3156_, 3, v_l_2871_);
lean_ctor_set(v_reuseFailAlloc_3156_, 4, v_l_2871_);
v___x_3149_ = v_reuseFailAlloc_3156_;
goto v_reusejp_3148_;
}
v_reusejp_3148_:
{
lean_object* v___x_3151_; 
if (v_isShared_3023_ == 0)
{
lean_ctor_set(v___x_3022_, 4, v_l_2871_);
lean_ctor_set(v___x_3022_, 3, v_l_2871_);
lean_ctor_set(v___x_3022_, 2, v_v_3141_);
lean_ctor_set(v___x_3022_, 1, v_k_3140_);
lean_ctor_set(v___x_3022_, 0, v___x_2878_);
v___x_3151_ = v___x_3022_;
goto v_reusejp_3150_;
}
else
{
lean_object* v_reuseFailAlloc_3155_; 
v_reuseFailAlloc_3155_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3155_, 0, v___x_2878_);
lean_ctor_set(v_reuseFailAlloc_3155_, 1, v_k_3140_);
lean_ctor_set(v_reuseFailAlloc_3155_, 2, v_v_3141_);
lean_ctor_set(v_reuseFailAlloc_3155_, 3, v_l_2871_);
lean_ctor_set(v_reuseFailAlloc_3155_, 4, v_l_2871_);
v___x_3151_ = v_reuseFailAlloc_3155_;
goto v_reusejp_3150_;
}
v_reusejp_3150_:
{
lean_object* v___x_3153_; 
if (v_isShared_3139_ == 0)
{
lean_ctor_set(v___x_3138_, 4, v___x_3151_);
lean_ctor_set(v___x_3138_, 3, v___x_3149_);
lean_ctor_set(v___x_3138_, 2, v_v_3143_);
lean_ctor_set(v___x_3138_, 1, v_k_3142_);
lean_ctor_set(v___x_3138_, 0, v___x_3147_);
v___x_3153_ = v___x_3138_;
goto v_reusejp_3152_;
}
else
{
lean_object* v_reuseFailAlloc_3154_; 
v_reuseFailAlloc_3154_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3154_, 0, v___x_3147_);
lean_ctor_set(v_reuseFailAlloc_3154_, 1, v_k_3142_);
lean_ctor_set(v_reuseFailAlloc_3154_, 2, v_v_3143_);
lean_ctor_set(v_reuseFailAlloc_3154_, 3, v___x_3149_);
lean_ctor_set(v_reuseFailAlloc_3154_, 4, v___x_3151_);
v___x_3153_ = v_reuseFailAlloc_3154_;
goto v_reusejp_3152_;
}
v_reusejp_3152_:
{
return v___x_3153_;
}
}
}
}
}
}
else
{
lean_object* v_k_3167_; lean_object* v_v_3168_; lean_object* v___x_3169_; lean_object* v___x_3171_; 
v_k_3167_ = lean_ctor_get(v___x_3024_, 0);
lean_inc(v_k_3167_);
v_v_3168_ = lean_ctor_get(v___x_3024_, 1);
lean_inc(v_v_3168_);
lean_dec_ref(v___x_3024_);
v___x_3169_ = lean_unsigned_to_nat(2u);
if (v_isShared_3023_ == 0)
{
lean_ctor_set(v___x_3022_, 4, v_r_2872_);
lean_ctor_set(v___x_3022_, 3, v_l_2688_);
lean_ctor_set(v___x_3022_, 2, v_v_3168_);
lean_ctor_set(v___x_3022_, 1, v_k_3167_);
lean_ctor_set(v___x_3022_, 0, v___x_3169_);
v___x_3171_ = v___x_3022_;
goto v_reusejp_3170_;
}
else
{
lean_object* v_reuseFailAlloc_3172_; 
v_reuseFailAlloc_3172_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3172_, 0, v___x_3169_);
lean_ctor_set(v_reuseFailAlloc_3172_, 1, v_k_3167_);
lean_ctor_set(v_reuseFailAlloc_3172_, 2, v_v_3168_);
lean_ctor_set(v_reuseFailAlloc_3172_, 3, v_l_2688_);
lean_ctor_set(v_reuseFailAlloc_3172_, 4, v_r_2872_);
v___x_3171_ = v_reuseFailAlloc_3172_;
goto v_reusejp_3170_;
}
v_reusejp_3170_:
{
return v___x_3171_;
}
}
}
}
}
}
}
else
{
return v_l_2688_;
}
}
else
{
return v_r_2689_;
}
}
default: 
{
lean_object* v_impl_3179_; lean_object* v___x_3180_; 
v_impl_3179_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1___redArg(v_k_2684_, v_r_2689_);
v___x_3180_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_impl_3179_) == 0)
{
if (lean_obj_tag(v_l_2688_) == 0)
{
lean_object* v_size_3181_; lean_object* v_size_3182_; lean_object* v_k_3183_; lean_object* v_v_3184_; lean_object* v_l_3185_; lean_object* v_r_3186_; lean_object* v___x_3187_; lean_object* v___x_3188_; uint8_t v___x_3189_; 
v_size_3181_ = lean_ctor_get(v_impl_3179_, 0);
v_size_3182_ = lean_ctor_get(v_l_2688_, 0);
v_k_3183_ = lean_ctor_get(v_l_2688_, 1);
v_v_3184_ = lean_ctor_get(v_l_2688_, 2);
v_l_3185_ = lean_ctor_get(v_l_2688_, 3);
v_r_3186_ = lean_ctor_get(v_l_2688_, 4);
lean_inc(v_r_3186_);
v___x_3187_ = lean_unsigned_to_nat(3u);
v___x_3188_ = lean_nat_mul(v___x_3187_, v_size_3181_);
v___x_3189_ = lean_nat_dec_lt(v___x_3188_, v_size_3182_);
lean_dec(v___x_3188_);
if (v___x_3189_ == 0)
{
lean_object* v___x_3190_; lean_object* v___x_3191_; lean_object* v___x_3193_; 
lean_dec(v_r_3186_);
v___x_3190_ = lean_nat_add(v___x_3180_, v_size_3182_);
v___x_3191_ = lean_nat_add(v___x_3190_, v_size_3181_);
lean_dec(v___x_3190_);
if (v_isShared_2692_ == 0)
{
lean_ctor_set(v___x_2691_, 4, v_impl_3179_);
lean_ctor_set(v___x_2691_, 0, v___x_3191_);
v___x_3193_ = v___x_2691_;
goto v_reusejp_3192_;
}
else
{
lean_object* v_reuseFailAlloc_3194_; 
v_reuseFailAlloc_3194_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3194_, 0, v___x_3191_);
lean_ctor_set(v_reuseFailAlloc_3194_, 1, v_k_2686_);
lean_ctor_set(v_reuseFailAlloc_3194_, 2, v_v_2687_);
lean_ctor_set(v_reuseFailAlloc_3194_, 3, v_l_2688_);
lean_ctor_set(v_reuseFailAlloc_3194_, 4, v_impl_3179_);
v___x_3193_ = v_reuseFailAlloc_3194_;
goto v_reusejp_3192_;
}
v_reusejp_3192_:
{
return v___x_3193_;
}
}
else
{
lean_object* v___x_3196_; uint8_t v_isShared_3197_; uint8_t v_isSharedCheck_3260_; 
lean_inc(v_l_3185_);
lean_inc(v_v_3184_);
lean_inc(v_k_3183_);
lean_inc(v_size_3182_);
v_isSharedCheck_3260_ = !lean_is_exclusive(v_l_2688_);
if (v_isSharedCheck_3260_ == 0)
{
lean_object* v_unused_3261_; lean_object* v_unused_3262_; lean_object* v_unused_3263_; lean_object* v_unused_3264_; lean_object* v_unused_3265_; 
v_unused_3261_ = lean_ctor_get(v_l_2688_, 4);
lean_dec(v_unused_3261_);
v_unused_3262_ = lean_ctor_get(v_l_2688_, 3);
lean_dec(v_unused_3262_);
v_unused_3263_ = lean_ctor_get(v_l_2688_, 2);
lean_dec(v_unused_3263_);
v_unused_3264_ = lean_ctor_get(v_l_2688_, 1);
lean_dec(v_unused_3264_);
v_unused_3265_ = lean_ctor_get(v_l_2688_, 0);
lean_dec(v_unused_3265_);
v___x_3196_ = v_l_2688_;
v_isShared_3197_ = v_isSharedCheck_3260_;
goto v_resetjp_3195_;
}
else
{
lean_dec(v_l_2688_);
v___x_3196_ = lean_box(0);
v_isShared_3197_ = v_isSharedCheck_3260_;
goto v_resetjp_3195_;
}
v_resetjp_3195_:
{
lean_object* v_size_3198_; lean_object* v_size_3199_; lean_object* v_k_3200_; lean_object* v_v_3201_; lean_object* v_l_3202_; lean_object* v_r_3203_; lean_object* v___x_3204_; lean_object* v___x_3205_; uint8_t v___x_3206_; 
v_size_3198_ = lean_ctor_get(v_l_3185_, 0);
v_size_3199_ = lean_ctor_get(v_r_3186_, 0);
v_k_3200_ = lean_ctor_get(v_r_3186_, 1);
v_v_3201_ = lean_ctor_get(v_r_3186_, 2);
v_l_3202_ = lean_ctor_get(v_r_3186_, 3);
v_r_3203_ = lean_ctor_get(v_r_3186_, 4);
v___x_3204_ = lean_unsigned_to_nat(2u);
v___x_3205_ = lean_nat_mul(v___x_3204_, v_size_3198_);
v___x_3206_ = lean_nat_dec_lt(v_size_3199_, v___x_3205_);
lean_dec(v___x_3205_);
if (v___x_3206_ == 0)
{
lean_object* v___x_3208_; uint8_t v_isShared_3209_; uint8_t v_isSharedCheck_3235_; 
lean_inc(v_r_3203_);
lean_inc(v_l_3202_);
lean_inc(v_v_3201_);
lean_inc(v_k_3200_);
v_isSharedCheck_3235_ = !lean_is_exclusive(v_r_3186_);
if (v_isSharedCheck_3235_ == 0)
{
lean_object* v_unused_3236_; lean_object* v_unused_3237_; lean_object* v_unused_3238_; lean_object* v_unused_3239_; lean_object* v_unused_3240_; 
v_unused_3236_ = lean_ctor_get(v_r_3186_, 4);
lean_dec(v_unused_3236_);
v_unused_3237_ = lean_ctor_get(v_r_3186_, 3);
lean_dec(v_unused_3237_);
v_unused_3238_ = lean_ctor_get(v_r_3186_, 2);
lean_dec(v_unused_3238_);
v_unused_3239_ = lean_ctor_get(v_r_3186_, 1);
lean_dec(v_unused_3239_);
v_unused_3240_ = lean_ctor_get(v_r_3186_, 0);
lean_dec(v_unused_3240_);
v___x_3208_ = v_r_3186_;
v_isShared_3209_ = v_isSharedCheck_3235_;
goto v_resetjp_3207_;
}
else
{
lean_dec(v_r_3186_);
v___x_3208_ = lean_box(0);
v_isShared_3209_ = v_isSharedCheck_3235_;
goto v_resetjp_3207_;
}
v_resetjp_3207_:
{
lean_object* v___x_3210_; lean_object* v___x_3211_; lean_object* v___y_3213_; lean_object* v___y_3214_; lean_object* v___y_3215_; lean_object* v___x_3223_; lean_object* v___y_3225_; 
v___x_3210_ = lean_nat_add(v___x_3180_, v_size_3182_);
lean_dec(v_size_3182_);
v___x_3211_ = lean_nat_add(v___x_3210_, v_size_3181_);
lean_dec(v___x_3210_);
v___x_3223_ = lean_nat_add(v___x_3180_, v_size_3198_);
if (lean_obj_tag(v_l_3202_) == 0)
{
lean_object* v_size_3233_; 
v_size_3233_ = lean_ctor_get(v_l_3202_, 0);
lean_inc(v_size_3233_);
v___y_3225_ = v_size_3233_;
goto v___jp_3224_;
}
else
{
lean_object* v___x_3234_; 
v___x_3234_ = lean_unsigned_to_nat(0u);
v___y_3225_ = v___x_3234_;
goto v___jp_3224_;
}
v___jp_3212_:
{
lean_object* v___x_3216_; lean_object* v___x_3218_; 
v___x_3216_ = lean_nat_add(v___y_3213_, v___y_3215_);
lean_dec(v___y_3215_);
lean_dec(v___y_3213_);
if (v_isShared_3209_ == 0)
{
lean_ctor_set(v___x_3208_, 4, v_impl_3179_);
lean_ctor_set(v___x_3208_, 3, v_r_3203_);
lean_ctor_set(v___x_3208_, 2, v_v_2687_);
lean_ctor_set(v___x_3208_, 1, v_k_2686_);
lean_ctor_set(v___x_3208_, 0, v___x_3216_);
v___x_3218_ = v___x_3208_;
goto v_reusejp_3217_;
}
else
{
lean_object* v_reuseFailAlloc_3222_; 
v_reuseFailAlloc_3222_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3222_, 0, v___x_3216_);
lean_ctor_set(v_reuseFailAlloc_3222_, 1, v_k_2686_);
lean_ctor_set(v_reuseFailAlloc_3222_, 2, v_v_2687_);
lean_ctor_set(v_reuseFailAlloc_3222_, 3, v_r_3203_);
lean_ctor_set(v_reuseFailAlloc_3222_, 4, v_impl_3179_);
v___x_3218_ = v_reuseFailAlloc_3222_;
goto v_reusejp_3217_;
}
v_reusejp_3217_:
{
lean_object* v___x_3220_; 
if (v_isShared_3197_ == 0)
{
lean_ctor_set(v___x_3196_, 4, v___x_3218_);
lean_ctor_set(v___x_3196_, 3, v___y_3214_);
lean_ctor_set(v___x_3196_, 2, v_v_3201_);
lean_ctor_set(v___x_3196_, 1, v_k_3200_);
lean_ctor_set(v___x_3196_, 0, v___x_3211_);
v___x_3220_ = v___x_3196_;
goto v_reusejp_3219_;
}
else
{
lean_object* v_reuseFailAlloc_3221_; 
v_reuseFailAlloc_3221_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3221_, 0, v___x_3211_);
lean_ctor_set(v_reuseFailAlloc_3221_, 1, v_k_3200_);
lean_ctor_set(v_reuseFailAlloc_3221_, 2, v_v_3201_);
lean_ctor_set(v_reuseFailAlloc_3221_, 3, v___y_3214_);
lean_ctor_set(v_reuseFailAlloc_3221_, 4, v___x_3218_);
v___x_3220_ = v_reuseFailAlloc_3221_;
goto v_reusejp_3219_;
}
v_reusejp_3219_:
{
return v___x_3220_;
}
}
}
v___jp_3224_:
{
lean_object* v___x_3226_; lean_object* v___x_3228_; 
v___x_3226_ = lean_nat_add(v___x_3223_, v___y_3225_);
lean_dec(v___y_3225_);
lean_dec(v___x_3223_);
if (v_isShared_2692_ == 0)
{
lean_ctor_set(v___x_2691_, 4, v_l_3202_);
lean_ctor_set(v___x_2691_, 3, v_l_3185_);
lean_ctor_set(v___x_2691_, 2, v_v_3184_);
lean_ctor_set(v___x_2691_, 1, v_k_3183_);
lean_ctor_set(v___x_2691_, 0, v___x_3226_);
v___x_3228_ = v___x_2691_;
goto v_reusejp_3227_;
}
else
{
lean_object* v_reuseFailAlloc_3232_; 
v_reuseFailAlloc_3232_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3232_, 0, v___x_3226_);
lean_ctor_set(v_reuseFailAlloc_3232_, 1, v_k_3183_);
lean_ctor_set(v_reuseFailAlloc_3232_, 2, v_v_3184_);
lean_ctor_set(v_reuseFailAlloc_3232_, 3, v_l_3185_);
lean_ctor_set(v_reuseFailAlloc_3232_, 4, v_l_3202_);
v___x_3228_ = v_reuseFailAlloc_3232_;
goto v_reusejp_3227_;
}
v_reusejp_3227_:
{
lean_object* v___x_3229_; 
v___x_3229_ = lean_nat_add(v___x_3180_, v_size_3181_);
if (lean_obj_tag(v_r_3203_) == 0)
{
lean_object* v_size_3230_; 
v_size_3230_ = lean_ctor_get(v_r_3203_, 0);
lean_inc(v_size_3230_);
v___y_3213_ = v___x_3229_;
v___y_3214_ = v___x_3228_;
v___y_3215_ = v_size_3230_;
goto v___jp_3212_;
}
else
{
lean_object* v___x_3231_; 
v___x_3231_ = lean_unsigned_to_nat(0u);
v___y_3213_ = v___x_3229_;
v___y_3214_ = v___x_3228_;
v___y_3215_ = v___x_3231_;
goto v___jp_3212_;
}
}
}
}
}
else
{
lean_object* v___x_3241_; lean_object* v___x_3242_; lean_object* v___x_3243_; lean_object* v___x_3244_; lean_object* v___x_3246_; 
lean_del_object(v___x_2691_);
v___x_3241_ = lean_nat_add(v___x_3180_, v_size_3182_);
lean_dec(v_size_3182_);
v___x_3242_ = lean_nat_add(v___x_3241_, v_size_3181_);
lean_dec(v___x_3241_);
v___x_3243_ = lean_nat_add(v___x_3180_, v_size_3181_);
v___x_3244_ = lean_nat_add(v___x_3243_, v_size_3199_);
lean_dec(v___x_3243_);
lean_inc_ref(v_impl_3179_);
if (v_isShared_3197_ == 0)
{
lean_ctor_set(v___x_3196_, 4, v_impl_3179_);
lean_ctor_set(v___x_3196_, 3, v_r_3186_);
lean_ctor_set(v___x_3196_, 2, v_v_2687_);
lean_ctor_set(v___x_3196_, 1, v_k_2686_);
lean_ctor_set(v___x_3196_, 0, v___x_3244_);
v___x_3246_ = v___x_3196_;
goto v_reusejp_3245_;
}
else
{
lean_object* v_reuseFailAlloc_3259_; 
v_reuseFailAlloc_3259_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3259_, 0, v___x_3244_);
lean_ctor_set(v_reuseFailAlloc_3259_, 1, v_k_2686_);
lean_ctor_set(v_reuseFailAlloc_3259_, 2, v_v_2687_);
lean_ctor_set(v_reuseFailAlloc_3259_, 3, v_r_3186_);
lean_ctor_set(v_reuseFailAlloc_3259_, 4, v_impl_3179_);
v___x_3246_ = v_reuseFailAlloc_3259_;
goto v_reusejp_3245_;
}
v_reusejp_3245_:
{
lean_object* v___x_3248_; uint8_t v_isShared_3249_; uint8_t v_isSharedCheck_3253_; 
v_isSharedCheck_3253_ = !lean_is_exclusive(v_impl_3179_);
if (v_isSharedCheck_3253_ == 0)
{
lean_object* v_unused_3254_; lean_object* v_unused_3255_; lean_object* v_unused_3256_; lean_object* v_unused_3257_; lean_object* v_unused_3258_; 
v_unused_3254_ = lean_ctor_get(v_impl_3179_, 4);
lean_dec(v_unused_3254_);
v_unused_3255_ = lean_ctor_get(v_impl_3179_, 3);
lean_dec(v_unused_3255_);
v_unused_3256_ = lean_ctor_get(v_impl_3179_, 2);
lean_dec(v_unused_3256_);
v_unused_3257_ = lean_ctor_get(v_impl_3179_, 1);
lean_dec(v_unused_3257_);
v_unused_3258_ = lean_ctor_get(v_impl_3179_, 0);
lean_dec(v_unused_3258_);
v___x_3248_ = v_impl_3179_;
v_isShared_3249_ = v_isSharedCheck_3253_;
goto v_resetjp_3247_;
}
else
{
lean_dec(v_impl_3179_);
v___x_3248_ = lean_box(0);
v_isShared_3249_ = v_isSharedCheck_3253_;
goto v_resetjp_3247_;
}
v_resetjp_3247_:
{
lean_object* v___x_3251_; 
if (v_isShared_3249_ == 0)
{
lean_ctor_set(v___x_3248_, 4, v___x_3246_);
lean_ctor_set(v___x_3248_, 3, v_l_3185_);
lean_ctor_set(v___x_3248_, 2, v_v_3184_);
lean_ctor_set(v___x_3248_, 1, v_k_3183_);
lean_ctor_set(v___x_3248_, 0, v___x_3242_);
v___x_3251_ = v___x_3248_;
goto v_reusejp_3250_;
}
else
{
lean_object* v_reuseFailAlloc_3252_; 
v_reuseFailAlloc_3252_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3252_, 0, v___x_3242_);
lean_ctor_set(v_reuseFailAlloc_3252_, 1, v_k_3183_);
lean_ctor_set(v_reuseFailAlloc_3252_, 2, v_v_3184_);
lean_ctor_set(v_reuseFailAlloc_3252_, 3, v_l_3185_);
lean_ctor_set(v_reuseFailAlloc_3252_, 4, v___x_3246_);
v___x_3251_ = v_reuseFailAlloc_3252_;
goto v_reusejp_3250_;
}
v_reusejp_3250_:
{
return v___x_3251_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_3266_; lean_object* v___x_3267_; lean_object* v___x_3269_; 
v_size_3266_ = lean_ctor_get(v_impl_3179_, 0);
v___x_3267_ = lean_nat_add(v___x_3180_, v_size_3266_);
if (v_isShared_2692_ == 0)
{
lean_ctor_set(v___x_2691_, 4, v_impl_3179_);
lean_ctor_set(v___x_2691_, 0, v___x_3267_);
v___x_3269_ = v___x_2691_;
goto v_reusejp_3268_;
}
else
{
lean_object* v_reuseFailAlloc_3270_; 
v_reuseFailAlloc_3270_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3270_, 0, v___x_3267_);
lean_ctor_set(v_reuseFailAlloc_3270_, 1, v_k_2686_);
lean_ctor_set(v_reuseFailAlloc_3270_, 2, v_v_2687_);
lean_ctor_set(v_reuseFailAlloc_3270_, 3, v_l_2688_);
lean_ctor_set(v_reuseFailAlloc_3270_, 4, v_impl_3179_);
v___x_3269_ = v_reuseFailAlloc_3270_;
goto v_reusejp_3268_;
}
v_reusejp_3268_:
{
return v___x_3269_;
}
}
}
else
{
if (lean_obj_tag(v_l_2688_) == 0)
{
lean_object* v_l_3271_; 
v_l_3271_ = lean_ctor_get(v_l_2688_, 3);
if (lean_obj_tag(v_l_3271_) == 0)
{
lean_object* v_r_3272_; 
lean_inc_ref(v_l_3271_);
v_r_3272_ = lean_ctor_get(v_l_2688_, 4);
lean_inc(v_r_3272_);
if (lean_obj_tag(v_r_3272_) == 0)
{
lean_object* v_size_3273_; lean_object* v_k_3274_; lean_object* v_v_3275_; lean_object* v___x_3277_; uint8_t v_isShared_3278_; uint8_t v_isSharedCheck_3288_; 
v_size_3273_ = lean_ctor_get(v_l_2688_, 0);
v_k_3274_ = lean_ctor_get(v_l_2688_, 1);
v_v_3275_ = lean_ctor_get(v_l_2688_, 2);
v_isSharedCheck_3288_ = !lean_is_exclusive(v_l_2688_);
if (v_isSharedCheck_3288_ == 0)
{
lean_object* v_unused_3289_; lean_object* v_unused_3290_; 
v_unused_3289_ = lean_ctor_get(v_l_2688_, 4);
lean_dec(v_unused_3289_);
v_unused_3290_ = lean_ctor_get(v_l_2688_, 3);
lean_dec(v_unused_3290_);
v___x_3277_ = v_l_2688_;
v_isShared_3278_ = v_isSharedCheck_3288_;
goto v_resetjp_3276_;
}
else
{
lean_inc(v_v_3275_);
lean_inc(v_k_3274_);
lean_inc(v_size_3273_);
lean_dec(v_l_2688_);
v___x_3277_ = lean_box(0);
v_isShared_3278_ = v_isSharedCheck_3288_;
goto v_resetjp_3276_;
}
v_resetjp_3276_:
{
lean_object* v_size_3279_; lean_object* v___x_3280_; lean_object* v___x_3281_; lean_object* v___x_3283_; 
v_size_3279_ = lean_ctor_get(v_r_3272_, 0);
v___x_3280_ = lean_nat_add(v___x_3180_, v_size_3273_);
lean_dec(v_size_3273_);
v___x_3281_ = lean_nat_add(v___x_3180_, v_size_3279_);
if (v_isShared_3278_ == 0)
{
lean_ctor_set(v___x_3277_, 4, v_impl_3179_);
lean_ctor_set(v___x_3277_, 3, v_r_3272_);
lean_ctor_set(v___x_3277_, 2, v_v_2687_);
lean_ctor_set(v___x_3277_, 1, v_k_2686_);
lean_ctor_set(v___x_3277_, 0, v___x_3281_);
v___x_3283_ = v___x_3277_;
goto v_reusejp_3282_;
}
else
{
lean_object* v_reuseFailAlloc_3287_; 
v_reuseFailAlloc_3287_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3287_, 0, v___x_3281_);
lean_ctor_set(v_reuseFailAlloc_3287_, 1, v_k_2686_);
lean_ctor_set(v_reuseFailAlloc_3287_, 2, v_v_2687_);
lean_ctor_set(v_reuseFailAlloc_3287_, 3, v_r_3272_);
lean_ctor_set(v_reuseFailAlloc_3287_, 4, v_impl_3179_);
v___x_3283_ = v_reuseFailAlloc_3287_;
goto v_reusejp_3282_;
}
v_reusejp_3282_:
{
lean_object* v___x_3285_; 
if (v_isShared_2692_ == 0)
{
lean_ctor_set(v___x_2691_, 4, v___x_3283_);
lean_ctor_set(v___x_2691_, 3, v_l_3271_);
lean_ctor_set(v___x_2691_, 2, v_v_3275_);
lean_ctor_set(v___x_2691_, 1, v_k_3274_);
lean_ctor_set(v___x_2691_, 0, v___x_3280_);
v___x_3285_ = v___x_2691_;
goto v_reusejp_3284_;
}
else
{
lean_object* v_reuseFailAlloc_3286_; 
v_reuseFailAlloc_3286_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3286_, 0, v___x_3280_);
lean_ctor_set(v_reuseFailAlloc_3286_, 1, v_k_3274_);
lean_ctor_set(v_reuseFailAlloc_3286_, 2, v_v_3275_);
lean_ctor_set(v_reuseFailAlloc_3286_, 3, v_l_3271_);
lean_ctor_set(v_reuseFailAlloc_3286_, 4, v___x_3283_);
v___x_3285_ = v_reuseFailAlloc_3286_;
goto v_reusejp_3284_;
}
v_reusejp_3284_:
{
return v___x_3285_;
}
}
}
}
else
{
lean_object* v_k_3291_; lean_object* v_v_3292_; lean_object* v___x_3294_; uint8_t v_isShared_3295_; uint8_t v_isSharedCheck_3303_; 
v_k_3291_ = lean_ctor_get(v_l_2688_, 1);
v_v_3292_ = lean_ctor_get(v_l_2688_, 2);
v_isSharedCheck_3303_ = !lean_is_exclusive(v_l_2688_);
if (v_isSharedCheck_3303_ == 0)
{
lean_object* v_unused_3304_; lean_object* v_unused_3305_; lean_object* v_unused_3306_; 
v_unused_3304_ = lean_ctor_get(v_l_2688_, 4);
lean_dec(v_unused_3304_);
v_unused_3305_ = lean_ctor_get(v_l_2688_, 3);
lean_dec(v_unused_3305_);
v_unused_3306_ = lean_ctor_get(v_l_2688_, 0);
lean_dec(v_unused_3306_);
v___x_3294_ = v_l_2688_;
v_isShared_3295_ = v_isSharedCheck_3303_;
goto v_resetjp_3293_;
}
else
{
lean_inc(v_v_3292_);
lean_inc(v_k_3291_);
lean_dec(v_l_2688_);
v___x_3294_ = lean_box(0);
v_isShared_3295_ = v_isSharedCheck_3303_;
goto v_resetjp_3293_;
}
v_resetjp_3293_:
{
lean_object* v___x_3296_; lean_object* v___x_3298_; 
v___x_3296_ = lean_unsigned_to_nat(3u);
if (v_isShared_3295_ == 0)
{
lean_ctor_set(v___x_3294_, 3, v_r_3272_);
lean_ctor_set(v___x_3294_, 2, v_v_2687_);
lean_ctor_set(v___x_3294_, 1, v_k_2686_);
lean_ctor_set(v___x_3294_, 0, v___x_3180_);
v___x_3298_ = v___x_3294_;
goto v_reusejp_3297_;
}
else
{
lean_object* v_reuseFailAlloc_3302_; 
v_reuseFailAlloc_3302_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3302_, 0, v___x_3180_);
lean_ctor_set(v_reuseFailAlloc_3302_, 1, v_k_2686_);
lean_ctor_set(v_reuseFailAlloc_3302_, 2, v_v_2687_);
lean_ctor_set(v_reuseFailAlloc_3302_, 3, v_r_3272_);
lean_ctor_set(v_reuseFailAlloc_3302_, 4, v_r_3272_);
v___x_3298_ = v_reuseFailAlloc_3302_;
goto v_reusejp_3297_;
}
v_reusejp_3297_:
{
lean_object* v___x_3300_; 
if (v_isShared_2692_ == 0)
{
lean_ctor_set(v___x_2691_, 4, v___x_3298_);
lean_ctor_set(v___x_2691_, 3, v_l_3271_);
lean_ctor_set(v___x_2691_, 2, v_v_3292_);
lean_ctor_set(v___x_2691_, 1, v_k_3291_);
lean_ctor_set(v___x_2691_, 0, v___x_3296_);
v___x_3300_ = v___x_2691_;
goto v_reusejp_3299_;
}
else
{
lean_object* v_reuseFailAlloc_3301_; 
v_reuseFailAlloc_3301_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3301_, 0, v___x_3296_);
lean_ctor_set(v_reuseFailAlloc_3301_, 1, v_k_3291_);
lean_ctor_set(v_reuseFailAlloc_3301_, 2, v_v_3292_);
lean_ctor_set(v_reuseFailAlloc_3301_, 3, v_l_3271_);
lean_ctor_set(v_reuseFailAlloc_3301_, 4, v___x_3298_);
v___x_3300_ = v_reuseFailAlloc_3301_;
goto v_reusejp_3299_;
}
v_reusejp_3299_:
{
return v___x_3300_;
}
}
}
}
}
else
{
lean_object* v_r_3307_; 
v_r_3307_ = lean_ctor_get(v_l_2688_, 4);
lean_inc(v_r_3307_);
if (lean_obj_tag(v_r_3307_) == 0)
{
lean_object* v_k_3308_; lean_object* v_v_3309_; lean_object* v___x_3311_; uint8_t v_isShared_3312_; uint8_t v_isSharedCheck_3332_; 
lean_inc(v_l_3271_);
v_k_3308_ = lean_ctor_get(v_l_2688_, 1);
v_v_3309_ = lean_ctor_get(v_l_2688_, 2);
v_isSharedCheck_3332_ = !lean_is_exclusive(v_l_2688_);
if (v_isSharedCheck_3332_ == 0)
{
lean_object* v_unused_3333_; lean_object* v_unused_3334_; lean_object* v_unused_3335_; 
v_unused_3333_ = lean_ctor_get(v_l_2688_, 4);
lean_dec(v_unused_3333_);
v_unused_3334_ = lean_ctor_get(v_l_2688_, 3);
lean_dec(v_unused_3334_);
v_unused_3335_ = lean_ctor_get(v_l_2688_, 0);
lean_dec(v_unused_3335_);
v___x_3311_ = v_l_2688_;
v_isShared_3312_ = v_isSharedCheck_3332_;
goto v_resetjp_3310_;
}
else
{
lean_inc(v_v_3309_);
lean_inc(v_k_3308_);
lean_dec(v_l_2688_);
v___x_3311_ = lean_box(0);
v_isShared_3312_ = v_isSharedCheck_3332_;
goto v_resetjp_3310_;
}
v_resetjp_3310_:
{
lean_object* v_k_3313_; lean_object* v_v_3314_; lean_object* v___x_3316_; uint8_t v_isShared_3317_; uint8_t v_isSharedCheck_3328_; 
v_k_3313_ = lean_ctor_get(v_r_3307_, 1);
v_v_3314_ = lean_ctor_get(v_r_3307_, 2);
v_isSharedCheck_3328_ = !lean_is_exclusive(v_r_3307_);
if (v_isSharedCheck_3328_ == 0)
{
lean_object* v_unused_3329_; lean_object* v_unused_3330_; lean_object* v_unused_3331_; 
v_unused_3329_ = lean_ctor_get(v_r_3307_, 4);
lean_dec(v_unused_3329_);
v_unused_3330_ = lean_ctor_get(v_r_3307_, 3);
lean_dec(v_unused_3330_);
v_unused_3331_ = lean_ctor_get(v_r_3307_, 0);
lean_dec(v_unused_3331_);
v___x_3316_ = v_r_3307_;
v_isShared_3317_ = v_isSharedCheck_3328_;
goto v_resetjp_3315_;
}
else
{
lean_inc(v_v_3314_);
lean_inc(v_k_3313_);
lean_dec(v_r_3307_);
v___x_3316_ = lean_box(0);
v_isShared_3317_ = v_isSharedCheck_3328_;
goto v_resetjp_3315_;
}
v_resetjp_3315_:
{
lean_object* v___x_3318_; lean_object* v___x_3320_; 
v___x_3318_ = lean_unsigned_to_nat(3u);
if (v_isShared_3317_ == 0)
{
lean_ctor_set(v___x_3316_, 4, v_l_3271_);
lean_ctor_set(v___x_3316_, 3, v_l_3271_);
lean_ctor_set(v___x_3316_, 2, v_v_3309_);
lean_ctor_set(v___x_3316_, 1, v_k_3308_);
lean_ctor_set(v___x_3316_, 0, v___x_3180_);
v___x_3320_ = v___x_3316_;
goto v_reusejp_3319_;
}
else
{
lean_object* v_reuseFailAlloc_3327_; 
v_reuseFailAlloc_3327_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3327_, 0, v___x_3180_);
lean_ctor_set(v_reuseFailAlloc_3327_, 1, v_k_3308_);
lean_ctor_set(v_reuseFailAlloc_3327_, 2, v_v_3309_);
lean_ctor_set(v_reuseFailAlloc_3327_, 3, v_l_3271_);
lean_ctor_set(v_reuseFailAlloc_3327_, 4, v_l_3271_);
v___x_3320_ = v_reuseFailAlloc_3327_;
goto v_reusejp_3319_;
}
v_reusejp_3319_:
{
lean_object* v___x_3322_; 
if (v_isShared_3312_ == 0)
{
lean_ctor_set(v___x_3311_, 4, v_l_3271_);
lean_ctor_set(v___x_3311_, 2, v_v_2687_);
lean_ctor_set(v___x_3311_, 1, v_k_2686_);
lean_ctor_set(v___x_3311_, 0, v___x_3180_);
v___x_3322_ = v___x_3311_;
goto v_reusejp_3321_;
}
else
{
lean_object* v_reuseFailAlloc_3326_; 
v_reuseFailAlloc_3326_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3326_, 0, v___x_3180_);
lean_ctor_set(v_reuseFailAlloc_3326_, 1, v_k_2686_);
lean_ctor_set(v_reuseFailAlloc_3326_, 2, v_v_2687_);
lean_ctor_set(v_reuseFailAlloc_3326_, 3, v_l_3271_);
lean_ctor_set(v_reuseFailAlloc_3326_, 4, v_l_3271_);
v___x_3322_ = v_reuseFailAlloc_3326_;
goto v_reusejp_3321_;
}
v_reusejp_3321_:
{
lean_object* v___x_3324_; 
if (v_isShared_2692_ == 0)
{
lean_ctor_set(v___x_2691_, 4, v___x_3322_);
lean_ctor_set(v___x_2691_, 3, v___x_3320_);
lean_ctor_set(v___x_2691_, 2, v_v_3314_);
lean_ctor_set(v___x_2691_, 1, v_k_3313_);
lean_ctor_set(v___x_2691_, 0, v___x_3318_);
v___x_3324_ = v___x_2691_;
goto v_reusejp_3323_;
}
else
{
lean_object* v_reuseFailAlloc_3325_; 
v_reuseFailAlloc_3325_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3325_, 0, v___x_3318_);
lean_ctor_set(v_reuseFailAlloc_3325_, 1, v_k_3313_);
lean_ctor_set(v_reuseFailAlloc_3325_, 2, v_v_3314_);
lean_ctor_set(v_reuseFailAlloc_3325_, 3, v___x_3320_);
lean_ctor_set(v_reuseFailAlloc_3325_, 4, v___x_3322_);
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
else
{
lean_object* v___x_3336_; lean_object* v___x_3338_; 
v___x_3336_ = lean_unsigned_to_nat(2u);
if (v_isShared_2692_ == 0)
{
lean_ctor_set(v___x_2691_, 4, v_r_3307_);
lean_ctor_set(v___x_2691_, 0, v___x_3336_);
v___x_3338_ = v___x_2691_;
goto v_reusejp_3337_;
}
else
{
lean_object* v_reuseFailAlloc_3339_; 
v_reuseFailAlloc_3339_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3339_, 0, v___x_3336_);
lean_ctor_set(v_reuseFailAlloc_3339_, 1, v_k_2686_);
lean_ctor_set(v_reuseFailAlloc_3339_, 2, v_v_2687_);
lean_ctor_set(v_reuseFailAlloc_3339_, 3, v_l_2688_);
lean_ctor_set(v_reuseFailAlloc_3339_, 4, v_r_3307_);
v___x_3338_ = v_reuseFailAlloc_3339_;
goto v_reusejp_3337_;
}
v_reusejp_3337_:
{
return v___x_3338_;
}
}
}
}
else
{
lean_object* v___x_3341_; 
if (v_isShared_2692_ == 0)
{
lean_ctor_set(v___x_2691_, 4, v_l_2688_);
lean_ctor_set(v___x_2691_, 0, v___x_3180_);
v___x_3341_ = v___x_2691_;
goto v_reusejp_3340_;
}
else
{
lean_object* v_reuseFailAlloc_3342_; 
v_reuseFailAlloc_3342_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3342_, 0, v___x_3180_);
lean_ctor_set(v_reuseFailAlloc_3342_, 1, v_k_2686_);
lean_ctor_set(v_reuseFailAlloc_3342_, 2, v_v_2687_);
lean_ctor_set(v_reuseFailAlloc_3342_, 3, v_l_2688_);
lean_ctor_set(v_reuseFailAlloc_3342_, 4, v_l_2688_);
v___x_3341_ = v_reuseFailAlloc_3342_;
goto v_reusejp_3340_;
}
v_reusejp_3340_:
{
return v___x_3341_;
}
}
}
}
}
}
}
else
{
return v_t_2685_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1___redArg___boxed(lean_object* v_k_3345_, lean_object* v_t_3346_){
_start:
{
lean_object* v_res_3347_; 
v_res_3347_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1___redArg(v_k_3345_, v_t_3346_);
lean_dec(v_k_3345_);
return v_res_3347_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__2_spec__2(lean_object* v_init_3348_, lean_object* v_x_3349_){
_start:
{
if (lean_obj_tag(v_x_3349_) == 0)
{
lean_object* v_k_3350_; lean_object* v_v_3351_; lean_object* v_l_3352_; lean_object* v_r_3353_; lean_object* v___x_3354_; lean_object* v_n_3355_; uint8_t v___x_3356_; 
v_k_3350_ = lean_ctor_get(v_x_3349_, 1);
lean_inc_n(v_k_3350_, 2);
v_v_3351_ = lean_ctor_get(v_x_3349_, 2);
lean_inc(v_v_3351_);
v_l_3352_ = lean_ctor_get(v_x_3349_, 3);
lean_inc(v_l_3352_);
v_r_3353_ = lean_ctor_get(v_x_3349_, 4);
lean_inc(v_r_3353_);
lean_dec_ref_known(v_x_3349_, 5);
v___x_3354_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__2_spec__2(v_init_3348_, v_l_3352_);
lean_inc(v___x_3354_);
v_n_3355_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_minimize_spec__0_spec__0(v_k_3350_, v_v_3351_, v___x_3354_);
v___x_3356_ = l_Lean_Level_Canonical_Node_isEmpty(v_n_3355_);
if (v___x_3356_ == 0)
{
lean_object* v___x_3357_; 
v___x_3357_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__0___redArg(v_k_3350_, v_n_3355_, v___x_3354_);
v_init_3348_ = v___x_3357_;
v_x_3349_ = v_r_3353_;
goto _start;
}
else
{
lean_object* v___x_3359_; 
lean_dec_ref(v_n_3355_);
v___x_3359_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1___redArg(v_k_3350_, v___x_3354_);
lean_dec(v_k_3350_);
v_init_3348_ = v___x_3359_;
v_x_3349_ = v_r_3353_;
goto _start;
}
}
else
{
return v_init_3348_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_NormLevel_subsumption(lean_object* v_acc_3361_){
_start:
{
lean_object* v___x_3362_; 
lean_inc(v_acc_3361_);
v___x_3362_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__2_spec__2(v_acc_3361_, v_acc_3361_);
return v___x_3362_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__0(lean_object* v_00_u03b2_3363_, lean_object* v_k_3364_, lean_object* v_v_3365_, lean_object* v_t_3366_, lean_object* v_hl_3367_){
_start:
{
lean_object* v___x_3368_; 
v___x_3368_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__0___redArg(v_k_3364_, v_v_3365_, v_t_3366_);
return v___x_3368_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1(lean_object* v_00_u03b2_3369_, lean_object* v_k_3370_, lean_object* v_t_3371_, lean_object* v_h_3372_){
_start:
{
lean_object* v___x_3373_; 
v___x_3373_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1___redArg(v_k_3370_, v_t_3371_);
return v___x_3373_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1___boxed(lean_object* v_00_u03b2_3374_, lean_object* v_k_3375_, lean_object* v_t_3376_, lean_object* v_h_3377_){
_start:
{
lean_object* v_res_3378_; 
v_res_3378_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__1(v_00_u03b2_3374_, v_k_3375_, v_t_3376_, v_h_3377_);
lean_dec(v_k_3375_);
return v_res_3378_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__2(lean_object* v_init_3379_, lean_object* v_t_3380_){
_start:
{
lean_object* v___x_3381_; 
v___x_3381_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__2_spec__2(v_init_3379_, v_t_3380_);
return v___x_3381_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_normalize(lean_object* v_l_3382_){
_start:
{
lean_object* v___x_3383_; lean_object* v___x_3384_; lean_object* v___x_3385_; lean_object* v___x_3386_; lean_object* v___x_3387_; 
v___x_3383_ = lean_box(0);
v___x_3384_ = lean_unsigned_to_nat(0u);
v___x_3385_ = lean_box(1);
v___x_3386_ = l_Lean_Level_Canonical_normalizeAux(v_l_3382_, v___x_3383_, v___x_3384_, v___x_3385_);
lean_inc(v___x_3386_);
v___x_3387_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Level_Canonical_NormLevel_subsumption_spec__2_spec__2(v___x_3386_, v___x_3386_);
return v___x_3387_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Level_Canonical_NormLevel_le_spec__0(lean_object* v_a_3388_, lean_object* v_init_3389_, lean_object* v_x_3390_){
_start:
{
if (lean_obj_tag(v_x_3390_) == 0)
{
lean_object* v_k_3391_; lean_object* v_v_3392_; lean_object* v_l_3393_; lean_object* v_r_3394_; lean_object* v___x_3395_; 
v_k_3391_ = lean_ctor_get(v_x_3390_, 1);
lean_inc(v_k_3391_);
v_v_3392_ = lean_ctor_get(v_x_3390_, 2);
lean_inc(v_v_3392_);
v_l_3393_ = lean_ctor_get(v_x_3390_, 3);
lean_inc(v_l_3393_);
v_r_3394_ = lean_ctor_get(v_x_3390_, 4);
lean_inc(v_r_3394_);
lean_dec_ref_known(v_x_3390_, 5);
lean_inc(v_a_3388_);
v___x_3395_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Level_Canonical_NormLevel_le_spec__0(v_a_3388_, v_init_3389_, v_l_3393_);
if (lean_obj_tag(v___x_3395_) == 0)
{
lean_dec(v_r_3394_);
lean_dec(v_v_3392_);
lean_dec(v_k_3391_);
lean_dec(v_a_3388_);
return v___x_3395_;
}
else
{
lean_object* v_val_3396_; lean_object* v___x_3397_; uint8_t v___x_3398_; 
v_val_3396_ = lean_ctor_get(v___x_3395_, 0);
lean_inc(v_val_3396_);
lean_dec_ref_known(v___x_3395_, 1);
v___x_3397_ = ((lean_object*)(l_Lean_Level_Canonical_instOrdName___closed__0));
lean_inc(v_a_3388_);
v___x_3398_ = l_Lean_Level_Canonical_subset___redArg(v___x_3397_, v_k_3391_, v_a_3388_);
if (v___x_3398_ == 0)
{
lean_dec(v_v_3392_);
v_init_3389_ = v_val_3396_;
v_x_3390_ = v_r_3394_;
goto _start;
}
else
{
uint8_t v___x_3400_; lean_object* v_n_3401_; uint8_t v___x_3402_; 
v___x_3400_ = 0;
v_n_3401_ = l_Lean_Level_Canonical_Node_subsumeBy(v___x_3400_, v_val_3396_, v_v_3392_);
v___x_3402_ = l_Lean_Level_Canonical_Node_isEmpty(v_n_3401_);
if (v___x_3402_ == 0)
{
v_init_3389_ = v_n_3401_;
v_x_3390_ = v_r_3394_;
goto _start;
}
else
{
lean_object* v___x_3404_; 
lean_dec_ref(v_n_3401_);
lean_dec(v_r_3394_);
lean_dec(v_a_3388_);
v___x_3404_ = lean_box(0);
return v___x_3404_;
}
}
}
}
else
{
lean_object* v___x_3405_; 
lean_dec(v_a_3388_);
v___x_3405_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3405_, 0, v_init_3389_);
return v___x_3405_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_Canonical_NormLevel_le_spec__1(lean_object* v_l_u2082_3414_, lean_object* v_init_3415_, lean_object* v_x_3416_){
_start:
{
if (lean_obj_tag(v_x_3416_) == 0)
{
lean_object* v_k_3417_; lean_object* v_v_3418_; lean_object* v_l_3419_; lean_object* v_r_3420_; lean_object* v___x_3421_; 
v_k_3417_ = lean_ctor_get(v_x_3416_, 1);
lean_inc(v_k_3417_);
v_v_3418_ = lean_ctor_get(v_x_3416_, 2);
lean_inc(v_v_3418_);
v_l_3419_ = lean_ctor_get(v_x_3416_, 3);
lean_inc(v_l_3419_);
v_r_3420_ = lean_ctor_get(v_x_3416_, 4);
lean_inc(v_r_3420_);
lean_dec_ref_known(v_x_3416_, 5);
lean_inc(v_l_u2082_3414_);
v___x_3421_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_Canonical_NormLevel_le_spec__1(v_l_u2082_3414_, v_init_3415_, v_l_3419_);
if (lean_obj_tag(v___x_3421_) == 0)
{
lean_dec(v_r_3420_);
lean_dec(v_v_3418_);
lean_dec(v_k_3417_);
lean_dec(v_l_u2082_3414_);
return v___x_3421_;
}
else
{
lean_object* v___x_3422_; 
lean_dec_ref_known(v___x_3421_, 1);
lean_inc(v_l_u2082_3414_);
v___x_3422_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Level_Canonical_NormLevel_le_spec__0(v_k_3417_, v_v_3418_, v_l_u2082_3414_);
if (lean_obj_tag(v___x_3422_) == 0)
{
lean_object* v___x_3423_; 
v___x_3423_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__11));
v_init_3415_ = v___x_3423_;
v_x_3416_ = v_r_3420_;
goto _start;
}
else
{
lean_object* v___x_3425_; 
lean_dec_ref_known(v___x_3422_, 1);
lean_dec(v_r_3420_);
lean_dec(v_l_u2082_3414_);
v___x_3425_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_Canonical_NormLevel_le_spec__1___closed__2));
return v___x_3425_;
}
}
}
else
{
lean_object* v___x_3426_; 
lean_dec(v_l_u2082_3414_);
v___x_3426_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3426_, 0, v_init_3415_);
return v___x_3426_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Level_Canonical_NormLevel_le(lean_object* v_l_u2081_3427_, lean_object* v_l_u2082_3428_){
_start:
{
lean_object* v___y_3430_; lean_object* v___x_3435_; lean_object* v___x_3436_; lean_object* v_a_3437_; 
v___x_3435_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__11));
v___x_3436_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_Canonical_NormLevel_le_spec__1(v_l_u2082_3428_, v___x_3435_, v_l_u2081_3427_);
v_a_3437_ = lean_ctor_get(v___x_3436_, 0);
lean_inc(v_a_3437_);
lean_dec_ref(v___x_3436_);
v___y_3430_ = v_a_3437_;
goto v___jp_3429_;
v___jp_3429_:
{
lean_object* v_fst_3431_; 
v_fst_3431_ = lean_ctor_get(v___y_3430_, 0);
lean_inc(v_fst_3431_);
lean_dec_ref(v___y_3430_);
if (lean_obj_tag(v_fst_3431_) == 0)
{
uint8_t v___x_3432_; 
v___x_3432_ = 1;
return v___x_3432_;
}
else
{
lean_object* v_val_3433_; uint8_t v___x_3434_; 
v_val_3433_ = lean_ctor_get(v_fst_3431_, 0);
lean_inc(v_val_3433_);
lean_dec_ref_known(v_fst_3431_, 1);
v___x_3434_ = lean_unbox(v_val_3433_);
lean_dec(v_val_3433_);
return v___x_3434_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_Canonical_NormLevel_le___boxed(lean_object* v_l_u2081_3438_, lean_object* v_l_u2082_3439_){
_start:
{
uint8_t v_res_3440_; lean_object* v_r_3441_; 
v_res_3440_ = l_Lean_Level_Canonical_NormLevel_le(v_l_u2081_3438_, v_l_u2082_3439_);
v_r_3441_ = lean_box(v_res_3440_);
return v_r_3441_;
}
}
LEAN_EXPORT uint8_t l_List_beq___at___00instBEqOption_beq___at___00Lean_Level_isEquiv_spec__1_spec__1(lean_object* v_x_3442_, lean_object* v_x_3443_){
_start:
{
if (lean_obj_tag(v_x_3442_) == 0)
{
if (lean_obj_tag(v_x_3443_) == 0)
{
uint8_t v___x_3444_; 
v___x_3444_ = 1;
return v___x_3444_;
}
else
{
uint8_t v___x_3445_; 
v___x_3445_ = 0;
return v___x_3445_;
}
}
else
{
if (lean_obj_tag(v_x_3443_) == 0)
{
uint8_t v___x_3446_; 
v___x_3446_ = 0;
return v___x_3446_;
}
else
{
lean_object* v_head_3447_; lean_object* v_tail_3448_; lean_object* v_head_3449_; lean_object* v_tail_3450_; uint8_t v___x_3451_; 
v_head_3447_ = lean_ctor_get(v_x_3442_, 0);
v_tail_3448_ = lean_ctor_get(v_x_3442_, 1);
v_head_3449_ = lean_ctor_get(v_x_3443_, 0);
v_tail_3450_ = lean_ctor_get(v_x_3443_, 1);
v___x_3451_ = l_Lean_Level_Canonical_instBEqVarNode_beq(v_head_3447_, v_head_3449_);
if (v___x_3451_ == 0)
{
return v___x_3451_;
}
else
{
v_x_3442_ = v_tail_3448_;
v_x_3443_ = v_tail_3450_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_beq___at___00instBEqOption_beq___at___00Lean_Level_isEquiv_spec__1_spec__1___boxed(lean_object* v_x_3453_, lean_object* v_x_3454_){
_start:
{
uint8_t v_res_3455_; lean_object* v_r_3456_; 
v_res_3455_ = l_List_beq___at___00instBEqOption_beq___at___00Lean_Level_isEquiv_spec__1_spec__1(v_x_3453_, v_x_3454_);
lean_dec(v_x_3454_);
lean_dec(v_x_3453_);
v_r_3456_ = lean_box(v_res_3455_);
return v_r_3456_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Level_isEquiv_spec__1(lean_object* v_x_3457_, lean_object* v_x_3458_){
_start:
{
if (lean_obj_tag(v_x_3457_) == 0)
{
if (lean_obj_tag(v_x_3458_) == 0)
{
uint8_t v___x_3459_; 
v___x_3459_ = 1;
return v___x_3459_;
}
else
{
uint8_t v___x_3460_; 
v___x_3460_ = 0;
return v___x_3460_;
}
}
else
{
if (lean_obj_tag(v_x_3458_) == 0)
{
uint8_t v___x_3461_; 
v___x_3461_ = 0;
return v___x_3461_;
}
else
{
lean_object* v_val_3462_; lean_object* v_val_3463_; lean_object* v_const_3464_; lean_object* v_var_3465_; lean_object* v_const_3466_; lean_object* v_var_3467_; uint8_t v___x_3468_; 
v_val_3462_ = lean_ctor_get(v_x_3457_, 0);
v_val_3463_ = lean_ctor_get(v_x_3458_, 0);
v_const_3464_ = lean_ctor_get(v_val_3462_, 0);
v_var_3465_ = lean_ctor_get(v_val_3462_, 1);
v_const_3466_ = lean_ctor_get(v_val_3463_, 0);
v_var_3467_ = lean_ctor_get(v_val_3463_, 1);
v___x_3468_ = lean_nat_dec_eq(v_const_3464_, v_const_3466_);
if (v___x_3468_ == 0)
{
return v___x_3468_;
}
else
{
uint8_t v___x_3469_; 
v___x_3469_ = l_List_beq___at___00instBEqOption_beq___at___00Lean_Level_isEquiv_spec__1_spec__1(v_var_3465_, v_var_3467_);
return v___x_3469_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Level_isEquiv_spec__1___boxed(lean_object* v_x_3470_, lean_object* v_x_3471_){
_start:
{
uint8_t v_res_3472_; lean_object* v_r_3473_; 
v_res_3472_ = l_instBEqOption_beq___at___00Lean_Level_isEquiv_spec__1(v_x_3470_, v_x_3471_);
lean_dec(v_x_3471_);
lean_dec(v_x_3470_);
v_r_3473_ = lean_box(v_res_3472_);
return v_r_3473_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Level_isEquiv_spec__0___redArg(lean_object* v_t_3474_, lean_object* v_k_3475_){
_start:
{
if (lean_obj_tag(v_t_3474_) == 0)
{
lean_object* v_k_3476_; lean_object* v_v_3477_; lean_object* v_l_3478_; lean_object* v_r_3479_; uint8_t v___x_3480_; 
v_k_3476_ = lean_ctor_get(v_t_3474_, 1);
v_v_3477_ = lean_ctor_get(v_t_3474_, 2);
v_l_3478_ = lean_ctor_get(v_t_3474_, 3);
v_r_3479_ = lean_ctor_get(v_t_3474_, 4);
v___x_3480_ = l_List_compareLex___at___00Lean_Level_Canonical_NormLevel_addVar_spec__0(v_k_3475_, v_k_3476_);
switch(v___x_3480_)
{
case 0:
{
v_t_3474_ = v_l_3478_;
goto _start;
}
case 1:
{
lean_object* v___x_3482_; 
lean_inc(v_v_3477_);
v___x_3482_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3482_, 0, v_v_3477_);
return v___x_3482_;
}
default: 
{
v_t_3474_ = v_r_3479_;
goto _start;
}
}
}
else
{
lean_object* v___x_3484_; 
v___x_3484_ = lean_box(0);
return v___x_3484_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Level_isEquiv_spec__0___redArg___boxed(lean_object* v_t_3485_, lean_object* v_k_3486_){
_start:
{
lean_object* v_res_3487_; 
v_res_3487_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Level_isEquiv_spec__0___redArg(v_t_3485_, v_k_3486_);
lean_dec(v_k_3486_);
lean_dec(v_t_3485_);
return v_res_3487_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_isEquiv_spec__2(uint8_t v___x_3488_, lean_object* v___x_3489_, lean_object* v_init_3490_, lean_object* v_x_3491_){
_start:
{
if (lean_obj_tag(v_x_3491_) == 0)
{
lean_object* v_k_3492_; lean_object* v_v_3493_; lean_object* v_l_3494_; lean_object* v_r_3495_; lean_object* v___x_3496_; 
v_k_3492_ = lean_ctor_get(v_x_3491_, 1);
v_v_3493_ = lean_ctor_get(v_x_3491_, 2);
v_l_3494_ = lean_ctor_get(v_x_3491_, 3);
v_r_3495_ = lean_ctor_get(v_x_3491_, 4);
v___x_3496_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_isEquiv_spec__2(v___x_3488_, v___x_3489_, v_init_3490_, v_l_3494_);
if (lean_obj_tag(v___x_3496_) == 0)
{
return v___x_3496_;
}
else
{
lean_object* v___x_3498_; uint8_t v_isShared_3499_; uint8_t v_isSharedCheck_3513_; 
v_isSharedCheck_3513_ = !lean_is_exclusive(v___x_3496_);
if (v_isSharedCheck_3513_ == 0)
{
lean_object* v_unused_3514_; 
v_unused_3514_ = lean_ctor_get(v___x_3496_, 0);
lean_dec(v_unused_3514_);
v___x_3498_ = v___x_3496_;
v_isShared_3499_ = v_isSharedCheck_3513_;
goto v_resetjp_3497_;
}
else
{
lean_dec(v___x_3496_);
v___x_3498_ = lean_box(0);
v_isShared_3499_ = v_isSharedCheck_3513_;
goto v_resetjp_3497_;
}
v_resetjp_3497_:
{
lean_object* v___x_3500_; lean_object* v___x_3508_; lean_object* v___x_3509_; uint8_t v___x_3510_; 
v___x_3500_ = lean_box(0);
v___x_3508_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Level_isEquiv_spec__0___redArg(v___x_3489_, v_k_3492_);
lean_inc(v_v_3493_);
v___x_3509_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3509_, 0, v_v_3493_);
v___x_3510_ = l_instBEqOption_beq___at___00Lean_Level_isEquiv_spec__1(v___x_3508_, v___x_3509_);
lean_dec_ref_known(v___x_3509_, 1);
lean_dec(v___x_3508_);
if (v___x_3510_ == 0)
{
goto v___jp_3501_;
}
else
{
if (v___x_3488_ == 0)
{
lean_object* v___x_3511_; 
lean_del_object(v___x_3498_);
v___x_3511_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__11));
v_init_3490_ = v___x_3511_;
v_x_3491_ = v_r_3495_;
goto _start;
}
else
{
goto v___jp_3501_;
}
}
v___jp_3501_:
{
lean_object* v___x_3502_; lean_object* v___x_3503_; lean_object* v___x_3504_; lean_object* v___x_3506_; 
v___x_3502_ = lean_box(v___x_3488_);
v___x_3503_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3503_, 0, v___x_3502_);
v___x_3504_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3504_, 0, v___x_3503_);
lean_ctor_set(v___x_3504_, 1, v___x_3500_);
if (v_isShared_3499_ == 0)
{
lean_ctor_set_tag(v___x_3498_, 0);
lean_ctor_set(v___x_3498_, 0, v___x_3504_);
v___x_3506_ = v___x_3498_;
goto v_reusejp_3505_;
}
else
{
lean_object* v_reuseFailAlloc_3507_; 
v_reuseFailAlloc_3507_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3507_, 0, v___x_3504_);
v___x_3506_ = v_reuseFailAlloc_3507_;
goto v_reusejp_3505_;
}
v_reusejp_3505_:
{
return v___x_3506_;
}
}
}
}
}
else
{
lean_object* v___x_3515_; 
v___x_3515_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3515_, 0, v_init_3490_);
return v___x_3515_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_isEquiv_spec__2___boxed(lean_object* v___x_3516_, lean_object* v___x_3517_, lean_object* v_init_3518_, lean_object* v_x_3519_){
_start:
{
uint8_t v___x_589__boxed_3520_; lean_object* v_res_3521_; 
v___x_589__boxed_3520_ = lean_unbox(v___x_3516_);
v_res_3521_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_isEquiv_spec__2(v___x_589__boxed_3520_, v___x_3517_, v_init_3518_, v_x_3519_);
lean_dec(v_x_3519_);
lean_dec(v___x_3517_);
return v_res_3521_;
}
}
LEAN_EXPORT uint8_t lean_level_is_equiv(lean_object* v_u_3522_, lean_object* v_v_3523_){
_start:
{
lean_object* v___y_3525_; uint8_t v___x_3530_; uint8_t v___x_3531_; 
v___x_3530_ = lean_level_eq(v_u_3522_, v_v_3523_);
v___x_3531_ = 1;
if (v___x_3530_ == 0)
{
lean_object* v_un_3532_; lean_object* v_vn_3533_; uint8_t v___x_3534_; 
v_un_3532_ = l_Lean_Level_normalize(v_u_3522_);
lean_dec(v_u_3522_);
v_vn_3533_ = l_Lean_Level_normalize(v_v_3523_);
lean_dec(v_v_3523_);
v___x_3534_ = lean_level_eq(v_un_3532_, v_vn_3533_);
if (v___x_3534_ == 0)
{
lean_object* v___x_3535_; lean_object* v___x_3536_; lean_object* v___y_3542_; lean_object* v___x_3547_; lean_object* v___x_3548_; lean_object* v_a_3549_; 
v___x_3535_ = l_Lean_Level_Canonical_normalize(v_un_3532_);
v___x_3536_ = l_Lean_Level_Canonical_normalize(v_vn_3533_);
v___x_3547_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__11));
v___x_3548_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_isEquiv_spec__2(v___x_3534_, v___x_3536_, v___x_3547_, v___x_3535_);
v_a_3549_ = lean_ctor_get(v___x_3548_, 0);
lean_inc(v_a_3549_);
lean_dec_ref(v___x_3548_);
v___y_3542_ = v_a_3549_;
goto v___jp_3541_;
v___jp_3537_:
{
lean_object* v___x_3538_; lean_object* v___x_3539_; lean_object* v_a_3540_; 
v___x_3538_ = ((lean_object*)(l_Lean_Level_Canonical_instBEqNormLevel___lam__2___closed__11));
v___x_3539_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Level_isEquiv_spec__2(v___x_3534_, v___x_3535_, v___x_3538_, v___x_3536_);
lean_dec(v___x_3536_);
lean_dec(v___x_3535_);
v_a_3540_ = lean_ctor_get(v___x_3539_, 0);
lean_inc(v_a_3540_);
lean_dec_ref(v___x_3539_);
v___y_3525_ = v_a_3540_;
goto v___jp_3524_;
}
v___jp_3541_:
{
lean_object* v_fst_3543_; 
v_fst_3543_ = lean_ctor_get(v___y_3542_, 0);
lean_inc(v_fst_3543_);
lean_dec_ref(v___y_3542_);
if (lean_obj_tag(v_fst_3543_) == 0)
{
goto v___jp_3537_;
}
else
{
lean_object* v_val_3544_; uint8_t v___x_3545_; 
v_val_3544_ = lean_ctor_get(v_fst_3543_, 0);
lean_inc(v_val_3544_);
lean_dec_ref_known(v_fst_3543_, 1);
v___x_3545_ = lean_unbox(v_val_3544_);
if (v___x_3545_ == 0)
{
uint8_t v___x_3546_; 
lean_dec(v___x_3536_);
lean_dec(v___x_3535_);
v___x_3546_ = lean_unbox(v_val_3544_);
lean_dec(v_val_3544_);
return v___x_3546_;
}
else
{
lean_dec(v_val_3544_);
goto v___jp_3537_;
}
}
}
}
else
{
lean_dec(v_vn_3533_);
lean_dec(v_un_3532_);
return v___x_3531_;
}
}
else
{
lean_dec(v_v_3523_);
lean_dec(v_u_3522_);
return v___x_3531_;
}
v___jp_3524_:
{
lean_object* v_fst_3526_; 
v_fst_3526_ = lean_ctor_get(v___y_3525_, 0);
lean_inc(v_fst_3526_);
lean_dec_ref(v___y_3525_);
if (lean_obj_tag(v_fst_3526_) == 0)
{
uint8_t v___x_3527_; 
v___x_3527_ = 1;
return v___x_3527_;
}
else
{
lean_object* v_val_3528_; uint8_t v___x_3529_; 
v_val_3528_ = lean_ctor_get(v_fst_3526_, 0);
lean_inc(v_val_3528_);
lean_dec_ref_known(v_fst_3526_, 1);
v___x_3529_ = lean_unbox(v_val_3528_);
lean_dec(v_val_3528_);
return v___x_3529_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_isEquiv___boxed(lean_object* v_u_3550_, lean_object* v_v_3551_){
_start:
{
uint8_t v_res_3552_; lean_object* v_r_3553_; 
v_res_3552_ = lean_level_is_equiv(v_u_3550_, v_v_3551_);
v_r_3553_ = lean_box(v_res_3552_);
return v_r_3553_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Level_isEquiv_spec__0(lean_object* v_00_u03b4_3554_, lean_object* v_t_3555_, lean_object* v_k_3556_){
_start:
{
lean_object* v___x_3557_; 
v___x_3557_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Level_isEquiv_spec__0___redArg(v_t_3555_, v_k_3556_);
return v___x_3557_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Level_isEquiv_spec__0___boxed(lean_object* v_00_u03b4_3558_, lean_object* v_t_3559_, lean_object* v_k_3560_){
_start:
{
lean_object* v_res_3561_; 
v_res_3561_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Level_isEquiv_spec__0(v_00_u03b4_3558_, v_t_3559_, v_k_3560_);
lean_dec(v_k_3560_);
lean_dec(v_t_3559_);
return v_res_3561_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_dec(lean_object* v_x_3562_){
_start:
{
lean_object* v_l_u2081_3564_; lean_object* v_l_u2082_3565_; 
switch(lean_obj_tag(v_x_3562_))
{
case 1:
{
lean_object* v_a_3578_; lean_object* v___x_3579_; 
v_a_3578_ = lean_ctor_get(v_x_3562_, 0);
lean_inc(v_a_3578_);
v___x_3579_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3579_, 0, v_a_3578_);
return v___x_3579_;
}
case 2:
{
lean_object* v_a_3580_; lean_object* v_a_3581_; 
v_a_3580_ = lean_ctor_get(v_x_3562_, 0);
v_a_3581_ = lean_ctor_get(v_x_3562_, 1);
v_l_u2081_3564_ = v_a_3580_;
v_l_u2082_3565_ = v_a_3581_;
goto v___jp_3563_;
}
case 3:
{
lean_object* v_a_3582_; lean_object* v_a_3583_; 
v_a_3582_ = lean_ctor_get(v_x_3562_, 0);
v_a_3583_ = lean_ctor_get(v_x_3562_, 1);
v_l_u2081_3564_ = v_a_3582_;
v_l_u2082_3565_ = v_a_3583_;
goto v___jp_3563_;
}
default: 
{
lean_object* v___x_3584_; 
v___x_3584_ = lean_box(0);
return v___x_3584_;
}
}
v___jp_3563_:
{
lean_object* v___x_3566_; 
v___x_3566_ = l_Lean_Level_dec(v_l_u2081_3564_);
if (lean_obj_tag(v___x_3566_) == 0)
{
return v___x_3566_;
}
else
{
lean_object* v_val_3567_; lean_object* v___x_3568_; 
v_val_3567_ = lean_ctor_get(v___x_3566_, 0);
lean_inc(v_val_3567_);
lean_dec_ref_known(v___x_3566_, 1);
v___x_3568_ = l_Lean_Level_dec(v_l_u2082_3565_);
if (lean_obj_tag(v___x_3568_) == 0)
{
lean_dec(v_val_3567_);
return v___x_3568_;
}
else
{
lean_object* v_val_3569_; lean_object* v___x_3571_; uint8_t v_isShared_3572_; uint8_t v_isSharedCheck_3577_; 
v_val_3569_ = lean_ctor_get(v___x_3568_, 0);
v_isSharedCheck_3577_ = !lean_is_exclusive(v___x_3568_);
if (v_isSharedCheck_3577_ == 0)
{
v___x_3571_ = v___x_3568_;
v_isShared_3572_ = v_isSharedCheck_3577_;
goto v_resetjp_3570_;
}
else
{
lean_inc(v_val_3569_);
lean_dec(v___x_3568_);
v___x_3571_ = lean_box(0);
v_isShared_3572_ = v_isSharedCheck_3577_;
goto v_resetjp_3570_;
}
v_resetjp_3570_:
{
lean_object* v___x_3573_; lean_object* v___x_3575_; 
v___x_3573_ = l_Lean_Level_max___override(v_val_3567_, v_val_3569_);
if (v_isShared_3572_ == 0)
{
lean_ctor_set(v___x_3571_, 0, v___x_3573_);
v___x_3575_ = v___x_3571_;
goto v_reusejp_3574_;
}
else
{
lean_object* v_reuseFailAlloc_3576_; 
v_reuseFailAlloc_3576_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3576_, 0, v___x_3573_);
v___x_3575_ = v_reuseFailAlloc_3576_;
goto v_reusejp_3574_;
}
v_reusejp_3574_:
{
return v___x_3575_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_dec___boxed(lean_object* v_x_3585_){
_start:
{
lean_object* v_res_3586_; 
v_res_3586_ = l_Lean_Level_dec(v_x_3585_);
lean_dec(v_x_3585_);
return v_res_3586_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_ctorIdx___impl(lean_object* v_x_3587_){
_start:
{
lean_object* v___x_3588_; 
v___x_3588_ = lean_obj_tag_nat(v_x_3587_);
return v___x_3588_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_ctorIdx___impl___boxed(lean_object* v_x_3589_){
_start:
{
lean_object* v_res_3590_; 
v_res_3590_ = l_Lean_Level_PP_Result_ctorIdx___impl(v_x_3589_);
lean_dec_ref(v_x_3589_);
return v_res_3590_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_ctorElim___redArg(lean_object* v_t_3591_, lean_object* v_k_3592_){
_start:
{
if (lean_obj_tag(v_t_3591_) == 2)
{
lean_object* v_a_3593_; lean_object* v_a_3594_; lean_object* v___x_3595_; 
v_a_3593_ = lean_ctor_get(v_t_3591_, 0);
lean_inc_ref(v_a_3593_);
v_a_3594_ = lean_ctor_get(v_t_3591_, 1);
lean_inc(v_a_3594_);
lean_dec_ref_known(v_t_3591_, 2);
v___x_3595_ = lean_apply_2(v_k_3592_, v_a_3593_, v_a_3594_);
return v___x_3595_;
}
else
{
lean_object* v_a_3596_; lean_object* v___x_3597_; 
v_a_3596_ = lean_ctor_get(v_t_3591_, 0);
lean_inc(v_a_3596_);
lean_dec_ref(v_t_3591_);
v___x_3597_ = lean_apply_1(v_k_3592_, v_a_3596_);
return v___x_3597_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_ctorElim(lean_object* v_motive__1_3598_, lean_object* v_ctorIdx_3599_, lean_object* v_t_3600_, lean_object* v_h_3601_, lean_object* v_k_3602_){
_start:
{
lean_object* v___x_3603_; 
v___x_3603_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3600_, v_k_3602_);
return v___x_3603_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_ctorElim___boxed(lean_object* v_motive__1_3604_, lean_object* v_ctorIdx_3605_, lean_object* v_t_3606_, lean_object* v_h_3607_, lean_object* v_k_3608_){
_start:
{
lean_object* v_res_3609_; 
v_res_3609_ = l_Lean_Level_PP_Result_ctorElim(v_motive__1_3604_, v_ctorIdx_3605_, v_t_3606_, v_h_3607_, v_k_3608_);
lean_dec(v_ctorIdx_3605_);
return v_res_3609_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_leaf_elim___redArg(lean_object* v_t_3610_, lean_object* v_leaf_3611_){
_start:
{
lean_object* v___x_3612_; 
v___x_3612_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3610_, v_leaf_3611_);
return v___x_3612_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_leaf_elim(lean_object* v_motive__1_3613_, lean_object* v_t_3614_, lean_object* v_h_3615_, lean_object* v_leaf_3616_){
_start:
{
lean_object* v___x_3617_; 
v___x_3617_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3614_, v_leaf_3616_);
return v___x_3617_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_num_elim___redArg(lean_object* v_t_3618_, lean_object* v_num_3619_){
_start:
{
lean_object* v___x_3620_; 
v___x_3620_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3618_, v_num_3619_);
return v___x_3620_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_num_elim(lean_object* v_motive__1_3621_, lean_object* v_t_3622_, lean_object* v_h_3623_, lean_object* v_num_3624_){
_start:
{
lean_object* v___x_3625_; 
v___x_3625_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3622_, v_num_3624_);
return v___x_3625_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_offset_elim___redArg(lean_object* v_t_3626_, lean_object* v_offset_3627_){
_start:
{
lean_object* v___x_3628_; 
v___x_3628_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3626_, v_offset_3627_);
return v___x_3628_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_offset_elim(lean_object* v_motive__1_3629_, lean_object* v_t_3630_, lean_object* v_h_3631_, lean_object* v_offset_3632_){
_start:
{
lean_object* v___x_3633_; 
v___x_3633_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3630_, v_offset_3632_);
return v___x_3633_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_maxNode_elim___redArg(lean_object* v_t_3634_, lean_object* v_maxNode_3635_){
_start:
{
lean_object* v___x_3636_; 
v___x_3636_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3634_, v_maxNode_3635_);
return v___x_3636_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_maxNode_elim(lean_object* v_motive__1_3637_, lean_object* v_t_3638_, lean_object* v_h_3639_, lean_object* v_maxNode_3640_){
_start:
{
lean_object* v___x_3641_; 
v___x_3641_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3638_, v_maxNode_3640_);
return v___x_3641_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_imaxNode_elim___redArg(lean_object* v_t_3642_, lean_object* v_imaxNode_3643_){
_start:
{
lean_object* v___x_3644_; 
v___x_3644_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3642_, v_imaxNode_3643_);
return v___x_3644_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_imaxNode_elim(lean_object* v_motive__1_3645_, lean_object* v_t_3646_, lean_object* v_h_3647_, lean_object* v_imaxNode_3648_){
_start:
{
lean_object* v___x_3649_; 
v___x_3649_ = l_Lean_Level_PP_Result_ctorElim___redArg(v_t_3646_, v_imaxNode_3648_);
return v___x_3649_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_succ(lean_object* v_x_3650_){
_start:
{
switch(lean_obj_tag(v_x_3650_))
{
case 1:
{
lean_object* v_a_3651_; lean_object* v___x_3653_; uint8_t v_isShared_3654_; uint8_t v_isSharedCheck_3660_; 
v_a_3651_ = lean_ctor_get(v_x_3650_, 0);
v_isSharedCheck_3660_ = !lean_is_exclusive(v_x_3650_);
if (v_isSharedCheck_3660_ == 0)
{
v___x_3653_ = v_x_3650_;
v_isShared_3654_ = v_isSharedCheck_3660_;
goto v_resetjp_3652_;
}
else
{
lean_inc(v_a_3651_);
lean_dec(v_x_3650_);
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
lean_ctor_set(v___x_3653_, 0, v___x_3656_);
v___x_3658_ = v___x_3653_;
goto v_reusejp_3657_;
}
else
{
lean_object* v_reuseFailAlloc_3659_; 
v_reuseFailAlloc_3659_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3659_, 0, v___x_3656_);
v___x_3658_ = v_reuseFailAlloc_3659_;
goto v_reusejp_3657_;
}
v_reusejp_3657_:
{
return v___x_3658_;
}
}
}
case 2:
{
lean_object* v_a_3661_; lean_object* v_a_3662_; lean_object* v___x_3664_; uint8_t v_isShared_3665_; uint8_t v_isSharedCheck_3671_; 
v_a_3661_ = lean_ctor_get(v_x_3650_, 0);
v_a_3662_ = lean_ctor_get(v_x_3650_, 1);
v_isSharedCheck_3671_ = !lean_is_exclusive(v_x_3650_);
if (v_isSharedCheck_3671_ == 0)
{
v___x_3664_ = v_x_3650_;
v_isShared_3665_ = v_isSharedCheck_3671_;
goto v_resetjp_3663_;
}
else
{
lean_inc(v_a_3662_);
lean_inc(v_a_3661_);
lean_dec(v_x_3650_);
v___x_3664_ = lean_box(0);
v_isShared_3665_ = v_isSharedCheck_3671_;
goto v_resetjp_3663_;
}
v_resetjp_3663_:
{
lean_object* v___x_3666_; lean_object* v___x_3667_; lean_object* v___x_3669_; 
v___x_3666_ = lean_unsigned_to_nat(1u);
v___x_3667_ = lean_nat_add(v_a_3662_, v___x_3666_);
lean_dec(v_a_3662_);
if (v_isShared_3665_ == 0)
{
lean_ctor_set(v___x_3664_, 1, v___x_3667_);
v___x_3669_ = v___x_3664_;
goto v_reusejp_3668_;
}
else
{
lean_object* v_reuseFailAlloc_3670_; 
v_reuseFailAlloc_3670_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3670_, 0, v_a_3661_);
lean_ctor_set(v_reuseFailAlloc_3670_, 1, v___x_3667_);
v___x_3669_ = v_reuseFailAlloc_3670_;
goto v_reusejp_3668_;
}
v_reusejp_3668_:
{
return v___x_3669_;
}
}
}
default: 
{
lean_object* v___x_3672_; lean_object* v___x_3673_; 
v___x_3672_ = lean_unsigned_to_nat(1u);
v___x_3673_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3673_, 0, v_x_3650_);
lean_ctor_set(v___x_3673_, 1, v___x_3672_);
return v___x_3673_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_max(lean_object* v_x_3674_, lean_object* v_x_3675_){
_start:
{
if (lean_obj_tag(v_x_3675_) == 3)
{
lean_object* v_a_3676_; lean_object* v___x_3678_; uint8_t v_isShared_3679_; uint8_t v_isSharedCheck_3684_; 
v_a_3676_ = lean_ctor_get(v_x_3675_, 0);
v_isSharedCheck_3684_ = !lean_is_exclusive(v_x_3675_);
if (v_isSharedCheck_3684_ == 0)
{
v___x_3678_ = v_x_3675_;
v_isShared_3679_ = v_isSharedCheck_3684_;
goto v_resetjp_3677_;
}
else
{
lean_inc(v_a_3676_);
lean_dec(v_x_3675_);
v___x_3678_ = lean_box(0);
v_isShared_3679_ = v_isSharedCheck_3684_;
goto v_resetjp_3677_;
}
v_resetjp_3677_:
{
lean_object* v___x_3680_; lean_object* v___x_3682_; 
v___x_3680_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3680_, 0, v_x_3674_);
lean_ctor_set(v___x_3680_, 1, v_a_3676_);
if (v_isShared_3679_ == 0)
{
lean_ctor_set(v___x_3678_, 0, v___x_3680_);
v___x_3682_ = v___x_3678_;
goto v_reusejp_3681_;
}
else
{
lean_object* v_reuseFailAlloc_3683_; 
v_reuseFailAlloc_3683_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3683_, 0, v___x_3680_);
v___x_3682_ = v_reuseFailAlloc_3683_;
goto v_reusejp_3681_;
}
v_reusejp_3681_:
{
return v___x_3682_;
}
}
}
else
{
lean_object* v___x_3685_; lean_object* v___x_3686_; lean_object* v___x_3687_; lean_object* v___x_3688_; 
v___x_3685_ = lean_box(0);
v___x_3686_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3686_, 0, v_x_3675_);
lean_ctor_set(v___x_3686_, 1, v___x_3685_);
v___x_3687_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3687_, 0, v_x_3674_);
lean_ctor_set(v___x_3687_, 1, v___x_3686_);
v___x_3688_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3688_, 0, v___x_3687_);
return v___x_3688_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_imax(lean_object* v_x_3689_, lean_object* v_x_3690_){
_start:
{
if (lean_obj_tag(v_x_3690_) == 4)
{
lean_object* v_a_3691_; lean_object* v___x_3693_; uint8_t v_isShared_3694_; uint8_t v_isSharedCheck_3699_; 
v_a_3691_ = lean_ctor_get(v_x_3690_, 0);
v_isSharedCheck_3699_ = !lean_is_exclusive(v_x_3690_);
if (v_isSharedCheck_3699_ == 0)
{
v___x_3693_ = v_x_3690_;
v_isShared_3694_ = v_isSharedCheck_3699_;
goto v_resetjp_3692_;
}
else
{
lean_inc(v_a_3691_);
lean_dec(v_x_3690_);
v___x_3693_ = lean_box(0);
v_isShared_3694_ = v_isSharedCheck_3699_;
goto v_resetjp_3692_;
}
v_resetjp_3692_:
{
lean_object* v___x_3695_; lean_object* v___x_3697_; 
v___x_3695_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3695_, 0, v_x_3689_);
lean_ctor_set(v___x_3695_, 1, v_a_3691_);
if (v_isShared_3694_ == 0)
{
lean_ctor_set(v___x_3693_, 0, v___x_3695_);
v___x_3697_ = v___x_3693_;
goto v_reusejp_3696_;
}
else
{
lean_object* v_reuseFailAlloc_3698_; 
v_reuseFailAlloc_3698_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3698_, 0, v___x_3695_);
v___x_3697_ = v_reuseFailAlloc_3698_;
goto v_reusejp_3696_;
}
v_reusejp_3696_:
{
return v___x_3697_;
}
}
}
else
{
lean_object* v___x_3700_; lean_object* v___x_3701_; lean_object* v___x_3702_; lean_object* v___x_3703_; 
v___x_3700_ = lean_box(0);
v___x_3701_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3701_, 0, v_x_3690_);
lean_ctor_set(v___x_3701_, 1, v___x_3700_);
v___x_3702_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3702_, 0, v_x_3689_);
lean_ctor_set(v___x_3702_, 1, v___x_3701_);
v___x_3703_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_3703_, 0, v___x_3702_);
return v___x_3703_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_toResult(lean_object* v_l_3722_, lean_object* v_a_3723_){
_start:
{
switch(lean_obj_tag(v_l_3722_))
{
case 0:
{
lean_object* v___x_3724_; 
v___x_3724_ = ((lean_object*)(l_Lean_Level_PP_toResult___closed__0));
return v___x_3724_;
}
case 1:
{
lean_object* v_a_3725_; lean_object* v___x_3726_; lean_object* v___x_3727_; 
v_a_3725_ = lean_ctor_get(v_l_3722_, 0);
lean_inc(v_a_3725_);
lean_dec_ref_known(v_l_3722_, 1);
v___x_3726_ = l_Lean_Level_PP_toResult(v_a_3725_, v_a_3723_);
v___x_3727_ = l_Lean_Level_PP_Result_succ(v___x_3726_);
return v___x_3727_;
}
case 2:
{
lean_object* v_a_3728_; lean_object* v_a_3729_; lean_object* v___x_3730_; lean_object* v___x_3731_; lean_object* v___x_3732_; 
v_a_3728_ = lean_ctor_get(v_l_3722_, 0);
lean_inc(v_a_3728_);
v_a_3729_ = lean_ctor_get(v_l_3722_, 1);
lean_inc(v_a_3729_);
lean_dec_ref_known(v_l_3722_, 2);
v___x_3730_ = l_Lean_Level_PP_toResult(v_a_3728_, v_a_3723_);
v___x_3731_ = l_Lean_Level_PP_toResult(v_a_3729_, v_a_3723_);
v___x_3732_ = l_Lean_Level_PP_Result_max(v___x_3730_, v___x_3731_);
return v___x_3732_;
}
case 3:
{
lean_object* v_a_3733_; lean_object* v_a_3734_; lean_object* v___x_3735_; lean_object* v___x_3736_; lean_object* v___x_3737_; 
v_a_3733_ = lean_ctor_get(v_l_3722_, 0);
lean_inc(v_a_3733_);
v_a_3734_ = lean_ctor_get(v_l_3722_, 1);
lean_inc(v_a_3734_);
lean_dec_ref_known(v_l_3722_, 2);
v___x_3735_ = l_Lean_Level_PP_toResult(v_a_3733_, v_a_3723_);
v___x_3736_ = l_Lean_Level_PP_toResult(v_a_3734_, v_a_3723_);
v___x_3737_ = l_Lean_Level_PP_Result_imax(v___x_3735_, v___x_3736_);
return v___x_3737_;
}
case 4:
{
lean_object* v_a_3738_; lean_object* v___x_3739_; 
v_a_3738_ = lean_ctor_get(v_l_3722_, 0);
lean_inc(v_a_3738_);
lean_dec_ref_known(v_l_3722_, 1);
v___x_3739_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3739_, 0, v_a_3738_);
return v___x_3739_;
}
default: 
{
uint8_t v_mvars_3740_; 
v_mvars_3740_ = lean_ctor_get_uint8(v_a_3723_, sizeof(void*)*1);
if (v_mvars_3740_ == 0)
{
lean_object* v___x_3741_; 
lean_dec_ref_known(v_l_3722_, 1);
v___x_3741_ = ((lean_object*)(l_Lean_Level_PP_toResult___closed__3));
return v___x_3741_;
}
else
{
lean_object* v_a_3742_; lean_object* v_lIndex_x3f_3743_; lean_object* v___x_3744_; 
v_a_3742_ = lean_ctor_get(v_l_3722_, 0);
lean_inc_n(v_a_3742_, 2);
lean_dec_ref_known(v_l_3722_, 1);
v_lIndex_x3f_3743_ = lean_ctor_get(v_a_3723_, 0);
lean_inc_ref(v_lIndex_x3f_3743_);
v___x_3744_ = lean_apply_1(v_lIndex_x3f_3743_, v_a_3742_);
if (lean_obj_tag(v___x_3744_) == 0)
{
lean_object* v___x_3745_; lean_object* v___x_3746_; lean_object* v___x_3747_; lean_object* v___x_3748_; 
v___x_3745_ = ((lean_object*)(l_Lean_Level_PP_toResult___closed__5));
v___x_3746_ = ((lean_object*)(l_Lean_Level_PP_toResult___closed__7));
v___x_3747_ = l_Lean_Name_replacePrefix(v_a_3742_, v___x_3745_, v___x_3746_);
v___x_3748_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3748_, 0, v___x_3747_);
return v___x_3748_;
}
else
{
lean_object* v_val_3749_; lean_object* v___x_3751_; uint8_t v_isShared_3752_; uint8_t v_isSharedCheck_3760_; 
lean_dec(v_a_3742_);
v_val_3749_ = lean_ctor_get(v___x_3744_, 0);
v_isSharedCheck_3760_ = !lean_is_exclusive(v___x_3744_);
if (v_isSharedCheck_3760_ == 0)
{
v___x_3751_ = v___x_3744_;
v_isShared_3752_ = v_isSharedCheck_3760_;
goto v_resetjp_3750_;
}
else
{
lean_inc(v_val_3749_);
lean_dec(v___x_3744_);
v___x_3751_ = lean_box(0);
v_isShared_3752_ = v_isSharedCheck_3760_;
goto v_resetjp_3750_;
}
v_resetjp_3750_:
{
lean_object* v___x_3753_; lean_object* v___x_3754_; lean_object* v___x_3755_; lean_object* v___x_3756_; lean_object* v___x_3758_; 
v___x_3753_ = ((lean_object*)(l_Lean_Level_PP_toResult___closed__9));
v___x_3754_ = lean_unsigned_to_nat(1u);
v___x_3755_ = lean_nat_add(v_val_3749_, v___x_3754_);
lean_dec(v_val_3749_);
v___x_3756_ = l_Lean_Name_num___override(v___x_3753_, v___x_3755_);
if (v_isShared_3752_ == 0)
{
lean_ctor_set_tag(v___x_3751_, 0);
lean_ctor_set(v___x_3751_, 0, v___x_3756_);
v___x_3758_ = v___x_3751_;
goto v_reusejp_3757_;
}
else
{
lean_object* v_reuseFailAlloc_3759_; 
v_reuseFailAlloc_3759_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3759_, 0, v___x_3756_);
v___x_3758_ = v_reuseFailAlloc_3759_;
goto v_reusejp_3757_;
}
v_reusejp_3757_:
{
return v___x_3758_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_toResult___boxed(lean_object* v_l_3761_, lean_object* v_a_3762_){
_start:
{
lean_object* v_res_3763_; 
v_res_3763_ = l_Lean_Level_PP_toResult(v_l_3761_, v_a_3762_);
lean_dec_ref(v_a_3762_);
return v_res_3763_;
}
}
static lean_object* _init_l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__1(void){
_start:
{
lean_object* v___x_3765_; lean_object* v___x_3766_; 
v___x_3765_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__0));
v___x_3766_ = lean_string_length(v___x_3765_);
return v___x_3766_;
}
}
static lean_object* _init_l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__2(void){
_start:
{
lean_object* v___x_3767_; lean_object* v___x_3768_; 
v___x_3767_ = lean_obj_once(&l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__1, &l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__1_once, _init_l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__1);
v___x_3768_ = lean_nat_to_int(v___x_3767_);
return v___x_3768_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse(lean_object* v_x_3773_, uint8_t v_x_3774_){
_start:
{
if (v_x_3774_ == 0)
{
lean_object* v___x_3775_; lean_object* v___x_3776_; lean_object* v___x_3777_; lean_object* v___x_3778_; lean_object* v___x_3779_; lean_object* v___x_3780_; uint8_t v___x_3781_; lean_object* v___x_3782_; 
v___x_3775_ = lean_obj_once(&l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__2, &l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__2_once, _init_l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__2);
v___x_3776_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__3));
v___x_3777_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3777_, 0, v___x_3776_);
lean_ctor_set(v___x_3777_, 1, v_x_3773_);
v___x_3778_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__4));
v___x_3779_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3779_, 0, v___x_3777_);
lean_ctor_set(v___x_3779_, 1, v___x_3778_);
v___x_3780_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3780_, 0, v___x_3775_);
lean_ctor_set(v___x_3780_, 1, v___x_3779_);
v___x_3781_ = 0;
v___x_3782_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3782_, 0, v___x_3780_);
lean_ctor_set_uint8(v___x_3782_, sizeof(void*)*1, v___x_3781_);
return v___x_3782_;
}
else
{
return v_x_3773_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___boxed(lean_object* v_x_3783_, lean_object* v_x_3784_){
_start:
{
uint8_t v_x_57__boxed_3785_; lean_object* v_res_3786_; 
v_x_57__boxed_3785_ = lean_unbox(v_x_3784_);
v_res_3786_ = l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse(v_x_3783_, v_x_57__boxed_3785_);
return v_res_3786_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_format(lean_object* v_x_3796_, uint8_t v_x_3797_){
_start:
{
switch(lean_obj_tag(v_x_3796_))
{
case 0:
{
lean_object* v_a_3798_; lean_object* v___x_3800_; uint8_t v_isShared_3801_; uint8_t v_isSharedCheck_3807_; 
v_a_3798_ = lean_ctor_get(v_x_3796_, 0);
v_isSharedCheck_3807_ = !lean_is_exclusive(v_x_3796_);
if (v_isSharedCheck_3807_ == 0)
{
v___x_3800_ = v_x_3796_;
v_isShared_3801_ = v_isSharedCheck_3807_;
goto v_resetjp_3799_;
}
else
{
lean_inc(v_a_3798_);
lean_dec(v_x_3796_);
v___x_3800_ = lean_box(0);
v_isShared_3801_ = v_isSharedCheck_3807_;
goto v_resetjp_3799_;
}
v_resetjp_3799_:
{
uint8_t v___x_3802_; lean_object* v___x_3803_; lean_object* v___x_3805_; 
v___x_3802_ = 1;
v___x_3803_ = l_Lean_Name_toString(v_a_3798_, v___x_3802_);
if (v_isShared_3801_ == 0)
{
lean_ctor_set_tag(v___x_3800_, 3);
lean_ctor_set(v___x_3800_, 0, v___x_3803_);
v___x_3805_ = v___x_3800_;
goto v_reusejp_3804_;
}
else
{
lean_object* v_reuseFailAlloc_3806_; 
v_reuseFailAlloc_3806_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3806_, 0, v___x_3803_);
v___x_3805_ = v_reuseFailAlloc_3806_;
goto v_reusejp_3804_;
}
v_reusejp_3804_:
{
return v___x_3805_;
}
}
}
case 1:
{
lean_object* v_a_3808_; lean_object* v___x_3810_; uint8_t v_isShared_3811_; uint8_t v_isSharedCheck_3816_; 
v_a_3808_ = lean_ctor_get(v_x_3796_, 0);
v_isSharedCheck_3816_ = !lean_is_exclusive(v_x_3796_);
if (v_isSharedCheck_3816_ == 0)
{
v___x_3810_ = v_x_3796_;
v_isShared_3811_ = v_isSharedCheck_3816_;
goto v_resetjp_3809_;
}
else
{
lean_inc(v_a_3808_);
lean_dec(v_x_3796_);
v___x_3810_ = lean_box(0);
v_isShared_3811_ = v_isSharedCheck_3816_;
goto v_resetjp_3809_;
}
v_resetjp_3809_:
{
lean_object* v___x_3812_; lean_object* v___x_3814_; 
v___x_3812_ = l_Nat_reprFast(v_a_3808_);
lean_dec(v_a_3808_);
if (v_isShared_3811_ == 0)
{
lean_ctor_set_tag(v___x_3810_, 3);
lean_ctor_set(v___x_3810_, 0, v___x_3812_);
v___x_3814_ = v___x_3810_;
goto v_reusejp_3813_;
}
else
{
lean_object* v_reuseFailAlloc_3815_; 
v_reuseFailAlloc_3815_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3815_, 0, v___x_3812_);
v___x_3814_ = v_reuseFailAlloc_3815_;
goto v_reusejp_3813_;
}
v_reusejp_3813_:
{
return v___x_3814_;
}
}
}
case 2:
{
lean_object* v_a_3817_; lean_object* v_a_3818_; lean_object* v___x_3820_; uint8_t v_isShared_3821_; uint8_t v_isSharedCheck_3837_; 
v_a_3817_ = lean_ctor_get(v_x_3796_, 0);
v_a_3818_ = lean_ctor_get(v_x_3796_, 1);
v_isSharedCheck_3837_ = !lean_is_exclusive(v_x_3796_);
if (v_isSharedCheck_3837_ == 0)
{
v___x_3820_ = v_x_3796_;
v_isShared_3821_ = v_isSharedCheck_3837_;
goto v_resetjp_3819_;
}
else
{
lean_inc(v_a_3818_);
lean_inc(v_a_3817_);
lean_dec(v_x_3796_);
v___x_3820_ = lean_box(0);
v_isShared_3821_ = v_isSharedCheck_3837_;
goto v_resetjp_3819_;
}
v_resetjp_3819_:
{
lean_object* v_zero_3822_; uint8_t v_isZero_3823_; 
v_zero_3822_ = lean_unsigned_to_nat(0u);
v_isZero_3823_ = lean_nat_dec_eq(v_a_3818_, v_zero_3822_);
if (v_isZero_3823_ == 1)
{
lean_del_object(v___x_3820_);
lean_dec(v_a_3818_);
v_x_3796_ = v_a_3817_;
goto _start;
}
else
{
lean_object* v_one_3825_; lean_object* v_n_3826_; lean_object* v_f_x27_3827_; lean_object* v___x_3828_; lean_object* v___x_3830_; 
v_one_3825_ = lean_unsigned_to_nat(1u);
v_n_3826_ = lean_nat_sub(v_a_3818_, v_one_3825_);
lean_dec(v_a_3818_);
v_f_x27_3827_ = l_Lean_Level_PP_Result_format(v_a_3817_, v_isZero_3823_);
v___x_3828_ = ((lean_object*)(l_Lean_Level_PP_Result_format___closed__1));
if (v_isShared_3821_ == 0)
{
lean_ctor_set_tag(v___x_3820_, 5);
lean_ctor_set(v___x_3820_, 1, v___x_3828_);
lean_ctor_set(v___x_3820_, 0, v_f_x27_3827_);
v___x_3830_ = v___x_3820_;
goto v_reusejp_3829_;
}
else
{
lean_object* v_reuseFailAlloc_3836_; 
v_reuseFailAlloc_3836_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3836_, 0, v_f_x27_3827_);
lean_ctor_set(v_reuseFailAlloc_3836_, 1, v___x_3828_);
v___x_3830_ = v_reuseFailAlloc_3836_;
goto v_reusejp_3829_;
}
v_reusejp_3829_:
{
lean_object* v___x_3831_; lean_object* v___x_3832_; lean_object* v___x_3833_; lean_object* v___x_3834_; lean_object* v___x_3835_; 
v___x_3831_ = lean_nat_add(v_n_3826_, v_one_3825_);
lean_dec(v_n_3826_);
v___x_3832_ = l_Nat_reprFast(v___x_3831_);
lean_dec(v___x_3831_);
v___x_3833_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3833_, 0, v___x_3832_);
v___x_3834_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3834_, 0, v___x_3830_);
lean_ctor_set(v___x_3834_, 1, v___x_3833_);
v___x_3835_ = l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse(v___x_3834_, v_x_3797_);
return v___x_3835_;
}
}
}
}
case 3:
{
lean_object* v_a_3838_; lean_object* v___x_3839_; lean_object* v___x_3840_; lean_object* v___x_3841_; uint8_t v___x_3842_; lean_object* v___x_3843_; lean_object* v___x_3844_; 
v_a_3838_ = lean_ctor_get(v_x_3796_, 0);
lean_inc(v_a_3838_);
lean_dec_ref_known(v_x_3796_, 1);
v___x_3839_ = ((lean_object*)(l_Lean_Level_PP_Result_format___closed__3));
v___x_3840_ = l___private_Lean_Level_0__Lean_Level_PP_Result_formatLst(v_a_3838_);
v___x_3841_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3841_, 0, v___x_3839_);
lean_ctor_set(v___x_3841_, 1, v___x_3840_);
v___x_3842_ = 0;
v___x_3843_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3843_, 0, v___x_3841_);
lean_ctor_set_uint8(v___x_3843_, sizeof(void*)*1, v___x_3842_);
v___x_3844_ = l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse(v___x_3843_, v_x_3797_);
return v___x_3844_;
}
default: 
{
lean_object* v_a_3845_; lean_object* v___x_3846_; lean_object* v___x_3847_; lean_object* v___x_3848_; uint8_t v___x_3849_; lean_object* v___x_3850_; lean_object* v___x_3851_; 
v_a_3845_ = lean_ctor_get(v_x_3796_, 0);
lean_inc(v_a_3845_);
lean_dec_ref_known(v_x_3796_, 1);
v___x_3846_ = ((lean_object*)(l_Lean_Level_PP_Result_format___closed__5));
v___x_3847_ = l___private_Lean_Level_0__Lean_Level_PP_Result_formatLst(v_a_3845_);
v___x_3848_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3848_, 0, v___x_3846_);
lean_ctor_set(v___x_3848_, 1, v___x_3847_);
v___x_3849_ = 0;
v___x_3850_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3850_, 0, v___x_3848_);
lean_ctor_set_uint8(v___x_3850_, sizeof(void*)*1, v___x_3849_);
v___x_3851_ = l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse(v___x_3850_, v_x_3797_);
return v___x_3851_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_PP_Result_formatLst(lean_object* v_x_3852_){
_start:
{
if (lean_obj_tag(v_x_3852_) == 0)
{
lean_object* v___x_3853_; 
v___x_3853_ = lean_box(0);
return v___x_3853_;
}
else
{
lean_object* v_head_3854_; lean_object* v_tail_3855_; lean_object* v___x_3857_; uint8_t v_isShared_3858_; uint8_t v_isSharedCheck_3867_; 
v_head_3854_ = lean_ctor_get(v_x_3852_, 0);
v_tail_3855_ = lean_ctor_get(v_x_3852_, 1);
v_isSharedCheck_3867_ = !lean_is_exclusive(v_x_3852_);
if (v_isSharedCheck_3867_ == 0)
{
v___x_3857_ = v_x_3852_;
v_isShared_3858_ = v_isSharedCheck_3867_;
goto v_resetjp_3856_;
}
else
{
lean_inc(v_tail_3855_);
lean_inc(v_head_3854_);
lean_dec(v_x_3852_);
v___x_3857_ = lean_box(0);
v_isShared_3858_ = v_isSharedCheck_3867_;
goto v_resetjp_3856_;
}
v_resetjp_3856_:
{
lean_object* v___x_3859_; uint8_t v___x_3860_; lean_object* v___x_3861_; lean_object* v___x_3863_; 
v___x_3859_ = lean_box(1);
v___x_3860_ = 0;
v___x_3861_ = l_Lean_Level_PP_Result_format(v_head_3854_, v___x_3860_);
if (v_isShared_3858_ == 0)
{
lean_ctor_set_tag(v___x_3857_, 5);
lean_ctor_set(v___x_3857_, 1, v___x_3861_);
lean_ctor_set(v___x_3857_, 0, v___x_3859_);
v___x_3863_ = v___x_3857_;
goto v_reusejp_3862_;
}
else
{
lean_object* v_reuseFailAlloc_3866_; 
v_reuseFailAlloc_3866_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3866_, 0, v___x_3859_);
lean_ctor_set(v_reuseFailAlloc_3866_, 1, v___x_3861_);
v___x_3863_ = v_reuseFailAlloc_3866_;
goto v_reusejp_3862_;
}
v_reusejp_3862_:
{
lean_object* v___x_3864_; lean_object* v___x_3865_; 
v___x_3864_ = l___private_Lean_Level_0__Lean_Level_PP_Result_formatLst(v_tail_3855_);
v___x_3865_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3865_, 0, v___x_3863_);
lean_ctor_set(v___x_3865_, 1, v___x_3864_);
return v___x_3865_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_format___boxed(lean_object* v_x_3868_, lean_object* v_x_3869_){
_start:
{
uint8_t v_x_270__boxed_3870_; lean_object* v_res_3871_; 
v_x_270__boxed_3870_ = lean_unbox(v_x_3869_);
v_res_3871_ = l_Lean_Level_PP_Result_format(v_x_3868_, v_x_270__boxed_3870_);
return v_res_3871_;
}
}
static lean_object* _init_l_Lean_Level_PP_Result_quote___closed__0(void){
_start:
{
uint8_t v___x_3872_; lean_object* v___x_3873_; lean_object* v___x_3874_; 
v___x_3872_ = 0;
v___x_3873_ = lean_box(0);
v___x_3874_ = l_Lean_SourceInfo_fromRef(v___x_3873_, v___x_3872_);
return v___x_3874_;
}
}
static lean_object* _init_l_Lean_Level_PP_Result_quote___closed__6(void){
_start:
{
lean_object* v___x_3884_; lean_object* v___x_3885_; lean_object* v___x_3886_; 
v___x_3884_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_PP_parenIfFalse___closed__0));
v___x_3885_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__0, &l_Lean_Level_PP_Result_quote___closed__0_once, _init_l_Lean_Level_PP_Result_quote___closed__0);
v___x_3886_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3886_, 0, v___x_3885_);
lean_ctor_set(v___x_3886_, 1, v___x_3884_);
return v___x_3886_;
}
}
static lean_object* _init_l_Lean_Level_PP_Result_quote___closed__7(void){
_start:
{
lean_object* v___x_3887_; lean_object* v___x_3888_; lean_object* v___x_3889_; 
v___x_3887_ = ((lean_object*)(l_Lean_instReprData___lam__0___closed__2));
v___x_3888_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__0, &l_Lean_Level_PP_Result_quote___closed__0_once, _init_l_Lean_Level_PP_Result_quote___closed__0);
v___x_3889_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3889_, 0, v___x_3888_);
lean_ctor_set(v___x_3889_, 1, v___x_3887_);
return v___x_3889_;
}
}
static lean_object* _init_l_Lean_Level_PP_Result_quote___closed__12(void){
_start:
{
lean_object* v___x_3902_; lean_object* v___x_3903_; lean_object* v___x_3904_; 
v___x_3902_ = ((lean_object*)(l_Lean_Level_PP_Result_format___closed__2));
v___x_3903_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__0, &l_Lean_Level_PP_Result_quote___closed__0_once, _init_l_Lean_Level_PP_Result_quote___closed__0);
v___x_3904_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3904_, 0, v___x_3903_);
lean_ctor_set(v___x_3904_, 1, v___x_3902_);
return v___x_3904_;
}
}
static lean_object* _init_l_Lean_Level_PP_Result_quote___closed__15(void){
_start:
{
lean_object* v___x_3908_; 
v___x_3908_ = l_Array_mkArray0___redArg();
return v___x_3908_;
}
}
static lean_object* _init_l_Lean_Level_PP_Result_quote___closed__17(void){
_start:
{
lean_object* v___x_3914_; lean_object* v___x_3915_; lean_object* v___x_3916_; 
v___x_3914_ = ((lean_object*)(l_Lean_Level_PP_Result_format___closed__4));
v___x_3915_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__0, &l_Lean_Level_PP_Result_quote___closed__0_once, _init_l_Lean_Level_PP_Result_quote___closed__0);
v___x_3916_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3916_, 0, v___x_3915_);
lean_ctor_set(v___x_3916_, 1, v___x_3914_);
return v___x_3916_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_quote(lean_object* v_r_3917_, lean_object* v_prec_3918_){
_start:
{
lean_object* v_s_3920_; 
switch(lean_obj_tag(v_r_3917_))
{
case 0:
{
lean_object* v_a_3928_; lean_object* v___x_3929_; 
v_a_3928_ = lean_ctor_get(v_r_3917_, 0);
lean_inc(v_a_3928_);
lean_dec_ref_known(v_r_3917_, 1);
v___x_3929_ = l_Lean_mkIdent(v_a_3928_);
return v___x_3929_;
}
case 1:
{
lean_object* v_a_3930_; lean_object* v___x_3931_; lean_object* v___x_3932_; lean_object* v___x_3933_; 
v_a_3930_ = lean_ctor_get(v_r_3917_, 0);
lean_inc(v_a_3930_);
lean_dec_ref_known(v_r_3917_, 1);
v___x_3931_ = l_Nat_reprFast(v_a_3930_);
lean_dec(v_a_3930_);
v___x_3932_ = lean_box(2);
v___x_3933_ = l_Lean_Syntax_mkNumLit(v___x_3931_, v___x_3932_);
return v___x_3933_;
}
case 2:
{
lean_object* v_a_3934_; lean_object* v_a_3935_; lean_object* v___x_3937_; uint8_t v_isShared_3938_; uint8_t v_isSharedCheck_3958_; 
v_a_3934_ = lean_ctor_get(v_r_3917_, 0);
v_a_3935_ = lean_ctor_get(v_r_3917_, 1);
v_isSharedCheck_3958_ = !lean_is_exclusive(v_r_3917_);
if (v_isSharedCheck_3958_ == 0)
{
v___x_3937_ = v_r_3917_;
v_isShared_3938_ = v_isSharedCheck_3958_;
goto v_resetjp_3936_;
}
else
{
lean_inc(v_a_3935_);
lean_inc(v_a_3934_);
lean_dec(v_r_3917_);
v___x_3937_ = lean_box(0);
v_isShared_3938_ = v_isSharedCheck_3958_;
goto v_resetjp_3936_;
}
v_resetjp_3936_:
{
lean_object* v_zero_3939_; uint8_t v_isZero_3940_; 
v_zero_3939_ = lean_unsigned_to_nat(0u);
v_isZero_3940_ = lean_nat_dec_eq(v_a_3935_, v_zero_3939_);
if (v_isZero_3940_ == 1)
{
lean_del_object(v___x_3937_);
lean_dec(v_a_3935_);
v_r_3917_ = v_a_3934_;
goto _start;
}
else
{
lean_object* v_one_3942_; lean_object* v_n_3943_; lean_object* v___x_3944_; lean_object* v___x_3945_; lean_object* v___x_3946_; lean_object* v___x_3947_; lean_object* v___x_3948_; lean_object* v___x_3949_; lean_object* v___x_3951_; 
v_one_3942_ = lean_unsigned_to_nat(1u);
v_n_3943_ = lean_nat_sub(v_a_3935_, v_one_3942_);
lean_dec(v_a_3935_);
v___x_3944_ = lean_box(0);
v___x_3945_ = l_Lean_SourceInfo_fromRef(v___x_3944_, v_isZero_3940_);
v___x_3946_ = ((lean_object*)(l_Lean_Level_PP_Result_quote___closed__9));
v___x_3947_ = lean_unsigned_to_nat(65u);
v___x_3948_ = l_Lean_Level_PP_Result_quote(v_a_3934_, v___x_3947_);
v___x_3949_ = ((lean_object*)(l_Lean_Level_PP_Result_quote___closed__10));
lean_inc(v___x_3945_);
if (v_isShared_3938_ == 0)
{
lean_ctor_set(v___x_3937_, 1, v___x_3949_);
lean_ctor_set(v___x_3937_, 0, v___x_3945_);
v___x_3951_ = v___x_3937_;
goto v_reusejp_3950_;
}
else
{
lean_object* v_reuseFailAlloc_3957_; 
v_reuseFailAlloc_3957_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3957_, 0, v___x_3945_);
lean_ctor_set(v_reuseFailAlloc_3957_, 1, v___x_3949_);
v___x_3951_ = v_reuseFailAlloc_3957_;
goto v_reusejp_3950_;
}
v_reusejp_3950_:
{
lean_object* v___x_3952_; lean_object* v___x_3953_; lean_object* v___x_3954_; lean_object* v___x_3955_; lean_object* v___x_3956_; 
v___x_3952_ = lean_nat_add(v_n_3943_, v_one_3942_);
lean_dec(v_n_3943_);
v___x_3953_ = l_Nat_reprFast(v___x_3952_);
lean_dec(v___x_3952_);
v___x_3954_ = lean_box(2);
v___x_3955_ = l_Lean_Syntax_mkNumLit(v___x_3953_, v___x_3954_);
v___x_3956_ = l_Lean_Syntax_node3(v___x_3945_, v___x_3946_, v___x_3948_, v___x_3951_, v___x_3955_);
v_s_3920_ = v___x_3956_;
goto v___jp_3919_;
}
}
}
}
case 3:
{
lean_object* v_a_3959_; lean_object* v___x_3960_; lean_object* v___x_3961_; lean_object* v___x_3962_; lean_object* v___x_3963_; lean_object* v___x_3964_; lean_object* v___x_3965_; size_t v_sz_3966_; size_t v___x_3967_; lean_object* v___x_3968_; lean_object* v___x_3969_; lean_object* v___x_3970_; lean_object* v___x_3971_; 
v_a_3959_ = lean_ctor_get(v_r_3917_, 0);
lean_inc(v_a_3959_);
lean_dec_ref_known(v_r_3917_, 1);
v___x_3960_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__0, &l_Lean_Level_PP_Result_quote___closed__0_once, _init_l_Lean_Level_PP_Result_quote___closed__0);
v___x_3961_ = ((lean_object*)(l_Lean_Level_PP_Result_quote___closed__11));
v___x_3962_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__12, &l_Lean_Level_PP_Result_quote___closed__12_once, _init_l_Lean_Level_PP_Result_quote___closed__12);
v___x_3963_ = ((lean_object*)(l_Lean_Level_PP_Result_quote___closed__14));
v___x_3964_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__15, &l_Lean_Level_PP_Result_quote___closed__15_once, _init_l_Lean_Level_PP_Result_quote___closed__15);
v___x_3965_ = lean_array_mk(v_a_3959_);
v_sz_3966_ = lean_array_size(v___x_3965_);
v___x_3967_ = ((size_t)0ULL);
v___x_3968_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Level_PP_Result_quote_spec__0(v_sz_3966_, v___x_3967_, v___x_3965_);
v___x_3969_ = l_Array_append___redArg(v___x_3964_, v___x_3968_);
lean_dec_ref(v___x_3968_);
v___x_3970_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3970_, 0, v___x_3960_);
lean_ctor_set(v___x_3970_, 1, v___x_3963_);
lean_ctor_set(v___x_3970_, 2, v___x_3969_);
v___x_3971_ = l_Lean_Syntax_node2(v___x_3960_, v___x_3961_, v___x_3962_, v___x_3970_);
v_s_3920_ = v___x_3971_;
goto v___jp_3919_;
}
default: 
{
lean_object* v_a_3972_; lean_object* v___x_3973_; lean_object* v___x_3974_; lean_object* v___x_3975_; lean_object* v___x_3976_; lean_object* v___x_3977_; lean_object* v___x_3978_; size_t v_sz_3979_; size_t v___x_3980_; lean_object* v___x_3981_; lean_object* v___x_3982_; lean_object* v___x_3983_; lean_object* v___x_3984_; 
v_a_3972_ = lean_ctor_get(v_r_3917_, 0);
lean_inc(v_a_3972_);
lean_dec_ref_known(v_r_3917_, 1);
v___x_3973_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__0, &l_Lean_Level_PP_Result_quote___closed__0_once, _init_l_Lean_Level_PP_Result_quote___closed__0);
v___x_3974_ = ((lean_object*)(l_Lean_Level_PP_Result_quote___closed__16));
v___x_3975_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__17, &l_Lean_Level_PP_Result_quote___closed__17_once, _init_l_Lean_Level_PP_Result_quote___closed__17);
v___x_3976_ = ((lean_object*)(l_Lean_Level_PP_Result_quote___closed__14));
v___x_3977_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__15, &l_Lean_Level_PP_Result_quote___closed__15_once, _init_l_Lean_Level_PP_Result_quote___closed__15);
v___x_3978_ = lean_array_mk(v_a_3972_);
v_sz_3979_ = lean_array_size(v___x_3978_);
v___x_3980_ = ((size_t)0ULL);
v___x_3981_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Level_PP_Result_quote_spec__0(v_sz_3979_, v___x_3980_, v___x_3978_);
v___x_3982_ = l_Array_append___redArg(v___x_3977_, v___x_3981_);
lean_dec_ref(v___x_3981_);
v___x_3983_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3983_, 0, v___x_3973_);
lean_ctor_set(v___x_3983_, 1, v___x_3976_);
lean_ctor_set(v___x_3983_, 2, v___x_3982_);
v___x_3984_ = l_Lean_Syntax_node2(v___x_3973_, v___x_3974_, v___x_3975_, v___x_3983_);
v_s_3920_ = v___x_3984_;
goto v___jp_3919_;
}
}
v___jp_3919_:
{
lean_object* v___x_3921_; uint8_t v___x_3922_; 
v___x_3921_ = lean_unsigned_to_nat(0u);
v___x_3922_ = lean_nat_dec_lt(v___x_3921_, v_prec_3918_);
if (v___x_3922_ == 0)
{
return v_s_3920_;
}
else
{
lean_object* v___x_3923_; lean_object* v___x_3924_; lean_object* v___x_3925_; lean_object* v___x_3926_; lean_object* v___x_3927_; 
v___x_3923_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__0, &l_Lean_Level_PP_Result_quote___closed__0_once, _init_l_Lean_Level_PP_Result_quote___closed__0);
v___x_3924_ = ((lean_object*)(l_Lean_Level_PP_Result_quote___closed__5));
v___x_3925_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__6, &l_Lean_Level_PP_Result_quote___closed__6_once, _init_l_Lean_Level_PP_Result_quote___closed__6);
v___x_3926_ = lean_obj_once(&l_Lean_Level_PP_Result_quote___closed__7, &l_Lean_Level_PP_Result_quote___closed__7_once, _init_l_Lean_Level_PP_Result_quote___closed__7);
v___x_3927_ = l_Lean_Syntax_node3(v___x_3923_, v___x_3924_, v___x_3925_, v_s_3920_, v___x_3926_);
return v___x_3927_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Level_PP_Result_quote_spec__0(size_t v_sz_3985_, size_t v_i_3986_, lean_object* v_bs_3987_){
_start:
{
uint8_t v___x_3988_; 
v___x_3988_ = lean_usize_dec_lt(v_i_3986_, v_sz_3985_);
if (v___x_3988_ == 0)
{
return v_bs_3987_;
}
else
{
lean_object* v_v_3989_; lean_object* v___x_3990_; lean_object* v_bs_x27_3991_; lean_object* v___x_3992_; lean_object* v___x_3993_; size_t v___x_3994_; size_t v___x_3995_; lean_object* v___x_3996_; 
v_v_3989_ = lean_array_uget(v_bs_3987_, v_i_3986_);
v___x_3990_ = lean_unsigned_to_nat(0u);
v_bs_x27_3991_ = lean_array_uset(v_bs_3987_, v_i_3986_, v___x_3990_);
v___x_3992_ = lean_unsigned_to_nat(1024u);
v___x_3993_ = l_Lean_Level_PP_Result_quote(v_v_3989_, v___x_3992_);
v___x_3994_ = ((size_t)1ULL);
v___x_3995_ = lean_usize_add(v_i_3986_, v___x_3994_);
v___x_3996_ = lean_array_uset(v_bs_x27_3991_, v_i_3986_, v___x_3993_);
v_i_3986_ = v___x_3995_;
v_bs_3987_ = v___x_3996_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Level_PP_Result_quote_spec__0___boxed(lean_object* v_sz_3998_, lean_object* v_i_3999_, lean_object* v_bs_4000_){
_start:
{
size_t v_sz_boxed_4001_; size_t v_i_boxed_4002_; lean_object* v_res_4003_; 
v_sz_boxed_4001_ = lean_unbox_usize(v_sz_3998_);
lean_dec(v_sz_3998_);
v_i_boxed_4002_ = lean_unbox_usize(v_i_3999_);
lean_dec(v_i_3999_);
v_res_4003_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Level_PP_Result_quote_spec__0(v_sz_boxed_4001_, v_i_boxed_4002_, v_bs_4000_);
return v_res_4003_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_PP_Result_quote___boxed(lean_object* v_r_4004_, lean_object* v_prec_4005_){
_start:
{
lean_object* v_res_4006_; 
v_res_4006_ = l_Lean_Level_PP_Result_quote(v_r_4004_, v_prec_4005_);
lean_dec(v_prec_4005_);
return v_res_4006_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_format(lean_object* v_u_4007_, uint8_t v_mvars_4008_, lean_object* v_lIndex_x3f_4009_){
_start:
{
lean_object* v___x_4010_; lean_object* v___x_4011_; uint8_t v___x_4012_; lean_object* v___x_4013_; 
v___x_4010_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4010_, 0, v_lIndex_x3f_4009_);
lean_ctor_set_uint8(v___x_4010_, sizeof(void*)*1, v_mvars_4008_);
v___x_4011_ = l_Lean_Level_PP_toResult(v_u_4007_, v___x_4010_);
lean_dec_ref_known(v___x_4010_, 1);
v___x_4012_ = 1;
v___x_4013_ = l_Lean_Level_PP_Result_format(v___x_4011_, v___x_4012_);
return v___x_4013_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_format___boxed(lean_object* v_u_4014_, lean_object* v_mvars_4015_, lean_object* v_lIndex_x3f_4016_){
_start:
{
uint8_t v_mvars_boxed_4017_; lean_object* v_res_4018_; 
v_mvars_boxed_4017_ = lean_unbox(v_mvars_4015_);
v_res_4018_ = l_Lean_Level_format(v_u_4014_, v_mvars_boxed_4017_, v_lIndex_x3f_4016_);
return v_res_4018_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_instToFormat___lam__0(lean_object* v_x_4019_){
_start:
{
lean_object* v___x_4020_; 
v___x_4020_ = lean_box(0);
return v___x_4020_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_instToFormat___lam__0___boxed(lean_object* v_x_4021_){
_start:
{
lean_object* v_res_4022_; 
v_res_4022_ = l_Lean_Level_instToFormat___lam__0(v_x_4021_);
lean_dec(v_x_4021_);
return v_res_4022_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_instToFormat___lam__1(lean_object* v___f_4023_, lean_object* v_u_4024_){
_start:
{
uint8_t v___x_4025_; lean_object* v___x_4026_; 
v___x_4025_ = 1;
v___x_4026_ = l_Lean_Level_format(v_u_4024_, v___x_4025_, v___f_4023_);
return v___x_4026_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_instToString___lam__1(lean_object* v___f_4031_, lean_object* v_u_4032_){
_start:
{
uint8_t v___x_4033_; lean_object* v___x_4034_; lean_object* v___x_4035_; lean_object* v___x_4036_; lean_object* v___x_4037_; 
v___x_4033_ = 1;
v___x_4034_ = l_Lean_Level_format(v_u_4032_, v___x_4033_, v___f_4031_);
v___x_4035_ = l_Std_Format_defWidth;
v___x_4036_ = lean_unsigned_to_nat(0u);
v___x_4037_ = l_Std_Format_pretty(v___x_4034_, v___x_4035_, v___x_4036_, v___x_4036_);
return v___x_4037_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_quote(lean_object* v_u_4041_, lean_object* v_prec_4042_, uint8_t v_mvars_4043_, lean_object* v_lIndex_x3f_4044_){
_start:
{
lean_object* v___x_4045_; lean_object* v___x_4046_; lean_object* v___x_4047_; 
v___x_4045_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4045_, 0, v_lIndex_x3f_4044_);
lean_ctor_set_uint8(v___x_4045_, sizeof(void*)*1, v_mvars_4043_);
v___x_4046_ = l_Lean_Level_PP_toResult(v_u_4041_, v___x_4045_);
lean_dec_ref_known(v___x_4045_, 1);
v___x_4047_ = l_Lean_Level_PP_Result_quote(v___x_4046_, v_prec_4042_);
return v___x_4047_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_quote___boxed(lean_object* v_u_4048_, lean_object* v_prec_4049_, lean_object* v_mvars_4050_, lean_object* v_lIndex_x3f_4051_){
_start:
{
uint8_t v_mvars_boxed_4052_; lean_object* v_res_4053_; 
v_mvars_boxed_4052_ = lean_unbox(v_mvars_4050_);
v_res_4053_ = l_Lean_Level_quote(v_u_4048_, v_prec_4049_, v_mvars_boxed_4052_, v_lIndex_x3f_4051_);
lean_dec(v_prec_4049_);
return v_res_4053_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_instQuoteMkStr1___lam__1(lean_object* v___f_4054_, lean_object* v_u_4055_){
_start:
{
lean_object* v___x_4056_; uint8_t v___x_4057_; lean_object* v___x_4058_; 
v___x_4056_ = lean_unsigned_to_nat(0u);
v___x_4057_ = 1;
v___x_4058_ = l_Lean_Level_quote(v_u_4055_, v___x_4056_, v___x_4057_, v___f_4054_);
return v___x_4058_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0(lean_object* v_u_4062_, lean_object* v_v_4063_){
_start:
{
uint8_t v___y_4065_; uint8_t v___x_4070_; 
v___x_4070_ = l_Lean_Level_isExplicit(v_v_4063_);
if (v___x_4070_ == 0)
{
v___y_4065_ = v___x_4070_;
goto v___jp_4064_;
}
else
{
lean_object* v___x_4071_; lean_object* v___x_4072_; uint8_t v___x_4073_; 
v___x_4071_ = l_Lean_Level_getOffset(v_v_4063_);
v___x_4072_ = l_Lean_Level_getOffset(v_u_4062_);
v___x_4073_ = lean_nat_dec_le(v___x_4071_, v___x_4072_);
lean_dec(v___x_4072_);
lean_dec(v___x_4071_);
if (v___x_4073_ == 0)
{
v___y_4065_ = v___x_4073_;
goto v___jp_4064_;
}
else
{
return v___x_4070_;
}
}
v___jp_4064_:
{
if (lean_obj_tag(v_u_4062_) == 2)
{
lean_object* v_a_4066_; lean_object* v_a_4067_; uint8_t v___x_4068_; 
v_a_4066_ = lean_ctor_get(v_u_4062_, 0);
v_a_4067_ = lean_ctor_get(v_u_4062_, 1);
v___x_4068_ = lean_level_eq(v_v_4063_, v_a_4066_);
if (v___x_4068_ == 0)
{
uint8_t v___x_4069_; 
v___x_4069_ = lean_level_eq(v_v_4063_, v_a_4067_);
return v___x_4069_;
}
else
{
return v___x_4068_;
}
}
else
{
return v___y_4065_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0___boxed(lean_object* v_u_4074_, lean_object* v_v_4075_){
_start:
{
uint8_t v_res_4076_; lean_object* v_r_4077_; 
v_res_4076_ = l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0(v_u_4074_, v_v_4075_);
lean_dec(v_v_4075_);
lean_dec(v_u_4074_);
v_r_4077_ = lean_box(v_res_4076_);
return v_r_4077_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_mkLevelMaxCore(lean_object* v_u_4078_, lean_object* v_v_4079_, lean_object* v_elseK_4080_){
_start:
{
uint8_t v___x_4081_; 
v___x_4081_ = lean_level_eq(v_u_4078_, v_v_4079_);
if (v___x_4081_ == 0)
{
uint8_t v___x_4082_; 
v___x_4082_ = l_Lean_Level_isZero(v_u_4078_);
if (v___x_4082_ == 0)
{
uint8_t v___x_4083_; 
v___x_4083_ = l_Lean_Level_isZero(v_v_4079_);
if (v___x_4083_ == 0)
{
uint8_t v___x_4084_; 
v___x_4084_ = l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0(v_u_4078_, v_v_4079_);
if (v___x_4084_ == 0)
{
uint8_t v___x_4085_; 
v___x_4085_ = l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0(v_v_4079_, v_u_4078_);
if (v___x_4085_ == 0)
{
lean_object* v___x_4086_; lean_object* v___x_4087_; uint8_t v___x_4088_; 
v___x_4086_ = l_Lean_Level_getLevelOffset(v_u_4078_);
v___x_4087_ = l_Lean_Level_getLevelOffset(v_v_4079_);
v___x_4088_ = lean_level_eq(v___x_4086_, v___x_4087_);
lean_dec(v___x_4087_);
lean_dec(v___x_4086_);
if (v___x_4088_ == 0)
{
lean_object* v___x_4089_; lean_object* v___x_4090_; 
v___x_4089_ = lean_box(0);
v___x_4090_ = lean_apply_1(v_elseK_4080_, v___x_4089_);
return v___x_4090_;
}
else
{
lean_object* v___x_4091_; lean_object* v___x_4092_; uint8_t v___x_4093_; 
lean_dec_ref(v_elseK_4080_);
v___x_4091_ = l_Lean_Level_getOffset(v_v_4079_);
v___x_4092_ = l_Lean_Level_getOffset(v_u_4078_);
v___x_4093_ = lean_nat_dec_le(v___x_4091_, v___x_4092_);
lean_dec(v___x_4092_);
lean_dec(v___x_4091_);
if (v___x_4093_ == 0)
{
lean_inc(v_v_4079_);
return v_v_4079_;
}
else
{
lean_inc(v_u_4078_);
return v_u_4078_;
}
}
}
else
{
lean_dec_ref(v_elseK_4080_);
lean_inc(v_v_4079_);
return v_v_4079_;
}
}
else
{
lean_dec_ref(v_elseK_4080_);
lean_inc(v_u_4078_);
return v_u_4078_;
}
}
else
{
lean_dec_ref(v_elseK_4080_);
lean_inc(v_u_4078_);
return v_u_4078_;
}
}
else
{
lean_dec_ref(v_elseK_4080_);
lean_inc(v_v_4079_);
return v_v_4079_;
}
}
else
{
lean_dec_ref(v_elseK_4080_);
lean_inc(v_u_4078_);
return v_u_4078_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_mkLevelMaxCore___boxed(lean_object* v_u_4094_, lean_object* v_v_4095_, lean_object* v_elseK_4096_){
_start:
{
lean_object* v_res_4097_; 
v_res_4097_ = l___private_Lean_Level_0__Lean_mkLevelMaxCore(v_u_4094_, v_v_4095_, v_elseK_4096_);
lean_dec(v_v_4095_);
lean_dec(v_u_4094_);
return v_res_4097_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLevelMax_x27(lean_object* v_u_4098_, lean_object* v_v_4099_){
_start:
{
uint8_t v___x_4100_; 
v___x_4100_ = lean_level_eq(v_u_4098_, v_v_4099_);
if (v___x_4100_ == 0)
{
uint8_t v___x_4101_; 
v___x_4101_ = l_Lean_Level_isZero(v_u_4098_);
if (v___x_4101_ == 0)
{
uint8_t v___x_4102_; 
v___x_4102_ = l_Lean_Level_isZero(v_v_4099_);
if (v___x_4102_ == 0)
{
uint8_t v___x_4103_; 
v___x_4103_ = l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0(v_u_4098_, v_v_4099_);
if (v___x_4103_ == 0)
{
uint8_t v___x_4104_; 
v___x_4104_ = l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0(v_v_4099_, v_u_4098_);
if (v___x_4104_ == 0)
{
lean_object* v___x_4105_; lean_object* v___x_4106_; uint8_t v___x_4107_; 
v___x_4105_ = l_Lean_Level_getLevelOffset(v_u_4098_);
v___x_4106_ = l_Lean_Level_getLevelOffset(v_v_4099_);
v___x_4107_ = lean_level_eq(v___x_4105_, v___x_4106_);
lean_dec(v___x_4106_);
lean_dec(v___x_4105_);
if (v___x_4107_ == 0)
{
lean_object* v___x_4108_; 
v___x_4108_ = l_Lean_Level_max___override(v_u_4098_, v_v_4099_);
return v___x_4108_;
}
else
{
lean_object* v___x_4109_; lean_object* v___x_4110_; uint8_t v___x_4111_; 
v___x_4109_ = l_Lean_Level_getOffset(v_v_4099_);
v___x_4110_ = l_Lean_Level_getOffset(v_u_4098_);
v___x_4111_ = lean_nat_dec_le(v___x_4109_, v___x_4110_);
lean_dec(v___x_4110_);
lean_dec(v___x_4109_);
if (v___x_4111_ == 0)
{
lean_dec(v_u_4098_);
return v_v_4099_;
}
else
{
lean_dec(v_v_4099_);
return v_u_4098_;
}
}
}
else
{
lean_dec(v_u_4098_);
return v_v_4099_;
}
}
else
{
lean_dec(v_v_4099_);
return v_u_4098_;
}
}
else
{
lean_dec(v_v_4099_);
return v_u_4098_;
}
}
else
{
lean_dec(v_u_4098_);
return v_v_4099_;
}
}
else
{
lean_dec(v_v_4099_);
return v_u_4098_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_simpLevelMax_x27(lean_object* v_u_4112_, lean_object* v_v_4113_, lean_object* v_d_4114_){
_start:
{
uint8_t v___x_4115_; 
v___x_4115_ = lean_level_eq(v_u_4112_, v_v_4113_);
if (v___x_4115_ == 0)
{
uint8_t v___x_4116_; 
v___x_4116_ = l_Lean_Level_isZero(v_u_4112_);
if (v___x_4116_ == 0)
{
uint8_t v___x_4117_; 
v___x_4117_ = l_Lean_Level_isZero(v_v_4113_);
if (v___x_4117_ == 0)
{
uint8_t v___x_4118_; 
v___x_4118_ = l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0(v_u_4112_, v_v_4113_);
if (v___x_4118_ == 0)
{
uint8_t v___x_4119_; 
v___x_4119_ = l___private_Lean_Level_0__Lean_mkLevelMaxCore___lam__0(v_v_4113_, v_u_4112_);
if (v___x_4119_ == 0)
{
lean_object* v___x_4120_; lean_object* v___x_4121_; uint8_t v___x_4122_; 
v___x_4120_ = l_Lean_Level_getLevelOffset(v_u_4112_);
v___x_4121_ = l_Lean_Level_getLevelOffset(v_v_4113_);
v___x_4122_ = lean_level_eq(v___x_4120_, v___x_4121_);
lean_dec(v___x_4121_);
lean_dec(v___x_4120_);
if (v___x_4122_ == 0)
{
lean_inc(v_d_4114_);
return v_d_4114_;
}
else
{
lean_object* v___x_4123_; lean_object* v___x_4124_; uint8_t v___x_4125_; 
v___x_4123_ = l_Lean_Level_getOffset(v_v_4113_);
v___x_4124_ = l_Lean_Level_getOffset(v_u_4112_);
v___x_4125_ = lean_nat_dec_le(v___x_4123_, v___x_4124_);
lean_dec(v___x_4124_);
lean_dec(v___x_4123_);
if (v___x_4125_ == 0)
{
lean_inc(v_v_4113_);
return v_v_4113_;
}
else
{
lean_inc(v_u_4112_);
return v_u_4112_;
}
}
}
else
{
lean_inc(v_v_4113_);
return v_v_4113_;
}
}
else
{
lean_inc(v_u_4112_);
return v_u_4112_;
}
}
else
{
lean_inc(v_u_4112_);
return v_u_4112_;
}
}
else
{
lean_inc(v_v_4113_);
return v_v_4113_;
}
}
else
{
lean_inc(v_u_4112_);
return v_u_4112_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_simpLevelMax_x27___boxed(lean_object* v_u_4126_, lean_object* v_v_4127_, lean_object* v_d_4128_){
_start:
{
lean_object* v_res_4129_; 
v_res_4129_ = l_Lean_simpLevelMax_x27(v_u_4126_, v_v_4127_, v_d_4128_);
lean_dec(v_d_4128_);
lean_dec(v_v_4127_);
lean_dec(v_u_4126_);
return v_res_4129_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_mkLevelIMaxCore(lean_object* v_u_4130_, lean_object* v_v_4131_, lean_object* v_elseK_4132_){
_start:
{
uint8_t v___x_4133_; 
v___x_4133_ = l_Lean_Level_isNeverZero(v_v_4131_);
if (v___x_4133_ == 0)
{
uint8_t v___x_4134_; 
v___x_4134_ = l_Lean_Level_isZero(v_v_4131_);
if (v___x_4134_ == 0)
{
uint8_t v___x_4135_; 
v___x_4135_ = l_Lean_Level_isZero(v_u_4130_);
if (v___x_4135_ == 0)
{
uint8_t v___x_4136_; 
v___x_4136_ = lean_level_eq(v_u_4130_, v_v_4131_);
lean_dec(v_v_4131_);
if (v___x_4136_ == 0)
{
lean_object* v___x_4137_; lean_object* v___x_4138_; 
lean_dec(v_u_4130_);
v___x_4137_ = lean_box(0);
v___x_4138_ = lean_apply_1(v_elseK_4132_, v___x_4137_);
return v___x_4138_;
}
else
{
lean_dec_ref(v_elseK_4132_);
return v_u_4130_;
}
}
else
{
lean_dec_ref(v_elseK_4132_);
lean_dec(v_u_4130_);
return v_v_4131_;
}
}
else
{
lean_dec_ref(v_elseK_4132_);
lean_dec(v_u_4130_);
return v_v_4131_;
}
}
else
{
lean_object* v___x_4139_; 
lean_dec_ref(v_elseK_4132_);
v___x_4139_ = l_Lean_mkLevelMax_x27(v_u_4130_, v_v_4131_);
return v___x_4139_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkLevelIMax_x27(lean_object* v_u_4140_, lean_object* v_v_4141_){
_start:
{
uint8_t v___x_4142_; 
v___x_4142_ = l_Lean_Level_isNeverZero(v_v_4141_);
if (v___x_4142_ == 0)
{
uint8_t v___x_4143_; 
v___x_4143_ = l_Lean_Level_isZero(v_v_4141_);
if (v___x_4143_ == 0)
{
uint8_t v___x_4144_; 
v___x_4144_ = l_Lean_Level_isZero(v_u_4140_);
if (v___x_4144_ == 0)
{
uint8_t v___x_4145_; 
v___x_4145_ = lean_level_eq(v_u_4140_, v_v_4141_);
if (v___x_4145_ == 0)
{
lean_object* v___x_4146_; 
v___x_4146_ = l_Lean_Level_imax___override(v_u_4140_, v_v_4141_);
return v___x_4146_;
}
else
{
lean_dec(v_v_4141_);
return v_u_4140_;
}
}
else
{
lean_dec(v_u_4140_);
return v_v_4141_;
}
}
else
{
lean_dec(v_u_4140_);
return v_v_4141_;
}
}
else
{
lean_object* v___x_4147_; 
v___x_4147_ = l_Lean_mkLevelMax_x27(v_u_4140_, v_v_4141_);
return v___x_4147_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_simpLevelIMax_x27(lean_object* v_u_4148_, lean_object* v_v_4149_, lean_object* v_d_4150_){
_start:
{
uint8_t v___x_4151_; 
v___x_4151_ = l_Lean_Level_isNeverZero(v_v_4149_);
if (v___x_4151_ == 0)
{
uint8_t v___x_4152_; 
v___x_4152_ = l_Lean_Level_isZero(v_v_4149_);
if (v___x_4152_ == 0)
{
uint8_t v___x_4153_; 
v___x_4153_ = l_Lean_Level_isZero(v_u_4148_);
if (v___x_4153_ == 0)
{
uint8_t v___x_4154_; 
v___x_4154_ = lean_level_eq(v_u_4148_, v_v_4149_);
lean_dec(v_v_4149_);
if (v___x_4154_ == 0)
{
lean_dec(v_u_4148_);
lean_inc(v_d_4150_);
return v_d_4150_;
}
else
{
return v_u_4148_;
}
}
else
{
lean_dec(v_u_4148_);
return v_v_4149_;
}
}
else
{
lean_dec(v_u_4148_);
return v_v_4149_;
}
}
else
{
lean_object* v___x_4155_; 
v___x_4155_ = l_Lean_mkLevelMax_x27(v_u_4148_, v_v_4149_);
return v___x_4155_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_simpLevelIMax_x27___boxed(lean_object* v_u_4156_, lean_object* v_v_4157_, lean_object* v_d_4158_){
_start:
{
lean_object* v_res_4159_; 
v_res_4159_ = l_Lean_simpLevelIMax_x27(v_u_4156_, v_v_4157_, v_d_4158_);
lean_dec(v_d_4158_);
return v_res_4159_;
}
}
static lean_object* _init_l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl___closed__2(void){
_start:
{
lean_object* v___x_4162_; lean_object* v___x_4163_; lean_object* v___x_4164_; lean_object* v___x_4165_; lean_object* v___x_4166_; lean_object* v___x_4167_; 
v___x_4162_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl___closed__1));
v___x_4163_ = lean_unsigned_to_nat(14u);
v___x_4164_ = lean_unsigned_to_nat(737u);
v___x_4165_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl___closed__0));
v___x_4166_ = ((lean_object*)(l_Lean_Level_mvarId_x21___closed__0));
v___x_4167_ = l_mkPanicMessageWithDecl(v___x_4166_, v___x_4165_, v___x_4164_, v___x_4163_, v___x_4162_);
return v___x_4167_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl(lean_object* v_lvl_4168_, lean_object* v_newLvl_4169_){
_start:
{
if (lean_obj_tag(v_lvl_4168_) == 1)
{
lean_object* v_a_4170_; size_t v___x_4171_; size_t v___x_4172_; uint8_t v___x_4173_; 
v_a_4170_ = lean_ctor_get(v_lvl_4168_, 0);
v___x_4171_ = lean_ptr_addr(v_a_4170_);
v___x_4172_ = lean_ptr_addr(v_newLvl_4169_);
v___x_4173_ = lean_usize_dec_eq(v___x_4171_, v___x_4172_);
if (v___x_4173_ == 0)
{
lean_object* v___x_4174_; 
v___x_4174_ = l_Lean_Level_succ___override(v_newLvl_4169_);
return v___x_4174_;
}
else
{
lean_dec(v_newLvl_4169_);
lean_inc_ref(v_lvl_4168_);
return v_lvl_4168_;
}
}
else
{
lean_object* v___x_4175_; lean_object* v___x_4176_; lean_object* v___x_4177_; 
lean_dec(v_newLvl_4169_);
v___x_4175_ = lean_box(0);
v___x_4176_ = lean_obj_once(&l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl___closed__2, &l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl___closed__2_once, _init_l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl___closed__2);
v___x_4177_ = l_panic___redArg(v___x_4175_, v___x_4176_);
return v___x_4177_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl___boxed(lean_object* v_lvl_4178_, lean_object* v_newLvl_4179_){
_start:
{
lean_object* v_res_4180_; 
v_res_4180_ = l___private_Lean_Level_0__Lean_Level_updateSucc_x21Impl(v_lvl_4178_, v_newLvl_4179_);
lean_dec(v_lvl_4178_);
return v_res_4180_;
}
}
static lean_object* _init_l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl___closed__2(void){
_start:
{
lean_object* v___x_4183_; lean_object* v___x_4184_; lean_object* v___x_4185_; lean_object* v___x_4186_; lean_object* v___x_4187_; lean_object* v___x_4188_; 
v___x_4183_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl___closed__1));
v___x_4184_ = lean_unsigned_to_nat(19u);
v___x_4185_ = lean_unsigned_to_nat(748u);
v___x_4186_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl___closed__0));
v___x_4187_ = ((lean_object*)(l_Lean_Level_mvarId_x21___closed__0));
v___x_4188_ = l_mkPanicMessageWithDecl(v___x_4187_, v___x_4186_, v___x_4185_, v___x_4184_, v___x_4183_);
return v___x_4188_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl(lean_object* v_lvl_4189_, lean_object* v_newLhs_4190_, lean_object* v_newRhs_4191_){
_start:
{
if (lean_obj_tag(v_lvl_4189_) == 2)
{
lean_object* v_a_4192_; lean_object* v_a_4193_; size_t v___x_4194_; size_t v___x_4195_; uint8_t v___x_4196_; 
v_a_4192_ = lean_ctor_get(v_lvl_4189_, 0);
v_a_4193_ = lean_ctor_get(v_lvl_4189_, 1);
v___x_4194_ = lean_ptr_addr(v_a_4192_);
v___x_4195_ = lean_ptr_addr(v_newLhs_4190_);
v___x_4196_ = lean_usize_dec_eq(v___x_4194_, v___x_4195_);
if (v___x_4196_ == 0)
{
lean_object* v___x_4197_; 
v___x_4197_ = l_Lean_mkLevelMax_x27(v_newLhs_4190_, v_newRhs_4191_);
return v___x_4197_;
}
else
{
size_t v___x_4198_; size_t v___x_4199_; uint8_t v___x_4200_; 
v___x_4198_ = lean_ptr_addr(v_a_4193_);
v___x_4199_ = lean_ptr_addr(v_newRhs_4191_);
v___x_4200_ = lean_usize_dec_eq(v___x_4198_, v___x_4199_);
if (v___x_4200_ == 0)
{
lean_object* v___x_4201_; 
v___x_4201_ = l_Lean_mkLevelMax_x27(v_newLhs_4190_, v_newRhs_4191_);
return v___x_4201_;
}
else
{
lean_object* v___x_4202_; 
v___x_4202_ = l_Lean_simpLevelMax_x27(v_newLhs_4190_, v_newRhs_4191_, v_lvl_4189_);
lean_dec(v_newRhs_4191_);
lean_dec(v_newLhs_4190_);
return v___x_4202_;
}
}
}
else
{
lean_object* v___x_4203_; lean_object* v___x_4204_; lean_object* v___x_4205_; 
lean_dec(v_newRhs_4191_);
lean_dec(v_newLhs_4190_);
v___x_4203_ = lean_box(0);
v___x_4204_ = lean_obj_once(&l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl___closed__2, &l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl___closed__2_once, _init_l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl___closed__2);
v___x_4205_ = l_panic___redArg(v___x_4203_, v___x_4204_);
return v___x_4205_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl___boxed(lean_object* v_lvl_4206_, lean_object* v_newLhs_4207_, lean_object* v_newRhs_4208_){
_start:
{
lean_object* v_res_4209_; 
v_res_4209_ = l___private_Lean_Level_0__Lean_Level_updateMax_x21Impl(v_lvl_4206_, v_newLhs_4207_, v_newRhs_4208_);
lean_dec(v_lvl_4206_);
return v_res_4209_;
}
}
static lean_object* _init_l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl___closed__2(void){
_start:
{
lean_object* v___x_4212_; lean_object* v___x_4213_; lean_object* v___x_4214_; lean_object* v___x_4215_; lean_object* v___x_4216_; lean_object* v___x_4217_; 
v___x_4212_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl___closed__1));
v___x_4213_ = lean_unsigned_to_nat(20u);
v___x_4214_ = lean_unsigned_to_nat(759u);
v___x_4215_ = ((lean_object*)(l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl___closed__0));
v___x_4216_ = ((lean_object*)(l_Lean_Level_mvarId_x21___closed__0));
v___x_4217_ = l_mkPanicMessageWithDecl(v___x_4216_, v___x_4215_, v___x_4214_, v___x_4213_, v___x_4212_);
return v___x_4217_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl(lean_object* v_lvl_4218_, lean_object* v_newLhs_4219_, lean_object* v_newRhs_4220_){
_start:
{
if (lean_obj_tag(v_lvl_4218_) == 3)
{
lean_object* v_a_4221_; lean_object* v_a_4222_; size_t v___x_4223_; size_t v___x_4224_; uint8_t v___x_4225_; 
v_a_4221_ = lean_ctor_get(v_lvl_4218_, 0);
v_a_4222_ = lean_ctor_get(v_lvl_4218_, 1);
v___x_4223_ = lean_ptr_addr(v_a_4221_);
v___x_4224_ = lean_ptr_addr(v_newLhs_4219_);
v___x_4225_ = lean_usize_dec_eq(v___x_4223_, v___x_4224_);
if (v___x_4225_ == 0)
{
lean_object* v___x_4226_; 
v___x_4226_ = l_Lean_mkLevelIMax_x27(v_newLhs_4219_, v_newRhs_4220_);
return v___x_4226_;
}
else
{
size_t v___x_4227_; size_t v___x_4228_; uint8_t v___x_4229_; 
v___x_4227_ = lean_ptr_addr(v_a_4222_);
v___x_4228_ = lean_ptr_addr(v_newRhs_4220_);
v___x_4229_ = lean_usize_dec_eq(v___x_4227_, v___x_4228_);
if (v___x_4229_ == 0)
{
lean_object* v___x_4230_; 
v___x_4230_ = l_Lean_mkLevelIMax_x27(v_newLhs_4219_, v_newRhs_4220_);
return v___x_4230_;
}
else
{
lean_object* v___x_4231_; 
v___x_4231_ = l_Lean_simpLevelIMax_x27(v_newLhs_4219_, v_newRhs_4220_, v_lvl_4218_);
return v___x_4231_;
}
}
}
else
{
lean_object* v___x_4232_; lean_object* v___x_4233_; lean_object* v___x_4234_; 
lean_dec(v_newRhs_4220_);
lean_dec(v_newLhs_4219_);
v___x_4232_ = lean_box(0);
v___x_4233_ = lean_obj_once(&l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl___closed__2, &l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl___closed__2_once, _init_l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl___closed__2);
v___x_4234_ = l_panic___redArg(v___x_4232_, v___x_4233_);
return v___x_4234_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl___boxed(lean_object* v_lvl_4235_, lean_object* v_newLhs_4236_, lean_object* v_newRhs_4237_){
_start:
{
lean_object* v_res_4238_; 
v_res_4238_ = l___private_Lean_Level_0__Lean_Level_updateIMax_x21Impl(v_lvl_4235_, v_newLhs_4236_, v_newRhs_4237_);
lean_dec(v_lvl_4235_);
return v_res_4238_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_mkNaryMax(lean_object* v_x_4239_){
_start:
{
if (lean_obj_tag(v_x_4239_) == 0)
{
lean_object* v___x_4240_; 
v___x_4240_ = lean_box(0);
return v___x_4240_;
}
else
{
lean_object* v_tail_4241_; 
v_tail_4241_ = lean_ctor_get(v_x_4239_, 1);
if (lean_obj_tag(v_tail_4241_) == 0)
{
lean_object* v_head_4242_; 
v_head_4242_ = lean_ctor_get(v_x_4239_, 0);
lean_inc(v_head_4242_);
lean_dec_ref_known(v_x_4239_, 2);
return v_head_4242_;
}
else
{
lean_object* v_head_4243_; lean_object* v___x_4244_; lean_object* v___x_4245_; 
lean_inc_ref(v_tail_4241_);
v_head_4243_ = lean_ctor_get(v_x_4239_, 0);
lean_inc(v_head_4243_);
lean_dec_ref_known(v_x_4239_, 2);
v___x_4244_ = l_Lean_Level_mkNaryMax(v_tail_4241_);
v___x_4245_ = l_Lean_mkLevelMax_x27(v_head_4243_, v___x_4244_);
return v___x_4245_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_substParams_go(lean_object* v_s_4246_, lean_object* v_u_4247_){
_start:
{
switch(lean_obj_tag(v_u_4247_))
{
case 1:
{
lean_object* v_a_4248_; uint8_t v___x_4249_; 
v_a_4248_ = lean_ctor_get(v_u_4247_, 0);
v___x_4249_ = l_Lean_Level_hasParam(v_u_4247_);
if (v___x_4249_ == 0)
{
lean_dec_ref(v_s_4246_);
return v_u_4247_;
}
else
{
lean_object* v___x_4250_; size_t v___x_4251_; size_t v___x_4252_; uint8_t v___x_4253_; 
lean_inc(v_a_4248_);
v___x_4250_ = l___private_Lean_Level_0__Lean_Level_substParams_go(v_s_4246_, v_a_4248_);
v___x_4251_ = lean_ptr_addr(v_a_4248_);
v___x_4252_ = lean_ptr_addr(v___x_4250_);
v___x_4253_ = lean_usize_dec_eq(v___x_4251_, v___x_4252_);
if (v___x_4253_ == 0)
{
lean_object* v___x_4254_; 
lean_dec_ref_known(v_u_4247_, 1);
v___x_4254_ = l_Lean_Level_succ___override(v___x_4250_);
return v___x_4254_;
}
else
{
lean_dec(v___x_4250_);
return v_u_4247_;
}
}
}
case 2:
{
lean_object* v_a_4255_; lean_object* v_a_4256_; uint8_t v___x_4257_; 
v_a_4255_ = lean_ctor_get(v_u_4247_, 0);
v_a_4256_ = lean_ctor_get(v_u_4247_, 1);
v___x_4257_ = l_Lean_Level_hasParam(v_u_4247_);
if (v___x_4257_ == 0)
{
lean_dec_ref(v_s_4246_);
return v_u_4247_;
}
else
{
lean_object* v___x_4258_; lean_object* v___x_4259_; size_t v___x_4260_; size_t v___x_4261_; uint8_t v___x_4262_; 
lean_inc(v_a_4255_);
lean_inc_ref(v_s_4246_);
v___x_4258_ = l___private_Lean_Level_0__Lean_Level_substParams_go(v_s_4246_, v_a_4255_);
lean_inc(v_a_4256_);
v___x_4259_ = l___private_Lean_Level_0__Lean_Level_substParams_go(v_s_4246_, v_a_4256_);
v___x_4260_ = lean_ptr_addr(v_a_4255_);
v___x_4261_ = lean_ptr_addr(v___x_4258_);
v___x_4262_ = lean_usize_dec_eq(v___x_4260_, v___x_4261_);
if (v___x_4262_ == 0)
{
lean_object* v___x_4263_; 
lean_dec_ref_known(v_u_4247_, 2);
v___x_4263_ = l_Lean_mkLevelMax_x27(v___x_4258_, v___x_4259_);
return v___x_4263_;
}
else
{
size_t v___x_4264_; size_t v___x_4265_; uint8_t v___x_4266_; 
v___x_4264_ = lean_ptr_addr(v_a_4256_);
v___x_4265_ = lean_ptr_addr(v___x_4259_);
v___x_4266_ = lean_usize_dec_eq(v___x_4264_, v___x_4265_);
if (v___x_4266_ == 0)
{
lean_object* v___x_4267_; 
lean_dec_ref_known(v_u_4247_, 2);
v___x_4267_ = l_Lean_mkLevelMax_x27(v___x_4258_, v___x_4259_);
return v___x_4267_;
}
else
{
lean_object* v___x_4268_; 
v___x_4268_ = l_Lean_simpLevelMax_x27(v___x_4258_, v___x_4259_, v_u_4247_);
lean_dec_ref_known(v_u_4247_, 2);
lean_dec(v___x_4259_);
lean_dec(v___x_4258_);
return v___x_4268_;
}
}
}
}
case 3:
{
lean_object* v_a_4269_; lean_object* v_a_4270_; uint8_t v___x_4271_; 
v_a_4269_ = lean_ctor_get(v_u_4247_, 0);
v_a_4270_ = lean_ctor_get(v_u_4247_, 1);
v___x_4271_ = l_Lean_Level_hasParam(v_u_4247_);
if (v___x_4271_ == 0)
{
lean_dec_ref(v_s_4246_);
return v_u_4247_;
}
else
{
lean_object* v___x_4272_; lean_object* v___x_4273_; size_t v___x_4274_; size_t v___x_4275_; uint8_t v___x_4276_; 
lean_inc(v_a_4269_);
lean_inc_ref(v_s_4246_);
v___x_4272_ = l___private_Lean_Level_0__Lean_Level_substParams_go(v_s_4246_, v_a_4269_);
lean_inc(v_a_4270_);
v___x_4273_ = l___private_Lean_Level_0__Lean_Level_substParams_go(v_s_4246_, v_a_4270_);
v___x_4274_ = lean_ptr_addr(v_a_4269_);
v___x_4275_ = lean_ptr_addr(v___x_4272_);
v___x_4276_ = lean_usize_dec_eq(v___x_4274_, v___x_4275_);
if (v___x_4276_ == 0)
{
lean_object* v___x_4277_; 
lean_dec_ref_known(v_u_4247_, 2);
v___x_4277_ = l_Lean_mkLevelIMax_x27(v___x_4272_, v___x_4273_);
return v___x_4277_;
}
else
{
size_t v___x_4278_; size_t v___x_4279_; uint8_t v___x_4280_; 
v___x_4278_ = lean_ptr_addr(v_a_4270_);
v___x_4279_ = lean_ptr_addr(v___x_4273_);
v___x_4280_ = lean_usize_dec_eq(v___x_4278_, v___x_4279_);
if (v___x_4280_ == 0)
{
lean_object* v___x_4281_; 
lean_dec_ref_known(v_u_4247_, 2);
v___x_4281_ = l_Lean_mkLevelIMax_x27(v___x_4272_, v___x_4273_);
return v___x_4281_;
}
else
{
lean_object* v___x_4282_; 
v___x_4282_ = l_Lean_simpLevelIMax_x27(v___x_4272_, v___x_4273_, v_u_4247_);
lean_dec_ref_known(v_u_4247_, 2);
return v___x_4282_;
}
}
}
}
case 4:
{
lean_object* v_a_4283_; lean_object* v___x_4284_; 
v_a_4283_ = lean_ctor_get(v_u_4247_, 0);
lean_inc(v_a_4283_);
v___x_4284_ = lean_apply_1(v_s_4246_, v_a_4283_);
if (lean_obj_tag(v___x_4284_) == 0)
{
return v_u_4247_;
}
else
{
lean_object* v_val_4285_; 
lean_dec_ref_known(v_u_4247_, 1);
v_val_4285_ = lean_ctor_get(v___x_4284_, 0);
lean_inc(v_val_4285_);
lean_dec_ref_known(v___x_4284_, 1);
return v_val_4285_;
}
}
default: 
{
lean_dec_ref(v_s_4246_);
return v_u_4247_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_substParams(lean_object* v_u_4286_, lean_object* v_s_4287_){
_start:
{
lean_object* v___x_4288_; 
v___x_4288_ = l___private_Lean_Level_0__Lean_Level_substParams_go(v_s_4287_, v_u_4286_);
return v___x_4288_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_getParamSubst(lean_object* v_x_4289_, lean_object* v_x_4290_, lean_object* v_x_4291_){
_start:
{
if (lean_obj_tag(v_x_4289_) == 0)
{
lean_object* v___x_4292_; 
v___x_4292_ = lean_box(0);
return v___x_4292_;
}
else
{
if (lean_obj_tag(v_x_4290_) == 0)
{
lean_object* v___x_4293_; 
v___x_4293_ = lean_box(0);
return v___x_4293_;
}
else
{
lean_object* v_head_4294_; lean_object* v_tail_4295_; lean_object* v_head_4296_; lean_object* v_tail_4297_; uint8_t v___x_4298_; 
v_head_4294_ = lean_ctor_get(v_x_4289_, 0);
v_tail_4295_ = lean_ctor_get(v_x_4289_, 1);
v_head_4296_ = lean_ctor_get(v_x_4290_, 0);
v_tail_4297_ = lean_ctor_get(v_x_4290_, 1);
v___x_4298_ = lean_name_eq(v_head_4294_, v_x_4291_);
if (v___x_4298_ == 0)
{
v_x_4289_ = v_tail_4295_;
v_x_4290_ = v_tail_4297_;
goto _start;
}
else
{
lean_object* v___x_4300_; 
lean_inc(v_head_4296_);
v___x_4300_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4300_, 0, v_head_4296_);
return v___x_4300_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_getParamSubst___boxed(lean_object* v_x_4301_, lean_object* v_x_4302_, lean_object* v_x_4303_){
_start:
{
lean_object* v_res_4304_; 
v_res_4304_ = l_Lean_Level_getParamSubst(v_x_4301_, v_x_4302_, v_x_4303_);
lean_dec(v_x_4303_);
lean_dec(v_x_4302_);
lean_dec(v_x_4301_);
return v_res_4304_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_instantiateParams(lean_object* v_u_4305_, lean_object* v_paramNames_4306_, lean_object* v_vs_4307_){
_start:
{
lean_object* v___x_4308_; lean_object* v___x_4309_; 
v___x_4308_ = lean_alloc_closure((void*)(l_Lean_Level_getParamSubst___boxed), 3, 2);
lean_closure_set(v___x_4308_, 0, v_paramNames_4306_);
lean_closure_set(v___x_4308_, 1, v_vs_4307_);
v___x_4309_ = l___private_Lean_Level_0__Lean_Level_substParams_go(v___x_4308_, v_u_4305_);
return v___x_4309_;
}
}
LEAN_EXPORT lean_object* lean_level_instantiate_params(lean_object* v_u_4310_, lean_object* v_paramNames_4311_, lean_object* v_vs_4312_){
_start:
{
lean_object* v___x_4313_; 
v___x_4313_ = l_Lean_Level_instantiateParams(v_u_4310_, v_paramNames_4311_, v_vs_4312_);
return v___x_4313_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Level_0__Lean_Level_geq_go(lean_object* v_u_4314_, lean_object* v_v_4315_){
_start:
{
lean_object* v_u_u2081_4330_; lean_object* v_u_u2082_4331_; lean_object* v_v_4332_; uint8_t v___x_4335_; 
v___x_4335_ = lean_level_eq(v_u_4314_, v_v_4315_);
if (v___x_4335_ == 0)
{
switch(lean_obj_tag(v_v_4315_))
{
case 0:
{
uint8_t v___x_4336_; 
v___x_4336_ = 1;
return v___x_4336_;
}
case 1:
{
switch(lean_obj_tag(v_u_4314_))
{
case 1:
{
lean_object* v_a_4337_; lean_object* v_a_4338_; 
v_a_4337_ = lean_ctor_get(v_v_4315_, 0);
v_a_4338_ = lean_ctor_get(v_u_4314_, 0);
v_u_4314_ = v_a_4338_;
v_v_4315_ = v_a_4337_;
goto _start;
}
case 2:
{
lean_object* v_a_4340_; lean_object* v_a_4341_; 
v_a_4340_ = lean_ctor_get(v_u_4314_, 0);
v_a_4341_ = lean_ctor_get(v_u_4314_, 1);
v_u_u2081_4330_ = v_a_4340_;
v_u_u2082_4331_ = v_a_4341_;
v_v_4332_ = v_v_4315_;
goto v___jp_4329_;
}
case 3:
{
lean_object* v_a_4342_; 
v_a_4342_ = lean_ctor_get(v_u_4314_, 1);
v_u_4314_ = v_a_4342_;
goto _start;
}
default: 
{
goto v___jp_4320_;
}
}
}
case 2:
{
lean_object* v_a_4344_; lean_object* v_a_4345_; uint8_t v___x_4346_; 
v_a_4344_ = lean_ctor_get(v_v_4315_, 0);
v_a_4345_ = lean_ctor_get(v_v_4315_, 1);
v___x_4346_ = l___private_Lean_Level_0__Lean_Level_geq_go(v_u_4314_, v_a_4344_);
if (v___x_4346_ == 0)
{
return v___x_4346_;
}
else
{
v_v_4315_ = v_a_4345_;
goto _start;
}
}
default: 
{
switch(lean_obj_tag(v_u_4314_))
{
case 2:
{
lean_object* v_a_4348_; lean_object* v_a_4349_; 
v_a_4348_ = lean_ctor_get(v_u_4314_, 0);
v_a_4349_ = lean_ctor_get(v_u_4314_, 1);
v_u_u2081_4330_ = v_a_4348_;
v_u_u2082_4331_ = v_a_4349_;
v_v_4332_ = v_v_4315_;
goto v___jp_4329_;
}
case 3:
{
lean_object* v_a_4350_; 
v_a_4350_ = lean_ctor_get(v_u_4314_, 1);
v_u_4314_ = v_a_4350_;
goto _start;
}
default: 
{
goto v___jp_4320_;
}
}
}
}
}
else
{
return v___x_4335_;
}
v___jp_4316_:
{
lean_object* v___x_4317_; lean_object* v___x_4318_; uint8_t v___x_4319_; 
v___x_4317_ = l_Lean_Level_getOffset(v_v_4315_);
v___x_4318_ = l_Lean_Level_getOffset(v_u_4314_);
v___x_4319_ = lean_nat_dec_le(v___x_4317_, v___x_4318_);
lean_dec(v___x_4318_);
lean_dec(v___x_4317_);
return v___x_4319_;
}
v___jp_4320_:
{
if (lean_obj_tag(v_v_4315_) == 3)
{
lean_object* v_a_4321_; lean_object* v_a_4322_; uint8_t v___x_4323_; 
v_a_4321_ = lean_ctor_get(v_v_4315_, 0);
v_a_4322_ = lean_ctor_get(v_v_4315_, 1);
v___x_4323_ = l___private_Lean_Level_0__Lean_Level_geq_go(v_u_4314_, v_a_4321_);
if (v___x_4323_ == 0)
{
return v___x_4323_;
}
else
{
v_v_4315_ = v_a_4322_;
goto _start;
}
}
else
{
lean_object* v_v_x27_4325_; lean_object* v___x_4326_; uint8_t v___x_4327_; 
v_v_x27_4325_ = l_Lean_Level_getLevelOffset(v_v_4315_);
v___x_4326_ = l_Lean_Level_getLevelOffset(v_u_4314_);
v___x_4327_ = lean_level_eq(v___x_4326_, v_v_x27_4325_);
lean_dec(v___x_4326_);
if (v___x_4327_ == 0)
{
uint8_t v___x_4328_; 
v___x_4328_ = l_Lean_Level_isZero(v_v_x27_4325_);
lean_dec(v_v_x27_4325_);
if (v___x_4328_ == 0)
{
return v___x_4328_;
}
else
{
goto v___jp_4316_;
}
}
else
{
lean_dec(v_v_x27_4325_);
goto v___jp_4316_;
}
}
}
v___jp_4329_:
{
uint8_t v___x_4333_; 
v___x_4333_ = l___private_Lean_Level_0__Lean_Level_geq_go(v_u_u2081_4330_, v_v_4332_);
if (v___x_4333_ == 0)
{
uint8_t v___x_4334_; 
v___x_4334_ = l___private_Lean_Level_0__Lean_Level_geq_go(v_u_u2082_4331_, v_v_4332_);
if (v___x_4334_ == 0)
{
goto v___jp_4320_;
}
else
{
return v___x_4334_;
}
}
else
{
return v___x_4333_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_geq_go___boxed(lean_object* v_u_4352_, lean_object* v_v_4353_){
_start:
{
uint8_t v_res_4354_; lean_object* v_r_4355_; 
v_res_4354_ = l___private_Lean_Level_0__Lean_Level_geq_go(v_u_4352_, v_v_4353_);
lean_dec(v_v_4353_);
lean_dec(v_u_4352_);
v_r_4355_ = lean_box(v_res_4354_);
return v_r_4355_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_geq_go_match__1_splitter___redArg(lean_object* v_u_4356_, lean_object* v_v_4357_, lean_object* v_h__1_4358_, lean_object* v_h__2_4359_, lean_object* v_h__3_4360_, lean_object* v_h__4_4361_, lean_object* v_h__5_4362_, lean_object* v_h__6_4363_){
_start:
{
switch(lean_obj_tag(v_v_4357_))
{
case 0:
{
lean_object* v___x_4364_; 
lean_dec(v_h__6_4363_);
lean_dec(v_h__5_4362_);
lean_dec(v_h__4_4361_);
lean_dec(v_h__3_4360_);
lean_dec(v_h__2_4359_);
v___x_4364_ = lean_apply_1(v_h__1_4358_, v_u_4356_);
return v___x_4364_;
}
case 1:
{
lean_dec(v_h__2_4359_);
lean_dec(v_h__1_4358_);
switch(lean_obj_tag(v_u_4356_))
{
case 1:
{
lean_object* v_a_4365_; lean_object* v_a_4366_; lean_object* v___x_4367_; 
lean_dec(v_h__6_4363_);
lean_dec(v_h__4_4361_);
lean_dec(v_h__3_4360_);
v_a_4365_ = lean_ctor_get(v_v_4357_, 0);
lean_inc(v_a_4365_);
lean_dec_ref_known(v_v_4357_, 1);
v_a_4366_ = lean_ctor_get(v_u_4356_, 0);
lean_inc(v_a_4366_);
lean_dec_ref_known(v_u_4356_, 1);
v___x_4367_ = lean_apply_2(v_h__5_4362_, v_a_4366_, v_a_4365_);
return v___x_4367_;
}
case 2:
{
lean_object* v_a_4368_; lean_object* v_a_4369_; lean_object* v___x_4370_; 
lean_dec(v_h__6_4363_);
lean_dec(v_h__5_4362_);
lean_dec(v_h__4_4361_);
v_a_4368_ = lean_ctor_get(v_u_4356_, 0);
lean_inc(v_a_4368_);
v_a_4369_ = lean_ctor_get(v_u_4356_, 1);
lean_inc(v_a_4369_);
lean_dec_ref_known(v_u_4356_, 2);
v___x_4370_ = lean_apply_5(v_h__3_4360_, v_a_4368_, v_a_4369_, v_v_4357_, lean_box(0), lean_box(0));
return v___x_4370_;
}
case 3:
{
lean_object* v_a_4371_; lean_object* v_a_4372_; lean_object* v___x_4373_; 
lean_dec(v_h__6_4363_);
lean_dec(v_h__5_4362_);
lean_dec(v_h__3_4360_);
v_a_4371_ = lean_ctor_get(v_u_4356_, 0);
lean_inc(v_a_4371_);
v_a_4372_ = lean_ctor_get(v_u_4356_, 1);
lean_inc(v_a_4372_);
lean_dec_ref_known(v_u_4356_, 2);
v___x_4373_ = lean_apply_5(v_h__4_4361_, v_a_4371_, v_a_4372_, v_v_4357_, lean_box(0), lean_box(0));
return v___x_4373_;
}
default: 
{
lean_object* v___x_4374_; 
lean_dec(v_h__5_4362_);
lean_dec(v_h__4_4361_);
lean_dec(v_h__3_4360_);
v___x_4374_ = lean_apply_7(v_h__6_4363_, v_u_4356_, v_v_4357_, lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_4374_;
}
}
}
case 2:
{
lean_object* v_a_4375_; lean_object* v_a_4376_; lean_object* v___x_4377_; 
lean_dec(v_h__6_4363_);
lean_dec(v_h__5_4362_);
lean_dec(v_h__4_4361_);
lean_dec(v_h__3_4360_);
lean_dec(v_h__1_4358_);
v_a_4375_ = lean_ctor_get(v_v_4357_, 0);
lean_inc(v_a_4375_);
v_a_4376_ = lean_ctor_get(v_v_4357_, 1);
lean_inc(v_a_4376_);
lean_dec_ref_known(v_v_4357_, 2);
v___x_4377_ = lean_apply_3(v_h__2_4359_, v_u_4356_, v_a_4375_, v_a_4376_);
return v___x_4377_;
}
default: 
{
lean_dec(v_h__5_4362_);
lean_dec(v_h__2_4359_);
lean_dec(v_h__1_4358_);
switch(lean_obj_tag(v_u_4356_))
{
case 2:
{
lean_object* v_a_4378_; lean_object* v_a_4379_; lean_object* v___x_4380_; 
lean_dec(v_h__6_4363_);
lean_dec(v_h__4_4361_);
v_a_4378_ = lean_ctor_get(v_u_4356_, 0);
lean_inc(v_a_4378_);
v_a_4379_ = lean_ctor_get(v_u_4356_, 1);
lean_inc(v_a_4379_);
lean_dec_ref_known(v_u_4356_, 2);
v___x_4380_ = lean_apply_5(v_h__3_4360_, v_a_4378_, v_a_4379_, v_v_4357_, lean_box(0), lean_box(0));
return v___x_4380_;
}
case 3:
{
lean_object* v_a_4381_; lean_object* v_a_4382_; lean_object* v___x_4383_; 
lean_dec(v_h__6_4363_);
lean_dec(v_h__3_4360_);
v_a_4381_ = lean_ctor_get(v_u_4356_, 0);
lean_inc(v_a_4381_);
v_a_4382_ = lean_ctor_get(v_u_4356_, 1);
lean_inc(v_a_4382_);
lean_dec_ref_known(v_u_4356_, 2);
v___x_4383_ = lean_apply_5(v_h__4_4361_, v_a_4381_, v_a_4382_, v_v_4357_, lean_box(0), lean_box(0));
return v___x_4383_;
}
default: 
{
lean_object* v___x_4384_; 
lean_dec(v_h__4_4361_);
lean_dec(v_h__3_4360_);
v___x_4384_ = lean_apply_7(v_h__6_4363_, v_u_4356_, v_v_4357_, lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_4384_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_geq_go_match__1_splitter(lean_object* v_motive_4385_, lean_object* v_u_4386_, lean_object* v_v_4387_, lean_object* v_h__1_4388_, lean_object* v_h__2_4389_, lean_object* v_h__3_4390_, lean_object* v_h__4_4391_, lean_object* v_h__5_4392_, lean_object* v_h__6_4393_){
_start:
{
switch(lean_obj_tag(v_v_4387_))
{
case 0:
{
lean_object* v___x_4394_; 
lean_dec(v_h__6_4393_);
lean_dec(v_h__5_4392_);
lean_dec(v_h__4_4391_);
lean_dec(v_h__3_4390_);
lean_dec(v_h__2_4389_);
v___x_4394_ = lean_apply_1(v_h__1_4388_, v_u_4386_);
return v___x_4394_;
}
case 1:
{
lean_dec(v_h__2_4389_);
lean_dec(v_h__1_4388_);
switch(lean_obj_tag(v_u_4386_))
{
case 1:
{
lean_object* v_a_4395_; lean_object* v_a_4396_; lean_object* v___x_4397_; 
lean_dec(v_h__6_4393_);
lean_dec(v_h__4_4391_);
lean_dec(v_h__3_4390_);
v_a_4395_ = lean_ctor_get(v_v_4387_, 0);
lean_inc(v_a_4395_);
lean_dec_ref_known(v_v_4387_, 1);
v_a_4396_ = lean_ctor_get(v_u_4386_, 0);
lean_inc(v_a_4396_);
lean_dec_ref_known(v_u_4386_, 1);
v___x_4397_ = lean_apply_2(v_h__5_4392_, v_a_4396_, v_a_4395_);
return v___x_4397_;
}
case 2:
{
lean_object* v_a_4398_; lean_object* v_a_4399_; lean_object* v___x_4400_; 
lean_dec(v_h__6_4393_);
lean_dec(v_h__5_4392_);
lean_dec(v_h__4_4391_);
v_a_4398_ = lean_ctor_get(v_u_4386_, 0);
lean_inc(v_a_4398_);
v_a_4399_ = lean_ctor_get(v_u_4386_, 1);
lean_inc(v_a_4399_);
lean_dec_ref_known(v_u_4386_, 2);
v___x_4400_ = lean_apply_5(v_h__3_4390_, v_a_4398_, v_a_4399_, v_v_4387_, lean_box(0), lean_box(0));
return v___x_4400_;
}
case 3:
{
lean_object* v_a_4401_; lean_object* v_a_4402_; lean_object* v___x_4403_; 
lean_dec(v_h__6_4393_);
lean_dec(v_h__5_4392_);
lean_dec(v_h__3_4390_);
v_a_4401_ = lean_ctor_get(v_u_4386_, 0);
lean_inc(v_a_4401_);
v_a_4402_ = lean_ctor_get(v_u_4386_, 1);
lean_inc(v_a_4402_);
lean_dec_ref_known(v_u_4386_, 2);
v___x_4403_ = lean_apply_5(v_h__4_4391_, v_a_4401_, v_a_4402_, v_v_4387_, lean_box(0), lean_box(0));
return v___x_4403_;
}
default: 
{
lean_object* v___x_4404_; 
lean_dec(v_h__5_4392_);
lean_dec(v_h__4_4391_);
lean_dec(v_h__3_4390_);
v___x_4404_ = lean_apply_7(v_h__6_4393_, v_u_4386_, v_v_4387_, lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_4404_;
}
}
}
case 2:
{
lean_object* v_a_4405_; lean_object* v_a_4406_; lean_object* v___x_4407_; 
lean_dec(v_h__6_4393_);
lean_dec(v_h__5_4392_);
lean_dec(v_h__4_4391_);
lean_dec(v_h__3_4390_);
lean_dec(v_h__1_4388_);
v_a_4405_ = lean_ctor_get(v_v_4387_, 0);
lean_inc(v_a_4405_);
v_a_4406_ = lean_ctor_get(v_v_4387_, 1);
lean_inc(v_a_4406_);
lean_dec_ref_known(v_v_4387_, 2);
v___x_4407_ = lean_apply_3(v_h__2_4389_, v_u_4386_, v_a_4405_, v_a_4406_);
return v___x_4407_;
}
default: 
{
lean_dec(v_h__5_4392_);
lean_dec(v_h__2_4389_);
lean_dec(v_h__1_4388_);
switch(lean_obj_tag(v_u_4386_))
{
case 2:
{
lean_object* v_a_4408_; lean_object* v_a_4409_; lean_object* v___x_4410_; 
lean_dec(v_h__6_4393_);
lean_dec(v_h__4_4391_);
v_a_4408_ = lean_ctor_get(v_u_4386_, 0);
lean_inc(v_a_4408_);
v_a_4409_ = lean_ctor_get(v_u_4386_, 1);
lean_inc(v_a_4409_);
lean_dec_ref_known(v_u_4386_, 2);
v___x_4410_ = lean_apply_5(v_h__3_4390_, v_a_4408_, v_a_4409_, v_v_4387_, lean_box(0), lean_box(0));
return v___x_4410_;
}
case 3:
{
lean_object* v_a_4411_; lean_object* v_a_4412_; lean_object* v___x_4413_; 
lean_dec(v_h__6_4393_);
lean_dec(v_h__3_4390_);
v_a_4411_ = lean_ctor_get(v_u_4386_, 0);
lean_inc(v_a_4411_);
v_a_4412_ = lean_ctor_get(v_u_4386_, 1);
lean_inc(v_a_4412_);
lean_dec_ref_known(v_u_4386_, 2);
v___x_4413_ = lean_apply_5(v_h__4_4391_, v_a_4411_, v_a_4412_, v_v_4387_, lean_box(0), lean_box(0));
return v___x_4413_;
}
default: 
{
lean_object* v___x_4414_; 
lean_dec(v_h__4_4391_);
lean_dec(v_h__3_4390_);
v___x_4414_ = lean_apply_7(v_h__6_4393_, v_u_4386_, v_v_4387_, lean_box(0), lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_4414_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_isIMax_match__1_splitter___redArg(lean_object* v_x_4415_, lean_object* v_h__1_4416_, lean_object* v_h__2_4417_){
_start:
{
if (lean_obj_tag(v_x_4415_) == 3)
{
lean_object* v_a_4418_; lean_object* v_a_4419_; lean_object* v___x_4420_; 
lean_dec(v_h__2_4417_);
v_a_4418_ = lean_ctor_get(v_x_4415_, 0);
lean_inc(v_a_4418_);
v_a_4419_ = lean_ctor_get(v_x_4415_, 1);
lean_inc(v_a_4419_);
lean_dec_ref_known(v_x_4415_, 2);
v___x_4420_ = lean_apply_2(v_h__1_4416_, v_a_4418_, v_a_4419_);
return v___x_4420_;
}
else
{
lean_object* v___x_4421_; 
lean_dec(v_h__1_4416_);
v___x_4421_ = lean_apply_2(v_h__2_4417_, v_x_4415_, lean_box(0));
return v___x_4421_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_isIMax_match__1_splitter(lean_object* v_motive_4422_, lean_object* v_x_4423_, lean_object* v_h__1_4424_, lean_object* v_h__2_4425_){
_start:
{
if (lean_obj_tag(v_x_4423_) == 3)
{
lean_object* v_a_4426_; lean_object* v_a_4427_; lean_object* v___x_4428_; 
lean_dec(v_h__2_4425_);
v_a_4426_ = lean_ctor_get(v_x_4423_, 0);
lean_inc(v_a_4426_);
v_a_4427_ = lean_ctor_get(v_x_4423_, 1);
lean_inc(v_a_4427_);
lean_dec_ref_known(v_x_4423_, 2);
v___x_4428_ = lean_apply_2(v_h__1_4424_, v_a_4426_, v_a_4427_);
return v___x_4428_;
}
else
{
lean_object* v___x_4429_; 
lean_dec(v_h__1_4424_);
v___x_4429_ = lean_apply_2(v_h__2_4425_, v_x_4423_, lean_box(0));
return v___x_4429_;
}
}
}
LEAN_EXPORT uint8_t lean_level_geq(lean_object* v_u_4430_, lean_object* v_v_4431_){
_start:
{
uint8_t v___x_4432_; 
v___x_4432_ = lean_level_eq(v_u_4430_, v_v_4431_);
if (v___x_4432_ == 0)
{
lean_object* v___x_4433_; lean_object* v___x_4434_; uint8_t v___x_4435_; 
v___x_4433_ = l_Lean_Level_normalize(v_u_4430_);
v___x_4434_ = l_Lean_Level_normalize(v_v_4431_);
v___x_4435_ = l___private_Lean_Level_0__Lean_Level_geq_go(v___x_4433_, v___x_4434_);
lean_dec(v___x_4434_);
lean_dec(v___x_4433_);
if (v___x_4435_ == 0)
{
lean_object* v___x_4436_; lean_object* v___x_4437_; uint8_t v___x_4438_; 
v___x_4436_ = l_Lean_Level_Canonical_normalize(v_v_4431_);
v___x_4437_ = l_Lean_Level_Canonical_normalize(v_u_4430_);
v___x_4438_ = l_Lean_Level_Canonical_NormLevel_le(v___x_4436_, v___x_4437_);
return v___x_4438_;
}
else
{
lean_dec(v_v_4431_);
lean_dec(v_u_4430_);
return v___x_4435_;
}
}
else
{
lean_dec(v_v_4431_);
lean_dec(v_u_4430_);
return v___x_4432_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_geq___boxed(lean_object* v_u_4439_, lean_object* v_v_4440_){
_start:
{
uint8_t v_res_4441_; lean_object* v_r_4442_; 
v_res_4441_ = lean_level_geq(v_u_4439_, v_v_4440_);
v_r_4442_ = lean_box(v_res_4441_);
return v_r_4442_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_collectMVars_spec__1___redArg(lean_object* v_k_4443_, lean_object* v_v_4444_, lean_object* v_t_4445_){
_start:
{
if (lean_obj_tag(v_t_4445_) == 0)
{
lean_object* v_size_4446_; lean_object* v_k_4447_; lean_object* v_v_4448_; lean_object* v_l_4449_; lean_object* v_r_4450_; lean_object* v___x_4452_; uint8_t v_isShared_4453_; uint8_t v_isSharedCheck_4730_; 
v_size_4446_ = lean_ctor_get(v_t_4445_, 0);
v_k_4447_ = lean_ctor_get(v_t_4445_, 1);
v_v_4448_ = lean_ctor_get(v_t_4445_, 2);
v_l_4449_ = lean_ctor_get(v_t_4445_, 3);
v_r_4450_ = lean_ctor_get(v_t_4445_, 4);
v_isSharedCheck_4730_ = !lean_is_exclusive(v_t_4445_);
if (v_isSharedCheck_4730_ == 0)
{
v___x_4452_ = v_t_4445_;
v_isShared_4453_ = v_isSharedCheck_4730_;
goto v_resetjp_4451_;
}
else
{
lean_inc(v_r_4450_);
lean_inc(v_l_4449_);
lean_inc(v_v_4448_);
lean_inc(v_k_4447_);
lean_inc(v_size_4446_);
lean_dec(v_t_4445_);
v___x_4452_ = lean_box(0);
v_isShared_4453_ = v_isSharedCheck_4730_;
goto v_resetjp_4451_;
}
v_resetjp_4451_:
{
uint8_t v___x_4454_; 
v___x_4454_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_4443_, v_k_4447_);
switch(v___x_4454_)
{
case 0:
{
lean_object* v_impl_4455_; lean_object* v___x_4456_; 
lean_dec(v_size_4446_);
v_impl_4455_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_collectMVars_spec__1___redArg(v_k_4443_, v_v_4444_, v_l_4449_);
v___x_4456_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_r_4450_) == 0)
{
lean_object* v_size_4457_; lean_object* v_size_4458_; lean_object* v_k_4459_; lean_object* v_v_4460_; lean_object* v_l_4461_; lean_object* v_r_4462_; lean_object* v___x_4463_; lean_object* v___x_4464_; uint8_t v___x_4465_; 
v_size_4457_ = lean_ctor_get(v_r_4450_, 0);
v_size_4458_ = lean_ctor_get(v_impl_4455_, 0);
v_k_4459_ = lean_ctor_get(v_impl_4455_, 1);
v_v_4460_ = lean_ctor_get(v_impl_4455_, 2);
v_l_4461_ = lean_ctor_get(v_impl_4455_, 3);
v_r_4462_ = lean_ctor_get(v_impl_4455_, 4);
lean_inc(v_r_4462_);
v___x_4463_ = lean_unsigned_to_nat(3u);
v___x_4464_ = lean_nat_mul(v___x_4463_, v_size_4457_);
v___x_4465_ = lean_nat_dec_lt(v___x_4464_, v_size_4458_);
lean_dec(v___x_4464_);
if (v___x_4465_ == 0)
{
lean_object* v___x_4466_; lean_object* v___x_4467_; lean_object* v___x_4469_; 
lean_dec(v_r_4462_);
v___x_4466_ = lean_nat_add(v___x_4456_, v_size_4458_);
v___x_4467_ = lean_nat_add(v___x_4466_, v_size_4457_);
lean_dec(v___x_4466_);
if (v_isShared_4453_ == 0)
{
lean_ctor_set(v___x_4452_, 3, v_impl_4455_);
lean_ctor_set(v___x_4452_, 0, v___x_4467_);
v___x_4469_ = v___x_4452_;
goto v_reusejp_4468_;
}
else
{
lean_object* v_reuseFailAlloc_4470_; 
v_reuseFailAlloc_4470_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4470_, 0, v___x_4467_);
lean_ctor_set(v_reuseFailAlloc_4470_, 1, v_k_4447_);
lean_ctor_set(v_reuseFailAlloc_4470_, 2, v_v_4448_);
lean_ctor_set(v_reuseFailAlloc_4470_, 3, v_impl_4455_);
lean_ctor_set(v_reuseFailAlloc_4470_, 4, v_r_4450_);
v___x_4469_ = v_reuseFailAlloc_4470_;
goto v_reusejp_4468_;
}
v_reusejp_4468_:
{
return v___x_4469_;
}
}
else
{
lean_object* v___x_4472_; uint8_t v_isShared_4473_; uint8_t v_isSharedCheck_4536_; 
lean_inc(v_l_4461_);
lean_inc(v_v_4460_);
lean_inc(v_k_4459_);
lean_inc(v_size_4458_);
v_isSharedCheck_4536_ = !lean_is_exclusive(v_impl_4455_);
if (v_isSharedCheck_4536_ == 0)
{
lean_object* v_unused_4537_; lean_object* v_unused_4538_; lean_object* v_unused_4539_; lean_object* v_unused_4540_; lean_object* v_unused_4541_; 
v_unused_4537_ = lean_ctor_get(v_impl_4455_, 4);
lean_dec(v_unused_4537_);
v_unused_4538_ = lean_ctor_get(v_impl_4455_, 3);
lean_dec(v_unused_4538_);
v_unused_4539_ = lean_ctor_get(v_impl_4455_, 2);
lean_dec(v_unused_4539_);
v_unused_4540_ = lean_ctor_get(v_impl_4455_, 1);
lean_dec(v_unused_4540_);
v_unused_4541_ = lean_ctor_get(v_impl_4455_, 0);
lean_dec(v_unused_4541_);
v___x_4472_ = v_impl_4455_;
v_isShared_4473_ = v_isSharedCheck_4536_;
goto v_resetjp_4471_;
}
else
{
lean_dec(v_impl_4455_);
v___x_4472_ = lean_box(0);
v_isShared_4473_ = v_isSharedCheck_4536_;
goto v_resetjp_4471_;
}
v_resetjp_4471_:
{
lean_object* v_size_4474_; lean_object* v_size_4475_; lean_object* v_k_4476_; lean_object* v_v_4477_; lean_object* v_l_4478_; lean_object* v_r_4479_; lean_object* v___x_4480_; lean_object* v___x_4481_; uint8_t v___x_4482_; 
v_size_4474_ = lean_ctor_get(v_l_4461_, 0);
v_size_4475_ = lean_ctor_get(v_r_4462_, 0);
v_k_4476_ = lean_ctor_get(v_r_4462_, 1);
v_v_4477_ = lean_ctor_get(v_r_4462_, 2);
v_l_4478_ = lean_ctor_get(v_r_4462_, 3);
v_r_4479_ = lean_ctor_get(v_r_4462_, 4);
v___x_4480_ = lean_unsigned_to_nat(2u);
v___x_4481_ = lean_nat_mul(v___x_4480_, v_size_4474_);
v___x_4482_ = lean_nat_dec_lt(v_size_4475_, v___x_4481_);
lean_dec(v___x_4481_);
if (v___x_4482_ == 0)
{
lean_object* v___x_4484_; uint8_t v_isShared_4485_; uint8_t v_isSharedCheck_4511_; 
lean_inc(v_r_4479_);
lean_inc(v_l_4478_);
lean_inc(v_v_4477_);
lean_inc(v_k_4476_);
v_isSharedCheck_4511_ = !lean_is_exclusive(v_r_4462_);
if (v_isSharedCheck_4511_ == 0)
{
lean_object* v_unused_4512_; lean_object* v_unused_4513_; lean_object* v_unused_4514_; lean_object* v_unused_4515_; lean_object* v_unused_4516_; 
v_unused_4512_ = lean_ctor_get(v_r_4462_, 4);
lean_dec(v_unused_4512_);
v_unused_4513_ = lean_ctor_get(v_r_4462_, 3);
lean_dec(v_unused_4513_);
v_unused_4514_ = lean_ctor_get(v_r_4462_, 2);
lean_dec(v_unused_4514_);
v_unused_4515_ = lean_ctor_get(v_r_4462_, 1);
lean_dec(v_unused_4515_);
v_unused_4516_ = lean_ctor_get(v_r_4462_, 0);
lean_dec(v_unused_4516_);
v___x_4484_ = v_r_4462_;
v_isShared_4485_ = v_isSharedCheck_4511_;
goto v_resetjp_4483_;
}
else
{
lean_dec(v_r_4462_);
v___x_4484_ = lean_box(0);
v_isShared_4485_ = v_isSharedCheck_4511_;
goto v_resetjp_4483_;
}
v_resetjp_4483_:
{
lean_object* v___x_4486_; lean_object* v___x_4487_; lean_object* v___y_4489_; lean_object* v___y_4490_; lean_object* v___y_4491_; lean_object* v___x_4499_; lean_object* v___y_4501_; 
v___x_4486_ = lean_nat_add(v___x_4456_, v_size_4458_);
lean_dec(v_size_4458_);
v___x_4487_ = lean_nat_add(v___x_4486_, v_size_4457_);
lean_dec(v___x_4486_);
v___x_4499_ = lean_nat_add(v___x_4456_, v_size_4474_);
if (lean_obj_tag(v_l_4478_) == 0)
{
lean_object* v_size_4509_; 
v_size_4509_ = lean_ctor_get(v_l_4478_, 0);
lean_inc(v_size_4509_);
v___y_4501_ = v_size_4509_;
goto v___jp_4500_;
}
else
{
lean_object* v___x_4510_; 
v___x_4510_ = lean_unsigned_to_nat(0u);
v___y_4501_ = v___x_4510_;
goto v___jp_4500_;
}
v___jp_4488_:
{
lean_object* v___x_4492_; lean_object* v___x_4494_; 
v___x_4492_ = lean_nat_add(v___y_4489_, v___y_4491_);
lean_dec(v___y_4491_);
lean_dec(v___y_4489_);
if (v_isShared_4485_ == 0)
{
lean_ctor_set(v___x_4484_, 4, v_r_4450_);
lean_ctor_set(v___x_4484_, 3, v_r_4479_);
lean_ctor_set(v___x_4484_, 2, v_v_4448_);
lean_ctor_set(v___x_4484_, 1, v_k_4447_);
lean_ctor_set(v___x_4484_, 0, v___x_4492_);
v___x_4494_ = v___x_4484_;
goto v_reusejp_4493_;
}
else
{
lean_object* v_reuseFailAlloc_4498_; 
v_reuseFailAlloc_4498_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4498_, 0, v___x_4492_);
lean_ctor_set(v_reuseFailAlloc_4498_, 1, v_k_4447_);
lean_ctor_set(v_reuseFailAlloc_4498_, 2, v_v_4448_);
lean_ctor_set(v_reuseFailAlloc_4498_, 3, v_r_4479_);
lean_ctor_set(v_reuseFailAlloc_4498_, 4, v_r_4450_);
v___x_4494_ = v_reuseFailAlloc_4498_;
goto v_reusejp_4493_;
}
v_reusejp_4493_:
{
lean_object* v___x_4496_; 
if (v_isShared_4473_ == 0)
{
lean_ctor_set(v___x_4472_, 4, v___x_4494_);
lean_ctor_set(v___x_4472_, 3, v___y_4490_);
lean_ctor_set(v___x_4472_, 2, v_v_4477_);
lean_ctor_set(v___x_4472_, 1, v_k_4476_);
lean_ctor_set(v___x_4472_, 0, v___x_4487_);
v___x_4496_ = v___x_4472_;
goto v_reusejp_4495_;
}
else
{
lean_object* v_reuseFailAlloc_4497_; 
v_reuseFailAlloc_4497_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4497_, 0, v___x_4487_);
lean_ctor_set(v_reuseFailAlloc_4497_, 1, v_k_4476_);
lean_ctor_set(v_reuseFailAlloc_4497_, 2, v_v_4477_);
lean_ctor_set(v_reuseFailAlloc_4497_, 3, v___y_4490_);
lean_ctor_set(v_reuseFailAlloc_4497_, 4, v___x_4494_);
v___x_4496_ = v_reuseFailAlloc_4497_;
goto v_reusejp_4495_;
}
v_reusejp_4495_:
{
return v___x_4496_;
}
}
}
v___jp_4500_:
{
lean_object* v___x_4502_; lean_object* v___x_4504_; 
v___x_4502_ = lean_nat_add(v___x_4499_, v___y_4501_);
lean_dec(v___y_4501_);
lean_dec(v___x_4499_);
if (v_isShared_4453_ == 0)
{
lean_ctor_set(v___x_4452_, 4, v_l_4478_);
lean_ctor_set(v___x_4452_, 3, v_l_4461_);
lean_ctor_set(v___x_4452_, 2, v_v_4460_);
lean_ctor_set(v___x_4452_, 1, v_k_4459_);
lean_ctor_set(v___x_4452_, 0, v___x_4502_);
v___x_4504_ = v___x_4452_;
goto v_reusejp_4503_;
}
else
{
lean_object* v_reuseFailAlloc_4508_; 
v_reuseFailAlloc_4508_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4508_, 0, v___x_4502_);
lean_ctor_set(v_reuseFailAlloc_4508_, 1, v_k_4459_);
lean_ctor_set(v_reuseFailAlloc_4508_, 2, v_v_4460_);
lean_ctor_set(v_reuseFailAlloc_4508_, 3, v_l_4461_);
lean_ctor_set(v_reuseFailAlloc_4508_, 4, v_l_4478_);
v___x_4504_ = v_reuseFailAlloc_4508_;
goto v_reusejp_4503_;
}
v_reusejp_4503_:
{
lean_object* v___x_4505_; 
v___x_4505_ = lean_nat_add(v___x_4456_, v_size_4457_);
if (lean_obj_tag(v_r_4479_) == 0)
{
lean_object* v_size_4506_; 
v_size_4506_ = lean_ctor_get(v_r_4479_, 0);
lean_inc(v_size_4506_);
v___y_4489_ = v___x_4505_;
v___y_4490_ = v___x_4504_;
v___y_4491_ = v_size_4506_;
goto v___jp_4488_;
}
else
{
lean_object* v___x_4507_; 
v___x_4507_ = lean_unsigned_to_nat(0u);
v___y_4489_ = v___x_4505_;
v___y_4490_ = v___x_4504_;
v___y_4491_ = v___x_4507_;
goto v___jp_4488_;
}
}
}
}
}
else
{
lean_object* v___x_4517_; lean_object* v___x_4518_; lean_object* v___x_4519_; lean_object* v___x_4520_; lean_object* v___x_4522_; 
lean_del_object(v___x_4452_);
v___x_4517_ = lean_nat_add(v___x_4456_, v_size_4458_);
lean_dec(v_size_4458_);
v___x_4518_ = lean_nat_add(v___x_4517_, v_size_4457_);
lean_dec(v___x_4517_);
v___x_4519_ = lean_nat_add(v___x_4456_, v_size_4457_);
v___x_4520_ = lean_nat_add(v___x_4519_, v_size_4475_);
lean_dec(v___x_4519_);
lean_inc_ref(v_r_4450_);
if (v_isShared_4473_ == 0)
{
lean_ctor_set(v___x_4472_, 4, v_r_4450_);
lean_ctor_set(v___x_4472_, 3, v_r_4462_);
lean_ctor_set(v___x_4472_, 2, v_v_4448_);
lean_ctor_set(v___x_4472_, 1, v_k_4447_);
lean_ctor_set(v___x_4472_, 0, v___x_4520_);
v___x_4522_ = v___x_4472_;
goto v_reusejp_4521_;
}
else
{
lean_object* v_reuseFailAlloc_4535_; 
v_reuseFailAlloc_4535_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4535_, 0, v___x_4520_);
lean_ctor_set(v_reuseFailAlloc_4535_, 1, v_k_4447_);
lean_ctor_set(v_reuseFailAlloc_4535_, 2, v_v_4448_);
lean_ctor_set(v_reuseFailAlloc_4535_, 3, v_r_4462_);
lean_ctor_set(v_reuseFailAlloc_4535_, 4, v_r_4450_);
v___x_4522_ = v_reuseFailAlloc_4535_;
goto v_reusejp_4521_;
}
v_reusejp_4521_:
{
lean_object* v___x_4524_; uint8_t v_isShared_4525_; uint8_t v_isSharedCheck_4529_; 
v_isSharedCheck_4529_ = !lean_is_exclusive(v_r_4450_);
if (v_isSharedCheck_4529_ == 0)
{
lean_object* v_unused_4530_; lean_object* v_unused_4531_; lean_object* v_unused_4532_; lean_object* v_unused_4533_; lean_object* v_unused_4534_; 
v_unused_4530_ = lean_ctor_get(v_r_4450_, 4);
lean_dec(v_unused_4530_);
v_unused_4531_ = lean_ctor_get(v_r_4450_, 3);
lean_dec(v_unused_4531_);
v_unused_4532_ = lean_ctor_get(v_r_4450_, 2);
lean_dec(v_unused_4532_);
v_unused_4533_ = lean_ctor_get(v_r_4450_, 1);
lean_dec(v_unused_4533_);
v_unused_4534_ = lean_ctor_get(v_r_4450_, 0);
lean_dec(v_unused_4534_);
v___x_4524_ = v_r_4450_;
v_isShared_4525_ = v_isSharedCheck_4529_;
goto v_resetjp_4523_;
}
else
{
lean_dec(v_r_4450_);
v___x_4524_ = lean_box(0);
v_isShared_4525_ = v_isSharedCheck_4529_;
goto v_resetjp_4523_;
}
v_resetjp_4523_:
{
lean_object* v___x_4527_; 
if (v_isShared_4525_ == 0)
{
lean_ctor_set(v___x_4524_, 4, v___x_4522_);
lean_ctor_set(v___x_4524_, 3, v_l_4461_);
lean_ctor_set(v___x_4524_, 2, v_v_4460_);
lean_ctor_set(v___x_4524_, 1, v_k_4459_);
lean_ctor_set(v___x_4524_, 0, v___x_4518_);
v___x_4527_ = v___x_4524_;
goto v_reusejp_4526_;
}
else
{
lean_object* v_reuseFailAlloc_4528_; 
v_reuseFailAlloc_4528_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4528_, 0, v___x_4518_);
lean_ctor_set(v_reuseFailAlloc_4528_, 1, v_k_4459_);
lean_ctor_set(v_reuseFailAlloc_4528_, 2, v_v_4460_);
lean_ctor_set(v_reuseFailAlloc_4528_, 3, v_l_4461_);
lean_ctor_set(v_reuseFailAlloc_4528_, 4, v___x_4522_);
v___x_4527_ = v_reuseFailAlloc_4528_;
goto v_reusejp_4526_;
}
v_reusejp_4526_:
{
return v___x_4527_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_4542_; 
v_l_4542_ = lean_ctor_get(v_impl_4455_, 3);
if (lean_obj_tag(v_l_4542_) == 0)
{
lean_object* v_r_4543_; lean_object* v_k_4544_; lean_object* v_v_4545_; lean_object* v___x_4547_; uint8_t v_isShared_4548_; uint8_t v_isSharedCheck_4556_; 
lean_inc_ref(v_l_4542_);
v_r_4543_ = lean_ctor_get(v_impl_4455_, 4);
v_k_4544_ = lean_ctor_get(v_impl_4455_, 1);
v_v_4545_ = lean_ctor_get(v_impl_4455_, 2);
v_isSharedCheck_4556_ = !lean_is_exclusive(v_impl_4455_);
if (v_isSharedCheck_4556_ == 0)
{
lean_object* v_unused_4557_; lean_object* v_unused_4558_; 
v_unused_4557_ = lean_ctor_get(v_impl_4455_, 3);
lean_dec(v_unused_4557_);
v_unused_4558_ = lean_ctor_get(v_impl_4455_, 0);
lean_dec(v_unused_4558_);
v___x_4547_ = v_impl_4455_;
v_isShared_4548_ = v_isSharedCheck_4556_;
goto v_resetjp_4546_;
}
else
{
lean_inc(v_r_4543_);
lean_inc(v_v_4545_);
lean_inc(v_k_4544_);
lean_dec(v_impl_4455_);
v___x_4547_ = lean_box(0);
v_isShared_4548_ = v_isSharedCheck_4556_;
goto v_resetjp_4546_;
}
v_resetjp_4546_:
{
lean_object* v___x_4549_; lean_object* v___x_4551_; 
v___x_4549_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_4543_);
if (v_isShared_4548_ == 0)
{
lean_ctor_set(v___x_4547_, 3, v_r_4543_);
lean_ctor_set(v___x_4547_, 2, v_v_4448_);
lean_ctor_set(v___x_4547_, 1, v_k_4447_);
lean_ctor_set(v___x_4547_, 0, v___x_4456_);
v___x_4551_ = v___x_4547_;
goto v_reusejp_4550_;
}
else
{
lean_object* v_reuseFailAlloc_4555_; 
v_reuseFailAlloc_4555_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4555_, 0, v___x_4456_);
lean_ctor_set(v_reuseFailAlloc_4555_, 1, v_k_4447_);
lean_ctor_set(v_reuseFailAlloc_4555_, 2, v_v_4448_);
lean_ctor_set(v_reuseFailAlloc_4555_, 3, v_r_4543_);
lean_ctor_set(v_reuseFailAlloc_4555_, 4, v_r_4543_);
v___x_4551_ = v_reuseFailAlloc_4555_;
goto v_reusejp_4550_;
}
v_reusejp_4550_:
{
lean_object* v___x_4553_; 
if (v_isShared_4453_ == 0)
{
lean_ctor_set(v___x_4452_, 4, v___x_4551_);
lean_ctor_set(v___x_4452_, 3, v_l_4542_);
lean_ctor_set(v___x_4452_, 2, v_v_4545_);
lean_ctor_set(v___x_4452_, 1, v_k_4544_);
lean_ctor_set(v___x_4452_, 0, v___x_4549_);
v___x_4553_ = v___x_4452_;
goto v_reusejp_4552_;
}
else
{
lean_object* v_reuseFailAlloc_4554_; 
v_reuseFailAlloc_4554_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4554_, 0, v___x_4549_);
lean_ctor_set(v_reuseFailAlloc_4554_, 1, v_k_4544_);
lean_ctor_set(v_reuseFailAlloc_4554_, 2, v_v_4545_);
lean_ctor_set(v_reuseFailAlloc_4554_, 3, v_l_4542_);
lean_ctor_set(v_reuseFailAlloc_4554_, 4, v___x_4551_);
v___x_4553_ = v_reuseFailAlloc_4554_;
goto v_reusejp_4552_;
}
v_reusejp_4552_:
{
return v___x_4553_;
}
}
}
}
else
{
lean_object* v_r_4559_; 
v_r_4559_ = lean_ctor_get(v_impl_4455_, 4);
lean_inc(v_r_4559_);
if (lean_obj_tag(v_r_4559_) == 0)
{
lean_object* v_k_4560_; lean_object* v_v_4561_; lean_object* v___x_4563_; uint8_t v_isShared_4564_; uint8_t v_isSharedCheck_4584_; 
lean_inc(v_l_4542_);
v_k_4560_ = lean_ctor_get(v_impl_4455_, 1);
v_v_4561_ = lean_ctor_get(v_impl_4455_, 2);
v_isSharedCheck_4584_ = !lean_is_exclusive(v_impl_4455_);
if (v_isSharedCheck_4584_ == 0)
{
lean_object* v_unused_4585_; lean_object* v_unused_4586_; lean_object* v_unused_4587_; 
v_unused_4585_ = lean_ctor_get(v_impl_4455_, 4);
lean_dec(v_unused_4585_);
v_unused_4586_ = lean_ctor_get(v_impl_4455_, 3);
lean_dec(v_unused_4586_);
v_unused_4587_ = lean_ctor_get(v_impl_4455_, 0);
lean_dec(v_unused_4587_);
v___x_4563_ = v_impl_4455_;
v_isShared_4564_ = v_isSharedCheck_4584_;
goto v_resetjp_4562_;
}
else
{
lean_inc(v_v_4561_);
lean_inc(v_k_4560_);
lean_dec(v_impl_4455_);
v___x_4563_ = lean_box(0);
v_isShared_4564_ = v_isSharedCheck_4584_;
goto v_resetjp_4562_;
}
v_resetjp_4562_:
{
lean_object* v_k_4565_; lean_object* v_v_4566_; lean_object* v___x_4568_; uint8_t v_isShared_4569_; uint8_t v_isSharedCheck_4580_; 
v_k_4565_ = lean_ctor_get(v_r_4559_, 1);
v_v_4566_ = lean_ctor_get(v_r_4559_, 2);
v_isSharedCheck_4580_ = !lean_is_exclusive(v_r_4559_);
if (v_isSharedCheck_4580_ == 0)
{
lean_object* v_unused_4581_; lean_object* v_unused_4582_; lean_object* v_unused_4583_; 
v_unused_4581_ = lean_ctor_get(v_r_4559_, 4);
lean_dec(v_unused_4581_);
v_unused_4582_ = lean_ctor_get(v_r_4559_, 3);
lean_dec(v_unused_4582_);
v_unused_4583_ = lean_ctor_get(v_r_4559_, 0);
lean_dec(v_unused_4583_);
v___x_4568_ = v_r_4559_;
v_isShared_4569_ = v_isSharedCheck_4580_;
goto v_resetjp_4567_;
}
else
{
lean_inc(v_v_4566_);
lean_inc(v_k_4565_);
lean_dec(v_r_4559_);
v___x_4568_ = lean_box(0);
v_isShared_4569_ = v_isSharedCheck_4580_;
goto v_resetjp_4567_;
}
v_resetjp_4567_:
{
lean_object* v___x_4570_; lean_object* v___x_4572_; 
v___x_4570_ = lean_unsigned_to_nat(3u);
if (v_isShared_4569_ == 0)
{
lean_ctor_set(v___x_4568_, 4, v_l_4542_);
lean_ctor_set(v___x_4568_, 3, v_l_4542_);
lean_ctor_set(v___x_4568_, 2, v_v_4561_);
lean_ctor_set(v___x_4568_, 1, v_k_4560_);
lean_ctor_set(v___x_4568_, 0, v___x_4456_);
v___x_4572_ = v___x_4568_;
goto v_reusejp_4571_;
}
else
{
lean_object* v_reuseFailAlloc_4579_; 
v_reuseFailAlloc_4579_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4579_, 0, v___x_4456_);
lean_ctor_set(v_reuseFailAlloc_4579_, 1, v_k_4560_);
lean_ctor_set(v_reuseFailAlloc_4579_, 2, v_v_4561_);
lean_ctor_set(v_reuseFailAlloc_4579_, 3, v_l_4542_);
lean_ctor_set(v_reuseFailAlloc_4579_, 4, v_l_4542_);
v___x_4572_ = v_reuseFailAlloc_4579_;
goto v_reusejp_4571_;
}
v_reusejp_4571_:
{
lean_object* v___x_4574_; 
if (v_isShared_4564_ == 0)
{
lean_ctor_set(v___x_4563_, 4, v_l_4542_);
lean_ctor_set(v___x_4563_, 2, v_v_4448_);
lean_ctor_set(v___x_4563_, 1, v_k_4447_);
lean_ctor_set(v___x_4563_, 0, v___x_4456_);
v___x_4574_ = v___x_4563_;
goto v_reusejp_4573_;
}
else
{
lean_object* v_reuseFailAlloc_4578_; 
v_reuseFailAlloc_4578_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4578_, 0, v___x_4456_);
lean_ctor_set(v_reuseFailAlloc_4578_, 1, v_k_4447_);
lean_ctor_set(v_reuseFailAlloc_4578_, 2, v_v_4448_);
lean_ctor_set(v_reuseFailAlloc_4578_, 3, v_l_4542_);
lean_ctor_set(v_reuseFailAlloc_4578_, 4, v_l_4542_);
v___x_4574_ = v_reuseFailAlloc_4578_;
goto v_reusejp_4573_;
}
v_reusejp_4573_:
{
lean_object* v___x_4576_; 
if (v_isShared_4453_ == 0)
{
lean_ctor_set(v___x_4452_, 4, v___x_4574_);
lean_ctor_set(v___x_4452_, 3, v___x_4572_);
lean_ctor_set(v___x_4452_, 2, v_v_4566_);
lean_ctor_set(v___x_4452_, 1, v_k_4565_);
lean_ctor_set(v___x_4452_, 0, v___x_4570_);
v___x_4576_ = v___x_4452_;
goto v_reusejp_4575_;
}
else
{
lean_object* v_reuseFailAlloc_4577_; 
v_reuseFailAlloc_4577_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4577_, 0, v___x_4570_);
lean_ctor_set(v_reuseFailAlloc_4577_, 1, v_k_4565_);
lean_ctor_set(v_reuseFailAlloc_4577_, 2, v_v_4566_);
lean_ctor_set(v_reuseFailAlloc_4577_, 3, v___x_4572_);
lean_ctor_set(v_reuseFailAlloc_4577_, 4, v___x_4574_);
v___x_4576_ = v_reuseFailAlloc_4577_;
goto v_reusejp_4575_;
}
v_reusejp_4575_:
{
return v___x_4576_;
}
}
}
}
}
}
else
{
lean_object* v___x_4588_; lean_object* v___x_4590_; 
v___x_4588_ = lean_unsigned_to_nat(2u);
if (v_isShared_4453_ == 0)
{
lean_ctor_set(v___x_4452_, 4, v_r_4559_);
lean_ctor_set(v___x_4452_, 3, v_impl_4455_);
lean_ctor_set(v___x_4452_, 0, v___x_4588_);
v___x_4590_ = v___x_4452_;
goto v_reusejp_4589_;
}
else
{
lean_object* v_reuseFailAlloc_4591_; 
v_reuseFailAlloc_4591_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4591_, 0, v___x_4588_);
lean_ctor_set(v_reuseFailAlloc_4591_, 1, v_k_4447_);
lean_ctor_set(v_reuseFailAlloc_4591_, 2, v_v_4448_);
lean_ctor_set(v_reuseFailAlloc_4591_, 3, v_impl_4455_);
lean_ctor_set(v_reuseFailAlloc_4591_, 4, v_r_4559_);
v___x_4590_ = v_reuseFailAlloc_4591_;
goto v_reusejp_4589_;
}
v_reusejp_4589_:
{
return v___x_4590_;
}
}
}
}
}
case 1:
{
lean_object* v___x_4593_; 
lean_dec(v_v_4448_);
lean_dec(v_k_4447_);
if (v_isShared_4453_ == 0)
{
lean_ctor_set(v___x_4452_, 2, v_v_4444_);
lean_ctor_set(v___x_4452_, 1, v_k_4443_);
v___x_4593_ = v___x_4452_;
goto v_reusejp_4592_;
}
else
{
lean_object* v_reuseFailAlloc_4594_; 
v_reuseFailAlloc_4594_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4594_, 0, v_size_4446_);
lean_ctor_set(v_reuseFailAlloc_4594_, 1, v_k_4443_);
lean_ctor_set(v_reuseFailAlloc_4594_, 2, v_v_4444_);
lean_ctor_set(v_reuseFailAlloc_4594_, 3, v_l_4449_);
lean_ctor_set(v_reuseFailAlloc_4594_, 4, v_r_4450_);
v___x_4593_ = v_reuseFailAlloc_4594_;
goto v_reusejp_4592_;
}
v_reusejp_4592_:
{
return v___x_4593_;
}
}
default: 
{
lean_object* v_impl_4595_; lean_object* v___x_4596_; 
lean_dec(v_size_4446_);
v_impl_4595_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_collectMVars_spec__1___redArg(v_k_4443_, v_v_4444_, v_r_4450_);
v___x_4596_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_l_4449_) == 0)
{
lean_object* v_size_4597_; lean_object* v_size_4598_; lean_object* v_k_4599_; lean_object* v_v_4600_; lean_object* v_l_4601_; lean_object* v_r_4602_; lean_object* v___x_4603_; lean_object* v___x_4604_; uint8_t v___x_4605_; 
v_size_4597_ = lean_ctor_get(v_l_4449_, 0);
v_size_4598_ = lean_ctor_get(v_impl_4595_, 0);
v_k_4599_ = lean_ctor_get(v_impl_4595_, 1);
v_v_4600_ = lean_ctor_get(v_impl_4595_, 2);
v_l_4601_ = lean_ctor_get(v_impl_4595_, 3);
lean_inc(v_l_4601_);
v_r_4602_ = lean_ctor_get(v_impl_4595_, 4);
v___x_4603_ = lean_unsigned_to_nat(3u);
v___x_4604_ = lean_nat_mul(v___x_4603_, v_size_4597_);
v___x_4605_ = lean_nat_dec_lt(v___x_4604_, v_size_4598_);
lean_dec(v___x_4604_);
if (v___x_4605_ == 0)
{
lean_object* v___x_4606_; lean_object* v___x_4607_; lean_object* v___x_4609_; 
lean_dec(v_l_4601_);
v___x_4606_ = lean_nat_add(v___x_4596_, v_size_4597_);
v___x_4607_ = lean_nat_add(v___x_4606_, v_size_4598_);
lean_dec(v___x_4606_);
if (v_isShared_4453_ == 0)
{
lean_ctor_set(v___x_4452_, 4, v_impl_4595_);
lean_ctor_set(v___x_4452_, 0, v___x_4607_);
v___x_4609_ = v___x_4452_;
goto v_reusejp_4608_;
}
else
{
lean_object* v_reuseFailAlloc_4610_; 
v_reuseFailAlloc_4610_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4610_, 0, v___x_4607_);
lean_ctor_set(v_reuseFailAlloc_4610_, 1, v_k_4447_);
lean_ctor_set(v_reuseFailAlloc_4610_, 2, v_v_4448_);
lean_ctor_set(v_reuseFailAlloc_4610_, 3, v_l_4449_);
lean_ctor_set(v_reuseFailAlloc_4610_, 4, v_impl_4595_);
v___x_4609_ = v_reuseFailAlloc_4610_;
goto v_reusejp_4608_;
}
v_reusejp_4608_:
{
return v___x_4609_;
}
}
else
{
lean_object* v___x_4612_; uint8_t v_isShared_4613_; uint8_t v_isSharedCheck_4674_; 
lean_inc(v_r_4602_);
lean_inc(v_v_4600_);
lean_inc(v_k_4599_);
lean_inc(v_size_4598_);
v_isSharedCheck_4674_ = !lean_is_exclusive(v_impl_4595_);
if (v_isSharedCheck_4674_ == 0)
{
lean_object* v_unused_4675_; lean_object* v_unused_4676_; lean_object* v_unused_4677_; lean_object* v_unused_4678_; lean_object* v_unused_4679_; 
v_unused_4675_ = lean_ctor_get(v_impl_4595_, 4);
lean_dec(v_unused_4675_);
v_unused_4676_ = lean_ctor_get(v_impl_4595_, 3);
lean_dec(v_unused_4676_);
v_unused_4677_ = lean_ctor_get(v_impl_4595_, 2);
lean_dec(v_unused_4677_);
v_unused_4678_ = lean_ctor_get(v_impl_4595_, 1);
lean_dec(v_unused_4678_);
v_unused_4679_ = lean_ctor_get(v_impl_4595_, 0);
lean_dec(v_unused_4679_);
v___x_4612_ = v_impl_4595_;
v_isShared_4613_ = v_isSharedCheck_4674_;
goto v_resetjp_4611_;
}
else
{
lean_dec(v_impl_4595_);
v___x_4612_ = lean_box(0);
v_isShared_4613_ = v_isSharedCheck_4674_;
goto v_resetjp_4611_;
}
v_resetjp_4611_:
{
lean_object* v_size_4614_; lean_object* v_k_4615_; lean_object* v_v_4616_; lean_object* v_l_4617_; lean_object* v_r_4618_; lean_object* v_size_4619_; lean_object* v___x_4620_; lean_object* v___x_4621_; uint8_t v___x_4622_; 
v_size_4614_ = lean_ctor_get(v_l_4601_, 0);
v_k_4615_ = lean_ctor_get(v_l_4601_, 1);
v_v_4616_ = lean_ctor_get(v_l_4601_, 2);
v_l_4617_ = lean_ctor_get(v_l_4601_, 3);
v_r_4618_ = lean_ctor_get(v_l_4601_, 4);
v_size_4619_ = lean_ctor_get(v_r_4602_, 0);
v___x_4620_ = lean_unsigned_to_nat(2u);
v___x_4621_ = lean_nat_mul(v___x_4620_, v_size_4619_);
v___x_4622_ = lean_nat_dec_lt(v_size_4614_, v___x_4621_);
lean_dec(v___x_4621_);
if (v___x_4622_ == 0)
{
lean_object* v___x_4624_; uint8_t v_isShared_4625_; uint8_t v_isSharedCheck_4650_; 
lean_inc(v_r_4618_);
lean_inc(v_l_4617_);
lean_inc(v_v_4616_);
lean_inc(v_k_4615_);
v_isSharedCheck_4650_ = !lean_is_exclusive(v_l_4601_);
if (v_isSharedCheck_4650_ == 0)
{
lean_object* v_unused_4651_; lean_object* v_unused_4652_; lean_object* v_unused_4653_; lean_object* v_unused_4654_; lean_object* v_unused_4655_; 
v_unused_4651_ = lean_ctor_get(v_l_4601_, 4);
lean_dec(v_unused_4651_);
v_unused_4652_ = lean_ctor_get(v_l_4601_, 3);
lean_dec(v_unused_4652_);
v_unused_4653_ = lean_ctor_get(v_l_4601_, 2);
lean_dec(v_unused_4653_);
v_unused_4654_ = lean_ctor_get(v_l_4601_, 1);
lean_dec(v_unused_4654_);
v_unused_4655_ = lean_ctor_get(v_l_4601_, 0);
lean_dec(v_unused_4655_);
v___x_4624_ = v_l_4601_;
v_isShared_4625_ = v_isSharedCheck_4650_;
goto v_resetjp_4623_;
}
else
{
lean_dec(v_l_4601_);
v___x_4624_ = lean_box(0);
v_isShared_4625_ = v_isSharedCheck_4650_;
goto v_resetjp_4623_;
}
v_resetjp_4623_:
{
lean_object* v___x_4626_; lean_object* v___x_4627_; lean_object* v___y_4629_; lean_object* v___y_4630_; lean_object* v___y_4631_; lean_object* v___y_4640_; 
v___x_4626_ = lean_nat_add(v___x_4596_, v_size_4597_);
v___x_4627_ = lean_nat_add(v___x_4626_, v_size_4598_);
lean_dec(v_size_4598_);
if (lean_obj_tag(v_l_4617_) == 0)
{
lean_object* v_size_4648_; 
v_size_4648_ = lean_ctor_get(v_l_4617_, 0);
lean_inc(v_size_4648_);
v___y_4640_ = v_size_4648_;
goto v___jp_4639_;
}
else
{
lean_object* v___x_4649_; 
v___x_4649_ = lean_unsigned_to_nat(0u);
v___y_4640_ = v___x_4649_;
goto v___jp_4639_;
}
v___jp_4628_:
{
lean_object* v___x_4632_; lean_object* v___x_4634_; 
v___x_4632_ = lean_nat_add(v___y_4629_, v___y_4631_);
lean_dec(v___y_4631_);
lean_dec(v___y_4629_);
if (v_isShared_4625_ == 0)
{
lean_ctor_set(v___x_4624_, 4, v_r_4602_);
lean_ctor_set(v___x_4624_, 3, v_r_4618_);
lean_ctor_set(v___x_4624_, 2, v_v_4600_);
lean_ctor_set(v___x_4624_, 1, v_k_4599_);
lean_ctor_set(v___x_4624_, 0, v___x_4632_);
v___x_4634_ = v___x_4624_;
goto v_reusejp_4633_;
}
else
{
lean_object* v_reuseFailAlloc_4638_; 
v_reuseFailAlloc_4638_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4638_, 0, v___x_4632_);
lean_ctor_set(v_reuseFailAlloc_4638_, 1, v_k_4599_);
lean_ctor_set(v_reuseFailAlloc_4638_, 2, v_v_4600_);
lean_ctor_set(v_reuseFailAlloc_4638_, 3, v_r_4618_);
lean_ctor_set(v_reuseFailAlloc_4638_, 4, v_r_4602_);
v___x_4634_ = v_reuseFailAlloc_4638_;
goto v_reusejp_4633_;
}
v_reusejp_4633_:
{
lean_object* v___x_4636_; 
if (v_isShared_4613_ == 0)
{
lean_ctor_set(v___x_4612_, 4, v___x_4634_);
lean_ctor_set(v___x_4612_, 3, v___y_4630_);
lean_ctor_set(v___x_4612_, 2, v_v_4616_);
lean_ctor_set(v___x_4612_, 1, v_k_4615_);
lean_ctor_set(v___x_4612_, 0, v___x_4627_);
v___x_4636_ = v___x_4612_;
goto v_reusejp_4635_;
}
else
{
lean_object* v_reuseFailAlloc_4637_; 
v_reuseFailAlloc_4637_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4637_, 0, v___x_4627_);
lean_ctor_set(v_reuseFailAlloc_4637_, 1, v_k_4615_);
lean_ctor_set(v_reuseFailAlloc_4637_, 2, v_v_4616_);
lean_ctor_set(v_reuseFailAlloc_4637_, 3, v___y_4630_);
lean_ctor_set(v_reuseFailAlloc_4637_, 4, v___x_4634_);
v___x_4636_ = v_reuseFailAlloc_4637_;
goto v_reusejp_4635_;
}
v_reusejp_4635_:
{
return v___x_4636_;
}
}
}
v___jp_4639_:
{
lean_object* v___x_4641_; lean_object* v___x_4643_; 
v___x_4641_ = lean_nat_add(v___x_4626_, v___y_4640_);
lean_dec(v___y_4640_);
lean_dec(v___x_4626_);
if (v_isShared_4453_ == 0)
{
lean_ctor_set(v___x_4452_, 4, v_l_4617_);
lean_ctor_set(v___x_4452_, 0, v___x_4641_);
v___x_4643_ = v___x_4452_;
goto v_reusejp_4642_;
}
else
{
lean_object* v_reuseFailAlloc_4647_; 
v_reuseFailAlloc_4647_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4647_, 0, v___x_4641_);
lean_ctor_set(v_reuseFailAlloc_4647_, 1, v_k_4447_);
lean_ctor_set(v_reuseFailAlloc_4647_, 2, v_v_4448_);
lean_ctor_set(v_reuseFailAlloc_4647_, 3, v_l_4449_);
lean_ctor_set(v_reuseFailAlloc_4647_, 4, v_l_4617_);
v___x_4643_ = v_reuseFailAlloc_4647_;
goto v_reusejp_4642_;
}
v_reusejp_4642_:
{
lean_object* v___x_4644_; 
v___x_4644_ = lean_nat_add(v___x_4596_, v_size_4619_);
if (lean_obj_tag(v_r_4618_) == 0)
{
lean_object* v_size_4645_; 
v_size_4645_ = lean_ctor_get(v_r_4618_, 0);
lean_inc(v_size_4645_);
v___y_4629_ = v___x_4644_;
v___y_4630_ = v___x_4643_;
v___y_4631_ = v_size_4645_;
goto v___jp_4628_;
}
else
{
lean_object* v___x_4646_; 
v___x_4646_ = lean_unsigned_to_nat(0u);
v___y_4629_ = v___x_4644_;
v___y_4630_ = v___x_4643_;
v___y_4631_ = v___x_4646_;
goto v___jp_4628_;
}
}
}
}
}
else
{
lean_object* v___x_4656_; lean_object* v___x_4657_; lean_object* v___x_4658_; lean_object* v___x_4660_; 
lean_del_object(v___x_4452_);
v___x_4656_ = lean_nat_add(v___x_4596_, v_size_4597_);
v___x_4657_ = lean_nat_add(v___x_4656_, v_size_4598_);
lean_dec(v_size_4598_);
v___x_4658_ = lean_nat_add(v___x_4656_, v_size_4614_);
lean_dec(v___x_4656_);
lean_inc_ref(v_l_4449_);
if (v_isShared_4613_ == 0)
{
lean_ctor_set(v___x_4612_, 4, v_l_4601_);
lean_ctor_set(v___x_4612_, 3, v_l_4449_);
lean_ctor_set(v___x_4612_, 2, v_v_4448_);
lean_ctor_set(v___x_4612_, 1, v_k_4447_);
lean_ctor_set(v___x_4612_, 0, v___x_4658_);
v___x_4660_ = v___x_4612_;
goto v_reusejp_4659_;
}
else
{
lean_object* v_reuseFailAlloc_4673_; 
v_reuseFailAlloc_4673_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4673_, 0, v___x_4658_);
lean_ctor_set(v_reuseFailAlloc_4673_, 1, v_k_4447_);
lean_ctor_set(v_reuseFailAlloc_4673_, 2, v_v_4448_);
lean_ctor_set(v_reuseFailAlloc_4673_, 3, v_l_4449_);
lean_ctor_set(v_reuseFailAlloc_4673_, 4, v_l_4601_);
v___x_4660_ = v_reuseFailAlloc_4673_;
goto v_reusejp_4659_;
}
v_reusejp_4659_:
{
lean_object* v___x_4662_; uint8_t v_isShared_4663_; uint8_t v_isSharedCheck_4667_; 
v_isSharedCheck_4667_ = !lean_is_exclusive(v_l_4449_);
if (v_isSharedCheck_4667_ == 0)
{
lean_object* v_unused_4668_; lean_object* v_unused_4669_; lean_object* v_unused_4670_; lean_object* v_unused_4671_; lean_object* v_unused_4672_; 
v_unused_4668_ = lean_ctor_get(v_l_4449_, 4);
lean_dec(v_unused_4668_);
v_unused_4669_ = lean_ctor_get(v_l_4449_, 3);
lean_dec(v_unused_4669_);
v_unused_4670_ = lean_ctor_get(v_l_4449_, 2);
lean_dec(v_unused_4670_);
v_unused_4671_ = lean_ctor_get(v_l_4449_, 1);
lean_dec(v_unused_4671_);
v_unused_4672_ = lean_ctor_get(v_l_4449_, 0);
lean_dec(v_unused_4672_);
v___x_4662_ = v_l_4449_;
v_isShared_4663_ = v_isSharedCheck_4667_;
goto v_resetjp_4661_;
}
else
{
lean_dec(v_l_4449_);
v___x_4662_ = lean_box(0);
v_isShared_4663_ = v_isSharedCheck_4667_;
goto v_resetjp_4661_;
}
v_resetjp_4661_:
{
lean_object* v___x_4665_; 
if (v_isShared_4663_ == 0)
{
lean_ctor_set(v___x_4662_, 4, v_r_4602_);
lean_ctor_set(v___x_4662_, 3, v___x_4660_);
lean_ctor_set(v___x_4662_, 2, v_v_4600_);
lean_ctor_set(v___x_4662_, 1, v_k_4599_);
lean_ctor_set(v___x_4662_, 0, v___x_4657_);
v___x_4665_ = v___x_4662_;
goto v_reusejp_4664_;
}
else
{
lean_object* v_reuseFailAlloc_4666_; 
v_reuseFailAlloc_4666_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4666_, 0, v___x_4657_);
lean_ctor_set(v_reuseFailAlloc_4666_, 1, v_k_4599_);
lean_ctor_set(v_reuseFailAlloc_4666_, 2, v_v_4600_);
lean_ctor_set(v_reuseFailAlloc_4666_, 3, v___x_4660_);
lean_ctor_set(v_reuseFailAlloc_4666_, 4, v_r_4602_);
v___x_4665_ = v_reuseFailAlloc_4666_;
goto v_reusejp_4664_;
}
v_reusejp_4664_:
{
return v___x_4665_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_4680_; 
v_l_4680_ = lean_ctor_get(v_impl_4595_, 3);
lean_inc(v_l_4680_);
if (lean_obj_tag(v_l_4680_) == 0)
{
lean_object* v_r_4681_; lean_object* v_k_4682_; lean_object* v_v_4683_; lean_object* v___x_4685_; uint8_t v_isShared_4686_; uint8_t v_isSharedCheck_4706_; 
v_r_4681_ = lean_ctor_get(v_impl_4595_, 4);
v_k_4682_ = lean_ctor_get(v_impl_4595_, 1);
v_v_4683_ = lean_ctor_get(v_impl_4595_, 2);
v_isSharedCheck_4706_ = !lean_is_exclusive(v_impl_4595_);
if (v_isSharedCheck_4706_ == 0)
{
lean_object* v_unused_4707_; lean_object* v_unused_4708_; 
v_unused_4707_ = lean_ctor_get(v_impl_4595_, 3);
lean_dec(v_unused_4707_);
v_unused_4708_ = lean_ctor_get(v_impl_4595_, 0);
lean_dec(v_unused_4708_);
v___x_4685_ = v_impl_4595_;
v_isShared_4686_ = v_isSharedCheck_4706_;
goto v_resetjp_4684_;
}
else
{
lean_inc(v_r_4681_);
lean_inc(v_v_4683_);
lean_inc(v_k_4682_);
lean_dec(v_impl_4595_);
v___x_4685_ = lean_box(0);
v_isShared_4686_ = v_isSharedCheck_4706_;
goto v_resetjp_4684_;
}
v_resetjp_4684_:
{
lean_object* v_k_4687_; lean_object* v_v_4688_; lean_object* v___x_4690_; uint8_t v_isShared_4691_; uint8_t v_isSharedCheck_4702_; 
v_k_4687_ = lean_ctor_get(v_l_4680_, 1);
v_v_4688_ = lean_ctor_get(v_l_4680_, 2);
v_isSharedCheck_4702_ = !lean_is_exclusive(v_l_4680_);
if (v_isSharedCheck_4702_ == 0)
{
lean_object* v_unused_4703_; lean_object* v_unused_4704_; lean_object* v_unused_4705_; 
v_unused_4703_ = lean_ctor_get(v_l_4680_, 4);
lean_dec(v_unused_4703_);
v_unused_4704_ = lean_ctor_get(v_l_4680_, 3);
lean_dec(v_unused_4704_);
v_unused_4705_ = lean_ctor_get(v_l_4680_, 0);
lean_dec(v_unused_4705_);
v___x_4690_ = v_l_4680_;
v_isShared_4691_ = v_isSharedCheck_4702_;
goto v_resetjp_4689_;
}
else
{
lean_inc(v_v_4688_);
lean_inc(v_k_4687_);
lean_dec(v_l_4680_);
v___x_4690_ = lean_box(0);
v_isShared_4691_ = v_isSharedCheck_4702_;
goto v_resetjp_4689_;
}
v_resetjp_4689_:
{
lean_object* v___x_4692_; lean_object* v___x_4694_; 
v___x_4692_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_4681_, 2);
if (v_isShared_4691_ == 0)
{
lean_ctor_set(v___x_4690_, 4, v_r_4681_);
lean_ctor_set(v___x_4690_, 3, v_r_4681_);
lean_ctor_set(v___x_4690_, 2, v_v_4448_);
lean_ctor_set(v___x_4690_, 1, v_k_4447_);
lean_ctor_set(v___x_4690_, 0, v___x_4596_);
v___x_4694_ = v___x_4690_;
goto v_reusejp_4693_;
}
else
{
lean_object* v_reuseFailAlloc_4701_; 
v_reuseFailAlloc_4701_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4701_, 0, v___x_4596_);
lean_ctor_set(v_reuseFailAlloc_4701_, 1, v_k_4447_);
lean_ctor_set(v_reuseFailAlloc_4701_, 2, v_v_4448_);
lean_ctor_set(v_reuseFailAlloc_4701_, 3, v_r_4681_);
lean_ctor_set(v_reuseFailAlloc_4701_, 4, v_r_4681_);
v___x_4694_ = v_reuseFailAlloc_4701_;
goto v_reusejp_4693_;
}
v_reusejp_4693_:
{
lean_object* v___x_4696_; 
lean_inc(v_r_4681_);
if (v_isShared_4686_ == 0)
{
lean_ctor_set(v___x_4685_, 3, v_r_4681_);
lean_ctor_set(v___x_4685_, 0, v___x_4596_);
v___x_4696_ = v___x_4685_;
goto v_reusejp_4695_;
}
else
{
lean_object* v_reuseFailAlloc_4700_; 
v_reuseFailAlloc_4700_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4700_, 0, v___x_4596_);
lean_ctor_set(v_reuseFailAlloc_4700_, 1, v_k_4682_);
lean_ctor_set(v_reuseFailAlloc_4700_, 2, v_v_4683_);
lean_ctor_set(v_reuseFailAlloc_4700_, 3, v_r_4681_);
lean_ctor_set(v_reuseFailAlloc_4700_, 4, v_r_4681_);
v___x_4696_ = v_reuseFailAlloc_4700_;
goto v_reusejp_4695_;
}
v_reusejp_4695_:
{
lean_object* v___x_4698_; 
if (v_isShared_4453_ == 0)
{
lean_ctor_set(v___x_4452_, 4, v___x_4696_);
lean_ctor_set(v___x_4452_, 3, v___x_4694_);
lean_ctor_set(v___x_4452_, 2, v_v_4688_);
lean_ctor_set(v___x_4452_, 1, v_k_4687_);
lean_ctor_set(v___x_4452_, 0, v___x_4692_);
v___x_4698_ = v___x_4452_;
goto v_reusejp_4697_;
}
else
{
lean_object* v_reuseFailAlloc_4699_; 
v_reuseFailAlloc_4699_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4699_, 0, v___x_4692_);
lean_ctor_set(v_reuseFailAlloc_4699_, 1, v_k_4687_);
lean_ctor_set(v_reuseFailAlloc_4699_, 2, v_v_4688_);
lean_ctor_set(v_reuseFailAlloc_4699_, 3, v___x_4694_);
lean_ctor_set(v_reuseFailAlloc_4699_, 4, v___x_4696_);
v___x_4698_ = v_reuseFailAlloc_4699_;
goto v_reusejp_4697_;
}
v_reusejp_4697_:
{
return v___x_4698_;
}
}
}
}
}
}
else
{
lean_object* v_r_4709_; 
v_r_4709_ = lean_ctor_get(v_impl_4595_, 4);
lean_inc(v_r_4709_);
if (lean_obj_tag(v_r_4709_) == 0)
{
lean_object* v_k_4710_; lean_object* v_v_4711_; lean_object* v___x_4713_; uint8_t v_isShared_4714_; uint8_t v_isSharedCheck_4722_; 
v_k_4710_ = lean_ctor_get(v_impl_4595_, 1);
v_v_4711_ = lean_ctor_get(v_impl_4595_, 2);
v_isSharedCheck_4722_ = !lean_is_exclusive(v_impl_4595_);
if (v_isSharedCheck_4722_ == 0)
{
lean_object* v_unused_4723_; lean_object* v_unused_4724_; lean_object* v_unused_4725_; 
v_unused_4723_ = lean_ctor_get(v_impl_4595_, 4);
lean_dec(v_unused_4723_);
v_unused_4724_ = lean_ctor_get(v_impl_4595_, 3);
lean_dec(v_unused_4724_);
v_unused_4725_ = lean_ctor_get(v_impl_4595_, 0);
lean_dec(v_unused_4725_);
v___x_4713_ = v_impl_4595_;
v_isShared_4714_ = v_isSharedCheck_4722_;
goto v_resetjp_4712_;
}
else
{
lean_inc(v_v_4711_);
lean_inc(v_k_4710_);
lean_dec(v_impl_4595_);
v___x_4713_ = lean_box(0);
v_isShared_4714_ = v_isSharedCheck_4722_;
goto v_resetjp_4712_;
}
v_resetjp_4712_:
{
lean_object* v___x_4715_; lean_object* v___x_4717_; 
v___x_4715_ = lean_unsigned_to_nat(3u);
if (v_isShared_4714_ == 0)
{
lean_ctor_set(v___x_4713_, 4, v_l_4680_);
lean_ctor_set(v___x_4713_, 2, v_v_4448_);
lean_ctor_set(v___x_4713_, 1, v_k_4447_);
lean_ctor_set(v___x_4713_, 0, v___x_4596_);
v___x_4717_ = v___x_4713_;
goto v_reusejp_4716_;
}
else
{
lean_object* v_reuseFailAlloc_4721_; 
v_reuseFailAlloc_4721_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4721_, 0, v___x_4596_);
lean_ctor_set(v_reuseFailAlloc_4721_, 1, v_k_4447_);
lean_ctor_set(v_reuseFailAlloc_4721_, 2, v_v_4448_);
lean_ctor_set(v_reuseFailAlloc_4721_, 3, v_l_4680_);
lean_ctor_set(v_reuseFailAlloc_4721_, 4, v_l_4680_);
v___x_4717_ = v_reuseFailAlloc_4721_;
goto v_reusejp_4716_;
}
v_reusejp_4716_:
{
lean_object* v___x_4719_; 
if (v_isShared_4453_ == 0)
{
lean_ctor_set(v___x_4452_, 4, v_r_4709_);
lean_ctor_set(v___x_4452_, 3, v___x_4717_);
lean_ctor_set(v___x_4452_, 2, v_v_4711_);
lean_ctor_set(v___x_4452_, 1, v_k_4710_);
lean_ctor_set(v___x_4452_, 0, v___x_4715_);
v___x_4719_ = v___x_4452_;
goto v_reusejp_4718_;
}
else
{
lean_object* v_reuseFailAlloc_4720_; 
v_reuseFailAlloc_4720_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4720_, 0, v___x_4715_);
lean_ctor_set(v_reuseFailAlloc_4720_, 1, v_k_4710_);
lean_ctor_set(v_reuseFailAlloc_4720_, 2, v_v_4711_);
lean_ctor_set(v_reuseFailAlloc_4720_, 3, v___x_4717_);
lean_ctor_set(v_reuseFailAlloc_4720_, 4, v_r_4709_);
v___x_4719_ = v_reuseFailAlloc_4720_;
goto v_reusejp_4718_;
}
v_reusejp_4718_:
{
return v___x_4719_;
}
}
}
}
else
{
lean_object* v___x_4726_; lean_object* v___x_4728_; 
v___x_4726_ = lean_unsigned_to_nat(2u);
if (v_isShared_4453_ == 0)
{
lean_ctor_set(v___x_4452_, 4, v_impl_4595_);
lean_ctor_set(v___x_4452_, 3, v_r_4709_);
lean_ctor_set(v___x_4452_, 0, v___x_4726_);
v___x_4728_ = v___x_4452_;
goto v_reusejp_4727_;
}
else
{
lean_object* v_reuseFailAlloc_4729_; 
v_reuseFailAlloc_4729_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4729_, 0, v___x_4726_);
lean_ctor_set(v_reuseFailAlloc_4729_, 1, v_k_4447_);
lean_ctor_set(v_reuseFailAlloc_4729_, 2, v_v_4448_);
lean_ctor_set(v_reuseFailAlloc_4729_, 3, v_r_4709_);
lean_ctor_set(v_reuseFailAlloc_4729_, 4, v_impl_4595_);
v___x_4728_ = v_reuseFailAlloc_4729_;
goto v_reusejp_4727_;
}
v_reusejp_4727_:
{
return v___x_4728_;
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
lean_object* v___x_4731_; lean_object* v___x_4732_; 
v___x_4731_ = lean_unsigned_to_nat(1u);
v___x_4732_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4732_, 0, v___x_4731_);
lean_ctor_set(v___x_4732_, 1, v_k_4443_);
lean_ctor_set(v___x_4732_, 2, v_v_4444_);
lean_ctor_set(v___x_4732_, 3, v_t_4445_);
lean_ctor_set(v___x_4732_, 4, v_t_4445_);
return v___x_4732_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Level_collectMVars_spec__0___redArg(lean_object* v_k_4733_, lean_object* v_t_4734_){
_start:
{
if (lean_obj_tag(v_t_4734_) == 0)
{
lean_object* v_k_4735_; lean_object* v_l_4736_; lean_object* v_r_4737_; uint8_t v___x_4738_; 
v_k_4735_ = lean_ctor_get(v_t_4734_, 1);
v_l_4736_ = lean_ctor_get(v_t_4734_, 3);
v_r_4737_ = lean_ctor_get(v_t_4734_, 4);
v___x_4738_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_4733_, v_k_4735_);
switch(v___x_4738_)
{
case 0:
{
v_t_4734_ = v_l_4736_;
goto _start;
}
case 1:
{
uint8_t v___x_4740_; 
v___x_4740_ = 1;
return v___x_4740_;
}
default: 
{
v_t_4734_ = v_r_4737_;
goto _start;
}
}
}
else
{
uint8_t v___x_4742_; 
v___x_4742_ = 0;
return v___x_4742_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Level_collectMVars_spec__0___redArg___boxed(lean_object* v_k_4743_, lean_object* v_t_4744_){
_start:
{
uint8_t v_res_4745_; lean_object* v_r_4746_; 
v_res_4745_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Level_collectMVars_spec__0___redArg(v_k_4743_, v_t_4744_);
lean_dec(v_t_4744_);
lean_dec(v_k_4743_);
v_r_4746_ = lean_box(v_res_4745_);
return v_r_4746_;
}
}
LEAN_EXPORT lean_object* l_Lean_Level_collectMVars(lean_object* v_u_4747_, lean_object* v_s_4748_){
_start:
{
lean_object* v_u_4750_; lean_object* v_v_4751_; 
switch(lean_obj_tag(v_u_4747_))
{
case 1:
{
lean_object* v_a_4754_; 
v_a_4754_ = lean_ctor_get(v_u_4747_, 0);
lean_inc(v_a_4754_);
lean_dec_ref_known(v_u_4747_, 1);
v_u_4747_ = v_a_4754_;
goto _start;
}
case 2:
{
lean_object* v_a_4756_; lean_object* v_a_4757_; 
v_a_4756_ = lean_ctor_get(v_u_4747_, 0);
lean_inc(v_a_4756_);
v_a_4757_ = lean_ctor_get(v_u_4747_, 1);
lean_inc(v_a_4757_);
lean_dec_ref_known(v_u_4747_, 2);
v_u_4750_ = v_a_4756_;
v_v_4751_ = v_a_4757_;
goto v___jp_4749_;
}
case 3:
{
lean_object* v_a_4758_; lean_object* v_a_4759_; 
v_a_4758_ = lean_ctor_get(v_u_4747_, 0);
lean_inc(v_a_4758_);
v_a_4759_ = lean_ctor_get(v_u_4747_, 1);
lean_inc(v_a_4759_);
lean_dec_ref_known(v_u_4747_, 2);
v_u_4750_ = v_a_4758_;
v_v_4751_ = v_a_4759_;
goto v___jp_4749_;
}
case 5:
{
lean_object* v_a_4760_; uint8_t v___x_4761_; 
v_a_4760_ = lean_ctor_get(v_u_4747_, 0);
lean_inc(v_a_4760_);
lean_dec_ref_known(v_u_4747_, 1);
v___x_4761_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Level_collectMVars_spec__0___redArg(v_a_4760_, v_s_4748_);
if (v___x_4761_ == 0)
{
lean_object* v___x_4762_; lean_object* v___x_4763_; 
v___x_4762_ = lean_box(0);
v___x_4763_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_collectMVars_spec__1___redArg(v_a_4760_, v___x_4762_, v_s_4748_);
return v___x_4763_;
}
else
{
lean_dec(v_a_4760_);
return v_s_4748_;
}
}
default: 
{
lean_dec(v_u_4747_);
return v_s_4748_;
}
}
v___jp_4749_:
{
lean_object* v___x_4752_; 
v___x_4752_ = l_Lean_Level_collectMVars(v_v_4751_, v_s_4748_);
v_u_4747_ = v_u_4750_;
v_s_4748_ = v___x_4752_;
goto _start;
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Level_collectMVars_spec__0(lean_object* v_00_u03b2_4764_, lean_object* v_k_4765_, lean_object* v_t_4766_){
_start:
{
uint8_t v___x_4767_; 
v___x_4767_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Level_collectMVars_spec__0___redArg(v_k_4765_, v_t_4766_);
return v___x_4767_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Level_collectMVars_spec__0___boxed(lean_object* v_00_u03b2_4768_, lean_object* v_k_4769_, lean_object* v_t_4770_){
_start:
{
uint8_t v_res_4771_; lean_object* v_r_4772_; 
v_res_4771_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Level_collectMVars_spec__0(v_00_u03b2_4768_, v_k_4769_, v_t_4770_);
lean_dec(v_t_4770_);
lean_dec(v_k_4769_);
v_r_4772_ = lean_box(v_res_4771_);
return v_r_4772_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_collectMVars_spec__1(lean_object* v_00_u03b2_4773_, lean_object* v_k_4774_, lean_object* v_v_4775_, lean_object* v_t_4776_, lean_object* v_hl_4777_){
_start:
{
lean_object* v___x_4778_; 
v___x_4778_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Level_collectMVars_spec__1___redArg(v_k_4774_, v_v_4775_, v_t_4776_);
return v___x_4778_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_find_x3f_visit(lean_object* v_p_4779_, lean_object* v_u_4780_){
_start:
{
lean_object* v_u_4782_; lean_object* v_v_4783_; lean_object* v___x_4786_; uint8_t v___x_4787_; 
lean_inc_ref(v_p_4779_);
lean_inc(v_u_4780_);
v___x_4786_ = lean_apply_1(v_p_4779_, v_u_4780_);
v___x_4787_ = lean_unbox(v___x_4786_);
if (v___x_4787_ == 0)
{
switch(lean_obj_tag(v_u_4780_))
{
case 1:
{
lean_object* v_a_4788_; 
v_a_4788_ = lean_ctor_get(v_u_4780_, 0);
lean_inc(v_a_4788_);
lean_dec_ref_known(v_u_4780_, 1);
v_u_4780_ = v_a_4788_;
goto _start;
}
case 2:
{
lean_object* v_a_4790_; lean_object* v_a_4791_; 
v_a_4790_ = lean_ctor_get(v_u_4780_, 0);
lean_inc(v_a_4790_);
v_a_4791_ = lean_ctor_get(v_u_4780_, 1);
lean_inc(v_a_4791_);
lean_dec_ref_known(v_u_4780_, 2);
v_u_4782_ = v_a_4790_;
v_v_4783_ = v_a_4791_;
goto v___jp_4781_;
}
case 3:
{
lean_object* v_a_4792_; lean_object* v_a_4793_; 
v_a_4792_ = lean_ctor_get(v_u_4780_, 0);
lean_inc(v_a_4792_);
v_a_4793_ = lean_ctor_get(v_u_4780_, 1);
lean_inc(v_a_4793_);
lean_dec_ref_known(v_u_4780_, 2);
v_u_4782_ = v_a_4792_;
v_v_4783_ = v_a_4793_;
goto v___jp_4781_;
}
default: 
{
lean_object* v___x_4794_; 
lean_dec(v_u_4780_);
lean_dec_ref(v_p_4779_);
v___x_4794_ = lean_box(0);
return v___x_4794_;
}
}
}
else
{
lean_object* v___x_4795_; 
lean_dec_ref(v_p_4779_);
v___x_4795_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4795_, 0, v_u_4780_);
return v___x_4795_;
}
v___jp_4781_:
{
lean_object* v___x_4784_; 
lean_inc_ref(v_p_4779_);
v___x_4784_ = l___private_Lean_Level_0__Lean_Level_find_x3f_visit(v_p_4779_, v_u_4782_);
if (lean_obj_tag(v___x_4784_) == 0)
{
v_u_4780_ = v_v_4783_;
goto _start;
}
else
{
lean_dec(v_v_4783_);
lean_dec_ref(v_p_4779_);
return v___x_4784_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_find_x3f(lean_object* v_u_4796_, lean_object* v_p_4797_){
_start:
{
lean_object* v___x_4798_; 
v___x_4798_ = l___private_Lean_Level_0__Lean_Level_find_x3f_visit(v_p_4797_, v_u_4796_);
return v___x_4798_;
}
}
LEAN_EXPORT uint8_t l_Lean_Level_any(lean_object* v_u_4799_, lean_object* v_p_4800_){
_start:
{
lean_object* v___x_4801_; 
v___x_4801_ = l___private_Lean_Level_0__Lean_Level_find_x3f_visit(v_p_4800_, v_u_4799_);
if (lean_obj_tag(v___x_4801_) == 0)
{
uint8_t v___x_4802_; 
v___x_4802_ = 0;
return v___x_4802_;
}
else
{
uint8_t v___x_4803_; 
lean_dec_ref_known(v___x_4801_, 1);
v___x_4803_ = 1;
return v___x_4803_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Level_any___boxed(lean_object* v_u_4804_, lean_object* v_p_4805_){
_start:
{
uint8_t v_res_4806_; lean_object* v_r_4807_; 
v_res_4806_ = l_Lean_Level_any(v_u_4804_, v_p_4805_);
v_r_4807_ = lean_box(v_res_4806_);
return v_r_4807_;
}
}
LEAN_EXPORT lean_object* l_Lean_Nat_toLevel(lean_object* v_n_4808_){
_start:
{
lean_object* v___x_4809_; 
v___x_4809_ = l_Lean_Level_ofNat(v_n_4808_);
return v___x_4809_;
}
}
LEAN_EXPORT lean_object* l_Lean_Nat_toLevel___boxed(lean_object* v_n_4810_){
_start:
{
lean_object* v_res_4811_; 
v_res_4811_ = l_Lean_Nat_toLevel(v_n_4810_);
lean_dec(v_n_4810_);
return v_res_4811_;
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
