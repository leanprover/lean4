// Lean compiler output
// Module: Lean.Meta.Match.MatchEqsExt
// Imports: public import Lean.Meta.Match.Basic public import Lean.Meta.Match.MatcherInfo import Lean.Meta.Eqns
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
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_nat_to_int(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_Name_reprPrec(lean_object*, lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* l_Std_Format_fill(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_instantiate_level_mvars(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_Meta_Match_Extension_getMatcherInfo_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_registerEnvExtension___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Name_eraseMacroScopes(lean_object*);
uint8_t l_Lean_Meta_isEqnLikeSuffix(lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_List_get_x21Internal___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Level_normalize(lean_object*);
uint8_t l_Lean_Level_isZero(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l___private_Init_Data_List_Impl_0__List_eraseIdxTR_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_Match_instInhabitedMatchEqns_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Match_instInhabitedMatchEqns_default___closed__0 = (const lean_object*)&l_Lean_Meta_Match_instInhabitedMatchEqns_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Match_instInhabitedMatchEqns_default = (const lean_object*)&l_Lean_Meta_Match_instInhabitedMatchEqns_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Match_instInhabitedMatchEqns = (const lean_object*)&l_Lean_Meta_Match_instInhabitedMatchEqns_default___closed__0_value;
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0_spec__0_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0_spec__0___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0_spec__0(lean_object*, lean_object*);
static const lean_string_object l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "#["};
static const lean_object* l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__0 = (const lean_object*)&l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__0_value;
static const lean_string_object l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__1 = (const lean_object*)&l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__1_value;
static const lean_ctor_object l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__1_value)}};
static const lean_object* l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__2 = (const lean_object*)&l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__2_value;
static const lean_ctor_object l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__2_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__3 = (const lean_object*)&l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__3_value;
static const lean_string_object l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__4 = (const lean_object*)&l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__4_value;
static lean_once_cell_t l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__5;
static lean_once_cell_t l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__6;
static const lean_ctor_object l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__0_value)}};
static const lean_object* l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__7 = (const lean_object*)&l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__7_value;
static const lean_ctor_object l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__4_value)}};
static const lean_object* l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__8 = (const lean_object*)&l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__8_value;
static const lean_string_object l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "#[]"};
static const lean_object* l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__9 = (const lean_object*)&l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__9_value;
static const lean_ctor_object l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__9_value)}};
static const lean_object* l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__10 = (const lean_object*)&l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__10_value;
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0(lean_object*);
static const lean_string_object l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "{ "};
static const lean_object* l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__0_value;
static const lean_string_object l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "eqnNames"};
static const lean_object* l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__1_value)}};
static const lean_object* l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__2_value)}};
static const lean_object* l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__3 = (const lean_object*)&l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__3_value;
static const lean_string_object l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__4 = (const lean_object*)&l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__4_value)}};
static const lean_object* l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__5 = (const lean_object*)&l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__5_value;
static const lean_ctor_object l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__3_value),((lean_object*)&l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__5_value)}};
static const lean_object* l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__6 = (const lean_object*)&l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__6_value;
static lean_once_cell_t l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__7;
static const lean_string_object l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " }"};
static const lean_object* l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__8 = (const lean_object*)&l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__8_value;
static lean_once_cell_t l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__9;
static lean_once_cell_t l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__10;
static const lean_ctor_object l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__0_value)}};
static const lean_object* l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__11 = (const lean_object*)&l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__11_value;
static const lean_ctor_object l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__8_value)}};
static const lean_object* l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__12 = (const lean_object*)&l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__12_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Match_instReprMatchEqns_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_instReprMatchEqns_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_instReprMatchEqns_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Match_instReprMatchEqns___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Match_instReprMatchEqns_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Match_instReprMatchEqns___closed__0 = (const lean_object*)&l_Lean_Meta_Match_instReprMatchEqns___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Match_instReprMatchEqns = (const lean_object*)&l_Lean_Meta_Match_instReprMatchEqns___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Match_MatchEqns_size(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_MatchEqns_size___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Match_instInhabitedMatchEqnsExtState_default_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Match_instInhabitedMatchEqnsExtState_default_spec__0___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Match_instInhabitedMatchEqnsExtState_default_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Match_instInhabitedMatchEqnsExtState_default_spec__0___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Match_instInhabitedMatchEqnsExtState_default_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Match_instInhabitedMatchEqnsExtState_default_spec__0___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Match_instInhabitedMatchEqnsExtState_default_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Match_instInhabitedMatchEqnsExtState_default_spec__0___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Match_instInhabitedMatchEqnsExtState_default_spec__0(lean_object*);
static lean_once_cell_t l_Lean_Meta_Match_instInhabitedMatchEqnsExtState_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Match_instInhabitedMatchEqnsExtState_default___closed__0;
static lean_once_cell_t l_Lean_Meta_Match_instInhabitedMatchEqnsExtState_default___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Match_instInhabitedMatchEqnsExtState_default___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Match_instInhabitedMatchEqnsExtState_default;
LEAN_EXPORT lean_object* l_Lean_Meta_Match_instInhabitedMatchEqnsExtState;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___lam__0_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___lam__0_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___closed__0_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___closed__0_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___closed__1_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___closed__1_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___closed__1_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___closed__2_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___closed__2_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___closed__2_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___closed__3_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Match"};
static const lean_object* l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___closed__3_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___closed__3_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___closed__4_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "matchEqnsExt"};
static const lean_object* l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___closed__4_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___closed__4_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___closed__5_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___closed__1_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___closed__5_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___closed__5_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___closed__2_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___closed__5_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___closed__5_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___closed__3_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(63, 134, 186, 123, 61, 240, 95, 75)}};
static const lean_ctor_object l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___closed__5_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___closed__5_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2__value_aux_2),((lean_object*)&l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___closed__4_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(94, 180, 80, 49, 40, 81, 123, 195)}};
static const lean_object* l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___closed__5_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___closed__5_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_matchEqnsExt;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0_spec__2___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_registerMatchEqn___redArg___lam__0(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Match_registerMatchEqn___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Match_registerMatchEqn___redArg___closed__0;
static lean_once_cell_t l_Lean_Meta_Match_registerMatchEqn___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Match_registerMatchEqn___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Match_registerMatchEqn___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_registerMatchEqn___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_registerMatchEqn(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_registerMatchEqn___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0_spec__2(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_registerSplitter___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_registerSplitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_registerSplitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_registerSplitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_registerSplitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_get_match_equations_for(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_getEquationsFor___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_get_match_equation_for(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_getEquationFor___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_get_congr_match_equation_for(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_genMatchCongrEqn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_get_congr_match_equations_for(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_genMatchCongrEqns___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_get_match_splitter_for(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_getSplitterFor___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Match_getSplitter_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Match_getSplitter_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Match_getSplitter_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Match_getSplitter_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateLevelMVars___at___00Lean_Meta_Match_getSplitter_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateLevelMVars___at___00Lean_Meta_Match_getSplitter_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateLevelMVars___at___00Lean_Meta_Match_getSplitter_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateLevelMVars___at___00Lean_Meta_Match_getSplitter_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Match_getSplitter_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Match_getSplitter_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Match_getSplitter_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Match_getSplitter_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0_spec__0_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0_spec__0_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_Match_getSplitter___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 3}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Meta_Match_getSplitter___closed__0 = (const lean_object*)&l_Lean_Meta_Match_getSplitter___closed__0_value;
static const lean_string_object l_Lean_Meta_Match_getSplitter___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "failed to retrieve the splitter of `"};
static const lean_object* l_Lean_Meta_Match_getSplitter___closed__1 = (const lean_object*)&l_Lean_Meta_Match_getSplitter___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Match_getSplitter___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Match_getSplitter___closed__2;
static const lean_string_object l_Lean_Meta_Match_getSplitter___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "` after realization"};
static const lean_object* l_Lean_Meta_Match_getSplitter___closed__3 = (const lean_object*)&l_Lean_Meta_Match_getSplitter___closed__3_value;
static lean_once_cell_t l_Lean_Meta_Match_getSplitter___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Match_getSplitter___closed__4;
static const lean_array_object l_Lean_Meta_Match_getSplitter___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Match_getSplitter___closed__5 = (const lean_object*)&l_Lean_Meta_Match_getSplitter___closed__5_value;
static const lean_string_object l_Lean_Meta_Match_getSplitter___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_Meta_Match_getSplitter___closed__6 = (const lean_object*)&l_Lean_Meta_Match_getSplitter___closed__6_value;
static lean_once_cell_t l_Lean_Meta_Match_getSplitter___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Match_getSplitter___closed__7;
static const lean_string_object l_Lean_Meta_Match_getSplitter___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "` is not a matcher function"};
static const lean_object* l_Lean_Meta_Match_getSplitter___closed__8 = (const lean_object*)&l_Lean_Meta_Match_getSplitter___closed__8_value;
static lean_once_cell_t l_Lean_Meta_Match_getSplitter___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Match_getSplitter___closed__9;
LEAN_EXPORT lean_object* l_Lean_Meta_Match_getSplitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_getSplitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Match_getSplitter_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Match_getSplitter_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0_spec__0_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Match_isMatchEqnTheorem(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_isMatchEqnTheorem___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__1(lean_object* v_a_5_){
_start:
{
lean_object* v___x_6_; 
v___x_6_ = lean_nat_to_int(v_a_5_);
return v___x_6_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0_spec__0_spec__2_spec__3(lean_object* v_x_7_, lean_object* v_x_8_, lean_object* v_x_9_){
_start:
{
if (!lean_is_scalar(v_x_9_))
{
lean_object* v_head_10_; lean_object* v_tail_11_; lean_object* v___x_13_; uint8_t v_isShared_14_; uint8_t v_isSharedCheck_22_; 
v_head_10_ = lean_ctor_get(v_x_9_, 0);
v_tail_11_ = lean_ctor_get(v_x_9_, 1);
v_isSharedCheck_22_ = !lean_is_exclusive(v_x_9_);
if (v_isSharedCheck_22_ == 0)
{
v___x_13_ = v_x_9_;
v_isShared_14_ = v_isSharedCheck_22_;
goto v_resetjp_12_;
}
else
{
lean_inc(v_tail_11_);
lean_inc(v_head_10_);
lean_dec(v_x_9_);
v___x_13_ = lean_box(0);
v_isShared_14_ = v_isSharedCheck_22_;
goto v_resetjp_12_;
}
v_resetjp_12_:
{
lean_object* v___x_16_; 
lean_inc(v_x_7_);
if (v_isShared_14_ == 0)
{
lean_ctor_set_tag(v___x_13_, 5);
lean_ctor_set(v___x_13_, 1, v_x_7_);
lean_ctor_set(v___x_13_, 0, v_x_8_);
v___x_16_ = v___x_13_;
goto v_reusejp_15_;
}
else
{
lean_object* v_reuseFailAlloc_21_; 
v_reuseFailAlloc_21_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_21_, 0, v_x_8_);
lean_ctor_set(v_reuseFailAlloc_21_, 1, v_x_7_);
v___x_16_ = v_reuseFailAlloc_21_;
goto v_reusejp_15_;
}
v_reusejp_15_:
{
lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; 
v___x_17_ = lean_unsigned_to_nat(0u);
v___x_18_ = l_Lean_Name_reprPrec(v_head_10_, v___x_17_);
v___x_19_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_19_, 0, v___x_16_);
lean_ctor_set(v___x_19_, 1, v___x_18_);
v_x_8_ = v___x_19_;
v_x_9_ = v_tail_11_;
goto _start;
}
}
}
else
{
lean_dec(v_x_7_);
return v_x_8_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0_spec__0_spec__2(lean_object* v_x_23_, lean_object* v_x_24_, lean_object* v_x_25_){
_start:
{
if (!lean_is_scalar(v_x_25_))
{
lean_object* v_head_26_; lean_object* v_tail_27_; lean_object* v___x_29_; uint8_t v_isShared_30_; uint8_t v_isSharedCheck_38_; 
v_head_26_ = lean_ctor_get(v_x_25_, 0);
v_tail_27_ = lean_ctor_get(v_x_25_, 1);
v_isSharedCheck_38_ = !lean_is_exclusive(v_x_25_);
if (v_isSharedCheck_38_ == 0)
{
v___x_29_ = v_x_25_;
v_isShared_30_ = v_isSharedCheck_38_;
goto v_resetjp_28_;
}
else
{
lean_inc(v_tail_27_);
lean_inc(v_head_26_);
lean_dec(v_x_25_);
v___x_29_ = lean_box(0);
v_isShared_30_ = v_isSharedCheck_38_;
goto v_resetjp_28_;
}
v_resetjp_28_:
{
lean_object* v___x_32_; 
lean_inc(v_x_23_);
if (v_isShared_30_ == 0)
{
lean_ctor_set_tag(v___x_29_, 5);
lean_ctor_set(v___x_29_, 1, v_x_23_);
lean_ctor_set(v___x_29_, 0, v_x_24_);
v___x_32_ = v___x_29_;
goto v_reusejp_31_;
}
else
{
lean_object* v_reuseFailAlloc_37_; 
v_reuseFailAlloc_37_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_37_, 0, v_x_24_);
lean_ctor_set(v_reuseFailAlloc_37_, 1, v_x_23_);
v___x_32_ = v_reuseFailAlloc_37_;
goto v_reusejp_31_;
}
v_reusejp_31_:
{
lean_object* v___x_33_; lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; 
v___x_33_ = lean_unsigned_to_nat(0u);
v___x_34_ = l_Lean_Name_reprPrec(v_head_26_, v___x_33_);
v___x_35_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_35_, 0, v___x_32_);
lean_ctor_set(v___x_35_, 1, v___x_34_);
v___x_36_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0_spec__0_spec__2_spec__3(v_x_23_, v___x_35_, v_tail_27_);
return v___x_36_;
}
}
}
else
{
lean_dec(v_x_23_);
return v_x_24_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0_spec__0___lam__0(lean_object* v___y_39_){
_start:
{
lean_object* v___x_40_; lean_object* v___x_41_; 
v___x_40_ = lean_unsigned_to_nat(0u);
v___x_41_ = l_Lean_Name_reprPrec(v___y_39_, v___x_40_);
return v___x_41_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0_spec__0(lean_object* v_x_42_, lean_object* v_x_43_){
_start:
{
if (!lean_is_scalar(v_x_42_))
{
lean_object* v_tail_45_; 
v_tail_45_ = lean_ctor_get(v_x_42_, 1);
if (!lean_is_scalar(v_tail_45_))
{
lean_object* v_head_48_; lean_object* v___x_49_; lean_object* v___x_50_; 
lean_inc_ref(v_tail_45_);
v_head_48_ = lean_ctor_get(v_x_42_, 0);
lean_inc(v_head_48_);
lean_dec_ref_known(v_x_42_, 2);
v___x_49_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0_spec__0___lam__0(v_head_48_);
v___x_50_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0_spec__0_spec__2(v_x_43_, v___x_49_, v_tail_45_);
return v___x_50_;
}
else
{
lean_object* v_head_46_; lean_object* v___x_47_; 
lean_dec(v_x_43_);
v_head_46_ = lean_ctor_get(v_x_42_, 0);
lean_inc(v_head_46_);
lean_dec_ref_known(v_x_42_, 2);
v___x_47_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0_spec__0___lam__0(v_head_46_);
return v___x_47_;
}
}
else
{
lean_object* v___x_44_; 
lean_dec(v_x_43_);
v___x_44_ = lean_box(0);
return v___x_44_;
}
}
}
static lean_object* _init_l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__5(void){
_start:
{
lean_object* v___x_59_; lean_object* v___x_60_; 
v___x_59_ = ((lean_object*)(l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__0));
v___x_60_ = lean_string_length(v___x_59_);
return v___x_60_;
}
}
static lean_object* _init_l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__6(void){
_start:
{
lean_object* v___x_61_; lean_object* v___x_62_; 
v___x_61_ = lean_obj_once(&l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__5, &l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__5_once, _init_l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__5);
v___x_62_ = lean_nat_to_int(v___x_61_);
return v___x_62_;
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0(lean_object* v_xs_70_){
_start:
{
lean_object* v___x_71_; lean_object* v___x_72_; uint8_t v___x_73_; 
v___x_71_ = lean_array_get_size(v_xs_70_);
v___x_72_ = lean_unsigned_to_nat(0u);
v___x_73_ = lean_nat_dec_eq(v___x_71_, v___x_72_);
if (v___x_73_ == 0)
{
lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; 
v___x_74_ = lean_array_to_list(v_xs_70_);
v___x_75_ = ((lean_object*)(l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__3));
v___x_76_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0_spec__0(v___x_74_, v___x_75_);
v___x_77_ = lean_obj_once(&l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__6, &l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__6_once, _init_l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__6);
v___x_78_ = ((lean_object*)(l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__7));
v___x_79_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_79_, 0, v___x_78_);
lean_ctor_set(v___x_79_, 1, v___x_76_);
v___x_80_ = ((lean_object*)(l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__8));
v___x_81_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_81_, 0, v___x_79_);
lean_ctor_set(v___x_81_, 1, v___x_80_);
v___x_82_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_82_, 0, v___x_77_);
lean_ctor_set(v___x_82_, 1, v___x_81_);
v___x_83_ = l_Std_Format_fill(v___x_82_);
return v___x_83_;
}
else
{
lean_object* v___x_84_; 
lean_dec_ref(v_xs_70_);
v___x_84_ = ((lean_object*)(l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0___closed__10));
return v___x_84_;
}
}
}
static lean_object* _init_l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_98_; lean_object* v___x_99_; 
v___x_98_ = lean_unsigned_to_nat(12u);
v___x_99_ = lean_nat_to_int(v___x_98_);
return v___x_99_;
}
}
static lean_object* _init_l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__9(void){
_start:
{
lean_object* v___x_101_; lean_object* v___x_102_; 
v___x_101_ = ((lean_object*)(l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__0));
v___x_102_ = lean_string_length(v___x_101_);
return v___x_102_;
}
}
static lean_object* _init_l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__10(void){
_start:
{
lean_object* v___x_103_; lean_object* v___x_104_; 
v___x_103_ = lean_obj_once(&l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__9, &l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__9_once, _init_l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__9);
v___x_104_ = lean_nat_to_int(v___x_103_);
return v___x_104_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_instReprMatchEqns_repr___redArg(lean_object* v_x_109_){
_start:
{
lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; uint8_t v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; 
v___x_110_ = ((lean_object*)(l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__6));
v___x_111_ = lean_obj_once(&l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__7, &l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__7_once, _init_l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__7);
v___x_112_ = l_Array_repr___at___00Lean_Meta_Match_instReprMatchEqns_repr_spec__0(v_x_109_);
v___x_113_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_113_, 0, v___x_111_);
lean_ctor_set(v___x_113_, 1, v___x_112_);
v___x_114_ = 0;
v___x_115_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_115_, 0, v___x_113_);
lean_ctor_set_uint8(v___x_115_, sizeof(void*)*1, v___x_114_);
v___x_116_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_116_, 0, v___x_110_);
lean_ctor_set(v___x_116_, 1, v___x_115_);
v___x_117_ = lean_obj_once(&l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__10, &l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__10_once, _init_l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__10);
v___x_118_ = ((lean_object*)(l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__11));
v___x_119_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_119_, 0, v___x_118_);
lean_ctor_set(v___x_119_, 1, v___x_116_);
v___x_120_ = ((lean_object*)(l_Lean_Meta_Match_instReprMatchEqns_repr___redArg___closed__12));
v___x_121_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_121_, 0, v___x_119_);
lean_ctor_set(v___x_121_, 1, v___x_120_);
v___x_122_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_122_, 0, v___x_117_);
lean_ctor_set(v___x_122_, 1, v___x_121_);
v___x_123_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_123_, 0, v___x_122_);
lean_ctor_set_uint8(v___x_123_, sizeof(void*)*1, v___x_114_);
return v___x_123_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_instReprMatchEqns_repr(lean_object* v_x_124_, lean_object* v_prec_125_){
_start:
{
lean_object* v___x_126_; 
v___x_126_ = l_Lean_Meta_Match_instReprMatchEqns_repr___redArg(v_x_124_);
return v___x_126_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_instReprMatchEqns_repr___boxed(lean_object* v_x_127_, lean_object* v_prec_128_){
_start:
{
lean_object* v_res_129_; 
v_res_129_ = l_Lean_Meta_Match_instReprMatchEqns_repr(v_x_127_, v_prec_128_);
lean_dec(v_prec_128_);
return v_res_129_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_MatchEqns_size(lean_object* v_e_132_){
_start:
{
lean_object* v___x_133_; 
v___x_133_ = lean_array_get_size(v_e_132_);
return v___x_133_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_MatchEqns_size___boxed(lean_object* v_e_134_){
_start:
{
lean_object* v_res_135_; 
v_res_135_ = l_Lean_Meta_Match_MatchEqns_size(v_e_134_);
lean_dec_ref(v_e_134_);
return v_res_135_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Match_instInhabitedMatchEqnsExtState_default_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_136_; 
v___x_136_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_136_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Match_instInhabitedMatchEqnsExtState_default_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_137_; lean_object* v___x_138_; 
v___x_137_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Match_instInhabitedMatchEqnsExtState_default_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Match_instInhabitedMatchEqnsExtState_default_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Match_instInhabitedMatchEqnsExtState_default_spec__0___redArg___closed__0);
v___x_138_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_138_, 0, v___x_137_);
return v___x_138_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Match_instInhabitedMatchEqnsExtState_default_spec__0___redArg(){
_start:
{
lean_object* v___x_140_; 
v___x_140_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Match_instInhabitedMatchEqnsExtState_default_spec__0___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Match_instInhabitedMatchEqnsExtState_default_spec__0___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Match_instInhabitedMatchEqnsExtState_default_spec__0___redArg___closed__1);
return v___x_140_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Match_instInhabitedMatchEqnsExtState_default_spec__0___redArg___boxed(lean_object* v___dummy_141_){
_start:
{
lean_object* v_res_142_; 
v_res_142_ = l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Match_instInhabitedMatchEqnsExtState_default_spec__0___redArg();
return v_res_142_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Match_instInhabitedMatchEqnsExtState_default_spec__0___closed__0(void){
_start:
{
lean_object* v___x_143_; 
v___x_143_ = l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Match_instInhabitedMatchEqnsExtState_default_spec__0___redArg();
return v___x_143_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Match_instInhabitedMatchEqnsExtState_default_spec__0(lean_object* v_00_u03b2_144_){
_start:
{
lean_object* v___x_145_; 
v___x_145_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Match_instInhabitedMatchEqnsExtState_default_spec__0___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Match_instInhabitedMatchEqnsExtState_default_spec__0___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Match_instInhabitedMatchEqnsExtState_default_spec__0___closed__0);
return v___x_145_;
}
}
static lean_object* _init_l_Lean_Meta_Match_instInhabitedMatchEqnsExtState_default___closed__0(void){
_start:
{
lean_object* v___x_146_; lean_object* v___x_147_; 
v___x_146_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Match_instInhabitedMatchEqnsExtState_default_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Match_instInhabitedMatchEqnsExtState_default_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Match_instInhabitedMatchEqnsExtState_default_spec__0___redArg___closed__0);
v___x_147_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_147_, 0, v___x_146_);
return v___x_147_;
}
}
static lean_object* _init_l_Lean_Meta_Match_instInhabitedMatchEqnsExtState_default___closed__1(void){
_start:
{
lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v___x_150_; 
v___x_148_ = lean_obj_once(&l_Lean_Meta_Match_instInhabitedMatchEqnsExtState_default___closed__0, &l_Lean_Meta_Match_instInhabitedMatchEqnsExtState_default___closed__0_once, _init_l_Lean_Meta_Match_instInhabitedMatchEqnsExtState_default___closed__0);
v___x_149_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Match_instInhabitedMatchEqnsExtState_default_spec__0___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Match_instInhabitedMatchEqnsExtState_default_spec__0___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Match_instInhabitedMatchEqnsExtState_default_spec__0___closed__0);
v___x_150_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_150_, 0, v___x_149_);
lean_ctor_set(v___x_150_, 1, v___x_148_);
return v___x_150_;
}
}
static lean_object* _init_l_Lean_Meta_Match_instInhabitedMatchEqnsExtState_default(void){
_start:
{
lean_object* v___x_151_; 
v___x_151_ = lean_obj_once(&l_Lean_Meta_Match_instInhabitedMatchEqnsExtState_default___closed__1, &l_Lean_Meta_Match_instInhabitedMatchEqnsExtState_default___closed__1_once, _init_l_Lean_Meta_Match_instInhabitedMatchEqnsExtState_default___closed__1);
return v___x_151_;
}
}
static lean_object* _init_l_Lean_Meta_Match_instInhabitedMatchEqnsExtState(void){
_start:
{
lean_object* v___x_152_; 
v___x_152_ = l_Lean_Meta_Match_instInhabitedMatchEqnsExtState_default;
return v___x_152_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___lam__0_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2_(lean_object* v___x_153_){
_start:
{
lean_object* v___x_155_; 
v___x_155_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_155_, 0, v___x_153_);
return v___x_155_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___lam__0_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2____boxed(lean_object* v___x_156_, lean_object* v___y_157_){
_start:
{
lean_object* v_res_158_; 
v_res_158_ = l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___lam__0_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2_(v___x_156_);
return v_res_158_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___closed__0_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_159_; lean_object* v___f_160_; 
v___x_159_ = lean_obj_once(&l_Lean_Meta_Match_instInhabitedMatchEqnsExtState_default___closed__1, &l_Lean_Meta_Match_instInhabitedMatchEqnsExtState_default___closed__1_once, _init_l_Lean_Meta_Match_instInhabitedMatchEqnsExtState_default___closed__1);
v___f_160_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___lam__0_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2____boxed), 2, 1);
lean_closure_set(v___f_160_, 0, v___x_159_);
return v___f_160_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_171_; lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; uint8_t v___x_175_; uint8_t v___x_176_; lean_object* v___x_177_; 
v___f_171_ = lean_obj_once(&l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___closed__0_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2_, &l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___closed__0_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___closed__0_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2_);
v___x_172_ = lean_box(0);
v___x_173_ = lean_box(1);
v___x_174_ = ((lean_object*)(l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___closed__5_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2_));
v___x_175_ = 0;
v___x_176_ = 1;
v___x_177_ = l_Lean_registerEnvExtension___redArg(v___f_171_, v___x_172_, v___x_173_, v___x_174_, v___x_175_, v___x_176_);
return v___x_177_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2____boxed(lean_object* v_a_178_){
_start:
{
lean_object* v_res_179_; 
v_res_179_ = l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2_();
return v_res_179_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_x_180_, lean_object* v_x_181_, lean_object* v_x_182_, lean_object* v_x_183_){
_start:
{
lean_object* v_ks_184_; lean_object* v_vs_185_; lean_object* v___x_187_; uint8_t v_isShared_188_; uint8_t v_isSharedCheck_209_; 
v_ks_184_ = lean_ctor_get(v_x_180_, 0);
v_vs_185_ = lean_ctor_get(v_x_180_, 1);
v_isSharedCheck_209_ = !lean_is_exclusive(v_x_180_);
if (v_isSharedCheck_209_ == 0)
{
v___x_187_ = v_x_180_;
v_isShared_188_ = v_isSharedCheck_209_;
goto v_resetjp_186_;
}
else
{
lean_inc(v_vs_185_);
lean_inc(v_ks_184_);
lean_dec(v_x_180_);
v___x_187_ = lean_box(0);
v_isShared_188_ = v_isSharedCheck_209_;
goto v_resetjp_186_;
}
v_resetjp_186_:
{
lean_object* v___x_189_; uint8_t v___x_190_; 
v___x_189_ = lean_array_get_size(v_ks_184_);
v___x_190_ = lean_nat_dec_lt(v_x_181_, v___x_189_);
if (v___x_190_ == 0)
{
lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_194_; 
lean_dec(v_x_181_);
v___x_191_ = lean_array_push(v_ks_184_, v_x_182_);
v___x_192_ = lean_array_push(v_vs_185_, v_x_183_);
if (v_isShared_188_ == 0)
{
lean_ctor_set(v___x_187_, 1, v___x_192_);
lean_ctor_set(v___x_187_, 0, v___x_191_);
v___x_194_ = v___x_187_;
goto v_reusejp_193_;
}
else
{
lean_object* v_reuseFailAlloc_195_; 
v_reuseFailAlloc_195_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_195_, 0, v___x_191_);
lean_ctor_set(v_reuseFailAlloc_195_, 1, v___x_192_);
v___x_194_ = v_reuseFailAlloc_195_;
goto v_reusejp_193_;
}
v_reusejp_193_:
{
return v___x_194_;
}
}
else
{
lean_object* v_k_x27_196_; uint8_t v___x_197_; 
v_k_x27_196_ = lean_array_fget_borrowed(v_ks_184_, v_x_181_);
v___x_197_ = lean_name_eq(v_x_182_, v_k_x27_196_);
if (v___x_197_ == 0)
{
lean_object* v___x_199_; 
if (v_isShared_188_ == 0)
{
v___x_199_ = v___x_187_;
goto v_reusejp_198_;
}
else
{
lean_object* v_reuseFailAlloc_203_; 
v_reuseFailAlloc_203_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_203_, 0, v_ks_184_);
lean_ctor_set(v_reuseFailAlloc_203_, 1, v_vs_185_);
v___x_199_ = v_reuseFailAlloc_203_;
goto v_reusejp_198_;
}
v_reusejp_198_:
{
lean_object* v___x_200_; lean_object* v___x_201_; 
v___x_200_ = lean_unsigned_to_nat(1u);
v___x_201_ = lean_nat_add(v_x_181_, v___x_200_);
lean_dec(v_x_181_);
v_x_180_ = v___x_199_;
v_x_181_ = v___x_201_;
goto _start;
}
}
else
{
lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_207_; 
v___x_204_ = lean_array_fset(v_ks_184_, v_x_181_, v_x_182_);
v___x_205_ = lean_array_fset(v_vs_185_, v_x_181_, v_x_183_);
lean_dec(v_x_181_);
if (v_isShared_188_ == 0)
{
lean_ctor_set(v___x_187_, 1, v___x_205_);
lean_ctor_set(v___x_187_, 0, v___x_204_);
v___x_207_ = v___x_187_;
goto v_reusejp_206_;
}
else
{
lean_object* v_reuseFailAlloc_208_; 
v_reuseFailAlloc_208_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_208_, 0, v___x_204_);
lean_ctor_set(v_reuseFailAlloc_208_, 1, v___x_205_);
v___x_207_ = v_reuseFailAlloc_208_;
goto v_reusejp_206_;
}
v_reusejp_206_:
{
return v___x_207_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0_spec__1___redArg(lean_object* v_n_210_, lean_object* v_k_211_, lean_object* v_v_212_){
_start:
{
lean_object* v___x_213_; lean_object* v___x_214_; 
v___x_213_ = lean_unsigned_to_nat(0u);
v___x_214_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0_spec__1_spec__2___redArg(v_n_210_, v___x_213_, v_k_211_, v_v_212_);
return v___x_214_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_215_; 
v___x_215_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_215_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0___redArg(lean_object* v_x_216_, size_t v_x_217_, size_t v_x_218_, lean_object* v_x_219_, lean_object* v_x_220_){
_start:
{
if (lean_ptr_tag(v_x_216_) == 0)
{
lean_object* v_es_221_; size_t v___x_222_; size_t v___x_223_; lean_object* v_j_224_; lean_object* v___x_225_; uint8_t v___x_226_; 
v_es_221_ = lean_ctor_get(v_x_216_, 0);
v___x_222_ = ((size_t)31ULL);
v___x_223_ = lean_usize_land(v_x_217_, v___x_222_);
v_j_224_ = lean_usize_to_nat(v___x_223_);
v___x_225_ = lean_array_get_size(v_es_221_);
v___x_226_ = lean_nat_dec_lt(v_j_224_, v___x_225_);
if (v___x_226_ == 0)
{
lean_dec(v_j_224_);
lean_dec(v_x_220_);
lean_dec(v_x_219_);
return v_x_216_;
}
else
{
lean_object* v___x_228_; uint8_t v_isShared_229_; uint8_t v_isSharedCheck_266_; 
lean_inc_ref(v_es_221_);
v_isSharedCheck_266_ = !lean_is_exclusive(v_x_216_);
if (v_isSharedCheck_266_ == 0)
{
lean_object* v_unused_267_; 
v_unused_267_ = lean_ctor_get(v_x_216_, 0);
lean_dec(v_unused_267_);
v___x_228_ = v_x_216_;
v_isShared_229_ = v_isSharedCheck_266_;
goto v_resetjp_227_;
}
else
{
lean_dec(v_x_216_);
v___x_228_ = lean_box(0);
v_isShared_229_ = v_isSharedCheck_266_;
goto v_resetjp_227_;
}
v_resetjp_227_:
{
lean_object* v_xs_230_; lean_object* v_v_231_; lean_object* v___x_232_; lean_object* v_xs_x27_233_; lean_object* v___y_235_; 
v_xs_230_ = lean_ensure_exclusive_array(v_es_221_);
v_v_231_ = lean_array_fget_borrowed(v_xs_230_, v_j_224_);
v___x_232_ = lean_box(0);
v_xs_x27_233_ = lean_array_fset_exclusive_no_dec(v_xs_230_, v_j_224_, v___x_232_);
switch(lean_obj_tag(v_v_231_))
{
case 0:
{
lean_object* v_key_240_; lean_object* v_val_241_; lean_object* v___x_243_; uint8_t v_isShared_244_; uint8_t v_isSharedCheck_251_; 
v_key_240_ = lean_ctor_get(v_v_231_, 0);
v_val_241_ = lean_ctor_get(v_v_231_, 1);
v_isSharedCheck_251_ = !lean_is_exclusive(v_v_231_);
if (v_isSharedCheck_251_ == 0)
{
v___x_243_ = v_v_231_;
v_isShared_244_ = v_isSharedCheck_251_;
goto v_resetjp_242_;
}
else
{
lean_inc(v_val_241_);
lean_inc(v_key_240_);
lean_dec(v_v_231_);
v___x_243_ = lean_box(0);
v_isShared_244_ = v_isSharedCheck_251_;
goto v_resetjp_242_;
}
v_resetjp_242_:
{
uint8_t v___x_245_; 
v___x_245_ = lean_name_eq(v_x_219_, v_key_240_);
if (v___x_245_ == 0)
{
lean_object* v___x_246_; lean_object* v___x_247_; 
lean_del_object(v___x_243_);
v___x_246_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_240_, v_val_241_, v_x_219_, v_x_220_);
v___x_247_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_247_, 0, v___x_246_);
v___y_235_ = v___x_247_;
goto v___jp_234_;
}
else
{
lean_object* v___x_249_; 
lean_dec(v_val_241_);
lean_dec(v_key_240_);
if (v_isShared_244_ == 0)
{
lean_ctor_set(v___x_243_, 1, v_x_220_);
lean_ctor_set(v___x_243_, 0, v_x_219_);
v___x_249_ = v___x_243_;
goto v_reusejp_248_;
}
else
{
lean_object* v_reuseFailAlloc_250_; 
v_reuseFailAlloc_250_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_250_, 0, v_x_219_);
lean_ctor_set(v_reuseFailAlloc_250_, 1, v_x_220_);
v___x_249_ = v_reuseFailAlloc_250_;
goto v_reusejp_248_;
}
v_reusejp_248_:
{
v___y_235_ = v___x_249_;
goto v___jp_234_;
}
}
}
}
case 1:
{
lean_object* v_node_252_; lean_object* v___x_254_; uint8_t v_isShared_255_; uint8_t v_isSharedCheck_264_; 
v_node_252_ = lean_ctor_get(v_v_231_, 0);
v_isSharedCheck_264_ = !lean_is_exclusive(v_v_231_);
if (v_isSharedCheck_264_ == 0)
{
v___x_254_ = v_v_231_;
v_isShared_255_ = v_isSharedCheck_264_;
goto v_resetjp_253_;
}
else
{
lean_inc(v_node_252_);
lean_dec(v_v_231_);
v___x_254_ = lean_box(0);
v_isShared_255_ = v_isSharedCheck_264_;
goto v_resetjp_253_;
}
v_resetjp_253_:
{
size_t v___x_256_; size_t v___x_257_; size_t v___x_258_; size_t v___x_259_; lean_object* v___x_260_; lean_object* v___x_262_; 
v___x_256_ = ((size_t)5ULL);
v___x_257_ = lean_usize_shift_right(v_x_217_, v___x_256_);
v___x_258_ = ((size_t)1ULL);
v___x_259_ = lean_usize_add(v_x_218_, v___x_258_);
v___x_260_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0___redArg(v_node_252_, v___x_257_, v___x_259_, v_x_219_, v_x_220_);
if (v_isShared_255_ == 0)
{
lean_ctor_set(v___x_254_, 0, v___x_260_);
v___x_262_ = v___x_254_;
goto v_reusejp_261_;
}
else
{
lean_object* v_reuseFailAlloc_263_; 
v_reuseFailAlloc_263_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_263_, 0, v___x_260_);
v___x_262_ = v_reuseFailAlloc_263_;
goto v_reusejp_261_;
}
v_reusejp_261_:
{
v___y_235_ = v___x_262_;
goto v___jp_234_;
}
}
}
case 2:
{
lean_object* v___x_265_; 
v___x_265_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_265_, 0, v_x_219_);
lean_ctor_set(v___x_265_, 1, v_x_220_);
v___y_235_ = v___x_265_;
goto v___jp_234_;
}
default: LEAN_UNREACHABLE();
}
v___jp_234_:
{
lean_object* v___x_236_; lean_object* v___x_238_; 
v___x_236_ = lean_array_fset(v_xs_x27_233_, v_j_224_, v___y_235_);
lean_dec(v_j_224_);
if (v_isShared_229_ == 0)
{
lean_ctor_set(v___x_228_, 0, v___x_236_);
v___x_238_ = v___x_228_;
goto v_reusejp_237_;
}
else
{
lean_object* v_reuseFailAlloc_239_; 
v_reuseFailAlloc_239_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_239_, 0, v___x_236_);
v___x_238_ = v_reuseFailAlloc_239_;
goto v_reusejp_237_;
}
v_reusejp_237_:
{
return v___x_238_;
}
}
}
}
}
else
{
lean_object* v_ks_268_; lean_object* v_vs_269_; lean_object* v___x_271_; uint8_t v_isShared_272_; uint8_t v_isSharedCheck_287_; 
v_ks_268_ = lean_ctor_get(v_x_216_, 0);
v_vs_269_ = lean_ctor_get(v_x_216_, 1);
v_isSharedCheck_287_ = !lean_is_exclusive(v_x_216_);
if (v_isSharedCheck_287_ == 0)
{
v___x_271_ = v_x_216_;
v_isShared_272_ = v_isSharedCheck_287_;
goto v_resetjp_270_;
}
else
{
lean_inc(v_vs_269_);
lean_inc(v_ks_268_);
lean_dec(v_x_216_);
v___x_271_ = lean_box(0);
v_isShared_272_ = v_isSharedCheck_287_;
goto v_resetjp_270_;
}
v_resetjp_270_:
{
lean_object* v___x_274_; 
if (v_isShared_272_ == 0)
{
v___x_274_ = v___x_271_;
goto v_reusejp_273_;
}
else
{
lean_object* v_reuseFailAlloc_286_; 
v_reuseFailAlloc_286_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_286_, 0, v_ks_268_);
lean_ctor_set(v_reuseFailAlloc_286_, 1, v_vs_269_);
v___x_274_ = v_reuseFailAlloc_286_;
goto v_reusejp_273_;
}
v_reusejp_273_:
{
lean_object* v_newNode_275_; size_t v___x_276_; uint8_t v___x_277_; 
v_newNode_275_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0_spec__1___redArg(v___x_274_, v_x_219_, v_x_220_);
v___x_276_ = ((size_t)7ULL);
v___x_277_ = lean_usize_dec_le(v___x_276_, v_x_218_);
if (v___x_277_ == 0)
{
lean_object* v___x_278_; lean_object* v___x_279_; uint8_t v___x_280_; 
v___x_278_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_275_);
v___x_279_ = lean_unsigned_to_nat(4u);
v___x_280_ = lean_nat_dec_lt(v___x_278_, v___x_279_);
lean_dec(v___x_278_);
if (v___x_280_ == 0)
{
lean_object* v_ks_281_; lean_object* v_vs_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; 
v_ks_281_ = lean_ctor_get(v_newNode_275_, 0);
lean_inc_ref(v_ks_281_);
v_vs_282_ = lean_ctor_get(v_newNode_275_, 1);
lean_inc_ref(v_vs_282_);
lean_dec_ref(v_newNode_275_);
v___x_283_ = lean_unsigned_to_nat(0u);
v___x_284_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0___redArg___closed__0);
v___x_285_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0_spec__2___redArg(v_x_218_, v_ks_281_, v_vs_282_, v___x_283_, v___x_284_);
lean_dec_ref(v_vs_282_);
lean_dec_ref(v_ks_281_);
return v___x_285_;
}
else
{
return v_newNode_275_;
}
}
else
{
return v_newNode_275_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0_spec__2___redArg(size_t v_depth_288_, lean_object* v_keys_289_, lean_object* v_vals_290_, lean_object* v_i_291_, lean_object* v_entries_292_){
_start:
{
lean_object* v___x_293_; uint8_t v___x_294_; 
v___x_293_ = lean_array_get_size(v_keys_289_);
v___x_294_ = lean_nat_dec_lt(v_i_291_, v___x_293_);
if (v___x_294_ == 0)
{
lean_dec(v_i_291_);
return v_entries_292_;
}
else
{
lean_object* v_k_295_; lean_object* v_v_296_; uint64_t v___y_298_; 
v_k_295_ = lean_array_fget_borrowed(v_keys_289_, v_i_291_);
v_v_296_ = lean_array_fget_borrowed(v_vals_290_, v_i_291_);
if (lean_obj_tag(v_k_295_) == 0)
{
uint64_t v___x_309_; 
v___x_309_ = 1723ULL;
v___y_298_ = v___x_309_;
goto v___jp_297_;
}
else
{
uint64_t v_hash_310_; 
v_hash_310_ = lean_ctor_get_uint64(v_k_295_, sizeof(void*)*2);
v___y_298_ = v_hash_310_;
goto v___jp_297_;
}
v___jp_297_:
{
size_t v_h_299_; size_t v___x_300_; lean_object* v___x_301_; size_t v___x_302_; size_t v___x_303_; size_t v___x_304_; size_t v_h_305_; lean_object* v___x_306_; lean_object* v___x_307_; 
v_h_299_ = lean_uint64_to_usize(v___y_298_);
v___x_300_ = ((size_t)5ULL);
v___x_301_ = lean_unsigned_to_nat(1u);
v___x_302_ = ((size_t)1ULL);
v___x_303_ = lean_usize_sub(v_depth_288_, v___x_302_);
v___x_304_ = lean_usize_mul(v___x_300_, v___x_303_);
v_h_305_ = lean_usize_shift_right(v_h_299_, v___x_304_);
v___x_306_ = lean_nat_add(v_i_291_, v___x_301_);
lean_dec(v_i_291_);
lean_inc(v_v_296_);
lean_inc(v_k_295_);
v___x_307_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0___redArg(v_entries_292_, v_h_305_, v_depth_288_, v_k_295_, v_v_296_);
v_i_291_ = v___x_306_;
v_entries_292_ = v___x_307_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_depth_311_, lean_object* v_keys_312_, lean_object* v_vals_313_, lean_object* v_i_314_, lean_object* v_entries_315_){
_start:
{
size_t v_depth_boxed_316_; lean_object* v_res_317_; 
v_depth_boxed_316_ = lean_unbox_usize(v_depth_311_);
lean_dec(v_depth_311_);
v_res_317_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0_spec__2___redArg(v_depth_boxed_316_, v_keys_312_, v_vals_313_, v_i_314_, v_entries_315_);
lean_dec_ref(v_vals_313_);
lean_dec_ref(v_keys_312_);
return v_res_317_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0___redArg___boxed(lean_object* v_x_318_, lean_object* v_x_319_, lean_object* v_x_320_, lean_object* v_x_321_, lean_object* v_x_322_){
_start:
{
size_t v_x_460__boxed_323_; size_t v_x_461__boxed_324_; lean_object* v_res_325_; 
v_x_460__boxed_323_ = lean_unbox_usize(v_x_319_);
lean_dec(v_x_319_);
v_x_461__boxed_324_ = lean_unbox_usize(v_x_320_);
lean_dec(v_x_320_);
v_res_325_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0___redArg(v_x_318_, v_x_460__boxed_323_, v_x_461__boxed_324_, v_x_321_, v_x_322_);
return v_res_325_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0___redArg(lean_object* v_x_326_, lean_object* v_x_327_, lean_object* v_x_328_){
_start:
{
uint64_t v___y_330_; 
if (lean_obj_tag(v_x_327_) == 0)
{
uint64_t v___x_334_; 
v___x_334_ = 1723ULL;
v___y_330_ = v___x_334_;
goto v___jp_329_;
}
else
{
uint64_t v_hash_335_; 
v_hash_335_ = lean_ctor_get_uint64(v_x_327_, sizeof(void*)*2);
v___y_330_ = v_hash_335_;
goto v___jp_329_;
}
v___jp_329_:
{
size_t v___x_331_; size_t v___x_332_; lean_object* v___x_333_; 
v___x_331_ = lean_uint64_to_usize(v___y_330_);
v___x_332_ = ((size_t)1ULL);
v___x_333_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0___redArg(v_x_326_, v___x_331_, v___x_332_, v_x_327_, v_x_328_);
return v___x_333_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_registerMatchEqn___redArg___lam__0(lean_object* v_eqnName_336_, lean_object* v_s_337_){
_start:
{
lean_object* v_eqns_338_; lean_object* v_splitterAltInfos_339_; lean_object* v___x_341_; uint8_t v_isShared_342_; uint8_t v_isSharedCheck_348_; 
v_eqns_338_ = lean_ctor_get(v_s_337_, 0);
v_splitterAltInfos_339_ = lean_ctor_get(v_s_337_, 1);
v_isSharedCheck_348_ = !lean_is_exclusive(v_s_337_);
if (v_isSharedCheck_348_ == 0)
{
v___x_341_ = v_s_337_;
v_isShared_342_ = v_isSharedCheck_348_;
goto v_resetjp_340_;
}
else
{
lean_inc(v_splitterAltInfos_339_);
lean_inc(v_eqns_338_);
lean_dec(v_s_337_);
v___x_341_ = lean_box(0);
v_isShared_342_ = v_isSharedCheck_348_;
goto v_resetjp_340_;
}
v_resetjp_340_:
{
lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___x_346_; 
v___x_343_ = lean_box(0);
v___x_344_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0___redArg(v_eqns_338_, v_eqnName_336_, v___x_343_);
if (v_isShared_342_ == 0)
{
lean_ctor_set(v___x_341_, 0, v___x_344_);
v___x_346_ = v___x_341_;
goto v_reusejp_345_;
}
else
{
lean_object* v_reuseFailAlloc_347_; 
v_reuseFailAlloc_347_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_347_, 0, v___x_344_);
lean_ctor_set(v_reuseFailAlloc_347_, 1, v_splitterAltInfos_339_);
v___x_346_ = v_reuseFailAlloc_347_;
goto v_reusejp_345_;
}
v_reusejp_345_:
{
return v___x_346_;
}
}
}
}
static lean_object* _init_l_Lean_Meta_Match_registerMatchEqn___redArg___closed__0(void){
_start:
{
lean_object* v___x_349_; lean_object* v___x_350_; 
v___x_349_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Match_instInhabitedMatchEqnsExtState_default_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Match_instInhabitedMatchEqnsExtState_default_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Match_instInhabitedMatchEqnsExtState_default_spec__0___redArg___closed__0);
v___x_350_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_350_, 0, v___x_349_);
return v___x_350_;
}
}
static lean_object* _init_l_Lean_Meta_Match_registerMatchEqn___redArg___closed__1(void){
_start:
{
lean_object* v___x_351_; lean_object* v___x_352_; 
v___x_351_ = lean_obj_once(&l_Lean_Meta_Match_registerMatchEqn___redArg___closed__0, &l_Lean_Meta_Match_registerMatchEqn___redArg___closed__0_once, _init_l_Lean_Meta_Match_registerMatchEqn___redArg___closed__0);
v___x_352_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_352_, 0, v___x_351_);
lean_ctor_set(v___x_352_, 1, v___x_351_);
return v___x_352_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_registerMatchEqn___redArg(lean_object* v_eqnName_353_, lean_object* v_a_354_){
_start:
{
lean_object* v___f_356_; lean_object* v___x_357_; lean_object* v_env_358_; lean_object* v_nextMacroScope_359_; lean_object* v_ngen_360_; lean_object* v_auxDeclNGen_361_; lean_object* v_traceState_362_; lean_object* v_recordedDeps_363_; lean_object* v_messages_364_; lean_object* v_infoState_365_; lean_object* v_snapshotTasks_366_; lean_object* v___x_368_; uint8_t v_isShared_369_; uint8_t v_isSharedCheck_382_; 
v___f_356_ = lean_alloc_closure((void*)(l_Lean_Meta_Match_registerMatchEqn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_356_, 0, v_eqnName_353_);
v___x_357_ = lean_st_ref_take(v_a_354_);
v_env_358_ = lean_ctor_get(v___x_357_, 0);
v_nextMacroScope_359_ = lean_ctor_get(v___x_357_, 1);
v_ngen_360_ = lean_ctor_get(v___x_357_, 2);
v_auxDeclNGen_361_ = lean_ctor_get(v___x_357_, 3);
v_traceState_362_ = lean_ctor_get(v___x_357_, 4);
v_recordedDeps_363_ = lean_ctor_get(v___x_357_, 6);
v_messages_364_ = lean_ctor_get(v___x_357_, 7);
v_infoState_365_ = lean_ctor_get(v___x_357_, 8);
v_snapshotTasks_366_ = lean_ctor_get(v___x_357_, 9);
v_isSharedCheck_382_ = !lean_is_exclusive(v___x_357_);
if (v_isSharedCheck_382_ == 0)
{
lean_object* v_unused_383_; 
v_unused_383_ = lean_ctor_get(v___x_357_, 5);
lean_dec(v_unused_383_);
v___x_368_ = v___x_357_;
v_isShared_369_ = v_isSharedCheck_382_;
goto v_resetjp_367_;
}
else
{
lean_inc(v_snapshotTasks_366_);
lean_inc(v_infoState_365_);
lean_inc(v_messages_364_);
lean_inc(v_recordedDeps_363_);
lean_inc(v_traceState_362_);
lean_inc(v_auxDeclNGen_361_);
lean_inc(v_ngen_360_);
lean_inc(v_nextMacroScope_359_);
lean_inc(v_env_358_);
lean_dec(v___x_357_);
v___x_368_ = lean_box(0);
v_isShared_369_ = v_isSharedCheck_382_;
goto v_resetjp_367_;
}
v_resetjp_367_:
{
lean_object* v___x_370_; lean_object* v_asyncMode_371_; lean_object* v___x_372_; lean_object* v___x_373_; uint8_t v___x_374_; lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___x_378_; 
v___x_370_ = l_Lean_Meta_Match_matchEqnsExt;
v_asyncMode_371_ = lean_ctor_get(v___x_370_, 2);
v___x_372_ = lean_box(0);
v___x_373_ = lean_box(0);
v___x_374_ = 1;
v___x_375_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v___x_370_, v_env_358_, v___f_356_, v_asyncMode_371_, v___x_373_, v___x_374_);
v___x_376_ = lean_obj_once(&l_Lean_Meta_Match_registerMatchEqn___redArg___closed__1, &l_Lean_Meta_Match_registerMatchEqn___redArg___closed__1_once, _init_l_Lean_Meta_Match_registerMatchEqn___redArg___closed__1);
if (v_isShared_369_ == 0)
{
lean_ctor_set(v___x_368_, 5, v___x_376_);
lean_ctor_set(v___x_368_, 0, v___x_375_);
v___x_378_ = v___x_368_;
goto v_reusejp_377_;
}
else
{
lean_object* v_reuseFailAlloc_381_; 
v_reuseFailAlloc_381_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_381_, 0, v___x_375_);
lean_ctor_set(v_reuseFailAlloc_381_, 1, v_nextMacroScope_359_);
lean_ctor_set(v_reuseFailAlloc_381_, 2, v_ngen_360_);
lean_ctor_set(v_reuseFailAlloc_381_, 3, v_auxDeclNGen_361_);
lean_ctor_set(v_reuseFailAlloc_381_, 4, v_traceState_362_);
lean_ctor_set(v_reuseFailAlloc_381_, 5, v___x_376_);
lean_ctor_set(v_reuseFailAlloc_381_, 6, v_recordedDeps_363_);
lean_ctor_set(v_reuseFailAlloc_381_, 7, v_messages_364_);
lean_ctor_set(v_reuseFailAlloc_381_, 8, v_infoState_365_);
lean_ctor_set(v_reuseFailAlloc_381_, 9, v_snapshotTasks_366_);
v___x_378_ = v_reuseFailAlloc_381_;
goto v_reusejp_377_;
}
v_reusejp_377_:
{
lean_object* v___x_379_; lean_object* v___x_380_; 
v___x_379_ = lean_st_ref_put(v_a_354_, v___x_378_);
v___x_380_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_380_, 0, v___x_372_);
return v___x_380_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_registerMatchEqn___redArg___boxed(lean_object* v_eqnName_384_, lean_object* v_a_385_, lean_object* v_a_386_){
_start:
{
lean_object* v_res_387_; 
v_res_387_ = l_Lean_Meta_Match_registerMatchEqn___redArg(v_eqnName_384_, v_a_385_);
lean_dec(v_a_385_);
return v_res_387_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_registerMatchEqn(lean_object* v_eqnName_388_, lean_object* v_a_389_, lean_object* v_a_390_){
_start:
{
lean_object* v___x_392_; 
v___x_392_ = l_Lean_Meta_Match_registerMatchEqn___redArg(v_eqnName_388_, v_a_390_);
return v___x_392_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_registerMatchEqn___boxed(lean_object* v_eqnName_393_, lean_object* v_a_394_, lean_object* v_a_395_, lean_object* v_a_396_){
_start:
{
lean_object* v_res_397_; 
v_res_397_ = l_Lean_Meta_Match_registerMatchEqn(v_eqnName_393_, v_a_394_, v_a_395_);
lean_dec(v_a_395_);
lean_dec_ref(v_a_394_);
return v_res_397_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0(lean_object* v_00_u03b2_398_, lean_object* v_x_399_, lean_object* v_x_400_, lean_object* v_x_401_){
_start:
{
lean_object* v___x_402_; 
v___x_402_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0___redArg(v_x_399_, v_x_400_, v_x_401_);
return v___x_402_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0(lean_object* v_00_u03b2_403_, lean_object* v_x_404_, size_t v_x_405_, size_t v_x_406_, lean_object* v_x_407_, lean_object* v_x_408_){
_start:
{
lean_object* v___x_409_; 
v___x_409_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0___redArg(v_x_404_, v_x_405_, v_x_406_, v_x_407_, v_x_408_);
return v___x_409_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0___boxed(lean_object* v_00_u03b2_410_, lean_object* v_x_411_, lean_object* v_x_412_, lean_object* v_x_413_, lean_object* v_x_414_, lean_object* v_x_415_){
_start:
{
size_t v_x_719__boxed_416_; size_t v_x_720__boxed_417_; lean_object* v_res_418_; 
v_x_719__boxed_416_ = lean_unbox_usize(v_x_412_);
lean_dec(v_x_412_);
v_x_720__boxed_417_ = lean_unbox_usize(v_x_413_);
lean_dec(v_x_413_);
v_res_418_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0(v_00_u03b2_410_, v_x_411_, v_x_719__boxed_416_, v_x_720__boxed_417_, v_x_414_, v_x_415_);
return v_res_418_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_419_, lean_object* v_n_420_, lean_object* v_k_421_, lean_object* v_v_422_){
_start:
{
lean_object* v___x_423_; 
v___x_423_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0_spec__1___redArg(v_n_420_, v_k_421_, v_v_422_);
return v___x_423_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_424_, size_t v_depth_425_, lean_object* v_keys_426_, lean_object* v_vals_427_, lean_object* v_heq_428_, lean_object* v_i_429_, lean_object* v_entries_430_){
_start:
{
lean_object* v___x_431_; 
v___x_431_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0_spec__2___redArg(v_depth_425_, v_keys_426_, v_vals_427_, v_i_429_, v_entries_430_);
return v___x_431_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_432_, lean_object* v_depth_433_, lean_object* v_keys_434_, lean_object* v_vals_435_, lean_object* v_heq_436_, lean_object* v_i_437_, lean_object* v_entries_438_){
_start:
{
size_t v_depth_boxed_439_; lean_object* v_res_440_; 
v_depth_boxed_439_ = lean_unbox_usize(v_depth_433_);
lean_dec(v_depth_433_);
v_res_440_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0_spec__2(v_00_u03b2_432_, v_depth_boxed_439_, v_keys_434_, v_vals_435_, v_heq_436_, v_i_437_, v_entries_438_);
lean_dec_ref(v_vals_435_);
lean_dec_ref(v_keys_434_);
return v_res_440_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_441_, lean_object* v_x_442_, lean_object* v_x_443_, lean_object* v_x_444_, lean_object* v_x_445_){
_start:
{
lean_object* v___x_446_; 
v___x_446_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0_spec__1_spec__2___redArg(v_x_442_, v_x_443_, v_x_444_, v_x_445_);
return v___x_446_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_registerSplitter___redArg___lam__0(lean_object* v_splitterName_447_, lean_object* v_altInfos_448_, lean_object* v_s_449_){
_start:
{
lean_object* v_eqns_450_; lean_object* v_splitterAltInfos_451_; lean_object* v___x_453_; uint8_t v_isShared_454_; uint8_t v_isSharedCheck_459_; 
v_eqns_450_ = lean_ctor_get(v_s_449_, 0);
v_splitterAltInfos_451_ = lean_ctor_get(v_s_449_, 1);
v_isSharedCheck_459_ = !lean_is_exclusive(v_s_449_);
if (v_isSharedCheck_459_ == 0)
{
v___x_453_ = v_s_449_;
v_isShared_454_ = v_isSharedCheck_459_;
goto v_resetjp_452_;
}
else
{
lean_inc(v_splitterAltInfos_451_);
lean_inc(v_eqns_450_);
lean_dec(v_s_449_);
v___x_453_ = lean_box(0);
v_isShared_454_ = v_isSharedCheck_459_;
goto v_resetjp_452_;
}
v_resetjp_452_:
{
lean_object* v___x_455_; lean_object* v___x_457_; 
v___x_455_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0___redArg(v_splitterAltInfos_451_, v_splitterName_447_, v_altInfos_448_);
if (v_isShared_454_ == 0)
{
lean_ctor_set(v___x_453_, 1, v___x_455_);
v___x_457_ = v___x_453_;
goto v_reusejp_456_;
}
else
{
lean_object* v_reuseFailAlloc_458_; 
v_reuseFailAlloc_458_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_458_, 0, v_eqns_450_);
lean_ctor_set(v_reuseFailAlloc_458_, 1, v___x_455_);
v___x_457_ = v_reuseFailAlloc_458_;
goto v_reusejp_456_;
}
v_reusejp_456_:
{
return v___x_457_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_registerSplitter___redArg(lean_object* v_splitterName_460_, lean_object* v_altInfos_461_, lean_object* v_a_462_){
_start:
{
lean_object* v___f_464_; lean_object* v___x_465_; lean_object* v_env_466_; lean_object* v_nextMacroScope_467_; lean_object* v_ngen_468_; lean_object* v_auxDeclNGen_469_; lean_object* v_traceState_470_; lean_object* v_recordedDeps_471_; lean_object* v_messages_472_; lean_object* v_infoState_473_; lean_object* v_snapshotTasks_474_; lean_object* v___x_476_; uint8_t v_isShared_477_; uint8_t v_isSharedCheck_490_; 
v___f_464_ = lean_alloc_closure((void*)(l_Lean_Meta_Match_registerSplitter___redArg___lam__0), 3, 2);
lean_closure_set(v___f_464_, 0, v_splitterName_460_);
lean_closure_set(v___f_464_, 1, v_altInfos_461_);
v___x_465_ = lean_st_ref_take(v_a_462_);
v_env_466_ = lean_ctor_get(v___x_465_, 0);
v_nextMacroScope_467_ = lean_ctor_get(v___x_465_, 1);
v_ngen_468_ = lean_ctor_get(v___x_465_, 2);
v_auxDeclNGen_469_ = lean_ctor_get(v___x_465_, 3);
v_traceState_470_ = lean_ctor_get(v___x_465_, 4);
v_recordedDeps_471_ = lean_ctor_get(v___x_465_, 6);
v_messages_472_ = lean_ctor_get(v___x_465_, 7);
v_infoState_473_ = lean_ctor_get(v___x_465_, 8);
v_snapshotTasks_474_ = lean_ctor_get(v___x_465_, 9);
v_isSharedCheck_490_ = !lean_is_exclusive(v___x_465_);
if (v_isSharedCheck_490_ == 0)
{
lean_object* v_unused_491_; 
v_unused_491_ = lean_ctor_get(v___x_465_, 5);
lean_dec(v_unused_491_);
v___x_476_ = v___x_465_;
v_isShared_477_ = v_isSharedCheck_490_;
goto v_resetjp_475_;
}
else
{
lean_inc(v_snapshotTasks_474_);
lean_inc(v_infoState_473_);
lean_inc(v_messages_472_);
lean_inc(v_recordedDeps_471_);
lean_inc(v_traceState_470_);
lean_inc(v_auxDeclNGen_469_);
lean_inc(v_ngen_468_);
lean_inc(v_nextMacroScope_467_);
lean_inc(v_env_466_);
lean_dec(v___x_465_);
v___x_476_ = lean_box(0);
v_isShared_477_ = v_isSharedCheck_490_;
goto v_resetjp_475_;
}
v_resetjp_475_:
{
lean_object* v___x_478_; lean_object* v_asyncMode_479_; lean_object* v___x_480_; lean_object* v___x_481_; uint8_t v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_486_; 
v___x_478_ = l_Lean_Meta_Match_matchEqnsExt;
v_asyncMode_479_ = lean_ctor_get(v___x_478_, 2);
v___x_480_ = lean_box(0);
v___x_481_ = lean_box(0);
v___x_482_ = 1;
v___x_483_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v___x_478_, v_env_466_, v___f_464_, v_asyncMode_479_, v___x_481_, v___x_482_);
v___x_484_ = lean_obj_once(&l_Lean_Meta_Match_registerMatchEqn___redArg___closed__1, &l_Lean_Meta_Match_registerMatchEqn___redArg___closed__1_once, _init_l_Lean_Meta_Match_registerMatchEqn___redArg___closed__1);
if (v_isShared_477_ == 0)
{
lean_ctor_set(v___x_476_, 5, v___x_484_);
lean_ctor_set(v___x_476_, 0, v___x_483_);
v___x_486_ = v___x_476_;
goto v_reusejp_485_;
}
else
{
lean_object* v_reuseFailAlloc_489_; 
v_reuseFailAlloc_489_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_489_, 0, v___x_483_);
lean_ctor_set(v_reuseFailAlloc_489_, 1, v_nextMacroScope_467_);
lean_ctor_set(v_reuseFailAlloc_489_, 2, v_ngen_468_);
lean_ctor_set(v_reuseFailAlloc_489_, 3, v_auxDeclNGen_469_);
lean_ctor_set(v_reuseFailAlloc_489_, 4, v_traceState_470_);
lean_ctor_set(v_reuseFailAlloc_489_, 5, v___x_484_);
lean_ctor_set(v_reuseFailAlloc_489_, 6, v_recordedDeps_471_);
lean_ctor_set(v_reuseFailAlloc_489_, 7, v_messages_472_);
lean_ctor_set(v_reuseFailAlloc_489_, 8, v_infoState_473_);
lean_ctor_set(v_reuseFailAlloc_489_, 9, v_snapshotTasks_474_);
v___x_486_ = v_reuseFailAlloc_489_;
goto v_reusejp_485_;
}
v_reusejp_485_:
{
lean_object* v___x_487_; lean_object* v___x_488_; 
v___x_487_ = lean_st_ref_put(v_a_462_, v___x_486_);
v___x_488_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_488_, 0, v___x_480_);
return v___x_488_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_registerSplitter___redArg___boxed(lean_object* v_splitterName_492_, lean_object* v_altInfos_493_, lean_object* v_a_494_, lean_object* v_a_495_){
_start:
{
lean_object* v_res_496_; 
v_res_496_ = l_Lean_Meta_Match_registerSplitter___redArg(v_splitterName_492_, v_altInfos_493_, v_a_494_);
lean_dec(v_a_494_);
return v_res_496_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_registerSplitter(lean_object* v_splitterName_497_, lean_object* v_altInfos_498_, lean_object* v_a_499_, lean_object* v_a_500_){
_start:
{
lean_object* v___x_502_; 
v___x_502_ = l_Lean_Meta_Match_registerSplitter___redArg(v_splitterName_497_, v_altInfos_498_, v_a_500_);
return v___x_502_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_registerSplitter___boxed(lean_object* v_splitterName_503_, lean_object* v_altInfos_504_, lean_object* v_a_505_, lean_object* v_a_506_, lean_object* v_a_507_){
_start:
{
lean_object* v_res_508_; 
v_res_508_ = l_Lean_Meta_Match_registerSplitter(v_splitterName_503_, v_altInfos_504_, v_a_505_, v_a_506_);
lean_dec(v_a_506_);
lean_dec_ref(v_a_505_);
return v_res_508_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_getEquationsFor___boxed(lean_object* v_matchDeclName_515_, lean_object* v_a_516_, lean_object* v_a_517_, lean_object* v_a_518_, lean_object* v_a_519_, lean_object* v_a_00___x40___internal___hyg_520_){
_start:
{
lean_object* v_res_521_; 
v_res_521_ = lean_get_match_equations_for(v_matchDeclName_515_, v_a_516_, v_a_517_, v_a_518_, v_a_519_);
lean_dec(v_a_519_);
lean_dec_ref(v_a_518_);
lean_dec(v_a_517_);
lean_dec_ref(v_a_516_);
return v_res_521_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_getEquationFor___boxed(lean_object* v_matchDeclName_529_, lean_object* v_altIdx_530_, lean_object* v_a_531_, lean_object* v_a_532_, lean_object* v_a_533_, lean_object* v_a_534_, lean_object* v_a_00___x40___internal___hyg_535_){
_start:
{
lean_object* v_res_536_; 
v_res_536_ = lean_get_match_equation_for(v_matchDeclName_529_, v_altIdx_530_, v_a_531_, v_a_532_, v_a_533_, v_a_534_);
lean_dec(v_a_534_);
lean_dec_ref(v_a_533_);
lean_dec(v_a_532_);
lean_dec_ref(v_a_531_);
return v_res_536_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_genMatchCongrEqn___boxed(lean_object* v_matchDeclName_544_, lean_object* v_altIdx_545_, lean_object* v_a_546_, lean_object* v_a_547_, lean_object* v_a_548_, lean_object* v_a_549_, lean_object* v_a_00___x40___internal___hyg_550_){
_start:
{
lean_object* v_res_551_; 
v_res_551_ = lean_get_congr_match_equation_for(v_matchDeclName_544_, v_altIdx_545_, v_a_546_, v_a_547_, v_a_548_, v_a_549_);
lean_dec(v_a_549_);
lean_dec_ref(v_a_548_);
lean_dec(v_a_547_);
lean_dec_ref(v_a_546_);
return v_res_551_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_genMatchCongrEqns___boxed(lean_object* v_matchDeclName_558_, lean_object* v_a_559_, lean_object* v_a_560_, lean_object* v_a_561_, lean_object* v_a_562_, lean_object* v_a_00___x40___internal___hyg_563_){
_start:
{
lean_object* v_res_564_; 
v_res_564_ = lean_get_congr_match_equations_for(v_matchDeclName_558_, v_a_559_, v_a_560_, v_a_561_, v_a_562_);
lean_dec(v_a_562_);
lean_dec_ref(v_a_561_);
lean_dec(v_a_560_);
lean_dec_ref(v_a_559_);
return v_res_564_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_getSplitterFor___boxed(lean_object* v_matchDeclName_572_, lean_object* v_prop_573_, lean_object* v_a_574_, lean_object* v_a_575_, lean_object* v_a_576_, lean_object* v_a_577_, lean_object* v_a_00___x40___internal___hyg_578_){
_start:
{
uint8_t v_prop_boxed_579_; lean_object* v_res_580_; 
v_prop_boxed_579_ = lean_unbox(v_prop_573_);
v_res_580_ = lean_get_match_splitter_for(v_matchDeclName_572_, v_prop_boxed_579_, v_a_574_, v_a_575_, v_a_576_, v_a_577_);
lean_dec(v_a_577_);
lean_dec_ref(v_a_576_);
lean_dec(v_a_575_);
lean_dec_ref(v_a_574_);
return v_res_580_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Match_getSplitter_spec__2___redArg(lean_object* v_declName_581_, lean_object* v___y_582_){
_start:
{
lean_object* v___x_584_; lean_object* v_env_585_; lean_object* v___x_586_; lean_object* v___x_587_; 
v___x_584_ = lean_st_ref_get(v___y_582_);
v_env_585_ = lean_ctor_get(v___x_584_, 0);
lean_inc_ref(v_env_585_);
lean_dec(v___x_584_);
v___x_586_ = l_Lean_Meta_Match_Extension_getMatcherInfo_x3f(v_env_585_, v_declName_581_);
lean_dec_ref(v_env_585_);
v___x_587_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_587_, 0, v___x_586_);
return v___x_587_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Match_getSplitter_spec__2___redArg___boxed(lean_object* v_declName_588_, lean_object* v___y_589_, lean_object* v___y_590_){
_start:
{
lean_object* v_res_591_; 
v_res_591_ = l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Match_getSplitter_spec__2___redArg(v_declName_588_, v___y_589_);
lean_dec(v___y_589_);
return v_res_591_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Match_getSplitter_spec__2(lean_object* v_declName_592_, lean_object* v___y_593_, lean_object* v___y_594_, lean_object* v___y_595_, lean_object* v___y_596_){
_start:
{
lean_object* v___x_598_; 
v___x_598_ = l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Match_getSplitter_spec__2___redArg(v_declName_592_, v___y_596_);
return v___x_598_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Match_getSplitter_spec__2___boxed(lean_object* v_declName_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_, lean_object* v___y_604_){
_start:
{
lean_object* v_res_605_; 
v_res_605_ = l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Match_getSplitter_spec__2(v_declName_599_, v___y_600_, v___y_601_, v___y_602_, v___y_603_);
lean_dec(v___y_603_);
lean_dec_ref(v___y_602_);
lean_dec(v___y_601_);
lean_dec_ref(v___y_600_);
return v_res_605_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateLevelMVars___at___00Lean_Meta_Match_getSplitter_spec__3___redArg(lean_object* v_l_606_, lean_object* v___y_607_){
_start:
{
lean_object* v___x_609_; lean_object* v_mctx_610_; lean_object* v___x_611_; lean_object* v_fst_612_; lean_object* v_snd_613_; lean_object* v___x_614_; lean_object* v_cache_615_; lean_object* v_zetaDeltaFVarIds_616_; lean_object* v_postponed_617_; lean_object* v_diag_618_; lean_object* v___x_620_; uint8_t v_isShared_621_; uint8_t v_isSharedCheck_627_; 
v___x_609_ = lean_st_ref_get(v___y_607_);
v_mctx_610_ = lean_ctor_get(v___x_609_, 0);
lean_inc_ref(v_mctx_610_);
lean_dec(v___x_609_);
v___x_611_ = lean_instantiate_level_mvars(v_mctx_610_, v_l_606_);
v_fst_612_ = lean_ctor_get(v___x_611_, 0);
lean_inc(v_fst_612_);
v_snd_613_ = lean_ctor_get(v___x_611_, 1);
lean_inc(v_snd_613_);
lean_dec_ref(v___x_611_);
v___x_614_ = lean_st_ref_take(v___y_607_);
v_cache_615_ = lean_ctor_get(v___x_614_, 1);
v_zetaDeltaFVarIds_616_ = lean_ctor_get(v___x_614_, 2);
v_postponed_617_ = lean_ctor_get(v___x_614_, 3);
v_diag_618_ = lean_ctor_get(v___x_614_, 4);
v_isSharedCheck_627_ = !lean_is_exclusive(v___x_614_);
if (v_isSharedCheck_627_ == 0)
{
lean_object* v_unused_628_; 
v_unused_628_ = lean_ctor_get(v___x_614_, 0);
lean_dec(v_unused_628_);
v___x_620_ = v___x_614_;
v_isShared_621_ = v_isSharedCheck_627_;
goto v_resetjp_619_;
}
else
{
lean_inc(v_diag_618_);
lean_inc(v_postponed_617_);
lean_inc(v_zetaDeltaFVarIds_616_);
lean_inc(v_cache_615_);
lean_dec(v___x_614_);
v___x_620_ = lean_box(0);
v_isShared_621_ = v_isSharedCheck_627_;
goto v_resetjp_619_;
}
v_resetjp_619_:
{
lean_object* v___x_623_; 
if (v_isShared_621_ == 0)
{
lean_ctor_set(v___x_620_, 0, v_fst_612_);
v___x_623_ = v___x_620_;
goto v_reusejp_622_;
}
else
{
lean_object* v_reuseFailAlloc_626_; 
v_reuseFailAlloc_626_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_626_, 0, v_fst_612_);
lean_ctor_set(v_reuseFailAlloc_626_, 1, v_cache_615_);
lean_ctor_set(v_reuseFailAlloc_626_, 2, v_zetaDeltaFVarIds_616_);
lean_ctor_set(v_reuseFailAlloc_626_, 3, v_postponed_617_);
lean_ctor_set(v_reuseFailAlloc_626_, 4, v_diag_618_);
v___x_623_ = v_reuseFailAlloc_626_;
goto v_reusejp_622_;
}
v_reusejp_622_:
{
lean_object* v___x_624_; lean_object* v___x_625_; 
v___x_624_ = lean_st_ref_put(v___y_607_, v___x_623_);
v___x_625_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_625_, 0, v_snd_613_);
return v___x_625_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateLevelMVars___at___00Lean_Meta_Match_getSplitter_spec__3___redArg___boxed(lean_object* v_l_629_, lean_object* v___y_630_, lean_object* v___y_631_){
_start:
{
lean_object* v_res_632_; 
v_res_632_ = l_Lean_instantiateLevelMVars___at___00Lean_Meta_Match_getSplitter_spec__3___redArg(v_l_629_, v___y_630_);
lean_dec(v___y_630_);
return v_res_632_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateLevelMVars___at___00Lean_Meta_Match_getSplitter_spec__3(lean_object* v_l_633_, lean_object* v___y_634_, lean_object* v___y_635_, lean_object* v___y_636_, lean_object* v___y_637_){
_start:
{
lean_object* v___x_639_; 
v___x_639_ = l_Lean_instantiateLevelMVars___at___00Lean_Meta_Match_getSplitter_spec__3___redArg(v_l_633_, v___y_635_);
return v___x_639_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateLevelMVars___at___00Lean_Meta_Match_getSplitter_spec__3___boxed(lean_object* v_l_640_, lean_object* v___y_641_, lean_object* v___y_642_, lean_object* v___y_643_, lean_object* v___y_644_, lean_object* v___y_645_){
_start:
{
lean_object* v_res_646_; 
v_res_646_ = l_Lean_instantiateLevelMVars___at___00Lean_Meta_Match_getSplitter_spec__3(v_l_640_, v___y_641_, v___y_642_, v___y_643_, v___y_644_);
lean_dec(v___y_644_);
lean_dec_ref(v___y_643_);
lean_dec(v___y_642_);
lean_dec_ref(v___y_641_);
return v_res_646_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Match_getSplitter_spec__1_spec__2(lean_object* v_msgData_647_, lean_object* v___y_648_, lean_object* v___y_649_, lean_object* v___y_650_, lean_object* v___y_651_){
_start:
{
lean_object* v___x_653_; lean_object* v_env_654_; uint8_t v___x_655_; lean_object* v_env_656_; lean_object* v___x_657_; lean_object* v_toCold_658_; lean_object* v_mctx_659_; lean_object* v_lctx_660_; lean_object* v_options_661_; lean_object* v___x_662_; lean_object* v___x_663_; lean_object* v___x_664_; 
v___x_653_ = lean_st_ref_get(v___y_651_);
v_env_654_ = lean_ctor_get(v___x_653_, 0);
lean_inc_ref(v_env_654_);
lean_dec(v___x_653_);
v___x_655_ = 0;
v_env_656_ = l_Lean_Environment_setRecordingDeps(v_env_654_, v___x_655_);
v___x_657_ = lean_st_ref_get(v___y_649_);
v_toCold_658_ = lean_ctor_get(v___y_650_, 0);
v_mctx_659_ = lean_ctor_get(v___x_657_, 0);
lean_inc_ref(v_mctx_659_);
lean_dec(v___x_657_);
v_lctx_660_ = lean_ctor_get(v___y_648_, 2);
v_options_661_ = lean_ctor_get(v_toCold_658_, 2);
lean_inc_ref(v_options_661_);
lean_inc_ref(v_lctx_660_);
v___x_662_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_662_, 0, v_env_656_);
lean_ctor_set(v___x_662_, 1, v_mctx_659_);
lean_ctor_set(v___x_662_, 2, v_lctx_660_);
lean_ctor_set(v___x_662_, 3, v_options_661_);
v___x_663_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_663_, 0, v___x_662_);
lean_ctor_set(v___x_663_, 1, v_msgData_647_);
v___x_664_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_664_, 0, v___x_663_);
return v___x_664_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Match_getSplitter_spec__1_spec__2___boxed(lean_object* v_msgData_665_, lean_object* v___y_666_, lean_object* v___y_667_, lean_object* v___y_668_, lean_object* v___y_669_, lean_object* v___y_670_){
_start:
{
lean_object* v_res_671_; 
v_res_671_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Match_getSplitter_spec__1_spec__2(v_msgData_665_, v___y_666_, v___y_667_, v___y_668_, v___y_669_);
lean_dec(v___y_669_);
lean_dec_ref(v___y_668_);
lean_dec(v___y_667_);
lean_dec_ref(v___y_666_);
return v_res_671_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Match_getSplitter_spec__1___redArg(lean_object* v_msg_672_, lean_object* v___y_673_, lean_object* v___y_674_, lean_object* v___y_675_, lean_object* v___y_676_){
_start:
{
lean_object* v_ref_678_; lean_object* v___x_679_; lean_object* v_a_680_; lean_object* v___x_682_; uint8_t v_isShared_683_; uint8_t v_isSharedCheck_688_; 
v_ref_678_ = lean_ctor_get(v___y_675_, 2);
v___x_679_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Match_getSplitter_spec__1_spec__2(v_msg_672_, v___y_673_, v___y_674_, v___y_675_, v___y_676_);
v_a_680_ = lean_ctor_get(v___x_679_, 0);
v_isSharedCheck_688_ = !lean_is_exclusive(v___x_679_);
if (v_isSharedCheck_688_ == 0)
{
v___x_682_ = v___x_679_;
v_isShared_683_ = v_isSharedCheck_688_;
goto v_resetjp_681_;
}
else
{
lean_inc(v_a_680_);
lean_dec(v___x_679_);
v___x_682_ = lean_box(0);
v_isShared_683_ = v_isSharedCheck_688_;
goto v_resetjp_681_;
}
v_resetjp_681_:
{
lean_object* v___x_684_; lean_object* v___x_686_; 
lean_inc(v_ref_678_);
v___x_684_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_684_, 0, v_ref_678_);
lean_ctor_set(v___x_684_, 1, v_a_680_);
if (v_isShared_683_ == 0)
{
lean_ctor_set_tag(v___x_682_, 1);
lean_ctor_set(v___x_682_, 0, v___x_684_);
v___x_686_ = v___x_682_;
goto v_reusejp_685_;
}
else
{
lean_object* v_reuseFailAlloc_687_; 
v_reuseFailAlloc_687_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_687_, 0, v___x_684_);
v___x_686_ = v_reuseFailAlloc_687_;
goto v_reusejp_685_;
}
v_reusejp_685_:
{
return v___x_686_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Match_getSplitter_spec__1___redArg___boxed(lean_object* v_msg_689_, lean_object* v___y_690_, lean_object* v___y_691_, lean_object* v___y_692_, lean_object* v___y_693_, lean_object* v___y_694_){
_start:
{
lean_object* v_res_695_; 
v_res_695_ = l_Lean_throwError___at___00Lean_Meta_Match_getSplitter_spec__1___redArg(v_msg_689_, v___y_690_, v___y_691_, v___y_692_, v___y_693_);
lean_dec(v___y_693_);
lean_dec_ref(v___y_692_);
lean_dec(v___y_691_);
lean_dec_ref(v___y_690_);
return v_res_695_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0_spec__0_spec__3___redArg(lean_object* v_keys_696_, lean_object* v_vals_697_, lean_object* v_k_698_, lean_object* v_miss_699_, size_t v_i_700_){
_start:
{
size_t v___x_701_; uint8_t v___x_702_; 
v___x_701_ = lean_array_size(v_keys_696_);
v___x_702_ = lean_usize_dec_lt(v_i_700_, v___x_701_);
if (v___x_702_ == 0)
{
lean_inc(v_miss_699_);
return v_miss_699_;
}
else
{
lean_object* v_key_703_; uint8_t v___x_704_; 
v_key_703_ = lean_array_uget_borrowed(v_keys_696_, v_i_700_);
v___x_704_ = lean_name_eq(v_k_698_, v_key_703_);
if (v___x_704_ == 0)
{
size_t v___x_705_; size_t v___x_706_; 
v___x_705_ = ((size_t)1ULL);
v___x_706_ = lean_usize_add(v_i_700_, v___x_705_);
v_i_700_ = v___x_706_;
goto _start;
}
else
{
lean_object* v___x_708_; lean_object* v___x_709_; 
v___x_708_ = lean_array_uget_borrowed(v_vals_697_, v_i_700_);
lean_inc(v___x_708_);
v___x_709_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_709_, 0, v___x_708_);
return v___x_709_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0_spec__0_spec__3___redArg___boxed(lean_object* v_keys_710_, lean_object* v_vals_711_, lean_object* v_k_712_, lean_object* v_miss_713_, lean_object* v_i_714_){
_start:
{
size_t v_i_boxed_715_; lean_object* v_res_716_; 
v_i_boxed_715_ = lean_unbox_usize(v_i_714_);
lean_dec(v_i_714_);
v_res_716_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0_spec__0_spec__3___redArg(v_keys_710_, v_vals_711_, v_k_712_, v_miss_713_, v_i_boxed_715_);
lean_dec(v_miss_713_);
lean_dec(v_k_712_);
lean_dec_ref(v_vals_711_);
lean_dec_ref(v_keys_710_);
return v_res_716_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0_spec__0___redArg(lean_object* v_x_717_, size_t v_x_718_, lean_object* v_x_719_){
_start:
{
if (lean_ptr_tag(v_x_717_) == 0)
{
lean_object* v_es_720_; lean_object* v___x_721_; size_t v___x_722_; size_t v___x_723_; lean_object* v_j_724_; lean_object* v___x_725_; 
v_es_720_ = lean_ctor_get(v_x_717_, 0);
v___x_721_ = lean_box(2);
v___x_722_ = ((size_t)31ULL);
v___x_723_ = lean_usize_land(v_x_718_, v___x_722_);
v_j_724_ = lean_usize_to_nat(v___x_723_);
v___x_725_ = lean_array_get_borrowed(v___x_721_, v_es_720_, v_j_724_);
lean_dec(v_j_724_);
switch(lean_obj_tag(v___x_725_))
{
case 0:
{
lean_object* v_key_726_; lean_object* v_val_727_; uint8_t v___x_728_; 
v_key_726_ = lean_ctor_get(v___x_725_, 0);
v_val_727_ = lean_ctor_get(v___x_725_, 1);
v___x_728_ = lean_name_eq(v_x_719_, v_key_726_);
if (v___x_728_ == 0)
{
lean_object* v___x_729_; 
v___x_729_ = lean_box(0);
return v___x_729_;
}
else
{
lean_object* v___x_730_; 
lean_inc(v_val_727_);
v___x_730_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_730_, 0, v_val_727_);
return v___x_730_;
}
}
case 1:
{
lean_object* v_node_731_; size_t v___x_732_; size_t v___x_733_; 
v_node_731_ = lean_ctor_get(v___x_725_, 0);
v___x_732_ = ((size_t)5ULL);
v___x_733_ = lean_usize_shift_right(v_x_718_, v___x_732_);
v_x_717_ = v_node_731_;
v_x_718_ = v___x_733_;
goto _start;
}
case 2:
{
lean_object* v___x_735_; 
v___x_735_ = lean_box(0);
return v___x_735_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_736_; lean_object* v_vs_737_; lean_object* v___x_738_; size_t v_i_739_; lean_object* v___x_740_; 
v_ks_736_ = lean_ctor_get(v_x_717_, 0);
v_vs_737_ = lean_ctor_get(v_x_717_, 1);
v___x_738_ = lean_box(0);
v_i_739_ = ((size_t)0ULL);
v___x_740_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0_spec__0_spec__3___redArg(v_ks_736_, v_vs_737_, v_x_719_, v___x_738_, v_i_739_);
return v___x_740_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0_spec__0___redArg___boxed(lean_object* v_x_741_, lean_object* v_x_742_, lean_object* v_x_743_){
_start:
{
size_t v_x_2753__boxed_744_; lean_object* v_res_745_; 
v_x_2753__boxed_744_ = lean_unbox_usize(v_x_742_);
lean_dec(v_x_742_);
v_res_745_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0_spec__0___redArg(v_x_741_, v_x_2753__boxed_744_, v_x_743_);
lean_dec(v_x_743_);
lean_dec_ref(v_x_741_);
return v_res_745_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0___redArg(lean_object* v_x_746_, lean_object* v_x_747_){
_start:
{
uint64_t v___y_749_; 
if (lean_obj_tag(v_x_747_) == 0)
{
uint64_t v___x_752_; 
v___x_752_ = 1723ULL;
v___y_749_ = v___x_752_;
goto v___jp_748_;
}
else
{
uint64_t v_hash_753_; 
v_hash_753_ = lean_ctor_get_uint64(v_x_747_, sizeof(void*)*2);
v___y_749_ = v_hash_753_;
goto v___jp_748_;
}
v___jp_748_:
{
size_t v___x_750_; lean_object* v___x_751_; 
v___x_750_ = lean_uint64_to_usize(v___y_749_);
v___x_751_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0_spec__0___redArg(v_x_746_, v___x_750_, v_x_747_);
return v___x_751_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0___redArg___boxed(lean_object* v_x_754_, lean_object* v_x_755_){
_start:
{
lean_object* v_res_756_; 
v_res_756_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0___redArg(v_x_754_, v_x_755_);
lean_dec(v_x_755_);
lean_dec_ref(v_x_754_);
return v_res_756_;
}
}
static lean_object* _init_l_Lean_Meta_Match_getSplitter___closed__2(void){
_start:
{
lean_object* v___x_760_; lean_object* v___x_761_; 
v___x_760_ = ((lean_object*)(l_Lean_Meta_Match_getSplitter___closed__1));
v___x_761_ = l_Lean_stringToMessageData(v___x_760_);
return v___x_761_;
}
}
static lean_object* _init_l_Lean_Meta_Match_getSplitter___closed__4(void){
_start:
{
lean_object* v___x_763_; lean_object* v___x_764_; 
v___x_763_ = ((lean_object*)(l_Lean_Meta_Match_getSplitter___closed__3));
v___x_764_ = l_Lean_stringToMessageData(v___x_763_);
return v___x_764_;
}
}
static lean_object* _init_l_Lean_Meta_Match_getSplitter___closed__7(void){
_start:
{
lean_object* v___x_768_; lean_object* v___x_769_; 
v___x_768_ = ((lean_object*)(l_Lean_Meta_Match_getSplitter___closed__6));
v___x_769_ = l_Lean_stringToMessageData(v___x_768_);
return v___x_769_;
}
}
static lean_object* _init_l_Lean_Meta_Match_getSplitter___closed__9(void){
_start:
{
lean_object* v___x_771_; lean_object* v___x_772_; 
v___x_771_ = ((lean_object*)(l_Lean_Meta_Match_getSplitter___closed__8));
v___x_772_ = l_Lean_stringToMessageData(v___x_771_);
return v___x_772_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_getSplitter(lean_object* v_matchDeclName_773_, lean_object* v_us_774_, lean_object* v_a_775_, lean_object* v_a_776_, lean_object* v_a_777_, lean_object* v_a_778_){
_start:
{
lean_object* v___x_780_; uint8_t v_fst_782_; lean_object* v_fst_783_; lean_object* v_snd_784_; lean_object* v___y_785_; lean_object* v___y_786_; lean_object* v___y_787_; lean_object* v___y_788_; lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v_a_831_; 
v___x_780_ = l_Lean_Meta_Match_instInhabitedMatchEqnsExtState_default;
v___x_829_ = lean_box(0);
lean_inc(v_matchDeclName_773_);
v___x_830_ = l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Match_getSplitter_spec__2___redArg(v_matchDeclName_773_, v_a_778_);
v_a_831_ = lean_ctor_get(v___x_830_, 0);
lean_inc(v_a_831_);
lean_dec_ref(v___x_830_);
if (lean_obj_tag(v_a_831_) == 1)
{
lean_object* v_val_832_; lean_object* v_uElimPos_x3f_833_; 
v_val_832_ = lean_ctor_get(v_a_831_, 0);
lean_inc(v_val_832_);
lean_dec_ref_known(v_a_831_, 1);
v_uElimPos_x3f_833_ = lean_ctor_get(v_val_832_, 3);
lean_inc(v_uElimPos_x3f_833_);
lean_dec(v_val_832_);
if (!lean_is_scalar(v_uElimPos_x3f_833_))
{
lean_object* v_val_835_; lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v_a_838_; lean_object* v___x_839_; uint8_t v___x_840_; 
v_val_835_ = lean_ctor_get(v_uElimPos_x3f_833_, 0);
lean_inc(v_val_835_);
v___x_836_ = l_List_get_x21Internal___redArg(v___x_829_, v_us_774_, v_val_835_);
v___x_837_ = l_Lean_instantiateLevelMVars___at___00Lean_Meta_Match_getSplitter_spec__3___redArg(v___x_836_, v_a_776_);
v_a_838_ = lean_ctor_get(v___x_837_, 0);
lean_inc(v_a_838_);
lean_dec_ref(v___x_837_);
v___x_839_ = l_Lean_Level_normalize(v_a_838_);
lean_dec(v_a_838_);
v___x_840_ = l_Lean_Level_isZero(v___x_839_);
lean_dec(v___x_839_);
if (v___x_840_ == 0)
{
v_fst_782_ = v___x_840_;
v_fst_783_ = v_us_774_;
v_snd_784_ = v_uElimPos_x3f_833_;
v___y_785_ = v_a_775_;
v___y_786_ = v_a_776_;
v___y_787_ = v_a_777_;
v___y_788_ = v_a_778_;
goto v___jp_781_;
}
else
{
lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_843_; 
lean_inc(v_val_835_);
lean_dec_ref_known(v_uElimPos_x3f_833_, 1);
v___x_841_ = ((lean_object*)(l_Lean_Meta_Match_getSplitter___closed__5));
lean_inc(v_us_774_);
v___x_842_ = l___private_Init_Data_List_Impl_0__List_eraseIdxTR_go(lean_box(0), v_us_774_, v_us_774_, v_val_835_, v___x_841_);
lean_dec(v_us_774_);
v___x_843_ = lean_box(0);
v_fst_782_ = v___x_840_;
v_fst_783_ = v___x_842_;
v_snd_784_ = v___x_843_;
v___y_785_ = v_a_775_;
v___y_786_ = v_a_776_;
v___y_787_ = v_a_777_;
v___y_788_ = v_a_778_;
goto v___jp_781_;
}
}
else
{
uint8_t v___x_834_; 
v___x_834_ = 1;
v_fst_782_ = v___x_834_;
v_fst_783_ = v_us_774_;
v_snd_784_ = v_uElimPos_x3f_833_;
v___y_785_ = v_a_775_;
v___y_786_ = v_a_776_;
v___y_787_ = v_a_777_;
v___y_788_ = v_a_778_;
goto v___jp_781_;
}
}
else
{
lean_object* v___x_844_; lean_object* v___x_845_; lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___x_849_; 
lean_dec(v_a_831_);
lean_dec(v_us_774_);
v___x_844_ = lean_obj_once(&l_Lean_Meta_Match_getSplitter___closed__7, &l_Lean_Meta_Match_getSplitter___closed__7_once, _init_l_Lean_Meta_Match_getSplitter___closed__7);
v___x_845_ = l_Lean_MessageData_ofName(v_matchDeclName_773_);
v___x_846_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_846_, 0, v___x_844_);
lean_ctor_set(v___x_846_, 1, v___x_845_);
v___x_847_ = lean_obj_once(&l_Lean_Meta_Match_getSplitter___closed__9, &l_Lean_Meta_Match_getSplitter___closed__9_once, _init_l_Lean_Meta_Match_getSplitter___closed__9);
v___x_848_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_848_, 0, v___x_846_);
lean_ctor_set(v___x_848_, 1, v___x_847_);
v___x_849_ = l_Lean_throwError___at___00Lean_Meta_Match_getSplitter_spec__1___redArg(v___x_848_, v_a_775_, v_a_776_, v_a_777_, v_a_778_);
return v___x_849_;
}
v___jp_781_:
{
lean_object* v___x_789_; 
lean_inc(v_matchDeclName_773_);
v___x_789_ = lean_get_match_splitter_for(v_matchDeclName_773_, v_fst_782_, v___y_785_, v___y_786_, v___y_787_, v___y_788_);
if (lean_ptr_tag(v___x_789_) == 0)
{
lean_object* v_a_790_; lean_object* v___x_792_; uint8_t v_isShared_793_; uint8_t v_isSharedCheck_820_; 
v_a_790_ = lean_ctor_get(v___x_789_, 0);
v_isSharedCheck_820_ = !lean_is_exclusive(v___x_789_);
if (v_isSharedCheck_820_ == 0)
{
v___x_792_ = v___x_789_;
v_isShared_793_ = v_isSharedCheck_820_;
goto v_resetjp_791_;
}
else
{
lean_inc(v_a_790_);
lean_dec(v___x_789_);
v___x_792_ = lean_box(0);
v_isShared_793_ = v_isSharedCheck_820_;
goto v_resetjp_791_;
}
v_resetjp_791_:
{
lean_object* v___x_794_; lean_object* v_env_795_; lean_object* v___x_796_; lean_object* v___x_797_; uint8_t v___x_798_; lean_object* v___x_799_; lean_object* v_splitterAltInfos_800_; lean_object* v___x_802_; uint8_t v_isShared_803_; uint8_t v_isSharedCheck_818_; 
v___x_794_ = lean_st_ref_get(v___y_788_);
v_env_795_ = lean_ctor_get(v___x_794_, 0);
lean_inc_ref(v_env_795_);
lean_dec(v___x_794_);
v___x_796_ = l_Lean_Meta_Match_matchEqnsExt;
v___x_797_ = ((lean_object*)(l_Lean_Meta_Match_getSplitter___closed__0));
v___x_798_ = 0;
lean_inc(v_a_790_);
v___x_799_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_780_, v___x_796_, v_env_795_, v___x_797_, v_a_790_, v___x_798_);
lean_dec_ref(v_env_795_);
v_splitterAltInfos_800_ = lean_ctor_get(v___x_799_, 1);
v_isSharedCheck_818_ = !lean_is_exclusive(v___x_799_);
if (v_isSharedCheck_818_ == 0)
{
lean_object* v_unused_819_; 
v_unused_819_ = lean_ctor_get(v___x_799_, 0);
lean_dec(v_unused_819_);
v___x_802_ = v___x_799_;
v_isShared_803_ = v_isSharedCheck_818_;
goto v_resetjp_801_;
}
else
{
lean_inc(v_splitterAltInfos_800_);
lean_dec(v___x_799_);
v___x_802_ = lean_box(0);
v_isShared_803_ = v_isSharedCheck_818_;
goto v_resetjp_801_;
}
v_resetjp_801_:
{
lean_object* v___x_804_; 
v___x_804_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0___redArg(v_splitterAltInfos_800_, v_a_790_);
lean_dec_ref(v_splitterAltInfos_800_);
if (lean_obj_tag(v___x_804_) == 1)
{
lean_object* v_val_805_; lean_object* v___x_806_; lean_object* v___x_808_; 
lean_del_object(v___x_802_);
lean_dec(v_matchDeclName_773_);
v_val_805_ = lean_ctor_get(v___x_804_, 0);
lean_inc(v_val_805_);
lean_dec_ref_known(v___x_804_, 1);
v___x_806_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_806_, 0, v_a_790_);
lean_ctor_set(v___x_806_, 1, v_fst_783_);
lean_ctor_set(v___x_806_, 2, v_snd_784_);
lean_ctor_set(v___x_806_, 3, v_val_805_);
if (v_isShared_793_ == 0)
{
lean_ctor_set(v___x_792_, 0, v___x_806_);
v___x_808_ = v___x_792_;
goto v_reusejp_807_;
}
else
{
lean_object* v_reuseFailAlloc_809_; 
v_reuseFailAlloc_809_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_809_, 0, v___x_806_);
v___x_808_ = v_reuseFailAlloc_809_;
goto v_reusejp_807_;
}
v_reusejp_807_:
{
return v___x_808_;
}
}
else
{
lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v___x_813_; 
lean_dec(v___x_804_);
lean_del_object(v___x_792_);
lean_dec(v_a_790_);
lean_dec(v_snd_784_);
lean_dec(v_fst_783_);
v___x_810_ = lean_obj_once(&l_Lean_Meta_Match_getSplitter___closed__2, &l_Lean_Meta_Match_getSplitter___closed__2_once, _init_l_Lean_Meta_Match_getSplitter___closed__2);
v___x_811_ = l_Lean_MessageData_ofName(v_matchDeclName_773_);
if (v_isShared_803_ == 0)
{
lean_ctor_set_tag(v___x_802_, 7);
lean_ctor_set(v___x_802_, 1, v___x_811_);
lean_ctor_set(v___x_802_, 0, v___x_810_);
v___x_813_ = v___x_802_;
goto v_reusejp_812_;
}
else
{
lean_object* v_reuseFailAlloc_817_; 
v_reuseFailAlloc_817_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_817_, 0, v___x_810_);
lean_ctor_set(v_reuseFailAlloc_817_, 1, v___x_811_);
v___x_813_ = v_reuseFailAlloc_817_;
goto v_reusejp_812_;
}
v_reusejp_812_:
{
lean_object* v___x_814_; lean_object* v___x_815_; lean_object* v___x_816_; 
v___x_814_ = lean_obj_once(&l_Lean_Meta_Match_getSplitter___closed__4, &l_Lean_Meta_Match_getSplitter___closed__4_once, _init_l_Lean_Meta_Match_getSplitter___closed__4);
v___x_815_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_815_, 0, v___x_813_);
lean_ctor_set(v___x_815_, 1, v___x_814_);
v___x_816_ = l_Lean_throwError___at___00Lean_Meta_Match_getSplitter_spec__1___redArg(v___x_815_, v___y_785_, v___y_786_, v___y_787_, v___y_788_);
return v___x_816_;
}
}
}
}
}
else
{
lean_object* v_a_821_; lean_object* v___x_823_; uint8_t v_isShared_824_; uint8_t v_isSharedCheck_828_; 
lean_dec(v_snd_784_);
lean_dec(v_fst_783_);
lean_dec(v_matchDeclName_773_);
v_a_821_ = lean_ctor_get(v___x_789_, 0);
v_isSharedCheck_828_ = !lean_is_exclusive(v___x_789_);
if (v_isSharedCheck_828_ == 0)
{
v___x_823_ = v___x_789_;
v_isShared_824_ = v_isSharedCheck_828_;
goto v_resetjp_822_;
}
else
{
lean_inc(v_a_821_);
lean_dec(v___x_789_);
v___x_823_ = lean_box(0);
v_isShared_824_ = v_isSharedCheck_828_;
goto v_resetjp_822_;
}
v_resetjp_822_:
{
lean_object* v___x_826_; 
if (v_isShared_824_ == 0)
{
v___x_826_ = v___x_823_;
goto v_reusejp_825_;
}
else
{
lean_object* v_reuseFailAlloc_827_; 
v_reuseFailAlloc_827_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_827_, 0, v_a_821_);
v___x_826_ = v_reuseFailAlloc_827_;
goto v_reusejp_825_;
}
v_reusejp_825_:
{
return v___x_826_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_getSplitter___boxed(lean_object* v_matchDeclName_850_, lean_object* v_us_851_, lean_object* v_a_852_, lean_object* v_a_853_, lean_object* v_a_854_, lean_object* v_a_855_, lean_object* v_a_856_){
_start:
{
lean_object* v_res_857_; 
v_res_857_ = l_Lean_Meta_Match_getSplitter(v_matchDeclName_850_, v_us_851_, v_a_852_, v_a_853_, v_a_854_, v_a_855_);
lean_dec(v_a_855_);
lean_dec_ref(v_a_854_);
lean_dec(v_a_853_);
lean_dec_ref(v_a_852_);
return v_res_857_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0(lean_object* v_00_u03b2_858_, lean_object* v_x_859_, lean_object* v_x_860_){
_start:
{
lean_object* v___x_861_; 
v___x_861_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0___redArg(v_x_859_, v_x_860_);
return v___x_861_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0___boxed(lean_object* v_00_u03b2_862_, lean_object* v_x_863_, lean_object* v_x_864_){
_start:
{
lean_object* v_res_865_; 
v_res_865_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0(v_00_u03b2_862_, v_x_863_, v_x_864_);
lean_dec(v_x_864_);
lean_dec_ref(v_x_863_);
return v_res_865_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Match_getSplitter_spec__1(lean_object* v_00_u03b1_866_, lean_object* v_msg_867_, lean_object* v___y_868_, lean_object* v___y_869_, lean_object* v___y_870_, lean_object* v___y_871_){
_start:
{
lean_object* v___x_873_; 
v___x_873_ = l_Lean_throwError___at___00Lean_Meta_Match_getSplitter_spec__1___redArg(v_msg_867_, v___y_868_, v___y_869_, v___y_870_, v___y_871_);
return v___x_873_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Match_getSplitter_spec__1___boxed(lean_object* v_00_u03b1_874_, lean_object* v_msg_875_, lean_object* v___y_876_, lean_object* v___y_877_, lean_object* v___y_878_, lean_object* v___y_879_, lean_object* v___y_880_){
_start:
{
lean_object* v_res_881_; 
v_res_881_ = l_Lean_throwError___at___00Lean_Meta_Match_getSplitter_spec__1(v_00_u03b1_874_, v_msg_875_, v___y_876_, v___y_877_, v___y_878_, v___y_879_);
lean_dec(v___y_879_);
lean_dec_ref(v___y_878_);
lean_dec(v___y_877_);
lean_dec_ref(v___y_876_);
return v_res_881_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0_spec__0(lean_object* v_00_u03b2_882_, lean_object* v_x_883_, size_t v_x_884_, lean_object* v_x_885_){
_start:
{
lean_object* v___x_886_; 
v___x_886_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0_spec__0___redArg(v_x_883_, v_x_884_, v_x_885_);
return v___x_886_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0_spec__0___boxed(lean_object* v_00_u03b2_887_, lean_object* v_x_888_, lean_object* v_x_889_, lean_object* v_x_890_){
_start:
{
size_t v_x_3028__boxed_891_; lean_object* v_res_892_; 
v_x_3028__boxed_891_ = lean_unbox_usize(v_x_889_);
lean_dec(v_x_889_);
v_res_892_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0_spec__0(v_00_u03b2_887_, v_x_888_, v_x_3028__boxed_891_, v_x_890_);
lean_dec(v_x_890_);
lean_dec_ref(v_x_888_);
return v_res_892_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0_spec__0_spec__3(lean_object* v_00_u03b2_893_, lean_object* v_keys_894_, lean_object* v_vals_895_, lean_object* v_heq_896_, lean_object* v_k_897_, lean_object* v_miss_898_, size_t v_i_899_){
_start:
{
lean_object* v___x_900_; 
v___x_900_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0_spec__0_spec__3___redArg(v_keys_894_, v_vals_895_, v_k_897_, v_miss_898_, v_i_899_);
return v___x_900_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0_spec__0_spec__3___boxed(lean_object* v_00_u03b2_901_, lean_object* v_keys_902_, lean_object* v_vals_903_, lean_object* v_heq_904_, lean_object* v_k_905_, lean_object* v_miss_906_, lean_object* v_i_907_){
_start:
{
size_t v_i_boxed_908_; lean_object* v_res_909_; 
v_i_boxed_908_ = lean_unbox_usize(v_i_907_);
lean_dec(v_i_907_);
v_res_909_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0_spec__0_spec__3(v_00_u03b2_901_, v_keys_902_, v_vals_903_, v_heq_904_, v_k_905_, v_miss_906_, v_i_boxed_908_);
lean_dec(v_miss_906_);
lean_dec(v_k_905_);
lean_dec_ref(v_vals_903_);
lean_dec_ref(v_keys_902_);
return v_res_909_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_910_, lean_object* v_k_911_, uint8_t v_miss_912_, size_t v_i_913_){
_start:
{
size_t v___x_914_; uint8_t v___x_915_; 
v___x_914_ = lean_array_size(v_keys_910_);
v___x_915_ = lean_usize_dec_lt(v_i_913_, v___x_914_);
if (v___x_915_ == 0)
{
return v_miss_912_;
}
else
{
lean_object* v_key_916_; uint8_t v___x_917_; 
v_key_916_ = lean_array_uget_borrowed(v_keys_910_, v_i_913_);
v___x_917_ = lean_name_eq(v_k_911_, v_key_916_);
if (v___x_917_ == 0)
{
size_t v___x_918_; size_t v___x_919_; 
v___x_918_ = ((size_t)1ULL);
v___x_919_ = lean_usize_add(v_i_913_, v___x_918_);
v_i_913_ = v___x_919_;
goto _start;
}
else
{
return v___x_917_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_921_, lean_object* v_k_922_, lean_object* v_miss_923_, lean_object* v_i_924_){
_start:
{
uint8_t v_miss_boxed_925_; size_t v_i_boxed_926_; uint8_t v_res_927_; lean_object* v_r_928_; 
v_miss_boxed_925_ = lean_unbox(v_miss_923_);
v_i_boxed_926_ = lean_unbox_usize(v_i_924_);
lean_dec(v_i_924_);
v_res_927_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0_spec__0_spec__1___redArg(v_keys_921_, v_k_922_, v_miss_boxed_925_, v_i_boxed_926_);
lean_dec(v_k_922_);
lean_dec_ref(v_keys_921_);
v_r_928_ = lean_box(v_res_927_);
return v_r_928_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0_spec__0___redArg(lean_object* v_x_929_, size_t v_x_930_, lean_object* v_x_931_){
_start:
{
if (lean_ptr_tag(v_x_929_) == 0)
{
lean_object* v_es_932_; lean_object* v___x_933_; size_t v___x_934_; size_t v___x_935_; lean_object* v_j_936_; lean_object* v___x_937_; 
v_es_932_ = lean_ctor_get(v_x_929_, 0);
v___x_933_ = lean_box(2);
v___x_934_ = ((size_t)31ULL);
v___x_935_ = lean_usize_land(v_x_930_, v___x_934_);
v_j_936_ = lean_usize_to_nat(v___x_935_);
v___x_937_ = lean_array_get_borrowed(v___x_933_, v_es_932_, v_j_936_);
lean_dec(v_j_936_);
switch(lean_obj_tag(v___x_937_))
{
case 0:
{
lean_object* v_key_938_; uint8_t v___x_939_; 
v_key_938_ = lean_ctor_get(v___x_937_, 0);
v___x_939_ = lean_name_eq(v_x_931_, v_key_938_);
return v___x_939_;
}
case 1:
{
lean_object* v_node_940_; size_t v___x_941_; size_t v___x_942_; 
v_node_940_ = lean_ctor_get(v___x_937_, 0);
v___x_941_ = ((size_t)5ULL);
v___x_942_ = lean_usize_shift_right(v_x_930_, v___x_941_);
v_x_929_ = v_node_940_;
v_x_930_ = v___x_942_;
goto _start;
}
case 2:
{
uint8_t v___x_944_; 
v___x_944_ = 0;
return v___x_944_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_945_; uint8_t v___x_946_; size_t v_i_947_; uint8_t v___x_948_; 
v_ks_945_ = lean_ctor_get(v_x_929_, 0);
v___x_946_ = 0;
v_i_947_ = ((size_t)0ULL);
v___x_948_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0_spec__0_spec__1___redArg(v_ks_945_, v_x_931_, v___x_946_, v_i_947_);
return v___x_948_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0_spec__0___redArg___boxed(lean_object* v_x_949_, lean_object* v_x_950_, lean_object* v_x_951_){
_start:
{
size_t v_x_265__boxed_952_; uint8_t v_res_953_; lean_object* v_r_954_; 
v_x_265__boxed_952_ = lean_unbox_usize(v_x_950_);
lean_dec(v_x_950_);
v_res_953_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0_spec__0___redArg(v_x_949_, v_x_265__boxed_952_, v_x_951_);
lean_dec(v_x_951_);
lean_dec_ref(v_x_949_);
v_r_954_ = lean_box(v_res_953_);
return v_r_954_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0___redArg(lean_object* v_x_955_, lean_object* v_x_956_){
_start:
{
uint64_t v___y_958_; 
if (lean_obj_tag(v_x_956_) == 0)
{
uint64_t v___x_961_; 
v___x_961_ = 1723ULL;
v___y_958_ = v___x_961_;
goto v___jp_957_;
}
else
{
uint64_t v_hash_962_; 
v_hash_962_ = lean_ctor_get_uint64(v_x_956_, sizeof(void*)*2);
v___y_958_ = v_hash_962_;
goto v___jp_957_;
}
v___jp_957_:
{
size_t v___x_959_; uint8_t v___x_960_; 
v___x_959_ = lean_uint64_to_usize(v___y_958_);
v___x_960_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0_spec__0___redArg(v_x_955_, v___x_959_, v_x_956_);
return v___x_960_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0___redArg___boxed(lean_object* v_x_963_, lean_object* v_x_964_){
_start:
{
uint8_t v_res_965_; lean_object* v_r_966_; 
v_res_965_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0___redArg(v_x_963_, v_x_964_);
lean_dec(v_x_964_);
lean_dec_ref(v_x_963_);
v_r_966_ = lean_box(v_res_965_);
return v_r_966_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Match_isMatchEqnTheorem(lean_object* v_env_967_, lean_object* v_declName_968_){
_start:
{
lean_object* v___x_969_; 
v___x_969_ = l_Lean_Name_eraseMacroScopes(v_declName_968_);
if (lean_obj_tag(v___x_969_) == 1)
{
lean_object* v_str_970_; uint8_t v___x_971_; 
v_str_970_ = lean_ctor_get(v___x_969_, 1);
lean_inc_ref(v_str_970_);
lean_dec_ref_known(v___x_969_, 2);
v___x_971_ = l_Lean_Meta_isEqnLikeSuffix(v_str_970_);
if (v___x_971_ == 0)
{
lean_dec(v_declName_968_);
return v___x_971_;
}
else
{
lean_object* v___x_972_; uint8_t v___x_973_; lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v_eqns_977_; uint8_t v___x_978_; 
v___x_972_ = l_Lean_Meta_Match_instInhabitedMatchEqnsExtState_default;
v___x_973_ = 0;
v___x_974_ = l_Lean_Meta_Match_matchEqnsExt;
v___x_975_ = ((lean_object*)(l_Lean_Meta_Match_getSplitter___closed__0));
lean_inc(v_declName_968_);
v___x_976_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_972_, v___x_974_, v_env_967_, v___x_975_, v_declName_968_, v___x_973_);
v_eqns_977_ = lean_ctor_get(v___x_976_, 0);
lean_inc_ref(v_eqns_977_);
lean_dec(v___x_976_);
v___x_978_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0___redArg(v_eqns_977_, v_declName_968_);
lean_dec(v_declName_968_);
lean_dec_ref(v_eqns_977_);
return v___x_978_;
}
}
else
{
uint8_t v___x_979_; 
lean_dec(v___x_969_);
lean_dec(v_declName_968_);
v___x_979_ = 0;
return v___x_979_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_isMatchEqnTheorem___boxed(lean_object* v_env_980_, lean_object* v_declName_981_){
_start:
{
uint8_t v_res_982_; lean_object* v_r_983_; 
v_res_982_ = l_Lean_Meta_Match_isMatchEqnTheorem(v_env_980_, v_declName_981_);
lean_dec_ref(v_env_980_);
v_r_983_ = lean_box(v_res_982_);
return v_r_983_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0(lean_object* v_00_u03b2_984_, lean_object* v_x_985_, lean_object* v_x_986_){
_start:
{
uint8_t v___x_987_; 
v___x_987_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0___redArg(v_x_985_, v_x_986_);
return v___x_987_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0___boxed(lean_object* v_00_u03b2_988_, lean_object* v_x_989_, lean_object* v_x_990_){
_start:
{
uint8_t v_res_991_; lean_object* v_r_992_; 
v_res_991_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0(v_00_u03b2_988_, v_x_989_, v_x_990_);
lean_dec(v_x_990_);
lean_dec_ref(v_x_989_);
v_r_992_ = lean_box(v_res_991_);
return v_r_992_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0_spec__0(lean_object* v_00_u03b2_993_, lean_object* v_x_994_, size_t v_x_995_, lean_object* v_x_996_){
_start:
{
uint8_t v___x_997_; 
v___x_997_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0_spec__0___redArg(v_x_994_, v_x_995_, v_x_996_);
return v___x_997_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0_spec__0___boxed(lean_object* v_00_u03b2_998_, lean_object* v_x_999_, lean_object* v_x_1000_, lean_object* v_x_1001_){
_start:
{
size_t v_x_354__boxed_1002_; uint8_t v_res_1003_; lean_object* v_r_1004_; 
v_x_354__boxed_1002_ = lean_unbox_usize(v_x_1000_);
lean_dec(v_x_1000_);
v_res_1003_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0_spec__0(v_00_u03b2_998_, v_x_999_, v_x_354__boxed_1002_, v_x_1001_);
lean_dec(v_x_1001_);
lean_dec_ref(v_x_999_);
v_r_1004_ = lean_box(v_res_1003_);
return v_r_1004_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1005_, lean_object* v_keys_1006_, lean_object* v_vals_1007_, lean_object* v_heq_1008_, lean_object* v_k_1009_, uint8_t v_miss_1010_, size_t v_i_1011_){
_start:
{
uint8_t v___x_1012_; 
v___x_1012_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0_spec__0_spec__1___redArg(v_keys_1006_, v_k_1009_, v_miss_1010_, v_i_1011_);
return v___x_1012_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1013_, lean_object* v_keys_1014_, lean_object* v_vals_1015_, lean_object* v_heq_1016_, lean_object* v_k_1017_, lean_object* v_miss_1018_, lean_object* v_i_1019_){
_start:
{
uint8_t v_miss_boxed_1020_; size_t v_i_boxed_1021_; uint8_t v_res_1022_; lean_object* v_r_1023_; 
v_miss_boxed_1020_ = lean_unbox(v_miss_1018_);
v_i_boxed_1021_ = lean_unbox_usize(v_i_1019_);
lean_dec(v_i_1019_);
v_res_1022_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0_spec__0_spec__1(v_00_u03b2_1013_, v_keys_1014_, v_vals_1015_, v_heq_1016_, v_k_1017_, v_miss_boxed_1020_, v_i_boxed_1021_);
lean_dec(v_k_1017_);
lean_dec_ref(v_vals_1015_);
lean_dec_ref(v_keys_1014_);
v_r_1023_ = lean_box(v_res_1022_);
return v_r_1023_;
}
}
lean_object* runtime_initialize_Lean_Meta_Match_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Match_MatcherInfo(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Eqns(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Match_MatchEqsExt(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Match_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Match_MatcherInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Eqns(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Meta_Match_instInhabitedMatchEqnsExtState_default = _init_l_Lean_Meta_Match_instInhabitedMatchEqnsExtState_default();
lean_mark_persistent(l_Lean_Meta_Match_instInhabitedMatchEqnsExtState_default);
l_Lean_Meta_Match_instInhabitedMatchEqnsExtState = _init_l_Lean_Meta_Match_instInhabitedMatchEqnsExtState();
lean_mark_persistent(l_Lean_Meta_Match_instInhabitedMatchEqnsExtState);
res = l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
l_Lean_Meta_Match_matchEqnsExt = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Meta_Match_matchEqnsExt);
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Match_MatchEqsExt(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Match_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_Match_MatcherInfo(uint8_t builtin);
lean_object* initialize_Lean_Meta_Eqns(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Match_MatchEqsExt(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Match_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Match_MatcherInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Eqns(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Match_MatchEqsExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Match_MatchEqsExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Match_MatchEqsExt(builtin);
}
#ifdef __cplusplus
}
#endif
