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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_registerEnvExtension___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___lam__0_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2_(lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2_();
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
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_registerMatchEqn___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_registerMatchEqn___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_registerMatchEqn(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_registerMatchEqn___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0_spec__2(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_registerSplitter___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_registerSplitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_registerSplitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_registerSplitter(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Match_getSplitter_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Match_getSplitter_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Match_getSplitter_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Match_getSplitter_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateLevelMVars___at___00Lean_Meta_Match_getSplitter_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateLevelMVars___at___00Lean_Meta_Match_getSplitter_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateLevelMVars___at___00Lean_Meta_Match_getSplitter_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateLevelMVars___at___00Lean_Meta_Match_getSplitter_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Match_getSplitter_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Match_getSplitter_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Match_getSplitter_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_getSplitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_getSplitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Match_getSplitter_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___lam__0_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2_(lean_object* v___x_153_){
_start:
{
uint8_t v_tag_155_; 
v_tag_155_ = 0;
struct lean_results_1 _res = {v___x_153_, v_tag_155_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___lam__0_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2____boxed(lean_object* v___x_156_, lean_object* v___y_157_){
_start:
{
lean_object* v_res_158_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___lam__0_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2_(v___x_156_);
v_res_158_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_158_, 0, _res.v0);
}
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_171_; lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; uint8_t v___x_175_; uint8_t v___x_176_; 
v___f_171_ = lean_obj_once(&l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___closed__0_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2_, &l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___closed__0_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___closed__0_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2_);
v___x_172_ = lean_box(0);
v___x_173_ = lean_box(1);
v___x_174_ = ((lean_object*)(l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn___closed__5_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2_));
v___x_175_ = 0;
v___x_176_ = 1;
return l_Lean_registerEnvExtension___redArg(v___f_171_, v___x_172_, v___x_173_, v___x_174_, v___x_175_, v___x_176_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2____boxed(lean_object* v_a_179_){
_start:
{
lean_object* v_res_180_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2_();
v_res_180_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_180_, 0, _res.v0);
}
return v_res_180_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_x_181_, lean_object* v_x_182_, lean_object* v_x_183_, lean_object* v_x_184_){
_start:
{
lean_object* v_ks_185_; lean_object* v_vs_186_; lean_object* v___x_188_; uint8_t v_isShared_189_; uint8_t v_isSharedCheck_210_; 
v_ks_185_ = lean_ctor_get(v_x_181_, 0);
v_vs_186_ = lean_ctor_get(v_x_181_, 1);
v_isSharedCheck_210_ = !lean_is_exclusive(v_x_181_);
if (v_isSharedCheck_210_ == 0)
{
v___x_188_ = v_x_181_;
v_isShared_189_ = v_isSharedCheck_210_;
goto v_resetjp_187_;
}
else
{
lean_inc(v_vs_186_);
lean_inc(v_ks_185_);
lean_dec(v_x_181_);
v___x_188_ = lean_box(0);
v_isShared_189_ = v_isSharedCheck_210_;
goto v_resetjp_187_;
}
v_resetjp_187_:
{
lean_object* v___x_190_; uint8_t v___x_191_; 
v___x_190_ = lean_array_get_size(v_ks_185_);
v___x_191_ = lean_nat_dec_lt(v_x_182_, v___x_190_);
if (v___x_191_ == 0)
{
lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v___x_195_; 
lean_dec(v_x_182_);
v___x_192_ = lean_array_push(v_ks_185_, v_x_183_);
v___x_193_ = lean_array_push(v_vs_186_, v_x_184_);
if (v_isShared_189_ == 0)
{
lean_ctor_set(v___x_188_, 1, v___x_193_);
lean_ctor_set(v___x_188_, 0, v___x_192_);
v___x_195_ = v___x_188_;
goto v_reusejp_194_;
}
else
{
lean_object* v_reuseFailAlloc_196_; 
v_reuseFailAlloc_196_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_196_, 0, v___x_192_);
lean_ctor_set(v_reuseFailAlloc_196_, 1, v___x_193_);
v___x_195_ = v_reuseFailAlloc_196_;
goto v_reusejp_194_;
}
v_reusejp_194_:
{
return v___x_195_;
}
}
else
{
lean_object* v_k_x27_197_; uint8_t v___x_198_; 
v_k_x27_197_ = lean_array_fget_borrowed(v_ks_185_, v_x_182_);
v___x_198_ = lean_name_eq(v_x_183_, v_k_x27_197_);
if (v___x_198_ == 0)
{
lean_object* v___x_200_; 
if (v_isShared_189_ == 0)
{
v___x_200_ = v___x_188_;
goto v_reusejp_199_;
}
else
{
lean_object* v_reuseFailAlloc_204_; 
v_reuseFailAlloc_204_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_204_, 0, v_ks_185_);
lean_ctor_set(v_reuseFailAlloc_204_, 1, v_vs_186_);
v___x_200_ = v_reuseFailAlloc_204_;
goto v_reusejp_199_;
}
v_reusejp_199_:
{
lean_object* v___x_201_; lean_object* v___x_202_; 
v___x_201_ = lean_unsigned_to_nat(1u);
v___x_202_ = lean_nat_add(v_x_182_, v___x_201_);
lean_dec(v_x_182_);
v_x_181_ = v___x_200_;
v_x_182_ = v___x_202_;
goto _start;
}
}
else
{
lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v___x_208_; 
v___x_205_ = lean_array_fset(v_ks_185_, v_x_182_, v_x_183_);
v___x_206_ = lean_array_fset(v_vs_186_, v_x_182_, v_x_184_);
lean_dec(v_x_182_);
if (v_isShared_189_ == 0)
{
lean_ctor_set(v___x_188_, 1, v___x_206_);
lean_ctor_set(v___x_188_, 0, v___x_205_);
v___x_208_ = v___x_188_;
goto v_reusejp_207_;
}
else
{
lean_object* v_reuseFailAlloc_209_; 
v_reuseFailAlloc_209_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_209_, 0, v___x_205_);
lean_ctor_set(v_reuseFailAlloc_209_, 1, v___x_206_);
v___x_208_ = v_reuseFailAlloc_209_;
goto v_reusejp_207_;
}
v_reusejp_207_:
{
return v___x_208_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0_spec__1___redArg(lean_object* v_n_211_, lean_object* v_k_212_, lean_object* v_v_213_){
_start:
{
lean_object* v___x_214_; lean_object* v___x_215_; 
v___x_214_ = lean_unsigned_to_nat(0u);
v___x_215_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0_spec__1_spec__2___redArg(v_n_211_, v___x_214_, v_k_212_, v_v_213_);
return v___x_215_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_216_; 
v___x_216_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_216_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0___redArg(lean_object* v_x_217_, size_t v_x_218_, size_t v_x_219_, lean_object* v_x_220_, lean_object* v_x_221_){
_start:
{
if (lean_ptr_tag(v_x_217_) == 0)
{
lean_object* v_es_222_; size_t v___x_223_; size_t v___x_224_; lean_object* v_j_225_; lean_object* v___x_226_; uint8_t v___x_227_; 
v_es_222_ = lean_ctor_get(v_x_217_, 0);
v___x_223_ = ((size_t)31ULL);
v___x_224_ = lean_usize_land(v_x_218_, v___x_223_);
v_j_225_ = lean_usize_to_nat(v___x_224_);
v___x_226_ = lean_array_get_size(v_es_222_);
v___x_227_ = lean_nat_dec_lt(v_j_225_, v___x_226_);
if (v___x_227_ == 0)
{
lean_dec(v_j_225_);
lean_dec(v_x_221_);
lean_dec(v_x_220_);
return v_x_217_;
}
else
{
lean_object* v___x_229_; uint8_t v_isShared_230_; uint8_t v_isSharedCheck_267_; 
lean_inc_ref(v_es_222_);
v_isSharedCheck_267_ = !lean_is_exclusive(v_x_217_);
if (v_isSharedCheck_267_ == 0)
{
lean_object* v_unused_268_; 
v_unused_268_ = lean_ctor_get(v_x_217_, 0);
lean_dec(v_unused_268_);
v___x_229_ = v_x_217_;
v_isShared_230_ = v_isSharedCheck_267_;
goto v_resetjp_228_;
}
else
{
lean_dec(v_x_217_);
v___x_229_ = lean_box(0);
v_isShared_230_ = v_isSharedCheck_267_;
goto v_resetjp_228_;
}
v_resetjp_228_:
{
lean_object* v_xs_231_; lean_object* v_v_232_; lean_object* v___x_233_; lean_object* v_xs_x27_234_; lean_object* v___y_236_; 
v_xs_231_ = lean_ensure_exclusive_array(v_es_222_);
v_v_232_ = lean_array_fget_borrowed(v_xs_231_, v_j_225_);
v___x_233_ = lean_box(0);
v_xs_x27_234_ = lean_array_fset_exclusive_no_dec(v_xs_231_, v_j_225_, v___x_233_);
switch(lean_obj_tag(v_v_232_))
{
case 0:
{
lean_object* v_key_241_; lean_object* v_val_242_; lean_object* v___x_244_; uint8_t v_isShared_245_; uint8_t v_isSharedCheck_252_; 
v_key_241_ = lean_ctor_get(v_v_232_, 0);
v_val_242_ = lean_ctor_get(v_v_232_, 1);
v_isSharedCheck_252_ = !lean_is_exclusive(v_v_232_);
if (v_isSharedCheck_252_ == 0)
{
v___x_244_ = v_v_232_;
v_isShared_245_ = v_isSharedCheck_252_;
goto v_resetjp_243_;
}
else
{
lean_inc(v_val_242_);
lean_inc(v_key_241_);
lean_dec(v_v_232_);
v___x_244_ = lean_box(0);
v_isShared_245_ = v_isSharedCheck_252_;
goto v_resetjp_243_;
}
v_resetjp_243_:
{
uint8_t v___x_246_; 
v___x_246_ = lean_name_eq(v_x_220_, v_key_241_);
if (v___x_246_ == 0)
{
lean_object* v___x_247_; lean_object* v___x_248_; 
lean_del_object(v___x_244_);
v___x_247_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_241_, v_val_242_, v_x_220_, v_x_221_);
v___x_248_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_248_, 0, v___x_247_);
v___y_236_ = v___x_248_;
goto v___jp_235_;
}
else
{
lean_object* v___x_250_; 
lean_dec(v_val_242_);
lean_dec(v_key_241_);
if (v_isShared_245_ == 0)
{
lean_ctor_set(v___x_244_, 1, v_x_221_);
lean_ctor_set(v___x_244_, 0, v_x_220_);
v___x_250_ = v___x_244_;
goto v_reusejp_249_;
}
else
{
lean_object* v_reuseFailAlloc_251_; 
v_reuseFailAlloc_251_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_251_, 0, v_x_220_);
lean_ctor_set(v_reuseFailAlloc_251_, 1, v_x_221_);
v___x_250_ = v_reuseFailAlloc_251_;
goto v_reusejp_249_;
}
v_reusejp_249_:
{
v___y_236_ = v___x_250_;
goto v___jp_235_;
}
}
}
}
case 1:
{
lean_object* v_node_253_; lean_object* v___x_255_; uint8_t v_isShared_256_; uint8_t v_isSharedCheck_265_; 
v_node_253_ = lean_ctor_get(v_v_232_, 0);
v_isSharedCheck_265_ = !lean_is_exclusive(v_v_232_);
if (v_isSharedCheck_265_ == 0)
{
v___x_255_ = v_v_232_;
v_isShared_256_ = v_isSharedCheck_265_;
goto v_resetjp_254_;
}
else
{
lean_inc(v_node_253_);
lean_dec(v_v_232_);
v___x_255_ = lean_box(0);
v_isShared_256_ = v_isSharedCheck_265_;
goto v_resetjp_254_;
}
v_resetjp_254_:
{
size_t v___x_257_; size_t v___x_258_; size_t v___x_259_; size_t v___x_260_; lean_object* v___x_261_; lean_object* v___x_263_; 
v___x_257_ = ((size_t)5ULL);
v___x_258_ = lean_usize_shift_right(v_x_218_, v___x_257_);
v___x_259_ = ((size_t)1ULL);
v___x_260_ = lean_usize_add(v_x_219_, v___x_259_);
v___x_261_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0___redArg(v_node_253_, v___x_258_, v___x_260_, v_x_220_, v_x_221_);
if (v_isShared_256_ == 0)
{
lean_ctor_set(v___x_255_, 0, v___x_261_);
v___x_263_ = v___x_255_;
goto v_reusejp_262_;
}
else
{
lean_object* v_reuseFailAlloc_264_; 
v_reuseFailAlloc_264_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_264_, 0, v___x_261_);
v___x_263_ = v_reuseFailAlloc_264_;
goto v_reusejp_262_;
}
v_reusejp_262_:
{
v___y_236_ = v___x_263_;
goto v___jp_235_;
}
}
}
case 2:
{
lean_object* v___x_266_; 
v___x_266_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_266_, 0, v_x_220_);
lean_ctor_set(v___x_266_, 1, v_x_221_);
v___y_236_ = v___x_266_;
goto v___jp_235_;
}
default: LEAN_UNREACHABLE();
}
v___jp_235_:
{
lean_object* v___x_237_; lean_object* v___x_239_; 
v___x_237_ = lean_array_fset(v_xs_x27_234_, v_j_225_, v___y_236_);
lean_dec(v_j_225_);
if (v_isShared_230_ == 0)
{
lean_ctor_set(v___x_229_, 0, v___x_237_);
v___x_239_ = v___x_229_;
goto v_reusejp_238_;
}
else
{
lean_object* v_reuseFailAlloc_240_; 
v_reuseFailAlloc_240_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_240_, 0, v___x_237_);
v___x_239_ = v_reuseFailAlloc_240_;
goto v_reusejp_238_;
}
v_reusejp_238_:
{
return v___x_239_;
}
}
}
}
}
else
{
lean_object* v_ks_269_; lean_object* v_vs_270_; lean_object* v___x_272_; uint8_t v_isShared_273_; uint8_t v_isSharedCheck_288_; 
v_ks_269_ = lean_ctor_get(v_x_217_, 0);
v_vs_270_ = lean_ctor_get(v_x_217_, 1);
v_isSharedCheck_288_ = !lean_is_exclusive(v_x_217_);
if (v_isSharedCheck_288_ == 0)
{
v___x_272_ = v_x_217_;
v_isShared_273_ = v_isSharedCheck_288_;
goto v_resetjp_271_;
}
else
{
lean_inc(v_vs_270_);
lean_inc(v_ks_269_);
lean_dec(v_x_217_);
v___x_272_ = lean_box(0);
v_isShared_273_ = v_isSharedCheck_288_;
goto v_resetjp_271_;
}
v_resetjp_271_:
{
lean_object* v___x_275_; 
if (v_isShared_273_ == 0)
{
v___x_275_ = v___x_272_;
goto v_reusejp_274_;
}
else
{
lean_object* v_reuseFailAlloc_287_; 
v_reuseFailAlloc_287_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_287_, 0, v_ks_269_);
lean_ctor_set(v_reuseFailAlloc_287_, 1, v_vs_270_);
v___x_275_ = v_reuseFailAlloc_287_;
goto v_reusejp_274_;
}
v_reusejp_274_:
{
lean_object* v_newNode_276_; size_t v___x_277_; uint8_t v___x_278_; 
v_newNode_276_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0_spec__1___redArg(v___x_275_, v_x_220_, v_x_221_);
v___x_277_ = ((size_t)7ULL);
v___x_278_ = lean_usize_dec_le(v___x_277_, v_x_219_);
if (v___x_278_ == 0)
{
lean_object* v___x_279_; lean_object* v___x_280_; uint8_t v___x_281_; 
v___x_279_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_276_);
v___x_280_ = lean_unsigned_to_nat(4u);
v___x_281_ = lean_nat_dec_lt(v___x_279_, v___x_280_);
lean_dec(v___x_279_);
if (v___x_281_ == 0)
{
lean_object* v_ks_282_; lean_object* v_vs_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; 
v_ks_282_ = lean_ctor_get(v_newNode_276_, 0);
lean_inc_ref(v_ks_282_);
v_vs_283_ = lean_ctor_get(v_newNode_276_, 1);
lean_inc_ref(v_vs_283_);
lean_dec_ref(v_newNode_276_);
v___x_284_ = lean_unsigned_to_nat(0u);
v___x_285_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0___redArg___closed__0);
v___x_286_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0_spec__2___redArg(v_x_219_, v_ks_282_, v_vs_283_, v___x_284_, v___x_285_);
lean_dec_ref(v_vs_283_);
lean_dec_ref(v_ks_282_);
return v___x_286_;
}
else
{
return v_newNode_276_;
}
}
else
{
return v_newNode_276_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0_spec__2___redArg(size_t v_depth_289_, lean_object* v_keys_290_, lean_object* v_vals_291_, lean_object* v_i_292_, lean_object* v_entries_293_){
_start:
{
lean_object* v___x_294_; uint8_t v___x_295_; 
v___x_294_ = lean_array_get_size(v_keys_290_);
v___x_295_ = lean_nat_dec_lt(v_i_292_, v___x_294_);
if (v___x_295_ == 0)
{
lean_dec(v_i_292_);
return v_entries_293_;
}
else
{
lean_object* v_k_296_; lean_object* v_v_297_; uint64_t v___y_299_; 
v_k_296_ = lean_array_fget_borrowed(v_keys_290_, v_i_292_);
v_v_297_ = lean_array_fget_borrowed(v_vals_291_, v_i_292_);
if (lean_obj_tag(v_k_296_) == 0)
{
uint64_t v___x_310_; 
v___x_310_ = 1723ULL;
v___y_299_ = v___x_310_;
goto v___jp_298_;
}
else
{
uint64_t v_hash_311_; 
v_hash_311_ = lean_ctor_get_uint64(v_k_296_, sizeof(void*)*2);
v___y_299_ = v_hash_311_;
goto v___jp_298_;
}
v___jp_298_:
{
size_t v_h_300_; size_t v___x_301_; lean_object* v___x_302_; size_t v___x_303_; size_t v___x_304_; size_t v___x_305_; size_t v_h_306_; lean_object* v___x_307_; lean_object* v___x_308_; 
v_h_300_ = lean_uint64_to_usize(v___y_299_);
v___x_301_ = ((size_t)5ULL);
v___x_302_ = lean_unsigned_to_nat(1u);
v___x_303_ = ((size_t)1ULL);
v___x_304_ = lean_usize_sub(v_depth_289_, v___x_303_);
v___x_305_ = lean_usize_mul(v___x_301_, v___x_304_);
v_h_306_ = lean_usize_shift_right(v_h_300_, v___x_305_);
v___x_307_ = lean_nat_add(v_i_292_, v___x_302_);
lean_dec(v_i_292_);
lean_inc(v_v_297_);
lean_inc(v_k_296_);
v___x_308_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0___redArg(v_entries_293_, v_h_306_, v_depth_289_, v_k_296_, v_v_297_);
v_i_292_ = v___x_307_;
v_entries_293_ = v___x_308_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_depth_312_, lean_object* v_keys_313_, lean_object* v_vals_314_, lean_object* v_i_315_, lean_object* v_entries_316_){
_start:
{
size_t v_depth_boxed_317_; lean_object* v_res_318_; 
v_depth_boxed_317_ = lean_unbox_usize(v_depth_312_);
lean_dec(v_depth_312_);
v_res_318_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0_spec__2___redArg(v_depth_boxed_317_, v_keys_313_, v_vals_314_, v_i_315_, v_entries_316_);
lean_dec_ref(v_vals_314_);
lean_dec_ref(v_keys_313_);
return v_res_318_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0___redArg___boxed(lean_object* v_x_319_, lean_object* v_x_320_, lean_object* v_x_321_, lean_object* v_x_322_, lean_object* v_x_323_){
_start:
{
size_t v_x_460__boxed_324_; size_t v_x_461__boxed_325_; lean_object* v_res_326_; 
v_x_460__boxed_324_ = lean_unbox_usize(v_x_320_);
lean_dec(v_x_320_);
v_x_461__boxed_325_ = lean_unbox_usize(v_x_321_);
lean_dec(v_x_321_);
v_res_326_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0___redArg(v_x_319_, v_x_460__boxed_324_, v_x_461__boxed_325_, v_x_322_, v_x_323_);
return v_res_326_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0___redArg(lean_object* v_x_327_, lean_object* v_x_328_, lean_object* v_x_329_){
_start:
{
uint64_t v___y_331_; 
if (lean_obj_tag(v_x_328_) == 0)
{
uint64_t v___x_335_; 
v___x_335_ = 1723ULL;
v___y_331_ = v___x_335_;
goto v___jp_330_;
}
else
{
uint64_t v_hash_336_; 
v_hash_336_ = lean_ctor_get_uint64(v_x_328_, sizeof(void*)*2);
v___y_331_ = v_hash_336_;
goto v___jp_330_;
}
v___jp_330_:
{
size_t v___x_332_; size_t v___x_333_; lean_object* v___x_334_; 
v___x_332_ = lean_uint64_to_usize(v___y_331_);
v___x_333_ = ((size_t)1ULL);
v___x_334_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0___redArg(v_x_327_, v___x_332_, v___x_333_, v_x_328_, v_x_329_);
return v___x_334_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_registerMatchEqn___redArg___lam__0(lean_object* v_eqnName_337_, lean_object* v_s_338_){
_start:
{
lean_object* v_eqns_339_; lean_object* v_splitterAltInfos_340_; lean_object* v___x_342_; uint8_t v_isShared_343_; uint8_t v_isSharedCheck_349_; 
v_eqns_339_ = lean_ctor_get(v_s_338_, 0);
v_splitterAltInfos_340_ = lean_ctor_get(v_s_338_, 1);
v_isSharedCheck_349_ = !lean_is_exclusive(v_s_338_);
if (v_isSharedCheck_349_ == 0)
{
v___x_342_ = v_s_338_;
v_isShared_343_ = v_isSharedCheck_349_;
goto v_resetjp_341_;
}
else
{
lean_inc(v_splitterAltInfos_340_);
lean_inc(v_eqns_339_);
lean_dec(v_s_338_);
v___x_342_ = lean_box(0);
v_isShared_343_ = v_isSharedCheck_349_;
goto v_resetjp_341_;
}
v_resetjp_341_:
{
lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_347_; 
v___x_344_ = lean_box(0);
v___x_345_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0___redArg(v_eqns_339_, v_eqnName_337_, v___x_344_);
if (v_isShared_343_ == 0)
{
lean_ctor_set(v___x_342_, 0, v___x_345_);
v___x_347_ = v___x_342_;
goto v_reusejp_346_;
}
else
{
lean_object* v_reuseFailAlloc_348_; 
v_reuseFailAlloc_348_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_348_, 0, v___x_345_);
lean_ctor_set(v_reuseFailAlloc_348_, 1, v_splitterAltInfos_340_);
v___x_347_ = v_reuseFailAlloc_348_;
goto v_reusejp_346_;
}
v_reusejp_346_:
{
return v___x_347_;
}
}
}
}
static lean_object* _init_l_Lean_Meta_Match_registerMatchEqn___redArg___closed__0(void){
_start:
{
lean_object* v___x_350_; lean_object* v___x_351_; 
v___x_350_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Match_instInhabitedMatchEqnsExtState_default_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Match_instInhabitedMatchEqnsExtState_default_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Match_instInhabitedMatchEqnsExtState_default_spec__0___redArg___closed__0);
v___x_351_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_351_, 0, v___x_350_);
return v___x_351_;
}
}
static lean_object* _init_l_Lean_Meta_Match_registerMatchEqn___redArg___closed__1(void){
_start:
{
lean_object* v___x_352_; lean_object* v___x_353_; 
v___x_352_ = lean_obj_once(&l_Lean_Meta_Match_registerMatchEqn___redArg___closed__0, &l_Lean_Meta_Match_registerMatchEqn___redArg___closed__0_once, _init_l_Lean_Meta_Match_registerMatchEqn___redArg___closed__0);
v___x_353_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_353_, 0, v___x_352_);
lean_ctor_set(v___x_353_, 1, v___x_352_);
return v___x_353_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_registerMatchEqn___redArg(lean_object* v_eqnName_354_, lean_object* v_a_355_){
_start:
{
lean_object* v___f_357_; lean_object* v___x_358_; lean_object* v_env_359_; lean_object* v_nextMacroScope_360_; lean_object* v_ngen_361_; lean_object* v_auxDeclNGen_362_; lean_object* v_traceState_363_; lean_object* v_recordedDeps_364_; lean_object* v_messages_365_; lean_object* v_infoState_366_; lean_object* v_snapshotTasks_367_; lean_object* v___x_369_; uint8_t v_isShared_370_; uint8_t v_isSharedCheck_383_; 
v___f_357_ = lean_alloc_closure((void*)(l_Lean_Meta_Match_registerMatchEqn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_357_, 0, v_eqnName_354_);
v___x_358_ = lean_st_ref_take(v_a_355_);
v_env_359_ = lean_ctor_get(v___x_358_, 0);
v_nextMacroScope_360_ = lean_ctor_get(v___x_358_, 1);
v_ngen_361_ = lean_ctor_get(v___x_358_, 2);
v_auxDeclNGen_362_ = lean_ctor_get(v___x_358_, 3);
v_traceState_363_ = lean_ctor_get(v___x_358_, 4);
v_recordedDeps_364_ = lean_ctor_get(v___x_358_, 6);
v_messages_365_ = lean_ctor_get(v___x_358_, 7);
v_infoState_366_ = lean_ctor_get(v___x_358_, 8);
v_snapshotTasks_367_ = lean_ctor_get(v___x_358_, 9);
v_isSharedCheck_383_ = !lean_is_exclusive(v___x_358_);
if (v_isSharedCheck_383_ == 0)
{
lean_object* v_unused_384_; 
v_unused_384_ = lean_ctor_get(v___x_358_, 5);
lean_dec(v_unused_384_);
v___x_369_ = v___x_358_;
v_isShared_370_ = v_isSharedCheck_383_;
goto v_resetjp_368_;
}
else
{
lean_inc(v_snapshotTasks_367_);
lean_inc(v_infoState_366_);
lean_inc(v_messages_365_);
lean_inc(v_recordedDeps_364_);
lean_inc(v_traceState_363_);
lean_inc(v_auxDeclNGen_362_);
lean_inc(v_ngen_361_);
lean_inc(v_nextMacroScope_360_);
lean_inc(v_env_359_);
lean_dec(v___x_358_);
v___x_369_ = lean_box(0);
v_isShared_370_ = v_isSharedCheck_383_;
goto v_resetjp_368_;
}
v_resetjp_368_:
{
lean_object* v___x_371_; lean_object* v_asyncMode_372_; lean_object* v___x_373_; lean_object* v___x_374_; uint8_t v___x_375_; lean_object* v___x_376_; lean_object* v___x_377_; lean_object* v___x_379_; 
v___x_371_ = l_Lean_Meta_Match_matchEqnsExt;
v_asyncMode_372_ = lean_ctor_get(v___x_371_, 2);
v___x_373_ = lean_box(0);
v___x_374_ = lean_box(0);
v___x_375_ = 1;
v___x_376_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v___x_371_, v_env_359_, v___f_357_, v_asyncMode_372_, v___x_374_, v___x_375_);
v___x_377_ = lean_obj_once(&l_Lean_Meta_Match_registerMatchEqn___redArg___closed__1, &l_Lean_Meta_Match_registerMatchEqn___redArg___closed__1_once, _init_l_Lean_Meta_Match_registerMatchEqn___redArg___closed__1);
if (v_isShared_370_ == 0)
{
lean_ctor_set(v___x_369_, 5, v___x_377_);
lean_ctor_set(v___x_369_, 0, v___x_376_);
v___x_379_ = v___x_369_;
goto v_reusejp_378_;
}
else
{
lean_object* v_reuseFailAlloc_382_; 
v_reuseFailAlloc_382_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_382_, 0, v___x_376_);
lean_ctor_set(v_reuseFailAlloc_382_, 1, v_nextMacroScope_360_);
lean_ctor_set(v_reuseFailAlloc_382_, 2, v_ngen_361_);
lean_ctor_set(v_reuseFailAlloc_382_, 3, v_auxDeclNGen_362_);
lean_ctor_set(v_reuseFailAlloc_382_, 4, v_traceState_363_);
lean_ctor_set(v_reuseFailAlloc_382_, 5, v___x_377_);
lean_ctor_set(v_reuseFailAlloc_382_, 6, v_recordedDeps_364_);
lean_ctor_set(v_reuseFailAlloc_382_, 7, v_messages_365_);
lean_ctor_set(v_reuseFailAlloc_382_, 8, v_infoState_366_);
lean_ctor_set(v_reuseFailAlloc_382_, 9, v_snapshotTasks_367_);
v___x_379_ = v_reuseFailAlloc_382_;
goto v_reusejp_378_;
}
v_reusejp_378_:
{
lean_object* v___x_380_; uint8_t v_tag_381_; 
v___x_380_ = lean_st_ref_put(v_a_355_, v___x_379_);
v_tag_381_ = 0;
struct lean_results_1 _res = {v___x_373_, v_tag_381_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_registerMatchEqn___redArg___boxed(lean_object* v_eqnName_385_, lean_object* v_a_386_, lean_object* v_a_387_){
_start:
{
lean_object* v_res_388_; 
{
struct lean_results_1 _res = l_Lean_Meta_Match_registerMatchEqn___redArg(v_eqnName_385_, v_a_386_);
v_res_388_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_388_, 0, _res.v0);
}
lean_dec(v_a_386_);
return v_res_388_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_registerMatchEqn(lean_object* v_eqnName_389_, lean_object* v_a_390_, lean_object* v_a_391_){
_start:
{
return l_Lean_Meta_Match_registerMatchEqn___redArg(v_eqnName_389_, v_a_391_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_registerMatchEqn___boxed(lean_object* v_eqnName_395_, lean_object* v_a_396_, lean_object* v_a_397_, lean_object* v_a_398_){
_start:
{
lean_object* v_res_399_; 
{
struct lean_results_1 _res = l_Lean_Meta_Match_registerMatchEqn(v_eqnName_395_, v_a_396_, v_a_397_);
v_res_399_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_399_, 0, _res.v0);
}
lean_dec(v_a_397_);
lean_dec_ref(v_a_396_);
return v_res_399_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0(lean_object* v_00_u03b2_400_, lean_object* v_x_401_, lean_object* v_x_402_, lean_object* v_x_403_){
_start:
{
lean_object* v___x_404_; 
v___x_404_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0___redArg(v_x_401_, v_x_402_, v_x_403_);
return v___x_404_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0(lean_object* v_00_u03b2_405_, lean_object* v_x_406_, size_t v_x_407_, size_t v_x_408_, lean_object* v_x_409_, lean_object* v_x_410_){
_start:
{
lean_object* v___x_411_; 
v___x_411_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0___redArg(v_x_406_, v_x_407_, v_x_408_, v_x_409_, v_x_410_);
return v___x_411_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0___boxed(lean_object* v_00_u03b2_412_, lean_object* v_x_413_, lean_object* v_x_414_, lean_object* v_x_415_, lean_object* v_x_416_, lean_object* v_x_417_){
_start:
{
size_t v_x_724__boxed_418_; size_t v_x_725__boxed_419_; lean_object* v_res_420_; 
v_x_724__boxed_418_ = lean_unbox_usize(v_x_414_);
lean_dec(v_x_414_);
v_x_725__boxed_419_ = lean_unbox_usize(v_x_415_);
lean_dec(v_x_415_);
v_res_420_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0(v_00_u03b2_412_, v_x_413_, v_x_724__boxed_418_, v_x_725__boxed_419_, v_x_416_, v_x_417_);
return v_res_420_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_421_, lean_object* v_n_422_, lean_object* v_k_423_, lean_object* v_v_424_){
_start:
{
lean_object* v___x_425_; 
v___x_425_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0_spec__1___redArg(v_n_422_, v_k_423_, v_v_424_);
return v___x_425_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_426_, size_t v_depth_427_, lean_object* v_keys_428_, lean_object* v_vals_429_, lean_object* v_heq_430_, lean_object* v_i_431_, lean_object* v_entries_432_){
_start:
{
lean_object* v___x_433_; 
v___x_433_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0_spec__2___redArg(v_depth_427_, v_keys_428_, v_vals_429_, v_i_431_, v_entries_432_);
return v___x_433_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_434_, lean_object* v_depth_435_, lean_object* v_keys_436_, lean_object* v_vals_437_, lean_object* v_heq_438_, lean_object* v_i_439_, lean_object* v_entries_440_){
_start:
{
size_t v_depth_boxed_441_; lean_object* v_res_442_; 
v_depth_boxed_441_ = lean_unbox_usize(v_depth_435_);
lean_dec(v_depth_435_);
v_res_442_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0_spec__2(v_00_u03b2_434_, v_depth_boxed_441_, v_keys_436_, v_vals_437_, v_heq_438_, v_i_439_, v_entries_440_);
lean_dec_ref(v_vals_437_);
lean_dec_ref(v_keys_436_);
return v_res_442_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_443_, lean_object* v_x_444_, lean_object* v_x_445_, lean_object* v_x_446_, lean_object* v_x_447_){
_start:
{
lean_object* v___x_448_; 
v___x_448_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0_spec__0_spec__1_spec__2___redArg(v_x_444_, v_x_445_, v_x_446_, v_x_447_);
return v___x_448_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_registerSplitter___redArg___lam__0(lean_object* v_splitterName_449_, lean_object* v_altInfos_450_, lean_object* v_s_451_){
_start:
{
lean_object* v_eqns_452_; lean_object* v_splitterAltInfos_453_; lean_object* v___x_455_; uint8_t v_isShared_456_; uint8_t v_isSharedCheck_461_; 
v_eqns_452_ = lean_ctor_get(v_s_451_, 0);
v_splitterAltInfos_453_ = lean_ctor_get(v_s_451_, 1);
v_isSharedCheck_461_ = !lean_is_exclusive(v_s_451_);
if (v_isSharedCheck_461_ == 0)
{
v___x_455_ = v_s_451_;
v_isShared_456_ = v_isSharedCheck_461_;
goto v_resetjp_454_;
}
else
{
lean_inc(v_splitterAltInfos_453_);
lean_inc(v_eqns_452_);
lean_dec(v_s_451_);
v___x_455_ = lean_box(0);
v_isShared_456_ = v_isSharedCheck_461_;
goto v_resetjp_454_;
}
v_resetjp_454_:
{
lean_object* v___x_457_; lean_object* v___x_459_; 
v___x_457_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Match_registerMatchEqn_spec__0___redArg(v_splitterAltInfos_453_, v_splitterName_449_, v_altInfos_450_);
if (v_isShared_456_ == 0)
{
lean_ctor_set(v___x_455_, 1, v___x_457_);
v___x_459_ = v___x_455_;
goto v_reusejp_458_;
}
else
{
lean_object* v_reuseFailAlloc_460_; 
v_reuseFailAlloc_460_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_460_, 0, v_eqns_452_);
lean_ctor_set(v_reuseFailAlloc_460_, 1, v___x_457_);
v___x_459_ = v_reuseFailAlloc_460_;
goto v_reusejp_458_;
}
v_reusejp_458_:
{
return v___x_459_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_registerSplitter___redArg(lean_object* v_splitterName_462_, lean_object* v_altInfos_463_, lean_object* v_a_464_){
_start:
{
lean_object* v___f_466_; lean_object* v___x_467_; lean_object* v_env_468_; lean_object* v_nextMacroScope_469_; lean_object* v_ngen_470_; lean_object* v_auxDeclNGen_471_; lean_object* v_traceState_472_; lean_object* v_recordedDeps_473_; lean_object* v_messages_474_; lean_object* v_infoState_475_; lean_object* v_snapshotTasks_476_; lean_object* v___x_478_; uint8_t v_isShared_479_; uint8_t v_isSharedCheck_492_; 
v___f_466_ = lean_alloc_closure((void*)(l_Lean_Meta_Match_registerSplitter___redArg___lam__0), 3, 2);
lean_closure_set(v___f_466_, 0, v_splitterName_462_);
lean_closure_set(v___f_466_, 1, v_altInfos_463_);
v___x_467_ = lean_st_ref_take(v_a_464_);
v_env_468_ = lean_ctor_get(v___x_467_, 0);
v_nextMacroScope_469_ = lean_ctor_get(v___x_467_, 1);
v_ngen_470_ = lean_ctor_get(v___x_467_, 2);
v_auxDeclNGen_471_ = lean_ctor_get(v___x_467_, 3);
v_traceState_472_ = lean_ctor_get(v___x_467_, 4);
v_recordedDeps_473_ = lean_ctor_get(v___x_467_, 6);
v_messages_474_ = lean_ctor_get(v___x_467_, 7);
v_infoState_475_ = lean_ctor_get(v___x_467_, 8);
v_snapshotTasks_476_ = lean_ctor_get(v___x_467_, 9);
v_isSharedCheck_492_ = !lean_is_exclusive(v___x_467_);
if (v_isSharedCheck_492_ == 0)
{
lean_object* v_unused_493_; 
v_unused_493_ = lean_ctor_get(v___x_467_, 5);
lean_dec(v_unused_493_);
v___x_478_ = v___x_467_;
v_isShared_479_ = v_isSharedCheck_492_;
goto v_resetjp_477_;
}
else
{
lean_inc(v_snapshotTasks_476_);
lean_inc(v_infoState_475_);
lean_inc(v_messages_474_);
lean_inc(v_recordedDeps_473_);
lean_inc(v_traceState_472_);
lean_inc(v_auxDeclNGen_471_);
lean_inc(v_ngen_470_);
lean_inc(v_nextMacroScope_469_);
lean_inc(v_env_468_);
lean_dec(v___x_467_);
v___x_478_ = lean_box(0);
v_isShared_479_ = v_isSharedCheck_492_;
goto v_resetjp_477_;
}
v_resetjp_477_:
{
lean_object* v___x_480_; lean_object* v_asyncMode_481_; lean_object* v___x_482_; lean_object* v___x_483_; uint8_t v___x_484_; lean_object* v___x_485_; lean_object* v___x_486_; lean_object* v___x_488_; 
v___x_480_ = l_Lean_Meta_Match_matchEqnsExt;
v_asyncMode_481_ = lean_ctor_get(v___x_480_, 2);
v___x_482_ = lean_box(0);
v___x_483_ = lean_box(0);
v___x_484_ = 1;
v___x_485_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v___x_480_, v_env_468_, v___f_466_, v_asyncMode_481_, v___x_483_, v___x_484_);
v___x_486_ = lean_obj_once(&l_Lean_Meta_Match_registerMatchEqn___redArg___closed__1, &l_Lean_Meta_Match_registerMatchEqn___redArg___closed__1_once, _init_l_Lean_Meta_Match_registerMatchEqn___redArg___closed__1);
if (v_isShared_479_ == 0)
{
lean_ctor_set(v___x_478_, 5, v___x_486_);
lean_ctor_set(v___x_478_, 0, v___x_485_);
v___x_488_ = v___x_478_;
goto v_reusejp_487_;
}
else
{
lean_object* v_reuseFailAlloc_491_; 
v_reuseFailAlloc_491_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_491_, 0, v___x_485_);
lean_ctor_set(v_reuseFailAlloc_491_, 1, v_nextMacroScope_469_);
lean_ctor_set(v_reuseFailAlloc_491_, 2, v_ngen_470_);
lean_ctor_set(v_reuseFailAlloc_491_, 3, v_auxDeclNGen_471_);
lean_ctor_set(v_reuseFailAlloc_491_, 4, v_traceState_472_);
lean_ctor_set(v_reuseFailAlloc_491_, 5, v___x_486_);
lean_ctor_set(v_reuseFailAlloc_491_, 6, v_recordedDeps_473_);
lean_ctor_set(v_reuseFailAlloc_491_, 7, v_messages_474_);
lean_ctor_set(v_reuseFailAlloc_491_, 8, v_infoState_475_);
lean_ctor_set(v_reuseFailAlloc_491_, 9, v_snapshotTasks_476_);
v___x_488_ = v_reuseFailAlloc_491_;
goto v_reusejp_487_;
}
v_reusejp_487_:
{
lean_object* v___x_489_; uint8_t v_tag_490_; 
v___x_489_ = lean_st_ref_put(v_a_464_, v___x_488_);
v_tag_490_ = 0;
struct lean_results_1 _res = {v___x_482_, v_tag_490_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_registerSplitter___redArg___boxed(lean_object* v_splitterName_494_, lean_object* v_altInfos_495_, lean_object* v_a_496_, lean_object* v_a_497_){
_start:
{
lean_object* v_res_498_; 
{
struct lean_results_1 _res = l_Lean_Meta_Match_registerSplitter___redArg(v_splitterName_494_, v_altInfos_495_, v_a_496_);
v_res_498_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_498_, 0, _res.v0);
}
lean_dec(v_a_496_);
return v_res_498_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_registerSplitter(lean_object* v_splitterName_499_, lean_object* v_altInfos_500_, lean_object* v_a_501_, lean_object* v_a_502_){
_start:
{
return l_Lean_Meta_Match_registerSplitter___redArg(v_splitterName_499_, v_altInfos_500_, v_a_502_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_registerSplitter___boxed(lean_object* v_splitterName_506_, lean_object* v_altInfos_507_, lean_object* v_a_508_, lean_object* v_a_509_, lean_object* v_a_510_){
_start:
{
lean_object* v_res_511_; 
{
struct lean_results_1 _res = l_Lean_Meta_Match_registerSplitter(v_splitterName_506_, v_altInfos_507_, v_a_508_, v_a_509_);
v_res_511_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_511_, 0, _res.v0);
}
lean_dec(v_a_509_);
lean_dec_ref(v_a_508_);
return v_res_511_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_getEquationsFor___boxed(lean_object* v_matchDeclName_518_, lean_object* v_a_519_, lean_object* v_a_520_, lean_object* v_a_521_, lean_object* v_a_522_, lean_object* v_a_00___x40___internal___hyg_523_){
_start:
{
lean_object* v_res_524_; 
v_res_524_ = lean_get_match_equations_for(v_matchDeclName_518_, v_a_519_, v_a_520_, v_a_521_, v_a_522_);
lean_dec(v_a_522_);
lean_dec_ref(v_a_521_);
lean_dec(v_a_520_);
lean_dec_ref(v_a_519_);
return v_res_524_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_getEquationFor___boxed(lean_object* v_matchDeclName_532_, lean_object* v_altIdx_533_, lean_object* v_a_534_, lean_object* v_a_535_, lean_object* v_a_536_, lean_object* v_a_537_, lean_object* v_a_00___x40___internal___hyg_538_){
_start:
{
lean_object* v_res_539_; 
v_res_539_ = lean_get_match_equation_for(v_matchDeclName_532_, v_altIdx_533_, v_a_534_, v_a_535_, v_a_536_, v_a_537_);
lean_dec(v_a_537_);
lean_dec_ref(v_a_536_);
lean_dec(v_a_535_);
lean_dec_ref(v_a_534_);
return v_res_539_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_genMatchCongrEqn___boxed(lean_object* v_matchDeclName_547_, lean_object* v_altIdx_548_, lean_object* v_a_549_, lean_object* v_a_550_, lean_object* v_a_551_, lean_object* v_a_552_, lean_object* v_a_00___x40___internal___hyg_553_){
_start:
{
lean_object* v_res_554_; 
v_res_554_ = lean_get_congr_match_equation_for(v_matchDeclName_547_, v_altIdx_548_, v_a_549_, v_a_550_, v_a_551_, v_a_552_);
lean_dec(v_a_552_);
lean_dec_ref(v_a_551_);
lean_dec(v_a_550_);
lean_dec_ref(v_a_549_);
return v_res_554_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_genMatchCongrEqns___boxed(lean_object* v_matchDeclName_561_, lean_object* v_a_562_, lean_object* v_a_563_, lean_object* v_a_564_, lean_object* v_a_565_, lean_object* v_a_00___x40___internal___hyg_566_){
_start:
{
lean_object* v_res_567_; 
v_res_567_ = lean_get_congr_match_equations_for(v_matchDeclName_561_, v_a_562_, v_a_563_, v_a_564_, v_a_565_);
lean_dec(v_a_565_);
lean_dec_ref(v_a_564_);
lean_dec(v_a_563_);
lean_dec_ref(v_a_562_);
return v_res_567_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_getSplitterFor___boxed(lean_object* v_matchDeclName_575_, lean_object* v_prop_576_, lean_object* v_a_577_, lean_object* v_a_578_, lean_object* v_a_579_, lean_object* v_a_580_, lean_object* v_a_00___x40___internal___hyg_581_){
_start:
{
uint8_t v_prop_boxed_582_; lean_object* v_res_583_; 
v_prop_boxed_582_ = lean_unbox(v_prop_576_);
v_res_583_ = lean_get_match_splitter_for(v_matchDeclName_575_, v_prop_boxed_582_, v_a_577_, v_a_578_, v_a_579_, v_a_580_);
lean_dec(v_a_580_);
lean_dec_ref(v_a_579_);
lean_dec(v_a_578_);
lean_dec_ref(v_a_577_);
return v_res_583_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Match_getSplitter_spec__2___redArg(lean_object* v_declName_584_, lean_object* v___y_585_){
_start:
{
lean_object* v___x_587_; lean_object* v_env_588_; lean_object* v___x_589_; uint8_t v_tag_590_; 
v___x_587_ = lean_st_ref_get(v___y_585_);
v_env_588_ = lean_ctor_get(v___x_587_, 0);
lean_inc_ref(v_env_588_);
lean_dec(v___x_587_);
v___x_589_ = l_Lean_Meta_Match_Extension_getMatcherInfo_x3f(v_env_588_, v_declName_584_);
lean_dec_ref(v_env_588_);
v_tag_590_ = 0;
struct lean_results_1 _res = {v___x_589_, v_tag_590_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Match_getSplitter_spec__2___redArg___boxed(lean_object* v_declName_591_, lean_object* v___y_592_, lean_object* v___y_593_){
_start:
{
lean_object* v_res_594_; 
{
struct lean_results_1 _res = l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Match_getSplitter_spec__2___redArg(v_declName_591_, v___y_592_);
v_res_594_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_594_, 0, _res.v0);
}
lean_dec(v___y_592_);
return v_res_594_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Match_getSplitter_spec__2(lean_object* v_declName_595_, lean_object* v___y_596_, lean_object* v___y_597_, lean_object* v___y_598_, lean_object* v___y_599_){
_start:
{
return l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Match_getSplitter_spec__2___redArg(v_declName_595_, v___y_599_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Match_getSplitter_spec__2___boxed(lean_object* v_declName_603_, lean_object* v___y_604_, lean_object* v___y_605_, lean_object* v___y_606_, lean_object* v___y_607_, lean_object* v___y_608_){
_start:
{
lean_object* v_res_609_; 
{
struct lean_results_1 _res = l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Match_getSplitter_spec__2(v_declName_603_, v___y_604_, v___y_605_, v___y_606_, v___y_607_);
v_res_609_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_609_, 0, _res.v0);
}
lean_dec(v___y_607_);
lean_dec_ref(v___y_606_);
lean_dec(v___y_605_);
lean_dec_ref(v___y_604_);
return v_res_609_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateLevelMVars___at___00Lean_Meta_Match_getSplitter_spec__3___redArg(lean_object* v_l_610_, lean_object* v___y_611_){
_start:
{
lean_object* v___x_613_; lean_object* v_mctx_614_; lean_object* v___x_615_; lean_object* v_fst_616_; lean_object* v_snd_617_; lean_object* v___x_618_; lean_object* v_cache_619_; lean_object* v_zetaDeltaFVarIds_620_; lean_object* v_postponed_621_; lean_object* v_diag_622_; lean_object* v___x_624_; uint8_t v_isShared_625_; uint8_t v_isSharedCheck_631_; 
v___x_613_ = lean_st_ref_get(v___y_611_);
v_mctx_614_ = lean_ctor_get(v___x_613_, 0);
lean_inc_ref(v_mctx_614_);
lean_dec(v___x_613_);
v___x_615_ = lean_instantiate_level_mvars(v_mctx_614_, v_l_610_);
v_fst_616_ = lean_ctor_get(v___x_615_, 0);
lean_inc(v_fst_616_);
v_snd_617_ = lean_ctor_get(v___x_615_, 1);
lean_inc(v_snd_617_);
lean_dec_ref(v___x_615_);
v___x_618_ = lean_st_ref_take(v___y_611_);
v_cache_619_ = lean_ctor_get(v___x_618_, 1);
v_zetaDeltaFVarIds_620_ = lean_ctor_get(v___x_618_, 2);
v_postponed_621_ = lean_ctor_get(v___x_618_, 3);
v_diag_622_ = lean_ctor_get(v___x_618_, 4);
v_isSharedCheck_631_ = !lean_is_exclusive(v___x_618_);
if (v_isSharedCheck_631_ == 0)
{
lean_object* v_unused_632_; 
v_unused_632_ = lean_ctor_get(v___x_618_, 0);
lean_dec(v_unused_632_);
v___x_624_ = v___x_618_;
v_isShared_625_ = v_isSharedCheck_631_;
goto v_resetjp_623_;
}
else
{
lean_inc(v_diag_622_);
lean_inc(v_postponed_621_);
lean_inc(v_zetaDeltaFVarIds_620_);
lean_inc(v_cache_619_);
lean_dec(v___x_618_);
v___x_624_ = lean_box(0);
v_isShared_625_ = v_isSharedCheck_631_;
goto v_resetjp_623_;
}
v_resetjp_623_:
{
lean_object* v___x_627_; 
if (v_isShared_625_ == 0)
{
lean_ctor_set(v___x_624_, 0, v_fst_616_);
v___x_627_ = v___x_624_;
goto v_reusejp_626_;
}
else
{
lean_object* v_reuseFailAlloc_630_; 
v_reuseFailAlloc_630_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_630_, 0, v_fst_616_);
lean_ctor_set(v_reuseFailAlloc_630_, 1, v_cache_619_);
lean_ctor_set(v_reuseFailAlloc_630_, 2, v_zetaDeltaFVarIds_620_);
lean_ctor_set(v_reuseFailAlloc_630_, 3, v_postponed_621_);
lean_ctor_set(v_reuseFailAlloc_630_, 4, v_diag_622_);
v___x_627_ = v_reuseFailAlloc_630_;
goto v_reusejp_626_;
}
v_reusejp_626_:
{
lean_object* v___x_628_; uint8_t v_tag_629_; 
v___x_628_ = lean_st_ref_put(v___y_611_, v___x_627_);
v_tag_629_ = 0;
struct lean_results_1 _res = {v_snd_617_, v_tag_629_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateLevelMVars___at___00Lean_Meta_Match_getSplitter_spec__3___redArg___boxed(lean_object* v_l_633_, lean_object* v___y_634_, lean_object* v___y_635_){
_start:
{
lean_object* v_res_636_; 
{
struct lean_results_1 _res = l_Lean_instantiateLevelMVars___at___00Lean_Meta_Match_getSplitter_spec__3___redArg(v_l_633_, v___y_634_);
v_res_636_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_636_, 0, _res.v0);
}
lean_dec(v___y_634_);
return v_res_636_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateLevelMVars___at___00Lean_Meta_Match_getSplitter_spec__3(lean_object* v_l_637_, lean_object* v___y_638_, lean_object* v___y_639_, lean_object* v___y_640_, lean_object* v___y_641_){
_start:
{
return l_Lean_instantiateLevelMVars___at___00Lean_Meta_Match_getSplitter_spec__3___redArg(v_l_637_, v___y_639_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateLevelMVars___at___00Lean_Meta_Match_getSplitter_spec__3___boxed(lean_object* v_l_645_, lean_object* v___y_646_, lean_object* v___y_647_, lean_object* v___y_648_, lean_object* v___y_649_, lean_object* v___y_650_){
_start:
{
lean_object* v_res_651_; 
{
struct lean_results_1 _res = l_Lean_instantiateLevelMVars___at___00Lean_Meta_Match_getSplitter_spec__3(v_l_645_, v___y_646_, v___y_647_, v___y_648_, v___y_649_);
v_res_651_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_651_, 0, _res.v0);
}
lean_dec(v___y_649_);
lean_dec_ref(v___y_648_);
lean_dec(v___y_647_);
lean_dec_ref(v___y_646_);
return v_res_651_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Match_getSplitter_spec__1_spec__2(lean_object* v_msgData_652_, lean_object* v___y_653_, lean_object* v___y_654_, lean_object* v___y_655_, lean_object* v___y_656_){
_start:
{
lean_object* v___x_658_; lean_object* v_env_659_; uint8_t v___x_660_; lean_object* v_env_661_; lean_object* v___x_662_; lean_object* v_toCold_663_; lean_object* v_mctx_664_; lean_object* v_lctx_665_; lean_object* v_options_666_; lean_object* v___x_667_; lean_object* v___x_668_; uint8_t v_tag_669_; 
v___x_658_ = lean_st_ref_get(v___y_656_);
v_env_659_ = lean_ctor_get(v___x_658_, 0);
lean_inc_ref(v_env_659_);
lean_dec(v___x_658_);
v___x_660_ = 0;
v_env_661_ = l_Lean_Environment_setRecordingDeps(v_env_659_, v___x_660_);
v___x_662_ = lean_st_ref_get(v___y_654_);
v_toCold_663_ = lean_ctor_get(v___y_655_, 0);
v_mctx_664_ = lean_ctor_get(v___x_662_, 0);
lean_inc_ref(v_mctx_664_);
lean_dec(v___x_662_);
v_lctx_665_ = lean_ctor_get(v___y_653_, 2);
v_options_666_ = lean_ctor_get(v_toCold_663_, 2);
lean_inc_ref(v_options_666_);
lean_inc_ref(v_lctx_665_);
v___x_667_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_667_, 0, v_env_661_);
lean_ctor_set(v___x_667_, 1, v_mctx_664_);
lean_ctor_set(v___x_667_, 2, v_lctx_665_);
lean_ctor_set(v___x_667_, 3, v_options_666_);
v___x_668_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_668_, 0, v___x_667_);
lean_ctor_set(v___x_668_, 1, v_msgData_652_);
v_tag_669_ = 0;
struct lean_results_1 _res = {v___x_668_, v_tag_669_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Match_getSplitter_spec__1_spec__2___boxed(lean_object* v_msgData_670_, lean_object* v___y_671_, lean_object* v___y_672_, lean_object* v___y_673_, lean_object* v___y_674_, lean_object* v___y_675_){
_start:
{
lean_object* v_res_676_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Match_getSplitter_spec__1_spec__2(v_msgData_670_, v___y_671_, v___y_672_, v___y_673_, v___y_674_);
v_res_676_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_676_, 0, _res.v0);
}
lean_dec(v___y_674_);
lean_dec_ref(v___y_673_);
lean_dec(v___y_672_);
lean_dec_ref(v___y_671_);
return v_res_676_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Match_getSplitter_spec__1___redArg(lean_object* v_msg_677_, lean_object* v___y_678_, lean_object* v___y_679_, lean_object* v___y_680_, lean_object* v___y_681_){
_start:
{
lean_object* v_ref_683_; lean_object* v___y_684_; uint8_t v___y_685_; lean_object* v___x_686_; uint8_t v_tag_687_; 
v_ref_683_ = lean_ctor_get(v___y_680_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Match_getSplitter_spec__1_spec__2(v_msg_677_, v___y_678_, v___y_679_, v___y_680_, v___y_681_);
v___y_684_ = _res.v0;
v___y_685_ = _res.v1;
}
lean_inc(v_ref_683_);
v___x_686_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_686_, 0, v_ref_683_);
lean_ctor_set(v___x_686_, 1, v___y_684_);
v_tag_687_ = 1;
struct lean_results_1 _res = {v___x_686_, v_tag_687_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Match_getSplitter_spec__1___redArg___boxed(lean_object* v_msg_688_, lean_object* v___y_689_, lean_object* v___y_690_, lean_object* v___y_691_, lean_object* v___y_692_, lean_object* v___y_693_){
_start:
{
lean_object* v_res_694_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Match_getSplitter_spec__1___redArg(v_msg_688_, v___y_689_, v___y_690_, v___y_691_, v___y_692_);
v_res_694_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_694_, 0, _res.v0);
}
lean_dec(v___y_692_);
lean_dec_ref(v___y_691_);
lean_dec(v___y_690_);
lean_dec_ref(v___y_689_);
return v_res_694_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0_spec__0_spec__3___redArg(lean_object* v_keys_695_, lean_object* v_vals_696_, lean_object* v_k_697_, lean_object* v_miss_698_, size_t v_i_699_){
_start:
{
size_t v___x_700_; uint8_t v___x_701_; 
v___x_700_ = lean_array_size(v_keys_695_);
v___x_701_ = lean_usize_dec_lt(v_i_699_, v___x_700_);
if (v___x_701_ == 0)
{
lean_inc(v_miss_698_);
return v_miss_698_;
}
else
{
lean_object* v_key_702_; uint8_t v___x_703_; 
v_key_702_ = lean_array_uget_borrowed(v_keys_695_, v_i_699_);
v___x_703_ = lean_name_eq(v_k_697_, v_key_702_);
if (v___x_703_ == 0)
{
size_t v___x_704_; size_t v___x_705_; 
v___x_704_ = ((size_t)1ULL);
v___x_705_ = lean_usize_add(v_i_699_, v___x_704_);
v_i_699_ = v___x_705_;
goto _start;
}
else
{
lean_object* v___x_707_; lean_object* v___x_708_; 
v___x_707_ = lean_array_uget_borrowed(v_vals_696_, v_i_699_);
lean_inc(v___x_707_);
v___x_708_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_708_, 0, v___x_707_);
return v___x_708_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0_spec__0_spec__3___redArg___boxed(lean_object* v_keys_709_, lean_object* v_vals_710_, lean_object* v_k_711_, lean_object* v_miss_712_, lean_object* v_i_713_){
_start:
{
size_t v_i_boxed_714_; lean_object* v_res_715_; 
v_i_boxed_714_ = lean_unbox_usize(v_i_713_);
lean_dec(v_i_713_);
v_res_715_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0_spec__0_spec__3___redArg(v_keys_709_, v_vals_710_, v_k_711_, v_miss_712_, v_i_boxed_714_);
lean_dec(v_miss_712_);
lean_dec(v_k_711_);
lean_dec_ref(v_vals_710_);
lean_dec_ref(v_keys_709_);
return v_res_715_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0_spec__0___redArg(lean_object* v_x_716_, size_t v_x_717_, lean_object* v_x_718_){
_start:
{
if (lean_ptr_tag(v_x_716_) == 0)
{
lean_object* v_es_719_; lean_object* v___x_720_; size_t v___x_721_; size_t v___x_722_; lean_object* v_j_723_; lean_object* v___x_724_; 
v_es_719_ = lean_ctor_get(v_x_716_, 0);
v___x_720_ = lean_box(2);
v___x_721_ = ((size_t)31ULL);
v___x_722_ = lean_usize_land(v_x_717_, v___x_721_);
v_j_723_ = lean_usize_to_nat(v___x_722_);
v___x_724_ = lean_array_get_borrowed(v___x_720_, v_es_719_, v_j_723_);
lean_dec(v_j_723_);
switch(lean_obj_tag(v___x_724_))
{
case 0:
{
lean_object* v_key_725_; lean_object* v_val_726_; uint8_t v___x_727_; 
v_key_725_ = lean_ctor_get(v___x_724_, 0);
v_val_726_ = lean_ctor_get(v___x_724_, 1);
v___x_727_ = lean_name_eq(v_x_718_, v_key_725_);
if (v___x_727_ == 0)
{
lean_object* v___x_728_; 
v___x_728_ = lean_box(0);
return v___x_728_;
}
else
{
lean_object* v___x_729_; 
lean_inc(v_val_726_);
v___x_729_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_729_, 0, v_val_726_);
return v___x_729_;
}
}
case 1:
{
lean_object* v_node_730_; size_t v___x_731_; size_t v___x_732_; 
v_node_730_ = lean_ctor_get(v___x_724_, 0);
v___x_731_ = ((size_t)5ULL);
v___x_732_ = lean_usize_shift_right(v_x_717_, v___x_731_);
v_x_716_ = v_node_730_;
v_x_717_ = v___x_732_;
goto _start;
}
case 2:
{
lean_object* v___x_734_; 
v___x_734_ = lean_box(0);
return v___x_734_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_735_; lean_object* v_vs_736_; lean_object* v___x_737_; size_t v_i_738_; lean_object* v___x_739_; 
v_ks_735_ = lean_ctor_get(v_x_716_, 0);
v_vs_736_ = lean_ctor_get(v_x_716_, 1);
v___x_737_ = lean_box(0);
v_i_738_ = ((size_t)0ULL);
v___x_739_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0_spec__0_spec__3___redArg(v_ks_735_, v_vs_736_, v_x_718_, v___x_737_, v_i_738_);
return v___x_739_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0_spec__0___redArg___boxed(lean_object* v_x_740_, lean_object* v_x_741_, lean_object* v_x_742_){
_start:
{
size_t v_x_2754__boxed_743_; lean_object* v_res_744_; 
v_x_2754__boxed_743_ = lean_unbox_usize(v_x_741_);
lean_dec(v_x_741_);
v_res_744_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0_spec__0___redArg(v_x_740_, v_x_2754__boxed_743_, v_x_742_);
lean_dec(v_x_742_);
lean_dec_ref(v_x_740_);
return v_res_744_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0___redArg(lean_object* v_x_745_, lean_object* v_x_746_){
_start:
{
uint64_t v___y_748_; 
if (lean_obj_tag(v_x_746_) == 0)
{
uint64_t v___x_751_; 
v___x_751_ = 1723ULL;
v___y_748_ = v___x_751_;
goto v___jp_747_;
}
else
{
uint64_t v_hash_752_; 
v_hash_752_ = lean_ctor_get_uint64(v_x_746_, sizeof(void*)*2);
v___y_748_ = v_hash_752_;
goto v___jp_747_;
}
v___jp_747_:
{
size_t v___x_749_; lean_object* v___x_750_; 
v___x_749_ = lean_uint64_to_usize(v___y_748_);
v___x_750_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0_spec__0___redArg(v_x_745_, v___x_749_, v_x_746_);
return v___x_750_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0___redArg___boxed(lean_object* v_x_753_, lean_object* v_x_754_){
_start:
{
lean_object* v_res_755_; 
v_res_755_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0___redArg(v_x_753_, v_x_754_);
lean_dec(v_x_754_);
lean_dec_ref(v_x_753_);
return v_res_755_;
}
}
static lean_object* _init_l_Lean_Meta_Match_getSplitter___closed__2(void){
_start:
{
lean_object* v___x_759_; lean_object* v___x_760_; 
v___x_759_ = ((lean_object*)(l_Lean_Meta_Match_getSplitter___closed__1));
v___x_760_ = l_Lean_stringToMessageData(v___x_759_);
return v___x_760_;
}
}
static lean_object* _init_l_Lean_Meta_Match_getSplitter___closed__4(void){
_start:
{
lean_object* v___x_762_; lean_object* v___x_763_; 
v___x_762_ = ((lean_object*)(l_Lean_Meta_Match_getSplitter___closed__3));
v___x_763_ = l_Lean_stringToMessageData(v___x_762_);
return v___x_763_;
}
}
static lean_object* _init_l_Lean_Meta_Match_getSplitter___closed__7(void){
_start:
{
lean_object* v___x_767_; lean_object* v___x_768_; 
v___x_767_ = ((lean_object*)(l_Lean_Meta_Match_getSplitter___closed__6));
v___x_768_ = l_Lean_stringToMessageData(v___x_767_);
return v___x_768_;
}
}
static lean_object* _init_l_Lean_Meta_Match_getSplitter___closed__9(void){
_start:
{
lean_object* v___x_770_; lean_object* v___x_771_; 
v___x_770_ = ((lean_object*)(l_Lean_Meta_Match_getSplitter___closed__8));
v___x_771_ = l_Lean_stringToMessageData(v___x_770_);
return v___x_771_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_getSplitter(lean_object* v_matchDeclName_772_, lean_object* v_us_773_, lean_object* v_a_774_, lean_object* v_a_775_, lean_object* v_a_776_, lean_object* v_a_777_){
_start:
{
lean_object* v___x_779_; uint8_t v_fst_781_; lean_object* v_fst_782_; lean_object* v_snd_783_; lean_object* v___y_784_; lean_object* v___y_785_; lean_object* v___y_786_; lean_object* v___y_787_; lean_object* v___x_817_; lean_object* v___y_818_; uint8_t v___y_819_; 
v___x_779_ = l_Lean_Meta_Match_instInhabitedMatchEqnsExtState_default;
v___x_817_ = lean_box(0);
lean_inc(v_matchDeclName_772_);
{
struct lean_results_1 _res = l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_Match_getSplitter_spec__2___redArg(v_matchDeclName_772_, v_a_777_);
v___y_818_ = _res.v0;
v___y_819_ = _res.v1;
}
if (lean_obj_tag(v___y_818_) == 1)
{
lean_object* v_val_820_; lean_object* v_uElimPos_x3f_821_; 
v_val_820_ = lean_ctor_get(v___y_818_, 0);
lean_inc(v_val_820_);
lean_dec_ref_known(v___y_818_, 1);
v_uElimPos_x3f_821_ = lean_ctor_get(v_val_820_, 3);
lean_inc(v_uElimPos_x3f_821_);
lean_dec(v_val_820_);
if (!lean_is_scalar(v_uElimPos_x3f_821_))
{
lean_object* v_val_823_; lean_object* v___x_824_; lean_object* v___y_825_; uint8_t v___y_826_; lean_object* v___x_827_; uint8_t v___x_828_; 
v_val_823_ = lean_ctor_get(v_uElimPos_x3f_821_, 0);
lean_inc(v_val_823_);
v___x_824_ = l_List_get_x21Internal___redArg(v___x_817_, v_us_773_, v_val_823_);
{
struct lean_results_1 _res = l_Lean_instantiateLevelMVars___at___00Lean_Meta_Match_getSplitter_spec__3___redArg(v___x_824_, v_a_775_);
v___y_825_ = _res.v0;
v___y_826_ = _res.v1;
}
v___x_827_ = l_Lean_Level_normalize(v___y_825_);
lean_dec(v___y_825_);
v___x_828_ = l_Lean_Level_isZero(v___x_827_);
lean_dec(v___x_827_);
if (v___x_828_ == 0)
{
v_fst_781_ = v___x_828_;
v_fst_782_ = v_us_773_;
v_snd_783_ = v_uElimPos_x3f_821_;
v___y_784_ = v_a_774_;
v___y_785_ = v_a_775_;
v___y_786_ = v_a_776_;
v___y_787_ = v_a_777_;
goto v___jp_780_;
}
else
{
lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v___x_831_; 
lean_inc(v_val_823_);
lean_dec_ref_known(v_uElimPos_x3f_821_, 1);
v___x_829_ = ((lean_object*)(l_Lean_Meta_Match_getSplitter___closed__5));
lean_inc(v_us_773_);
v___x_830_ = l___private_Init_Data_List_Impl_0__List_eraseIdxTR_go(lean_box(0), v_us_773_, v_us_773_, v_val_823_, v___x_829_);
lean_dec(v_us_773_);
v___x_831_ = lean_box(0);
v_fst_781_ = v___x_828_;
v_fst_782_ = v___x_830_;
v_snd_783_ = v___x_831_;
v___y_784_ = v_a_774_;
v___y_785_ = v_a_775_;
v___y_786_ = v_a_776_;
v___y_787_ = v_a_777_;
goto v___jp_780_;
}
}
else
{
uint8_t v___x_822_; 
v___x_822_ = 1;
v_fst_781_ = v___x_822_;
v_fst_782_ = v_us_773_;
v_snd_783_ = v_uElimPos_x3f_821_;
v___y_784_ = v_a_774_;
v___y_785_ = v_a_775_;
v___y_786_ = v_a_776_;
v___y_787_ = v_a_777_;
goto v___jp_780_;
}
}
else
{
lean_object* v___x_832_; lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___x_836_; 
lean_dec(v___y_818_);
lean_dec(v_us_773_);
v___x_832_ = lean_obj_once(&l_Lean_Meta_Match_getSplitter___closed__7, &l_Lean_Meta_Match_getSplitter___closed__7_once, _init_l_Lean_Meta_Match_getSplitter___closed__7);
v___x_833_ = l_Lean_MessageData_ofName(v_matchDeclName_772_);
v___x_834_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_834_, 0, v___x_832_);
lean_ctor_set(v___x_834_, 1, v___x_833_);
v___x_835_ = lean_obj_once(&l_Lean_Meta_Match_getSplitter___closed__9, &l_Lean_Meta_Match_getSplitter___closed__9_once, _init_l_Lean_Meta_Match_getSplitter___closed__9);
v___x_836_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_836_, 0, v___x_834_);
lean_ctor_set(v___x_836_, 1, v___x_835_);
return l_Lean_throwError___at___00Lean_Meta_Match_getSplitter_spec__1___redArg(v___x_836_, v_a_774_, v_a_775_, v_a_776_, v_a_777_);
}
v___jp_780_:
{
lean_object* v___x_788_; 
lean_inc(v_matchDeclName_772_);
v___x_788_ = lean_get_match_splitter_for(v_matchDeclName_772_, v_fst_781_, v___y_784_, v___y_785_, v___y_786_, v___y_787_);
if (lean_ptr_tag(v___x_788_) == 0)
{
lean_object* v_a_789_; lean_object* v___x_790_; lean_object* v_env_791_; lean_object* v___x_792_; lean_object* v___x_793_; uint8_t v___x_794_; lean_object* v___x_795_; lean_object* v_splitterAltInfos_796_; lean_object* v___x_798_; uint8_t v_isShared_799_; uint8_t v_isSharedCheck_813_; 
v_a_789_ = lean_ctor_get(v___x_788_, 0);
lean_inc_n(v_a_789_, 2);
lean_dec_ref_known(v___x_788_, 1);
v___x_790_ = lean_st_ref_get(v___y_787_);
v_env_791_ = lean_ctor_get(v___x_790_, 0);
lean_inc_ref(v_env_791_);
lean_dec(v___x_790_);
v___x_792_ = l_Lean_Meta_Match_matchEqnsExt;
v___x_793_ = ((lean_object*)(l_Lean_Meta_Match_getSplitter___closed__0));
v___x_794_ = 0;
v___x_795_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_779_, v___x_792_, v_env_791_, v___x_793_, v_a_789_, v___x_794_);
lean_dec_ref(v_env_791_);
v_splitterAltInfos_796_ = lean_ctor_get(v___x_795_, 1);
v_isSharedCheck_813_ = !lean_is_exclusive(v___x_795_);
if (v_isSharedCheck_813_ == 0)
{
lean_object* v_unused_814_; 
v_unused_814_ = lean_ctor_get(v___x_795_, 0);
lean_dec(v_unused_814_);
v___x_798_ = v___x_795_;
v_isShared_799_ = v_isSharedCheck_813_;
goto v_resetjp_797_;
}
else
{
lean_inc(v_splitterAltInfos_796_);
lean_dec(v___x_795_);
v___x_798_ = lean_box(0);
v_isShared_799_ = v_isSharedCheck_813_;
goto v_resetjp_797_;
}
v_resetjp_797_:
{
lean_object* v___x_800_; 
v___x_800_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0___redArg(v_splitterAltInfos_796_, v_a_789_);
lean_dec_ref(v_splitterAltInfos_796_);
if (lean_obj_tag(v___x_800_) == 1)
{
lean_object* v_val_801_; lean_object* v___x_802_; uint8_t v_tag_803_; 
lean_del_object(v___x_798_);
lean_dec(v_matchDeclName_772_);
v_val_801_ = lean_ctor_get(v___x_800_, 0);
lean_inc(v_val_801_);
lean_dec_ref_known(v___x_800_, 1);
v___x_802_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_802_, 0, v_a_789_);
lean_ctor_set(v___x_802_, 1, v_fst_782_);
lean_ctor_set(v___x_802_, 2, v_snd_783_);
lean_ctor_set(v___x_802_, 3, v_val_801_);
v_tag_803_ = 0;
struct lean_results_1 _res = {v___x_802_, v_tag_803_};
return _res;
}
else
{
lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___x_807_; 
lean_dec(v___x_800_);
lean_dec(v_a_789_);
lean_dec(v_snd_783_);
lean_dec(v_fst_782_);
v___x_804_ = lean_obj_once(&l_Lean_Meta_Match_getSplitter___closed__2, &l_Lean_Meta_Match_getSplitter___closed__2_once, _init_l_Lean_Meta_Match_getSplitter___closed__2);
v___x_805_ = l_Lean_MessageData_ofName(v_matchDeclName_772_);
if (v_isShared_799_ == 0)
{
lean_ctor_set_tag(v___x_798_, 8);
lean_ctor_set(v___x_798_, 1, v___x_805_);
lean_ctor_set(v___x_798_, 0, v___x_804_);
v___x_807_ = v___x_798_;
goto v_reusejp_806_;
}
else
{
lean_object* v_reuseFailAlloc_812_; 
v_reuseFailAlloc_812_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_812_, 0, v___x_804_);
lean_ctor_set(v_reuseFailAlloc_812_, 1, v___x_805_);
v___x_807_ = v_reuseFailAlloc_812_;
goto v_reusejp_806_;
}
v_reusejp_806_:
{
lean_object* v___x_808_; lean_object* v___x_809_; 
v___x_808_ = lean_obj_once(&l_Lean_Meta_Match_getSplitter___closed__4, &l_Lean_Meta_Match_getSplitter___closed__4_once, _init_l_Lean_Meta_Match_getSplitter___closed__4);
v___x_809_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_809_, 0, v___x_807_);
lean_ctor_set(v___x_809_, 1, v___x_808_);
return l_Lean_throwError___at___00Lean_Meta_Match_getSplitter_spec__1___redArg(v___x_809_, v___y_784_, v___y_785_, v___y_786_, v___y_787_);
}
}
}
}
else
{
lean_object* v_a_815_; uint8_t v_tag_816_; 
lean_dec(v_snd_783_);
lean_dec(v_fst_782_);
lean_dec(v_matchDeclName_772_);
v_a_815_ = lean_ctor_get(v___x_788_, 0);
lean_inc(v_a_815_);
lean_dec_ref_known(v___x_788_, 1);
v_tag_816_ = 1;
struct lean_results_1 _res = {v_a_815_, v_tag_816_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_getSplitter___boxed(lean_object* v_matchDeclName_839_, lean_object* v_us_840_, lean_object* v_a_841_, lean_object* v_a_842_, lean_object* v_a_843_, lean_object* v_a_844_, lean_object* v_a_845_){
_start:
{
lean_object* v_res_846_; 
{
struct lean_results_1 _res = l_Lean_Meta_Match_getSplitter(v_matchDeclName_839_, v_us_840_, v_a_841_, v_a_842_, v_a_843_, v_a_844_);
v_res_846_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_846_, 0, _res.v0);
}
lean_dec(v_a_844_);
lean_dec_ref(v_a_843_);
lean_dec(v_a_842_);
lean_dec_ref(v_a_841_);
return v_res_846_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0(lean_object* v_00_u03b2_847_, lean_object* v_x_848_, lean_object* v_x_849_){
_start:
{
lean_object* v___x_850_; 
v___x_850_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0___redArg(v_x_848_, v_x_849_);
return v___x_850_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0___boxed(lean_object* v_00_u03b2_851_, lean_object* v_x_852_, lean_object* v_x_853_){
_start:
{
lean_object* v_res_854_; 
v_res_854_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0(v_00_u03b2_851_, v_x_852_, v_x_853_);
lean_dec(v_x_853_);
lean_dec_ref(v_x_852_);
return v_res_854_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Match_getSplitter_spec__1(lean_object* v_00_u03b1_855_, lean_object* v_msg_856_, lean_object* v___y_857_, lean_object* v___y_858_, lean_object* v___y_859_, lean_object* v___y_860_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_Match_getSplitter_spec__1___redArg(v_msg_856_, v___y_857_, v___y_858_, v___y_859_, v___y_860_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Match_getSplitter_spec__1___boxed(lean_object* v_00_u03b1_864_, lean_object* v_msg_865_, lean_object* v___y_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_, lean_object* v___y_870_){
_start:
{
lean_object* v_res_871_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Match_getSplitter_spec__1(v_00_u03b1_864_, v_msg_865_, v___y_866_, v___y_867_, v___y_868_, v___y_869_);
v_res_871_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_871_, 0, _res.v0);
}
lean_dec(v___y_869_);
lean_dec_ref(v___y_868_);
lean_dec(v___y_867_);
lean_dec_ref(v___y_866_);
return v_res_871_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0_spec__0(lean_object* v_00_u03b2_872_, lean_object* v_x_873_, size_t v_x_874_, lean_object* v_x_875_){
_start:
{
lean_object* v___x_876_; 
v___x_876_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0_spec__0___redArg(v_x_873_, v_x_874_, v_x_875_);
return v___x_876_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0_spec__0___boxed(lean_object* v_00_u03b2_877_, lean_object* v_x_878_, lean_object* v_x_879_, lean_object* v_x_880_){
_start:
{
size_t v_x_3021__boxed_881_; lean_object* v_res_882_; 
v_x_3021__boxed_881_ = lean_unbox_usize(v_x_879_);
lean_dec(v_x_879_);
v_res_882_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0_spec__0(v_00_u03b2_877_, v_x_878_, v_x_3021__boxed_881_, v_x_880_);
lean_dec(v_x_880_);
lean_dec_ref(v_x_878_);
return v_res_882_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0_spec__0_spec__3(lean_object* v_00_u03b2_883_, lean_object* v_keys_884_, lean_object* v_vals_885_, lean_object* v_heq_886_, lean_object* v_k_887_, lean_object* v_miss_888_, size_t v_i_889_){
_start:
{
lean_object* v___x_890_; 
v___x_890_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0_spec__0_spec__3___redArg(v_keys_884_, v_vals_885_, v_k_887_, v_miss_888_, v_i_889_);
return v___x_890_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0_spec__0_spec__3___boxed(lean_object* v_00_u03b2_891_, lean_object* v_keys_892_, lean_object* v_vals_893_, lean_object* v_heq_894_, lean_object* v_k_895_, lean_object* v_miss_896_, lean_object* v_i_897_){
_start:
{
size_t v_i_boxed_898_; lean_object* v_res_899_; 
v_i_boxed_898_ = lean_unbox_usize(v_i_897_);
lean_dec(v_i_897_);
v_res_899_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Match_getSplitter_spec__0_spec__0_spec__3(v_00_u03b2_891_, v_keys_892_, v_vals_893_, v_heq_894_, v_k_895_, v_miss_896_, v_i_boxed_898_);
lean_dec(v_miss_896_);
lean_dec(v_k_895_);
lean_dec_ref(v_vals_893_);
lean_dec_ref(v_keys_892_);
return v_res_899_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_900_, lean_object* v_k_901_, uint8_t v_miss_902_, size_t v_i_903_){
_start:
{
size_t v___x_904_; uint8_t v___x_905_; 
v___x_904_ = lean_array_size(v_keys_900_);
v___x_905_ = lean_usize_dec_lt(v_i_903_, v___x_904_);
if (v___x_905_ == 0)
{
return v_miss_902_;
}
else
{
lean_object* v_key_906_; uint8_t v___x_907_; 
v_key_906_ = lean_array_uget_borrowed(v_keys_900_, v_i_903_);
v___x_907_ = lean_name_eq(v_k_901_, v_key_906_);
if (v___x_907_ == 0)
{
size_t v___x_908_; size_t v___x_909_; 
v___x_908_ = ((size_t)1ULL);
v___x_909_ = lean_usize_add(v_i_903_, v___x_908_);
v_i_903_ = v___x_909_;
goto _start;
}
else
{
return v___x_907_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_911_, lean_object* v_k_912_, lean_object* v_miss_913_, lean_object* v_i_914_){
_start:
{
uint8_t v_miss_boxed_915_; size_t v_i_boxed_916_; uint8_t v_res_917_; lean_object* v_r_918_; 
v_miss_boxed_915_ = lean_unbox(v_miss_913_);
v_i_boxed_916_ = lean_unbox_usize(v_i_914_);
lean_dec(v_i_914_);
v_res_917_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0_spec__0_spec__1___redArg(v_keys_911_, v_k_912_, v_miss_boxed_915_, v_i_boxed_916_);
lean_dec(v_k_912_);
lean_dec_ref(v_keys_911_);
v_r_918_ = lean_box(v_res_917_);
return v_r_918_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0_spec__0___redArg(lean_object* v_x_919_, size_t v_x_920_, lean_object* v_x_921_){
_start:
{
if (lean_ptr_tag(v_x_919_) == 0)
{
lean_object* v_es_922_; lean_object* v___x_923_; size_t v___x_924_; size_t v___x_925_; lean_object* v_j_926_; lean_object* v___x_927_; 
v_es_922_ = lean_ctor_get(v_x_919_, 0);
v___x_923_ = lean_box(2);
v___x_924_ = ((size_t)31ULL);
v___x_925_ = lean_usize_land(v_x_920_, v___x_924_);
v_j_926_ = lean_usize_to_nat(v___x_925_);
v___x_927_ = lean_array_get_borrowed(v___x_923_, v_es_922_, v_j_926_);
lean_dec(v_j_926_);
switch(lean_obj_tag(v___x_927_))
{
case 0:
{
lean_object* v_key_928_; uint8_t v___x_929_; 
v_key_928_ = lean_ctor_get(v___x_927_, 0);
v___x_929_ = lean_name_eq(v_x_921_, v_key_928_);
return v___x_929_;
}
case 1:
{
lean_object* v_node_930_; size_t v___x_931_; size_t v___x_932_; 
v_node_930_ = lean_ctor_get(v___x_927_, 0);
v___x_931_ = ((size_t)5ULL);
v___x_932_ = lean_usize_shift_right(v_x_920_, v___x_931_);
v_x_919_ = v_node_930_;
v_x_920_ = v___x_932_;
goto _start;
}
case 2:
{
uint8_t v___x_934_; 
v___x_934_ = 0;
return v___x_934_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_935_; uint8_t v___x_936_; size_t v_i_937_; uint8_t v___x_938_; 
v_ks_935_ = lean_ctor_get(v_x_919_, 0);
v___x_936_ = 0;
v_i_937_ = ((size_t)0ULL);
v___x_938_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0_spec__0_spec__1___redArg(v_ks_935_, v_x_921_, v___x_936_, v_i_937_);
return v___x_938_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0_spec__0___redArg___boxed(lean_object* v_x_939_, lean_object* v_x_940_, lean_object* v_x_941_){
_start:
{
size_t v_x_265__boxed_942_; uint8_t v_res_943_; lean_object* v_r_944_; 
v_x_265__boxed_942_ = lean_unbox_usize(v_x_940_);
lean_dec(v_x_940_);
v_res_943_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0_spec__0___redArg(v_x_939_, v_x_265__boxed_942_, v_x_941_);
lean_dec(v_x_941_);
lean_dec_ref(v_x_939_);
v_r_944_ = lean_box(v_res_943_);
return v_r_944_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0___redArg(lean_object* v_x_945_, lean_object* v_x_946_){
_start:
{
uint64_t v___y_948_; 
if (lean_obj_tag(v_x_946_) == 0)
{
uint64_t v___x_951_; 
v___x_951_ = 1723ULL;
v___y_948_ = v___x_951_;
goto v___jp_947_;
}
else
{
uint64_t v_hash_952_; 
v_hash_952_ = lean_ctor_get_uint64(v_x_946_, sizeof(void*)*2);
v___y_948_ = v_hash_952_;
goto v___jp_947_;
}
v___jp_947_:
{
size_t v___x_949_; uint8_t v___x_950_; 
v___x_949_ = lean_uint64_to_usize(v___y_948_);
v___x_950_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0_spec__0___redArg(v_x_945_, v___x_949_, v_x_946_);
return v___x_950_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0___redArg___boxed(lean_object* v_x_953_, lean_object* v_x_954_){
_start:
{
uint8_t v_res_955_; lean_object* v_r_956_; 
v_res_955_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0___redArg(v_x_953_, v_x_954_);
lean_dec(v_x_954_);
lean_dec_ref(v_x_953_);
v_r_956_ = lean_box(v_res_955_);
return v_r_956_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Match_isMatchEqnTheorem(lean_object* v_env_957_, lean_object* v_declName_958_){
_start:
{
lean_object* v___x_959_; 
v___x_959_ = l_Lean_Name_eraseMacroScopes(v_declName_958_);
if (lean_obj_tag(v___x_959_) == 1)
{
lean_object* v_str_960_; uint8_t v___x_961_; 
v_str_960_ = lean_ctor_get(v___x_959_, 1);
lean_inc_ref(v_str_960_);
lean_dec_ref_known(v___x_959_, 2);
v___x_961_ = l_Lean_Meta_isEqnLikeSuffix(v_str_960_);
if (v___x_961_ == 0)
{
lean_dec(v_declName_958_);
return v___x_961_;
}
else
{
lean_object* v___x_962_; uint8_t v___x_963_; lean_object* v___x_964_; lean_object* v___x_965_; lean_object* v___x_966_; lean_object* v_eqns_967_; uint8_t v___x_968_; 
v___x_962_ = l_Lean_Meta_Match_instInhabitedMatchEqnsExtState_default;
v___x_963_ = 0;
v___x_964_ = l_Lean_Meta_Match_matchEqnsExt;
v___x_965_ = ((lean_object*)(l_Lean_Meta_Match_getSplitter___closed__0));
lean_inc(v_declName_958_);
v___x_966_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_962_, v___x_964_, v_env_957_, v___x_965_, v_declName_958_, v___x_963_);
v_eqns_967_ = lean_ctor_get(v___x_966_, 0);
lean_inc_ref(v_eqns_967_);
lean_dec(v___x_966_);
v___x_968_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0___redArg(v_eqns_967_, v_declName_958_);
lean_dec(v_declName_958_);
lean_dec_ref(v_eqns_967_);
return v___x_968_;
}
}
else
{
uint8_t v___x_969_; 
lean_dec(v___x_959_);
lean_dec(v_declName_958_);
v___x_969_ = 0;
return v___x_969_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_isMatchEqnTheorem___boxed(lean_object* v_env_970_, lean_object* v_declName_971_){
_start:
{
uint8_t v_res_972_; lean_object* v_r_973_; 
v_res_972_ = l_Lean_Meta_Match_isMatchEqnTheorem(v_env_970_, v_declName_971_);
lean_dec_ref(v_env_970_);
v_r_973_ = lean_box(v_res_972_);
return v_r_973_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0(lean_object* v_00_u03b2_974_, lean_object* v_x_975_, lean_object* v_x_976_){
_start:
{
uint8_t v___x_977_; 
v___x_977_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0___redArg(v_x_975_, v_x_976_);
return v___x_977_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0___boxed(lean_object* v_00_u03b2_978_, lean_object* v_x_979_, lean_object* v_x_980_){
_start:
{
uint8_t v_res_981_; lean_object* v_r_982_; 
v_res_981_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0(v_00_u03b2_978_, v_x_979_, v_x_980_);
lean_dec(v_x_980_);
lean_dec_ref(v_x_979_);
v_r_982_ = lean_box(v_res_981_);
return v_r_982_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0_spec__0(lean_object* v_00_u03b2_983_, lean_object* v_x_984_, size_t v_x_985_, lean_object* v_x_986_){
_start:
{
uint8_t v___x_987_; 
v___x_987_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0_spec__0___redArg(v_x_984_, v_x_985_, v_x_986_);
return v___x_987_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0_spec__0___boxed(lean_object* v_00_u03b2_988_, lean_object* v_x_989_, lean_object* v_x_990_, lean_object* v_x_991_){
_start:
{
size_t v_x_354__boxed_992_; uint8_t v_res_993_; lean_object* v_r_994_; 
v_x_354__boxed_992_ = lean_unbox_usize(v_x_990_);
lean_dec(v_x_990_);
v_res_993_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0_spec__0(v_00_u03b2_988_, v_x_989_, v_x_354__boxed_992_, v_x_991_);
lean_dec(v_x_991_);
lean_dec_ref(v_x_989_);
v_r_994_ = lean_box(v_res_993_);
return v_r_994_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_995_, lean_object* v_keys_996_, lean_object* v_vals_997_, lean_object* v_heq_998_, lean_object* v_k_999_, uint8_t v_miss_1000_, size_t v_i_1001_){
_start:
{
uint8_t v___x_1002_; 
v___x_1002_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0_spec__0_spec__1___redArg(v_keys_996_, v_k_999_, v_miss_1000_, v_i_1001_);
return v___x_1002_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1003_, lean_object* v_keys_1004_, lean_object* v_vals_1005_, lean_object* v_heq_1006_, lean_object* v_k_1007_, lean_object* v_miss_1008_, lean_object* v_i_1009_){
_start:
{
uint8_t v_miss_boxed_1010_; size_t v_i_boxed_1011_; uint8_t v_res_1012_; lean_object* v_r_1013_; 
v_miss_boxed_1010_ = lean_unbox(v_miss_1008_);
v_i_boxed_1011_ = lean_unbox_usize(v_i_1009_);
lean_dec(v_i_1009_);
v_res_1012_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Match_isMatchEqnTheorem_spec__0_spec__0_spec__1(v_00_u03b2_1003_, v_keys_1004_, v_vals_1005_, v_heq_1006_, v_k_1007_, v_miss_boxed_1010_, v_i_boxed_1011_);
lean_dec(v_k_1007_);
lean_dec_ref(v_vals_1005_);
lean_dec_ref(v_keys_1004_);
v_r_1013_ = lean_box(v_res_1012_);
return v_r_1013_;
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
res = l___private_Lean_Meta_Match_MatchEqsExt_0__Lean_Meta_Match_initFn_00___x40_Lean_Meta_Match_MatchEqsExt_3224184366____hygCtx___hyg_2____boxed(lean_box(0));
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
