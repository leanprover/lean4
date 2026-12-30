// Lean compiler output
// Module: Lean.Data.Options
// Imports: public import Lean.ImportingFlag public import Lean.Data.KVMap public import Lean.Data.NameMap.Basic import Init.Data.ToString.Macro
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
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_balance___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_maxView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_minView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_DataValue_str(lean_object*);
lean_object* l_Lean_Name_instToString___lam__0(lean_object*);
lean_object* l_instToStringProd___redArg___lam__0(lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_toString___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_initializing();
lean_object* lean_mk_io_user_error(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_swap(lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAtom(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instBEqDataValue_beq___boxed(lean_object*, lean_object*);
lean_object* l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl___boxed(lean_object*, lean_object*);
uint8_t l_Std_DTreeMap_Internal_Impl_Const_beq___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_KVMap_instValueBool;
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_Lean_Syntax_node1(lean_object*, lean_object*, lean_object*);
lean_object* l_String_toRawSubstring_x27(lean_object*);
lean_object* l_Lean_addMacroScope(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_mkArray0___redArg();
lean_object* l_Lean_Syntax_node4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_TSyntax_getId(lean_object*);
lean_object* l___private_Init_Meta_Defs_0__Lean_getEscapedNameParts_x3f(lean_object*, lean_object*);
lean_object* l_Lean_quoteNameMk(lean_object*);
lean_object* lean_string_intercalate(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_mkNameLit(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Syntax_getId(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedDataValue_default;
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_mkArray1___redArg(lean_object*);
lean_object* l_Lean_Syntax_getOptional_x3f(lean_object*);
lean_object* l_Lean_Syntax_node5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_find_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Macro_throwErrorAt___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Options_empty___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Options_empty___closed__0 = (const lean_object*)&l_Lean_Options_empty___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Options_empty = (const lean_object*)&l_Lean_Options_empty___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Data_Options_0__Lean_Options_getEmpty___redArg();
LEAN_EXPORT lean_object* l___private_Lean_Data_Options_0__Lean_Options_getEmpty___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* lean_options_get_empty(lean_object*);
LEAN_EXPORT const lean_object* l_Lean_Options_instInhabited = (const lean_object*)&l_Lean_Options_empty___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Options_instToString___private__1___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Options_instToString___private__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Options_instToString___private__1___lam__0, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Options_instToString___private__1___closed__0 = (const lean_object*)&l_Lean_Options_instToString___private__1___closed__0_value;
static const lean_closure_object l_Lean_Options_instToString___private__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_instToString___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Options_instToString___private__1___closed__1 = (const lean_object*)&l_Lean_Options_instToString___private__1___closed__1_value;
static const lean_closure_object l_Lean_Options_instToString___private__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_DataValue_str, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Options_instToString___private__1___closed__2 = (const lean_object*)&l_Lean_Options_instToString___private__1___closed__2_value;
static const lean_closure_object l_Lean_Options_instToString___private__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instToStringProd___redArg___lam__0, .m_arity = 3, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_Options_instToString___private__1___closed__1_value),((lean_object*)&l_Lean_Options_instToString___private__1___closed__2_value)} };
static const lean_object* l_Lean_Options_instToString___private__1___closed__3 = (const lean_object*)&l_Lean_Options_instToString___private__1___closed__3_value;
static const lean_closure_object l_Lean_Options_instToString___private__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Options_instToString___private__1___closed__4 = (const lean_object*)&l_Lean_Options_instToString___private__1___closed__4_value;
static const lean_closure_object l_Lean_Options_instToString___private__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Options_instToString___private__1___closed__5 = (const lean_object*)&l_Lean_Options_instToString___private__1___closed__5_value;
static const lean_closure_object l_Lean_Options_instToString___private__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Options_instToString___private__1___closed__6 = (const lean_object*)&l_Lean_Options_instToString___private__1___closed__6_value;
static const lean_closure_object l_Lean_Options_instToString___private__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Options_instToString___private__1___closed__7 = (const lean_object*)&l_Lean_Options_instToString___private__1___closed__7_value;
static const lean_closure_object l_Lean_Options_instToString___private__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Options_instToString___private__1___closed__8 = (const lean_object*)&l_Lean_Options_instToString___private__1___closed__8_value;
static const lean_closure_object l_Lean_Options_instToString___private__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Options_instToString___private__1___closed__9 = (const lean_object*)&l_Lean_Options_instToString___private__1___closed__9_value;
static const lean_closure_object l_Lean_Options_instToString___private__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Options_instToString___private__1___closed__10 = (const lean_object*)&l_Lean_Options_instToString___private__1___closed__10_value;
static const lean_ctor_object l_Lean_Options_instToString___private__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Options_instToString___private__1___closed__4_value),((lean_object*)&l_Lean_Options_instToString___private__1___closed__5_value)}};
static const lean_object* l_Lean_Options_instToString___private__1___closed__11 = (const lean_object*)&l_Lean_Options_instToString___private__1___closed__11_value;
static const lean_ctor_object l_Lean_Options_instToString___private__1___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Options_instToString___private__1___closed__11_value),((lean_object*)&l_Lean_Options_instToString___private__1___closed__6_value),((lean_object*)&l_Lean_Options_instToString___private__1___closed__7_value),((lean_object*)&l_Lean_Options_instToString___private__1___closed__8_value),((lean_object*)&l_Lean_Options_instToString___private__1___closed__9_value)}};
static const lean_object* l_Lean_Options_instToString___private__1___closed__12 = (const lean_object*)&l_Lean_Options_instToString___private__1___closed__12_value;
static const lean_ctor_object l_Lean_Options_instToString___private__1___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Options_instToString___private__1___closed__12_value),((lean_object*)&l_Lean_Options_instToString___private__1___closed__10_value)}};
static const lean_object* l_Lean_Options_instToString___private__1___closed__13 = (const lean_object*)&l_Lean_Options_instToString___private__1___closed__13_value;
LEAN_EXPORT lean_object* l_Lean_Options_instToString___private__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_instToString___lam__1(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Options_instToString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Options_instToString___lam__1, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Options_instToString___private__1___closed__0_value)} };
static const lean_object* l_Lean_Options_instToString___closed__0 = (const lean_object*)&l_Lean_Options_instToString___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Options_instToString = (const lean_object*)&l_Lean_Options_instToString___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Options_instForInProdNameDataValueOfMonad___private__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_instForInProdNameDataValueOfMonad___private__1___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_instForInProdNameDataValueOfMonad___private__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_instForInProdNameDataValueOfMonad___private__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_instForInProdNameDataValueOfMonad___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_instForInProdNameDataValueOfMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_instForInProdNameDataValueOfMonad(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Options_instBEq___private__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqDataValue_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Options_instBEq___private__1___closed__0 = (const lean_object*)&l_Lean_Options_instBEq___private__1___closed__0_value;
static const lean_closure_object l_Lean_Options_instBEq___private__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Options_instBEq___private__1___closed__1 = (const lean_object*)&l_Lean_Options_instBEq___private__1___closed__1_value;
LEAN_EXPORT uint8_t l_Lean_Options_instBEq___private__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_instBEq___private__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Options_instBEq___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_instBEq___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Options_instBEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Options_instBEq___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Options_instBEq___closed__0 = (const lean_object*)&l_Lean_Options_instBEq___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Options_instBEq = (const lean_object*)&l_Lean_Options_instBEq___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Options_instEmptyCollection = (const lean_object*)&l_Lean_Options_empty___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Options_find_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_find_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_find(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_find___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_get_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_get_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_get_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_get_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_get___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_get___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_get(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_get___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Options_getBool(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Options_getBool___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Options_contains(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_contains___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Options_insert___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Options_insert___closed__0 = (const lean_object*)&l_Lean_Options_insert___closed__0_value;
static const lean_ctor_object l_Lean_Options_insert___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Options_insert___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Options_insert___closed__1 = (const lean_object*)&l_Lean_Options_insert___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Options_insert(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_set___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_set(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_setBool(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Options_setBool___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Options_erase_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Options_erase_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Options_erase_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Options_erase_spec__2___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Options_erase_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Options_erase_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_erase(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_erase___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Options_erase_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Options_erase_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Options_mergeBy_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Options_mergeBy_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Options_mergeBy_spec__1_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_mergeBy(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Options_mergeBy_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Options_mergeBy_spec__1(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_instInhabitedOptionDeprecation_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_instInhabitedOptionDeprecation_default___closed__0 = (const lean_object*)&l_Lean_instInhabitedOptionDeprecation_default___closed__0_value;
static const lean_ctor_object l_Lean_instInhabitedOptionDeprecation_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_instInhabitedOptionDeprecation_default___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_instInhabitedOptionDeprecation_default___closed__1 = (const lean_object*)&l_Lean_instInhabitedOptionDeprecation_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedOptionDeprecation_default = (const lean_object*)&l_Lean_instInhabitedOptionDeprecation_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedOptionDeprecation = (const lean_object*)&l_Lean_instInhabitedOptionDeprecation_default___closed__1_value;
static const lean_string_object l_Lean_OptionDecl_declName___autoParam___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_OptionDecl_declName___autoParam___closed__0 = (const lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__0_value;
static const lean_string_object l_Lean_OptionDecl_declName___autoParam___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_OptionDecl_declName___autoParam___closed__1 = (const lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__1_value;
static const lean_string_object l_Lean_OptionDecl_declName___autoParam___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_OptionDecl_declName___autoParam___closed__2 = (const lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__2_value;
static const lean_string_object l_Lean_OptionDecl_declName___autoParam___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tacticSeq"};
static const lean_object* l_Lean_OptionDecl_declName___autoParam___closed__3 = (const lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__3_value;
static const lean_ctor_object l_Lean_OptionDecl_declName___autoParam___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_OptionDecl_declName___autoParam___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__4_value_aux_0),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_OptionDecl_declName___autoParam___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__4_value_aux_1),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_OptionDecl_declName___autoParam___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__4_value_aux_2),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__3_value),LEAN_SCALAR_PTR_LITERAL(212, 140, 85, 215, 241, 69, 7, 118)}};
static const lean_object* l_Lean_OptionDecl_declName___autoParam___closed__4 = (const lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__4_value;
static const lean_array_object l_Lean_OptionDecl_declName___autoParam___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_OptionDecl_declName___autoParam___closed__5 = (const lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__5_value;
static const lean_string_object l_Lean_OptionDecl_declName___autoParam___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "tacticSeq1Indented"};
static const lean_object* l_Lean_OptionDecl_declName___autoParam___closed__6 = (const lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__6_value;
static const lean_ctor_object l_Lean_OptionDecl_declName___autoParam___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_OptionDecl_declName___autoParam___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__7_value_aux_0),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_OptionDecl_declName___autoParam___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__7_value_aux_1),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_OptionDecl_declName___autoParam___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__7_value_aux_2),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__6_value),LEAN_SCALAR_PTR_LITERAL(223, 90, 160, 238, 133, 180, 23, 239)}};
static const lean_object* l_Lean_OptionDecl_declName___autoParam___closed__7 = (const lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__7_value;
static const lean_string_object l_Lean_OptionDecl_declName___autoParam___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_Lean_OptionDecl_declName___autoParam___closed__8 = (const lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__8_value;
static const lean_ctor_object l_Lean_OptionDecl_declName___autoParam___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__8_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_Lean_OptionDecl_declName___autoParam___closed__9 = (const lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__9_value;
static const lean_string_object l_Lean_OptionDecl_declName___autoParam___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "exact"};
static const lean_object* l_Lean_OptionDecl_declName___autoParam___closed__10 = (const lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__10_value;
static const lean_ctor_object l_Lean_OptionDecl_declName___autoParam___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_OptionDecl_declName___autoParam___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__11_value_aux_0),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_OptionDecl_declName___autoParam___closed__11_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__11_value_aux_1),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_OptionDecl_declName___autoParam___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__11_value_aux_2),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__10_value),LEAN_SCALAR_PTR_LITERAL(108, 106, 111, 83, 219, 207, 32, 208)}};
static const lean_object* l_Lean_OptionDecl_declName___autoParam___closed__11 = (const lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__11_value;
static lean_once_cell_t l_Lean_OptionDecl_declName___autoParam___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_OptionDecl_declName___autoParam___closed__12;
static lean_once_cell_t l_Lean_OptionDecl_declName___autoParam___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_OptionDecl_declName___autoParam___closed__13;
static const lean_string_object l_Lean_OptionDecl_declName___autoParam___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_Lean_OptionDecl_declName___autoParam___closed__14 = (const lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__14_value;
static const lean_string_object l_Lean_OptionDecl_declName___autoParam___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "declName"};
static const lean_object* l_Lean_OptionDecl_declName___autoParam___closed__15 = (const lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__15_value;
static const lean_ctor_object l_Lean_OptionDecl_declName___autoParam___closed__16_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_OptionDecl_declName___autoParam___closed__16_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__16_value_aux_0),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_OptionDecl_declName___autoParam___closed__16_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__16_value_aux_1),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__14_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_OptionDecl_declName___autoParam___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__16_value_aux_2),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__15_value),LEAN_SCALAR_PTR_LITERAL(113, 211, 58, 33, 138, 196, 138, 106)}};
static const lean_object* l_Lean_OptionDecl_declName___autoParam___closed__16 = (const lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__16_value;
static const lean_string_object l_Lean_OptionDecl_declName___autoParam___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "decl_name%"};
static const lean_object* l_Lean_OptionDecl_declName___autoParam___closed__17 = (const lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__17_value;
static lean_once_cell_t l_Lean_OptionDecl_declName___autoParam___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_OptionDecl_declName___autoParam___closed__18;
static lean_once_cell_t l_Lean_OptionDecl_declName___autoParam___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_OptionDecl_declName___autoParam___closed__19;
static lean_once_cell_t l_Lean_OptionDecl_declName___autoParam___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_OptionDecl_declName___autoParam___closed__20;
static lean_once_cell_t l_Lean_OptionDecl_declName___autoParam___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_OptionDecl_declName___autoParam___closed__21;
static lean_once_cell_t l_Lean_OptionDecl_declName___autoParam___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_OptionDecl_declName___autoParam___closed__22;
static lean_once_cell_t l_Lean_OptionDecl_declName___autoParam___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_OptionDecl_declName___autoParam___closed__23;
static lean_once_cell_t l_Lean_OptionDecl_declName___autoParam___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_OptionDecl_declName___autoParam___closed__24;
static lean_once_cell_t l_Lean_OptionDecl_declName___autoParam___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_OptionDecl_declName___autoParam___closed__25;
static lean_once_cell_t l_Lean_OptionDecl_declName___autoParam___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_OptionDecl_declName___autoParam___closed__26;
static lean_once_cell_t l_Lean_OptionDecl_declName___autoParam___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_OptionDecl_declName___autoParam___closed__27;
static lean_once_cell_t l_Lean_OptionDecl_declName___autoParam___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_OptionDecl_declName___autoParam___closed__28;
LEAN_EXPORT lean_object* l_Lean_OptionDecl_declName___autoParam;
static const lean_string_object l_Lean_instInhabitedOptionDecl_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "instInhabitedOptionDecl"};
static const lean_object* l_Lean_instInhabitedOptionDecl_default___closed__0 = (const lean_object*)&l_Lean_instInhabitedOptionDecl_default___closed__0_value;
static const lean_string_object l_Lean_instInhabitedOptionDecl_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "default"};
static const lean_object* l_Lean_instInhabitedOptionDecl_default___closed__1 = (const lean_object*)&l_Lean_instInhabitedOptionDecl_default___closed__1_value;
static const lean_ctor_object l_Lean_instInhabitedOptionDecl_default___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_instInhabitedOptionDecl_default___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_instInhabitedOptionDecl_default___closed__2_value_aux_0),((lean_object*)&l_Lean_instInhabitedOptionDecl_default___closed__0_value),LEAN_SCALAR_PTR_LITERAL(119, 13, 8, 149, 203, 82, 241, 178)}};
static const lean_ctor_object l_Lean_instInhabitedOptionDecl_default___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_instInhabitedOptionDecl_default___closed__2_value_aux_1),((lean_object*)&l_Lean_instInhabitedOptionDecl_default___closed__1_value),LEAN_SCALAR_PTR_LITERAL(9, 172, 126, 56, 195, 32, 77, 110)}};
static const lean_object* l_Lean_instInhabitedOptionDecl_default___closed__2 = (const lean_object*)&l_Lean_instInhabitedOptionDecl_default___closed__2_value;
static lean_once_cell_t l_Lean_instInhabitedOptionDecl_default___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedOptionDecl_default___closed__3;
LEAN_EXPORT lean_object* l_Lean_instInhabitedOptionDecl_default;
LEAN_EXPORT lean_object* l_Lean_instInhabitedOptionDecl;
static const lean_string_object l_Lean_OptionDecl_fullDescr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 218, .m_capacity = 218, .m_length = 217, .m_data = "This is a backwards compatibility option, intended to help migrating to new Lean releases. It may be removed without further notice 6 months after their introduction. Please report an issue if you rely on this option."};
static const lean_object* l_Lean_OptionDecl_fullDescr___closed__0 = (const lean_object*)&l_Lean_OptionDecl_fullDescr___closed__0_value;
static const lean_string_object l_Lean_OptionDecl_fullDescr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "backward"};
static const lean_object* l_Lean_OptionDecl_fullDescr___closed__1 = (const lean_object*)&l_Lean_OptionDecl_fullDescr___closed__1_value;
static const lean_ctor_object l_Lean_OptionDecl_fullDescr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_OptionDecl_fullDescr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(77, 196, 98, 49, 58, 220, 29, 220)}};
static const lean_object* l_Lean_OptionDecl_fullDescr___closed__2 = (const lean_object*)&l_Lean_OptionDecl_fullDescr___closed__2_value;
static const lean_string_object l_Lean_OptionDecl_fullDescr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "\n\n"};
static const lean_object* l_Lean_OptionDecl_fullDescr___closed__3 = (const lean_object*)&l_Lean_OptionDecl_fullDescr___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_OptionDecl_fullDescr(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedOptionDecls;
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Options_0__Lean_initFn_00___x40_Lean_Data_Options_2861175937____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Data_Options_0__Lean_initFn_00___x40_Lean_Data_Options_2861175937____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Options_0__Lean_optionDeclsRef;
static const lean_string_object l_Lean_registerOption___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 80, .m_capacity = 80, .m_length = 79, .m_data = "Failed to register option: Options can only be registered during initialization"};
static const lean_object* l_Lean_registerOption___closed__0 = (const lean_object*)&l_Lean_registerOption___closed__0_value;
static lean_once_cell_t l_Lean_registerOption___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_registerOption___closed__1;
static const lean_string_object l_Lean_registerOption___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Invalid option declaration `"};
static const lean_object* l_Lean_registerOption___closed__2 = (const lean_object*)&l_Lean_registerOption___closed__2_value;
static const lean_string_object l_Lean_registerOption___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "`: Option already exists"};
static const lean_object* l_Lean_registerOption___closed__3 = (const lean_object*)&l_Lean_registerOption___closed__3_value;
LEAN_EXPORT lean_object* lean_register_option(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerOption___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getOptionDecls();
LEAN_EXPORT lean_object* l_Lean_getOptionDecls___boxed(lean_object*);
static const lean_string_object l_Lean_getOptionDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Unknown option `"};
static const lean_object* l_Lean_getOptionDecl___closed__0 = (const lean_object*)&l_Lean_getOptionDecl___closed__0_value;
static const lean_string_object l_Lean_getOptionDecl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_getOptionDecl___closed__1 = (const lean_object*)&l_Lean_getOptionDecl___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_getOptionDecl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_getOptionDecl___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getOptionDefaultValue(lean_object*);
LEAN_EXPORT lean_object* l_Lean_getOptionDefaultValue___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getOptionDescr(lean_object*);
LEAN_EXPORT lean_object* l_Lean_getOptionDescr___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instMonadOptionsOfMonadLift___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instMonadOptionsOfMonadLift(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getBoolOption___redArg___lam__0(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getBoolOption___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getBoolOption___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_getBoolOption___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getBoolOption(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_getBoolOption___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getNatOption___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getNatOption___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getNatOption___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getNatOption(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instMonadWithOptionsOfMonadFunctor___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instMonadWithOptionsOfMonadFunctor___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instMonadWithOptionsOfMonadFunctor___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instMonadWithOptionsOfMonadFunctor(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_withInPattern___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "_inPattern"};
static const lean_object* l_Lean_withInPattern___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_withInPattern___redArg___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_withInPattern___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_withInPattern___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(133, 19, 88, 13, 241, 130, 160, 23)}};
static const lean_object* l_Lean_withInPattern___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_withInPattern___redArg___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_withInPattern___redArg___lam__0(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_withInPattern___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withInPattern___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_withInPattern___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withInPattern(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Options_getInPattern(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_getInPattern___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedOption_default___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedOption_default(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedOption___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedOption(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lean_options_get_bool(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_Options_0__Lean_Option_getBool___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_set___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_set(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00__private_Lean_Data_Options_0__Lean_Option_updateBool_spec__0(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00__private_Lean_Data_Options_0__Lean_Option_updateBool_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_options_update_bool(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_Options_0__Lean_Option_updateBool___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_setIfNotSet___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_setIfNotSet(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___auto__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Option_registerBuiltinOption___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Option"};
static const lean_object* l_Lean_Option_registerBuiltinOption___closed__0 = (const lean_object*)&l_Lean_Option_registerBuiltinOption___closed__0_value;
static const lean_string_object l_Lean_Option_registerBuiltinOption___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "registerBuiltinOption"};
static const lean_object* l_Lean_Option_registerBuiltinOption___closed__1 = (const lean_object*)&l_Lean_Option_registerBuiltinOption___closed__1_value;
static const lean_ctor_object l_Lean_Option_registerBuiltinOption___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Option_registerBuiltinOption___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__2_value_aux_0),((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__0_value),LEAN_SCALAR_PTR_LITERAL(54, 183, 132, 140, 253, 175, 101, 43)}};
static const lean_ctor_object l_Lean_Option_registerBuiltinOption___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__2_value_aux_1),((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 128, 225, 170, 242, 224, 12, 82)}};
static const lean_object* l_Lean_Option_registerBuiltinOption___closed__2 = (const lean_object*)&l_Lean_Option_registerBuiltinOption___closed__2_value;
static const lean_string_object l_Lean_Option_registerBuiltinOption___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "andthen"};
static const lean_object* l_Lean_Option_registerBuiltinOption___closed__3 = (const lean_object*)&l_Lean_Option_registerBuiltinOption___closed__3_value;
static const lean_ctor_object l_Lean_Option_registerBuiltinOption___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__3_value),LEAN_SCALAR_PTR_LITERAL(40, 255, 78, 30, 143, 119, 117, 174)}};
static const lean_object* l_Lean_Option_registerBuiltinOption___closed__4 = (const lean_object*)&l_Lean_Option_registerBuiltinOption___closed__4_value;
static const lean_string_object l_Lean_Option_registerBuiltinOption___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "optional"};
static const lean_object* l_Lean_Option_registerBuiltinOption___closed__5 = (const lean_object*)&l_Lean_Option_registerBuiltinOption___closed__5_value;
static const lean_ctor_object l_Lean_Option_registerBuiltinOption___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__5_value),LEAN_SCALAR_PTR_LITERAL(233, 141, 154, 50, 143, 135, 42, 252)}};
static const lean_object* l_Lean_Option_registerBuiltinOption___closed__6 = (const lean_object*)&l_Lean_Option_registerBuiltinOption___closed__6_value;
static const lean_string_object l_Lean_Option_registerBuiltinOption___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "docComment"};
static const lean_object* l_Lean_Option_registerBuiltinOption___closed__7 = (const lean_object*)&l_Lean_Option_registerBuiltinOption___closed__7_value;
static const lean_ctor_object l_Lean_Option_registerBuiltinOption___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__7_value),LEAN_SCALAR_PTR_LITERAL(229, 56, 215, 222, 243, 187, 251, 54)}};
static const lean_object* l_Lean_Option_registerBuiltinOption___closed__8 = (const lean_object*)&l_Lean_Option_registerBuiltinOption___closed__8_value;
static const lean_ctor_object l_Lean_Option_registerBuiltinOption___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__8_value)}};
static const lean_object* l_Lean_Option_registerBuiltinOption___closed__9 = (const lean_object*)&l_Lean_Option_registerBuiltinOption___closed__9_value;
static const lean_ctor_object l_Lean_Option_registerBuiltinOption___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__6_value),((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__9_value)}};
static const lean_object* l_Lean_Option_registerBuiltinOption___closed__10 = (const lean_object*)&l_Lean_Option_registerBuiltinOption___closed__10_value;
static const lean_string_object l_Lean_Option_registerBuiltinOption___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "visibility"};
static const lean_object* l_Lean_Option_registerBuiltinOption___closed__11 = (const lean_object*)&l_Lean_Option_registerBuiltinOption___closed__11_value;
static const lean_ctor_object l_Lean_Option_registerBuiltinOption___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__11_value),LEAN_SCALAR_PTR_LITERAL(70, 205, 25, 140, 55, 50, 241, 254)}};
static const lean_object* l_Lean_Option_registerBuiltinOption___closed__12 = (const lean_object*)&l_Lean_Option_registerBuiltinOption___closed__12_value;
static const lean_ctor_object l_Lean_Option_registerBuiltinOption___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__12_value)}};
static const lean_object* l_Lean_Option_registerBuiltinOption___closed__13 = (const lean_object*)&l_Lean_Option_registerBuiltinOption___closed__13_value;
static const lean_ctor_object l_Lean_Option_registerBuiltinOption___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__6_value),((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__13_value)}};
static const lean_object* l_Lean_Option_registerBuiltinOption___closed__14 = (const lean_object*)&l_Lean_Option_registerBuiltinOption___closed__14_value;
static const lean_ctor_object l_Lean_Option_registerBuiltinOption___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__4_value),((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__10_value),((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__14_value)}};
static const lean_object* l_Lean_Option_registerBuiltinOption___closed__15 = (const lean_object*)&l_Lean_Option_registerBuiltinOption___closed__15_value;
static const lean_string_object l_Lean_Option_registerBuiltinOption___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "register_builtin_option"};
static const lean_object* l_Lean_Option_registerBuiltinOption___closed__16 = (const lean_object*)&l_Lean_Option_registerBuiltinOption___closed__16_value;
static const lean_ctor_object l_Lean_Option_registerBuiltinOption___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__16_value)}};
static const lean_object* l_Lean_Option_registerBuiltinOption___closed__17 = (const lean_object*)&l_Lean_Option_registerBuiltinOption___closed__17_value;
static const lean_ctor_object l_Lean_Option_registerBuiltinOption___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__4_value),((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__15_value),((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__17_value)}};
static const lean_object* l_Lean_Option_registerBuiltinOption___closed__18 = (const lean_object*)&l_Lean_Option_registerBuiltinOption___closed__18_value;
static const lean_string_object l_Lean_Option_registerBuiltinOption___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_Lean_Option_registerBuiltinOption___closed__19 = (const lean_object*)&l_Lean_Option_registerBuiltinOption___closed__19_value;
static const lean_ctor_object l_Lean_Option_registerBuiltinOption___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__19_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l_Lean_Option_registerBuiltinOption___closed__20 = (const lean_object*)&l_Lean_Option_registerBuiltinOption___closed__20_value;
static const lean_ctor_object l_Lean_Option_registerBuiltinOption___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__20_value)}};
static const lean_object* l_Lean_Option_registerBuiltinOption___closed__21 = (const lean_object*)&l_Lean_Option_registerBuiltinOption___closed__21_value;
static const lean_ctor_object l_Lean_Option_registerBuiltinOption___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__4_value),((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__18_value),((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__21_value)}};
static const lean_object* l_Lean_Option_registerBuiltinOption___closed__22 = (const lean_object*)&l_Lean_Option_registerBuiltinOption___closed__22_value;
static const lean_string_object l_Lean_Option_registerBuiltinOption___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " : "};
static const lean_object* l_Lean_Option_registerBuiltinOption___closed__23 = (const lean_object*)&l_Lean_Option_registerBuiltinOption___closed__23_value;
static const lean_ctor_object l_Lean_Option_registerBuiltinOption___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__23_value)}};
static const lean_object* l_Lean_Option_registerBuiltinOption___closed__24 = (const lean_object*)&l_Lean_Option_registerBuiltinOption___closed__24_value;
static const lean_ctor_object l_Lean_Option_registerBuiltinOption___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__4_value),((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__22_value),((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__24_value)}};
static const lean_object* l_Lean_Option_registerBuiltinOption___closed__25 = (const lean_object*)&l_Lean_Option_registerBuiltinOption___closed__25_value;
static const lean_string_object l_Lean_Option_registerBuiltinOption___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "term"};
static const lean_object* l_Lean_Option_registerBuiltinOption___closed__26 = (const lean_object*)&l_Lean_Option_registerBuiltinOption___closed__26_value;
static const lean_ctor_object l_Lean_Option_registerBuiltinOption___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__26_value),LEAN_SCALAR_PTR_LITERAL(187, 230, 181, 162, 253, 146, 122, 119)}};
static const lean_object* l_Lean_Option_registerBuiltinOption___closed__27 = (const lean_object*)&l_Lean_Option_registerBuiltinOption___closed__27_value;
static const lean_ctor_object l_Lean_Option_registerBuiltinOption___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 7}, .m_objs = {((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__27_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Option_registerBuiltinOption___closed__28 = (const lean_object*)&l_Lean_Option_registerBuiltinOption___closed__28_value;
static const lean_ctor_object l_Lean_Option_registerBuiltinOption___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__4_value),((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__25_value),((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__28_value)}};
static const lean_object* l_Lean_Option_registerBuiltinOption___closed__29 = (const lean_object*)&l_Lean_Option_registerBuiltinOption___closed__29_value;
static const lean_string_object l_Lean_Option_registerBuiltinOption___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l_Lean_Option_registerBuiltinOption___closed__30 = (const lean_object*)&l_Lean_Option_registerBuiltinOption___closed__30_value;
static const lean_ctor_object l_Lean_Option_registerBuiltinOption___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__30_value)}};
static const lean_object* l_Lean_Option_registerBuiltinOption___closed__31 = (const lean_object*)&l_Lean_Option_registerBuiltinOption___closed__31_value;
static const lean_ctor_object l_Lean_Option_registerBuiltinOption___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__4_value),((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__29_value),((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__31_value)}};
static const lean_object* l_Lean_Option_registerBuiltinOption___closed__32 = (const lean_object*)&l_Lean_Option_registerBuiltinOption___closed__32_value;
static const lean_ctor_object l_Lean_Option_registerBuiltinOption___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__4_value),((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__32_value),((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__28_value)}};
static const lean_object* l_Lean_Option_registerBuiltinOption___closed__33 = (const lean_object*)&l_Lean_Option_registerBuiltinOption___closed__33_value;
static const lean_ctor_object l_Lean_Option_registerBuiltinOption___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__2_value),((lean_object*)(((size_t)(1022) << 1) | 1)),((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__33_value)}};
static const lean_object* l_Lean_Option_registerBuiltinOption___closed__34 = (const lean_object*)&l_Lean_Option_registerBuiltinOption___closed__34_value;
LEAN_EXPORT const lean_object* l_Lean_Option_registerBuiltinOption = (const lean_object*)&l_Lean_Option_registerBuiltinOption___closed__34_value;
static const lean_string_object l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "initializeKeyword"};
static const lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__0 = (const lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__0_value;
static const lean_string_object l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "builtin_initialize"};
static const lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__1 = (const lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__1_value;
static const lean_string_object l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "typeSpec"};
static const lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__2 = (const lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__2_value;
static const lean_string_object l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__3 = (const lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__3_value;
static const lean_string_object l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "app"};
static const lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__4 = (const lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__4_value;
static const lean_string_object l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Lean.Option"};
static const lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__5 = (const lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__5_value;
static lean_once_cell_t l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__6;
static const lean_ctor_object l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__7_value_aux_0),((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__0_value),LEAN_SCALAR_PTR_LITERAL(54, 183, 132, 140, 253, 175, 101, 43)}};
static const lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__7 = (const lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__7_value;
static const lean_ctor_object l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__7_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__8 = (const lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__8_value;
static const lean_ctor_object l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__7_value)}};
static const lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__9 = (const lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__9_value;
static const lean_ctor_object l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__9_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__10 = (const lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__10_value;
static const lean_ctor_object l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__8_value),((lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__10_value)}};
static const lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__11 = (const lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__11_value;
static const lean_string_object l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "←"};
static const lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__12 = (const lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__12_value;
static const lean_string_object l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "doSeqIndent"};
static const lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__13 = (const lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__13_value;
static const lean_string_object l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "doSeqItem"};
static const lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__14 = (const lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__14_value;
static const lean_string_object l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "doExpr"};
static const lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__15 = (const lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__15_value;
static const lean_string_object l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lean.Option.register"};
static const lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__16 = (const lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__16_value;
static lean_once_cell_t l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__17;
static const lean_string_object l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "register"};
static const lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__18 = (const lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__18_value;
static const lean_ctor_object l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__19_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__19_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__19_value_aux_0),((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__0_value),LEAN_SCALAR_PTR_LITERAL(54, 183, 132, 140, 253, 175, 101, 43)}};
static const lean_ctor_object l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__19_value_aux_1),((lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__18_value),LEAN_SCALAR_PTR_LITERAL(127, 81, 22, 2, 70, 205, 7, 158)}};
static const lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__19 = (const lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__19_value;
static const lean_ctor_object l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__19_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__20 = (const lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__20_value;
static const lean_ctor_object l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__20_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__21 = (const lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__21_value;
static const lean_string_object l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "quotedName"};
static const lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__22 = (const lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__22_value;
static const lean_string_object l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__23 = (const lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__23_value;
static const lean_string_object l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Command"};
static const lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__24 = (const lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__24_value;
static const lean_string_object l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "initialize"};
static const lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__25 = (const lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__25_value;
static const lean_ctor_object l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__26_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__26_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__26_value_aux_0),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__26_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__26_value_aux_1),((lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__24_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__26_value_aux_2),((lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__25_value),LEAN_SCALAR_PTR_LITERAL(55, 206, 156, 211, 241, 221, 187, 166)}};
static const lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__26 = (const lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__26_value;
static const lean_string_object l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "declModifiers"};
static const lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__27 = (const lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__27_value;
static const lean_ctor_object l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__28_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__28_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__28_value_aux_0),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__28_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__28_value_aux_1),((lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__24_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__28_value_aux_2),((lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__27_value),LEAN_SCALAR_PTR_LITERAL(0, 165, 146, 53, 36, 89, 7, 202)}};
static const lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__28 = (const lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__28_value;
static lean_once_cell_t l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__29;
LEAN_EXPORT lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "structInst"};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__0 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__0_value;
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__1_value_aux_0),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__1_value_aux_1),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__14_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__0_value),LEAN_SCALAR_PTR_LITERAL(50, 43, 73, 62, 118, 124, 31, 28)}};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__1 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__1_value;
static const lean_string_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "{"};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__2 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__2_value;
static const lean_string_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "typeAscription"};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__3 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__3_value;
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__4_value_aux_0),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__4_value_aux_1),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__14_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__4_value_aux_2),((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__3_value),LEAN_SCALAR_PTR_LITERAL(247, 209, 88, 141, 5, 195, 49, 74)}};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__4 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__4_value;
static const lean_string_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "hygienicLParen"};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__5 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__5_value;
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__6_value_aux_0),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__6_value_aux_1),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__14_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__6_value_aux_2),((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__5_value),LEAN_SCALAR_PTR_LITERAL(41, 104, 206, 51, 21, 254, 100, 101)}};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__6 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__6_value;
static const lean_string_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__7 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__7_value;
static const lean_string_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "hygieneInfo"};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__8 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__8_value;
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__8_value),LEAN_SCALAR_PTR_LITERAL(27, 64, 36, 144, 170, 151, 255, 136)}};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__9 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__9_value;
static lean_once_cell_t l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__10;
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__9_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__11 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__11_value;
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__12_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__12_value_aux_0),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__12_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__12_value_aux_1),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__14_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__12_value_aux_2),((lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(69, 118, 10, 41, 220, 156, 243, 179)}};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__12 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__12_value;
static const lean_string_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Lean.Option.Decl"};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__13 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__13_value;
static lean_once_cell_t l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__14;
static const lean_string_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Decl"};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__15 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__15_value;
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__16_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__16_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__16_value_aux_0),((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__0_value),LEAN_SCALAR_PTR_LITERAL(54, 183, 132, 140, 253, 175, 101, 43)}};
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__16_value_aux_1),((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__15_value),LEAN_SCALAR_PTR_LITERAL(16, 81, 68, 143, 61, 155, 11, 11)}};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__16 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__16_value;
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__16_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__17 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__17_value;
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__16_value)}};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__18 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__18_value;
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__18_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__19 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__19_value;
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__17_value),((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__19_value)}};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__20 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__20_value;
static const lean_string_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__21 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__21_value;
static const lean_string_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "with"};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__22 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__22_value;
static const lean_string_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "structInstFields"};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__23 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__23_value;
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__24_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__24_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__24_value_aux_0),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__24_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__24_value_aux_1),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__14_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__24_value_aux_2),((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__23_value),LEAN_SCALAR_PTR_LITERAL(0, 82, 141, 43, 62, 171, 163, 69)}};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__24 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__24_value;
static const lean_string_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "structInstField"};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__25 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__25_value;
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__26_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__26_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__26_value_aux_0),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__26_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__26_value_aux_1),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__14_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__26_value_aux_2),((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__25_value),LEAN_SCALAR_PTR_LITERAL(50, 77, 20, 88, 28, 210, 230, 84)}};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__26 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__26_value;
static const lean_string_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "structInstLVal"};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__27 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__27_value;
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__28_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__28_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__28_value_aux_0),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__28_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__28_value_aux_1),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__14_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__28_value_aux_2),((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__27_value),LEAN_SCALAR_PTR_LITERAL(185, 133, 6, 147, 6, 183, 100, 198)}};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__28 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__28_value;
static const lean_string_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "deprecation\?"};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__29 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__29_value;
static lean_once_cell_t l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__30;
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__29_value),LEAN_SCALAR_PTR_LITERAL(163, 80, 239, 206, 134, 73, 163, 23)}};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__31 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__31_value;
static const lean_string_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "structInstFieldDef"};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__32 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__32_value;
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__33_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__33_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__33_value_aux_0),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__33_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__33_value_aux_1),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__14_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__33_value_aux_2),((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__32_value),LEAN_SCALAR_PTR_LITERAL(81, 102, 39, 227, 176, 252, 65, 103)}};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__33 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__33_value;
static const lean_string_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ":="};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__34 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__34_value;
static const lean_string_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "some"};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__35 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__35_value;
static lean_once_cell_t l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__36_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__36;
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__35_value),LEAN_SCALAR_PTR_LITERAL(37, 202, 7, 33, 103, 74, 114, 212)}};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__37 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__37_value;
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__38_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__0_value),LEAN_SCALAR_PTR_LITERAL(95, 234, 177, 188, 3, 226, 91, 252)}};
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__38_value_aux_0),((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__35_value),LEAN_SCALAR_PTR_LITERAL(89, 148, 40, 55, 221, 242, 231, 67)}};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__38 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__38_value;
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__38_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__39 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__39_value;
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__39_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__40 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__40_value;
static const lean_string_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "since"};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__41 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__41_value;
static lean_once_cell_t l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__42_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__42;
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__41_value),LEAN_SCALAR_PTR_LITERAL(227, 79, 129, 16, 148, 113, 14, 88)}};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__43 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__43_value;
static const lean_string_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__44_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__44 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__44_value;
static const lean_string_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__45_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "text\?"};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__45 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__45_value;
static lean_once_cell_t l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__46_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__46;
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__47_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__45_value),LEAN_SCALAR_PTR_LITERAL(119, 11, 87, 192, 206, 66, 232, 28)}};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__47 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__47_value;
static const lean_string_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__48_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "newName\?"};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__48 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__48_value;
static lean_once_cell_t l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__49_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__49;
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__50_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__48_value),LEAN_SCALAR_PTR_LITERAL(77, 105, 171, 104, 123, 82, 208, 222)}};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__50 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__50_value;
static const lean_string_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__51_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "optEllipsis"};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__51 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__51_value;
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__52_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__52_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__52_value_aux_0),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__52_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__52_value_aux_1),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__14_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__52_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__52_value_aux_2),((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__51_value),LEAN_SCALAR_PTR_LITERAL(13, 1, 242, 203, 207, 188, 181, 160)}};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__52 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__52_value;
static const lean_string_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__53_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "}"};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__53 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__53_value;
static const lean_string_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__54_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "none"};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__54 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__54_value;
static lean_once_cell_t l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__55_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__55;
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__56_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__54_value),LEAN_SCALAR_PTR_LITERAL(73, 239, 30, 105, 8, 60, 178, 241)}};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__56 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__56_value;
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__57_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__0_value),LEAN_SCALAR_PTR_LITERAL(95, 234, 177, 188, 3, 226, 91, 252)}};
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__57_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__57_value_aux_0),((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__54_value),LEAN_SCALAR_PTR_LITERAL(149, 114, 34, 228, 75, 195, 143, 131)}};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__57 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__57_value;
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__58_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__57_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__58 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__58_value;
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__59_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__58_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__59 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__59_value;
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__60_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__38_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__60 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__60_value;
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__61_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__60_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__61 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__61_value;
static const lean_string_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__62_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "proj"};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__62 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__62_value;
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__63_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__63_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__63_value_aux_0),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__63_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__63_value_aux_1),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__14_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__63_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__63_value_aux_2),((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__62_value),LEAN_SCALAR_PTR_LITERAL(103, 149, 207, 196, 17, 4, 77, 74)}};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__63 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__63_value;
static const lean_string_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__64_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "paren"};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__64 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__64_value;
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__65_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__65_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__65_value_aux_0),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__65_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__65_value_aux_1),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__14_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__65_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__65_value_aux_2),((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__64_value),LEAN_SCALAR_PTR_LITERAL(124, 9, 161, 194, 227, 100, 20, 110)}};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__65 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__65_value;
static const lean_string_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__66_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "name"};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__66 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__66_value;
static lean_once_cell_t l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__67_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__67;
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__68_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__66_value),LEAN_SCALAR_PTR_LITERAL(84, 246, 234, 130, 97, 205, 144, 82)}};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__68 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__68_value;
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__69_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__69_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__69_value_aux_0),((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__0_value),LEAN_SCALAR_PTR_LITERAL(54, 183, 132, 140, 253, 175, 101, 43)}};
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__69_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__69_value_aux_1),((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__66_value),LEAN_SCALAR_PTR_LITERAL(189, 181, 26, 9, 96, 98, 157, 222)}};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__69 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__69_value;
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__70_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__69_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__70 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__70_value;
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__71_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__70_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__71 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__71_value;
static const lean_string_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__72_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "str"};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__72 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__72_value;
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__73_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__72_value),LEAN_SCALAR_PTR_LITERAL(255, 188, 142, 1, 190, 33, 34, 128)}};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__73 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__73_value;
static const lean_string_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__74_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "\"\""};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__74 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__74_value;
static const lean_string_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__75_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "deprecated"};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__75 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__75_value;
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__76_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__76_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__76_value_aux_0),((lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__75_value),LEAN_SCALAR_PTR_LITERAL(71, 123, 37, 172, 84, 157, 83, 143)}};
static const lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__76 = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__76_value;
LEAN_EXPORT lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Option_registerOption___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "registerOption"};
static const lean_object* l_Lean_Option_registerOption___closed__0 = (const lean_object*)&l_Lean_Option_registerOption___closed__0_value;
static const lean_ctor_object l_Lean_Option_registerOption___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Option_registerOption___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Option_registerOption___closed__1_value_aux_0),((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__0_value),LEAN_SCALAR_PTR_LITERAL(54, 183, 132, 140, 253, 175, 101, 43)}};
static const lean_ctor_object l_Lean_Option_registerOption___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Option_registerOption___closed__1_value_aux_1),((lean_object*)&l_Lean_Option_registerOption___closed__0_value),LEAN_SCALAR_PTR_LITERAL(198, 95, 60, 142, 241, 184, 36, 53)}};
static const lean_object* l_Lean_Option_registerOption___closed__1 = (const lean_object*)&l_Lean_Option_registerOption___closed__1_value;
static const lean_ctor_object l_Lean_Option_registerOption___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__27_value),LEAN_SCALAR_PTR_LITERAL(113, 135, 0, 93, 130, 217, 220, 132)}};
static const lean_object* l_Lean_Option_registerOption___closed__2 = (const lean_object*)&l_Lean_Option_registerOption___closed__2_value;
static const lean_ctor_object l_Lean_Option_registerOption___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Option_registerOption___closed__2_value)}};
static const lean_object* l_Lean_Option_registerOption___closed__3 = (const lean_object*)&l_Lean_Option_registerOption___closed__3_value;
static const lean_string_object l_Lean_Option_registerOption___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "register_option"};
static const lean_object* l_Lean_Option_registerOption___closed__4 = (const lean_object*)&l_Lean_Option_registerOption___closed__4_value;
static const lean_ctor_object l_Lean_Option_registerOption___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Option_registerOption___closed__4_value)}};
static const lean_object* l_Lean_Option_registerOption___closed__5 = (const lean_object*)&l_Lean_Option_registerOption___closed__5_value;
static const lean_ctor_object l_Lean_Option_registerOption___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__4_value),((lean_object*)&l_Lean_Option_registerOption___closed__3_value),((lean_object*)&l_Lean_Option_registerOption___closed__5_value)}};
static const lean_object* l_Lean_Option_registerOption___closed__6 = (const lean_object*)&l_Lean_Option_registerOption___closed__6_value;
static const lean_ctor_object l_Lean_Option_registerOption___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__4_value),((lean_object*)&l_Lean_Option_registerOption___closed__6_value),((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__21_value)}};
static const lean_object* l_Lean_Option_registerOption___closed__7 = (const lean_object*)&l_Lean_Option_registerOption___closed__7_value;
static const lean_ctor_object l_Lean_Option_registerOption___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__4_value),((lean_object*)&l_Lean_Option_registerOption___closed__7_value),((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__24_value)}};
static const lean_object* l_Lean_Option_registerOption___closed__8 = (const lean_object*)&l_Lean_Option_registerOption___closed__8_value;
static const lean_ctor_object l_Lean_Option_registerOption___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__4_value),((lean_object*)&l_Lean_Option_registerOption___closed__8_value),((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__28_value)}};
static const lean_object* l_Lean_Option_registerOption___closed__9 = (const lean_object*)&l_Lean_Option_registerOption___closed__9_value;
static const lean_ctor_object l_Lean_Option_registerOption___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__4_value),((lean_object*)&l_Lean_Option_registerOption___closed__9_value),((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__31_value)}};
static const lean_object* l_Lean_Option_registerOption___closed__10 = (const lean_object*)&l_Lean_Option_registerOption___closed__10_value;
static const lean_ctor_object l_Lean_Option_registerOption___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__4_value),((lean_object*)&l_Lean_Option_registerOption___closed__10_value),((lean_object*)&l_Lean_Option_registerBuiltinOption___closed__28_value)}};
static const lean_object* l_Lean_Option_registerOption___closed__11 = (const lean_object*)&l_Lean_Option_registerOption___closed__11_value;
static const lean_ctor_object l_Lean_Option_registerOption___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Option_registerOption___closed__1_value),((lean_object*)(((size_t)(1022) << 1) | 1)),((lean_object*)&l_Lean_Option_registerOption___closed__11_value)}};
static const lean_object* l_Lean_Option_registerOption___closed__12 = (const lean_object*)&l_Lean_Option_registerOption___closed__12_value;
LEAN_EXPORT const lean_object* l_Lean_Option_registerOption = (const lean_object*)&l_Lean_Option_registerOption___closed__12_value;
LEAN_EXPORT uint8_t l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerOption__1___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerOption__1___lam__0___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerOption__1___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerOption__1___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerOption__1___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerOption__1___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerOption__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerOption__1___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerOption__1___closed__0 = (const lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerOption__1___closed__0_value;
static const lean_closure_object l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerOption__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerOption__1___lam__1___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__0_value)} };
static const lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerOption__1___closed__1 = (const lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerOption__1___closed__1_value;
static const lean_string_object l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerOption__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 172, .m_capacity = 172, .m_length = 171, .m_data = "do not set the `deprecation\?` field directly; it is an internal implementation detail. Deprecate the option with a `@[deprecated \"...\" (since := \"...\")]` attribute instead"};
static const lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerOption__1___closed__2 = (const lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerOption__1___closed__2_value;
static const lean_string_object l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerOption__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 107, .m_capacity = 107, .m_length = 106, .m_data = "remove the `deprecation\?` field: it is populated automatically from the option's `@[deprecated]` attribute"};
static const lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerOption__1___closed__3 = (const lean_object*)&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerOption__1___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerOption__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerOption__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Data_Options_0__Lean_initFn_00___x40_Lean_Data_Options_4063831272____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Data_Options_0__Lean_initFn_00___x40_Lean_Data_Options_4063831272____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Data_Options_0__Lean_initFn___closed__0_00___x40_Lean_Data_Options_4063831272____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "meta"};
static const lean_object* l___private_Lean_Data_Options_0__Lean_initFn___closed__0_00___x40_Lean_Data_Options_4063831272____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_initFn___closed__0_00___x40_Lean_Data_Options_4063831272____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Data_Options_0__Lean_initFn___closed__1_00___x40_Lean_Data_Options_4063831272____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "restrict"};
static const lean_object* l___private_Lean_Data_Options_0__Lean_initFn___closed__1_00___x40_Lean_Data_Options_4063831272____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_initFn___closed__1_00___x40_Lean_Data_Options_4063831272____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_initFn___closed__2_00___x40_Lean_Data_Options_4063831272____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Data_Options_0__Lean_initFn___closed__0_00___x40_Lean_Data_Options_4063831272____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(245, 159, 21, 79, 192, 127, 97, 20)}};
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_initFn___closed__2_00___x40_Lean_Data_Options_4063831272____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_initFn___closed__2_00___x40_Lean_Data_Options_4063831272____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Data_Options_0__Lean_initFn___closed__1_00___x40_Lean_Data_Options_4063831272____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(192, 29, 3, 91, 190, 156, 223, 176)}};
static const lean_object* l___private_Lean_Data_Options_0__Lean_initFn___closed__2_00___x40_Lean_Data_Options_4063831272____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_initFn___closed__2_00___x40_Lean_Data_Options_4063831272____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Data_Options_0__Lean_initFn___closed__3_00___x40_Lean_Data_Options_4063831272____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1100, .m_capacity = 1100, .m_length = 1099, .m_data = "Prevent modules elaborated with this option from running arbitrary metaprograms during elaboration, best-effort. Declarations of the module are not compiled, so nothing defined in it can be evaluated, neither in this file (`#eval`, `macro`, `notation`, `elab`, `native_decide`, ...) nor by modules importing it; tactics such as `bv_decide` relying on other effects outside the build process are rejected as well. Code of imported modules, such as their macros and tactics, is still allowed to run. Read-only effects such as from `include_str` are currently accepted as well.\n\nAs this option is implemented best-effort given the large surface of potential for effects through existing metaprograms, including those imported from dependencies outside Lean itself, it cannot and does not aim to obviate the need for operating system-level sandboxing of untrusted code but any known defects (in the `lean4` repository) will be handled as high-priority issues and fixed.\n\nThis option takes effect only when passed on the command line or via Lake's `leanOptions`; `set_option` cannot enable or disable it."};
static const lean_object* l___private_Lean_Data_Options_0__Lean_initFn___closed__3_00___x40_Lean_Data_Options_4063831272____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_initFn___closed__3_00___x40_Lean_Data_Options_4063831272____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_initFn___closed__4_00___x40_Lean_Data_Options_4063831272____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Data_Options_0__Lean_initFn___closed__3_00___x40_Lean_Data_Options_4063831272____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Data_Options_0__Lean_initFn___closed__4_00___x40_Lean_Data_Options_4063831272____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_initFn___closed__4_00___x40_Lean_Data_Options_4063831272____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_initFn___closed__5_00___x40_Lean_Data_Options_4063831272____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_OptionDecl_declName___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_initFn___closed__5_00___x40_Lean_Data_Options_4063831272____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_initFn___closed__5_00___x40_Lean_Data_Options_4063831272____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Data_Options_0__Lean_initFn___closed__0_00___x40_Lean_Data_Options_4063831272____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(76, 11, 120, 183, 166, 101, 95, 33)}};
static const lean_ctor_object l___private_Lean_Data_Options_0__Lean_initFn___closed__5_00___x40_Lean_Data_Options_4063831272____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Options_0__Lean_initFn___closed__5_00___x40_Lean_Data_Options_4063831272____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Data_Options_0__Lean_initFn___closed__1_00___x40_Lean_Data_Options_4063831272____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(109, 49, 202, 88, 32, 69, 105, 60)}};
static const lean_object* l___private_Lean_Data_Options_0__Lean_initFn___closed__5_00___x40_Lean_Data_Options_4063831272____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Data_Options_0__Lean_initFn___closed__5_00___x40_Lean_Data_Options_4063831272____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Options_0__Lean_initFn_00___x40_Lean_Data_Options_4063831272____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Data_Options_0__Lean_initFn_00___x40_Lean_Data_Options_4063831272____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_meta_restrict;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Options_0__Lean_initFn_00___x40_Lean_Data_Options_121719395____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Data_Options_0__Lean_initFn_00___x40_Lean_Data_Options_121719395____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Options_0__Lean_metaRestrictedRef;
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_restrictMetaIfRequested_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_restrictMetaIfRequested_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_restrictMetaIfRequested(lean_object*);
LEAN_EXPORT lean_object* l_Lean_restrictMetaIfRequested___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lean_is_meta_restricted();
LEAN_EXPORT lean_object* l_Lean_isMetaRestricted___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Options_0__Lean_Options_getEmpty___redArg(){
_start:
{
lean_object* v___x_6_; 
v___x_6_ = ((lean_object*)(l_Lean_Options_empty));
return v___x_6_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Options_0__Lean_Options_getEmpty___redArg___boxed(lean_object* v___dummy_7_){
_start:
{
lean_object* v_res_8_; 
v_res_8_ = l___private_Lean_Data_Options_0__Lean_Options_getEmpty___redArg();
return v_res_8_;
}
}
LEAN_EXPORT lean_object* lean_options_get_empty(lean_object* v_x_9_){
_start:
{
lean_object* v___x_10_; 
v___x_10_ = ((lean_object*)(l_Lean_Options_empty));
return v___x_10_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_instToString___private__1___lam__0(lean_object* v_x1_12_, lean_object* v_x2_13_, lean_object* v_x3_14_){
_start:
{
lean_object* v___x_15_; lean_object* v___x_16_; 
v___x_15_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_15_, 0, v_x1_12_);
lean_ctor_set(v___x_15_, 1, v_x2_13_);
v___x_16_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_16_, 0, v___x_15_);
lean_ctor_set(v___x_16_, 1, v_x3_14_);
return v___x_16_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_instToString___private__1(lean_object* v_o_42_){
_start:
{
lean_object* v_map_43_; lean_object* v___f_44_; lean_object* v___f_45_; lean_object* v___x_46_; lean_object* v___x_47_; lean_object* v___x_48_; lean_object* v___x_49_; 
v_map_43_ = lean_ctor_get(v_o_42_, 0);
lean_inc(v_map_43_);
lean_dec_ref(v_o_42_);
v___f_44_ = ((lean_object*)(l_Lean_Options_instToString___private__1___closed__0));
v___f_45_ = ((lean_object*)(l_Lean_Options_instToString___private__1___closed__3));
v___x_46_ = lean_box(0);
v___x_47_ = ((lean_object*)(l_Lean_Options_instToString___private__1___closed__13));
v___x_48_ = l_Std_DTreeMap_Internal_Impl_foldrM___redArg(v___x_47_, v___f_44_, v___x_46_, v_map_43_);
v___x_49_ = l_List_toString___redArg(v___f_45_, v___x_48_);
return v___x_49_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_instToString___lam__1(lean_object* v___f_50_, lean_object* v_o_51_){
_start:
{
lean_object* v_map_52_; lean_object* v___f_53_; lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v___x_56_; lean_object* v___x_57_; 
v_map_52_ = lean_ctor_get(v_o_51_, 0);
lean_inc(v_map_52_);
lean_dec_ref(v_o_51_);
v___f_53_ = ((lean_object*)(l_Lean_Options_instToString___private__1___closed__3));
v___x_54_ = lean_box(0);
v___x_55_ = ((lean_object*)(l_Lean_Options_instToString___private__1___closed__13));
v___x_56_ = l_Std_DTreeMap_Internal_Impl_foldrM___redArg(v___x_55_, v___f_50_, v___x_54_, v_map_52_);
v___x_57_ = l_List_toString___redArg(v___f_53_, v___x_56_);
return v___x_57_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_instForInProdNameDataValueOfMonad___private__1___redArg___lam__0(lean_object* v_f_61_, lean_object* v_a_62_, lean_object* v_b_63_, lean_object* v_c_64_){
_start:
{
lean_object* v___x_65_; lean_object* v___x_66_; 
v___x_65_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_65_, 0, v_a_62_);
lean_ctor_set(v___x_65_, 1, v_b_63_);
v___x_66_ = lean_apply_2(v_f_61_, v___x_65_, v_c_64_);
return v___x_66_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_instForInProdNameDataValueOfMonad___private__1___redArg___lam__1(lean_object* v_toPure_67_, lean_object* v_____do__lift_68_){
_start:
{
lean_object* v_a_69_; lean_object* v___x_70_; 
v_a_69_ = lean_ctor_get(v_____do__lift_68_, 0);
lean_inc(v_a_69_);
lean_dec_ref(v_____do__lift_68_);
v___x_70_ = lean_apply_2(v_toPure_67_, lean_box(0), v_a_69_);
return v___x_70_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_instForInProdNameDataValueOfMonad___private__1___redArg(lean_object* v_inst_71_, lean_object* v_o_72_, lean_object* v_init_73_, lean_object* v_f_74_){
_start:
{
lean_object* v_toApplicative_75_; lean_object* v_map_76_; lean_object* v_toBind_77_; lean_object* v_toPure_78_; lean_object* v___f_79_; lean_object* v___x_80_; lean_object* v___f_81_; lean_object* v___x_82_; 
v_toApplicative_75_ = lean_ctor_get(v_inst_71_, 0);
v_map_76_ = lean_ctor_get(v_o_72_, 0);
lean_inc(v_map_76_);
lean_dec_ref(v_o_72_);
v_toBind_77_ = lean_ctor_get(v_inst_71_, 1);
lean_inc(v_toBind_77_);
v_toPure_78_ = lean_ctor_get(v_toApplicative_75_, 1);
lean_inc(v_toPure_78_);
v___f_79_ = lean_alloc_closure((void*)(l_Lean_Options_instForInProdNameDataValueOfMonad___private__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_79_, 0, v_f_74_);
v___x_80_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_71_, v___f_79_, v_init_73_, v_map_76_);
v___f_81_ = lean_alloc_closure((void*)(l_Lean_Options_instForInProdNameDataValueOfMonad___private__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_81_, 0, v_toPure_78_);
v___x_82_ = lean_apply_4(v_toBind_77_, lean_box(0), lean_box(0), v___x_80_, v___f_81_);
return v___x_82_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_instForInProdNameDataValueOfMonad___private__1(lean_object* v_m_83_, lean_object* v_inst_84_, lean_object* v_00_u03b2_85_, lean_object* v_o_86_, lean_object* v_init_87_, lean_object* v_f_88_){
_start:
{
lean_object* v_toApplicative_89_; lean_object* v_map_90_; lean_object* v_toBind_91_; lean_object* v_toPure_92_; lean_object* v___f_93_; lean_object* v___x_94_; lean_object* v___f_95_; lean_object* v___x_96_; 
v_toApplicative_89_ = lean_ctor_get(v_inst_84_, 0);
v_map_90_ = lean_ctor_get(v_o_86_, 0);
lean_inc(v_map_90_);
lean_dec_ref(v_o_86_);
v_toBind_91_ = lean_ctor_get(v_inst_84_, 1);
lean_inc(v_toBind_91_);
v_toPure_92_ = lean_ctor_get(v_toApplicative_89_, 1);
lean_inc(v_toPure_92_);
v___f_93_ = lean_alloc_closure((void*)(l_Lean_Options_instForInProdNameDataValueOfMonad___private__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_93_, 0, v_f_88_);
v___x_94_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_84_, v___f_93_, v_init_87_, v_map_90_);
v___f_95_ = lean_alloc_closure((void*)(l_Lean_Options_instForInProdNameDataValueOfMonad___private__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_95_, 0, v_toPure_92_);
v___x_96_ = lean_apply_4(v_toBind_91_, lean_box(0), lean_box(0), v___x_94_, v___f_95_);
return v___x_96_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_instForInProdNameDataValueOfMonad___redArg___lam__2(lean_object* v_inst_97_, lean_object* v_00_u03b2_98_, lean_object* v_o_99_, lean_object* v_init_100_, lean_object* v_f_101_){
_start:
{
lean_object* v_toApplicative_102_; lean_object* v_map_103_; lean_object* v_toBind_104_; lean_object* v_toPure_105_; lean_object* v___f_106_; lean_object* v___x_107_; lean_object* v___f_108_; lean_object* v___x_109_; 
v_toApplicative_102_ = lean_ctor_get(v_inst_97_, 0);
v_map_103_ = lean_ctor_get(v_o_99_, 0);
lean_inc(v_map_103_);
lean_dec_ref(v_o_99_);
v_toBind_104_ = lean_ctor_get(v_inst_97_, 1);
lean_inc(v_toBind_104_);
v_toPure_105_ = lean_ctor_get(v_toApplicative_102_, 1);
lean_inc(v_toPure_105_);
v___f_106_ = lean_alloc_closure((void*)(l_Lean_Options_instForInProdNameDataValueOfMonad___private__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_106_, 0, v_f_101_);
v___x_107_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_97_, v___f_106_, v_init_100_, v_map_103_);
v___f_108_ = lean_alloc_closure((void*)(l_Lean_Options_instForInProdNameDataValueOfMonad___private__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_108_, 0, v_toPure_105_);
v___x_109_ = lean_apply_4(v_toBind_104_, lean_box(0), lean_box(0), v___x_107_, v___f_108_);
return v___x_109_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_instForInProdNameDataValueOfMonad___redArg(lean_object* v_inst_110_){
_start:
{
lean_object* v___f_111_; 
v___f_111_ = lean_alloc_closure((void*)(l_Lean_Options_instForInProdNameDataValueOfMonad___redArg___lam__2), 5, 1);
lean_closure_set(v___f_111_, 0, v_inst_110_);
return v___f_111_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_instForInProdNameDataValueOfMonad(lean_object* v_m_112_, lean_object* v_inst_113_){
_start:
{
lean_object* v___f_114_; 
v___f_114_ = lean_alloc_closure((void*)(l_Lean_Options_instForInProdNameDataValueOfMonad___redArg___lam__2), 5, 1);
lean_closure_set(v___f_114_, 0, v_inst_113_);
return v___f_114_;
}
}
LEAN_EXPORT uint8_t l_Lean_Options_instBEq___private__1(lean_object* v_o1_117_, lean_object* v_o2_118_){
_start:
{
lean_object* v_map_119_; lean_object* v_map_120_; lean_object* v___x_121_; lean_object* v___x_122_; uint8_t v___x_123_; 
v_map_119_ = lean_ctor_get(v_o1_117_, 0);
lean_inc(v_map_119_);
lean_dec_ref(v_o1_117_);
v_map_120_ = lean_ctor_get(v_o2_118_, 0);
lean_inc(v_map_120_);
lean_dec_ref(v_o2_118_);
v___x_121_ = ((lean_object*)(l_Lean_Options_instBEq___private__1___closed__0));
v___x_122_ = ((lean_object*)(l_Lean_Options_instBEq___private__1___closed__1));
v___x_123_ = l_Std_DTreeMap_Internal_Impl_Const_beq___redArg(v___x_122_, v___x_121_, v_map_119_, v_map_120_);
return v___x_123_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_instBEq___private__1___boxed(lean_object* v_o1_124_, lean_object* v_o2_125_){
_start:
{
uint8_t v_res_126_; lean_object* v_r_127_; 
v_res_126_ = l_Lean_Options_instBEq___private__1(v_o1_124_, v_o2_125_);
v_r_127_ = lean_box(v_res_126_);
return v_r_127_;
}
}
LEAN_EXPORT uint8_t l_Lean_Options_instBEq___lam__0(lean_object* v_o1_128_, lean_object* v_o2_129_){
_start:
{
lean_object* v_map_130_; lean_object* v_map_131_; lean_object* v___x_132_; lean_object* v___x_133_; uint8_t v___x_134_; 
v_map_130_ = lean_ctor_get(v_o1_128_, 0);
lean_inc(v_map_130_);
lean_dec_ref(v_o1_128_);
v_map_131_ = lean_ctor_get(v_o2_129_, 0);
lean_inc(v_map_131_);
lean_dec_ref(v_o2_129_);
v___x_132_ = ((lean_object*)(l_Lean_Options_instBEq___private__1___closed__0));
v___x_133_ = ((lean_object*)(l_Lean_Options_instBEq___private__1___closed__1));
v___x_134_ = l_Std_DTreeMap_Internal_Impl_Const_beq___redArg(v___x_133_, v___x_132_, v_map_130_, v_map_131_);
return v___x_134_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_instBEq___lam__0___boxed(lean_object* v_o1_135_, lean_object* v_o2_136_){
_start:
{
uint8_t v_res_137_; lean_object* v_r_138_; 
v_res_137_ = l_Lean_Options_instBEq___lam__0(v_o1_135_, v_o2_136_);
v_r_138_ = lean_box(v_res_137_);
return v_r_138_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_find_x3f(lean_object* v_o_142_, lean_object* v_k_143_){
_start:
{
lean_object* v_map_144_; lean_object* v___x_145_; 
v_map_144_ = lean_ctor_get(v_o_142_, 0);
v___x_145_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_144_, v_k_143_);
return v___x_145_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_find_x3f___boxed(lean_object* v_o_146_, lean_object* v_k_147_){
_start:
{
lean_object* v_res_148_; 
v_res_148_ = l_Lean_Options_find_x3f(v_o_146_, v_k_147_);
lean_dec(v_k_147_);
lean_dec_ref(v_o_146_);
return v_res_148_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_find(lean_object* v_o_149_, lean_object* v_k_150_){
_start:
{
lean_object* v_map_151_; lean_object* v___x_152_; 
v_map_151_ = lean_ctor_get(v_o_149_, 0);
v___x_152_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_151_, v_k_150_);
return v___x_152_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_find___boxed(lean_object* v_o_153_, lean_object* v_k_154_){
_start:
{
lean_object* v_res_155_; 
v_res_155_ = l_Lean_Options_find(v_o_153_, v_k_154_);
lean_dec(v_k_154_);
lean_dec_ref(v_o_153_);
return v_res_155_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_get_x3f___redArg(lean_object* v_inst_156_, lean_object* v_o_157_, lean_object* v_k_158_){
_start:
{
lean_object* v_map_159_; lean_object* v_ofDataValue_x3f_160_; lean_object* v___x_161_; 
v_map_159_ = lean_ctor_get(v_o_157_, 0);
v_ofDataValue_x3f_160_ = lean_ctor_get(v_inst_156_, 1);
lean_inc_ref(v_ofDataValue_x3f_160_);
lean_dec_ref(v_inst_156_);
v___x_161_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_159_, v_k_158_);
if (!lean_is_scalar(v___x_161_))
{
lean_object* v_val_163_; lean_object* v___x_164_; 
v_val_163_ = lean_ctor_get(v___x_161_, 0);
lean_inc(v_val_163_);
lean_dec_ref_known(v___x_161_, 1);
v___x_164_ = lean_apply_1(v_ofDataValue_x3f_160_, v_val_163_);
return v___x_164_;
}
else
{
lean_object* v___x_162_; 
lean_dec_ref(v_ofDataValue_x3f_160_);
v___x_162_ = lean_box(0);
return v___x_162_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_get_x3f___redArg___boxed(lean_object* v_inst_165_, lean_object* v_o_166_, lean_object* v_k_167_){
_start:
{
lean_object* v_res_168_; 
v_res_168_ = l_Lean_Options_get_x3f___redArg(v_inst_165_, v_o_166_, v_k_167_);
lean_dec(v_k_167_);
lean_dec_ref(v_o_166_);
return v_res_168_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_get_x3f(lean_object* v_00_u03b1_169_, lean_object* v_inst_170_, lean_object* v_o_171_, lean_object* v_k_172_){
_start:
{
lean_object* v_map_173_; lean_object* v_ofDataValue_x3f_174_; lean_object* v___x_175_; 
v_map_173_ = lean_ctor_get(v_o_171_, 0);
v_ofDataValue_x3f_174_ = lean_ctor_get(v_inst_170_, 1);
lean_inc_ref(v_ofDataValue_x3f_174_);
lean_dec_ref(v_inst_170_);
v___x_175_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_173_, v_k_172_);
if (!lean_is_scalar(v___x_175_))
{
lean_object* v_val_177_; lean_object* v___x_178_; 
v_val_177_ = lean_ctor_get(v___x_175_, 0);
lean_inc(v_val_177_);
lean_dec_ref_known(v___x_175_, 1);
v___x_178_ = lean_apply_1(v_ofDataValue_x3f_174_, v_val_177_);
return v___x_178_;
}
else
{
lean_object* v___x_176_; 
lean_dec_ref(v_ofDataValue_x3f_174_);
v___x_176_ = lean_box(0);
return v___x_176_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_get_x3f___boxed(lean_object* v_00_u03b1_179_, lean_object* v_inst_180_, lean_object* v_o_181_, lean_object* v_k_182_){
_start:
{
lean_object* v_res_183_; 
v_res_183_ = l_Lean_Options_get_x3f(v_00_u03b1_179_, v_inst_180_, v_o_181_, v_k_182_);
lean_dec(v_k_182_);
lean_dec_ref(v_o_181_);
return v_res_183_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_get___redArg(lean_object* v_inst_184_, lean_object* v_o_185_, lean_object* v_k_186_, lean_object* v_defVal_187_){
_start:
{
lean_object* v_map_188_; lean_object* v_ofDataValue_x3f_189_; lean_object* v___x_190_; 
v_map_188_ = lean_ctor_get(v_o_185_, 0);
v_ofDataValue_x3f_189_ = lean_ctor_get(v_inst_184_, 1);
lean_inc_ref(v_ofDataValue_x3f_189_);
lean_dec_ref(v_inst_184_);
v___x_190_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_188_, v_k_186_);
if (!lean_is_scalar(v___x_190_))
{
lean_object* v_val_191_; lean_object* v___x_192_; 
v_val_191_ = lean_ctor_get(v___x_190_, 0);
lean_inc(v_val_191_);
lean_dec_ref_known(v___x_190_, 1);
v___x_192_ = lean_apply_1(v_ofDataValue_x3f_189_, v_val_191_);
if (!lean_is_scalar(v___x_192_))
{
lean_object* v_val_193_; 
v_val_193_ = lean_ctor_get(v___x_192_, 0);
lean_inc(v_val_193_);
lean_dec_ref_known(v___x_192_, 1);
return v_val_193_;
}
else
{
lean_inc(v_defVal_187_);
return v_defVal_187_;
}
}
else
{
lean_dec_ref(v_ofDataValue_x3f_189_);
lean_inc(v_defVal_187_);
return v_defVal_187_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_get___redArg___boxed(lean_object* v_inst_194_, lean_object* v_o_195_, lean_object* v_k_196_, lean_object* v_defVal_197_){
_start:
{
lean_object* v_res_198_; 
v_res_198_ = l_Lean_Options_get___redArg(v_inst_194_, v_o_195_, v_k_196_, v_defVal_197_);
lean_dec(v_defVal_197_);
lean_dec(v_k_196_);
lean_dec_ref(v_o_195_);
return v_res_198_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_get(lean_object* v_00_u03b1_199_, lean_object* v_inst_200_, lean_object* v_o_201_, lean_object* v_k_202_, lean_object* v_defVal_203_){
_start:
{
lean_object* v_map_204_; lean_object* v_ofDataValue_x3f_205_; lean_object* v___x_206_; 
v_map_204_ = lean_ctor_get(v_o_201_, 0);
v_ofDataValue_x3f_205_ = lean_ctor_get(v_inst_200_, 1);
lean_inc_ref(v_ofDataValue_x3f_205_);
lean_dec_ref(v_inst_200_);
v___x_206_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_204_, v_k_202_);
if (!lean_is_scalar(v___x_206_))
{
lean_object* v_val_207_; lean_object* v___x_208_; 
v_val_207_ = lean_ctor_get(v___x_206_, 0);
lean_inc(v_val_207_);
lean_dec_ref_known(v___x_206_, 1);
v___x_208_ = lean_apply_1(v_ofDataValue_x3f_205_, v_val_207_);
if (!lean_is_scalar(v___x_208_))
{
lean_object* v_val_209_; 
v_val_209_ = lean_ctor_get(v___x_208_, 0);
lean_inc(v_val_209_);
lean_dec_ref_known(v___x_208_, 1);
return v_val_209_;
}
else
{
lean_inc(v_defVal_203_);
return v_defVal_203_;
}
}
else
{
lean_dec_ref(v_ofDataValue_x3f_205_);
lean_inc(v_defVal_203_);
return v_defVal_203_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_get___boxed(lean_object* v_00_u03b1_210_, lean_object* v_inst_211_, lean_object* v_o_212_, lean_object* v_k_213_, lean_object* v_defVal_214_){
_start:
{
lean_object* v_res_215_; 
v_res_215_ = l_Lean_Options_get(v_00_u03b1_210_, v_inst_211_, v_o_212_, v_k_213_, v_defVal_214_);
lean_dec(v_defVal_214_);
lean_dec(v_k_213_);
lean_dec_ref(v_o_212_);
return v_res_215_;
}
}
LEAN_EXPORT uint8_t l_Lean_Options_getBool(lean_object* v_o_216_, lean_object* v_k_217_, uint8_t v_defVal_218_){
_start:
{
lean_object* v_map_219_; lean_object* v___x_220_; 
v_map_219_ = lean_ctor_get(v_o_216_, 0);
v___x_220_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_219_, v_k_217_);
if (!lean_is_scalar(v___x_220_))
{
lean_object* v_val_221_; 
v_val_221_ = lean_ctor_get(v___x_220_, 0);
lean_inc(v_val_221_);
lean_dec_ref_known(v___x_220_, 1);
if (lean_obj_tag(v_val_221_) == 1)
{
uint8_t v_v_222_; 
v_v_222_ = lean_ctor_get_uint8(v_val_221_, 0);
lean_dec_ref_known(v_val_221_, 0);
return v_v_222_;
}
else
{
lean_dec(v_val_221_);
return v_defVal_218_;
}
}
else
{
return v_defVal_218_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_getBool___boxed(lean_object* v_o_223_, lean_object* v_k_224_, lean_object* v_defVal_225_){
_start:
{
uint8_t v_defVal_boxed_226_; uint8_t v_res_227_; lean_object* v_r_228_; 
v_defVal_boxed_226_ = lean_unbox(v_defVal_225_);
v_res_227_ = l_Lean_Options_getBool(v_o_223_, v_k_224_, v_defVal_boxed_226_);
lean_dec(v_k_224_);
lean_dec_ref(v_o_223_);
v_r_228_ = lean_box(v_res_227_);
return v_r_228_;
}
}
LEAN_EXPORT uint8_t l_Lean_Options_contains(lean_object* v_o_229_, lean_object* v_k_230_){
_start:
{
lean_object* v_map_231_; uint8_t v___x_232_; 
v_map_231_ = lean_ctor_get(v_o_229_, 0);
v___x_232_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_k_230_, v_map_231_);
return v___x_232_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_contains___boxed(lean_object* v_o_233_, lean_object* v_k_234_){
_start:
{
uint8_t v_res_235_; lean_object* v_r_236_; 
v_res_235_ = l_Lean_Options_contains(v_o_233_, v_k_234_);
lean_dec(v_k_234_);
lean_dec_ref(v_o_233_);
v_r_236_ = lean_box(v_res_235_);
return v_r_236_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_insert(lean_object* v_o_240_, lean_object* v_k_241_, lean_object* v_v_242_){
_start:
{
lean_object* v_map_243_; uint8_t v_hasTrace_244_; lean_object* v___x_246_; uint8_t v_isShared_247_; uint8_t v_isSharedCheck_257_; 
v_map_243_ = lean_ctor_get(v_o_240_, 0);
v_hasTrace_244_ = lean_ctor_get_uint8(v_o_240_, sizeof(void*)*1);
v_isSharedCheck_257_ = !lean_is_exclusive(v_o_240_);
if (v_isSharedCheck_257_ == 0)
{
v___x_246_ = v_o_240_;
v_isShared_247_ = v_isSharedCheck_257_;
goto v_resetjp_245_;
}
else
{
lean_inc(v_map_243_);
lean_dec(v_o_240_);
v___x_246_ = lean_box(0);
v_isShared_247_ = v_isSharedCheck_257_;
goto v_resetjp_245_;
}
v_resetjp_245_:
{
lean_object* v___x_248_; 
lean_inc(v_k_241_);
v___x_248_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_241_, v_v_242_, v_map_243_);
if (v_hasTrace_244_ == 0)
{
lean_object* v___x_249_; uint8_t v___x_250_; lean_object* v___x_252_; 
v___x_249_ = ((lean_object*)(l_Lean_Options_insert___closed__1));
v___x_250_ = l_Lean_Name_isPrefixOf(v___x_249_, v_k_241_);
lean_dec(v_k_241_);
if (v_isShared_247_ == 0)
{
lean_ctor_set(v___x_246_, 0, v___x_248_);
v___x_252_ = v___x_246_;
goto v_reusejp_251_;
}
else
{
lean_object* v_reuseFailAlloc_253_; 
v_reuseFailAlloc_253_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_253_, 0, v___x_248_);
v___x_252_ = v_reuseFailAlloc_253_;
goto v_reusejp_251_;
}
v_reusejp_251_:
{
lean_ctor_set_uint8(v___x_252_, sizeof(void*)*1, v___x_250_);
return v___x_252_;
}
}
else
{
lean_object* v___x_255_; 
lean_dec(v_k_241_);
if (v_isShared_247_ == 0)
{
lean_ctor_set(v___x_246_, 0, v___x_248_);
v___x_255_ = v___x_246_;
goto v_reusejp_254_;
}
else
{
lean_object* v_reuseFailAlloc_256_; 
v_reuseFailAlloc_256_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_256_, 0, v___x_248_);
lean_ctor_set_uint8(v_reuseFailAlloc_256_, sizeof(void*)*1, v_hasTrace_244_);
v___x_255_ = v_reuseFailAlloc_256_;
goto v_reusejp_254_;
}
v_reusejp_254_:
{
return v___x_255_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___redArg(lean_object* v_inst_258_, lean_object* v_o_259_, lean_object* v_k_260_, lean_object* v_v_261_){
_start:
{
lean_object* v_toDataValue_262_; lean_object* v_map_263_; uint8_t v_hasTrace_264_; lean_object* v___x_266_; uint8_t v_isShared_267_; uint8_t v_isSharedCheck_278_; 
v_toDataValue_262_ = lean_ctor_get(v_inst_258_, 0);
lean_inc_ref(v_toDataValue_262_);
lean_dec_ref(v_inst_258_);
v_map_263_ = lean_ctor_get(v_o_259_, 0);
v_hasTrace_264_ = lean_ctor_get_uint8(v_o_259_, sizeof(void*)*1);
v_isSharedCheck_278_ = !lean_is_exclusive(v_o_259_);
if (v_isSharedCheck_278_ == 0)
{
v___x_266_ = v_o_259_;
v_isShared_267_ = v_isSharedCheck_278_;
goto v_resetjp_265_;
}
else
{
lean_inc(v_map_263_);
lean_dec(v_o_259_);
v___x_266_ = lean_box(0);
v_isShared_267_ = v_isSharedCheck_278_;
goto v_resetjp_265_;
}
v_resetjp_265_:
{
lean_object* v___x_268_; lean_object* v___x_269_; 
v___x_268_ = lean_apply_1(v_toDataValue_262_, v_v_261_);
lean_inc(v_k_260_);
v___x_269_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_260_, v___x_268_, v_map_263_);
if (v_hasTrace_264_ == 0)
{
lean_object* v___x_270_; uint8_t v___x_271_; lean_object* v___x_273_; 
v___x_270_ = ((lean_object*)(l_Lean_Options_insert___closed__1));
v___x_271_ = l_Lean_Name_isPrefixOf(v___x_270_, v_k_260_);
lean_dec(v_k_260_);
if (v_isShared_267_ == 0)
{
lean_ctor_set(v___x_266_, 0, v___x_269_);
v___x_273_ = v___x_266_;
goto v_reusejp_272_;
}
else
{
lean_object* v_reuseFailAlloc_274_; 
v_reuseFailAlloc_274_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_274_, 0, v___x_269_);
v___x_273_ = v_reuseFailAlloc_274_;
goto v_reusejp_272_;
}
v_reusejp_272_:
{
lean_ctor_set_uint8(v___x_273_, sizeof(void*)*1, v___x_271_);
return v___x_273_;
}
}
else
{
lean_object* v___x_276_; 
lean_dec(v_k_260_);
if (v_isShared_267_ == 0)
{
lean_ctor_set(v___x_266_, 0, v___x_269_);
v___x_276_ = v___x_266_;
goto v_reusejp_275_;
}
else
{
lean_object* v_reuseFailAlloc_277_; 
v_reuseFailAlloc_277_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_277_, 0, v___x_269_);
lean_ctor_set_uint8(v_reuseFailAlloc_277_, sizeof(void*)*1, v_hasTrace_264_);
v___x_276_ = v_reuseFailAlloc_277_;
goto v_reusejp_275_;
}
v_reusejp_275_:
{
return v___x_276_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set(lean_object* v_00_u03b1_279_, lean_object* v_inst_280_, lean_object* v_o_281_, lean_object* v_k_282_, lean_object* v_v_283_){
_start:
{
lean_object* v___x_284_; 
v___x_284_ = l_Lean_Options_set___redArg(v_inst_280_, v_o_281_, v_k_282_, v_v_283_);
return v___x_284_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_setBool(lean_object* v_o_285_, lean_object* v_k_286_, uint8_t v_v_287_){
_start:
{
lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; 
v___x_288_ = l_Lean_KVMap_instValueBool;
v___x_289_ = lean_box(v_v_287_);
v___x_290_ = l_Lean_Options_set___redArg(v___x_288_, v_o_285_, v_k_286_, v___x_289_);
return v___x_290_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_setBool___boxed(lean_object* v_o_291_, lean_object* v_k_292_, lean_object* v_v_293_){
_start:
{
uint8_t v_v_boxed_294_; lean_object* v_res_295_; 
v_v_boxed_294_ = lean_unbox(v_v_293_);
v_res_295_ = l_Lean_Options_setBool(v_o_291_, v_k_292_, v_v_boxed_294_);
return v_res_295_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Options_erase_spec__1(lean_object* v_init_296_, lean_object* v_x_297_){
_start:
{
if (!lean_is_scalar(v_x_297_))
{
lean_object* v_k_298_; lean_object* v_l_299_; lean_object* v_r_300_; lean_object* v___x_301_; lean_object* v___x_302_; 
v_k_298_ = lean_ctor_get(v_x_297_, 1);
v_l_299_ = lean_ctor_get(v_x_297_, 3);
v_r_300_ = lean_ctor_get(v_x_297_, 4);
v___x_301_ = l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Options_erase_spec__1(v_init_296_, v_r_300_);
lean_inc(v_k_298_);
v___x_302_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_302_, 0, v_k_298_);
lean_ctor_set(v___x_302_, 1, v___x_301_);
v_init_296_ = v___x_302_;
v_x_297_ = v_l_299_;
goto _start;
}
else
{
return v_init_296_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Options_erase_spec__1___boxed(lean_object* v_init_304_, lean_object* v_x_305_){
_start:
{
lean_object* v_res_306_; 
v_res_306_ = l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Options_erase_spec__1(v_init_304_, v_x_305_);
lean_dec(v_x_305_);
return v_res_306_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Options_erase_spec__2(lean_object* v_x_307_){
_start:
{
if (!lean_is_scalar(v_x_307_))
{
lean_object* v_head_309_; lean_object* v_tail_310_; lean_object* v___x_311_; uint8_t v___x_312_; 
v_head_309_ = lean_ctor_get(v_x_307_, 0);
v_tail_310_ = lean_ctor_get(v_x_307_, 1);
v___x_311_ = ((lean_object*)(l_Lean_Options_insert___closed__1));
v___x_312_ = l_Lean_Name_isPrefixOf(v___x_311_, v_head_309_);
if (v___x_312_ == 0)
{
v_x_307_ = v_tail_310_;
goto _start;
}
else
{
return v___x_312_;
}
}
else
{
uint8_t v___x_308_; 
v___x_308_ = 0;
return v___x_308_;
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Options_erase_spec__2___boxed(lean_object* v_x_314_){
_start:
{
uint8_t v_res_315_; lean_object* v_r_316_; 
v_res_315_ = l_List_any___at___00Lean_Options_erase_spec__2(v_x_314_);
lean_dec(v_x_314_);
v_r_316_ = lean_box(v_res_315_);
return v_r_316_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Options_erase_spec__0___redArg(lean_object* v_k_317_, lean_object* v_t_318_){
_start:
{
if (!lean_is_scalar(v_t_318_))
{
lean_object* v_k_319_; lean_object* v_v_320_; lean_object* v_l_321_; lean_object* v_r_322_; lean_object* v___x_324_; uint8_t v_isShared_325_; uint8_t v_isSharedCheck_949_; 
v_k_319_ = lean_ctor_get(v_t_318_, 1);
v_v_320_ = lean_ctor_get(v_t_318_, 2);
v_l_321_ = lean_ctor_get(v_t_318_, 3);
v_r_322_ = lean_ctor_get(v_t_318_, 4);
v_isSharedCheck_949_ = !lean_is_exclusive(v_t_318_);
if (v_isSharedCheck_949_ == 0)
{
lean_object* v_unused_950_; 
v_unused_950_ = lean_ctor_get(v_t_318_, 0);
lean_dec(v_unused_950_);
v___x_324_ = v_t_318_;
v_isShared_325_ = v_isSharedCheck_949_;
goto v_resetjp_323_;
}
else
{
lean_inc(v_r_322_);
lean_inc(v_l_321_);
lean_inc(v_v_320_);
lean_inc(v_k_319_);
lean_dec(v_t_318_);
v___x_324_ = lean_box(0);
v_isShared_325_ = v_isSharedCheck_949_;
goto v_resetjp_323_;
}
v_resetjp_323_:
{
uint8_t v___x_326_; 
v___x_326_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_317_, v_k_319_);
switch(v___x_326_)
{
case 0:
{
lean_object* v_impl_327_; lean_object* v___x_328_; 
v_impl_327_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Options_erase_spec__0___redArg(v_k_317_, v_l_321_);
v___x_328_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_327_))
{
if (!lean_is_scalar(v_r_322_))
{
lean_object* v_size_329_; lean_object* v_size_330_; lean_object* v_k_331_; lean_object* v_v_332_; lean_object* v_l_333_; lean_object* v_r_334_; lean_object* v___x_335_; lean_object* v___x_336_; uint8_t v___x_337_; 
v_size_329_ = lean_ctor_get(v_impl_327_, 0);
v_size_330_ = lean_ctor_get(v_r_322_, 0);
v_k_331_ = lean_ctor_get(v_r_322_, 1);
v_v_332_ = lean_ctor_get(v_r_322_, 2);
v_l_333_ = lean_ctor_get(v_r_322_, 3);
lean_inc(v_l_333_);
v_r_334_ = lean_ctor_get(v_r_322_, 4);
v___x_335_ = lean_unsigned_to_nat(3u);
v___x_336_ = lean_nat_mul(v___x_335_, v_size_329_);
v___x_337_ = lean_nat_dec_lt(v___x_336_, v_size_330_);
lean_dec(v___x_336_);
if (v___x_337_ == 0)
{
lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_341_; 
lean_dec(v_l_333_);
v___x_338_ = lean_nat_add(v___x_328_, v_size_329_);
v___x_339_ = lean_nat_add(v___x_338_, v_size_330_);
lean_dec(v___x_338_);
if (v_isShared_325_ == 0)
{
lean_ctor_set(v___x_324_, 3, v_impl_327_);
lean_ctor_set(v___x_324_, 0, v___x_339_);
v___x_341_ = v___x_324_;
goto v_reusejp_340_;
}
else
{
lean_object* v_reuseFailAlloc_342_; 
v_reuseFailAlloc_342_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_342_, 0, v___x_339_);
lean_ctor_set(v_reuseFailAlloc_342_, 1, v_k_319_);
lean_ctor_set(v_reuseFailAlloc_342_, 2, v_v_320_);
lean_ctor_set(v_reuseFailAlloc_342_, 3, v_impl_327_);
lean_ctor_set(v_reuseFailAlloc_342_, 4, v_r_322_);
v___x_341_ = v_reuseFailAlloc_342_;
goto v_reusejp_340_;
}
v_reusejp_340_:
{
return v___x_341_;
}
}
else
{
lean_object* v___x_344_; uint8_t v_isShared_345_; uint8_t v_isSharedCheck_397_; 
lean_inc(v_r_334_);
lean_inc(v_v_332_);
lean_inc(v_k_331_);
lean_inc(v_size_330_);
v_isSharedCheck_397_ = !lean_is_exclusive(v_r_322_);
if (v_isSharedCheck_397_ == 0)
{
lean_object* v_unused_398_; lean_object* v_unused_399_; lean_object* v_unused_400_; lean_object* v_unused_401_; lean_object* v_unused_402_; 
v_unused_398_ = lean_ctor_get(v_r_322_, 4);
lean_dec(v_unused_398_);
v_unused_399_ = lean_ctor_get(v_r_322_, 3);
lean_dec(v_unused_399_);
v_unused_400_ = lean_ctor_get(v_r_322_, 2);
lean_dec(v_unused_400_);
v_unused_401_ = lean_ctor_get(v_r_322_, 1);
lean_dec(v_unused_401_);
v_unused_402_ = lean_ctor_get(v_r_322_, 0);
lean_dec(v_unused_402_);
v___x_344_ = v_r_322_;
v_isShared_345_ = v_isSharedCheck_397_;
goto v_resetjp_343_;
}
else
{
lean_dec(v_r_322_);
v___x_344_ = lean_box(0);
v_isShared_345_ = v_isSharedCheck_397_;
goto v_resetjp_343_;
}
v_resetjp_343_:
{
lean_object* v_size_346_; lean_object* v_k_347_; lean_object* v_v_348_; lean_object* v_l_349_; lean_object* v_r_350_; lean_object* v_size_351_; lean_object* v___x_352_; lean_object* v___x_353_; uint8_t v___x_354_; 
v_size_346_ = lean_ctor_get(v_l_333_, 0);
v_k_347_ = lean_ctor_get(v_l_333_, 1);
v_v_348_ = lean_ctor_get(v_l_333_, 2);
v_l_349_ = lean_ctor_get(v_l_333_, 3);
v_r_350_ = lean_ctor_get(v_l_333_, 4);
v_size_351_ = lean_ctor_get(v_r_334_, 0);
v___x_352_ = lean_unsigned_to_nat(2u);
v___x_353_ = lean_nat_mul(v___x_352_, v_size_351_);
v___x_354_ = lean_nat_dec_lt(v_size_346_, v___x_353_);
lean_dec(v___x_353_);
if (v___x_354_ == 0)
{
lean_object* v___x_356_; uint8_t v_isShared_357_; uint8_t v_isSharedCheck_382_; 
lean_inc(v_r_350_);
lean_inc(v_l_349_);
lean_inc(v_v_348_);
lean_inc(v_k_347_);
v_isSharedCheck_382_ = !lean_is_exclusive(v_l_333_);
if (v_isSharedCheck_382_ == 0)
{
lean_object* v_unused_383_; lean_object* v_unused_384_; lean_object* v_unused_385_; lean_object* v_unused_386_; lean_object* v_unused_387_; 
v_unused_383_ = lean_ctor_get(v_l_333_, 4);
lean_dec(v_unused_383_);
v_unused_384_ = lean_ctor_get(v_l_333_, 3);
lean_dec(v_unused_384_);
v_unused_385_ = lean_ctor_get(v_l_333_, 2);
lean_dec(v_unused_385_);
v_unused_386_ = lean_ctor_get(v_l_333_, 1);
lean_dec(v_unused_386_);
v_unused_387_ = lean_ctor_get(v_l_333_, 0);
lean_dec(v_unused_387_);
v___x_356_ = v_l_333_;
v_isShared_357_ = v_isSharedCheck_382_;
goto v_resetjp_355_;
}
else
{
lean_dec(v_l_333_);
v___x_356_ = lean_box(0);
v_isShared_357_ = v_isSharedCheck_382_;
goto v_resetjp_355_;
}
v_resetjp_355_:
{
lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___y_361_; lean_object* v___y_362_; lean_object* v___y_363_; lean_object* v___y_372_; 
v___x_358_ = lean_nat_add(v___x_328_, v_size_329_);
v___x_359_ = lean_nat_add(v___x_358_, v_size_330_);
lean_dec(v_size_330_);
if (!lean_is_scalar(v_l_349_))
{
lean_object* v_size_380_; 
v_size_380_ = lean_ctor_get(v_l_349_, 0);
lean_inc(v_size_380_);
v___y_372_ = v_size_380_;
goto v___jp_371_;
}
else
{
lean_object* v___x_381_; 
v___x_381_ = lean_unsigned_to_nat(0u);
v___y_372_ = v___x_381_;
goto v___jp_371_;
}
v___jp_360_:
{
lean_object* v___x_364_; lean_object* v___x_366_; 
v___x_364_ = lean_nat_add(v___y_362_, v___y_363_);
lean_dec(v___y_363_);
lean_dec(v___y_362_);
if (v_isShared_357_ == 0)
{
lean_ctor_set(v___x_356_, 4, v_r_334_);
lean_ctor_set(v___x_356_, 3, v_r_350_);
lean_ctor_set(v___x_356_, 2, v_v_332_);
lean_ctor_set(v___x_356_, 1, v_k_331_);
lean_ctor_set(v___x_356_, 0, v___x_364_);
v___x_366_ = v___x_356_;
goto v_reusejp_365_;
}
else
{
lean_object* v_reuseFailAlloc_370_; 
v_reuseFailAlloc_370_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_370_, 0, v___x_364_);
lean_ctor_set(v_reuseFailAlloc_370_, 1, v_k_331_);
lean_ctor_set(v_reuseFailAlloc_370_, 2, v_v_332_);
lean_ctor_set(v_reuseFailAlloc_370_, 3, v_r_350_);
lean_ctor_set(v_reuseFailAlloc_370_, 4, v_r_334_);
v___x_366_ = v_reuseFailAlloc_370_;
goto v_reusejp_365_;
}
v_reusejp_365_:
{
lean_object* v___x_368_; 
if (v_isShared_345_ == 0)
{
lean_ctor_set(v___x_344_, 4, v___x_366_);
lean_ctor_set(v___x_344_, 3, v___y_361_);
lean_ctor_set(v___x_344_, 2, v_v_348_);
lean_ctor_set(v___x_344_, 1, v_k_347_);
lean_ctor_set(v___x_344_, 0, v___x_359_);
v___x_368_ = v___x_344_;
goto v_reusejp_367_;
}
else
{
lean_object* v_reuseFailAlloc_369_; 
v_reuseFailAlloc_369_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_369_, 0, v___x_359_);
lean_ctor_set(v_reuseFailAlloc_369_, 1, v_k_347_);
lean_ctor_set(v_reuseFailAlloc_369_, 2, v_v_348_);
lean_ctor_set(v_reuseFailAlloc_369_, 3, v___y_361_);
lean_ctor_set(v_reuseFailAlloc_369_, 4, v___x_366_);
v___x_368_ = v_reuseFailAlloc_369_;
goto v_reusejp_367_;
}
v_reusejp_367_:
{
return v___x_368_;
}
}
}
v___jp_371_:
{
lean_object* v___x_373_; lean_object* v___x_375_; 
v___x_373_ = lean_nat_add(v___x_358_, v___y_372_);
lean_dec(v___y_372_);
lean_dec(v___x_358_);
if (v_isShared_325_ == 0)
{
lean_ctor_set(v___x_324_, 4, v_l_349_);
lean_ctor_set(v___x_324_, 3, v_impl_327_);
lean_ctor_set(v___x_324_, 0, v___x_373_);
v___x_375_ = v___x_324_;
goto v_reusejp_374_;
}
else
{
lean_object* v_reuseFailAlloc_379_; 
v_reuseFailAlloc_379_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_379_, 0, v___x_373_);
lean_ctor_set(v_reuseFailAlloc_379_, 1, v_k_319_);
lean_ctor_set(v_reuseFailAlloc_379_, 2, v_v_320_);
lean_ctor_set(v_reuseFailAlloc_379_, 3, v_impl_327_);
lean_ctor_set(v_reuseFailAlloc_379_, 4, v_l_349_);
v___x_375_ = v_reuseFailAlloc_379_;
goto v_reusejp_374_;
}
v_reusejp_374_:
{
lean_object* v___x_376_; 
v___x_376_ = lean_nat_add(v___x_328_, v_size_351_);
if (!lean_is_scalar(v_r_350_))
{
lean_object* v_size_377_; 
v_size_377_ = lean_ctor_get(v_r_350_, 0);
lean_inc(v_size_377_);
v___y_361_ = v___x_375_;
v___y_362_ = v___x_376_;
v___y_363_ = v_size_377_;
goto v___jp_360_;
}
else
{
lean_object* v___x_378_; 
v___x_378_ = lean_unsigned_to_nat(0u);
v___y_361_ = v___x_375_;
v___y_362_ = v___x_376_;
v___y_363_ = v___x_378_;
goto v___jp_360_;
}
}
}
}
}
else
{
lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___x_392_; 
v___x_388_ = lean_nat_add(v___x_328_, v_size_329_);
v___x_389_ = lean_nat_add(v___x_388_, v_size_330_);
lean_dec(v_size_330_);
v___x_390_ = lean_nat_add(v___x_388_, v_size_346_);
lean_dec(v___x_388_);
if (v_isShared_345_ == 0)
{
lean_ctor_set(v___x_344_, 4, v_l_333_);
lean_ctor_set(v___x_344_, 3, v_impl_327_);
lean_ctor_set(v___x_344_, 2, v_v_320_);
lean_ctor_set(v___x_344_, 1, v_k_319_);
lean_ctor_set(v___x_344_, 0, v___x_390_);
v___x_392_ = v___x_344_;
goto v_reusejp_391_;
}
else
{
lean_object* v_reuseFailAlloc_396_; 
v_reuseFailAlloc_396_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_396_, 0, v___x_390_);
lean_ctor_set(v_reuseFailAlloc_396_, 1, v_k_319_);
lean_ctor_set(v_reuseFailAlloc_396_, 2, v_v_320_);
lean_ctor_set(v_reuseFailAlloc_396_, 3, v_impl_327_);
lean_ctor_set(v_reuseFailAlloc_396_, 4, v_l_333_);
v___x_392_ = v_reuseFailAlloc_396_;
goto v_reusejp_391_;
}
v_reusejp_391_:
{
lean_object* v___x_394_; 
if (v_isShared_325_ == 0)
{
lean_ctor_set(v___x_324_, 4, v_r_334_);
lean_ctor_set(v___x_324_, 3, v___x_392_);
lean_ctor_set(v___x_324_, 2, v_v_332_);
lean_ctor_set(v___x_324_, 1, v_k_331_);
lean_ctor_set(v___x_324_, 0, v___x_389_);
v___x_394_ = v___x_324_;
goto v_reusejp_393_;
}
else
{
lean_object* v_reuseFailAlloc_395_; 
v_reuseFailAlloc_395_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_395_, 0, v___x_389_);
lean_ctor_set(v_reuseFailAlloc_395_, 1, v_k_331_);
lean_ctor_set(v_reuseFailAlloc_395_, 2, v_v_332_);
lean_ctor_set(v_reuseFailAlloc_395_, 3, v___x_392_);
lean_ctor_set(v_reuseFailAlloc_395_, 4, v_r_334_);
v___x_394_ = v_reuseFailAlloc_395_;
goto v_reusejp_393_;
}
v_reusejp_393_:
{
return v___x_394_;
}
}
}
}
}
}
else
{
lean_object* v_size_403_; lean_object* v___x_404_; lean_object* v___x_406_; 
v_size_403_ = lean_ctor_get(v_impl_327_, 0);
v___x_404_ = lean_nat_add(v___x_328_, v_size_403_);
if (v_isShared_325_ == 0)
{
lean_ctor_set(v___x_324_, 3, v_impl_327_);
lean_ctor_set(v___x_324_, 0, v___x_404_);
v___x_406_ = v___x_324_;
goto v_reusejp_405_;
}
else
{
lean_object* v_reuseFailAlloc_407_; 
v_reuseFailAlloc_407_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_407_, 0, v___x_404_);
lean_ctor_set(v_reuseFailAlloc_407_, 1, v_k_319_);
lean_ctor_set(v_reuseFailAlloc_407_, 2, v_v_320_);
lean_ctor_set(v_reuseFailAlloc_407_, 3, v_impl_327_);
lean_ctor_set(v_reuseFailAlloc_407_, 4, v_r_322_);
v___x_406_ = v_reuseFailAlloc_407_;
goto v_reusejp_405_;
}
v_reusejp_405_:
{
return v___x_406_;
}
}
}
else
{
if (!lean_is_scalar(v_r_322_))
{
lean_object* v_l_408_; 
v_l_408_ = lean_ctor_get(v_r_322_, 3);
lean_inc(v_l_408_);
if (!lean_is_scalar(v_l_408_))
{
lean_object* v_r_409_; 
v_r_409_ = lean_ctor_get(v_r_322_, 4);
lean_inc(v_r_409_);
if (!lean_is_scalar(v_r_409_))
{
lean_object* v_size_410_; lean_object* v_k_411_; lean_object* v_v_412_; lean_object* v___x_414_; uint8_t v_isShared_415_; uint8_t v_isSharedCheck_425_; 
v_size_410_ = lean_ctor_get(v_r_322_, 0);
v_k_411_ = lean_ctor_get(v_r_322_, 1);
v_v_412_ = lean_ctor_get(v_r_322_, 2);
v_isSharedCheck_425_ = !lean_is_exclusive(v_r_322_);
if (v_isSharedCheck_425_ == 0)
{
lean_object* v_unused_426_; lean_object* v_unused_427_; 
v_unused_426_ = lean_ctor_get(v_r_322_, 4);
lean_dec(v_unused_426_);
v_unused_427_ = lean_ctor_get(v_r_322_, 3);
lean_dec(v_unused_427_);
v___x_414_ = v_r_322_;
v_isShared_415_ = v_isSharedCheck_425_;
goto v_resetjp_413_;
}
else
{
lean_inc(v_v_412_);
lean_inc(v_k_411_);
lean_inc(v_size_410_);
lean_dec(v_r_322_);
v___x_414_ = lean_box(0);
v_isShared_415_ = v_isSharedCheck_425_;
goto v_resetjp_413_;
}
v_resetjp_413_:
{
lean_object* v_size_416_; lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_420_; 
v_size_416_ = lean_ctor_get(v_l_408_, 0);
v___x_417_ = lean_nat_add(v___x_328_, v_size_410_);
lean_dec(v_size_410_);
v___x_418_ = lean_nat_add(v___x_328_, v_size_416_);
if (v_isShared_415_ == 0)
{
lean_ctor_set(v___x_414_, 4, v_l_408_);
lean_ctor_set(v___x_414_, 3, v_impl_327_);
lean_ctor_set(v___x_414_, 2, v_v_320_);
lean_ctor_set(v___x_414_, 1, v_k_319_);
lean_ctor_set(v___x_414_, 0, v___x_418_);
v___x_420_ = v___x_414_;
goto v_reusejp_419_;
}
else
{
lean_object* v_reuseFailAlloc_424_; 
v_reuseFailAlloc_424_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_424_, 0, v___x_418_);
lean_ctor_set(v_reuseFailAlloc_424_, 1, v_k_319_);
lean_ctor_set(v_reuseFailAlloc_424_, 2, v_v_320_);
lean_ctor_set(v_reuseFailAlloc_424_, 3, v_impl_327_);
lean_ctor_set(v_reuseFailAlloc_424_, 4, v_l_408_);
v___x_420_ = v_reuseFailAlloc_424_;
goto v_reusejp_419_;
}
v_reusejp_419_:
{
lean_object* v___x_422_; 
if (v_isShared_325_ == 0)
{
lean_ctor_set(v___x_324_, 4, v_r_409_);
lean_ctor_set(v___x_324_, 3, v___x_420_);
lean_ctor_set(v___x_324_, 2, v_v_412_);
lean_ctor_set(v___x_324_, 1, v_k_411_);
lean_ctor_set(v___x_324_, 0, v___x_417_);
v___x_422_ = v___x_324_;
goto v_reusejp_421_;
}
else
{
lean_object* v_reuseFailAlloc_423_; 
v_reuseFailAlloc_423_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_423_, 0, v___x_417_);
lean_ctor_set(v_reuseFailAlloc_423_, 1, v_k_411_);
lean_ctor_set(v_reuseFailAlloc_423_, 2, v_v_412_);
lean_ctor_set(v_reuseFailAlloc_423_, 3, v___x_420_);
lean_ctor_set(v_reuseFailAlloc_423_, 4, v_r_409_);
v___x_422_ = v_reuseFailAlloc_423_;
goto v_reusejp_421_;
}
v_reusejp_421_:
{
return v___x_422_;
}
}
}
}
else
{
lean_object* v_k_428_; lean_object* v_v_429_; lean_object* v___x_431_; uint8_t v_isShared_432_; uint8_t v_isSharedCheck_452_; 
v_k_428_ = lean_ctor_get(v_r_322_, 1);
v_v_429_ = lean_ctor_get(v_r_322_, 2);
v_isSharedCheck_452_ = !lean_is_exclusive(v_r_322_);
if (v_isSharedCheck_452_ == 0)
{
lean_object* v_unused_453_; lean_object* v_unused_454_; lean_object* v_unused_455_; 
v_unused_453_ = lean_ctor_get(v_r_322_, 4);
lean_dec(v_unused_453_);
v_unused_454_ = lean_ctor_get(v_r_322_, 3);
lean_dec(v_unused_454_);
v_unused_455_ = lean_ctor_get(v_r_322_, 0);
lean_dec(v_unused_455_);
v___x_431_ = v_r_322_;
v_isShared_432_ = v_isSharedCheck_452_;
goto v_resetjp_430_;
}
else
{
lean_inc(v_v_429_);
lean_inc(v_k_428_);
lean_dec(v_r_322_);
v___x_431_ = lean_box(0);
v_isShared_432_ = v_isSharedCheck_452_;
goto v_resetjp_430_;
}
v_resetjp_430_:
{
lean_object* v_k_433_; lean_object* v_v_434_; lean_object* v___x_436_; uint8_t v_isShared_437_; uint8_t v_isSharedCheck_448_; 
v_k_433_ = lean_ctor_get(v_l_408_, 1);
v_v_434_ = lean_ctor_get(v_l_408_, 2);
v_isSharedCheck_448_ = !lean_is_exclusive(v_l_408_);
if (v_isSharedCheck_448_ == 0)
{
lean_object* v_unused_449_; lean_object* v_unused_450_; lean_object* v_unused_451_; 
v_unused_449_ = lean_ctor_get(v_l_408_, 4);
lean_dec(v_unused_449_);
v_unused_450_ = lean_ctor_get(v_l_408_, 3);
lean_dec(v_unused_450_);
v_unused_451_ = lean_ctor_get(v_l_408_, 0);
lean_dec(v_unused_451_);
v___x_436_ = v_l_408_;
v_isShared_437_ = v_isSharedCheck_448_;
goto v_resetjp_435_;
}
else
{
lean_inc(v_v_434_);
lean_inc(v_k_433_);
lean_dec(v_l_408_);
v___x_436_ = lean_box(0);
v_isShared_437_ = v_isSharedCheck_448_;
goto v_resetjp_435_;
}
v_resetjp_435_:
{
lean_object* v___x_438_; lean_object* v___x_440_; 
v___x_438_ = lean_unsigned_to_nat(3u);
if (v_isShared_437_ == 0)
{
lean_ctor_set(v___x_436_, 4, v_r_409_);
lean_ctor_set(v___x_436_, 3, v_r_409_);
lean_ctor_set(v___x_436_, 2, v_v_320_);
lean_ctor_set(v___x_436_, 1, v_k_319_);
lean_ctor_set(v___x_436_, 0, v___x_328_);
v___x_440_ = v___x_436_;
goto v_reusejp_439_;
}
else
{
lean_object* v_reuseFailAlloc_447_; 
v_reuseFailAlloc_447_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_447_, 0, v___x_328_);
lean_ctor_set(v_reuseFailAlloc_447_, 1, v_k_319_);
lean_ctor_set(v_reuseFailAlloc_447_, 2, v_v_320_);
lean_ctor_set(v_reuseFailAlloc_447_, 3, v_r_409_);
lean_ctor_set(v_reuseFailAlloc_447_, 4, v_r_409_);
v___x_440_ = v_reuseFailAlloc_447_;
goto v_reusejp_439_;
}
v_reusejp_439_:
{
lean_object* v___x_442_; 
if (v_isShared_432_ == 0)
{
lean_ctor_set(v___x_431_, 3, v_r_409_);
lean_ctor_set(v___x_431_, 0, v___x_328_);
v___x_442_ = v___x_431_;
goto v_reusejp_441_;
}
else
{
lean_object* v_reuseFailAlloc_446_; 
v_reuseFailAlloc_446_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_446_, 0, v___x_328_);
lean_ctor_set(v_reuseFailAlloc_446_, 1, v_k_428_);
lean_ctor_set(v_reuseFailAlloc_446_, 2, v_v_429_);
lean_ctor_set(v_reuseFailAlloc_446_, 3, v_r_409_);
lean_ctor_set(v_reuseFailAlloc_446_, 4, v_r_409_);
v___x_442_ = v_reuseFailAlloc_446_;
goto v_reusejp_441_;
}
v_reusejp_441_:
{
lean_object* v___x_444_; 
if (v_isShared_325_ == 0)
{
lean_ctor_set(v___x_324_, 4, v___x_442_);
lean_ctor_set(v___x_324_, 3, v___x_440_);
lean_ctor_set(v___x_324_, 2, v_v_434_);
lean_ctor_set(v___x_324_, 1, v_k_433_);
lean_ctor_set(v___x_324_, 0, v___x_438_);
v___x_444_ = v___x_324_;
goto v_reusejp_443_;
}
else
{
lean_object* v_reuseFailAlloc_445_; 
v_reuseFailAlloc_445_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_445_, 0, v___x_438_);
lean_ctor_set(v_reuseFailAlloc_445_, 1, v_k_433_);
lean_ctor_set(v_reuseFailAlloc_445_, 2, v_v_434_);
lean_ctor_set(v_reuseFailAlloc_445_, 3, v___x_440_);
lean_ctor_set(v_reuseFailAlloc_445_, 4, v___x_442_);
v___x_444_ = v_reuseFailAlloc_445_;
goto v_reusejp_443_;
}
v_reusejp_443_:
{
return v___x_444_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_456_; 
v_r_456_ = lean_ctor_get(v_r_322_, 4);
lean_inc(v_r_456_);
if (!lean_is_scalar(v_r_456_))
{
lean_object* v_k_457_; lean_object* v_v_458_; lean_object* v___x_460_; uint8_t v_isShared_461_; uint8_t v_isSharedCheck_469_; 
v_k_457_ = lean_ctor_get(v_r_322_, 1);
v_v_458_ = lean_ctor_get(v_r_322_, 2);
v_isSharedCheck_469_ = !lean_is_exclusive(v_r_322_);
if (v_isSharedCheck_469_ == 0)
{
lean_object* v_unused_470_; lean_object* v_unused_471_; lean_object* v_unused_472_; 
v_unused_470_ = lean_ctor_get(v_r_322_, 4);
lean_dec(v_unused_470_);
v_unused_471_ = lean_ctor_get(v_r_322_, 3);
lean_dec(v_unused_471_);
v_unused_472_ = lean_ctor_get(v_r_322_, 0);
lean_dec(v_unused_472_);
v___x_460_ = v_r_322_;
v_isShared_461_ = v_isSharedCheck_469_;
goto v_resetjp_459_;
}
else
{
lean_inc(v_v_458_);
lean_inc(v_k_457_);
lean_dec(v_r_322_);
v___x_460_ = lean_box(0);
v_isShared_461_ = v_isSharedCheck_469_;
goto v_resetjp_459_;
}
v_resetjp_459_:
{
lean_object* v___x_462_; lean_object* v___x_464_; 
v___x_462_ = lean_unsigned_to_nat(3u);
if (v_isShared_461_ == 0)
{
lean_ctor_set(v___x_460_, 4, v_l_408_);
lean_ctor_set(v___x_460_, 2, v_v_320_);
lean_ctor_set(v___x_460_, 1, v_k_319_);
lean_ctor_set(v___x_460_, 0, v___x_328_);
v___x_464_ = v___x_460_;
goto v_reusejp_463_;
}
else
{
lean_object* v_reuseFailAlloc_468_; 
v_reuseFailAlloc_468_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_468_, 0, v___x_328_);
lean_ctor_set(v_reuseFailAlloc_468_, 1, v_k_319_);
lean_ctor_set(v_reuseFailAlloc_468_, 2, v_v_320_);
lean_ctor_set(v_reuseFailAlloc_468_, 3, v_l_408_);
lean_ctor_set(v_reuseFailAlloc_468_, 4, v_l_408_);
v___x_464_ = v_reuseFailAlloc_468_;
goto v_reusejp_463_;
}
v_reusejp_463_:
{
lean_object* v___x_466_; 
if (v_isShared_325_ == 0)
{
lean_ctor_set(v___x_324_, 4, v_r_456_);
lean_ctor_set(v___x_324_, 3, v___x_464_);
lean_ctor_set(v___x_324_, 2, v_v_458_);
lean_ctor_set(v___x_324_, 1, v_k_457_);
lean_ctor_set(v___x_324_, 0, v___x_462_);
v___x_466_ = v___x_324_;
goto v_reusejp_465_;
}
else
{
lean_object* v_reuseFailAlloc_467_; 
v_reuseFailAlloc_467_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_467_, 0, v___x_462_);
lean_ctor_set(v_reuseFailAlloc_467_, 1, v_k_457_);
lean_ctor_set(v_reuseFailAlloc_467_, 2, v_v_458_);
lean_ctor_set(v_reuseFailAlloc_467_, 3, v___x_464_);
lean_ctor_set(v_reuseFailAlloc_467_, 4, v_r_456_);
v___x_466_ = v_reuseFailAlloc_467_;
goto v_reusejp_465_;
}
v_reusejp_465_:
{
return v___x_466_;
}
}
}
}
else
{
lean_object* v_size_473_; lean_object* v_k_474_; lean_object* v_v_475_; lean_object* v___x_477_; uint8_t v_isShared_478_; uint8_t v_isSharedCheck_486_; 
v_size_473_ = lean_ctor_get(v_r_322_, 0);
v_k_474_ = lean_ctor_get(v_r_322_, 1);
v_v_475_ = lean_ctor_get(v_r_322_, 2);
v_isSharedCheck_486_ = !lean_is_exclusive(v_r_322_);
if (v_isSharedCheck_486_ == 0)
{
lean_object* v_unused_487_; lean_object* v_unused_488_; 
v_unused_487_ = lean_ctor_get(v_r_322_, 4);
lean_dec(v_unused_487_);
v_unused_488_ = lean_ctor_get(v_r_322_, 3);
lean_dec(v_unused_488_);
v___x_477_ = v_r_322_;
v_isShared_478_ = v_isSharedCheck_486_;
goto v_resetjp_476_;
}
else
{
lean_inc(v_v_475_);
lean_inc(v_k_474_);
lean_inc(v_size_473_);
lean_dec(v_r_322_);
v___x_477_ = lean_box(0);
v_isShared_478_ = v_isSharedCheck_486_;
goto v_resetjp_476_;
}
v_resetjp_476_:
{
lean_object* v___x_480_; 
if (v_isShared_478_ == 0)
{
lean_ctor_set(v___x_477_, 3, v_r_456_);
v___x_480_ = v___x_477_;
goto v_reusejp_479_;
}
else
{
lean_object* v_reuseFailAlloc_485_; 
v_reuseFailAlloc_485_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_485_, 0, v_size_473_);
lean_ctor_set(v_reuseFailAlloc_485_, 1, v_k_474_);
lean_ctor_set(v_reuseFailAlloc_485_, 2, v_v_475_);
lean_ctor_set(v_reuseFailAlloc_485_, 3, v_r_456_);
lean_ctor_set(v_reuseFailAlloc_485_, 4, v_r_456_);
v___x_480_ = v_reuseFailAlloc_485_;
goto v_reusejp_479_;
}
v_reusejp_479_:
{
lean_object* v___x_481_; lean_object* v___x_483_; 
v___x_481_ = lean_unsigned_to_nat(2u);
if (v_isShared_325_ == 0)
{
lean_ctor_set(v___x_324_, 4, v___x_480_);
lean_ctor_set(v___x_324_, 3, v_r_456_);
lean_ctor_set(v___x_324_, 0, v___x_481_);
v___x_483_ = v___x_324_;
goto v_reusejp_482_;
}
else
{
lean_object* v_reuseFailAlloc_484_; 
v_reuseFailAlloc_484_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_484_, 0, v___x_481_);
lean_ctor_set(v_reuseFailAlloc_484_, 1, v_k_319_);
lean_ctor_set(v_reuseFailAlloc_484_, 2, v_v_320_);
lean_ctor_set(v_reuseFailAlloc_484_, 3, v_r_456_);
lean_ctor_set(v_reuseFailAlloc_484_, 4, v___x_480_);
v___x_483_ = v_reuseFailAlloc_484_;
goto v_reusejp_482_;
}
v_reusejp_482_:
{
return v___x_483_;
}
}
}
}
}
}
else
{
lean_object* v___x_490_; 
if (v_isShared_325_ == 0)
{
lean_ctor_set(v___x_324_, 3, v_r_322_);
lean_ctor_set(v___x_324_, 0, v___x_328_);
v___x_490_ = v___x_324_;
goto v_reusejp_489_;
}
else
{
lean_object* v_reuseFailAlloc_491_; 
v_reuseFailAlloc_491_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_491_, 0, v___x_328_);
lean_ctor_set(v_reuseFailAlloc_491_, 1, v_k_319_);
lean_ctor_set(v_reuseFailAlloc_491_, 2, v_v_320_);
lean_ctor_set(v_reuseFailAlloc_491_, 3, v_r_322_);
lean_ctor_set(v_reuseFailAlloc_491_, 4, v_r_322_);
v___x_490_ = v_reuseFailAlloc_491_;
goto v_reusejp_489_;
}
v_reusejp_489_:
{
return v___x_490_;
}
}
}
}
case 1:
{
lean_del_object(v___x_324_);
lean_dec(v_v_320_);
lean_dec(v_k_319_);
if (!lean_is_scalar(v_l_321_))
{
if (!lean_is_scalar(v_r_322_))
{
lean_object* v_size_492_; lean_object* v_k_493_; lean_object* v_v_494_; lean_object* v_l_495_; lean_object* v_r_496_; lean_object* v_size_497_; lean_object* v_k_498_; lean_object* v_v_499_; lean_object* v_l_500_; lean_object* v_r_501_; lean_object* v___x_502_; uint8_t v___x_503_; 
v_size_492_ = lean_ctor_get(v_l_321_, 0);
v_k_493_ = lean_ctor_get(v_l_321_, 1);
v_v_494_ = lean_ctor_get(v_l_321_, 2);
v_l_495_ = lean_ctor_get(v_l_321_, 3);
v_r_496_ = lean_ctor_get(v_l_321_, 4);
lean_inc(v_r_496_);
v_size_497_ = lean_ctor_get(v_r_322_, 0);
v_k_498_ = lean_ctor_get(v_r_322_, 1);
v_v_499_ = lean_ctor_get(v_r_322_, 2);
v_l_500_ = lean_ctor_get(v_r_322_, 3);
lean_inc(v_l_500_);
v_r_501_ = lean_ctor_get(v_r_322_, 4);
v___x_502_ = lean_unsigned_to_nat(1u);
v___x_503_ = lean_nat_dec_lt(v_size_492_, v_size_497_);
if (v___x_503_ == 0)
{
lean_object* v___x_505_; uint8_t v_isShared_506_; uint8_t v_isSharedCheck_639_; 
lean_inc(v_l_495_);
lean_inc(v_v_494_);
lean_inc(v_k_493_);
v_isSharedCheck_639_ = !lean_is_exclusive(v_l_321_);
if (v_isSharedCheck_639_ == 0)
{
lean_object* v_unused_640_; lean_object* v_unused_641_; lean_object* v_unused_642_; lean_object* v_unused_643_; lean_object* v_unused_644_; 
v_unused_640_ = lean_ctor_get(v_l_321_, 4);
lean_dec(v_unused_640_);
v_unused_641_ = lean_ctor_get(v_l_321_, 3);
lean_dec(v_unused_641_);
v_unused_642_ = lean_ctor_get(v_l_321_, 2);
lean_dec(v_unused_642_);
v_unused_643_ = lean_ctor_get(v_l_321_, 1);
lean_dec(v_unused_643_);
v_unused_644_ = lean_ctor_get(v_l_321_, 0);
lean_dec(v_unused_644_);
v___x_505_ = v_l_321_;
v_isShared_506_ = v_isSharedCheck_639_;
goto v_resetjp_504_;
}
else
{
lean_dec(v_l_321_);
v___x_505_ = lean_box(0);
v_isShared_506_ = v_isSharedCheck_639_;
goto v_resetjp_504_;
}
v_resetjp_504_:
{
lean_object* v___x_507_; lean_object* v_tree_508_; 
v___x_507_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_493_, v_v_494_, v_l_495_, v_r_496_);
v_tree_508_ = lean_ctor_get(v___x_507_, 2);
if (!lean_is_scalar(v_tree_508_))
{
lean_object* v_k_509_; lean_object* v_v_510_; lean_object* v_size_511_; lean_object* v___x_512_; lean_object* v___x_513_; uint8_t v___x_514_; 
lean_inc_ref(v_tree_508_);
v_k_509_ = lean_ctor_get(v___x_507_, 0);
lean_inc(v_k_509_);
v_v_510_ = lean_ctor_get(v___x_507_, 1);
lean_inc(v_v_510_);
lean_dec_ref(v___x_507_);
v_size_511_ = lean_ctor_get(v_tree_508_, 0);
v___x_512_ = lean_unsigned_to_nat(3u);
v___x_513_ = lean_nat_mul(v___x_512_, v_size_511_);
v___x_514_ = lean_nat_dec_lt(v___x_513_, v_size_497_);
lean_dec(v___x_513_);
if (v___x_514_ == 0)
{
lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___x_518_; 
lean_dec(v_l_500_);
v___x_515_ = lean_nat_add(v___x_502_, v_size_511_);
v___x_516_ = lean_nat_add(v___x_515_, v_size_497_);
lean_dec(v___x_515_);
if (v_isShared_506_ == 0)
{
lean_ctor_set(v___x_505_, 4, v_r_322_);
lean_ctor_set(v___x_505_, 3, v_tree_508_);
lean_ctor_set(v___x_505_, 2, v_v_510_);
lean_ctor_set(v___x_505_, 1, v_k_509_);
lean_ctor_set(v___x_505_, 0, v___x_516_);
v___x_518_ = v___x_505_;
goto v_reusejp_517_;
}
else
{
lean_object* v_reuseFailAlloc_519_; 
v_reuseFailAlloc_519_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_519_, 0, v___x_516_);
lean_ctor_set(v_reuseFailAlloc_519_, 1, v_k_509_);
lean_ctor_set(v_reuseFailAlloc_519_, 2, v_v_510_);
lean_ctor_set(v_reuseFailAlloc_519_, 3, v_tree_508_);
lean_ctor_set(v_reuseFailAlloc_519_, 4, v_r_322_);
v___x_518_ = v_reuseFailAlloc_519_;
goto v_reusejp_517_;
}
v_reusejp_517_:
{
return v___x_518_;
}
}
else
{
lean_object* v___x_521_; uint8_t v_isShared_522_; uint8_t v_isSharedCheck_574_; 
lean_inc(v_r_501_);
lean_inc(v_v_499_);
lean_inc(v_k_498_);
lean_inc(v_size_497_);
v_isSharedCheck_574_ = !lean_is_exclusive(v_r_322_);
if (v_isSharedCheck_574_ == 0)
{
lean_object* v_unused_575_; lean_object* v_unused_576_; lean_object* v_unused_577_; lean_object* v_unused_578_; lean_object* v_unused_579_; 
v_unused_575_ = lean_ctor_get(v_r_322_, 4);
lean_dec(v_unused_575_);
v_unused_576_ = lean_ctor_get(v_r_322_, 3);
lean_dec(v_unused_576_);
v_unused_577_ = lean_ctor_get(v_r_322_, 2);
lean_dec(v_unused_577_);
v_unused_578_ = lean_ctor_get(v_r_322_, 1);
lean_dec(v_unused_578_);
v_unused_579_ = lean_ctor_get(v_r_322_, 0);
lean_dec(v_unused_579_);
v___x_521_ = v_r_322_;
v_isShared_522_ = v_isSharedCheck_574_;
goto v_resetjp_520_;
}
else
{
lean_dec(v_r_322_);
v___x_521_ = lean_box(0);
v_isShared_522_ = v_isSharedCheck_574_;
goto v_resetjp_520_;
}
v_resetjp_520_:
{
lean_object* v_size_523_; lean_object* v_k_524_; lean_object* v_v_525_; lean_object* v_l_526_; lean_object* v_r_527_; lean_object* v_size_528_; lean_object* v___x_529_; lean_object* v___x_530_; uint8_t v___x_531_; 
v_size_523_ = lean_ctor_get(v_l_500_, 0);
v_k_524_ = lean_ctor_get(v_l_500_, 1);
v_v_525_ = lean_ctor_get(v_l_500_, 2);
v_l_526_ = lean_ctor_get(v_l_500_, 3);
v_r_527_ = lean_ctor_get(v_l_500_, 4);
v_size_528_ = lean_ctor_get(v_r_501_, 0);
v___x_529_ = lean_unsigned_to_nat(2u);
v___x_530_ = lean_nat_mul(v___x_529_, v_size_528_);
v___x_531_ = lean_nat_dec_lt(v_size_523_, v___x_530_);
lean_dec(v___x_530_);
if (v___x_531_ == 0)
{
lean_object* v___x_533_; uint8_t v_isShared_534_; uint8_t v_isSharedCheck_559_; 
lean_inc(v_r_527_);
lean_inc(v_l_526_);
lean_inc(v_v_525_);
lean_inc(v_k_524_);
v_isSharedCheck_559_ = !lean_is_exclusive(v_l_500_);
if (v_isSharedCheck_559_ == 0)
{
lean_object* v_unused_560_; lean_object* v_unused_561_; lean_object* v_unused_562_; lean_object* v_unused_563_; lean_object* v_unused_564_; 
v_unused_560_ = lean_ctor_get(v_l_500_, 4);
lean_dec(v_unused_560_);
v_unused_561_ = lean_ctor_get(v_l_500_, 3);
lean_dec(v_unused_561_);
v_unused_562_ = lean_ctor_get(v_l_500_, 2);
lean_dec(v_unused_562_);
v_unused_563_ = lean_ctor_get(v_l_500_, 1);
lean_dec(v_unused_563_);
v_unused_564_ = lean_ctor_get(v_l_500_, 0);
lean_dec(v_unused_564_);
v___x_533_ = v_l_500_;
v_isShared_534_ = v_isSharedCheck_559_;
goto v_resetjp_532_;
}
else
{
lean_dec(v_l_500_);
v___x_533_ = lean_box(0);
v_isShared_534_ = v_isSharedCheck_559_;
goto v_resetjp_532_;
}
v_resetjp_532_:
{
lean_object* v___x_535_; lean_object* v___x_536_; lean_object* v___y_538_; lean_object* v___y_539_; lean_object* v___y_540_; lean_object* v___y_549_; 
v___x_535_ = lean_nat_add(v___x_502_, v_size_511_);
v___x_536_ = lean_nat_add(v___x_535_, v_size_497_);
lean_dec(v_size_497_);
if (!lean_is_scalar(v_l_526_))
{
lean_object* v_size_557_; 
v_size_557_ = lean_ctor_get(v_l_526_, 0);
lean_inc(v_size_557_);
v___y_549_ = v_size_557_;
goto v___jp_548_;
}
else
{
lean_object* v___x_558_; 
v___x_558_ = lean_unsigned_to_nat(0u);
v___y_549_ = v___x_558_;
goto v___jp_548_;
}
v___jp_537_:
{
lean_object* v___x_541_; lean_object* v___x_543_; 
v___x_541_ = lean_nat_add(v___y_538_, v___y_540_);
lean_dec(v___y_540_);
lean_dec(v___y_538_);
if (v_isShared_534_ == 0)
{
lean_ctor_set(v___x_533_, 4, v_r_501_);
lean_ctor_set(v___x_533_, 3, v_r_527_);
lean_ctor_set(v___x_533_, 2, v_v_499_);
lean_ctor_set(v___x_533_, 1, v_k_498_);
lean_ctor_set(v___x_533_, 0, v___x_541_);
v___x_543_ = v___x_533_;
goto v_reusejp_542_;
}
else
{
lean_object* v_reuseFailAlloc_547_; 
v_reuseFailAlloc_547_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_547_, 0, v___x_541_);
lean_ctor_set(v_reuseFailAlloc_547_, 1, v_k_498_);
lean_ctor_set(v_reuseFailAlloc_547_, 2, v_v_499_);
lean_ctor_set(v_reuseFailAlloc_547_, 3, v_r_527_);
lean_ctor_set(v_reuseFailAlloc_547_, 4, v_r_501_);
v___x_543_ = v_reuseFailAlloc_547_;
goto v_reusejp_542_;
}
v_reusejp_542_:
{
lean_object* v___x_545_; 
if (v_isShared_522_ == 0)
{
lean_ctor_set(v___x_521_, 4, v___x_543_);
lean_ctor_set(v___x_521_, 3, v___y_539_);
lean_ctor_set(v___x_521_, 2, v_v_525_);
lean_ctor_set(v___x_521_, 1, v_k_524_);
lean_ctor_set(v___x_521_, 0, v___x_536_);
v___x_545_ = v___x_521_;
goto v_reusejp_544_;
}
else
{
lean_object* v_reuseFailAlloc_546_; 
v_reuseFailAlloc_546_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_546_, 0, v___x_536_);
lean_ctor_set(v_reuseFailAlloc_546_, 1, v_k_524_);
lean_ctor_set(v_reuseFailAlloc_546_, 2, v_v_525_);
lean_ctor_set(v_reuseFailAlloc_546_, 3, v___y_539_);
lean_ctor_set(v_reuseFailAlloc_546_, 4, v___x_543_);
v___x_545_ = v_reuseFailAlloc_546_;
goto v_reusejp_544_;
}
v_reusejp_544_:
{
return v___x_545_;
}
}
}
v___jp_548_:
{
lean_object* v___x_550_; lean_object* v___x_552_; 
v___x_550_ = lean_nat_add(v___x_535_, v___y_549_);
lean_dec(v___y_549_);
lean_dec(v___x_535_);
if (v_isShared_506_ == 0)
{
lean_ctor_set(v___x_505_, 4, v_l_526_);
lean_ctor_set(v___x_505_, 3, v_tree_508_);
lean_ctor_set(v___x_505_, 2, v_v_510_);
lean_ctor_set(v___x_505_, 1, v_k_509_);
lean_ctor_set(v___x_505_, 0, v___x_550_);
v___x_552_ = v___x_505_;
goto v_reusejp_551_;
}
else
{
lean_object* v_reuseFailAlloc_556_; 
v_reuseFailAlloc_556_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_556_, 0, v___x_550_);
lean_ctor_set(v_reuseFailAlloc_556_, 1, v_k_509_);
lean_ctor_set(v_reuseFailAlloc_556_, 2, v_v_510_);
lean_ctor_set(v_reuseFailAlloc_556_, 3, v_tree_508_);
lean_ctor_set(v_reuseFailAlloc_556_, 4, v_l_526_);
v___x_552_ = v_reuseFailAlloc_556_;
goto v_reusejp_551_;
}
v_reusejp_551_:
{
lean_object* v___x_553_; 
v___x_553_ = lean_nat_add(v___x_502_, v_size_528_);
if (!lean_is_scalar(v_r_527_))
{
lean_object* v_size_554_; 
v_size_554_ = lean_ctor_get(v_r_527_, 0);
lean_inc(v_size_554_);
v___y_538_ = v___x_553_;
v___y_539_ = v___x_552_;
v___y_540_ = v_size_554_;
goto v___jp_537_;
}
else
{
lean_object* v___x_555_; 
v___x_555_ = lean_unsigned_to_nat(0u);
v___y_538_ = v___x_553_;
v___y_539_ = v___x_552_;
v___y_540_ = v___x_555_;
goto v___jp_537_;
}
}
}
}
}
else
{
lean_object* v___x_565_; lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_569_; 
v___x_565_ = lean_nat_add(v___x_502_, v_size_511_);
v___x_566_ = lean_nat_add(v___x_565_, v_size_497_);
lean_dec(v_size_497_);
v___x_567_ = lean_nat_add(v___x_565_, v_size_523_);
lean_dec(v___x_565_);
if (v_isShared_522_ == 0)
{
lean_ctor_set(v___x_521_, 4, v_l_500_);
lean_ctor_set(v___x_521_, 3, v_tree_508_);
lean_ctor_set(v___x_521_, 2, v_v_510_);
lean_ctor_set(v___x_521_, 1, v_k_509_);
lean_ctor_set(v___x_521_, 0, v___x_567_);
v___x_569_ = v___x_521_;
goto v_reusejp_568_;
}
else
{
lean_object* v_reuseFailAlloc_573_; 
v_reuseFailAlloc_573_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_573_, 0, v___x_567_);
lean_ctor_set(v_reuseFailAlloc_573_, 1, v_k_509_);
lean_ctor_set(v_reuseFailAlloc_573_, 2, v_v_510_);
lean_ctor_set(v_reuseFailAlloc_573_, 3, v_tree_508_);
lean_ctor_set(v_reuseFailAlloc_573_, 4, v_l_500_);
v___x_569_ = v_reuseFailAlloc_573_;
goto v_reusejp_568_;
}
v_reusejp_568_:
{
lean_object* v___x_571_; 
if (v_isShared_506_ == 0)
{
lean_ctor_set(v___x_505_, 4, v_r_501_);
lean_ctor_set(v___x_505_, 3, v___x_569_);
lean_ctor_set(v___x_505_, 2, v_v_499_);
lean_ctor_set(v___x_505_, 1, v_k_498_);
lean_ctor_set(v___x_505_, 0, v___x_566_);
v___x_571_ = v___x_505_;
goto v_reusejp_570_;
}
else
{
lean_object* v_reuseFailAlloc_572_; 
v_reuseFailAlloc_572_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_572_, 0, v___x_566_);
lean_ctor_set(v_reuseFailAlloc_572_, 1, v_k_498_);
lean_ctor_set(v_reuseFailAlloc_572_, 2, v_v_499_);
lean_ctor_set(v_reuseFailAlloc_572_, 3, v___x_569_);
lean_ctor_set(v_reuseFailAlloc_572_, 4, v_r_501_);
v___x_571_ = v_reuseFailAlloc_572_;
goto v_reusejp_570_;
}
v_reusejp_570_:
{
return v___x_571_;
}
}
}
}
}
}
else
{
lean_object* v___x_581_; uint8_t v_isShared_582_; uint8_t v_isSharedCheck_633_; 
lean_inc(v_r_501_);
lean_inc(v_v_499_);
lean_inc(v_k_498_);
lean_inc(v_size_497_);
v_isSharedCheck_633_ = !lean_is_exclusive(v_r_322_);
if (v_isSharedCheck_633_ == 0)
{
lean_object* v_unused_634_; lean_object* v_unused_635_; lean_object* v_unused_636_; lean_object* v_unused_637_; lean_object* v_unused_638_; 
v_unused_634_ = lean_ctor_get(v_r_322_, 4);
lean_dec(v_unused_634_);
v_unused_635_ = lean_ctor_get(v_r_322_, 3);
lean_dec(v_unused_635_);
v_unused_636_ = lean_ctor_get(v_r_322_, 2);
lean_dec(v_unused_636_);
v_unused_637_ = lean_ctor_get(v_r_322_, 1);
lean_dec(v_unused_637_);
v_unused_638_ = lean_ctor_get(v_r_322_, 0);
lean_dec(v_unused_638_);
v___x_581_ = v_r_322_;
v_isShared_582_ = v_isSharedCheck_633_;
goto v_resetjp_580_;
}
else
{
lean_dec(v_r_322_);
v___x_581_ = lean_box(0);
v_isShared_582_ = v_isSharedCheck_633_;
goto v_resetjp_580_;
}
v_resetjp_580_:
{
if (!lean_is_scalar(v_l_500_))
{
if (!lean_is_scalar(v_r_501_))
{
lean_object* v_k_583_; lean_object* v_v_584_; lean_object* v_size_585_; lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_589_; 
lean_inc(v_tree_508_);
v_k_583_ = lean_ctor_get(v___x_507_, 0);
lean_inc(v_k_583_);
v_v_584_ = lean_ctor_get(v___x_507_, 1);
lean_inc(v_v_584_);
lean_dec_ref(v___x_507_);
v_size_585_ = lean_ctor_get(v_l_500_, 0);
v___x_586_ = lean_nat_add(v___x_502_, v_size_497_);
lean_dec(v_size_497_);
v___x_587_ = lean_nat_add(v___x_502_, v_size_585_);
if (v_isShared_582_ == 0)
{
lean_ctor_set(v___x_581_, 4, v_l_500_);
lean_ctor_set(v___x_581_, 3, v_tree_508_);
lean_ctor_set(v___x_581_, 2, v_v_584_);
lean_ctor_set(v___x_581_, 1, v_k_583_);
lean_ctor_set(v___x_581_, 0, v___x_587_);
v___x_589_ = v___x_581_;
goto v_reusejp_588_;
}
else
{
lean_object* v_reuseFailAlloc_593_; 
v_reuseFailAlloc_593_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_593_, 0, v___x_587_);
lean_ctor_set(v_reuseFailAlloc_593_, 1, v_k_583_);
lean_ctor_set(v_reuseFailAlloc_593_, 2, v_v_584_);
lean_ctor_set(v_reuseFailAlloc_593_, 3, v_tree_508_);
lean_ctor_set(v_reuseFailAlloc_593_, 4, v_l_500_);
v___x_589_ = v_reuseFailAlloc_593_;
goto v_reusejp_588_;
}
v_reusejp_588_:
{
lean_object* v___x_591_; 
if (v_isShared_506_ == 0)
{
lean_ctor_set(v___x_505_, 4, v_r_501_);
lean_ctor_set(v___x_505_, 3, v___x_589_);
lean_ctor_set(v___x_505_, 2, v_v_499_);
lean_ctor_set(v___x_505_, 1, v_k_498_);
lean_ctor_set(v___x_505_, 0, v___x_586_);
v___x_591_ = v___x_505_;
goto v_reusejp_590_;
}
else
{
lean_object* v_reuseFailAlloc_592_; 
v_reuseFailAlloc_592_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_592_, 0, v___x_586_);
lean_ctor_set(v_reuseFailAlloc_592_, 1, v_k_498_);
lean_ctor_set(v_reuseFailAlloc_592_, 2, v_v_499_);
lean_ctor_set(v_reuseFailAlloc_592_, 3, v___x_589_);
lean_ctor_set(v_reuseFailAlloc_592_, 4, v_r_501_);
v___x_591_ = v_reuseFailAlloc_592_;
goto v_reusejp_590_;
}
v_reusejp_590_:
{
return v___x_591_;
}
}
}
else
{
lean_object* v_k_594_; lean_object* v_v_595_; lean_object* v_k_596_; lean_object* v_v_597_; lean_object* v___x_599_; uint8_t v_isShared_600_; uint8_t v_isSharedCheck_611_; 
lean_dec(v_size_497_);
v_k_594_ = lean_ctor_get(v___x_507_, 0);
lean_inc(v_k_594_);
v_v_595_ = lean_ctor_get(v___x_507_, 1);
lean_inc(v_v_595_);
lean_dec_ref(v___x_507_);
v_k_596_ = lean_ctor_get(v_l_500_, 1);
v_v_597_ = lean_ctor_get(v_l_500_, 2);
v_isSharedCheck_611_ = !lean_is_exclusive(v_l_500_);
if (v_isSharedCheck_611_ == 0)
{
lean_object* v_unused_612_; lean_object* v_unused_613_; lean_object* v_unused_614_; 
v_unused_612_ = lean_ctor_get(v_l_500_, 4);
lean_dec(v_unused_612_);
v_unused_613_ = lean_ctor_get(v_l_500_, 3);
lean_dec(v_unused_613_);
v_unused_614_ = lean_ctor_get(v_l_500_, 0);
lean_dec(v_unused_614_);
v___x_599_ = v_l_500_;
v_isShared_600_ = v_isSharedCheck_611_;
goto v_resetjp_598_;
}
else
{
lean_inc(v_v_597_);
lean_inc(v_k_596_);
lean_dec(v_l_500_);
v___x_599_ = lean_box(0);
v_isShared_600_ = v_isSharedCheck_611_;
goto v_resetjp_598_;
}
v_resetjp_598_:
{
lean_object* v___x_601_; lean_object* v___x_603_; 
v___x_601_ = lean_unsigned_to_nat(3u);
if (v_isShared_600_ == 0)
{
lean_ctor_set(v___x_599_, 4, v_r_501_);
lean_ctor_set(v___x_599_, 3, v_r_501_);
lean_ctor_set(v___x_599_, 2, v_v_595_);
lean_ctor_set(v___x_599_, 1, v_k_594_);
lean_ctor_set(v___x_599_, 0, v___x_502_);
v___x_603_ = v___x_599_;
goto v_reusejp_602_;
}
else
{
lean_object* v_reuseFailAlloc_610_; 
v_reuseFailAlloc_610_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_610_, 0, v___x_502_);
lean_ctor_set(v_reuseFailAlloc_610_, 1, v_k_594_);
lean_ctor_set(v_reuseFailAlloc_610_, 2, v_v_595_);
lean_ctor_set(v_reuseFailAlloc_610_, 3, v_r_501_);
lean_ctor_set(v_reuseFailAlloc_610_, 4, v_r_501_);
v___x_603_ = v_reuseFailAlloc_610_;
goto v_reusejp_602_;
}
v_reusejp_602_:
{
lean_object* v___x_605_; 
if (v_isShared_582_ == 0)
{
lean_ctor_set(v___x_581_, 3, v_r_501_);
lean_ctor_set(v___x_581_, 0, v___x_502_);
v___x_605_ = v___x_581_;
goto v_reusejp_604_;
}
else
{
lean_object* v_reuseFailAlloc_609_; 
v_reuseFailAlloc_609_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_609_, 0, v___x_502_);
lean_ctor_set(v_reuseFailAlloc_609_, 1, v_k_498_);
lean_ctor_set(v_reuseFailAlloc_609_, 2, v_v_499_);
lean_ctor_set(v_reuseFailAlloc_609_, 3, v_r_501_);
lean_ctor_set(v_reuseFailAlloc_609_, 4, v_r_501_);
v___x_605_ = v_reuseFailAlloc_609_;
goto v_reusejp_604_;
}
v_reusejp_604_:
{
lean_object* v___x_607_; 
if (v_isShared_506_ == 0)
{
lean_ctor_set(v___x_505_, 4, v___x_605_);
lean_ctor_set(v___x_505_, 3, v___x_603_);
lean_ctor_set(v___x_505_, 2, v_v_597_);
lean_ctor_set(v___x_505_, 1, v_k_596_);
lean_ctor_set(v___x_505_, 0, v___x_601_);
v___x_607_ = v___x_505_;
goto v_reusejp_606_;
}
else
{
lean_object* v_reuseFailAlloc_608_; 
v_reuseFailAlloc_608_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_608_, 0, v___x_601_);
lean_ctor_set(v_reuseFailAlloc_608_, 1, v_k_596_);
lean_ctor_set(v_reuseFailAlloc_608_, 2, v_v_597_);
lean_ctor_set(v_reuseFailAlloc_608_, 3, v___x_603_);
lean_ctor_set(v_reuseFailAlloc_608_, 4, v___x_605_);
v___x_607_ = v_reuseFailAlloc_608_;
goto v_reusejp_606_;
}
v_reusejp_606_:
{
return v___x_607_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_501_))
{
lean_object* v_k_615_; lean_object* v_v_616_; lean_object* v___x_617_; lean_object* v___x_619_; 
lean_dec(v_size_497_);
v_k_615_ = lean_ctor_get(v___x_507_, 0);
lean_inc(v_k_615_);
v_v_616_ = lean_ctor_get(v___x_507_, 1);
lean_inc(v_v_616_);
lean_dec_ref(v___x_507_);
v___x_617_ = lean_unsigned_to_nat(3u);
if (v_isShared_582_ == 0)
{
lean_ctor_set(v___x_581_, 4, v_l_500_);
lean_ctor_set(v___x_581_, 2, v_v_616_);
lean_ctor_set(v___x_581_, 1, v_k_615_);
lean_ctor_set(v___x_581_, 0, v___x_502_);
v___x_619_ = v___x_581_;
goto v_reusejp_618_;
}
else
{
lean_object* v_reuseFailAlloc_623_; 
v_reuseFailAlloc_623_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_623_, 0, v___x_502_);
lean_ctor_set(v_reuseFailAlloc_623_, 1, v_k_615_);
lean_ctor_set(v_reuseFailAlloc_623_, 2, v_v_616_);
lean_ctor_set(v_reuseFailAlloc_623_, 3, v_l_500_);
lean_ctor_set(v_reuseFailAlloc_623_, 4, v_l_500_);
v___x_619_ = v_reuseFailAlloc_623_;
goto v_reusejp_618_;
}
v_reusejp_618_:
{
lean_object* v___x_621_; 
if (v_isShared_506_ == 0)
{
lean_ctor_set(v___x_505_, 4, v_r_501_);
lean_ctor_set(v___x_505_, 3, v___x_619_);
lean_ctor_set(v___x_505_, 2, v_v_499_);
lean_ctor_set(v___x_505_, 1, v_k_498_);
lean_ctor_set(v___x_505_, 0, v___x_617_);
v___x_621_ = v___x_505_;
goto v_reusejp_620_;
}
else
{
lean_object* v_reuseFailAlloc_622_; 
v_reuseFailAlloc_622_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_622_, 0, v___x_617_);
lean_ctor_set(v_reuseFailAlloc_622_, 1, v_k_498_);
lean_ctor_set(v_reuseFailAlloc_622_, 2, v_v_499_);
lean_ctor_set(v_reuseFailAlloc_622_, 3, v___x_619_);
lean_ctor_set(v_reuseFailAlloc_622_, 4, v_r_501_);
v___x_621_ = v_reuseFailAlloc_622_;
goto v_reusejp_620_;
}
v_reusejp_620_:
{
return v___x_621_;
}
}
}
else
{
lean_object* v_k_624_; lean_object* v_v_625_; lean_object* v___x_627_; 
v_k_624_ = lean_ctor_get(v___x_507_, 0);
lean_inc(v_k_624_);
v_v_625_ = lean_ctor_get(v___x_507_, 1);
lean_inc(v_v_625_);
lean_dec_ref(v___x_507_);
if (v_isShared_582_ == 0)
{
lean_ctor_set(v___x_581_, 3, v_r_501_);
v___x_627_ = v___x_581_;
goto v_reusejp_626_;
}
else
{
lean_object* v_reuseFailAlloc_632_; 
v_reuseFailAlloc_632_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_632_, 0, v_size_497_);
lean_ctor_set(v_reuseFailAlloc_632_, 1, v_k_498_);
lean_ctor_set(v_reuseFailAlloc_632_, 2, v_v_499_);
lean_ctor_set(v_reuseFailAlloc_632_, 3, v_r_501_);
lean_ctor_set(v_reuseFailAlloc_632_, 4, v_r_501_);
v___x_627_ = v_reuseFailAlloc_632_;
goto v_reusejp_626_;
}
v_reusejp_626_:
{
lean_object* v___x_628_; lean_object* v___x_630_; 
v___x_628_ = lean_unsigned_to_nat(2u);
if (v_isShared_506_ == 0)
{
lean_ctor_set(v___x_505_, 4, v___x_627_);
lean_ctor_set(v___x_505_, 3, v_r_501_);
lean_ctor_set(v___x_505_, 2, v_v_625_);
lean_ctor_set(v___x_505_, 1, v_k_624_);
lean_ctor_set(v___x_505_, 0, v___x_628_);
v___x_630_ = v___x_505_;
goto v_reusejp_629_;
}
else
{
lean_object* v_reuseFailAlloc_631_; 
v_reuseFailAlloc_631_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_631_, 0, v___x_628_);
lean_ctor_set(v_reuseFailAlloc_631_, 1, v_k_624_);
lean_ctor_set(v_reuseFailAlloc_631_, 2, v_v_625_);
lean_ctor_set(v_reuseFailAlloc_631_, 3, v_r_501_);
lean_ctor_set(v_reuseFailAlloc_631_, 4, v___x_627_);
v___x_630_ = v_reuseFailAlloc_631_;
goto v_reusejp_629_;
}
v_reusejp_629_:
{
return v___x_630_;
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
lean_object* v___x_646_; uint8_t v_isShared_647_; uint8_t v_isSharedCheck_788_; 
lean_inc(v_r_501_);
lean_inc(v_v_499_);
lean_inc(v_k_498_);
v_isSharedCheck_788_ = !lean_is_exclusive(v_r_322_);
if (v_isSharedCheck_788_ == 0)
{
lean_object* v_unused_789_; lean_object* v_unused_790_; lean_object* v_unused_791_; lean_object* v_unused_792_; lean_object* v_unused_793_; 
v_unused_789_ = lean_ctor_get(v_r_322_, 4);
lean_dec(v_unused_789_);
v_unused_790_ = lean_ctor_get(v_r_322_, 3);
lean_dec(v_unused_790_);
v_unused_791_ = lean_ctor_get(v_r_322_, 2);
lean_dec(v_unused_791_);
v_unused_792_ = lean_ctor_get(v_r_322_, 1);
lean_dec(v_unused_792_);
v_unused_793_ = lean_ctor_get(v_r_322_, 0);
lean_dec(v_unused_793_);
v___x_646_ = v_r_322_;
v_isShared_647_ = v_isSharedCheck_788_;
goto v_resetjp_645_;
}
else
{
lean_dec(v_r_322_);
v___x_646_ = lean_box(0);
v_isShared_647_ = v_isSharedCheck_788_;
goto v_resetjp_645_;
}
v_resetjp_645_:
{
lean_object* v___x_648_; lean_object* v_tree_649_; 
v___x_648_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_498_, v_v_499_, v_l_500_, v_r_501_);
v_tree_649_ = lean_ctor_get(v___x_648_, 2);
if (!lean_is_scalar(v_tree_649_))
{
lean_object* v_k_650_; lean_object* v_v_651_; lean_object* v_size_652_; lean_object* v___x_653_; lean_object* v___x_654_; uint8_t v___x_655_; 
lean_inc_ref(v_tree_649_);
v_k_650_ = lean_ctor_get(v___x_648_, 0);
lean_inc(v_k_650_);
v_v_651_ = lean_ctor_get(v___x_648_, 1);
lean_inc(v_v_651_);
lean_dec_ref(v___x_648_);
v_size_652_ = lean_ctor_get(v_tree_649_, 0);
v___x_653_ = lean_unsigned_to_nat(3u);
v___x_654_ = lean_nat_mul(v___x_653_, v_size_652_);
v___x_655_ = lean_nat_dec_lt(v___x_654_, v_size_492_);
lean_dec(v___x_654_);
if (v___x_655_ == 0)
{
lean_object* v___x_656_; lean_object* v___x_657_; lean_object* v___x_659_; 
lean_dec(v_r_496_);
v___x_656_ = lean_nat_add(v___x_502_, v_size_492_);
v___x_657_ = lean_nat_add(v___x_656_, v_size_652_);
lean_dec(v___x_656_);
if (v_isShared_647_ == 0)
{
lean_ctor_set(v___x_646_, 4, v_tree_649_);
lean_ctor_set(v___x_646_, 3, v_l_321_);
lean_ctor_set(v___x_646_, 2, v_v_651_);
lean_ctor_set(v___x_646_, 1, v_k_650_);
lean_ctor_set(v___x_646_, 0, v___x_657_);
v___x_659_ = v___x_646_;
goto v_reusejp_658_;
}
else
{
lean_object* v_reuseFailAlloc_660_; 
v_reuseFailAlloc_660_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_660_, 0, v___x_657_);
lean_ctor_set(v_reuseFailAlloc_660_, 1, v_k_650_);
lean_ctor_set(v_reuseFailAlloc_660_, 2, v_v_651_);
lean_ctor_set(v_reuseFailAlloc_660_, 3, v_l_321_);
lean_ctor_set(v_reuseFailAlloc_660_, 4, v_tree_649_);
v___x_659_ = v_reuseFailAlloc_660_;
goto v_reusejp_658_;
}
v_reusejp_658_:
{
return v___x_659_;
}
}
else
{
lean_object* v___x_662_; uint8_t v_isShared_663_; uint8_t v_isSharedCheck_717_; 
lean_inc(v_l_495_);
lean_inc(v_v_494_);
lean_inc(v_k_493_);
lean_inc(v_size_492_);
v_isSharedCheck_717_ = !lean_is_exclusive(v_l_321_);
if (v_isSharedCheck_717_ == 0)
{
lean_object* v_unused_718_; lean_object* v_unused_719_; lean_object* v_unused_720_; lean_object* v_unused_721_; lean_object* v_unused_722_; 
v_unused_718_ = lean_ctor_get(v_l_321_, 4);
lean_dec(v_unused_718_);
v_unused_719_ = lean_ctor_get(v_l_321_, 3);
lean_dec(v_unused_719_);
v_unused_720_ = lean_ctor_get(v_l_321_, 2);
lean_dec(v_unused_720_);
v_unused_721_ = lean_ctor_get(v_l_321_, 1);
lean_dec(v_unused_721_);
v_unused_722_ = lean_ctor_get(v_l_321_, 0);
lean_dec(v_unused_722_);
v___x_662_ = v_l_321_;
v_isShared_663_ = v_isSharedCheck_717_;
goto v_resetjp_661_;
}
else
{
lean_dec(v_l_321_);
v___x_662_ = lean_box(0);
v_isShared_663_ = v_isSharedCheck_717_;
goto v_resetjp_661_;
}
v_resetjp_661_:
{
lean_object* v_size_664_; lean_object* v_size_665_; lean_object* v_k_666_; lean_object* v_v_667_; lean_object* v_l_668_; lean_object* v_r_669_; lean_object* v___x_670_; lean_object* v___x_671_; uint8_t v___x_672_; 
v_size_664_ = lean_ctor_get(v_l_495_, 0);
v_size_665_ = lean_ctor_get(v_r_496_, 0);
v_k_666_ = lean_ctor_get(v_r_496_, 1);
v_v_667_ = lean_ctor_get(v_r_496_, 2);
v_l_668_ = lean_ctor_get(v_r_496_, 3);
v_r_669_ = lean_ctor_get(v_r_496_, 4);
v___x_670_ = lean_unsigned_to_nat(2u);
v___x_671_ = lean_nat_mul(v___x_670_, v_size_664_);
v___x_672_ = lean_nat_dec_lt(v_size_665_, v___x_671_);
lean_dec(v___x_671_);
if (v___x_672_ == 0)
{
lean_object* v___x_674_; uint8_t v_isShared_675_; uint8_t v_isSharedCheck_701_; 
lean_inc(v_r_669_);
lean_inc(v_l_668_);
lean_inc(v_v_667_);
lean_inc(v_k_666_);
v_isSharedCheck_701_ = !lean_is_exclusive(v_r_496_);
if (v_isSharedCheck_701_ == 0)
{
lean_object* v_unused_702_; lean_object* v_unused_703_; lean_object* v_unused_704_; lean_object* v_unused_705_; lean_object* v_unused_706_; 
v_unused_702_ = lean_ctor_get(v_r_496_, 4);
lean_dec(v_unused_702_);
v_unused_703_ = lean_ctor_get(v_r_496_, 3);
lean_dec(v_unused_703_);
v_unused_704_ = lean_ctor_get(v_r_496_, 2);
lean_dec(v_unused_704_);
v_unused_705_ = lean_ctor_get(v_r_496_, 1);
lean_dec(v_unused_705_);
v_unused_706_ = lean_ctor_get(v_r_496_, 0);
lean_dec(v_unused_706_);
v___x_674_ = v_r_496_;
v_isShared_675_ = v_isSharedCheck_701_;
goto v_resetjp_673_;
}
else
{
lean_dec(v_r_496_);
v___x_674_ = lean_box(0);
v_isShared_675_ = v_isSharedCheck_701_;
goto v_resetjp_673_;
}
v_resetjp_673_:
{
lean_object* v___x_676_; lean_object* v___x_677_; lean_object* v___y_679_; lean_object* v___y_680_; lean_object* v___y_681_; lean_object* v___x_689_; lean_object* v___y_691_; 
v___x_676_ = lean_nat_add(v___x_502_, v_size_492_);
lean_dec(v_size_492_);
v___x_677_ = lean_nat_add(v___x_676_, v_size_652_);
lean_dec(v___x_676_);
v___x_689_ = lean_nat_add(v___x_502_, v_size_664_);
if (!lean_is_scalar(v_l_668_))
{
lean_object* v_size_699_; 
v_size_699_ = lean_ctor_get(v_l_668_, 0);
lean_inc(v_size_699_);
v___y_691_ = v_size_699_;
goto v___jp_690_;
}
else
{
lean_object* v___x_700_; 
v___x_700_ = lean_unsigned_to_nat(0u);
v___y_691_ = v___x_700_;
goto v___jp_690_;
}
v___jp_678_:
{
lean_object* v___x_682_; lean_object* v___x_684_; 
v___x_682_ = lean_nat_add(v___y_679_, v___y_681_);
lean_dec(v___y_681_);
lean_dec(v___y_679_);
if (v_isShared_675_ == 0)
{
lean_ctor_set(v___x_674_, 4, v_tree_649_);
lean_ctor_set(v___x_674_, 3, v_r_669_);
lean_ctor_set(v___x_674_, 2, v_v_651_);
lean_ctor_set(v___x_674_, 1, v_k_650_);
lean_ctor_set(v___x_674_, 0, v___x_682_);
v___x_684_ = v___x_674_;
goto v_reusejp_683_;
}
else
{
lean_object* v_reuseFailAlloc_688_; 
v_reuseFailAlloc_688_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_688_, 0, v___x_682_);
lean_ctor_set(v_reuseFailAlloc_688_, 1, v_k_650_);
lean_ctor_set(v_reuseFailAlloc_688_, 2, v_v_651_);
lean_ctor_set(v_reuseFailAlloc_688_, 3, v_r_669_);
lean_ctor_set(v_reuseFailAlloc_688_, 4, v_tree_649_);
v___x_684_ = v_reuseFailAlloc_688_;
goto v_reusejp_683_;
}
v_reusejp_683_:
{
lean_object* v___x_686_; 
if (v_isShared_647_ == 0)
{
lean_ctor_set(v___x_646_, 4, v___x_684_);
lean_ctor_set(v___x_646_, 3, v___y_680_);
lean_ctor_set(v___x_646_, 2, v_v_667_);
lean_ctor_set(v___x_646_, 1, v_k_666_);
lean_ctor_set(v___x_646_, 0, v___x_677_);
v___x_686_ = v___x_646_;
goto v_reusejp_685_;
}
else
{
lean_object* v_reuseFailAlloc_687_; 
v_reuseFailAlloc_687_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_687_, 0, v___x_677_);
lean_ctor_set(v_reuseFailAlloc_687_, 1, v_k_666_);
lean_ctor_set(v_reuseFailAlloc_687_, 2, v_v_667_);
lean_ctor_set(v_reuseFailAlloc_687_, 3, v___y_680_);
lean_ctor_set(v_reuseFailAlloc_687_, 4, v___x_684_);
v___x_686_ = v_reuseFailAlloc_687_;
goto v_reusejp_685_;
}
v_reusejp_685_:
{
return v___x_686_;
}
}
}
v___jp_690_:
{
lean_object* v___x_692_; lean_object* v___x_694_; 
v___x_692_ = lean_nat_add(v___x_689_, v___y_691_);
lean_dec(v___y_691_);
lean_dec(v___x_689_);
if (v_isShared_663_ == 0)
{
lean_ctor_set(v___x_662_, 4, v_l_668_);
lean_ctor_set(v___x_662_, 0, v___x_692_);
v___x_694_ = v___x_662_;
goto v_reusejp_693_;
}
else
{
lean_object* v_reuseFailAlloc_698_; 
v_reuseFailAlloc_698_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_698_, 0, v___x_692_);
lean_ctor_set(v_reuseFailAlloc_698_, 1, v_k_493_);
lean_ctor_set(v_reuseFailAlloc_698_, 2, v_v_494_);
lean_ctor_set(v_reuseFailAlloc_698_, 3, v_l_495_);
lean_ctor_set(v_reuseFailAlloc_698_, 4, v_l_668_);
v___x_694_ = v_reuseFailAlloc_698_;
goto v_reusejp_693_;
}
v_reusejp_693_:
{
lean_object* v___x_695_; 
v___x_695_ = lean_nat_add(v___x_502_, v_size_652_);
if (!lean_is_scalar(v_r_669_))
{
lean_object* v_size_696_; 
v_size_696_ = lean_ctor_get(v_r_669_, 0);
lean_inc(v_size_696_);
v___y_679_ = v___x_695_;
v___y_680_ = v___x_694_;
v___y_681_ = v_size_696_;
goto v___jp_678_;
}
else
{
lean_object* v___x_697_; 
v___x_697_ = lean_unsigned_to_nat(0u);
v___y_679_ = v___x_695_;
v___y_680_ = v___x_694_;
v___y_681_ = v___x_697_;
goto v___jp_678_;
}
}
}
}
}
else
{
lean_object* v___x_707_; lean_object* v___x_708_; lean_object* v___x_709_; lean_object* v___x_710_; lean_object* v___x_712_; 
v___x_707_ = lean_nat_add(v___x_502_, v_size_492_);
lean_dec(v_size_492_);
v___x_708_ = lean_nat_add(v___x_707_, v_size_652_);
lean_dec(v___x_707_);
v___x_709_ = lean_nat_add(v___x_502_, v_size_652_);
v___x_710_ = lean_nat_add(v___x_709_, v_size_665_);
lean_dec(v___x_709_);
if (v_isShared_647_ == 0)
{
lean_ctor_set(v___x_646_, 4, v_tree_649_);
lean_ctor_set(v___x_646_, 3, v_r_496_);
lean_ctor_set(v___x_646_, 2, v_v_651_);
lean_ctor_set(v___x_646_, 1, v_k_650_);
lean_ctor_set(v___x_646_, 0, v___x_710_);
v___x_712_ = v___x_646_;
goto v_reusejp_711_;
}
else
{
lean_object* v_reuseFailAlloc_716_; 
v_reuseFailAlloc_716_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_716_, 0, v___x_710_);
lean_ctor_set(v_reuseFailAlloc_716_, 1, v_k_650_);
lean_ctor_set(v_reuseFailAlloc_716_, 2, v_v_651_);
lean_ctor_set(v_reuseFailAlloc_716_, 3, v_r_496_);
lean_ctor_set(v_reuseFailAlloc_716_, 4, v_tree_649_);
v___x_712_ = v_reuseFailAlloc_716_;
goto v_reusejp_711_;
}
v_reusejp_711_:
{
lean_object* v___x_714_; 
if (v_isShared_663_ == 0)
{
lean_ctor_set(v___x_662_, 4, v___x_712_);
lean_ctor_set(v___x_662_, 0, v___x_708_);
v___x_714_ = v___x_662_;
goto v_reusejp_713_;
}
else
{
lean_object* v_reuseFailAlloc_715_; 
v_reuseFailAlloc_715_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_715_, 0, v___x_708_);
lean_ctor_set(v_reuseFailAlloc_715_, 1, v_k_493_);
lean_ctor_set(v_reuseFailAlloc_715_, 2, v_v_494_);
lean_ctor_set(v_reuseFailAlloc_715_, 3, v_l_495_);
lean_ctor_set(v_reuseFailAlloc_715_, 4, v___x_712_);
v___x_714_ = v_reuseFailAlloc_715_;
goto v_reusejp_713_;
}
v_reusejp_713_:
{
return v___x_714_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_l_495_))
{
lean_object* v___x_724_; uint8_t v_isShared_725_; uint8_t v_isSharedCheck_746_; 
lean_inc_ref(v_l_495_);
lean_inc(v_v_494_);
lean_inc(v_k_493_);
lean_inc(v_size_492_);
v_isSharedCheck_746_ = !lean_is_exclusive(v_l_321_);
if (v_isSharedCheck_746_ == 0)
{
lean_object* v_unused_747_; lean_object* v_unused_748_; lean_object* v_unused_749_; lean_object* v_unused_750_; lean_object* v_unused_751_; 
v_unused_747_ = lean_ctor_get(v_l_321_, 4);
lean_dec(v_unused_747_);
v_unused_748_ = lean_ctor_get(v_l_321_, 3);
lean_dec(v_unused_748_);
v_unused_749_ = lean_ctor_get(v_l_321_, 2);
lean_dec(v_unused_749_);
v_unused_750_ = lean_ctor_get(v_l_321_, 1);
lean_dec(v_unused_750_);
v_unused_751_ = lean_ctor_get(v_l_321_, 0);
lean_dec(v_unused_751_);
v___x_724_ = v_l_321_;
v_isShared_725_ = v_isSharedCheck_746_;
goto v_resetjp_723_;
}
else
{
lean_dec(v_l_321_);
v___x_724_ = lean_box(0);
v_isShared_725_ = v_isSharedCheck_746_;
goto v_resetjp_723_;
}
v_resetjp_723_:
{
if (!lean_is_scalar(v_r_496_))
{
lean_object* v_k_726_; lean_object* v_v_727_; lean_object* v_size_728_; lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___x_732_; 
lean_inc(v_tree_649_);
v_k_726_ = lean_ctor_get(v___x_648_, 0);
lean_inc(v_k_726_);
v_v_727_ = lean_ctor_get(v___x_648_, 1);
lean_inc(v_v_727_);
lean_dec_ref(v___x_648_);
v_size_728_ = lean_ctor_get(v_r_496_, 0);
v___x_729_ = lean_nat_add(v___x_502_, v_size_492_);
lean_dec(v_size_492_);
v___x_730_ = lean_nat_add(v___x_502_, v_size_728_);
if (v_isShared_647_ == 0)
{
lean_ctor_set(v___x_646_, 4, v_tree_649_);
lean_ctor_set(v___x_646_, 3, v_r_496_);
lean_ctor_set(v___x_646_, 2, v_v_727_);
lean_ctor_set(v___x_646_, 1, v_k_726_);
lean_ctor_set(v___x_646_, 0, v___x_730_);
v___x_732_ = v___x_646_;
goto v_reusejp_731_;
}
else
{
lean_object* v_reuseFailAlloc_736_; 
v_reuseFailAlloc_736_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_736_, 0, v___x_730_);
lean_ctor_set(v_reuseFailAlloc_736_, 1, v_k_726_);
lean_ctor_set(v_reuseFailAlloc_736_, 2, v_v_727_);
lean_ctor_set(v_reuseFailAlloc_736_, 3, v_r_496_);
lean_ctor_set(v_reuseFailAlloc_736_, 4, v_tree_649_);
v___x_732_ = v_reuseFailAlloc_736_;
goto v_reusejp_731_;
}
v_reusejp_731_:
{
lean_object* v___x_734_; 
if (v_isShared_725_ == 0)
{
lean_ctor_set(v___x_724_, 4, v___x_732_);
lean_ctor_set(v___x_724_, 0, v___x_729_);
v___x_734_ = v___x_724_;
goto v_reusejp_733_;
}
else
{
lean_object* v_reuseFailAlloc_735_; 
v_reuseFailAlloc_735_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_735_, 0, v___x_729_);
lean_ctor_set(v_reuseFailAlloc_735_, 1, v_k_493_);
lean_ctor_set(v_reuseFailAlloc_735_, 2, v_v_494_);
lean_ctor_set(v_reuseFailAlloc_735_, 3, v_l_495_);
lean_ctor_set(v_reuseFailAlloc_735_, 4, v___x_732_);
v___x_734_ = v_reuseFailAlloc_735_;
goto v_reusejp_733_;
}
v_reusejp_733_:
{
return v___x_734_;
}
}
}
else
{
lean_object* v_k_737_; lean_object* v_v_738_; lean_object* v___x_739_; lean_object* v___x_741_; 
lean_dec(v_size_492_);
v_k_737_ = lean_ctor_get(v___x_648_, 0);
lean_inc(v_k_737_);
v_v_738_ = lean_ctor_get(v___x_648_, 1);
lean_inc(v_v_738_);
lean_dec_ref(v___x_648_);
v___x_739_ = lean_unsigned_to_nat(3u);
if (v_isShared_647_ == 0)
{
lean_ctor_set(v___x_646_, 4, v_r_496_);
lean_ctor_set(v___x_646_, 3, v_r_496_);
lean_ctor_set(v___x_646_, 2, v_v_738_);
lean_ctor_set(v___x_646_, 1, v_k_737_);
lean_ctor_set(v___x_646_, 0, v___x_502_);
v___x_741_ = v___x_646_;
goto v_reusejp_740_;
}
else
{
lean_object* v_reuseFailAlloc_745_; 
v_reuseFailAlloc_745_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_745_, 0, v___x_502_);
lean_ctor_set(v_reuseFailAlloc_745_, 1, v_k_737_);
lean_ctor_set(v_reuseFailAlloc_745_, 2, v_v_738_);
lean_ctor_set(v_reuseFailAlloc_745_, 3, v_r_496_);
lean_ctor_set(v_reuseFailAlloc_745_, 4, v_r_496_);
v___x_741_ = v_reuseFailAlloc_745_;
goto v_reusejp_740_;
}
v_reusejp_740_:
{
lean_object* v___x_743_; 
if (v_isShared_725_ == 0)
{
lean_ctor_set(v___x_724_, 4, v___x_741_);
lean_ctor_set(v___x_724_, 0, v___x_739_);
v___x_743_ = v___x_724_;
goto v_reusejp_742_;
}
else
{
lean_object* v_reuseFailAlloc_744_; 
v_reuseFailAlloc_744_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_744_, 0, v___x_739_);
lean_ctor_set(v_reuseFailAlloc_744_, 1, v_k_493_);
lean_ctor_set(v_reuseFailAlloc_744_, 2, v_v_494_);
lean_ctor_set(v_reuseFailAlloc_744_, 3, v_l_495_);
lean_ctor_set(v_reuseFailAlloc_744_, 4, v___x_741_);
v___x_743_ = v_reuseFailAlloc_744_;
goto v_reusejp_742_;
}
v_reusejp_742_:
{
return v___x_743_;
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_496_))
{
lean_object* v___x_753_; uint8_t v_isShared_754_; uint8_t v_isSharedCheck_776_; 
lean_inc(v_l_495_);
lean_inc(v_v_494_);
lean_inc(v_k_493_);
v_isSharedCheck_776_ = !lean_is_exclusive(v_l_321_);
if (v_isSharedCheck_776_ == 0)
{
lean_object* v_unused_777_; lean_object* v_unused_778_; lean_object* v_unused_779_; lean_object* v_unused_780_; lean_object* v_unused_781_; 
v_unused_777_ = lean_ctor_get(v_l_321_, 4);
lean_dec(v_unused_777_);
v_unused_778_ = lean_ctor_get(v_l_321_, 3);
lean_dec(v_unused_778_);
v_unused_779_ = lean_ctor_get(v_l_321_, 2);
lean_dec(v_unused_779_);
v_unused_780_ = lean_ctor_get(v_l_321_, 1);
lean_dec(v_unused_780_);
v_unused_781_ = lean_ctor_get(v_l_321_, 0);
lean_dec(v_unused_781_);
v___x_753_ = v_l_321_;
v_isShared_754_ = v_isSharedCheck_776_;
goto v_resetjp_752_;
}
else
{
lean_dec(v_l_321_);
v___x_753_ = lean_box(0);
v_isShared_754_ = v_isSharedCheck_776_;
goto v_resetjp_752_;
}
v_resetjp_752_:
{
lean_object* v_k_755_; lean_object* v_v_756_; lean_object* v_k_757_; lean_object* v_v_758_; lean_object* v___x_760_; uint8_t v_isShared_761_; uint8_t v_isSharedCheck_772_; 
v_k_755_ = lean_ctor_get(v___x_648_, 0);
lean_inc(v_k_755_);
v_v_756_ = lean_ctor_get(v___x_648_, 1);
lean_inc(v_v_756_);
lean_dec_ref(v___x_648_);
v_k_757_ = lean_ctor_get(v_r_496_, 1);
v_v_758_ = lean_ctor_get(v_r_496_, 2);
v_isSharedCheck_772_ = !lean_is_exclusive(v_r_496_);
if (v_isSharedCheck_772_ == 0)
{
lean_object* v_unused_773_; lean_object* v_unused_774_; lean_object* v_unused_775_; 
v_unused_773_ = lean_ctor_get(v_r_496_, 4);
lean_dec(v_unused_773_);
v_unused_774_ = lean_ctor_get(v_r_496_, 3);
lean_dec(v_unused_774_);
v_unused_775_ = lean_ctor_get(v_r_496_, 0);
lean_dec(v_unused_775_);
v___x_760_ = v_r_496_;
v_isShared_761_ = v_isSharedCheck_772_;
goto v_resetjp_759_;
}
else
{
lean_inc(v_v_758_);
lean_inc(v_k_757_);
lean_dec(v_r_496_);
v___x_760_ = lean_box(0);
v_isShared_761_ = v_isSharedCheck_772_;
goto v_resetjp_759_;
}
v_resetjp_759_:
{
lean_object* v___x_762_; lean_object* v___x_764_; 
v___x_762_ = lean_unsigned_to_nat(3u);
if (v_isShared_761_ == 0)
{
lean_ctor_set(v___x_760_, 4, v_l_495_);
lean_ctor_set(v___x_760_, 3, v_l_495_);
lean_ctor_set(v___x_760_, 2, v_v_494_);
lean_ctor_set(v___x_760_, 1, v_k_493_);
lean_ctor_set(v___x_760_, 0, v___x_502_);
v___x_764_ = v___x_760_;
goto v_reusejp_763_;
}
else
{
lean_object* v_reuseFailAlloc_771_; 
v_reuseFailAlloc_771_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_771_, 0, v___x_502_);
lean_ctor_set(v_reuseFailAlloc_771_, 1, v_k_493_);
lean_ctor_set(v_reuseFailAlloc_771_, 2, v_v_494_);
lean_ctor_set(v_reuseFailAlloc_771_, 3, v_l_495_);
lean_ctor_set(v_reuseFailAlloc_771_, 4, v_l_495_);
v___x_764_ = v_reuseFailAlloc_771_;
goto v_reusejp_763_;
}
v_reusejp_763_:
{
lean_object* v___x_766_; 
if (v_isShared_647_ == 0)
{
lean_ctor_set(v___x_646_, 4, v_l_495_);
lean_ctor_set(v___x_646_, 3, v_l_495_);
lean_ctor_set(v___x_646_, 2, v_v_756_);
lean_ctor_set(v___x_646_, 1, v_k_755_);
lean_ctor_set(v___x_646_, 0, v___x_502_);
v___x_766_ = v___x_646_;
goto v_reusejp_765_;
}
else
{
lean_object* v_reuseFailAlloc_770_; 
v_reuseFailAlloc_770_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_770_, 0, v___x_502_);
lean_ctor_set(v_reuseFailAlloc_770_, 1, v_k_755_);
lean_ctor_set(v_reuseFailAlloc_770_, 2, v_v_756_);
lean_ctor_set(v_reuseFailAlloc_770_, 3, v_l_495_);
lean_ctor_set(v_reuseFailAlloc_770_, 4, v_l_495_);
v___x_766_ = v_reuseFailAlloc_770_;
goto v_reusejp_765_;
}
v_reusejp_765_:
{
lean_object* v___x_768_; 
if (v_isShared_754_ == 0)
{
lean_ctor_set(v___x_753_, 4, v___x_766_);
lean_ctor_set(v___x_753_, 3, v___x_764_);
lean_ctor_set(v___x_753_, 2, v_v_758_);
lean_ctor_set(v___x_753_, 1, v_k_757_);
lean_ctor_set(v___x_753_, 0, v___x_762_);
v___x_768_ = v___x_753_;
goto v_reusejp_767_;
}
else
{
lean_object* v_reuseFailAlloc_769_; 
v_reuseFailAlloc_769_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_769_, 0, v___x_762_);
lean_ctor_set(v_reuseFailAlloc_769_, 1, v_k_757_);
lean_ctor_set(v_reuseFailAlloc_769_, 2, v_v_758_);
lean_ctor_set(v_reuseFailAlloc_769_, 3, v___x_764_);
lean_ctor_set(v_reuseFailAlloc_769_, 4, v___x_766_);
v___x_768_ = v_reuseFailAlloc_769_;
goto v_reusejp_767_;
}
v_reusejp_767_:
{
return v___x_768_;
}
}
}
}
}
}
else
{
lean_object* v_k_782_; lean_object* v_v_783_; lean_object* v___x_784_; lean_object* v___x_786_; 
v_k_782_ = lean_ctor_get(v___x_648_, 0);
lean_inc(v_k_782_);
v_v_783_ = lean_ctor_get(v___x_648_, 1);
lean_inc(v_v_783_);
lean_dec_ref(v___x_648_);
v___x_784_ = lean_unsigned_to_nat(2u);
if (v_isShared_647_ == 0)
{
lean_ctor_set(v___x_646_, 4, v_r_496_);
lean_ctor_set(v___x_646_, 3, v_l_321_);
lean_ctor_set(v___x_646_, 2, v_v_783_);
lean_ctor_set(v___x_646_, 1, v_k_782_);
lean_ctor_set(v___x_646_, 0, v___x_784_);
v___x_786_ = v___x_646_;
goto v_reusejp_785_;
}
else
{
lean_object* v_reuseFailAlloc_787_; 
v_reuseFailAlloc_787_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_787_, 0, v___x_784_);
lean_ctor_set(v_reuseFailAlloc_787_, 1, v_k_782_);
lean_ctor_set(v_reuseFailAlloc_787_, 2, v_v_783_);
lean_ctor_set(v_reuseFailAlloc_787_, 3, v_l_321_);
lean_ctor_set(v_reuseFailAlloc_787_, 4, v_r_496_);
v___x_786_ = v_reuseFailAlloc_787_;
goto v_reusejp_785_;
}
v_reusejp_785_:
{
return v___x_786_;
}
}
}
}
}
}
}
else
{
return v_l_321_;
}
}
else
{
return v_r_322_;
}
}
case 2:
{
lean_object* v_impl_794_; lean_object* v___x_795_; 
v_impl_794_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Options_erase_spec__0___redArg(v_k_317_, v_r_322_);
v___x_795_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_794_))
{
if (!lean_is_scalar(v_l_321_))
{
lean_object* v_size_796_; lean_object* v_size_797_; lean_object* v_k_798_; lean_object* v_v_799_; lean_object* v_l_800_; lean_object* v_r_801_; lean_object* v___x_802_; lean_object* v___x_803_; uint8_t v___x_804_; 
v_size_796_ = lean_ctor_get(v_impl_794_, 0);
v_size_797_ = lean_ctor_get(v_l_321_, 0);
v_k_798_ = lean_ctor_get(v_l_321_, 1);
v_v_799_ = lean_ctor_get(v_l_321_, 2);
v_l_800_ = lean_ctor_get(v_l_321_, 3);
v_r_801_ = lean_ctor_get(v_l_321_, 4);
lean_inc(v_r_801_);
v___x_802_ = lean_unsigned_to_nat(3u);
v___x_803_ = lean_nat_mul(v___x_802_, v_size_796_);
v___x_804_ = lean_nat_dec_lt(v___x_803_, v_size_797_);
lean_dec(v___x_803_);
if (v___x_804_ == 0)
{
lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v___x_808_; 
lean_dec(v_r_801_);
v___x_805_ = lean_nat_add(v___x_795_, v_size_797_);
v___x_806_ = lean_nat_add(v___x_805_, v_size_796_);
lean_dec(v___x_805_);
if (v_isShared_325_ == 0)
{
lean_ctor_set(v___x_324_, 4, v_impl_794_);
lean_ctor_set(v___x_324_, 0, v___x_806_);
v___x_808_ = v___x_324_;
goto v_reusejp_807_;
}
else
{
lean_object* v_reuseFailAlloc_809_; 
v_reuseFailAlloc_809_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_809_, 0, v___x_806_);
lean_ctor_set(v_reuseFailAlloc_809_, 1, v_k_319_);
lean_ctor_set(v_reuseFailAlloc_809_, 2, v_v_320_);
lean_ctor_set(v_reuseFailAlloc_809_, 3, v_l_321_);
lean_ctor_set(v_reuseFailAlloc_809_, 4, v_impl_794_);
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
lean_object* v___x_811_; uint8_t v_isShared_812_; uint8_t v_isSharedCheck_866_; 
lean_inc(v_l_800_);
lean_inc(v_v_799_);
lean_inc(v_k_798_);
lean_inc(v_size_797_);
v_isSharedCheck_866_ = !lean_is_exclusive(v_l_321_);
if (v_isSharedCheck_866_ == 0)
{
lean_object* v_unused_867_; lean_object* v_unused_868_; lean_object* v_unused_869_; lean_object* v_unused_870_; lean_object* v_unused_871_; 
v_unused_867_ = lean_ctor_get(v_l_321_, 4);
lean_dec(v_unused_867_);
v_unused_868_ = lean_ctor_get(v_l_321_, 3);
lean_dec(v_unused_868_);
v_unused_869_ = lean_ctor_get(v_l_321_, 2);
lean_dec(v_unused_869_);
v_unused_870_ = lean_ctor_get(v_l_321_, 1);
lean_dec(v_unused_870_);
v_unused_871_ = lean_ctor_get(v_l_321_, 0);
lean_dec(v_unused_871_);
v___x_811_ = v_l_321_;
v_isShared_812_ = v_isSharedCheck_866_;
goto v_resetjp_810_;
}
else
{
lean_dec(v_l_321_);
v___x_811_ = lean_box(0);
v_isShared_812_ = v_isSharedCheck_866_;
goto v_resetjp_810_;
}
v_resetjp_810_:
{
lean_object* v_size_813_; lean_object* v_size_814_; lean_object* v_k_815_; lean_object* v_v_816_; lean_object* v_l_817_; lean_object* v_r_818_; lean_object* v___x_819_; lean_object* v___x_820_; uint8_t v___x_821_; 
v_size_813_ = lean_ctor_get(v_l_800_, 0);
v_size_814_ = lean_ctor_get(v_r_801_, 0);
v_k_815_ = lean_ctor_get(v_r_801_, 1);
v_v_816_ = lean_ctor_get(v_r_801_, 2);
v_l_817_ = lean_ctor_get(v_r_801_, 3);
v_r_818_ = lean_ctor_get(v_r_801_, 4);
v___x_819_ = lean_unsigned_to_nat(2u);
v___x_820_ = lean_nat_mul(v___x_819_, v_size_813_);
v___x_821_ = lean_nat_dec_lt(v_size_814_, v___x_820_);
lean_dec(v___x_820_);
if (v___x_821_ == 0)
{
lean_object* v___x_823_; uint8_t v_isShared_824_; uint8_t v_isSharedCheck_850_; 
lean_inc(v_r_818_);
lean_inc(v_l_817_);
lean_inc(v_v_816_);
lean_inc(v_k_815_);
v_isSharedCheck_850_ = !lean_is_exclusive(v_r_801_);
if (v_isSharedCheck_850_ == 0)
{
lean_object* v_unused_851_; lean_object* v_unused_852_; lean_object* v_unused_853_; lean_object* v_unused_854_; lean_object* v_unused_855_; 
v_unused_851_ = lean_ctor_get(v_r_801_, 4);
lean_dec(v_unused_851_);
v_unused_852_ = lean_ctor_get(v_r_801_, 3);
lean_dec(v_unused_852_);
v_unused_853_ = lean_ctor_get(v_r_801_, 2);
lean_dec(v_unused_853_);
v_unused_854_ = lean_ctor_get(v_r_801_, 1);
lean_dec(v_unused_854_);
v_unused_855_ = lean_ctor_get(v_r_801_, 0);
lean_dec(v_unused_855_);
v___x_823_ = v_r_801_;
v_isShared_824_ = v_isSharedCheck_850_;
goto v_resetjp_822_;
}
else
{
lean_dec(v_r_801_);
v___x_823_ = lean_box(0);
v_isShared_824_ = v_isSharedCheck_850_;
goto v_resetjp_822_;
}
v_resetjp_822_:
{
lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v___y_828_; lean_object* v___y_829_; lean_object* v___y_830_; lean_object* v___x_838_; lean_object* v___y_840_; 
v___x_825_ = lean_nat_add(v___x_795_, v_size_797_);
lean_dec(v_size_797_);
v___x_826_ = lean_nat_add(v___x_825_, v_size_796_);
lean_dec(v___x_825_);
v___x_838_ = lean_nat_add(v___x_795_, v_size_813_);
if (!lean_is_scalar(v_l_817_))
{
lean_object* v_size_848_; 
v_size_848_ = lean_ctor_get(v_l_817_, 0);
lean_inc(v_size_848_);
v___y_840_ = v_size_848_;
goto v___jp_839_;
}
else
{
lean_object* v___x_849_; 
v___x_849_ = lean_unsigned_to_nat(0u);
v___y_840_ = v___x_849_;
goto v___jp_839_;
}
v___jp_827_:
{
lean_object* v___x_831_; lean_object* v___x_833_; 
v___x_831_ = lean_nat_add(v___y_828_, v___y_830_);
lean_dec(v___y_830_);
lean_dec(v___y_828_);
if (v_isShared_824_ == 0)
{
lean_ctor_set(v___x_823_, 4, v_impl_794_);
lean_ctor_set(v___x_823_, 3, v_r_818_);
lean_ctor_set(v___x_823_, 2, v_v_320_);
lean_ctor_set(v___x_823_, 1, v_k_319_);
lean_ctor_set(v___x_823_, 0, v___x_831_);
v___x_833_ = v___x_823_;
goto v_reusejp_832_;
}
else
{
lean_object* v_reuseFailAlloc_837_; 
v_reuseFailAlloc_837_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_837_, 0, v___x_831_);
lean_ctor_set(v_reuseFailAlloc_837_, 1, v_k_319_);
lean_ctor_set(v_reuseFailAlloc_837_, 2, v_v_320_);
lean_ctor_set(v_reuseFailAlloc_837_, 3, v_r_818_);
lean_ctor_set(v_reuseFailAlloc_837_, 4, v_impl_794_);
v___x_833_ = v_reuseFailAlloc_837_;
goto v_reusejp_832_;
}
v_reusejp_832_:
{
lean_object* v___x_835_; 
if (v_isShared_812_ == 0)
{
lean_ctor_set(v___x_811_, 4, v___x_833_);
lean_ctor_set(v___x_811_, 3, v___y_829_);
lean_ctor_set(v___x_811_, 2, v_v_816_);
lean_ctor_set(v___x_811_, 1, v_k_815_);
lean_ctor_set(v___x_811_, 0, v___x_826_);
v___x_835_ = v___x_811_;
goto v_reusejp_834_;
}
else
{
lean_object* v_reuseFailAlloc_836_; 
v_reuseFailAlloc_836_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_836_, 0, v___x_826_);
lean_ctor_set(v_reuseFailAlloc_836_, 1, v_k_815_);
lean_ctor_set(v_reuseFailAlloc_836_, 2, v_v_816_);
lean_ctor_set(v_reuseFailAlloc_836_, 3, v___y_829_);
lean_ctor_set(v_reuseFailAlloc_836_, 4, v___x_833_);
v___x_835_ = v_reuseFailAlloc_836_;
goto v_reusejp_834_;
}
v_reusejp_834_:
{
return v___x_835_;
}
}
}
v___jp_839_:
{
lean_object* v___x_841_; lean_object* v___x_843_; 
v___x_841_ = lean_nat_add(v___x_838_, v___y_840_);
lean_dec(v___y_840_);
lean_dec(v___x_838_);
if (v_isShared_325_ == 0)
{
lean_ctor_set(v___x_324_, 4, v_l_817_);
lean_ctor_set(v___x_324_, 3, v_l_800_);
lean_ctor_set(v___x_324_, 2, v_v_799_);
lean_ctor_set(v___x_324_, 1, v_k_798_);
lean_ctor_set(v___x_324_, 0, v___x_841_);
v___x_843_ = v___x_324_;
goto v_reusejp_842_;
}
else
{
lean_object* v_reuseFailAlloc_847_; 
v_reuseFailAlloc_847_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_847_, 0, v___x_841_);
lean_ctor_set(v_reuseFailAlloc_847_, 1, v_k_798_);
lean_ctor_set(v_reuseFailAlloc_847_, 2, v_v_799_);
lean_ctor_set(v_reuseFailAlloc_847_, 3, v_l_800_);
lean_ctor_set(v_reuseFailAlloc_847_, 4, v_l_817_);
v___x_843_ = v_reuseFailAlloc_847_;
goto v_reusejp_842_;
}
v_reusejp_842_:
{
lean_object* v___x_844_; 
v___x_844_ = lean_nat_add(v___x_795_, v_size_796_);
if (!lean_is_scalar(v_r_818_))
{
lean_object* v_size_845_; 
v_size_845_ = lean_ctor_get(v_r_818_, 0);
lean_inc(v_size_845_);
v___y_828_ = v___x_844_;
v___y_829_ = v___x_843_;
v___y_830_ = v_size_845_;
goto v___jp_827_;
}
else
{
lean_object* v___x_846_; 
v___x_846_ = lean_unsigned_to_nat(0u);
v___y_828_ = v___x_844_;
v___y_829_ = v___x_843_;
v___y_830_ = v___x_846_;
goto v___jp_827_;
}
}
}
}
}
else
{
lean_object* v___x_856_; lean_object* v___x_857_; lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v___x_861_; 
v___x_856_ = lean_nat_add(v___x_795_, v_size_797_);
lean_dec(v_size_797_);
v___x_857_ = lean_nat_add(v___x_856_, v_size_796_);
lean_dec(v___x_856_);
v___x_858_ = lean_nat_add(v___x_795_, v_size_796_);
v___x_859_ = lean_nat_add(v___x_858_, v_size_814_);
lean_dec(v___x_858_);
if (v_isShared_812_ == 0)
{
lean_ctor_set(v___x_811_, 4, v_impl_794_);
lean_ctor_set(v___x_811_, 3, v_r_801_);
lean_ctor_set(v___x_811_, 2, v_v_320_);
lean_ctor_set(v___x_811_, 1, v_k_319_);
lean_ctor_set(v___x_811_, 0, v___x_859_);
v___x_861_ = v___x_811_;
goto v_reusejp_860_;
}
else
{
lean_object* v_reuseFailAlloc_865_; 
v_reuseFailAlloc_865_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_865_, 0, v___x_859_);
lean_ctor_set(v_reuseFailAlloc_865_, 1, v_k_319_);
lean_ctor_set(v_reuseFailAlloc_865_, 2, v_v_320_);
lean_ctor_set(v_reuseFailAlloc_865_, 3, v_r_801_);
lean_ctor_set(v_reuseFailAlloc_865_, 4, v_impl_794_);
v___x_861_ = v_reuseFailAlloc_865_;
goto v_reusejp_860_;
}
v_reusejp_860_:
{
lean_object* v___x_863_; 
if (v_isShared_325_ == 0)
{
lean_ctor_set(v___x_324_, 4, v___x_861_);
lean_ctor_set(v___x_324_, 3, v_l_800_);
lean_ctor_set(v___x_324_, 2, v_v_799_);
lean_ctor_set(v___x_324_, 1, v_k_798_);
lean_ctor_set(v___x_324_, 0, v___x_857_);
v___x_863_ = v___x_324_;
goto v_reusejp_862_;
}
else
{
lean_object* v_reuseFailAlloc_864_; 
v_reuseFailAlloc_864_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_864_, 0, v___x_857_);
lean_ctor_set(v_reuseFailAlloc_864_, 1, v_k_798_);
lean_ctor_set(v_reuseFailAlloc_864_, 2, v_v_799_);
lean_ctor_set(v_reuseFailAlloc_864_, 3, v_l_800_);
lean_ctor_set(v_reuseFailAlloc_864_, 4, v___x_861_);
v___x_863_ = v_reuseFailAlloc_864_;
goto v_reusejp_862_;
}
v_reusejp_862_:
{
return v___x_863_;
}
}
}
}
}
}
else
{
lean_object* v_size_872_; lean_object* v___x_873_; lean_object* v___x_875_; 
v_size_872_ = lean_ctor_get(v_impl_794_, 0);
v___x_873_ = lean_nat_add(v___x_795_, v_size_872_);
if (v_isShared_325_ == 0)
{
lean_ctor_set(v___x_324_, 4, v_impl_794_);
lean_ctor_set(v___x_324_, 0, v___x_873_);
v___x_875_ = v___x_324_;
goto v_reusejp_874_;
}
else
{
lean_object* v_reuseFailAlloc_876_; 
v_reuseFailAlloc_876_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_876_, 0, v___x_873_);
lean_ctor_set(v_reuseFailAlloc_876_, 1, v_k_319_);
lean_ctor_set(v_reuseFailAlloc_876_, 2, v_v_320_);
lean_ctor_set(v_reuseFailAlloc_876_, 3, v_l_321_);
lean_ctor_set(v_reuseFailAlloc_876_, 4, v_impl_794_);
v___x_875_ = v_reuseFailAlloc_876_;
goto v_reusejp_874_;
}
v_reusejp_874_:
{
return v___x_875_;
}
}
}
else
{
if (!lean_is_scalar(v_l_321_))
{
lean_object* v_l_877_; 
v_l_877_ = lean_ctor_get(v_l_321_, 3);
if (!lean_is_scalar(v_l_877_))
{
lean_object* v_r_878_; 
lean_inc_ref(v_l_877_);
v_r_878_ = lean_ctor_get(v_l_321_, 4);
lean_inc(v_r_878_);
if (!lean_is_scalar(v_r_878_))
{
lean_object* v_size_879_; lean_object* v_k_880_; lean_object* v_v_881_; lean_object* v___x_883_; uint8_t v_isShared_884_; uint8_t v_isSharedCheck_894_; 
v_size_879_ = lean_ctor_get(v_l_321_, 0);
v_k_880_ = lean_ctor_get(v_l_321_, 1);
v_v_881_ = lean_ctor_get(v_l_321_, 2);
v_isSharedCheck_894_ = !lean_is_exclusive(v_l_321_);
if (v_isSharedCheck_894_ == 0)
{
lean_object* v_unused_895_; lean_object* v_unused_896_; 
v_unused_895_ = lean_ctor_get(v_l_321_, 4);
lean_dec(v_unused_895_);
v_unused_896_ = lean_ctor_get(v_l_321_, 3);
lean_dec(v_unused_896_);
v___x_883_ = v_l_321_;
v_isShared_884_ = v_isSharedCheck_894_;
goto v_resetjp_882_;
}
else
{
lean_inc(v_v_881_);
lean_inc(v_k_880_);
lean_inc(v_size_879_);
lean_dec(v_l_321_);
v___x_883_ = lean_box(0);
v_isShared_884_ = v_isSharedCheck_894_;
goto v_resetjp_882_;
}
v_resetjp_882_:
{
lean_object* v_size_885_; lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___x_889_; 
v_size_885_ = lean_ctor_get(v_r_878_, 0);
v___x_886_ = lean_nat_add(v___x_795_, v_size_879_);
lean_dec(v_size_879_);
v___x_887_ = lean_nat_add(v___x_795_, v_size_885_);
if (v_isShared_884_ == 0)
{
lean_ctor_set(v___x_883_, 4, v_impl_794_);
lean_ctor_set(v___x_883_, 3, v_r_878_);
lean_ctor_set(v___x_883_, 2, v_v_320_);
lean_ctor_set(v___x_883_, 1, v_k_319_);
lean_ctor_set(v___x_883_, 0, v___x_887_);
v___x_889_ = v___x_883_;
goto v_reusejp_888_;
}
else
{
lean_object* v_reuseFailAlloc_893_; 
v_reuseFailAlloc_893_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_893_, 0, v___x_887_);
lean_ctor_set(v_reuseFailAlloc_893_, 1, v_k_319_);
lean_ctor_set(v_reuseFailAlloc_893_, 2, v_v_320_);
lean_ctor_set(v_reuseFailAlloc_893_, 3, v_r_878_);
lean_ctor_set(v_reuseFailAlloc_893_, 4, v_impl_794_);
v___x_889_ = v_reuseFailAlloc_893_;
goto v_reusejp_888_;
}
v_reusejp_888_:
{
lean_object* v___x_891_; 
if (v_isShared_325_ == 0)
{
lean_ctor_set(v___x_324_, 4, v___x_889_);
lean_ctor_set(v___x_324_, 3, v_l_877_);
lean_ctor_set(v___x_324_, 2, v_v_881_);
lean_ctor_set(v___x_324_, 1, v_k_880_);
lean_ctor_set(v___x_324_, 0, v___x_886_);
v___x_891_ = v___x_324_;
goto v_reusejp_890_;
}
else
{
lean_object* v_reuseFailAlloc_892_; 
v_reuseFailAlloc_892_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_892_, 0, v___x_886_);
lean_ctor_set(v_reuseFailAlloc_892_, 1, v_k_880_);
lean_ctor_set(v_reuseFailAlloc_892_, 2, v_v_881_);
lean_ctor_set(v_reuseFailAlloc_892_, 3, v_l_877_);
lean_ctor_set(v_reuseFailAlloc_892_, 4, v___x_889_);
v___x_891_ = v_reuseFailAlloc_892_;
goto v_reusejp_890_;
}
v_reusejp_890_:
{
return v___x_891_;
}
}
}
}
else
{
lean_object* v_k_897_; lean_object* v_v_898_; lean_object* v___x_900_; uint8_t v_isShared_901_; uint8_t v_isSharedCheck_909_; 
v_k_897_ = lean_ctor_get(v_l_321_, 1);
v_v_898_ = lean_ctor_get(v_l_321_, 2);
v_isSharedCheck_909_ = !lean_is_exclusive(v_l_321_);
if (v_isSharedCheck_909_ == 0)
{
lean_object* v_unused_910_; lean_object* v_unused_911_; lean_object* v_unused_912_; 
v_unused_910_ = lean_ctor_get(v_l_321_, 4);
lean_dec(v_unused_910_);
v_unused_911_ = lean_ctor_get(v_l_321_, 3);
lean_dec(v_unused_911_);
v_unused_912_ = lean_ctor_get(v_l_321_, 0);
lean_dec(v_unused_912_);
v___x_900_ = v_l_321_;
v_isShared_901_ = v_isSharedCheck_909_;
goto v_resetjp_899_;
}
else
{
lean_inc(v_v_898_);
lean_inc(v_k_897_);
lean_dec(v_l_321_);
v___x_900_ = lean_box(0);
v_isShared_901_ = v_isSharedCheck_909_;
goto v_resetjp_899_;
}
v_resetjp_899_:
{
lean_object* v___x_902_; lean_object* v___x_904_; 
v___x_902_ = lean_unsigned_to_nat(3u);
if (v_isShared_901_ == 0)
{
lean_ctor_set(v___x_900_, 3, v_r_878_);
lean_ctor_set(v___x_900_, 2, v_v_320_);
lean_ctor_set(v___x_900_, 1, v_k_319_);
lean_ctor_set(v___x_900_, 0, v___x_795_);
v___x_904_ = v___x_900_;
goto v_reusejp_903_;
}
else
{
lean_object* v_reuseFailAlloc_908_; 
v_reuseFailAlloc_908_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_908_, 0, v___x_795_);
lean_ctor_set(v_reuseFailAlloc_908_, 1, v_k_319_);
lean_ctor_set(v_reuseFailAlloc_908_, 2, v_v_320_);
lean_ctor_set(v_reuseFailAlloc_908_, 3, v_r_878_);
lean_ctor_set(v_reuseFailAlloc_908_, 4, v_r_878_);
v___x_904_ = v_reuseFailAlloc_908_;
goto v_reusejp_903_;
}
v_reusejp_903_:
{
lean_object* v___x_906_; 
if (v_isShared_325_ == 0)
{
lean_ctor_set(v___x_324_, 4, v___x_904_);
lean_ctor_set(v___x_324_, 3, v_l_877_);
lean_ctor_set(v___x_324_, 2, v_v_898_);
lean_ctor_set(v___x_324_, 1, v_k_897_);
lean_ctor_set(v___x_324_, 0, v___x_902_);
v___x_906_ = v___x_324_;
goto v_reusejp_905_;
}
else
{
lean_object* v_reuseFailAlloc_907_; 
v_reuseFailAlloc_907_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_907_, 0, v___x_902_);
lean_ctor_set(v_reuseFailAlloc_907_, 1, v_k_897_);
lean_ctor_set(v_reuseFailAlloc_907_, 2, v_v_898_);
lean_ctor_set(v_reuseFailAlloc_907_, 3, v_l_877_);
lean_ctor_set(v_reuseFailAlloc_907_, 4, v___x_904_);
v___x_906_ = v_reuseFailAlloc_907_;
goto v_reusejp_905_;
}
v_reusejp_905_:
{
return v___x_906_;
}
}
}
}
}
else
{
lean_object* v_r_913_; 
v_r_913_ = lean_ctor_get(v_l_321_, 4);
lean_inc(v_r_913_);
if (!lean_is_scalar(v_r_913_))
{
lean_object* v_k_914_; lean_object* v_v_915_; lean_object* v___x_917_; uint8_t v_isShared_918_; uint8_t v_isSharedCheck_938_; 
lean_inc(v_l_877_);
v_k_914_ = lean_ctor_get(v_l_321_, 1);
v_v_915_ = lean_ctor_get(v_l_321_, 2);
v_isSharedCheck_938_ = !lean_is_exclusive(v_l_321_);
if (v_isSharedCheck_938_ == 0)
{
lean_object* v_unused_939_; lean_object* v_unused_940_; lean_object* v_unused_941_; 
v_unused_939_ = lean_ctor_get(v_l_321_, 4);
lean_dec(v_unused_939_);
v_unused_940_ = lean_ctor_get(v_l_321_, 3);
lean_dec(v_unused_940_);
v_unused_941_ = lean_ctor_get(v_l_321_, 0);
lean_dec(v_unused_941_);
v___x_917_ = v_l_321_;
v_isShared_918_ = v_isSharedCheck_938_;
goto v_resetjp_916_;
}
else
{
lean_inc(v_v_915_);
lean_inc(v_k_914_);
lean_dec(v_l_321_);
v___x_917_ = lean_box(0);
v_isShared_918_ = v_isSharedCheck_938_;
goto v_resetjp_916_;
}
v_resetjp_916_:
{
lean_object* v_k_919_; lean_object* v_v_920_; lean_object* v___x_922_; uint8_t v_isShared_923_; uint8_t v_isSharedCheck_934_; 
v_k_919_ = lean_ctor_get(v_r_913_, 1);
v_v_920_ = lean_ctor_get(v_r_913_, 2);
v_isSharedCheck_934_ = !lean_is_exclusive(v_r_913_);
if (v_isSharedCheck_934_ == 0)
{
lean_object* v_unused_935_; lean_object* v_unused_936_; lean_object* v_unused_937_; 
v_unused_935_ = lean_ctor_get(v_r_913_, 4);
lean_dec(v_unused_935_);
v_unused_936_ = lean_ctor_get(v_r_913_, 3);
lean_dec(v_unused_936_);
v_unused_937_ = lean_ctor_get(v_r_913_, 0);
lean_dec(v_unused_937_);
v___x_922_ = v_r_913_;
v_isShared_923_ = v_isSharedCheck_934_;
goto v_resetjp_921_;
}
else
{
lean_inc(v_v_920_);
lean_inc(v_k_919_);
lean_dec(v_r_913_);
v___x_922_ = lean_box(0);
v_isShared_923_ = v_isSharedCheck_934_;
goto v_resetjp_921_;
}
v_resetjp_921_:
{
lean_object* v___x_924_; lean_object* v___x_926_; 
v___x_924_ = lean_unsigned_to_nat(3u);
if (v_isShared_923_ == 0)
{
lean_ctor_set(v___x_922_, 4, v_l_877_);
lean_ctor_set(v___x_922_, 3, v_l_877_);
lean_ctor_set(v___x_922_, 2, v_v_915_);
lean_ctor_set(v___x_922_, 1, v_k_914_);
lean_ctor_set(v___x_922_, 0, v___x_795_);
v___x_926_ = v___x_922_;
goto v_reusejp_925_;
}
else
{
lean_object* v_reuseFailAlloc_933_; 
v_reuseFailAlloc_933_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_933_, 0, v___x_795_);
lean_ctor_set(v_reuseFailAlloc_933_, 1, v_k_914_);
lean_ctor_set(v_reuseFailAlloc_933_, 2, v_v_915_);
lean_ctor_set(v_reuseFailAlloc_933_, 3, v_l_877_);
lean_ctor_set(v_reuseFailAlloc_933_, 4, v_l_877_);
v___x_926_ = v_reuseFailAlloc_933_;
goto v_reusejp_925_;
}
v_reusejp_925_:
{
lean_object* v___x_928_; 
if (v_isShared_918_ == 0)
{
lean_ctor_set(v___x_917_, 4, v_l_877_);
lean_ctor_set(v___x_917_, 2, v_v_320_);
lean_ctor_set(v___x_917_, 1, v_k_319_);
lean_ctor_set(v___x_917_, 0, v___x_795_);
v___x_928_ = v___x_917_;
goto v_reusejp_927_;
}
else
{
lean_object* v_reuseFailAlloc_932_; 
v_reuseFailAlloc_932_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_932_, 0, v___x_795_);
lean_ctor_set(v_reuseFailAlloc_932_, 1, v_k_319_);
lean_ctor_set(v_reuseFailAlloc_932_, 2, v_v_320_);
lean_ctor_set(v_reuseFailAlloc_932_, 3, v_l_877_);
lean_ctor_set(v_reuseFailAlloc_932_, 4, v_l_877_);
v___x_928_ = v_reuseFailAlloc_932_;
goto v_reusejp_927_;
}
v_reusejp_927_:
{
lean_object* v___x_930_; 
if (v_isShared_325_ == 0)
{
lean_ctor_set(v___x_324_, 4, v___x_928_);
lean_ctor_set(v___x_324_, 3, v___x_926_);
lean_ctor_set(v___x_324_, 2, v_v_920_);
lean_ctor_set(v___x_324_, 1, v_k_919_);
lean_ctor_set(v___x_324_, 0, v___x_924_);
v___x_930_ = v___x_324_;
goto v_reusejp_929_;
}
else
{
lean_object* v_reuseFailAlloc_931_; 
v_reuseFailAlloc_931_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_931_, 0, v___x_924_);
lean_ctor_set(v_reuseFailAlloc_931_, 1, v_k_919_);
lean_ctor_set(v_reuseFailAlloc_931_, 2, v_v_920_);
lean_ctor_set(v_reuseFailAlloc_931_, 3, v___x_926_);
lean_ctor_set(v_reuseFailAlloc_931_, 4, v___x_928_);
v___x_930_ = v_reuseFailAlloc_931_;
goto v_reusejp_929_;
}
v_reusejp_929_:
{
return v___x_930_;
}
}
}
}
}
}
else
{
lean_object* v___x_942_; lean_object* v___x_944_; 
v___x_942_ = lean_unsigned_to_nat(2u);
if (v_isShared_325_ == 0)
{
lean_ctor_set(v___x_324_, 4, v_r_913_);
lean_ctor_set(v___x_324_, 0, v___x_942_);
v___x_944_ = v___x_324_;
goto v_reusejp_943_;
}
else
{
lean_object* v_reuseFailAlloc_945_; 
v_reuseFailAlloc_945_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_945_, 0, v___x_942_);
lean_ctor_set(v_reuseFailAlloc_945_, 1, v_k_319_);
lean_ctor_set(v_reuseFailAlloc_945_, 2, v_v_320_);
lean_ctor_set(v_reuseFailAlloc_945_, 3, v_l_321_);
lean_ctor_set(v_reuseFailAlloc_945_, 4, v_r_913_);
v___x_944_ = v_reuseFailAlloc_945_;
goto v_reusejp_943_;
}
v_reusejp_943_:
{
return v___x_944_;
}
}
}
}
else
{
lean_object* v___x_947_; 
if (v_isShared_325_ == 0)
{
lean_ctor_set(v___x_324_, 4, v_l_321_);
lean_ctor_set(v___x_324_, 0, v___x_795_);
v___x_947_ = v___x_324_;
goto v_reusejp_946_;
}
else
{
lean_object* v_reuseFailAlloc_948_; 
v_reuseFailAlloc_948_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_948_, 0, v___x_795_);
lean_ctor_set(v_reuseFailAlloc_948_, 1, v_k_319_);
lean_ctor_set(v_reuseFailAlloc_948_, 2, v_v_320_);
lean_ctor_set(v_reuseFailAlloc_948_, 3, v_l_321_);
lean_ctor_set(v_reuseFailAlloc_948_, 4, v_l_321_);
v___x_947_ = v_reuseFailAlloc_948_;
goto v_reusejp_946_;
}
v_reusejp_946_:
{
return v___x_947_;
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
return v_t_318_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Options_erase_spec__0___redArg___boxed(lean_object* v_k_951_, lean_object* v_t_952_){
_start:
{
lean_object* v_res_953_; 
v_res_953_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Options_erase_spec__0___redArg(v_k_951_, v_t_952_);
lean_dec(v_k_951_);
return v_res_953_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_erase(lean_object* v_o_954_, lean_object* v_k_955_){
_start:
{
lean_object* v_map_956_; lean_object* v___x_958_; uint8_t v_isShared_959_; uint8_t v_isSharedCheck_967_; 
v_map_956_ = lean_ctor_get(v_o_954_, 0);
v_isSharedCheck_967_ = !lean_is_exclusive(v_o_954_);
if (v_isSharedCheck_967_ == 0)
{
v___x_958_ = v_o_954_;
v_isShared_959_ = v_isSharedCheck_967_;
goto v_resetjp_957_;
}
else
{
lean_inc(v_map_956_);
lean_dec(v_o_954_);
v___x_958_ = lean_box(0);
v_isShared_959_ = v_isSharedCheck_967_;
goto v_resetjp_957_;
}
v_resetjp_957_:
{
lean_object* v___x_960_; lean_object* v___x_961_; lean_object* v___x_962_; uint8_t v___x_963_; lean_object* v___x_965_; 
lean_inc(v_map_956_);
v___x_960_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Options_erase_spec__0___redArg(v_k_955_, v_map_956_);
v___x_961_ = lean_box(0);
v___x_962_ = l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Options_erase_spec__1(v___x_961_, v_map_956_);
lean_dec(v_map_956_);
v___x_963_ = l_List_any___at___00Lean_Options_erase_spec__2(v___x_962_);
lean_dec(v___x_962_);
if (v_isShared_959_ == 0)
{
lean_ctor_set(v___x_958_, 0, v___x_960_);
v___x_965_ = v___x_958_;
goto v_reusejp_964_;
}
else
{
lean_object* v_reuseFailAlloc_966_; 
v_reuseFailAlloc_966_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_966_, 0, v___x_960_);
v___x_965_ = v_reuseFailAlloc_966_;
goto v_reusejp_964_;
}
v_reusejp_964_:
{
lean_ctor_set_uint8(v___x_965_, sizeof(void*)*1, v___x_963_);
return v___x_965_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_erase___boxed(lean_object* v_o_968_, lean_object* v_k_969_){
_start:
{
lean_object* v_res_970_; 
v_res_970_ = l_Lean_Options_erase(v_o_968_, v_k_969_);
lean_dec(v_k_969_);
return v_res_970_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Options_erase_spec__0(lean_object* v_00_u03b2_971_, lean_object* v_k_972_, lean_object* v_t_973_, lean_object* v_h_974_){
_start:
{
lean_object* v___x_975_; 
v___x_975_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Options_erase_spec__0___redArg(v_k_972_, v_t_973_);
return v___x_975_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Options_erase_spec__0___boxed(lean_object* v_00_u03b2_976_, lean_object* v_k_977_, lean_object* v_t_978_, lean_object* v_h_979_){
_start:
{
lean_object* v_res_980_; 
v_res_980_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_Options_erase_spec__0(v_00_u03b2_976_, v_k_977_, v_t_978_, v_h_979_);
lean_dec(v_k_977_);
return v_res_980_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Options_mergeBy_spec__0___redArg___lam__0(lean_object* v_b_u2082_981_, lean_object* v_f_982_, lean_object* v_a_983_, lean_object* v_x_984_){
_start:
{
if (!lean_is_scalar(v_x_984_))
{
lean_object* v_val_986_; lean_object* v___x_988_; uint8_t v_isShared_989_; uint8_t v_isSharedCheck_994_; 
v_val_986_ = lean_ctor_get(v_x_984_, 0);
v_isSharedCheck_994_ = !lean_is_exclusive(v_x_984_);
if (v_isSharedCheck_994_ == 0)
{
v___x_988_ = v_x_984_;
v_isShared_989_ = v_isSharedCheck_994_;
goto v_resetjp_987_;
}
else
{
lean_inc(v_val_986_);
lean_dec(v_x_984_);
v___x_988_ = lean_box(0);
v_isShared_989_ = v_isSharedCheck_994_;
goto v_resetjp_987_;
}
v_resetjp_987_:
{
lean_object* v___x_990_; lean_object* v___x_992_; 
v___x_990_ = lean_apply_3(v_f_982_, v_a_983_, v_val_986_, v_b_u2082_981_);
if (v_isShared_989_ == 0)
{
lean_ctor_set(v___x_988_, 0, v___x_990_);
v___x_992_ = v___x_988_;
goto v_reusejp_991_;
}
else
{
lean_object* v_reuseFailAlloc_993_; 
v_reuseFailAlloc_993_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_993_, 0, v___x_990_);
v___x_992_ = v_reuseFailAlloc_993_;
goto v_reusejp_991_;
}
v_reusejp_991_:
{
return v___x_992_;
}
}
}
else
{
lean_object* v___x_985_; 
lean_dec(v_a_983_);
lean_dec_ref(v_f_982_);
v___x_985_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_985_, 0, v_b_u2082_981_);
return v___x_985_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Options_mergeBy_spec__0___redArg(lean_object* v_b_u2082_995_, lean_object* v_f_996_, lean_object* v_a_997_, lean_object* v_k_998_, lean_object* v_t_999_){
_start:
{
if (!lean_is_scalar(v_t_999_))
{
lean_object* v_size_1000_; lean_object* v_k_1001_; lean_object* v_v_1002_; lean_object* v_l_1003_; lean_object* v_r_1004_; lean_object* v___x_1006_; uint8_t v_isShared_1007_; uint8_t v_isSharedCheck_1019_; 
v_size_1000_ = lean_ctor_get(v_t_999_, 0);
v_k_1001_ = lean_ctor_get(v_t_999_, 1);
v_v_1002_ = lean_ctor_get(v_t_999_, 2);
v_l_1003_ = lean_ctor_get(v_t_999_, 3);
v_r_1004_ = lean_ctor_get(v_t_999_, 4);
v_isSharedCheck_1019_ = !lean_is_exclusive(v_t_999_);
if (v_isSharedCheck_1019_ == 0)
{
v___x_1006_ = v_t_999_;
v_isShared_1007_ = v_isSharedCheck_1019_;
goto v_resetjp_1005_;
}
else
{
lean_inc(v_r_1004_);
lean_inc(v_l_1003_);
lean_inc(v_v_1002_);
lean_inc(v_k_1001_);
lean_inc(v_size_1000_);
lean_dec(v_t_999_);
v___x_1006_ = lean_box(0);
v_isShared_1007_ = v_isSharedCheck_1019_;
goto v_resetjp_1005_;
}
v_resetjp_1005_:
{
uint8_t v___x_1008_; 
v___x_1008_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_998_, v_k_1001_);
switch(v___x_1008_)
{
case 0:
{
lean_object* v_impl_1009_; lean_object* v___x_1010_; 
lean_del_object(v___x_1006_);
lean_dec(v_size_1000_);
v_impl_1009_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Options_mergeBy_spec__0___redArg(v_b_u2082_995_, v_f_996_, v_a_997_, v_k_998_, v_l_1003_);
v___x_1010_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_1001_, v_v_1002_, v_impl_1009_, v_r_1004_);
return v___x_1010_;
}
case 1:
{
lean_object* v___x_1011_; lean_object* v___x_1012_; lean_object* v_val_1013_; lean_object* v___x_1015_; 
lean_dec(v_k_1001_);
v___x_1011_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1011_, 0, v_v_1002_);
v___x_1012_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Options_mergeBy_spec__0___redArg___lam__0(v_b_u2082_995_, v_f_996_, v_a_997_, v___x_1011_);
v_val_1013_ = lean_ctor_get(v___x_1012_, 0);
lean_inc(v_val_1013_);
lean_dec(v___x_1012_);
if (v_isShared_1007_ == 0)
{
lean_ctor_set(v___x_1006_, 2, v_val_1013_);
lean_ctor_set(v___x_1006_, 1, v_k_998_);
v___x_1015_ = v___x_1006_;
goto v_reusejp_1014_;
}
else
{
lean_object* v_reuseFailAlloc_1016_; 
v_reuseFailAlloc_1016_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1016_, 0, v_size_1000_);
lean_ctor_set(v_reuseFailAlloc_1016_, 1, v_k_998_);
lean_ctor_set(v_reuseFailAlloc_1016_, 2, v_val_1013_);
lean_ctor_set(v_reuseFailAlloc_1016_, 3, v_l_1003_);
lean_ctor_set(v_reuseFailAlloc_1016_, 4, v_r_1004_);
v___x_1015_ = v_reuseFailAlloc_1016_;
goto v_reusejp_1014_;
}
v_reusejp_1014_:
{
return v___x_1015_;
}
}
case 2:
{
lean_object* v_impl_1017_; lean_object* v___x_1018_; 
lean_del_object(v___x_1006_);
lean_dec(v_size_1000_);
v_impl_1017_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Options_mergeBy_spec__0___redArg(v_b_u2082_995_, v_f_996_, v_a_997_, v_k_998_, v_r_1004_);
v___x_1018_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_1001_, v_v_1002_, v_l_1003_, v_impl_1017_);
return v___x_1018_;
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v_val_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; 
v___x_1020_ = lean_box(0);
v___x_1021_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Options_mergeBy_spec__0___redArg___lam__0(v_b_u2082_995_, v_f_996_, v_a_997_, v___x_1020_);
v_val_1022_ = lean_ctor_get(v___x_1021_, 0);
lean_inc(v_val_1022_);
lean_dec(v___x_1021_);
v___x_1023_ = lean_unsigned_to_nat(1u);
v___x_1024_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1024_, 0, v___x_1023_);
lean_ctor_set(v___x_1024_, 1, v_k_998_);
lean_ctor_set(v___x_1024_, 2, v_val_1022_);
lean_ctor_set(v___x_1024_, 3, v_t_999_);
lean_ctor_set(v___x_1024_, 4, v_t_999_);
return v___x_1024_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Options_mergeBy_spec__1_spec__1(lean_object* v_f_1025_, lean_object* v_init_1026_, lean_object* v_x_1027_){
_start:
{
if (!lean_is_scalar(v_x_1027_))
{
lean_object* v_k_1028_; lean_object* v_v_1029_; lean_object* v_l_1030_; lean_object* v_r_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; 
v_k_1028_ = lean_ctor_get(v_x_1027_, 1);
lean_inc_n(v_k_1028_, 2);
v_v_1029_ = lean_ctor_get(v_x_1027_, 2);
lean_inc(v_v_1029_);
v_l_1030_ = lean_ctor_get(v_x_1027_, 3);
lean_inc(v_l_1030_);
v_r_1031_ = lean_ctor_get(v_x_1027_, 4);
lean_inc(v_r_1031_);
lean_dec_ref_known(v_x_1027_, 5);
lean_inc_ref_n(v_f_1025_, 2);
v___x_1032_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Options_mergeBy_spec__1_spec__1(v_f_1025_, v_init_1026_, v_l_1030_);
v___x_1033_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Options_mergeBy_spec__0___redArg(v_v_1029_, v_f_1025_, v_k_1028_, v_k_1028_, v___x_1032_);
v_init_1026_ = v___x_1033_;
v_x_1027_ = v_r_1031_;
goto _start;
}
else
{
lean_dec_ref(v_f_1025_);
return v_init_1026_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_mergeBy(lean_object* v_f_1035_, lean_object* v_o1_1036_, lean_object* v_o2_1037_){
_start:
{
lean_object* v_map_1038_; uint8_t v_hasTrace_1039_; lean_object* v_map_1040_; uint8_t v_hasTrace_1041_; lean_object* v___x_1043_; uint8_t v_isShared_1044_; uint8_t v_isSharedCheck_1052_; 
v_map_1038_ = lean_ctor_get(v_o1_1036_, 0);
lean_inc(v_map_1038_);
v_hasTrace_1039_ = lean_ctor_get_uint8(v_o1_1036_, sizeof(void*)*1);
lean_dec_ref(v_o1_1036_);
v_map_1040_ = lean_ctor_get(v_o2_1037_, 0);
v_hasTrace_1041_ = lean_ctor_get_uint8(v_o2_1037_, sizeof(void*)*1);
v_isSharedCheck_1052_ = !lean_is_exclusive(v_o2_1037_);
if (v_isSharedCheck_1052_ == 0)
{
v___x_1043_ = v_o2_1037_;
v_isShared_1044_ = v_isSharedCheck_1052_;
goto v_resetjp_1042_;
}
else
{
lean_inc(v_map_1040_);
lean_dec(v_o2_1037_);
v___x_1043_ = lean_box(0);
v_isShared_1044_ = v_isSharedCheck_1052_;
goto v_resetjp_1042_;
}
v_resetjp_1042_:
{
lean_object* v___x_1045_; 
v___x_1045_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Options_mergeBy_spec__1_spec__1(v_f_1035_, v_map_1038_, v_map_1040_);
if (v_hasTrace_1039_ == 0)
{
lean_object* v___x_1047_; 
if (v_isShared_1044_ == 0)
{
lean_ctor_set(v___x_1043_, 0, v___x_1045_);
v___x_1047_ = v___x_1043_;
goto v_reusejp_1046_;
}
else
{
lean_object* v_reuseFailAlloc_1048_; 
v_reuseFailAlloc_1048_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1048_, 0, v___x_1045_);
lean_ctor_set_uint8(v_reuseFailAlloc_1048_, sizeof(void*)*1, v_hasTrace_1041_);
v___x_1047_ = v_reuseFailAlloc_1048_;
goto v_reusejp_1046_;
}
v_reusejp_1046_:
{
return v___x_1047_;
}
}
else
{
lean_object* v___x_1050_; 
if (v_isShared_1044_ == 0)
{
lean_ctor_set(v___x_1043_, 0, v___x_1045_);
v___x_1050_ = v___x_1043_;
goto v_reusejp_1049_;
}
else
{
lean_object* v_reuseFailAlloc_1051_; 
v_reuseFailAlloc_1051_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1051_, 0, v___x_1045_);
v___x_1050_ = v_reuseFailAlloc_1051_;
goto v_reusejp_1049_;
}
v_reusejp_1049_:
{
lean_ctor_set_uint8(v___x_1050_, sizeof(void*)*1, v_hasTrace_1039_);
return v___x_1050_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Options_mergeBy_spec__0(lean_object* v_b_u2082_1053_, lean_object* v_f_1054_, lean_object* v_a_1055_, lean_object* v_k_1056_, lean_object* v_t_1057_, lean_object* v_hl_1058_){
_start:
{
lean_object* v___x_1059_; 
v___x_1059_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_Options_mergeBy_spec__0___redArg(v_b_u2082_1053_, v_f_1054_, v_a_1055_, v_k_1056_, v_t_1057_);
return v___x_1059_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Options_mergeBy_spec__1(lean_object* v_f_1060_, lean_object* v_init_1061_, lean_object* v_t_1062_){
_start:
{
lean_object* v___x_1063_; 
v___x_1063_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Options_mergeBy_spec__1_spec__1(v_f_1060_, v_init_1061_, v_t_1062_);
return v___x_1063_;
}
}
static lean_object* _init_l_Lean_OptionDecl_declName___autoParam___closed__12(void){
_start:
{
lean_object* v___x_1096_; lean_object* v___x_1097_; 
v___x_1096_ = ((lean_object*)(l_Lean_OptionDecl_declName___autoParam___closed__10));
v___x_1097_ = l_Lean_mkAtom(v___x_1096_);
return v___x_1097_;
}
}
static lean_object* _init_l_Lean_OptionDecl_declName___autoParam___closed__13(void){
_start:
{
lean_object* v___x_1098_; lean_object* v___x_1099_; lean_object* v___x_1100_; 
v___x_1098_ = lean_obj_once(&l_Lean_OptionDecl_declName___autoParam___closed__12, &l_Lean_OptionDecl_declName___autoParam___closed__12_once, _init_l_Lean_OptionDecl_declName___autoParam___closed__12);
v___x_1099_ = ((lean_object*)(l_Lean_OptionDecl_declName___autoParam___closed__5));
v___x_1100_ = lean_array_push(v___x_1099_, v___x_1098_);
return v___x_1100_;
}
}
static lean_object* _init_l_Lean_OptionDecl_declName___autoParam___closed__18(void){
_start:
{
lean_object* v___x_1109_; lean_object* v___x_1110_; 
v___x_1109_ = ((lean_object*)(l_Lean_OptionDecl_declName___autoParam___closed__17));
v___x_1110_ = l_Lean_mkAtom(v___x_1109_);
return v___x_1110_;
}
}
static lean_object* _init_l_Lean_OptionDecl_declName___autoParam___closed__19(void){
_start:
{
lean_object* v___x_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; 
v___x_1111_ = lean_obj_once(&l_Lean_OptionDecl_declName___autoParam___closed__18, &l_Lean_OptionDecl_declName___autoParam___closed__18_once, _init_l_Lean_OptionDecl_declName___autoParam___closed__18);
v___x_1112_ = ((lean_object*)(l_Lean_OptionDecl_declName___autoParam___closed__5));
v___x_1113_ = lean_array_push(v___x_1112_, v___x_1111_);
return v___x_1113_;
}
}
static lean_object* _init_l_Lean_OptionDecl_declName___autoParam___closed__20(void){
_start:
{
lean_object* v___x_1114_; lean_object* v___x_1115_; lean_object* v___x_1116_; lean_object* v___x_1117_; 
v___x_1114_ = lean_obj_once(&l_Lean_OptionDecl_declName___autoParam___closed__19, &l_Lean_OptionDecl_declName___autoParam___closed__19_once, _init_l_Lean_OptionDecl_declName___autoParam___closed__19);
v___x_1115_ = ((lean_object*)(l_Lean_OptionDecl_declName___autoParam___closed__16));
v___x_1116_ = lean_box(2);
v___x_1117_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1117_, 0, v___x_1116_);
lean_ctor_set(v___x_1117_, 1, v___x_1115_);
lean_ctor_set(v___x_1117_, 2, v___x_1114_);
return v___x_1117_;
}
}
static lean_object* _init_l_Lean_OptionDecl_declName___autoParam___closed__21(void){
_start:
{
lean_object* v___x_1118_; lean_object* v___x_1119_; lean_object* v___x_1120_; 
v___x_1118_ = lean_obj_once(&l_Lean_OptionDecl_declName___autoParam___closed__20, &l_Lean_OptionDecl_declName___autoParam___closed__20_once, _init_l_Lean_OptionDecl_declName___autoParam___closed__20);
v___x_1119_ = lean_obj_once(&l_Lean_OptionDecl_declName___autoParam___closed__13, &l_Lean_OptionDecl_declName___autoParam___closed__13_once, _init_l_Lean_OptionDecl_declName___autoParam___closed__13);
v___x_1120_ = lean_array_push(v___x_1119_, v___x_1118_);
return v___x_1120_;
}
}
static lean_object* _init_l_Lean_OptionDecl_declName___autoParam___closed__22(void){
_start:
{
lean_object* v___x_1121_; lean_object* v___x_1122_; lean_object* v___x_1123_; lean_object* v___x_1124_; 
v___x_1121_ = lean_obj_once(&l_Lean_OptionDecl_declName___autoParam___closed__21, &l_Lean_OptionDecl_declName___autoParam___closed__21_once, _init_l_Lean_OptionDecl_declName___autoParam___closed__21);
v___x_1122_ = ((lean_object*)(l_Lean_OptionDecl_declName___autoParam___closed__11));
v___x_1123_ = lean_box(2);
v___x_1124_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1124_, 0, v___x_1123_);
lean_ctor_set(v___x_1124_, 1, v___x_1122_);
lean_ctor_set(v___x_1124_, 2, v___x_1121_);
return v___x_1124_;
}
}
static lean_object* _init_l_Lean_OptionDecl_declName___autoParam___closed__23(void){
_start:
{
lean_object* v___x_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; 
v___x_1125_ = lean_obj_once(&l_Lean_OptionDecl_declName___autoParam___closed__22, &l_Lean_OptionDecl_declName___autoParam___closed__22_once, _init_l_Lean_OptionDecl_declName___autoParam___closed__22);
v___x_1126_ = ((lean_object*)(l_Lean_OptionDecl_declName___autoParam___closed__5));
v___x_1127_ = lean_array_push(v___x_1126_, v___x_1125_);
return v___x_1127_;
}
}
static lean_object* _init_l_Lean_OptionDecl_declName___autoParam___closed__24(void){
_start:
{
lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; 
v___x_1128_ = lean_obj_once(&l_Lean_OptionDecl_declName___autoParam___closed__23, &l_Lean_OptionDecl_declName___autoParam___closed__23_once, _init_l_Lean_OptionDecl_declName___autoParam___closed__23);
v___x_1129_ = ((lean_object*)(l_Lean_OptionDecl_declName___autoParam___closed__9));
v___x_1130_ = lean_box(2);
v___x_1131_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1131_, 0, v___x_1130_);
lean_ctor_set(v___x_1131_, 1, v___x_1129_);
lean_ctor_set(v___x_1131_, 2, v___x_1128_);
return v___x_1131_;
}
}
static lean_object* _init_l_Lean_OptionDecl_declName___autoParam___closed__25(void){
_start:
{
lean_object* v___x_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; 
v___x_1132_ = lean_obj_once(&l_Lean_OptionDecl_declName___autoParam___closed__24, &l_Lean_OptionDecl_declName___autoParam___closed__24_once, _init_l_Lean_OptionDecl_declName___autoParam___closed__24);
v___x_1133_ = ((lean_object*)(l_Lean_OptionDecl_declName___autoParam___closed__5));
v___x_1134_ = lean_array_push(v___x_1133_, v___x_1132_);
return v___x_1134_;
}
}
static lean_object* _init_l_Lean_OptionDecl_declName___autoParam___closed__26(void){
_start:
{
lean_object* v___x_1135_; lean_object* v___x_1136_; lean_object* v___x_1137_; lean_object* v___x_1138_; 
v___x_1135_ = lean_obj_once(&l_Lean_OptionDecl_declName___autoParam___closed__25, &l_Lean_OptionDecl_declName___autoParam___closed__25_once, _init_l_Lean_OptionDecl_declName___autoParam___closed__25);
v___x_1136_ = ((lean_object*)(l_Lean_OptionDecl_declName___autoParam___closed__7));
v___x_1137_ = lean_box(2);
v___x_1138_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1138_, 0, v___x_1137_);
lean_ctor_set(v___x_1138_, 1, v___x_1136_);
lean_ctor_set(v___x_1138_, 2, v___x_1135_);
return v___x_1138_;
}
}
static lean_object* _init_l_Lean_OptionDecl_declName___autoParam___closed__27(void){
_start:
{
lean_object* v___x_1139_; lean_object* v___x_1140_; lean_object* v___x_1141_; 
v___x_1139_ = lean_obj_once(&l_Lean_OptionDecl_declName___autoParam___closed__26, &l_Lean_OptionDecl_declName___autoParam___closed__26_once, _init_l_Lean_OptionDecl_declName___autoParam___closed__26);
v___x_1140_ = ((lean_object*)(l_Lean_OptionDecl_declName___autoParam___closed__5));
v___x_1141_ = lean_array_push(v___x_1140_, v___x_1139_);
return v___x_1141_;
}
}
static lean_object* _init_l_Lean_OptionDecl_declName___autoParam___closed__28(void){
_start:
{
lean_object* v___x_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; 
v___x_1142_ = lean_obj_once(&l_Lean_OptionDecl_declName___autoParam___closed__27, &l_Lean_OptionDecl_declName___autoParam___closed__27_once, _init_l_Lean_OptionDecl_declName___autoParam___closed__27);
v___x_1143_ = ((lean_object*)(l_Lean_OptionDecl_declName___autoParam___closed__4));
v___x_1144_ = lean_box(2);
v___x_1145_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1145_, 0, v___x_1144_);
lean_ctor_set(v___x_1145_, 1, v___x_1143_);
lean_ctor_set(v___x_1145_, 2, v___x_1142_);
return v___x_1145_;
}
}
static lean_object* _init_l_Lean_OptionDecl_declName___autoParam(void){
_start:
{
lean_object* v___x_1146_; 
v___x_1146_ = lean_obj_once(&l_Lean_OptionDecl_declName___autoParam___closed__28, &l_Lean_OptionDecl_declName___autoParam___closed__28_once, _init_l_Lean_OptionDecl_declName___autoParam___closed__28);
return v___x_1146_;
}
}
static lean_object* _init_l_Lean_instInhabitedOptionDecl_default___closed__3(void){
_start:
{
lean_object* v___x_1153_; lean_object* v___x_1154_; lean_object* v___x_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; 
v___x_1153_ = lean_box(0);
v___x_1154_ = ((lean_object*)(l_Lean_instInhabitedOptionDeprecation_default___closed__0));
v___x_1155_ = l_Lean_instInhabitedDataValue_default;
v___x_1156_ = ((lean_object*)(l_Lean_instInhabitedOptionDecl_default___closed__2));
v___x_1157_ = lean_box(0);
v___x_1158_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1158_, 0, v___x_1157_);
lean_ctor_set(v___x_1158_, 1, v___x_1156_);
lean_ctor_set(v___x_1158_, 2, v___x_1155_);
lean_ctor_set(v___x_1158_, 3, v___x_1154_);
lean_ctor_set(v___x_1158_, 4, v___x_1153_);
return v___x_1158_;
}
}
static lean_object* _init_l_Lean_instInhabitedOptionDecl_default(void){
_start:
{
lean_object* v___x_1159_; 
v___x_1159_ = lean_obj_once(&l_Lean_instInhabitedOptionDecl_default___closed__3, &l_Lean_instInhabitedOptionDecl_default___closed__3_once, _init_l_Lean_instInhabitedOptionDecl_default___closed__3);
return v___x_1159_;
}
}
static lean_object* _init_l_Lean_instInhabitedOptionDecl(void){
_start:
{
lean_object* v___x_1160_; 
v___x_1160_ = l_Lean_instInhabitedOptionDecl_default;
return v___x_1160_;
}
}
LEAN_EXPORT lean_object* l_Lean_OptionDecl_fullDescr(lean_object* v_self_1166_){
_start:
{
lean_object* v_descr_1168_; lean_object* v_name_1171_; lean_object* v_descr_1172_; lean_object* v___x_1173_; uint8_t v___x_1174_; 
v_name_1171_ = lean_ctor_get(v_self_1166_, 0);
lean_inc(v_name_1171_);
v_descr_1172_ = lean_ctor_get(v_self_1166_, 3);
lean_inc_ref(v_descr_1172_);
lean_dec_ref(v_self_1166_);
v___x_1173_ = ((lean_object*)(l_Lean_OptionDecl_fullDescr___closed__2));
v___x_1174_ = l_Lean_Name_isPrefixOf(v___x_1173_, v_name_1171_);
lean_dec(v_name_1171_);
if (v___x_1174_ == 0)
{
return v_descr_1172_;
}
else
{
lean_object* v___x_1175_; lean_object* v___x_1176_; uint8_t v___x_1177_; 
v___x_1175_ = lean_string_utf8_byte_size(v_descr_1172_);
v___x_1176_ = lean_unsigned_to_nat(0u);
v___x_1177_ = lean_nat_dec_eq(v___x_1175_, v___x_1176_);
if (v___x_1177_ == 0)
{
lean_object* v___x_1178_; lean_object* v_descr_1179_; 
v___x_1178_ = ((lean_object*)(l_Lean_OptionDecl_fullDescr___closed__3));
v_descr_1179_ = lean_string_append(v_descr_1172_, v___x_1178_);
v_descr_1168_ = v_descr_1179_;
goto v___jp_1167_;
}
else
{
v_descr_1168_ = v_descr_1172_;
goto v___jp_1167_;
}
}
v___jp_1167_:
{
lean_object* v___x_1169_; lean_object* v_descr_1170_; 
v___x_1169_ = ((lean_object*)(l_Lean_OptionDecl_fullDescr___closed__0));
v_descr_1170_ = lean_string_append(v_descr_1168_, v___x_1169_);
return v_descr_1170_;
}
}
}
static lean_object* _init_l_Lean_instInhabitedOptionDecls(void){
_start:
{
lean_object* v___x_1180_; 
v___x_1180_ = lean_box(1);
return v___x_1180_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Options_0__Lean_initFn_00___x40_Lean_Data_Options_2861175937____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1182_; lean_object* v___x_1183_; uint8_t v_tag_1184_; 
v___x_1182_ = lean_box(1);
v___x_1183_ = lean_st_mk_ref(v___x_1182_);
v_tag_1184_ = 0;
struct lean_results_1 _res = {v___x_1183_, v_tag_1184_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Options_0__Lean_initFn_00___x40_Lean_Data_Options_2861175937____hygCtx___hyg_2____boxed(lean_object* v_a_1185_){
_start:
{
lean_object* v_res_1186_; 
{
struct lean_results_1 _res = l___private_Lean_Data_Options_0__Lean_initFn_00___x40_Lean_Data_Options_2861175937____hygCtx___hyg_2_();
v_res_1186_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1186_, 0, _res.v0);
}
return v_res_1186_;
}
}
static lean_object* _init_l_Lean_registerOption___closed__1(void){
_start:
{
lean_object* v___x_1188_; lean_object* v___x_1189_; 
v___x_1188_ = ((lean_object*)(l_Lean_registerOption___closed__0));
v___x_1189_ = lean_mk_io_user_error(v___x_1188_);
return v___x_1189_;
}
}
LEAN_EXPORT lean_object* lean_register_option(lean_object* v_name_1192_, lean_object* v_decl_1193_){
_start:
{
uint8_t v___x_1195_; 
v___x_1195_ = l_Lean_initializing();
if (v___x_1195_ == 0)
{
lean_object* v___x_1196_; lean_object* v___x_1197_; 
lean_dec_ref(v_decl_1193_);
lean_dec(v_name_1192_);
v___x_1196_ = lean_obj_once(&l_Lean_registerOption___closed__1, &l_Lean_registerOption___closed__1_once, _init_l_Lean_registerOption___closed__1);
v___x_1197_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1197_, 0, v___x_1196_);
return v___x_1197_;
}
else
{
lean_object* v___x_1198_; lean_object* v___x_1199_; uint8_t v___x_1200_; 
v___x_1198_ = l___private_Lean_Data_Options_0__Lean_optionDeclsRef;
v___x_1199_ = lean_st_ref_get(v___x_1198_);
v___x_1200_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_name_1192_, v___x_1199_);
if (v___x_1200_ == 0)
{
lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; 
v___x_1201_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_name_1192_, v_decl_1193_, v___x_1199_);
v___x_1202_ = lean_box(0);
v___x_1203_ = lean_st_ref_swap(v___x_1198_, v___x_1201_);
lean_dec(v___x_1203_);
v___x_1204_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1204_, 0, v___x_1202_);
return v___x_1204_;
}
else
{
lean_object* v___x_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; lean_object* v___x_1211_; 
lean_dec(v___x_1199_);
lean_dec_ref(v_decl_1193_);
v___x_1205_ = ((lean_object*)(l_Lean_registerOption___closed__2));
v___x_1206_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1192_, v___x_1200_);
v___x_1207_ = lean_string_append(v___x_1205_, v___x_1206_);
lean_dec_ref(v___x_1206_);
v___x_1208_ = ((lean_object*)(l_Lean_registerOption___closed__3));
v___x_1209_ = lean_string_append(v___x_1207_, v___x_1208_);
v___x_1210_ = lean_mk_io_user_error(v___x_1209_);
v___x_1211_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1211_, 0, v___x_1210_);
return v___x_1211_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerOption___boxed(lean_object* v_name_1212_, lean_object* v_decl_1213_, lean_object* v_a_1214_){
_start:
{
lean_object* v_res_1215_; 
v_res_1215_ = lean_register_option(v_name_1212_, v_decl_1213_);
return v_res_1215_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getOptionDecls(){
_start:
{
lean_object* v___x_1217_; lean_object* v___x_1218_; uint8_t v_tag_1219_; 
v___x_1217_ = l___private_Lean_Data_Options_0__Lean_optionDeclsRef;
v___x_1218_ = lean_st_ref_get(v___x_1217_);
v_tag_1219_ = 0;
struct lean_results_1 _res = {v___x_1218_, v_tag_1219_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_getOptionDecls___boxed(lean_object* v_a_1220_){
_start:
{
lean_object* v_res_1221_; 
{
struct lean_results_1 _res = l_Lean_getOptionDecls();
v_res_1221_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1221_, 0, _res.v0);
}
return v_res_1221_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getOptionDecl(lean_object* v_name_1224_){
_start:
{
lean_object* v___y_1226_; uint8_t v___y_1227_; lean_object* v___x_1228_; 
{
struct lean_results_1 _res = l_Lean_getOptionDecls();
v___y_1226_ = _res.v0;
v___y_1227_ = _res.v1;
}
v___x_1228_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___y_1226_, v_name_1224_);
lean_dec(v___y_1226_);
if (lean_obj_tag(v___x_1228_) == 1)
{
lean_object* v_val_1229_; uint8_t v_tag_1230_; 
lean_dec(v_name_1224_);
v_val_1229_ = lean_ctor_get(v___x_1228_, 0);
lean_inc(v_val_1229_);
lean_dec_ref_known(v___x_1228_, 1);
v_tag_1230_ = 0;
struct lean_results_1 _res = {v_val_1229_, v_tag_1230_};
return _res;
}
else
{
lean_object* v___x_1231_; uint8_t v___x_1232_; lean_object* v___x_1233_; lean_object* v___x_1234_; lean_object* v___x_1235_; lean_object* v___x_1236_; lean_object* v___x_1237_; uint8_t v_tag_1238_; 
lean_dec(v___x_1228_);
v___x_1231_ = ((lean_object*)(l_Lean_getOptionDecl___closed__0));
v___x_1232_ = 1;
v___x_1233_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1224_, v___x_1232_);
v___x_1234_ = lean_string_append(v___x_1231_, v___x_1233_);
lean_dec_ref(v___x_1233_);
v___x_1235_ = ((lean_object*)(l_Lean_getOptionDecl___closed__1));
v___x_1236_ = lean_string_append(v___x_1234_, v___x_1235_);
v___x_1237_ = lean_mk_io_user_error(v___x_1236_);
v_tag_1238_ = 1;
struct lean_results_1 _res = {v___x_1237_, v_tag_1238_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getOptionDecl___boxed(lean_object* v_name_1239_, lean_object* v_a_1240_){
_start:
{
lean_object* v_res_1241_; 
{
struct lean_results_1 _res = l_Lean_getOptionDecl(v_name_1239_);
v_res_1241_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1241_, 0, _res.v0);
}
return v_res_1241_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getOptionDefaultValue(lean_object* v_name_1242_){
_start:
{
lean_object* v___y_1244_; uint8_t v___y_1245_; 
{
struct lean_results_1 _res = l_Lean_getOptionDecl(v_name_1242_);
v___y_1244_ = _res.v0;
v___y_1245_ = _res.v1;
}
if (v___y_1245_ == 0)
{
lean_object* v_defValue_1246_; uint8_t v_tag_1247_; 
v_defValue_1246_ = lean_ctor_get(v___y_1244_, 2);
lean_inc_ref(v_defValue_1246_);
lean_dec(v___y_1244_);
v_tag_1247_ = 0;
struct lean_results_1 _res = {v_defValue_1246_, v_tag_1247_};
return _res;
}
else
{
uint8_t v_tag_1248_; 
v_tag_1248_ = 1;
struct lean_results_1 _res = {v___y_1244_, v_tag_1248_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getOptionDefaultValue___boxed(lean_object* v_name_1249_, lean_object* v_a_1250_){
_start:
{
lean_object* v_res_1251_; 
{
struct lean_results_1 _res = l_Lean_getOptionDefaultValue(v_name_1249_);
v_res_1251_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1251_, 0, _res.v0);
}
return v_res_1251_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getOptionDescr(lean_object* v_name_1252_){
_start:
{
lean_object* v___y_1254_; uint8_t v___y_1255_; 
{
struct lean_results_1 _res = l_Lean_getOptionDecl(v_name_1252_);
v___y_1254_ = _res.v0;
v___y_1255_ = _res.v1;
}
if (v___y_1255_ == 0)
{
lean_object* v_descr_1256_; uint8_t v_tag_1257_; 
v_descr_1256_ = lean_ctor_get(v___y_1254_, 3);
lean_inc_ref(v_descr_1256_);
lean_dec(v___y_1254_);
v_tag_1257_ = 0;
struct lean_results_1 _res = {v_descr_1256_, v_tag_1257_};
return _res;
}
else
{
uint8_t v_tag_1258_; 
v_tag_1258_ = 1;
struct lean_results_1 _res = {v___y_1254_, v_tag_1258_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getOptionDescr___boxed(lean_object* v_name_1259_, lean_object* v_a_1260_){
_start:
{
lean_object* v_res_1261_; 
{
struct lean_results_1 _res = l_Lean_getOptionDescr(v_name_1259_);
v_res_1261_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1261_, 0, _res.v0);
}
return v_res_1261_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadOptionsOfMonadLift___redArg(lean_object* v_inst_1262_, lean_object* v_inst_1263_){
_start:
{
lean_object* v_getOptions_1264_; lean_object* v_getOptionsUnrestricted_1265_; lean_object* v___x_1267_; uint8_t v_isShared_1268_; uint8_t v_isSharedCheck_1274_; 
v_getOptions_1264_ = lean_ctor_get(v_inst_1263_, 0);
v_getOptionsUnrestricted_1265_ = lean_ctor_get(v_inst_1263_, 1);
v_isSharedCheck_1274_ = !lean_is_exclusive(v_inst_1263_);
if (v_isSharedCheck_1274_ == 0)
{
v___x_1267_ = v_inst_1263_;
v_isShared_1268_ = v_isSharedCheck_1274_;
goto v_resetjp_1266_;
}
else
{
lean_inc(v_getOptionsUnrestricted_1265_);
lean_inc(v_getOptions_1264_);
lean_dec(v_inst_1263_);
v___x_1267_ = lean_box(0);
v_isShared_1268_ = v_isSharedCheck_1274_;
goto v_resetjp_1266_;
}
v_resetjp_1266_:
{
lean_object* v___x_1269_; lean_object* v___x_1270_; lean_object* v___x_1272_; 
lean_inc(v_inst_1262_);
v___x_1269_ = lean_apply_2(v_inst_1262_, lean_box(0), v_getOptions_1264_);
v___x_1270_ = lean_apply_2(v_inst_1262_, lean_box(0), v_getOptionsUnrestricted_1265_);
if (v_isShared_1268_ == 0)
{
lean_ctor_set(v___x_1267_, 1, v___x_1270_);
lean_ctor_set(v___x_1267_, 0, v___x_1269_);
v___x_1272_ = v___x_1267_;
goto v_reusejp_1271_;
}
else
{
lean_object* v_reuseFailAlloc_1273_; 
v_reuseFailAlloc_1273_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1273_, 0, v___x_1269_);
lean_ctor_set(v_reuseFailAlloc_1273_, 1, v___x_1270_);
v___x_1272_ = v_reuseFailAlloc_1273_;
goto v_reusejp_1271_;
}
v_reusejp_1271_:
{
return v___x_1272_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadOptionsOfMonadLift(lean_object* v_m_1275_, lean_object* v_n_1276_, lean_object* v_inst_1277_, lean_object* v_inst_1278_){
_start:
{
lean_object* v___x_1279_; 
v___x_1279_ = l_Lean_instMonadOptionsOfMonadLift___redArg(v_inst_1277_, v_inst_1278_);
return v___x_1279_;
}
}
LEAN_EXPORT lean_object* l_Lean_getBoolOption___redArg___lam__0(lean_object* v_k_1280_, lean_object* v_toPure_1281_, uint8_t v_defValue_1282_, lean_object* v_opts_1283_){
_start:
{
lean_object* v_map_1284_; lean_object* v___x_1285_; 
v_map_1284_ = lean_ctor_get(v_opts_1283_, 0);
v___x_1285_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1284_, v_k_1280_);
if (!lean_is_scalar(v___x_1285_))
{
lean_object* v_val_1288_; 
v_val_1288_ = lean_ctor_get(v___x_1285_, 0);
lean_inc(v_val_1288_);
lean_dec_ref_known(v___x_1285_, 1);
if (lean_obj_tag(v_val_1288_) == 1)
{
uint8_t v_v_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; 
v_v_1289_ = lean_ctor_get_uint8(v_val_1288_, 0);
lean_dec_ref_known(v_val_1288_, 0);
v___x_1290_ = lean_box(v_v_1289_);
v___x_1291_ = lean_apply_2(v_toPure_1281_, lean_box(0), v___x_1290_);
return v___x_1291_;
}
else
{
lean_object* v___x_1292_; lean_object* v___x_1293_; 
lean_dec(v_val_1288_);
v___x_1292_ = lean_box(v_defValue_1282_);
v___x_1293_ = lean_apply_2(v_toPure_1281_, lean_box(0), v___x_1292_);
return v___x_1293_;
}
}
else
{
lean_object* v___x_1286_; lean_object* v___x_1287_; 
v___x_1286_ = lean_box(v_defValue_1282_);
v___x_1287_ = lean_apply_2(v_toPure_1281_, lean_box(0), v___x_1286_);
return v___x_1287_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getBoolOption___redArg___lam__0___boxed(lean_object* v_k_1294_, lean_object* v_toPure_1295_, lean_object* v_defValue_1296_, lean_object* v_opts_1297_){
_start:
{
uint8_t v_defValue_boxed_1298_; lean_object* v_res_1299_; 
v_defValue_boxed_1298_ = lean_unbox(v_defValue_1296_);
v_res_1299_ = l_Lean_getBoolOption___redArg___lam__0(v_k_1294_, v_toPure_1295_, v_defValue_boxed_1298_, v_opts_1297_);
lean_dec_ref(v_opts_1297_);
lean_dec(v_k_1294_);
return v_res_1299_;
}
}
LEAN_EXPORT lean_object* l_Lean_getBoolOption___redArg(lean_object* v_inst_1300_, lean_object* v_inst_1301_, lean_object* v_k_1302_, uint8_t v_defValue_1303_){
_start:
{
lean_object* v_toApplicative_1304_; lean_object* v_toBind_1305_; lean_object* v_getOptions_1306_; lean_object* v_toPure_1307_; lean_object* v___x_1308_; lean_object* v___f_1309_; lean_object* v___x_1310_; 
v_toApplicative_1304_ = lean_ctor_get(v_inst_1300_, 0);
lean_inc_ref(v_toApplicative_1304_);
v_toBind_1305_ = lean_ctor_get(v_inst_1300_, 1);
lean_inc(v_toBind_1305_);
lean_dec_ref(v_inst_1300_);
v_getOptions_1306_ = lean_ctor_get(v_inst_1301_, 0);
lean_inc(v_getOptions_1306_);
lean_dec_ref(v_inst_1301_);
v_toPure_1307_ = lean_ctor_get(v_toApplicative_1304_, 1);
lean_inc(v_toPure_1307_);
lean_dec_ref(v_toApplicative_1304_);
v___x_1308_ = lean_box(v_defValue_1303_);
v___f_1309_ = lean_alloc_closure((void*)(l_Lean_getBoolOption___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_1309_, 0, v_k_1302_);
lean_closure_set(v___f_1309_, 1, v_toPure_1307_);
lean_closure_set(v___f_1309_, 2, v___x_1308_);
v___x_1310_ = lean_apply_4(v_toBind_1305_, lean_box(0), lean_box(0), v_getOptions_1306_, v___f_1309_);
return v___x_1310_;
}
}
LEAN_EXPORT lean_object* l_Lean_getBoolOption___redArg___boxed(lean_object* v_inst_1311_, lean_object* v_inst_1312_, lean_object* v_k_1313_, lean_object* v_defValue_1314_){
_start:
{
uint8_t v_defValue_boxed_1315_; lean_object* v_res_1316_; 
v_defValue_boxed_1315_ = lean_unbox(v_defValue_1314_);
v_res_1316_ = l_Lean_getBoolOption___redArg(v_inst_1311_, v_inst_1312_, v_k_1313_, v_defValue_boxed_1315_);
return v_res_1316_;
}
}
LEAN_EXPORT lean_object* l_Lean_getBoolOption(lean_object* v_m_1317_, lean_object* v_inst_1318_, lean_object* v_inst_1319_, lean_object* v_k_1320_, uint8_t v_defValue_1321_){
_start:
{
lean_object* v___x_1322_; 
v___x_1322_ = l_Lean_getBoolOption___redArg(v_inst_1318_, v_inst_1319_, v_k_1320_, v_defValue_1321_);
return v___x_1322_;
}
}
LEAN_EXPORT lean_object* l_Lean_getBoolOption___boxed(lean_object* v_m_1323_, lean_object* v_inst_1324_, lean_object* v_inst_1325_, lean_object* v_k_1326_, lean_object* v_defValue_1327_){
_start:
{
uint8_t v_defValue_boxed_1328_; lean_object* v_res_1329_; 
v_defValue_boxed_1328_ = lean_unbox(v_defValue_1327_);
v_res_1329_ = l_Lean_getBoolOption(v_m_1323_, v_inst_1324_, v_inst_1325_, v_k_1326_, v_defValue_boxed_1328_);
return v_res_1329_;
}
}
LEAN_EXPORT lean_object* l_Lean_getNatOption___redArg___lam__0(lean_object* v_k_1330_, lean_object* v_toPure_1331_, lean_object* v_defValue_1332_, lean_object* v_opts_1333_){
_start:
{
lean_object* v_map_1334_; lean_object* v___x_1335_; 
v_map_1334_ = lean_ctor_get(v_opts_1333_, 0);
v___x_1335_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1334_, v_k_1330_);
if (!lean_is_scalar(v___x_1335_))
{
lean_object* v_val_1337_; 
v_val_1337_ = lean_ctor_get(v___x_1335_, 0);
lean_inc(v_val_1337_);
lean_dec_ref_known(v___x_1335_, 1);
if (lean_obj_tag(v_val_1337_) == 3)
{
lean_object* v_v_1338_; lean_object* v___x_1339_; 
lean_dec(v_defValue_1332_);
v_v_1338_ = lean_ctor_get(v_val_1337_, 0);
lean_inc(v_v_1338_);
lean_dec_ref_known(v_val_1337_, 1);
v___x_1339_ = lean_apply_2(v_toPure_1331_, lean_box(0), v_v_1338_);
return v___x_1339_;
}
else
{
lean_object* v___x_1340_; 
lean_dec(v_val_1337_);
v___x_1340_ = lean_apply_2(v_toPure_1331_, lean_box(0), v_defValue_1332_);
return v___x_1340_;
}
}
else
{
lean_object* v___x_1336_; 
v___x_1336_ = lean_apply_2(v_toPure_1331_, lean_box(0), v_defValue_1332_);
return v___x_1336_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getNatOption___redArg___lam__0___boxed(lean_object* v_k_1341_, lean_object* v_toPure_1342_, lean_object* v_defValue_1343_, lean_object* v_opts_1344_){
_start:
{
lean_object* v_res_1345_; 
v_res_1345_ = l_Lean_getNatOption___redArg___lam__0(v_k_1341_, v_toPure_1342_, v_defValue_1343_, v_opts_1344_);
lean_dec_ref(v_opts_1344_);
lean_dec(v_k_1341_);
return v_res_1345_;
}
}
LEAN_EXPORT lean_object* l_Lean_getNatOption___redArg(lean_object* v_inst_1346_, lean_object* v_inst_1347_, lean_object* v_k_1348_, lean_object* v_defValue_1349_){
_start:
{
lean_object* v_toApplicative_1350_; lean_object* v_toBind_1351_; lean_object* v_getOptions_1352_; lean_object* v_toPure_1353_; lean_object* v___f_1354_; lean_object* v___x_1355_; 
v_toApplicative_1350_ = lean_ctor_get(v_inst_1346_, 0);
lean_inc_ref(v_toApplicative_1350_);
v_toBind_1351_ = lean_ctor_get(v_inst_1346_, 1);
lean_inc(v_toBind_1351_);
lean_dec_ref(v_inst_1346_);
v_getOptions_1352_ = lean_ctor_get(v_inst_1347_, 0);
lean_inc(v_getOptions_1352_);
lean_dec_ref(v_inst_1347_);
v_toPure_1353_ = lean_ctor_get(v_toApplicative_1350_, 1);
lean_inc(v_toPure_1353_);
lean_dec_ref(v_toApplicative_1350_);
v___f_1354_ = lean_alloc_closure((void*)(l_Lean_getNatOption___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_1354_, 0, v_k_1348_);
lean_closure_set(v___f_1354_, 1, v_toPure_1353_);
lean_closure_set(v___f_1354_, 2, v_defValue_1349_);
v___x_1355_ = lean_apply_4(v_toBind_1351_, lean_box(0), lean_box(0), v_getOptions_1352_, v___f_1354_);
return v___x_1355_;
}
}
LEAN_EXPORT lean_object* l_Lean_getNatOption(lean_object* v_m_1356_, lean_object* v_inst_1357_, lean_object* v_inst_1358_, lean_object* v_k_1359_, lean_object* v_defValue_1360_){
_start:
{
lean_object* v___x_1361_; 
v___x_1361_ = l_Lean_getNatOption___redArg(v_inst_1357_, v_inst_1358_, v_k_1359_, v_defValue_1360_);
return v___x_1361_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadWithOptionsOfMonadFunctor___redArg___lam__0(lean_object* v_inst_1362_, lean_object* v_f_1363_, lean_object* v_00_u03b2_1364_, lean_object* v___y_1365_){
_start:
{
lean_object* v___x_1366_; 
v___x_1366_ = lean_apply_3(v_inst_1362_, lean_box(0), v_f_1363_, v___y_1365_);
return v___x_1366_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadWithOptionsOfMonadFunctor___redArg___lam__1(lean_object* v_inst_1367_, lean_object* v_inst_1368_, lean_object* v_00_u03b1_1369_, lean_object* v_f_1370_, lean_object* v_x_1371_){
_start:
{
lean_object* v___f_1372_; lean_object* v___x_1373_; 
v___f_1372_ = lean_alloc_closure((void*)(l_Lean_instMonadWithOptionsOfMonadFunctor___redArg___lam__0), 4, 2);
lean_closure_set(v___f_1372_, 0, v_inst_1367_);
lean_closure_set(v___f_1372_, 1, v_f_1370_);
v___x_1373_ = lean_apply_3(v_inst_1368_, lean_box(0), v___f_1372_, v_x_1371_);
return v___x_1373_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadWithOptionsOfMonadFunctor___redArg(lean_object* v_inst_1374_, lean_object* v_inst_1375_){
_start:
{
lean_object* v___f_1376_; 
v___f_1376_ = lean_alloc_closure((void*)(l_Lean_instMonadWithOptionsOfMonadFunctor___redArg___lam__1), 5, 2);
lean_closure_set(v___f_1376_, 0, v_inst_1375_);
lean_closure_set(v___f_1376_, 1, v_inst_1374_);
return v___f_1376_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadWithOptionsOfMonadFunctor(lean_object* v_m_1377_, lean_object* v_n_1378_, lean_object* v_inst_1379_, lean_object* v_inst_1380_){
_start:
{
lean_object* v___f_1381_; 
v___f_1381_ = lean_alloc_closure((void*)(l_Lean_instMonadWithOptionsOfMonadFunctor___redArg___lam__1), 5, 2);
lean_closure_set(v___f_1381_, 0, v_inst_1380_);
lean_closure_set(v___f_1381_, 1, v_inst_1379_);
return v___f_1381_;
}
}
LEAN_EXPORT lean_object* l_Lean_withInPattern___redArg___lam__0(lean_object* v___x_1385_, lean_object* v_o_1386_){
_start:
{
lean_object* v___x_1387_; uint8_t v___x_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; 
v___x_1387_ = ((lean_object*)(l_Lean_withInPattern___redArg___lam__0___closed__1));
v___x_1388_ = 1;
v___x_1389_ = lean_box(v___x_1388_);
v___x_1390_ = l_Lean_Options_set___redArg(v___x_1385_, v_o_1386_, v___x_1387_, v___x_1389_);
return v___x_1390_;
}
}
static lean_object* _init_l_Lean_withInPattern___redArg___closed__0(void){
_start:
{
lean_object* v___x_1391_; lean_object* v___f_1392_; 
v___x_1391_ = l_Lean_KVMap_instValueBool;
v___f_1392_ = lean_alloc_closure((void*)(l_Lean_withInPattern___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1392_, 0, v___x_1391_);
return v___f_1392_;
}
}
LEAN_EXPORT lean_object* l_Lean_withInPattern___redArg(lean_object* v_inst_1393_, lean_object* v_x_1394_){
_start:
{
lean_object* v___f_1395_; lean_object* v___x_1396_; 
v___f_1395_ = lean_obj_once(&l_Lean_withInPattern___redArg___closed__0, &l_Lean_withInPattern___redArg___closed__0_once, _init_l_Lean_withInPattern___redArg___closed__0);
v___x_1396_ = lean_apply_3(v_inst_1393_, lean_box(0), v___f_1395_, v_x_1394_);
return v___x_1396_;
}
}
LEAN_EXPORT lean_object* l_Lean_withInPattern(lean_object* v_m_1397_, lean_object* v_00_u03b1_1398_, lean_object* v_inst_1399_, lean_object* v_x_1400_){
_start:
{
lean_object* v___x_1401_; 
v___x_1401_ = l_Lean_withInPattern___redArg(v_inst_1399_, v_x_1400_);
return v___x_1401_;
}
}
LEAN_EXPORT uint8_t l_Lean_Options_getInPattern(lean_object* v_o_1402_){
_start:
{
lean_object* v_map_1403_; lean_object* v___x_1404_; uint8_t v___x_1405_; lean_object* v___x_1406_; 
v_map_1403_ = lean_ctor_get(v_o_1402_, 0);
v___x_1404_ = ((lean_object*)(l_Lean_withInPattern___redArg___lam__0___closed__1));
v___x_1405_ = 0;
v___x_1406_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1403_, v___x_1404_);
if (!lean_is_scalar(v___x_1406_))
{
lean_object* v_val_1407_; 
v_val_1407_ = lean_ctor_get(v___x_1406_, 0);
lean_inc(v_val_1407_);
lean_dec_ref_known(v___x_1406_, 1);
if (lean_obj_tag(v_val_1407_) == 1)
{
uint8_t v_v_1408_; 
v_v_1408_ = lean_ctor_get_uint8(v_val_1407_, 0);
lean_dec_ref_known(v_val_1407_, 0);
return v_v_1408_;
}
else
{
lean_dec(v_val_1407_);
return v___x_1405_;
}
}
else
{
return v___x_1405_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_getInPattern___boxed(lean_object* v_o_1409_){
_start:
{
uint8_t v_res_1410_; lean_object* v_r_1411_; 
v_res_1410_ = l_Lean_Options_getInPattern(v_o_1409_);
lean_dec_ref(v_o_1409_);
v_r_1411_ = lean_box(v_res_1410_);
return v_r_1411_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedOption_default___redArg(lean_object* v_inst_1412_){
_start:
{
lean_object* v___x_1413_; lean_object* v___x_1414_; 
v___x_1413_ = lean_box(0);
v___x_1414_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1414_, 0, v___x_1413_);
lean_ctor_set(v___x_1414_, 1, v_inst_1412_);
return v___x_1414_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedOption_default(lean_object* v_00_u03b1_1415_, lean_object* v_inst_1416_){
_start:
{
lean_object* v___x_1417_; 
v___x_1417_ = l_Lean_instInhabitedOption_default___redArg(v_inst_1416_);
return v___x_1417_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedOption___redArg(lean_object* v_inst_1418_){
_start:
{
lean_object* v___x_1419_; 
v___x_1419_ = l_Lean_instInhabitedOption_default___redArg(v_inst_1418_);
return v___x_1419_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedOption(lean_object* v_a_1420_, lean_object* v_inst_1421_){
_start:
{
lean_object* v___x_1422_; 
v___x_1422_ = l_Lean_instInhabitedOption_default___redArg(v_inst_1421_);
return v___x_1422_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get_x3f___redArg(lean_object* v_inst_1423_, lean_object* v_opts_1424_, lean_object* v_opt_1425_){
_start:
{
lean_object* v_name_1426_; lean_object* v_map_1427_; lean_object* v_ofDataValue_x3f_1428_; lean_object* v___x_1429_; 
v_name_1426_ = lean_ctor_get(v_opt_1425_, 0);
v_map_1427_ = lean_ctor_get(v_opts_1424_, 0);
v_ofDataValue_x3f_1428_ = lean_ctor_get(v_inst_1423_, 1);
lean_inc_ref(v_ofDataValue_x3f_1428_);
lean_dec_ref(v_inst_1423_);
v___x_1429_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1427_, v_name_1426_);
if (!lean_is_scalar(v___x_1429_))
{
lean_object* v_val_1431_; lean_object* v___x_1432_; 
v_val_1431_ = lean_ctor_get(v___x_1429_, 0);
lean_inc(v_val_1431_);
lean_dec_ref_known(v___x_1429_, 1);
v___x_1432_ = lean_apply_1(v_ofDataValue_x3f_1428_, v_val_1431_);
return v___x_1432_;
}
else
{
lean_object* v___x_1430_; 
lean_dec_ref(v_ofDataValue_x3f_1428_);
v___x_1430_ = lean_box(0);
return v___x_1430_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get_x3f___redArg___boxed(lean_object* v_inst_1433_, lean_object* v_opts_1434_, lean_object* v_opt_1435_){
_start:
{
lean_object* v_res_1436_; 
v_res_1436_ = l_Lean_Option_get_x3f___redArg(v_inst_1433_, v_opts_1434_, v_opt_1435_);
lean_dec_ref(v_opt_1435_);
lean_dec_ref(v_opts_1434_);
return v_res_1436_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get_x3f(lean_object* v_00_u03b1_1437_, lean_object* v_inst_1438_, lean_object* v_opts_1439_, lean_object* v_opt_1440_){
_start:
{
lean_object* v___x_1441_; 
v___x_1441_ = l_Lean_Option_get_x3f___redArg(v_inst_1438_, v_opts_1439_, v_opt_1440_);
return v___x_1441_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get_x3f___boxed(lean_object* v_00_u03b1_1442_, lean_object* v_inst_1443_, lean_object* v_opts_1444_, lean_object* v_opt_1445_){
_start:
{
lean_object* v_res_1446_; 
v_res_1446_ = l_Lean_Option_get_x3f(v_00_u03b1_1442_, v_inst_1443_, v_opts_1444_, v_opt_1445_);
lean_dec_ref(v_opt_1445_);
lean_dec_ref(v_opts_1444_);
return v_res_1446_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___redArg(lean_object* v_inst_1447_, lean_object* v_opts_1448_, lean_object* v_opt_1449_){
_start:
{
lean_object* v_name_1450_; lean_object* v_defValue_1451_; lean_object* v_map_1452_; lean_object* v_ofDataValue_x3f_1453_; lean_object* v___x_1454_; 
v_name_1450_ = lean_ctor_get(v_opt_1449_, 0);
v_defValue_1451_ = lean_ctor_get(v_opt_1449_, 1);
v_map_1452_ = lean_ctor_get(v_opts_1448_, 0);
v_ofDataValue_x3f_1453_ = lean_ctor_get(v_inst_1447_, 1);
lean_inc_ref(v_ofDataValue_x3f_1453_);
lean_dec_ref(v_inst_1447_);
v___x_1454_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1452_, v_name_1450_);
if (!lean_is_scalar(v___x_1454_))
{
lean_object* v_val_1455_; lean_object* v___x_1456_; 
v_val_1455_ = lean_ctor_get(v___x_1454_, 0);
lean_inc(v_val_1455_);
lean_dec_ref_known(v___x_1454_, 1);
v___x_1456_ = lean_apply_1(v_ofDataValue_x3f_1453_, v_val_1455_);
if (!lean_is_scalar(v___x_1456_))
{
lean_object* v_val_1457_; 
v_val_1457_ = lean_ctor_get(v___x_1456_, 0);
lean_inc(v_val_1457_);
lean_dec_ref_known(v___x_1456_, 1);
return v_val_1457_;
}
else
{
lean_inc(v_defValue_1451_);
return v_defValue_1451_;
}
}
else
{
lean_dec_ref(v_ofDataValue_x3f_1453_);
lean_inc(v_defValue_1451_);
return v_defValue_1451_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___redArg___boxed(lean_object* v_inst_1458_, lean_object* v_opts_1459_, lean_object* v_opt_1460_){
_start:
{
lean_object* v_res_1461_; 
v_res_1461_ = l_Lean_Option_get___redArg(v_inst_1458_, v_opts_1459_, v_opt_1460_);
lean_dec_ref(v_opt_1460_);
lean_dec_ref(v_opts_1459_);
return v_res_1461_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get(lean_object* v_00_u03b1_1462_, lean_object* v_inst_1463_, lean_object* v_opts_1464_, lean_object* v_opt_1465_){
_start:
{
lean_object* v___x_1466_; 
v___x_1466_ = l_Lean_Option_get___redArg(v_inst_1463_, v_opts_1464_, v_opt_1465_);
return v___x_1466_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___boxed(lean_object* v_00_u03b1_1467_, lean_object* v_inst_1468_, lean_object* v_opts_1469_, lean_object* v_opt_1470_){
_start:
{
lean_object* v_res_1471_; 
v_res_1471_ = l_Lean_Option_get(v_00_u03b1_1467_, v_inst_1468_, v_opts_1469_, v_opt_1470_);
lean_dec_ref(v_opt_1470_);
lean_dec_ref(v_opts_1469_);
return v_res_1471_;
}
}
LEAN_EXPORT uint8_t lean_options_get_bool(lean_object* v_opts_1472_, lean_object* v_name_1473_, uint8_t v_defValue_1474_){
_start:
{
lean_object* v_map_1475_; lean_object* v___x_1476_; 
v_map_1475_ = lean_ctor_get(v_opts_1472_, 0);
v___x_1476_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1475_, v_name_1473_);
if (!lean_is_scalar(v___x_1476_))
{
lean_object* v_val_1477_; 
v_val_1477_ = lean_ctor_get(v___x_1476_, 0);
lean_inc(v_val_1477_);
lean_dec_ref_known(v___x_1476_, 1);
if (lean_obj_tag(v_val_1477_) == 1)
{
uint8_t v_v_1478_; 
v_v_1478_ = lean_ctor_get_uint8(v_val_1477_, 0);
lean_dec_ref_known(v_val_1477_, 0);
return v_v_1478_;
}
else
{
lean_dec(v_val_1477_);
return v_defValue_1474_;
}
}
else
{
return v_defValue_1474_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Options_0__Lean_Option_getBool___boxed(lean_object* v_opts_1479_, lean_object* v_name_1480_, lean_object* v_defValue_1481_){
_start:
{
uint8_t v_defValue_boxed_1482_; uint8_t v_res_1483_; lean_object* v_r_1484_; 
v_defValue_boxed_1482_ = lean_unbox(v_defValue_1481_);
v_res_1483_ = lean_options_get_bool(v_opts_1479_, v_name_1480_, v_defValue_boxed_1482_);
lean_dec(v_name_1480_);
lean_dec_ref(v_opts_1479_);
v_r_1484_ = lean_box(v_res_1483_);
return v_r_1484_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___redArg___lam__0(lean_object* v_inst_1485_, lean_object* v_opt_1486_, lean_object* v_toPure_1487_, lean_object* v_____do__lift_1488_){
_start:
{
lean_object* v___x_1489_; lean_object* v___x_1490_; 
v___x_1489_ = l_Lean_Option_get___redArg(v_inst_1485_, v_____do__lift_1488_, v_opt_1486_);
v___x_1490_ = lean_apply_2(v_toPure_1487_, lean_box(0), v___x_1489_);
return v___x_1490_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___redArg___lam__0___boxed(lean_object* v_inst_1491_, lean_object* v_opt_1492_, lean_object* v_toPure_1493_, lean_object* v_____do__lift_1494_){
_start:
{
lean_object* v_res_1495_; 
v_res_1495_ = l_Lean_Option_getM___redArg___lam__0(v_inst_1491_, v_opt_1492_, v_toPure_1493_, v_____do__lift_1494_);
lean_dec_ref(v_____do__lift_1494_);
lean_dec_ref(v_opt_1492_);
return v_res_1495_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___redArg(lean_object* v_inst_1496_, lean_object* v_inst_1497_, lean_object* v_inst_1498_, lean_object* v_opt_1499_){
_start:
{
lean_object* v_toApplicative_1500_; lean_object* v_toBind_1501_; lean_object* v_getOptions_1502_; lean_object* v_toPure_1503_; lean_object* v___f_1504_; lean_object* v___x_1505_; 
v_toApplicative_1500_ = lean_ctor_get(v_inst_1496_, 0);
lean_inc_ref(v_toApplicative_1500_);
v_toBind_1501_ = lean_ctor_get(v_inst_1496_, 1);
lean_inc(v_toBind_1501_);
lean_dec_ref(v_inst_1496_);
v_getOptions_1502_ = lean_ctor_get(v_inst_1497_, 0);
lean_inc(v_getOptions_1502_);
lean_dec_ref(v_inst_1497_);
v_toPure_1503_ = lean_ctor_get(v_toApplicative_1500_, 1);
lean_inc(v_toPure_1503_);
lean_dec_ref(v_toApplicative_1500_);
v___f_1504_ = lean_alloc_closure((void*)(l_Lean_Option_getM___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_1504_, 0, v_inst_1498_);
lean_closure_set(v___f_1504_, 1, v_opt_1499_);
lean_closure_set(v___f_1504_, 2, v_toPure_1503_);
v___x_1505_ = lean_apply_4(v_toBind_1501_, lean_box(0), lean_box(0), v_getOptions_1502_, v___f_1504_);
return v___x_1505_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM(lean_object* v_m_1506_, lean_object* v_00_u03b1_1507_, lean_object* v_inst_1508_, lean_object* v_inst_1509_, lean_object* v_inst_1510_, lean_object* v_opt_1511_){
_start:
{
lean_object* v___x_1512_; 
v___x_1512_ = l_Lean_Option_getM___redArg(v_inst_1508_, v_inst_1509_, v_inst_1510_, v_opt_1511_);
return v___x_1512_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___redArg(lean_object* v_inst_1513_, lean_object* v_opts_1514_, lean_object* v_opt_1515_, lean_object* v_val_1516_){
_start:
{
lean_object* v_name_1517_; lean_object* v___x_1518_; 
v_name_1517_ = lean_ctor_get(v_opt_1515_, 0);
lean_inc(v_name_1517_);
lean_dec_ref(v_opt_1515_);
v___x_1518_ = l_Lean_Options_set___redArg(v_inst_1513_, v_opts_1514_, v_name_1517_, v_val_1516_);
return v___x_1518_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set(lean_object* v_00_u03b1_1519_, lean_object* v_inst_1520_, lean_object* v_opts_1521_, lean_object* v_opt_1522_, lean_object* v_val_1523_){
_start:
{
lean_object* v___x_1524_; 
v___x_1524_ = l_Lean_Option_set___redArg(v_inst_1520_, v_opts_1521_, v_opt_1522_, v_val_1523_);
return v___x_1524_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00__private_Lean_Data_Options_0__Lean_Option_updateBool_spec__0(lean_object* v_o_1525_, lean_object* v_k_1526_, uint8_t v_v_1527_){
_start:
{
lean_object* v_map_1528_; uint8_t v_hasTrace_1529_; lean_object* v___x_1531_; uint8_t v_isShared_1532_; uint8_t v_isSharedCheck_1543_; 
v_map_1528_ = lean_ctor_get(v_o_1525_, 0);
v_hasTrace_1529_ = lean_ctor_get_uint8(v_o_1525_, sizeof(void*)*1);
v_isSharedCheck_1543_ = !lean_is_exclusive(v_o_1525_);
if (v_isSharedCheck_1543_ == 0)
{
v___x_1531_ = v_o_1525_;
v_isShared_1532_ = v_isSharedCheck_1543_;
goto v_resetjp_1530_;
}
else
{
lean_inc(v_map_1528_);
lean_dec(v_o_1525_);
v___x_1531_ = lean_box(0);
v_isShared_1532_ = v_isSharedCheck_1543_;
goto v_resetjp_1530_;
}
v_resetjp_1530_:
{
lean_object* v___x_1533_; lean_object* v___x_1534_; 
v___x_1533_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_1533_, 0, v_v_1527_);
lean_inc(v_k_1526_);
v___x_1534_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_1526_, v___x_1533_, v_map_1528_);
if (v_hasTrace_1529_ == 0)
{
lean_object* v___x_1535_; uint8_t v___x_1536_; lean_object* v___x_1538_; 
v___x_1535_ = ((lean_object*)(l_Lean_Options_insert___closed__1));
v___x_1536_ = l_Lean_Name_isPrefixOf(v___x_1535_, v_k_1526_);
lean_dec(v_k_1526_);
if (v_isShared_1532_ == 0)
{
lean_ctor_set(v___x_1531_, 0, v___x_1534_);
v___x_1538_ = v___x_1531_;
goto v_reusejp_1537_;
}
else
{
lean_object* v_reuseFailAlloc_1539_; 
v_reuseFailAlloc_1539_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1539_, 0, v___x_1534_);
v___x_1538_ = v_reuseFailAlloc_1539_;
goto v_reusejp_1537_;
}
v_reusejp_1537_:
{
lean_ctor_set_uint8(v___x_1538_, sizeof(void*)*1, v___x_1536_);
return v___x_1538_;
}
}
else
{
lean_object* v___x_1541_; 
lean_dec(v_k_1526_);
if (v_isShared_1532_ == 0)
{
lean_ctor_set(v___x_1531_, 0, v___x_1534_);
v___x_1541_ = v___x_1531_;
goto v_reusejp_1540_;
}
else
{
lean_object* v_reuseFailAlloc_1542_; 
v_reuseFailAlloc_1542_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1542_, 0, v___x_1534_);
lean_ctor_set_uint8(v_reuseFailAlloc_1542_, sizeof(void*)*1, v_hasTrace_1529_);
v___x_1541_ = v_reuseFailAlloc_1542_;
goto v_reusejp_1540_;
}
v_reusejp_1540_:
{
return v___x_1541_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00__private_Lean_Data_Options_0__Lean_Option_updateBool_spec__0___boxed(lean_object* v_o_1544_, lean_object* v_k_1545_, lean_object* v_v_1546_){
_start:
{
uint8_t v_v_boxed_1547_; lean_object* v_res_1548_; 
v_v_boxed_1547_ = lean_unbox(v_v_1546_);
v_res_1548_ = l_Lean_Options_set___at___00__private_Lean_Data_Options_0__Lean_Option_updateBool_spec__0(v_o_1544_, v_k_1545_, v_v_boxed_1547_);
return v_res_1548_;
}
}
LEAN_EXPORT lean_object* lean_options_update_bool(lean_object* v_opts_1549_, lean_object* v_name_1550_, uint8_t v_val_1551_){
_start:
{
lean_object* v___x_1552_; 
v___x_1552_ = l_Lean_Options_set___at___00__private_Lean_Data_Options_0__Lean_Option_updateBool_spec__0(v_opts_1549_, v_name_1550_, v_val_1551_);
return v___x_1552_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Options_0__Lean_Option_updateBool___boxed(lean_object* v_opts_1553_, lean_object* v_name_1554_, lean_object* v_val_1555_){
_start:
{
uint8_t v_val_boxed_1556_; lean_object* v_res_1557_; 
v_val_boxed_1556_ = lean_unbox(v_val_1555_);
v_res_1557_ = lean_options_update_bool(v_opts_1553_, v_name_1554_, v_val_boxed_1556_);
return v_res_1557_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_setIfNotSet___redArg(lean_object* v_inst_1558_, lean_object* v_opts_1559_, lean_object* v_opt_1560_, lean_object* v_val_1561_){
_start:
{
lean_object* v_name_1562_; lean_object* v_map_1563_; uint8_t v___x_1564_; 
v_name_1562_ = lean_ctor_get(v_opt_1560_, 0);
v_map_1563_ = lean_ctor_get(v_opts_1559_, 0);
v___x_1564_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_name_1562_, v_map_1563_);
if (v___x_1564_ == 0)
{
lean_object* v___x_1565_; 
v___x_1565_ = l_Lean_Option_set___redArg(v_inst_1558_, v_opts_1559_, v_opt_1560_, v_val_1561_);
return v___x_1565_;
}
else
{
lean_dec(v_val_1561_);
lean_dec_ref(v_opt_1560_);
lean_dec_ref(v_inst_1558_);
return v_opts_1559_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_setIfNotSet(lean_object* v_00_u03b1_1566_, lean_object* v_inst_1567_, lean_object* v_opts_1568_, lean_object* v_opt_1569_, lean_object* v_val_1570_){
_start:
{
lean_object* v___x_1571_; 
v___x_1571_ = l_Lean_Option_setIfNotSet___redArg(v_inst_1567_, v_opts_1568_, v_opt_1569_, v_val_1570_);
return v___x_1571_;
}
}
static lean_object* _init_l_Lean_Option_register___auto__1(void){
_start:
{
lean_object* v___x_1572_; 
v___x_1572_ = lean_obj_once(&l_Lean_OptionDecl_declName___autoParam___closed__28, &l_Lean_OptionDecl_declName___autoParam___closed__28_once, _init_l_Lean_OptionDecl_declName___autoParam___closed__28);
return v___x_1572_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___redArg(lean_object* v_inst_1573_, lean_object* v_name_1574_, lean_object* v_decl_1575_, lean_object* v_ref_1576_){
_start:
{
lean_object* v_toDataValue_1578_; lean_object* v___x_1580_; uint8_t v_isShared_1581_; uint8_t v_isSharedCheck_1594_; 
v_toDataValue_1578_ = lean_ctor_get(v_inst_1573_, 0);
v_isSharedCheck_1594_ = !lean_is_exclusive(v_inst_1573_);
if (v_isSharedCheck_1594_ == 0)
{
lean_object* v_unused_1595_; 
v_unused_1595_ = lean_ctor_get(v_inst_1573_, 1);
lean_dec(v_unused_1595_);
v___x_1580_ = v_inst_1573_;
v_isShared_1581_ = v_isSharedCheck_1594_;
goto v_resetjp_1579_;
}
else
{
lean_inc(v_toDataValue_1578_);
lean_dec(v_inst_1573_);
v___x_1580_ = lean_box(0);
v_isShared_1581_ = v_isSharedCheck_1594_;
goto v_resetjp_1579_;
}
v_resetjp_1579_:
{
lean_object* v_defValue_1582_; lean_object* v_descr_1583_; lean_object* v_deprecation_x3f_1584_; lean_object* v___x_1585_; lean_object* v___x_1586_; lean_object* v___x_1587_; 
v_defValue_1582_ = lean_ctor_get(v_decl_1575_, 0);
lean_inc_n(v_defValue_1582_, 2);
v_descr_1583_ = lean_ctor_get(v_decl_1575_, 1);
lean_inc_ref(v_descr_1583_);
v_deprecation_x3f_1584_ = lean_ctor_get(v_decl_1575_, 2);
lean_inc(v_deprecation_x3f_1584_);
lean_dec_ref(v_decl_1575_);
v___x_1585_ = lean_apply_1(v_toDataValue_1578_, v_defValue_1582_);
lean_inc_n(v_name_1574_, 2);
v___x_1586_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1586_, 0, v_name_1574_);
lean_ctor_set(v___x_1586_, 1, v_ref_1576_);
lean_ctor_set(v___x_1586_, 2, v___x_1585_);
lean_ctor_set(v___x_1586_, 3, v_descr_1583_);
lean_ctor_set(v___x_1586_, 4, v_deprecation_x3f_1584_);
v___x_1587_ = lean_register_option(v_name_1574_, v___x_1586_);
if (lean_ptr_tag(v___x_1587_) == 0)
{
lean_object* v___x_1589_; 
lean_dec_ref_known(v___x_1587_, 1);
if (v_isShared_1581_ == 0)
{
lean_ctor_set(v___x_1580_, 1, v_defValue_1582_);
lean_ctor_set(v___x_1580_, 0, v_name_1574_);
v___x_1589_ = v___x_1580_;
goto v_reusejp_1588_;
}
else
{
lean_object* v_reuseFailAlloc_1591_; 
v_reuseFailAlloc_1591_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1591_, 0, v_name_1574_);
lean_ctor_set(v_reuseFailAlloc_1591_, 1, v_defValue_1582_);
v___x_1589_ = v_reuseFailAlloc_1591_;
goto v_reusejp_1588_;
}
v_reusejp_1588_:
{
uint8_t v_tag_1590_; 
v_tag_1590_ = 0;
struct lean_results_1 _res = {v___x_1589_, v_tag_1590_};
return _res;
}
}
else
{
lean_object* v_a_1592_; uint8_t v_tag_1593_; 
lean_dec(v_defValue_1582_);
lean_del_object(v___x_1580_);
lean_dec(v_name_1574_);
v_a_1592_ = lean_ctor_get(v___x_1587_, 0);
lean_inc(v_a_1592_);
lean_dec_ref_known(v___x_1587_, 1);
v_tag_1593_ = 1;
struct lean_results_1 _res = {v_a_1592_, v_tag_1593_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___redArg___boxed(lean_object* v_inst_1596_, lean_object* v_name_1597_, lean_object* v_decl_1598_, lean_object* v_ref_1599_, lean_object* v_a_1600_){
_start:
{
lean_object* v_res_1601_; 
{
struct lean_results_1 _res = l_Lean_Option_register___redArg(v_inst_1596_, v_name_1597_, v_decl_1598_, v_ref_1599_);
v_res_1601_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1601_, 0, _res.v0);
}
return v_res_1601_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register(lean_object* v_00_u03b1_1602_, lean_object* v_inst_1603_, lean_object* v_name_1604_, lean_object* v_decl_1605_, lean_object* v_ref_1606_){
_start:
{
return l_Lean_Option_register___redArg(v_inst_1603_, v_name_1604_, v_decl_1605_, v_ref_1606_);
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___boxed(lean_object* v_00_u03b1_1610_, lean_object* v_inst_1611_, lean_object* v_name_1612_, lean_object* v_decl_1613_, lean_object* v_ref_1614_, lean_object* v_a_1615_){
_start:
{
lean_object* v_res_1616_; 
{
struct lean_results_1 _res = l_Lean_Option_register(v_00_u03b1_1610_, v_inst_1611_, v_name_1612_, v_decl_1613_, v_ref_1614_);
v_res_1616_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1616_, 0, _res.v0);
}
return v_res_1616_;
}
}
static lean_object* _init_l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__6(void){
_start:
{
lean_object* v___x_1704_; lean_object* v___x_1705_; 
v___x_1704_ = ((lean_object*)(l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__5));
v___x_1705_ = l_String_toRawSubstring_x27(v___x_1704_);
return v___x_1705_;
}
}
static lean_object* _init_l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__17(void){
_start:
{
lean_object* v___x_1725_; lean_object* v___x_1726_; 
v___x_1725_ = ((lean_object*)(l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__16));
v___x_1726_ = l_String_toRawSubstring_x27(v___x_1725_);
return v___x_1726_;
}
}
static lean_object* _init_l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__29(void){
_start:
{
lean_object* v___x_1753_; 
v___x_1753_ = l_Array_mkArray0___redArg();
return v___x_1753_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1(lean_object* v_x_1754_, lean_object* v_a_1755_, lean_object* v_a_1756_){
_start:
{
lean_object* v___x_1757_; lean_object* v___x_1758_; uint8_t v___x_1759_; 
v___x_1757_ = ((lean_object*)(l_Lean_OptionDecl_declName___autoParam___closed__0));
v___x_1758_ = ((lean_object*)(l_Lean_Option_registerBuiltinOption___closed__2));
lean_inc(v_x_1754_);
v___x_1759_ = l_Lean_Syntax_isOfKind(v_x_1754_, v___x_1758_);
if (v___x_1759_ == 0)
{
lean_object* v___x_1760_; lean_object* v___x_1761_; 
lean_dec(v_x_1754_);
v___x_1760_ = lean_box(1);
v___x_1761_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1761_, 0, v___x_1760_);
lean_ctor_set(v___x_1761_, 1, v_a_1756_);
return v___x_1761_;
}
else
{
lean_object* v___x_1762_; lean_object* v___x_1763_; lean_object* v___x_1764_; lean_object* v___x_1765_; lean_object* v___x_1766_; lean_object* v_name_1767_; lean_object* v___x_1768_; lean_object* v___x_1769_; lean_object* v___x_1770_; lean_object* v___x_1771_; lean_object* v___y_1773_; lean_object* v___y_1774_; lean_object* v___y_1775_; lean_object* v___y_1776_; lean_object* v___y_1777_; lean_object* v___y_1778_; lean_object* v___y_1779_; lean_object* v___y_1780_; lean_object* v___y_1781_; lean_object* v___y_1782_; lean_object* v___y_1783_; lean_object* v___y_1784_; lean_object* v___y_1785_; lean_object* v___y_1795_; lean_object* v___y_1796_; lean_object* v___y_1797_; lean_object* v___y_1798_; lean_object* v___y_1799_; lean_object* v___y_1800_; lean_object* v___y_1801_; lean_object* v___y_1802_; lean_object* v___y_1803_; lean_object* v___y_1804_; lean_object* v___y_1805_; lean_object* v___y_1806_; lean_object* v___y_1861_; lean_object* v___y_1862_; lean_object* v___y_1863_; lean_object* v___y_1864_; lean_object* v___y_1865_; lean_object* v___y_1866_; lean_object* v___y_1867_; lean_object* v___y_1868_; lean_object* v___y_1869_; lean_object* v___y_1870_; lean_object* v___y_1871_; lean_object* v___y_1879_; lean_object* v___y_1880_; lean_object* v___y_1896_; lean_object* v___x_1907_; 
v___x_1762_ = lean_unsigned_to_nat(0u);
v___x_1763_ = l_Lean_Syntax_getArg(v_x_1754_, v___x_1762_);
v___x_1764_ = lean_unsigned_to_nat(1u);
v___x_1765_ = l_Lean_Syntax_getArg(v_x_1754_, v___x_1764_);
v___x_1766_ = lean_unsigned_to_nat(3u);
v_name_1767_ = l_Lean_Syntax_getArg(v_x_1754_, v___x_1766_);
v___x_1768_ = lean_unsigned_to_nat(5u);
v___x_1769_ = l_Lean_Syntax_getArg(v_x_1754_, v___x_1768_);
v___x_1770_ = lean_unsigned_to_nat(7u);
v___x_1771_ = l_Lean_Syntax_getArg(v_x_1754_, v___x_1770_);
lean_dec(v_x_1754_);
v___x_1907_ = l_Lean_Syntax_getOptional_x3f(v___x_1765_);
lean_dec(v___x_1765_);
if (!lean_is_scalar(v___x_1907_))
{
lean_object* v_val_1909_; lean_object* v___x_1911_; uint8_t v_isShared_1912_; uint8_t v_isSharedCheck_1916_; 
v_val_1909_ = lean_ctor_get(v___x_1907_, 0);
v_isSharedCheck_1916_ = !lean_is_exclusive(v___x_1907_);
if (v_isSharedCheck_1916_ == 0)
{
v___x_1911_ = v___x_1907_;
v_isShared_1912_ = v_isSharedCheck_1916_;
goto v_resetjp_1910_;
}
else
{
lean_inc(v_val_1909_);
lean_dec(v___x_1907_);
v___x_1911_ = lean_box(0);
v_isShared_1912_ = v_isSharedCheck_1916_;
goto v_resetjp_1910_;
}
v_resetjp_1910_:
{
lean_object* v___x_1914_; 
if (v_isShared_1912_ == 0)
{
v___x_1914_ = v___x_1911_;
goto v_reusejp_1913_;
}
else
{
lean_object* v_reuseFailAlloc_1915_; 
v_reuseFailAlloc_1915_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1915_, 0, v_val_1909_);
v___x_1914_ = v_reuseFailAlloc_1915_;
goto v_reusejp_1913_;
}
v_reusejp_1913_:
{
v___y_1896_ = v___x_1914_;
goto v___jp_1895_;
}
}
}
else
{
lean_object* v___x_1908_; 
v___x_1908_ = lean_box(0);
v___y_1896_ = v___x_1908_;
goto v___jp_1895_;
}
v___jp_1772_:
{
lean_object* v___x_1786_; lean_object* v___x_1787_; lean_object* v___x_1788_; lean_object* v___x_1789_; lean_object* v___x_1790_; lean_object* v___x_1791_; lean_object* v___x_1792_; lean_object* v___x_1793_; 
lean_inc_n(v___y_1780_, 2);
lean_inc_n(v___y_1784_, 6);
v___x_1786_ = l_Lean_Syntax_node2(v___y_1784_, v___y_1780_, v___y_1785_, v___x_1771_);
v___x_1787_ = l_Lean_Syntax_node2(v___y_1784_, v___y_1778_, v___y_1779_, v___x_1786_);
v___x_1788_ = l_Lean_Syntax_node1(v___y_1784_, v___y_1774_, v___x_1787_);
v___x_1789_ = l_Lean_Syntax_node2(v___y_1784_, v___y_1783_, v___x_1788_, v___y_1782_);
v___x_1790_ = l_Lean_Syntax_node1(v___y_1784_, v___y_1780_, v___x_1789_);
v___x_1791_ = l_Lean_Syntax_node1(v___y_1784_, v___y_1776_, v___x_1790_);
lean_inc(v___y_1773_);
v___x_1792_ = l_Lean_Syntax_node4(v___y_1784_, v___y_1773_, v___y_1781_, v___y_1775_, v___y_1777_, v___x_1791_);
v___x_1793_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1793_, 0, v___x_1792_);
lean_ctor_set(v___x_1793_, 1, v_a_1756_);
return v___x_1793_;
}
v___jp_1794_:
{
lean_object* v___x_1807_; lean_object* v___x_1808_; lean_object* v___x_1809_; lean_object* v___x_1810_; lean_object* v___x_1811_; lean_object* v___x_1812_; lean_object* v___x_1813_; lean_object* v___x_1814_; lean_object* v___x_1815_; lean_object* v___x_1816_; lean_object* v___x_1817_; lean_object* v___x_1818_; lean_object* v___x_1819_; lean_object* v___x_1820_; lean_object* v___x_1821_; lean_object* v___x_1822_; lean_object* v___x_1823_; lean_object* v___x_1824_; lean_object* v___x_1825_; lean_object* v___x_1826_; lean_object* v___x_1827_; lean_object* v___x_1828_; lean_object* v___x_1829_; lean_object* v___x_1830_; lean_object* v___x_1831_; lean_object* v___x_1832_; lean_object* v___x_1833_; lean_object* v___x_1834_; lean_object* v___x_1835_; lean_object* v___x_1836_; lean_object* v___x_1837_; lean_object* v___x_1838_; lean_object* v___x_1839_; lean_object* v___x_1840_; lean_object* v___x_1841_; lean_object* v___x_1842_; lean_object* v___x_1843_; lean_object* v___x_1844_; lean_object* v___x_1845_; lean_object* v___x_1846_; 
lean_inc_ref(v___y_1801_);
v___x_1807_ = l_Array_append___redArg(v___y_1801_, v___y_1806_);
lean_dec_ref(v___y_1806_);
lean_inc_n(v___y_1798_, 3);
lean_inc_n(v___y_1800_, 12);
v___x_1808_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1808_, 0, v___y_1800_);
lean_ctor_set(v___x_1808_, 1, v___y_1798_);
lean_ctor_set(v___x_1808_, 2, v___x_1807_);
lean_inc_n(v___y_1799_, 5);
lean_inc(v___y_1805_);
v___x_1809_ = l_Lean_Syntax_node7(v___y_1800_, v___y_1805_, v___y_1804_, v___y_1799_, v___x_1808_, v___y_1799_, v___y_1799_, v___y_1799_, v___y_1799_);
v___x_1810_ = ((lean_object*)(l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__0));
lean_inc_ref(v___y_1796_);
lean_inc_ref_n(v___y_1803_, 6);
v___x_1811_ = l_Lean_Name_mkStr4(v___x_1757_, v___y_1803_, v___y_1796_, v___x_1810_);
v___x_1812_ = ((lean_object*)(l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__1));
v___x_1813_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1813_, 0, v___y_1800_);
lean_ctor_set(v___x_1813_, 1, v___x_1812_);
v___x_1814_ = l_Lean_Syntax_node1(v___y_1800_, v___x_1811_, v___x_1813_);
v___x_1815_ = ((lean_object*)(l_Lean_OptionDecl_declName___autoParam___closed__14));
v___x_1816_ = ((lean_object*)(l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__2));
v___x_1817_ = l_Lean_Name_mkStr4(v___x_1757_, v___y_1803_, v___x_1815_, v___x_1816_);
v___x_1818_ = ((lean_object*)(l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__3));
v___x_1819_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1819_, 0, v___y_1800_);
lean_ctor_set(v___x_1819_, 1, v___x_1818_);
v___x_1820_ = ((lean_object*)(l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__4));
v___x_1821_ = l_Lean_Name_mkStr4(v___x_1757_, v___y_1803_, v___x_1815_, v___x_1820_);
v___x_1822_ = lean_obj_once(&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__6, &l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__6_once, _init_l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__6);
v___x_1823_ = ((lean_object*)(l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__7));
lean_inc_n(v___y_1797_, 2);
lean_inc_n(v___y_1802_, 2);
v___x_1824_ = l_Lean_addMacroScope(v___y_1802_, v___x_1823_, v___y_1797_);
v___x_1825_ = lean_box(0);
v___x_1826_ = ((lean_object*)(l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__11));
v___x_1827_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1827_, 0, v___y_1800_);
lean_ctor_set(v___x_1827_, 1, v___x_1822_);
lean_ctor_set(v___x_1827_, 2, v___x_1824_);
lean_ctor_set(v___x_1827_, 3, v___x_1826_);
v___x_1828_ = l_Lean_Syntax_node1(v___y_1800_, v___y_1798_, v___x_1769_);
lean_inc(v___x_1821_);
v___x_1829_ = l_Lean_Syntax_node2(v___y_1800_, v___x_1821_, v___x_1827_, v___x_1828_);
v___x_1830_ = l_Lean_Syntax_node2(v___y_1800_, v___x_1817_, v___x_1819_, v___x_1829_);
v___x_1831_ = ((lean_object*)(l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__12));
v___x_1832_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1832_, 0, v___y_1800_);
lean_ctor_set(v___x_1832_, 1, v___x_1831_);
lean_inc(v_name_1767_);
v___x_1833_ = l_Lean_Syntax_node3(v___y_1800_, v___y_1798_, v_name_1767_, v___x_1830_, v___x_1832_);
v___x_1834_ = ((lean_object*)(l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__13));
v___x_1835_ = l_Lean_Name_mkStr4(v___x_1757_, v___y_1803_, v___x_1815_, v___x_1834_);
v___x_1836_ = ((lean_object*)(l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__14));
v___x_1837_ = l_Lean_Name_mkStr4(v___x_1757_, v___y_1803_, v___x_1815_, v___x_1836_);
v___x_1838_ = ((lean_object*)(l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__15));
v___x_1839_ = l_Lean_Name_mkStr4(v___x_1757_, v___y_1803_, v___x_1815_, v___x_1838_);
v___x_1840_ = lean_obj_once(&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__17, &l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__17_once, _init_l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__17);
v___x_1841_ = ((lean_object*)(l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__19));
v___x_1842_ = l_Lean_addMacroScope(v___y_1802_, v___x_1841_, v___y_1797_);
v___x_1843_ = ((lean_object*)(l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__21));
v___x_1844_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1844_, 0, v___y_1800_);
lean_ctor_set(v___x_1844_, 1, v___x_1840_);
lean_ctor_set(v___x_1844_, 2, v___x_1842_);
lean_ctor_set(v___x_1844_, 3, v___x_1843_);
v___x_1845_ = l_Lean_TSyntax_getId(v_name_1767_);
lean_dec(v_name_1767_);
lean_inc(v___x_1845_);
v___x_1846_ = l___private_Init_Meta_Defs_0__Lean_getEscapedNameParts_x3f(v___x_1825_, v___x_1845_);
if (!lean_is_scalar(v___x_1846_))
{
lean_object* v_val_1848_; lean_object* v___x_1849_; lean_object* v___x_1850_; lean_object* v___x_1851_; lean_object* v___x_1852_; lean_object* v___x_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; lean_object* v___x_1856_; lean_object* v___x_1857_; lean_object* v___x_1858_; lean_object* v___x_1859_; 
lean_dec(v___x_1845_);
v_val_1848_ = lean_ctor_get(v___x_1846_, 0);
lean_inc(v_val_1848_);
lean_dec_ref_known(v___x_1846_, 1);
v___x_1849_ = ((lean_object*)(l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__22));
lean_inc_ref(v___y_1803_);
v___x_1850_ = l_Lean_Name_mkStr4(v___x_1757_, v___y_1803_, v___x_1815_, v___x_1849_);
v___x_1851_ = ((lean_object*)(l_Lean_getOptionDecl___closed__1));
v___x_1852_ = ((lean_object*)(l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__23));
v___x_1853_ = lean_string_intercalate(v___x_1852_, v_val_1848_);
v___x_1854_ = lean_string_append(v___x_1851_, v___x_1853_);
lean_dec_ref(v___x_1853_);
v___x_1855_ = lean_box(2);
v___x_1856_ = l_Lean_Syntax_mkNameLit(v___x_1854_, v___x_1855_);
v___x_1857_ = lean_mk_empty_array_with_capacity(v___x_1764_);
v___x_1858_ = lean_array_push(v___x_1857_, v___x_1856_);
v___x_1859_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1859_, 0, v___x_1855_);
lean_ctor_set(v___x_1859_, 1, v___x_1850_);
lean_ctor_set(v___x_1859_, 2, v___x_1858_);
v___y_1773_ = v___y_1795_;
v___y_1774_ = v___x_1839_;
v___y_1775_ = v___x_1814_;
v___y_1776_ = v___x_1835_;
v___y_1777_ = v___x_1833_;
v___y_1778_ = v___x_1821_;
v___y_1779_ = v___x_1844_;
v___y_1780_ = v___y_1798_;
v___y_1781_ = v___x_1809_;
v___y_1782_ = v___y_1799_;
v___y_1783_ = v___x_1837_;
v___y_1784_ = v___y_1800_;
v___y_1785_ = v___x_1859_;
goto v___jp_1772_;
}
else
{
lean_object* v___x_1847_; 
v___x_1847_ = l_Lean_quoteNameMk(v___x_1845_);
v___y_1773_ = v___y_1795_;
v___y_1774_ = v___x_1839_;
v___y_1775_ = v___x_1814_;
v___y_1776_ = v___x_1835_;
v___y_1777_ = v___x_1833_;
v___y_1778_ = v___x_1821_;
v___y_1779_ = v___x_1844_;
v___y_1780_ = v___y_1798_;
v___y_1781_ = v___x_1809_;
v___y_1782_ = v___y_1799_;
v___y_1783_ = v___x_1837_;
v___y_1784_ = v___y_1800_;
v___y_1785_ = v___x_1847_;
goto v___jp_1772_;
}
}
v___jp_1860_:
{
lean_object* v___x_1872_; lean_object* v___x_1873_; lean_object* v___x_1874_; 
lean_inc_ref_n(v___y_1867_, 2);
v___x_1872_ = l_Array_append___redArg(v___y_1867_, v___y_1871_);
lean_dec_ref(v___y_1871_);
lean_inc_n(v___y_1864_, 2);
lean_inc_n(v___y_1866_, 2);
v___x_1873_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1873_, 0, v___y_1866_);
lean_ctor_set(v___x_1873_, 1, v___y_1864_);
lean_ctor_set(v___x_1873_, 2, v___x_1872_);
v___x_1874_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1874_, 0, v___y_1866_);
lean_ctor_set(v___x_1874_, 1, v___y_1864_);
lean_ctor_set(v___x_1874_, 2, v___y_1867_);
if (lean_obj_tag(v___y_1865_) == 1)
{
lean_object* v_val_1875_; lean_object* v___x_1876_; 
v_val_1875_ = lean_ctor_get(v___y_1865_, 0);
lean_inc(v_val_1875_);
lean_dec_ref_known(v___y_1865_, 1);
v___x_1876_ = l_Array_mkArray1___redArg(v_val_1875_);
v___y_1795_ = v___y_1861_;
v___y_1796_ = v___y_1862_;
v___y_1797_ = v___y_1863_;
v___y_1798_ = v___y_1864_;
v___y_1799_ = v___x_1874_;
v___y_1800_ = v___y_1866_;
v___y_1801_ = v___y_1867_;
v___y_1802_ = v___y_1869_;
v___y_1803_ = v___y_1868_;
v___y_1804_ = v___x_1873_;
v___y_1805_ = v___y_1870_;
v___y_1806_ = v___x_1876_;
goto v___jp_1794_;
}
else
{
lean_object* v___x_1877_; 
lean_dec(v___y_1865_);
v___x_1877_ = ((lean_object*)(l_Lean_OptionDecl_declName___autoParam___closed__5));
v___y_1795_ = v___y_1861_;
v___y_1796_ = v___y_1862_;
v___y_1797_ = v___y_1863_;
v___y_1798_ = v___y_1864_;
v___y_1799_ = v___x_1874_;
v___y_1800_ = v___y_1866_;
v___y_1801_ = v___y_1867_;
v___y_1802_ = v___y_1869_;
v___y_1803_ = v___y_1868_;
v___y_1804_ = v___x_1873_;
v___y_1805_ = v___y_1870_;
v___y_1806_ = v___x_1877_;
goto v___jp_1794_;
}
}
v___jp_1878_:
{
lean_object* v_quotContext_1881_; lean_object* v_currMacroScope_1882_; lean_object* v_ref_1883_; uint8_t v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; lean_object* v___x_1887_; lean_object* v___x_1888_; lean_object* v___x_1889_; lean_object* v___x_1890_; lean_object* v___x_1891_; 
v_quotContext_1881_ = lean_ctor_get(v_a_1755_, 1);
v_currMacroScope_1882_ = lean_ctor_get(v_a_1755_, 2);
v_ref_1883_ = lean_ctor_get(v_a_1755_, 5);
v___x_1884_ = 0;
v___x_1885_ = l_Lean_SourceInfo_fromRef(v_ref_1883_, v___x_1884_);
v___x_1886_ = ((lean_object*)(l_Lean_OptionDecl_declName___autoParam___closed__1));
v___x_1887_ = ((lean_object*)(l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__24));
v___x_1888_ = ((lean_object*)(l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__26));
v___x_1889_ = ((lean_object*)(l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__28));
v___x_1890_ = ((lean_object*)(l_Lean_OptionDecl_declName___autoParam___closed__9));
v___x_1891_ = lean_obj_once(&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__29, &l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__29_once, _init_l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__29);
if (lean_obj_tag(v___y_1880_) == 1)
{
lean_object* v_val_1892_; lean_object* v___x_1893_; 
v_val_1892_ = lean_ctor_get(v___y_1880_, 0);
lean_inc(v_val_1892_);
lean_dec_ref_known(v___y_1880_, 1);
v___x_1893_ = l_Array_mkArray1___redArg(v_val_1892_);
v___y_1861_ = v___x_1888_;
v___y_1862_ = v___x_1887_;
v___y_1863_ = v_currMacroScope_1882_;
v___y_1864_ = v___x_1890_;
v___y_1865_ = v___y_1879_;
v___y_1866_ = v___x_1885_;
v___y_1867_ = v___x_1891_;
v___y_1868_ = v___x_1886_;
v___y_1869_ = v_quotContext_1881_;
v___y_1870_ = v___x_1889_;
v___y_1871_ = v___x_1893_;
goto v___jp_1860_;
}
else
{
lean_object* v___x_1894_; 
lean_dec(v___y_1880_);
v___x_1894_ = ((lean_object*)(l_Lean_OptionDecl_declName___autoParam___closed__5));
v___y_1861_ = v___x_1888_;
v___y_1862_ = v___x_1887_;
v___y_1863_ = v_currMacroScope_1882_;
v___y_1864_ = v___x_1890_;
v___y_1865_ = v___y_1879_;
v___y_1866_ = v___x_1885_;
v___y_1867_ = v___x_1891_;
v___y_1868_ = v___x_1886_;
v___y_1869_ = v_quotContext_1881_;
v___y_1870_ = v___x_1889_;
v___y_1871_ = v___x_1894_;
goto v___jp_1860_;
}
}
v___jp_1895_:
{
lean_object* v___x_1897_; 
v___x_1897_ = l_Lean_Syntax_getOptional_x3f(v___x_1763_);
lean_dec(v___x_1763_);
if (!lean_is_scalar(v___x_1897_))
{
lean_object* v_val_1899_; lean_object* v___x_1901_; uint8_t v_isShared_1902_; uint8_t v_isSharedCheck_1906_; 
v_val_1899_ = lean_ctor_get(v___x_1897_, 0);
v_isSharedCheck_1906_ = !lean_is_exclusive(v___x_1897_);
if (v_isSharedCheck_1906_ == 0)
{
v___x_1901_ = v___x_1897_;
v_isShared_1902_ = v_isSharedCheck_1906_;
goto v_resetjp_1900_;
}
else
{
lean_inc(v_val_1899_);
lean_dec(v___x_1897_);
v___x_1901_ = lean_box(0);
v_isShared_1902_ = v_isSharedCheck_1906_;
goto v_resetjp_1900_;
}
v_resetjp_1900_:
{
lean_object* v___x_1904_; 
if (v_isShared_1902_ == 0)
{
v___x_1904_ = v___x_1901_;
goto v_reusejp_1903_;
}
else
{
lean_object* v_reuseFailAlloc_1905_; 
v_reuseFailAlloc_1905_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1905_, 0, v_val_1899_);
v___x_1904_ = v_reuseFailAlloc_1905_;
goto v_reusejp_1903_;
}
v_reusejp_1903_:
{
v___y_1879_ = v___y_1896_;
v___y_1880_ = v___x_1904_;
goto v___jp_1878_;
}
}
}
else
{
lean_object* v___x_1898_; 
v___x_1898_ = lean_box(0);
v___y_1879_ = v___y_1896_;
v___y_1880_ = v___x_1898_;
goto v___jp_1878_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___boxed(lean_object* v_x_1917_, lean_object* v_a_1918_, lean_object* v_a_1919_){
_start:
{
lean_object* v_res_1920_; 
v_res_1920_ = l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1(v_x_1917_, v_a_1918_, v_a_1919_);
lean_dec_ref(v_a_1918_);
return v_res_1920_;
}
}
static lean_object* _init_l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__10(void){
_start:
{
lean_object* v___x_1944_; lean_object* v___x_1945_; 
v___x_1944_ = ((lean_object*)(l_Lean_instInhabitedOptionDeprecation_default___closed__0));
v___x_1945_ = l_String_toRawSubstring_x27(v___x_1944_);
return v___x_1945_;
}
}
static lean_object* _init_l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__14(void){
_start:
{
lean_object* v___x_1955_; lean_object* v___x_1956_; 
v___x_1955_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__13));
v___x_1956_ = l_String_toRawSubstring_x27(v___x_1955_);
return v___x_1956_;
}
}
static lean_object* _init_l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__30(void){
_start:
{
lean_object* v___x_1994_; lean_object* v___x_1995_; 
v___x_1994_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__29));
v___x_1995_ = l_String_toRawSubstring_x27(v___x_1994_);
return v___x_1995_;
}
}
static lean_object* _init_l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__36(void){
_start:
{
lean_object* v___x_2006_; lean_object* v___x_2007_; 
v___x_2006_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__35));
v___x_2007_ = l_String_toRawSubstring_x27(v___x_2006_);
return v___x_2007_;
}
}
static lean_object* _init_l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__42(void){
_start:
{
lean_object* v___x_2020_; lean_object* v___x_2021_; 
v___x_2020_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__41));
v___x_2021_ = l_String_toRawSubstring_x27(v___x_2020_);
return v___x_2021_;
}
}
static lean_object* _init_l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__46(void){
_start:
{
lean_object* v___x_2026_; lean_object* v___x_2027_; 
v___x_2026_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__45));
v___x_2027_ = l_String_toRawSubstring_x27(v___x_2026_);
return v___x_2027_;
}
}
static lean_object* _init_l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__49(void){
_start:
{
lean_object* v___x_2031_; lean_object* v___x_2032_; 
v___x_2031_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__48));
v___x_2032_ = l_String_toRawSubstring_x27(v___x_2031_);
return v___x_2032_;
}
}
static lean_object* _init_l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__55(void){
_start:
{
lean_object* v___x_2043_; lean_object* v___x_2044_; 
v___x_2043_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__54));
v___x_2044_ = l_String_toRawSubstring_x27(v___x_2043_);
return v___x_2044_;
}
}
static lean_object* _init_l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__67(void){
_start:
{
lean_object* v___x_2075_; lean_object* v___x_2076_; 
v___x_2075_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__66));
v___x_2076_ = l_String_toRawSubstring_x27(v___x_2075_);
return v___x_2076_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation(lean_object* v_attr_2097_, lean_object* v_type_2098_, lean_object* v_decl_2099_, lean_object* v_a_2100_, lean_object* v_a_2101_){
_start:
{
lean_object* v___y_2103_; lean_object* v___y_2104_; lean_object* v_newName_2105_; lean_object* v_quotContext_2106_; lean_object* v_currMacroScope_2107_; lean_object* v_ref_2108_; lean_object* v___y_2109_; lean_object* v___y_2208_; lean_object* v___y_2209_; lean_object* v_text_2210_; lean_object* v___y_2211_; lean_object* v___y_2212_; lean_object* v___y_2263_; lean_object* v___y_2264_; lean_object* v_since_2265_; lean_object* v___y_2266_; lean_object* v___y_2267_; lean_object* v___y_2294_; lean_object* v___y_2295_; lean_object* v___y_2296_; lean_object* v___y_2297_; lean_object* v___y_2298_; lean_object* v___x_2313_; uint8_t v___x_2314_; 
v___x_2313_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__76));
lean_inc(v_attr_2097_);
v___x_2314_ = l_Lean_Syntax_isOfKind(v_attr_2097_, v___x_2313_);
if (v___x_2314_ == 0)
{
lean_object* v___x_2315_; 
lean_dec(v_type_2098_);
lean_dec(v_attr_2097_);
v___x_2315_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2315_, 0, v_decl_2099_);
lean_ctor_set(v___x_2315_, 1, v_a_2101_);
return v___x_2315_;
}
else
{
lean_object* v___x_2316_; lean_object* v___x_2317_; lean_object* v___y_2319_; lean_object* v_text_x3f_2320_; lean_object* v___y_2321_; lean_object* v___y_2322_; lean_object* v_id_x3f_2329_; lean_object* v___y_2330_; lean_object* v___y_2331_; lean_object* v___x_2340_; uint8_t v___x_2341_; 
v___x_2316_ = lean_unsigned_to_nat(0u);
v___x_2317_ = lean_unsigned_to_nat(1u);
v___x_2340_ = l_Lean_Syntax_getArg(v_attr_2097_, v___x_2317_);
v___x_2341_ = l_Lean_Syntax_isNone(v___x_2340_);
if (v___x_2341_ == 0)
{
uint8_t v___x_2342_; 
lean_inc(v___x_2340_);
v___x_2342_ = l_Lean_Syntax_matchesNull(v___x_2340_, v___x_2317_);
if (v___x_2342_ == 0)
{
lean_object* v___x_2343_; 
lean_dec(v___x_2340_);
lean_dec(v_type_2098_);
lean_dec(v_attr_2097_);
v___x_2343_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2343_, 0, v_decl_2099_);
lean_ctor_set(v___x_2343_, 1, v_a_2101_);
return v___x_2343_;
}
else
{
lean_object* v_id_x3f_2344_; lean_object* v___x_2345_; 
v_id_x3f_2344_ = l_Lean_Syntax_getArg(v___x_2340_, v___x_2316_);
lean_dec(v___x_2340_);
v___x_2345_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2345_, 0, v_id_x3f_2344_);
v_id_x3f_2329_ = v___x_2345_;
v___y_2330_ = v_a_2100_;
v___y_2331_ = v_a_2101_;
goto v___jp_2328_;
}
}
else
{
lean_object* v___x_2346_; 
lean_dec(v___x_2340_);
v___x_2346_ = lean_box(0);
v_id_x3f_2329_ = v___x_2346_;
v___y_2330_ = v_a_2100_;
v___y_2331_ = v_a_2101_;
goto v___jp_2328_;
}
v___jp_2318_:
{
lean_object* v___x_2323_; lean_object* v___x_2324_; uint8_t v___x_2325_; 
v___x_2323_ = lean_unsigned_to_nat(3u);
v___x_2324_ = l_Lean_Syntax_getArg(v_attr_2097_, v___x_2323_);
v___x_2325_ = l_Lean_Syntax_isNone(v___x_2324_);
if (v___x_2325_ == 0)
{
uint8_t v___x_2326_; 
v___x_2326_ = l_Lean_Syntax_matchesNull(v___x_2324_, v___x_2317_);
if (v___x_2326_ == 0)
{
lean_object* v___x_2327_; 
lean_dec(v_text_x3f_2320_);
lean_dec(v___y_2319_);
lean_dec(v_type_2098_);
lean_dec(v_attr_2097_);
v___x_2327_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2327_, 0, v_decl_2099_);
lean_ctor_set(v___x_2327_, 1, v___y_2322_);
return v___x_2327_;
}
else
{
v___y_2294_ = v___y_2319_;
v___y_2295_ = v___x_2323_;
v___y_2296_ = v_text_x3f_2320_;
v___y_2297_ = v___y_2321_;
v___y_2298_ = v___y_2322_;
goto v___jp_2293_;
}
}
else
{
lean_dec(v___x_2324_);
v___y_2294_ = v___y_2319_;
v___y_2295_ = v___x_2323_;
v___y_2296_ = v_text_x3f_2320_;
v___y_2297_ = v___y_2321_;
v___y_2298_ = v___y_2322_;
goto v___jp_2293_;
}
}
v___jp_2328_:
{
lean_object* v___x_2332_; lean_object* v___x_2333_; uint8_t v___x_2334_; 
v___x_2332_ = lean_unsigned_to_nat(2u);
v___x_2333_ = l_Lean_Syntax_getArg(v_attr_2097_, v___x_2332_);
v___x_2334_ = l_Lean_Syntax_isNone(v___x_2333_);
if (v___x_2334_ == 0)
{
uint8_t v___x_2335_; 
lean_inc(v___x_2333_);
v___x_2335_ = l_Lean_Syntax_matchesNull(v___x_2333_, v___x_2317_);
if (v___x_2335_ == 0)
{
lean_object* v___x_2336_; 
lean_dec(v___x_2333_);
lean_dec(v_id_x3f_2329_);
lean_dec(v_type_2098_);
lean_dec(v_attr_2097_);
v___x_2336_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2336_, 0, v_decl_2099_);
lean_ctor_set(v___x_2336_, 1, v___y_2331_);
return v___x_2336_;
}
else
{
lean_object* v_text_x3f_2337_; lean_object* v___x_2338_; 
v_text_x3f_2337_ = l_Lean_Syntax_getArg(v___x_2333_, v___x_2316_);
lean_dec(v___x_2333_);
v___x_2338_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2338_, 0, v_text_x3f_2337_);
v___y_2319_ = v_id_x3f_2329_;
v_text_x3f_2320_ = v___x_2338_;
v___y_2321_ = v___y_2330_;
v___y_2322_ = v___y_2331_;
goto v___jp_2318_;
}
}
else
{
lean_object* v___x_2339_; 
lean_dec(v___x_2333_);
v___x_2339_ = lean_box(0);
v___y_2319_ = v_id_x3f_2329_;
v_text_x3f_2320_ = v___x_2339_;
v___y_2321_ = v___y_2330_;
v___y_2322_ = v___y_2331_;
goto v___jp_2318_;
}
}
}
v___jp_2102_:
{
uint8_t v___x_2110_; lean_object* v___x_2111_; lean_object* v___x_2112_; lean_object* v___x_2113_; lean_object* v___x_2114_; lean_object* v___x_2115_; lean_object* v___x_2116_; lean_object* v___x_2117_; lean_object* v___x_2118_; lean_object* v___x_2119_; lean_object* v___x_2120_; lean_object* v___x_2121_; lean_object* v___x_2122_; lean_object* v___x_2123_; lean_object* v___x_2124_; lean_object* v___x_2125_; lean_object* v___x_2126_; lean_object* v___x_2127_; lean_object* v___x_2128_; lean_object* v___x_2129_; lean_object* v___x_2130_; lean_object* v___x_2131_; lean_object* v___x_2132_; lean_object* v___x_2133_; lean_object* v___x_2134_; lean_object* v___x_2135_; lean_object* v___x_2136_; lean_object* v___x_2137_; lean_object* v___x_2138_; lean_object* v___x_2139_; lean_object* v___x_2140_; lean_object* v___x_2141_; lean_object* v___x_2142_; lean_object* v___x_2143_; lean_object* v___x_2144_; lean_object* v___x_2145_; lean_object* v___x_2146_; lean_object* v___x_2147_; lean_object* v___x_2148_; lean_object* v___x_2149_; lean_object* v___x_2150_; lean_object* v___x_2151_; lean_object* v___x_2152_; lean_object* v___x_2153_; lean_object* v___x_2154_; lean_object* v___x_2155_; lean_object* v___x_2156_; lean_object* v___x_2157_; lean_object* v___x_2158_; lean_object* v___x_2159_; lean_object* v___x_2160_; lean_object* v___x_2161_; lean_object* v___x_2162_; lean_object* v___x_2163_; lean_object* v___x_2164_; lean_object* v___x_2165_; lean_object* v___x_2166_; lean_object* v___x_2167_; lean_object* v___x_2168_; lean_object* v___x_2169_; lean_object* v___x_2170_; lean_object* v___x_2171_; lean_object* v___x_2172_; lean_object* v___x_2173_; lean_object* v___x_2174_; lean_object* v___x_2175_; lean_object* v___x_2176_; lean_object* v___x_2177_; lean_object* v___x_2178_; lean_object* v___x_2179_; lean_object* v___x_2180_; lean_object* v___x_2181_; lean_object* v___x_2182_; lean_object* v___x_2183_; lean_object* v___x_2184_; lean_object* v___x_2185_; lean_object* v___x_2186_; lean_object* v___x_2187_; lean_object* v___x_2188_; lean_object* v___x_2189_; lean_object* v___x_2190_; lean_object* v___x_2191_; lean_object* v___x_2192_; lean_object* v___x_2193_; lean_object* v___x_2194_; lean_object* v___x_2195_; lean_object* v___x_2196_; lean_object* v___x_2197_; lean_object* v___x_2198_; lean_object* v___x_2199_; lean_object* v___x_2200_; lean_object* v___x_2201_; lean_object* v___x_2202_; lean_object* v___x_2203_; lean_object* v___x_2204_; lean_object* v___x_2205_; lean_object* v___x_2206_; 
v___x_2110_ = 0;
v___x_2111_ = l_Lean_SourceInfo_fromRef(v_ref_2108_, v___x_2110_);
v___x_2112_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__1));
v___x_2113_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__2));
lean_inc_n(v___x_2111_, 48);
v___x_2114_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2114_, 0, v___x_2111_);
lean_ctor_set(v___x_2114_, 1, v___x_2113_);
v___x_2115_ = ((lean_object*)(l_Lean_OptionDecl_declName___autoParam___closed__9));
v___x_2116_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__4));
v___x_2117_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__6));
v___x_2118_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__7));
v___x_2119_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2119_, 0, v___x_2111_);
lean_ctor_set(v___x_2119_, 1, v___x_2118_);
v___x_2120_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__9));
v___x_2121_ = lean_obj_once(&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__10, &l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__10_once, _init_l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__10);
v___x_2122_ = lean_box(0);
lean_inc_n(v_currMacroScope_2107_, 6);
lean_inc_n(v_quotContext_2106_, 6);
v___x_2123_ = l_Lean_addMacroScope(v_quotContext_2106_, v___x_2122_, v_currMacroScope_2107_);
v___x_2124_ = lean_box(0);
v___x_2125_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__11));
v___x_2126_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2126_, 0, v___x_2111_);
lean_ctor_set(v___x_2126_, 1, v___x_2121_);
lean_ctor_set(v___x_2126_, 2, v___x_2123_);
lean_ctor_set(v___x_2126_, 3, v___x_2125_);
v___x_2127_ = l_Lean_Syntax_node1(v___x_2111_, v___x_2120_, v___x_2126_);
v___x_2128_ = l_Lean_Syntax_node2(v___x_2111_, v___x_2117_, v___x_2119_, v___x_2127_);
v___x_2129_ = ((lean_object*)(l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__3));
v___x_2130_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2130_, 0, v___x_2111_);
lean_ctor_set(v___x_2130_, 1, v___x_2129_);
v___x_2131_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__12));
v___x_2132_ = lean_obj_once(&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__14, &l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__14_once, _init_l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__14);
v___x_2133_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__16));
v___x_2134_ = l_Lean_addMacroScope(v_quotContext_2106_, v___x_2133_, v_currMacroScope_2107_);
v___x_2135_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__20));
v___x_2136_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2136_, 0, v___x_2111_);
lean_ctor_set(v___x_2136_, 1, v___x_2132_);
lean_ctor_set(v___x_2136_, 2, v___x_2134_);
lean_ctor_set(v___x_2136_, 3, v___x_2135_);
v___x_2137_ = l_Lean_Syntax_node1(v___x_2111_, v___x_2115_, v_type_2098_);
v___x_2138_ = l_Lean_Syntax_node2(v___x_2111_, v___x_2131_, v___x_2136_, v___x_2137_);
v___x_2139_ = l_Lean_Syntax_node1(v___x_2111_, v___x_2115_, v___x_2138_);
v___x_2140_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__21));
v___x_2141_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2141_, 0, v___x_2111_);
lean_ctor_set(v___x_2141_, 1, v___x_2140_);
v___x_2142_ = l_Lean_Syntax_node5(v___x_2111_, v___x_2116_, v___x_2128_, v_decl_2099_, v___x_2130_, v___x_2139_, v___x_2141_);
v___x_2143_ = l_Lean_Syntax_node1(v___x_2111_, v___x_2115_, v___x_2142_);
v___x_2144_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__22));
v___x_2145_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2145_, 0, v___x_2111_);
lean_ctor_set(v___x_2145_, 1, v___x_2144_);
v___x_2146_ = l_Lean_Syntax_node2(v___x_2111_, v___x_2115_, v___x_2143_, v___x_2145_);
v___x_2147_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__24));
v___x_2148_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__26));
v___x_2149_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__28));
v___x_2150_ = lean_obj_once(&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__30, &l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__30_once, _init_l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__30);
v___x_2151_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__31));
v___x_2152_ = l_Lean_addMacroScope(v_quotContext_2106_, v___x_2151_, v_currMacroScope_2107_);
v___x_2153_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2153_, 0, v___x_2111_);
lean_ctor_set(v___x_2153_, 1, v___x_2150_);
lean_ctor_set(v___x_2153_, 2, v___x_2152_);
lean_ctor_set(v___x_2153_, 3, v___x_2124_);
v___x_2154_ = lean_obj_once(&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__29, &l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__29_once, _init_l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__29);
v___x_2155_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2155_, 0, v___x_2111_);
lean_ctor_set(v___x_2155_, 1, v___x_2115_);
lean_ctor_set(v___x_2155_, 2, v___x_2154_);
lean_inc_ref_n(v___x_2155_, 19);
v___x_2156_ = l_Lean_Syntax_node2(v___x_2111_, v___x_2149_, v___x_2153_, v___x_2155_);
v___x_2157_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__33));
v___x_2158_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__34));
v___x_2159_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2159_, 0, v___x_2111_);
lean_ctor_set(v___x_2159_, 1, v___x_2158_);
v___x_2160_ = lean_obj_once(&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__36, &l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__36_once, _init_l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__36);
v___x_2161_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__37));
v___x_2162_ = l_Lean_addMacroScope(v_quotContext_2106_, v___x_2161_, v_currMacroScope_2107_);
v___x_2163_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__40));
v___x_2164_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2164_, 0, v___x_2111_);
lean_ctor_set(v___x_2164_, 1, v___x_2160_);
lean_ctor_set(v___x_2164_, 2, v___x_2162_);
lean_ctor_set(v___x_2164_, 3, v___x_2163_);
v___x_2165_ = lean_obj_once(&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__42, &l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__42_once, _init_l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__42);
v___x_2166_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__43));
v___x_2167_ = l_Lean_addMacroScope(v_quotContext_2106_, v___x_2166_, v_currMacroScope_2107_);
v___x_2168_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2168_, 0, v___x_2111_);
lean_ctor_set(v___x_2168_, 1, v___x_2165_);
lean_ctor_set(v___x_2168_, 2, v___x_2167_);
lean_ctor_set(v___x_2168_, 3, v___x_2124_);
v___x_2169_ = l_Lean_Syntax_node2(v___x_2111_, v___x_2149_, v___x_2168_, v___x_2155_);
lean_inc_ref_n(v___x_2159_, 3);
v___x_2170_ = l_Lean_Syntax_node3(v___x_2111_, v___x_2157_, v___x_2159_, v___x_2155_, v___y_2103_);
v___x_2171_ = l_Lean_Syntax_node3(v___x_2111_, v___x_2115_, v___x_2155_, v___x_2155_, v___x_2170_);
v___x_2172_ = l_Lean_Syntax_node2(v___x_2111_, v___x_2148_, v___x_2169_, v___x_2171_);
v___x_2173_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__44));
v___x_2174_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2174_, 0, v___x_2111_);
lean_ctor_set(v___x_2174_, 1, v___x_2173_);
v___x_2175_ = lean_obj_once(&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__46, &l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__46_once, _init_l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__46);
v___x_2176_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__47));
v___x_2177_ = l_Lean_addMacroScope(v_quotContext_2106_, v___x_2176_, v_currMacroScope_2107_);
v___x_2178_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2178_, 0, v___x_2111_);
lean_ctor_set(v___x_2178_, 1, v___x_2175_);
lean_ctor_set(v___x_2178_, 2, v___x_2177_);
lean_ctor_set(v___x_2178_, 3, v___x_2124_);
v___x_2179_ = l_Lean_Syntax_node2(v___x_2111_, v___x_2149_, v___x_2178_, v___x_2155_);
v___x_2180_ = l_Lean_Syntax_node3(v___x_2111_, v___x_2157_, v___x_2159_, v___x_2155_, v___y_2104_);
v___x_2181_ = l_Lean_Syntax_node3(v___x_2111_, v___x_2115_, v___x_2155_, v___x_2155_, v___x_2180_);
v___x_2182_ = l_Lean_Syntax_node2(v___x_2111_, v___x_2148_, v___x_2179_, v___x_2181_);
v___x_2183_ = lean_obj_once(&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__49, &l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__49_once, _init_l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__49);
v___x_2184_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__50));
v___x_2185_ = l_Lean_addMacroScope(v_quotContext_2106_, v___x_2184_, v_currMacroScope_2107_);
v___x_2186_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2186_, 0, v___x_2111_);
lean_ctor_set(v___x_2186_, 1, v___x_2183_);
lean_ctor_set(v___x_2186_, 2, v___x_2185_);
lean_ctor_set(v___x_2186_, 3, v___x_2124_);
v___x_2187_ = l_Lean_Syntax_node2(v___x_2111_, v___x_2149_, v___x_2186_, v___x_2155_);
v___x_2188_ = l_Lean_Syntax_node3(v___x_2111_, v___x_2157_, v___x_2159_, v___x_2155_, v_newName_2105_);
v___x_2189_ = l_Lean_Syntax_node3(v___x_2111_, v___x_2115_, v___x_2155_, v___x_2155_, v___x_2188_);
v___x_2190_ = l_Lean_Syntax_node2(v___x_2111_, v___x_2148_, v___x_2187_, v___x_2189_);
lean_inc_ref(v___x_2174_);
v___x_2191_ = l_Lean_Syntax_node5(v___x_2111_, v___x_2115_, v___x_2172_, v___x_2174_, v___x_2182_, v___x_2174_, v___x_2190_);
v___x_2192_ = l_Lean_Syntax_node1(v___x_2111_, v___x_2147_, v___x_2191_);
v___x_2193_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__52));
v___x_2194_ = l_Lean_Syntax_node1(v___x_2111_, v___x_2193_, v___x_2155_);
v___x_2195_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__53));
v___x_2196_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2196_, 0, v___x_2111_);
lean_ctor_set(v___x_2196_, 1, v___x_2195_);
lean_inc_ref(v___x_2196_);
lean_inc(v___x_2194_);
lean_inc_ref(v___x_2114_);
v___x_2197_ = l_Lean_Syntax_node6(v___x_2111_, v___x_2112_, v___x_2114_, v___x_2155_, v___x_2192_, v___x_2194_, v___x_2155_, v___x_2196_);
v___x_2198_ = l_Lean_Syntax_node1(v___x_2111_, v___x_2115_, v___x_2197_);
v___x_2199_ = l_Lean_Syntax_node2(v___x_2111_, v___x_2131_, v___x_2164_, v___x_2198_);
v___x_2200_ = l_Lean_Syntax_node3(v___x_2111_, v___x_2157_, v___x_2159_, v___x_2155_, v___x_2199_);
v___x_2201_ = l_Lean_Syntax_node3(v___x_2111_, v___x_2115_, v___x_2155_, v___x_2155_, v___x_2200_);
v___x_2202_ = l_Lean_Syntax_node2(v___x_2111_, v___x_2148_, v___x_2156_, v___x_2201_);
v___x_2203_ = l_Lean_Syntax_node1(v___x_2111_, v___x_2115_, v___x_2202_);
v___x_2204_ = l_Lean_Syntax_node1(v___x_2111_, v___x_2147_, v___x_2203_);
v___x_2205_ = l_Lean_Syntax_node6(v___x_2111_, v___x_2112_, v___x_2114_, v___x_2146_, v___x_2204_, v___x_2194_, v___x_2155_, v___x_2196_);
v___x_2206_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2206_, 0, v___x_2205_);
lean_ctor_set(v___x_2206_, 1, v___y_2109_);
return v___x_2206_;
}
v___jp_2207_:
{
if (!lean_is_scalar(v___y_2208_))
{
lean_object* v_val_2223_; lean_object* v_quotContext_2224_; lean_object* v_currMacroScope_2225_; lean_object* v_ref_2226_; uint8_t v___x_2227_; lean_object* v___x_2228_; lean_object* v___x_2229_; lean_object* v___x_2230_; lean_object* v___x_2231_; lean_object* v___x_2232_; lean_object* v___x_2233_; lean_object* v___x_2234_; lean_object* v___x_2235_; lean_object* v___x_2236_; lean_object* v___x_2237_; lean_object* v___x_2238_; lean_object* v___x_2239_; lean_object* v___x_2240_; lean_object* v___x_2241_; lean_object* v___x_2242_; lean_object* v___x_2243_; lean_object* v___x_2244_; lean_object* v___x_2245_; lean_object* v___x_2246_; lean_object* v___x_2247_; lean_object* v___x_2248_; lean_object* v___x_2249_; lean_object* v___x_2250_; lean_object* v___x_2251_; lean_object* v___x_2252_; lean_object* v___x_2253_; lean_object* v___x_2254_; lean_object* v___x_2255_; lean_object* v___x_2256_; lean_object* v___x_2257_; lean_object* v___x_2258_; lean_object* v___x_2259_; lean_object* v___x_2260_; lean_object* v___x_2261_; 
v_val_2223_ = lean_ctor_get(v___y_2208_, 0);
lean_inc(v_val_2223_);
lean_dec_ref_known(v___y_2208_, 1);
v_quotContext_2224_ = lean_ctor_get(v___y_2211_, 1);
v_currMacroScope_2225_ = lean_ctor_get(v___y_2211_, 2);
v_ref_2226_ = lean_ctor_get(v___y_2211_, 5);
v___x_2227_ = 0;
v___x_2228_ = l_Lean_SourceInfo_fromRef(v_ref_2226_, v___x_2227_);
v___x_2229_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__12));
v___x_2230_ = lean_obj_once(&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__36, &l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__36_once, _init_l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__36);
v___x_2231_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__37));
lean_inc_n(v_currMacroScope_2225_, 4);
lean_inc_n(v_quotContext_2224_, 4);
v___x_2232_ = l_Lean_addMacroScope(v_quotContext_2224_, v___x_2231_, v_currMacroScope_2225_);
v___x_2233_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__61));
lean_inc_n(v___x_2228_, 11);
v___x_2234_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2234_, 0, v___x_2228_);
lean_ctor_set(v___x_2234_, 1, v___x_2230_);
lean_ctor_set(v___x_2234_, 2, v___x_2232_);
lean_ctor_set(v___x_2234_, 3, v___x_2233_);
v___x_2235_ = ((lean_object*)(l_Lean_OptionDecl_declName___autoParam___closed__9));
v___x_2236_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__63));
v___x_2237_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__65));
v___x_2238_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__6));
v___x_2239_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__7));
v___x_2240_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2240_, 0, v___x_2228_);
lean_ctor_set(v___x_2240_, 1, v___x_2239_);
v___x_2241_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__9));
v___x_2242_ = lean_obj_once(&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__10, &l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__10_once, _init_l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__10);
v___x_2243_ = lean_box(0);
v___x_2244_ = l_Lean_addMacroScope(v_quotContext_2224_, v___x_2243_, v_currMacroScope_2225_);
v___x_2245_ = ((lean_object*)(l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__10));
v___x_2246_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2246_, 0, v___x_2228_);
lean_ctor_set(v___x_2246_, 1, v___x_2242_);
lean_ctor_set(v___x_2246_, 2, v___x_2244_);
lean_ctor_set(v___x_2246_, 3, v___x_2245_);
v___x_2247_ = l_Lean_Syntax_node1(v___x_2228_, v___x_2241_, v___x_2246_);
v___x_2248_ = l_Lean_Syntax_node2(v___x_2228_, v___x_2238_, v___x_2240_, v___x_2247_);
v___x_2249_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__21));
v___x_2250_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2250_, 0, v___x_2228_);
lean_ctor_set(v___x_2250_, 1, v___x_2249_);
v___x_2251_ = l_Lean_Syntax_node3(v___x_2228_, v___x_2237_, v___x_2248_, v_val_2223_, v___x_2250_);
v___x_2252_ = ((lean_object*)(l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__23));
v___x_2253_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2253_, 0, v___x_2228_);
lean_ctor_set(v___x_2253_, 1, v___x_2252_);
v___x_2254_ = lean_obj_once(&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__67, &l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__67_once, _init_l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__67);
v___x_2255_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__68));
v___x_2256_ = l_Lean_addMacroScope(v_quotContext_2224_, v___x_2255_, v_currMacroScope_2225_);
v___x_2257_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__71));
v___x_2258_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2258_, 0, v___x_2228_);
lean_ctor_set(v___x_2258_, 1, v___x_2254_);
lean_ctor_set(v___x_2258_, 2, v___x_2256_);
lean_ctor_set(v___x_2258_, 3, v___x_2257_);
v___x_2259_ = l_Lean_Syntax_node3(v___x_2228_, v___x_2236_, v___x_2251_, v___x_2253_, v___x_2258_);
v___x_2260_ = l_Lean_Syntax_node1(v___x_2228_, v___x_2235_, v___x_2259_);
v___x_2261_ = l_Lean_Syntax_node2(v___x_2228_, v___x_2229_, v___x_2234_, v___x_2260_);
v___y_2103_ = v___y_2209_;
v___y_2104_ = v_text_2210_;
v_newName_2105_ = v___x_2261_;
v_quotContext_2106_ = v_quotContext_2224_;
v_currMacroScope_2107_ = v_currMacroScope_2225_;
v_ref_2108_ = v_ref_2226_;
v___y_2109_ = v___y_2212_;
goto v___jp_2102_;
}
else
{
lean_object* v_quotContext_2213_; lean_object* v_currMacroScope_2214_; lean_object* v_ref_2215_; uint8_t v___x_2216_; lean_object* v___x_2217_; lean_object* v___x_2218_; lean_object* v___x_2219_; lean_object* v___x_2220_; lean_object* v___x_2221_; lean_object* v___x_2222_; 
v_quotContext_2213_ = lean_ctor_get(v___y_2211_, 1);
v_currMacroScope_2214_ = lean_ctor_get(v___y_2211_, 2);
v_ref_2215_ = lean_ctor_get(v___y_2211_, 5);
v___x_2216_ = 0;
v___x_2217_ = l_Lean_SourceInfo_fromRef(v_ref_2215_, v___x_2216_);
v___x_2218_ = lean_obj_once(&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__55, &l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__55_once, _init_l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__55);
v___x_2219_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__56));
lean_inc_n(v_currMacroScope_2214_, 2);
lean_inc_n(v_quotContext_2213_, 2);
v___x_2220_ = l_Lean_addMacroScope(v_quotContext_2213_, v___x_2219_, v_currMacroScope_2214_);
v___x_2221_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__59));
v___x_2222_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2222_, 0, v___x_2217_);
lean_ctor_set(v___x_2222_, 1, v___x_2218_);
lean_ctor_set(v___x_2222_, 2, v___x_2220_);
lean_ctor_set(v___x_2222_, 3, v___x_2221_);
v___y_2103_ = v___y_2209_;
v___y_2104_ = v_text_2210_;
v_newName_2105_ = v___x_2222_;
v_quotContext_2106_ = v_quotContext_2213_;
v_currMacroScope_2107_ = v_currMacroScope_2214_;
v_ref_2108_ = v_ref_2215_;
v___y_2109_ = v___y_2212_;
goto v___jp_2102_;
}
}
v___jp_2262_:
{
if (!lean_is_scalar(v___y_2264_))
{
lean_object* v_val_2278_; lean_object* v_quotContext_2279_; lean_object* v_currMacroScope_2280_; lean_object* v_ref_2281_; uint8_t v___x_2282_; lean_object* v___x_2283_; lean_object* v___x_2284_; lean_object* v___x_2285_; lean_object* v___x_2286_; lean_object* v___x_2287_; lean_object* v___x_2288_; lean_object* v___x_2289_; lean_object* v___x_2290_; lean_object* v___x_2291_; lean_object* v___x_2292_; 
v_val_2278_ = lean_ctor_get(v___y_2264_, 0);
lean_inc(v_val_2278_);
lean_dec_ref_known(v___y_2264_, 1);
v_quotContext_2279_ = lean_ctor_get(v___y_2266_, 1);
v_currMacroScope_2280_ = lean_ctor_get(v___y_2266_, 2);
v_ref_2281_ = lean_ctor_get(v___y_2266_, 5);
v___x_2282_ = 0;
v___x_2283_ = l_Lean_SourceInfo_fromRef(v_ref_2281_, v___x_2282_);
v___x_2284_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__12));
v___x_2285_ = lean_obj_once(&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__36, &l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__36_once, _init_l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__36);
v___x_2286_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__37));
lean_inc(v_currMacroScope_2280_);
lean_inc(v_quotContext_2279_);
v___x_2287_ = l_Lean_addMacroScope(v_quotContext_2279_, v___x_2286_, v_currMacroScope_2280_);
v___x_2288_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__61));
lean_inc_n(v___x_2283_, 2);
v___x_2289_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2289_, 0, v___x_2283_);
lean_ctor_set(v___x_2289_, 1, v___x_2285_);
lean_ctor_set(v___x_2289_, 2, v___x_2287_);
lean_ctor_set(v___x_2289_, 3, v___x_2288_);
v___x_2290_ = ((lean_object*)(l_Lean_OptionDecl_declName___autoParam___closed__9));
v___x_2291_ = l_Lean_Syntax_node1(v___x_2283_, v___x_2290_, v_val_2278_);
v___x_2292_ = l_Lean_Syntax_node2(v___x_2283_, v___x_2284_, v___x_2289_, v___x_2291_);
v___y_2208_ = v___y_2263_;
v___y_2209_ = v_since_2265_;
v_text_2210_ = v___x_2292_;
v___y_2211_ = v___y_2266_;
v___y_2212_ = v___y_2267_;
goto v___jp_2207_;
}
else
{
lean_object* v_quotContext_2268_; lean_object* v_currMacroScope_2269_; lean_object* v_ref_2270_; uint8_t v___x_2271_; lean_object* v___x_2272_; lean_object* v___x_2273_; lean_object* v___x_2274_; lean_object* v___x_2275_; lean_object* v___x_2276_; lean_object* v___x_2277_; 
v_quotContext_2268_ = lean_ctor_get(v___y_2266_, 1);
v_currMacroScope_2269_ = lean_ctor_get(v___y_2266_, 2);
v_ref_2270_ = lean_ctor_get(v___y_2266_, 5);
v___x_2271_ = 0;
v___x_2272_ = l_Lean_SourceInfo_fromRef(v_ref_2270_, v___x_2271_);
v___x_2273_ = lean_obj_once(&l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__55, &l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__55_once, _init_l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__55);
v___x_2274_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__56));
lean_inc(v_currMacroScope_2269_);
lean_inc(v_quotContext_2268_);
v___x_2275_ = l_Lean_addMacroScope(v_quotContext_2268_, v___x_2274_, v_currMacroScope_2269_);
v___x_2276_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__59));
v___x_2277_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2277_, 0, v___x_2272_);
lean_ctor_set(v___x_2277_, 1, v___x_2273_);
lean_ctor_set(v___x_2277_, 2, v___x_2275_);
lean_ctor_set(v___x_2277_, 3, v___x_2276_);
v___y_2208_ = v___y_2263_;
v___y_2209_ = v_since_2265_;
v_text_2210_ = v___x_2277_;
v___y_2211_ = v___y_2266_;
v___y_2212_ = v___y_2267_;
goto v___jp_2207_;
}
}
v___jp_2293_:
{
lean_object* v___x_2299_; lean_object* v___x_2300_; uint8_t v___x_2301_; 
v___x_2299_ = lean_unsigned_to_nat(4u);
v___x_2300_ = l_Lean_Syntax_getArg(v_attr_2097_, v___x_2299_);
lean_dec(v_attr_2097_);
v___x_2301_ = l_Lean_Syntax_isNone(v___x_2300_);
if (v___x_2301_ == 0)
{
lean_object* v___x_2302_; uint8_t v___x_2303_; 
v___x_2302_ = lean_unsigned_to_nat(5u);
lean_inc(v___x_2300_);
v___x_2303_ = l_Lean_Syntax_matchesNull(v___x_2300_, v___x_2302_);
if (v___x_2303_ == 0)
{
lean_object* v___x_2304_; 
lean_dec(v___x_2300_);
lean_dec(v___y_2296_);
lean_dec(v___y_2294_);
lean_dec(v_type_2098_);
v___x_2304_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2304_, 0, v_decl_2099_);
lean_ctor_set(v___x_2304_, 1, v___y_2298_);
return v___x_2304_;
}
else
{
lean_object* v___x_2305_; 
v___x_2305_ = l_Lean_Syntax_getArg(v___x_2300_, v___y_2295_);
lean_dec(v___x_2300_);
v___y_2263_ = v___y_2294_;
v___y_2264_ = v___y_2296_;
v_since_2265_ = v___x_2305_;
v___y_2266_ = v___y_2297_;
v___y_2267_ = v___y_2298_;
goto v___jp_2262_;
}
}
else
{
lean_object* v_ref_2306_; uint8_t v___x_2307_; lean_object* v___x_2308_; lean_object* v___x_2309_; lean_object* v___x_2310_; lean_object* v___x_2311_; lean_object* v___x_2312_; 
lean_dec(v___x_2300_);
v_ref_2306_ = lean_ctor_get(v___y_2297_, 5);
v___x_2307_ = 0;
v___x_2308_ = l_Lean_SourceInfo_fromRef(v_ref_2306_, v___x_2307_);
v___x_2309_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__73));
v___x_2310_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__74));
lean_inc(v___x_2308_);
v___x_2311_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2311_, 0, v___x_2308_);
lean_ctor_set(v___x_2311_, 1, v___x_2310_);
v___x_2312_ = l_Lean_Syntax_node1(v___x_2308_, v___x_2309_, v___x_2311_);
v___y_2263_ = v___y_2294_;
v___y_2264_ = v___y_2296_;
v_since_2265_ = v___x_2312_;
v___y_2266_ = v___y_2297_;
v___y_2267_ = v___y_2298_;
goto v___jp_2262_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___boxed(lean_object* v_attr_2347_, lean_object* v_type_2348_, lean_object* v_decl_2349_, lean_object* v_a_2350_, lean_object* v_a_2351_){
_start:
{
lean_object* v_res_2352_; 
v_res_2352_ = l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation(v_attr_2347_, v_type_2348_, v_decl_2349_, v_a_2350_, v_a_2351_);
lean_dec_ref(v_a_2350_);
return v_res_2352_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerOption__1___lam__0(lean_object* v_x_2394_){
_start:
{
lean_object* v___x_2395_; lean_object* v___x_2396_; uint8_t v___x_2397_; 
v___x_2395_ = l_Lean_Syntax_getId(v_x_2394_);
v___x_2396_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__31));
v___x_2397_ = lean_name_eq(v___x_2395_, v___x_2396_);
lean_dec(v___x_2395_);
return v___x_2397_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerOption__1___lam__0___boxed(lean_object* v_x_2398_){
_start:
{
uint8_t v_res_2399_; lean_object* v_r_2400_; 
v_res_2399_ = l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerOption__1___lam__0(v_x_2398_);
lean_dec(v_x_2398_);
v_r_2400_ = lean_box(v_res_2399_);
return v_r_2400_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerOption__1___lam__1(lean_object* v___x_2401_, lean_object* v_x_2402_){
_start:
{
lean_object* v___x_2403_; lean_object* v___x_2404_; uint8_t v___x_2405_; 
v___x_2403_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation___closed__75));
v___x_2404_ = l_Lean_Name_mkStr2(v___x_2401_, v___x_2403_);
v___x_2405_ = l_Lean_Syntax_isOfKind(v_x_2402_, v___x_2404_);
lean_dec(v___x_2404_);
return v___x_2405_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerOption__1___lam__1___boxed(lean_object* v___x_2406_, lean_object* v_x_2407_){
_start:
{
uint8_t v_res_2408_; lean_object* v_r_2409_; 
v_res_2408_ = l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerOption__1___lam__1(v___x_2406_, v_x_2407_);
v_r_2409_ = lean_box(v_res_2408_);
return v_r_2409_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerOption__1___lam__2(lean_object* v___x_2410_, lean_object* v___x_2411_, lean_object* v___x_2412_, lean_object* v___x_2413_, lean_object* v_type_2414_, lean_object* v_name_2415_, lean_object* v___x_2416_, lean_object* v_decl_2417_, lean_object* v___y_2418_, lean_object* v___y_2419_){
_start:
{
lean_object* v_quotContext_2420_; lean_object* v_currMacroScope_2421_; lean_object* v_ref_2422_; uint8_t v___x_2423_; lean_object* v___x_2424_; lean_object* v___x_2425_; lean_object* v___x_2426_; lean_object* v___x_2427_; lean_object* v___x_2428_; lean_object* v___x_2429_; lean_object* v___x_2430_; lean_object* v___x_2431_; lean_object* v___x_2432_; lean_object* v___x_2433_; lean_object* v___x_2434_; lean_object* v___x_2435_; lean_object* v___x_2436_; lean_object* v___x_2437_; lean_object* v___x_2438_; lean_object* v___x_2439_; lean_object* v___x_2440_; lean_object* v___x_2441_; lean_object* v___x_2442_; lean_object* v___x_2443_; lean_object* v___x_2444_; lean_object* v___x_2445_; lean_object* v___x_2446_; lean_object* v___x_2447_; lean_object* v___x_2448_; lean_object* v___x_2449_; lean_object* v___x_2450_; lean_object* v___x_2451_; lean_object* v___x_2452_; lean_object* v___x_2453_; lean_object* v___x_2454_; lean_object* v___x_2455_; lean_object* v___x_2456_; lean_object* v___x_2457_; lean_object* v___x_2458_; lean_object* v___x_2459_; lean_object* v___x_2460_; lean_object* v___x_2461_; lean_object* v___x_2462_; lean_object* v___x_2463_; lean_object* v___x_2464_; lean_object* v___x_2465_; lean_object* v___x_2466_; lean_object* v___y_2468_; lean_object* v___x_2479_; lean_object* v___x_2480_; 
v_quotContext_2420_ = lean_ctor_get(v___y_2418_, 1);
v_currMacroScope_2421_ = lean_ctor_get(v___y_2418_, 2);
v_ref_2422_ = lean_ctor_get(v___y_2418_, 5);
v___x_2423_ = 0;
v___x_2424_ = l_Lean_SourceInfo_fromRef(v_ref_2422_, v___x_2423_);
v___x_2425_ = ((lean_object*)(l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__25));
lean_inc_ref(v___x_2412_);
lean_inc_ref_n(v___x_2411_, 7);
lean_inc_ref_n(v___x_2410_, 9);
v___x_2426_ = l_Lean_Name_mkStr4(v___x_2410_, v___x_2411_, v___x_2412_, v___x_2425_);
v___x_2427_ = ((lean_object*)(l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__0));
v___x_2428_ = l_Lean_Name_mkStr4(v___x_2410_, v___x_2411_, v___x_2412_, v___x_2427_);
lean_inc_n(v___x_2424_, 10);
v___x_2429_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2429_, 0, v___x_2424_);
lean_ctor_set(v___x_2429_, 1, v___x_2425_);
v___x_2430_ = l_Lean_Syntax_node1(v___x_2424_, v___x_2428_, v___x_2429_);
v___x_2431_ = ((lean_object*)(l_Lean_OptionDecl_declName___autoParam___closed__9));
v___x_2432_ = ((lean_object*)(l_Lean_OptionDecl_declName___autoParam___closed__14));
v___x_2433_ = ((lean_object*)(l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__2));
v___x_2434_ = l_Lean_Name_mkStr4(v___x_2410_, v___x_2411_, v___x_2432_, v___x_2433_);
v___x_2435_ = ((lean_object*)(l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__3));
v___x_2436_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2436_, 0, v___x_2424_);
lean_ctor_set(v___x_2436_, 1, v___x_2435_);
v___x_2437_ = ((lean_object*)(l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__4));
v___x_2438_ = l_Lean_Name_mkStr4(v___x_2410_, v___x_2411_, v___x_2432_, v___x_2437_);
v___x_2439_ = lean_obj_once(&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__6, &l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__6_once, _init_l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__6);
lean_inc_ref(v___x_2413_);
v___x_2440_ = l_Lean_Name_mkStr2(v___x_2410_, v___x_2413_);
lean_inc_n(v_currMacroScope_2421_, 2);
lean_inc_n(v___x_2440_, 2);
lean_inc_n(v_quotContext_2420_, 2);
v___x_2441_ = l_Lean_addMacroScope(v_quotContext_2420_, v___x_2440_, v_currMacroScope_2421_);
v___x_2442_ = lean_box(0);
v___x_2443_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2443_, 0, v___x_2440_);
lean_ctor_set(v___x_2443_, 1, v___x_2442_);
v___x_2444_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2444_, 0, v___x_2440_);
v___x_2445_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2445_, 0, v___x_2444_);
lean_ctor_set(v___x_2445_, 1, v___x_2442_);
v___x_2446_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2446_, 0, v___x_2443_);
lean_ctor_set(v___x_2446_, 1, v___x_2445_);
v___x_2447_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2447_, 0, v___x_2424_);
lean_ctor_set(v___x_2447_, 1, v___x_2439_);
lean_ctor_set(v___x_2447_, 2, v___x_2441_);
lean_ctor_set(v___x_2447_, 3, v___x_2446_);
v___x_2448_ = l_Lean_Syntax_node1(v___x_2424_, v___x_2431_, v_type_2414_);
lean_inc(v___x_2438_);
v___x_2449_ = l_Lean_Syntax_node2(v___x_2424_, v___x_2438_, v___x_2447_, v___x_2448_);
v___x_2450_ = l_Lean_Syntax_node2(v___x_2424_, v___x_2434_, v___x_2436_, v___x_2449_);
v___x_2451_ = ((lean_object*)(l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__12));
v___x_2452_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2452_, 0, v___x_2424_);
lean_ctor_set(v___x_2452_, 1, v___x_2451_);
lean_inc(v_name_2415_);
v___x_2453_ = l_Lean_Syntax_node3(v___x_2424_, v___x_2431_, v_name_2415_, v___x_2450_, v___x_2452_);
v___x_2454_ = ((lean_object*)(l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__13));
v___x_2455_ = l_Lean_Name_mkStr4(v___x_2410_, v___x_2411_, v___x_2432_, v___x_2454_);
v___x_2456_ = ((lean_object*)(l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__14));
v___x_2457_ = l_Lean_Name_mkStr4(v___x_2410_, v___x_2411_, v___x_2432_, v___x_2456_);
v___x_2458_ = ((lean_object*)(l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__15));
v___x_2459_ = l_Lean_Name_mkStr4(v___x_2410_, v___x_2411_, v___x_2432_, v___x_2458_);
v___x_2460_ = lean_obj_once(&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__17, &l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__17_once, _init_l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__17);
v___x_2461_ = ((lean_object*)(l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__18));
v___x_2462_ = l_Lean_Name_mkStr3(v___x_2410_, v___x_2413_, v___x_2461_);
lean_inc(v___x_2462_);
v___x_2463_ = l_Lean_addMacroScope(v_quotContext_2420_, v___x_2462_, v_currMacroScope_2421_);
v___x_2464_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2464_, 0, v___x_2462_);
lean_ctor_set(v___x_2464_, 1, v___x_2442_);
v___x_2465_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2465_, 0, v___x_2464_);
lean_ctor_set(v___x_2465_, 1, v___x_2442_);
v___x_2466_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2466_, 0, v___x_2424_);
lean_ctor_set(v___x_2466_, 1, v___x_2460_);
lean_ctor_set(v___x_2466_, 2, v___x_2463_);
lean_ctor_set(v___x_2466_, 3, v___x_2465_);
v___x_2479_ = l_Lean_TSyntax_getId(v_name_2415_);
lean_dec(v_name_2415_);
lean_inc(v___x_2479_);
v___x_2480_ = l___private_Init_Meta_Defs_0__Lean_getEscapedNameParts_x3f(v___x_2442_, v___x_2479_);
if (!lean_is_scalar(v___x_2480_))
{
lean_object* v_val_2482_; lean_object* v___x_2483_; lean_object* v___x_2484_; lean_object* v___x_2485_; lean_object* v___x_2486_; lean_object* v___x_2487_; lean_object* v___x_2488_; lean_object* v___x_2489_; lean_object* v___x_2490_; lean_object* v___x_2491_; lean_object* v___x_2492_; lean_object* v___x_2493_; lean_object* v___x_2494_; 
lean_dec(v___x_2479_);
v_val_2482_ = lean_ctor_get(v___x_2480_, 0);
lean_inc(v_val_2482_);
lean_dec_ref_known(v___x_2480_, 1);
v___x_2483_ = ((lean_object*)(l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__22));
v___x_2484_ = l_Lean_Name_mkStr4(v___x_2410_, v___x_2411_, v___x_2432_, v___x_2483_);
v___x_2485_ = ((lean_object*)(l_Lean_getOptionDecl___closed__1));
v___x_2486_ = ((lean_object*)(l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__23));
v___x_2487_ = lean_string_intercalate(v___x_2486_, v_val_2482_);
v___x_2488_ = lean_string_append(v___x_2485_, v___x_2487_);
lean_dec_ref(v___x_2487_);
v___x_2489_ = lean_box(2);
v___x_2490_ = l_Lean_Syntax_mkNameLit(v___x_2488_, v___x_2489_);
v___x_2491_ = lean_unsigned_to_nat(1u);
v___x_2492_ = lean_mk_empty_array_with_capacity(v___x_2491_);
v___x_2493_ = lean_array_push(v___x_2492_, v___x_2490_);
v___x_2494_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2494_, 0, v___x_2489_);
lean_ctor_set(v___x_2494_, 1, v___x_2484_);
lean_ctor_set(v___x_2494_, 2, v___x_2493_);
v___y_2468_ = v___x_2494_;
goto v___jp_2467_;
}
else
{
lean_object* v___x_2481_; 
lean_dec_ref(v___x_2411_);
lean_dec_ref(v___x_2410_);
v___x_2481_ = l_Lean_quoteNameMk(v___x_2479_);
v___y_2468_ = v___x_2481_;
goto v___jp_2467_;
}
v___jp_2467_:
{
lean_object* v___x_2469_; lean_object* v___x_2470_; lean_object* v___x_2471_; lean_object* v___x_2472_; lean_object* v___x_2473_; lean_object* v___x_2474_; lean_object* v___x_2475_; lean_object* v___x_2476_; lean_object* v___x_2477_; lean_object* v___x_2478_; 
lean_inc_n(v___x_2424_, 7);
v___x_2469_ = l_Lean_Syntax_node2(v___x_2424_, v___x_2431_, v___y_2468_, v_decl_2417_);
v___x_2470_ = l_Lean_Syntax_node2(v___x_2424_, v___x_2438_, v___x_2466_, v___x_2469_);
v___x_2471_ = l_Lean_Syntax_node1(v___x_2424_, v___x_2459_, v___x_2470_);
v___x_2472_ = lean_obj_once(&l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__29, &l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__29_once, _init_l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__29);
v___x_2473_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2473_, 0, v___x_2424_);
lean_ctor_set(v___x_2473_, 1, v___x_2431_);
lean_ctor_set(v___x_2473_, 2, v___x_2472_);
v___x_2474_ = l_Lean_Syntax_node2(v___x_2424_, v___x_2457_, v___x_2471_, v___x_2473_);
v___x_2475_ = l_Lean_Syntax_node1(v___x_2424_, v___x_2431_, v___x_2474_);
v___x_2476_ = l_Lean_Syntax_node1(v___x_2424_, v___x_2455_, v___x_2475_);
v___x_2477_ = l_Lean_Syntax_node4(v___x_2424_, v___x_2426_, v___x_2416_, v___x_2430_, v___x_2453_, v___x_2476_);
v___x_2478_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2478_, 0, v___x_2477_);
lean_ctor_set(v___x_2478_, 1, v___y_2419_);
return v___x_2478_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerOption__1___lam__2___boxed(lean_object* v___x_2495_, lean_object* v___x_2496_, lean_object* v___x_2497_, lean_object* v___x_2498_, lean_object* v_type_2499_, lean_object* v_name_2500_, lean_object* v___x_2501_, lean_object* v_decl_2502_, lean_object* v___y_2503_, lean_object* v___y_2504_){
_start:
{
lean_object* v_res_2505_; 
v_res_2505_ = l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerOption__1___lam__2(v___x_2495_, v___x_2496_, v___x_2497_, v___x_2498_, v_type_2499_, v_name_2500_, v___x_2501_, v_decl_2502_, v___y_2503_, v___y_2504_);
lean_dec_ref(v___y_2503_);
return v_res_2505_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerOption__1(lean_object* v_x_2511_, lean_object* v_a_2512_, lean_object* v_a_2513_){
_start:
{
lean_object* v___y_2515_; lean_object* v___x_2525_; lean_object* v___x_2526_; lean_object* v___x_2527_; uint8_t v___x_2528_; 
v___x_2525_ = ((lean_object*)(l_Lean_OptionDecl_declName___autoParam___closed__0));
v___x_2526_ = ((lean_object*)(l_Lean_Option_registerBuiltinOption___closed__0));
v___x_2527_ = ((lean_object*)(l_Lean_Option_registerOption___closed__1));
lean_inc(v_x_2511_);
v___x_2528_ = l_Lean_Syntax_isOfKind(v_x_2511_, v___x_2527_);
if (v___x_2528_ == 0)
{
lean_object* v___x_2529_; lean_object* v___x_2530_; 
lean_dec(v_x_2511_);
v___x_2529_ = lean_box(1);
v___x_2530_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2530_, 0, v___x_2529_);
lean_ctor_set(v___x_2530_, 1, v_a_2513_);
return v___x_2530_;
}
else
{
lean_object* v___f_2531_; lean_object* v___f_2532_; lean_object* v___x_2533_; lean_object* v___x_2534_; lean_object* v___x_2535_; lean_object* v_name_2536_; lean_object* v___x_2537_; lean_object* v_type_2538_; lean_object* v___x_2539_; lean_object* v_decl_2540_; lean_object* v___x_2541_; lean_object* v___x_2542_; lean_object* v_attr_x3f_2543_; lean_object* v_field_x3f_2544_; 
v___f_2531_ = ((lean_object*)(l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerOption__1___closed__0));
v___f_2532_ = ((lean_object*)(l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerOption__1___closed__1));
v___x_2533_ = lean_unsigned_to_nat(0u);
v___x_2534_ = l_Lean_Syntax_getArg(v_x_2511_, v___x_2533_);
v___x_2535_ = lean_unsigned_to_nat(2u);
v_name_2536_ = l_Lean_Syntax_getArg(v_x_2511_, v___x_2535_);
v___x_2537_ = lean_unsigned_to_nat(4u);
v_type_2538_ = l_Lean_Syntax_getArg(v_x_2511_, v___x_2537_);
v___x_2539_ = lean_unsigned_to_nat(6u);
v_decl_2540_ = l_Lean_Syntax_getArg(v_x_2511_, v___x_2539_);
lean_dec(v_x_2511_);
v___x_2541_ = ((lean_object*)(l_Lean_OptionDecl_declName___autoParam___closed__1));
v___x_2542_ = ((lean_object*)(l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerBuiltinOption__1___closed__24));
lean_inc(v___x_2534_);
v_attr_x3f_2543_ = l_Lean_Syntax_find_x3f(v___x_2534_, v___f_2532_);
lean_inc(v_decl_2540_);
v_field_x3f_2544_ = l_Lean_Syntax_find_x3f(v_decl_2540_, v___f_2531_);
if (!lean_is_scalar(v_attr_x3f_2543_))
{
if (!lean_is_scalar(v_field_x3f_2544_))
{
lean_object* v_val_2566_; lean_object* v___x_2567_; lean_object* v___x_2568_; 
lean_dec_ref_known(v_attr_x3f_2543_, 1);
lean_dec(v_decl_2540_);
v_val_2566_ = lean_ctor_get(v_field_x3f_2544_, 0);
lean_inc(v_val_2566_);
lean_dec_ref_known(v_field_x3f_2544_, 1);
v___x_2567_ = ((lean_object*)(l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerOption__1___closed__3));
v___x_2568_ = l_Lean_Macro_throwErrorAt___redArg(v_val_2566_, v___x_2567_, v_a_2512_, v_a_2513_);
lean_dec(v_val_2566_);
if (lean_ptr_tag(v___x_2568_) == 0)
{
lean_object* v_a_2569_; lean_object* v_a_2570_; lean_object* v___x_2571_; 
v_a_2569_ = lean_ctor_get(v___x_2568_, 0);
lean_inc(v_a_2569_);
v_a_2570_ = lean_ctor_get(v___x_2568_, 1);
lean_inc(v_a_2570_);
lean_dec_ref_known(v___x_2568_, 2);
v___x_2571_ = l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerOption__1___lam__2(v___x_2525_, v___x_2541_, v___x_2542_, v___x_2526_, v_type_2538_, v_name_2536_, v___x_2534_, v_a_2569_, v_a_2512_, v_a_2570_);
v___y_2515_ = v___x_2571_;
goto v___jp_2514_;
}
else
{
lean_object* v_a_2572_; lean_object* v_a_2573_; lean_object* v___x_2575_; uint8_t v_isShared_2576_; uint8_t v_isSharedCheck_2580_; 
lean_dec(v_type_2538_);
lean_dec(v_name_2536_);
lean_dec(v___x_2534_);
v_a_2572_ = lean_ctor_get(v___x_2568_, 0);
v_a_2573_ = lean_ctor_get(v___x_2568_, 1);
v_isSharedCheck_2580_ = !lean_is_exclusive(v___x_2568_);
if (v_isSharedCheck_2580_ == 0)
{
v___x_2575_ = v___x_2568_;
v_isShared_2576_ = v_isSharedCheck_2580_;
goto v_resetjp_2574_;
}
else
{
lean_inc(v_a_2573_);
lean_inc(v_a_2572_);
lean_dec(v___x_2568_);
v___x_2575_ = lean_box(0);
v_isShared_2576_ = v_isSharedCheck_2580_;
goto v_resetjp_2574_;
}
v_resetjp_2574_:
{
lean_object* v___x_2578_; 
if (v_isShared_2576_ == 0)
{
v___x_2578_ = v___x_2575_;
goto v_reusejp_2577_;
}
else
{
lean_object* v_reuseFailAlloc_2579_; 
v_reuseFailAlloc_2579_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2579_, 0, v_a_2572_);
lean_ctor_set(v_reuseFailAlloc_2579_, 1, v_a_2573_);
v___x_2578_ = v_reuseFailAlloc_2579_;
goto v_reusejp_2577_;
}
v_reusejp_2577_:
{
return v___x_2578_;
}
}
}
}
else
{
lean_object* v_val_2561_; lean_object* v___x_2562_; lean_object* v_a_2563_; lean_object* v_a_2564_; lean_object* v___x_2565_; 
v_val_2561_ = lean_ctor_get(v_attr_x3f_2543_, 0);
lean_inc(v_val_2561_);
lean_dec_ref_known(v_attr_x3f_2543_, 1);
lean_inc(v_type_2538_);
v___x_2562_ = l___private_Lean_Data_Options_0__Lean_Option_declWithDeprecation(v_val_2561_, v_type_2538_, v_decl_2540_, v_a_2512_, v_a_2513_);
v_a_2563_ = lean_ctor_get(v___x_2562_, 0);
lean_inc(v_a_2563_);
v_a_2564_ = lean_ctor_get(v___x_2562_, 1);
lean_inc(v_a_2564_);
lean_dec_ref(v___x_2562_);
v___x_2565_ = l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerOption__1___lam__2(v___x_2525_, v___x_2541_, v___x_2542_, v___x_2526_, v_type_2538_, v_name_2536_, v___x_2534_, v_a_2563_, v_a_2512_, v_a_2564_);
v___y_2515_ = v___x_2565_;
goto v___jp_2514_;
}
}
else
{
if (!lean_is_scalar(v_field_x3f_2544_))
{
lean_object* v_val_2546_; lean_object* v___x_2547_; lean_object* v___x_2548_; 
lean_dec(v_decl_2540_);
v_val_2546_ = lean_ctor_get(v_field_x3f_2544_, 0);
lean_inc(v_val_2546_);
lean_dec_ref_known(v_field_x3f_2544_, 1);
v___x_2547_ = ((lean_object*)(l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerOption__1___closed__2));
v___x_2548_ = l_Lean_Macro_throwErrorAt___redArg(v_val_2546_, v___x_2547_, v_a_2512_, v_a_2513_);
lean_dec(v_val_2546_);
if (lean_ptr_tag(v___x_2548_) == 0)
{
lean_object* v_a_2549_; lean_object* v_a_2550_; lean_object* v___x_2551_; 
v_a_2549_ = lean_ctor_get(v___x_2548_, 0);
lean_inc(v_a_2549_);
v_a_2550_ = lean_ctor_get(v___x_2548_, 1);
lean_inc(v_a_2550_);
lean_dec_ref_known(v___x_2548_, 2);
v___x_2551_ = l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerOption__1___lam__2(v___x_2525_, v___x_2541_, v___x_2542_, v___x_2526_, v_type_2538_, v_name_2536_, v___x_2534_, v_a_2549_, v_a_2512_, v_a_2550_);
v___y_2515_ = v___x_2551_;
goto v___jp_2514_;
}
else
{
lean_object* v_a_2552_; lean_object* v_a_2553_; lean_object* v___x_2555_; uint8_t v_isShared_2556_; uint8_t v_isSharedCheck_2560_; 
lean_dec(v_type_2538_);
lean_dec(v_name_2536_);
lean_dec(v___x_2534_);
v_a_2552_ = lean_ctor_get(v___x_2548_, 0);
v_a_2553_ = lean_ctor_get(v___x_2548_, 1);
v_isSharedCheck_2560_ = !lean_is_exclusive(v___x_2548_);
if (v_isSharedCheck_2560_ == 0)
{
v___x_2555_ = v___x_2548_;
v_isShared_2556_ = v_isSharedCheck_2560_;
goto v_resetjp_2554_;
}
else
{
lean_inc(v_a_2553_);
lean_inc(v_a_2552_);
lean_dec(v___x_2548_);
v___x_2555_ = lean_box(0);
v_isShared_2556_ = v_isSharedCheck_2560_;
goto v_resetjp_2554_;
}
v_resetjp_2554_:
{
lean_object* v___x_2558_; 
if (v_isShared_2556_ == 0)
{
v___x_2558_ = v___x_2555_;
goto v_reusejp_2557_;
}
else
{
lean_object* v_reuseFailAlloc_2559_; 
v_reuseFailAlloc_2559_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2559_, 0, v_a_2552_);
lean_ctor_set(v_reuseFailAlloc_2559_, 1, v_a_2553_);
v___x_2558_ = v_reuseFailAlloc_2559_;
goto v_reusejp_2557_;
}
v_reusejp_2557_:
{
return v___x_2558_;
}
}
}
}
else
{
lean_object* v___x_2545_; 
v___x_2545_ = l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerOption__1___lam__2(v___x_2525_, v___x_2541_, v___x_2542_, v___x_2526_, v_type_2538_, v_name_2536_, v___x_2534_, v_decl_2540_, v_a_2512_, v_a_2513_);
v___y_2515_ = v___x_2545_;
goto v___jp_2514_;
}
}
}
v___jp_2514_:
{
lean_object* v_a_2516_; lean_object* v_a_2517_; lean_object* v___x_2519_; uint8_t v_isShared_2520_; uint8_t v_isSharedCheck_2524_; 
v_a_2516_ = lean_ctor_get(v___y_2515_, 0);
v_a_2517_ = lean_ctor_get(v___y_2515_, 1);
v_isSharedCheck_2524_ = !lean_is_exclusive(v___y_2515_);
if (v_isSharedCheck_2524_ == 0)
{
v___x_2519_ = v___y_2515_;
v_isShared_2520_ = v_isSharedCheck_2524_;
goto v_resetjp_2518_;
}
else
{
lean_inc(v_a_2517_);
lean_inc(v_a_2516_);
lean_dec(v___y_2515_);
v___x_2519_ = lean_box(0);
v_isShared_2520_ = v_isSharedCheck_2524_;
goto v_resetjp_2518_;
}
v_resetjp_2518_:
{
lean_object* v___x_2522_; 
if (v_isShared_2520_ == 0)
{
v___x_2522_ = v___x_2519_;
goto v_reusejp_2521_;
}
else
{
lean_object* v_reuseFailAlloc_2523_; 
v_reuseFailAlloc_2523_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2523_, 0, v_a_2516_);
lean_ctor_set(v_reuseFailAlloc_2523_, 1, v_a_2517_);
v___x_2522_ = v_reuseFailAlloc_2523_;
goto v_reusejp_2521_;
}
v_reusejp_2521_:
{
return v___x_2522_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerOption__1___boxed(lean_object* v_x_2581_, lean_object* v_a_2582_, lean_object* v_a_2583_){
_start:
{
lean_object* v_res_2584_; 
v_res_2584_ = l_Lean_Option___aux__Lean__Data__Options______macroRules__Lean__Option__registerOption__1(v_x_2581_, v_a_2582_, v_a_2583_);
lean_dec_ref(v_a_2582_);
return v_res_2584_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Data_Options_0__Lean_initFn_00___x40_Lean_Data_Options_4063831272____hygCtx___hyg_4__spec__0(lean_object* v_name_2585_, lean_object* v_decl_2586_, lean_object* v_ref_2587_){
_start:
{
lean_object* v_defValue_2589_; lean_object* v_descr_2590_; lean_object* v_deprecation_x3f_2591_; lean_object* v___x_2592_; uint8_t v___x_2593_; lean_object* v___x_2594_; lean_object* v___x_2595_; 
v_defValue_2589_ = lean_ctor_get(v_decl_2586_, 0);
v_descr_2590_ = lean_ctor_get(v_decl_2586_, 1);
v_deprecation_x3f_2591_ = lean_ctor_get(v_decl_2586_, 2);
v___x_2592_ = lean_alloc_ctor(1, 0, 1);
v___x_2593_ = lean_unbox(v_defValue_2589_);
lean_ctor_set_uint8(v___x_2592_, 0, v___x_2593_);
lean_inc(v_deprecation_x3f_2591_);
lean_inc_ref(v_descr_2590_);
lean_inc_n(v_name_2585_, 2);
v___x_2594_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2594_, 0, v_name_2585_);
lean_ctor_set(v___x_2594_, 1, v_ref_2587_);
lean_ctor_set(v___x_2594_, 2, v___x_2592_);
lean_ctor_set(v___x_2594_, 3, v_descr_2590_);
lean_ctor_set(v___x_2594_, 4, v_deprecation_x3f_2591_);
v___x_2595_ = lean_register_option(v_name_2585_, v___x_2594_);
if (lean_ptr_tag(v___x_2595_) == 0)
{
lean_object* v___x_2596_; uint8_t v_tag_2597_; 
lean_dec_ref_known(v___x_2595_, 1);
lean_inc(v_defValue_2589_);
v___x_2596_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2596_, 0, v_name_2585_);
lean_ctor_set(v___x_2596_, 1, v_defValue_2589_);
v_tag_2597_ = 0;
struct lean_results_1 _res = {v___x_2596_, v_tag_2597_};
return _res;
}
else
{
lean_object* v_a_2598_; uint8_t v_tag_2599_; 
lean_dec(v_name_2585_);
v_a_2598_ = lean_ctor_get(v___x_2595_, 0);
lean_inc(v_a_2598_);
lean_dec_ref_known(v___x_2595_, 1);
v_tag_2599_ = 1;
struct lean_results_1 _res = {v_a_2598_, v_tag_2599_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Data_Options_0__Lean_initFn_00___x40_Lean_Data_Options_4063831272____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_2600_, lean_object* v_decl_2601_, lean_object* v_ref_2602_, lean_object* v_a_2603_){
_start:
{
lean_object* v_res_2604_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Data_Options_0__Lean_initFn_00___x40_Lean_Data_Options_4063831272____hygCtx___hyg_4__spec__0(v_name_2600_, v_decl_2601_, v_ref_2602_);
v_res_2604_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2604_, 0, _res.v0);
}
lean_dec_ref(v_decl_2601_);
return v_res_2604_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Options_0__Lean_initFn_00___x40_Lean_Data_Options_4063831272____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_2621_; lean_object* v___x_2622_; lean_object* v___x_2623_; 
v___x_2621_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_initFn___closed__2_00___x40_Lean_Data_Options_4063831272____hygCtx___hyg_4_));
v___x_2622_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_initFn___closed__4_00___x40_Lean_Data_Options_4063831272____hygCtx___hyg_4_));
v___x_2623_ = ((lean_object*)(l___private_Lean_Data_Options_0__Lean_initFn___closed__5_00___x40_Lean_Data_Options_4063831272____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Data_Options_0__Lean_initFn_00___x40_Lean_Data_Options_4063831272____hygCtx___hyg_4__spec__0(v___x_2621_, v___x_2622_, v___x_2623_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Options_0__Lean_initFn_00___x40_Lean_Data_Options_4063831272____hygCtx___hyg_4____boxed(lean_object* v_a_2626_){
_start:
{
lean_object* v_res_2627_; 
{
struct lean_results_1 _res = l___private_Lean_Data_Options_0__Lean_initFn_00___x40_Lean_Data_Options_4063831272____hygCtx___hyg_4_();
v_res_2627_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2627_, 0, _res.v0);
}
return v_res_2627_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Options_0__Lean_initFn_00___x40_Lean_Data_Options_121719395____hygCtx___hyg_2_(){
_start:
{
uint8_t v___x_2629_; lean_object* v___x_2630_; lean_object* v___x_2631_; uint8_t v_tag_2632_; 
v___x_2629_ = 0;
v___x_2630_ = lean_box(v___x_2629_);
v___x_2631_ = lean_st_mk_ref(v___x_2630_);
v_tag_2632_ = 0;
struct lean_results_1 _res = {v___x_2631_, v_tag_2632_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Options_0__Lean_initFn_00___x40_Lean_Data_Options_121719395____hygCtx___hyg_2____boxed(lean_object* v_a_2633_){
_start:
{
lean_object* v_res_2634_; 
{
struct lean_results_1 _res = l___private_Lean_Data_Options_0__Lean_initFn_00___x40_Lean_Data_Options_121719395____hygCtx___hyg_2_();
v_res_2634_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2634_, 0, _res.v0);
}
return v_res_2634_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_restrictMetaIfRequested_spec__0(lean_object* v_opts_2635_, lean_object* v_opt_2636_){
_start:
{
lean_object* v_name_2637_; lean_object* v_defValue_2638_; lean_object* v_map_2639_; lean_object* v___x_2640_; 
v_name_2637_ = lean_ctor_get(v_opt_2636_, 0);
v_defValue_2638_ = lean_ctor_get(v_opt_2636_, 1);
v_map_2639_ = lean_ctor_get(v_opts_2635_, 0);
v___x_2640_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_2639_, v_name_2637_);
if (!lean_is_scalar(v___x_2640_))
{
lean_object* v_val_2642_; 
v_val_2642_ = lean_ctor_get(v___x_2640_, 0);
lean_inc(v_val_2642_);
lean_dec_ref_known(v___x_2640_, 1);
if (lean_obj_tag(v_val_2642_) == 1)
{
uint8_t v_v_2643_; 
v_v_2643_ = lean_ctor_get_uint8(v_val_2642_, 0);
lean_dec_ref_known(v_val_2642_, 0);
return v_v_2643_;
}
else
{
uint8_t v___x_2644_; 
lean_dec(v_val_2642_);
v___x_2644_ = lean_unbox(v_defValue_2638_);
return v___x_2644_;
}
}
else
{
uint8_t v___x_2641_; 
v___x_2641_ = lean_unbox(v_defValue_2638_);
return v___x_2641_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_restrictMetaIfRequested_spec__0___boxed(lean_object* v_opts_2645_, lean_object* v_opt_2646_){
_start:
{
uint8_t v_res_2647_; lean_object* v_r_2648_; 
v_res_2647_ = l_Lean_Option_get___at___00Lean_restrictMetaIfRequested_spec__0(v_opts_2645_, v_opt_2646_);
lean_dec_ref(v_opt_2646_);
lean_dec_ref(v_opts_2645_);
v_r_2648_ = lean_box(v_res_2647_);
return v_r_2648_;
}
}
LEAN_EXPORT lean_object* l_Lean_restrictMetaIfRequested(lean_object* v_opts_2649_){
_start:
{
lean_object* v___x_2651_; uint8_t v___x_2652_; 
v___x_2651_ = l_Lean_meta_restrict;
v___x_2652_ = l_Lean_Option_get___at___00Lean_restrictMetaIfRequested_spec__0(v_opts_2649_, v___x_2651_);
if (v___x_2652_ == 0)
{
lean_object* v___x_2653_; 
v___x_2653_ = lean_box(0);
return v___x_2653_;
}
else
{
lean_object* v___x_2654_; lean_object* v___x_2655_; lean_object* v___x_2656_; lean_object* v___x_2657_; 
v___x_2654_ = l___private_Lean_Data_Options_0__Lean_metaRestrictedRef;
v___x_2655_ = lean_box(0);
v___x_2656_ = lean_box(v___x_2652_);
v___x_2657_ = lean_st_ref_swap(v___x_2654_, v___x_2656_);
lean_dec(v___x_2657_);
return v___x_2655_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_restrictMetaIfRequested___boxed(lean_object* v_opts_2658_, lean_object* v_a_2659_){
_start:
{
lean_object* v_res_2660_; 
v_res_2660_ = l_Lean_restrictMetaIfRequested(v_opts_2658_);
lean_dec_ref(v_opts_2658_);
return v_res_2660_;
}
}
LEAN_EXPORT uint8_t lean_is_meta_restricted(){
_start:
{
lean_object* v___x_2662_; lean_object* v___x_2663_; uint8_t v___x_2664_; 
v___x_2662_ = l___private_Lean_Data_Options_0__Lean_metaRestrictedRef;
v___x_2663_ = lean_st_ref_get(v___x_2662_);
v___x_2664_ = lean_unbox(v___x_2663_);
lean_dec(v___x_2663_);
return v___x_2664_;
}
}
LEAN_EXPORT lean_object* l_Lean_isMetaRestricted___boxed(lean_object* v_a_2665_){
_start:
{
uint8_t v_res_2666_; lean_object* v_r_2667_; 
v_res_2666_ = lean_is_meta_restricted();
v_r_2667_ = lean_box(v_res_2666_);
return v_r_2667_;
}
}
lean_object* runtime_initialize_Lean_ImportingFlag(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_KVMap(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_NameMap_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ToString_Macro(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Data_Options(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_ImportingFlag(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_KVMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_NameMap_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_instInhabitedOptionDecl_default = _init_l_Lean_instInhabitedOptionDecl_default();
lean_mark_persistent(l_Lean_instInhabitedOptionDecl_default);
l_Lean_instInhabitedOptionDecl = _init_l_Lean_instInhabitedOptionDecl();
lean_mark_persistent(l_Lean_instInhabitedOptionDecl);
l_Lean_instInhabitedOptionDecls = _init_l_Lean_instInhabitedOptionDecls();
lean_mark_persistent(l_Lean_instInhabitedOptionDecls);
res = l___private_Lean_Data_Options_0__Lean_initFn_00___x40_Lean_Data_Options_2861175937____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l___private_Lean_Data_Options_0__Lean_optionDeclsRef = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_Data_Options_0__Lean_optionDeclsRef);
lean_dec_ref(res);
res = l___private_Lean_Data_Options_0__Lean_initFn_00___x40_Lean_Data_Options_4063831272____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_meta_restrict = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_meta_restrict);
lean_dec_ref(res);
res = l___private_Lean_Data_Options_0__Lean_initFn_00___x40_Lean_Data_Options_121719395____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l___private_Lean_Data_Options_0__Lean_metaRestrictedRef = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_Data_Options_0__Lean_metaRestrictedRef);
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Data_Options(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
l_Lean_OptionDecl_declName___autoParam = _init_l_Lean_OptionDecl_declName___autoParam();
lean_mark_persistent(l_Lean_OptionDecl_declName___autoParam);
l_Lean_Option_register___auto__1 = _init_l_Lean_Option_register___auto__1();
lean_mark_persistent(l_Lean_Option_register___auto__1);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_ImportingFlag(uint8_t builtin);
lean_object* initialize_Lean_Data_KVMap(uint8_t builtin);
lean_object* initialize_Lean_Data_NameMap_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_ToString_Macro(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Data_Options(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_ImportingFlag(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_KVMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_NameMap_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Options(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Data_Options(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Data_Options(builtin);
}
#ifdef __cplusplus
}
#endif
