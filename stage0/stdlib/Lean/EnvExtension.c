// Lean compiler output
// Module: Lean.EnvExtension
// Imports: public import Lean.Environment import Init.Data.UInt.Lemmas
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
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentEnvExtension_getState___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_instInhabitedEnvExtension_default___redArg();
uint8_t l_Lean_NameSet_contains(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_instMonadEIO___aux__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_registerPersistentEnvExtensionUnsafe___redArg(lean_object*);
lean_object* l_Lean_takeNewEntries___redArg(lean_object*, lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
lean_object* l_Lean_mkAtom(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_PersistentEnvExtension_getModuleEntries___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_add(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
extern lean_object* l_Lean_NameSet_empty;
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fswap(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_quickLt(lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Environment_logDeclChange(lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_Environment_allImportedModuleNames(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_NameSet_insert(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkStateFromImportedEntries___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_mkStateFromImportedEntries___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_mkStateFromImportedEntries___redArg___lam__1___closed__0 = (const lean_object*)&l_Lean_mkStateFromImportedEntries___redArg___lam__1___closed__0_value;
static const lean_closure_object l_Lean_mkStateFromImportedEntries___redArg___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_mkStateFromImportedEntries___redArg___lam__1___closed__1 = (const lean_object*)&l_Lean_mkStateFromImportedEntries___redArg___lam__1___closed__1_value;
static const lean_closure_object l_Lean_mkStateFromImportedEntries___redArg___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_mkStateFromImportedEntries___redArg___lam__1___closed__2 = (const lean_object*)&l_Lean_mkStateFromImportedEntries___redArg___lam__1___closed__2_value;
static const lean_closure_object l_Lean_mkStateFromImportedEntries___redArg___lam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_mkStateFromImportedEntries___redArg___lam__1___closed__3 = (const lean_object*)&l_Lean_mkStateFromImportedEntries___redArg___lam__1___closed__3_value;
static const lean_closure_object l_Lean_mkStateFromImportedEntries___redArg___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_mkStateFromImportedEntries___redArg___lam__1___closed__4 = (const lean_object*)&l_Lean_mkStateFromImportedEntries___redArg___lam__1___closed__4_value;
static const lean_closure_object l_Lean_mkStateFromImportedEntries___redArg___lam__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_mkStateFromImportedEntries___redArg___lam__1___closed__5 = (const lean_object*)&l_Lean_mkStateFromImportedEntries___redArg___lam__1___closed__5_value;
static const lean_closure_object l_Lean_mkStateFromImportedEntries___redArg___lam__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_mkStateFromImportedEntries___redArg___lam__1___closed__6 = (const lean_object*)&l_Lean_mkStateFromImportedEntries___redArg___lam__1___closed__6_value;
static const lean_ctor_object l_Lean_mkStateFromImportedEntries___redArg___lam__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_mkStateFromImportedEntries___redArg___lam__1___closed__0_value),((lean_object*)&l_Lean_mkStateFromImportedEntries___redArg___lam__1___closed__1_value)}};
static const lean_object* l_Lean_mkStateFromImportedEntries___redArg___lam__1___closed__7 = (const lean_object*)&l_Lean_mkStateFromImportedEntries___redArg___lam__1___closed__7_value;
static const lean_ctor_object l_Lean_mkStateFromImportedEntries___redArg___lam__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_mkStateFromImportedEntries___redArg___lam__1___closed__7_value),((lean_object*)&l_Lean_mkStateFromImportedEntries___redArg___lam__1___closed__2_value),((lean_object*)&l_Lean_mkStateFromImportedEntries___redArg___lam__1___closed__3_value),((lean_object*)&l_Lean_mkStateFromImportedEntries___redArg___lam__1___closed__4_value),((lean_object*)&l_Lean_mkStateFromImportedEntries___redArg___lam__1___closed__5_value)}};
static const lean_object* l_Lean_mkStateFromImportedEntries___redArg___lam__1___closed__8 = (const lean_object*)&l_Lean_mkStateFromImportedEntries___redArg___lam__1___closed__8_value;
static const lean_ctor_object l_Lean_mkStateFromImportedEntries___redArg___lam__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_mkStateFromImportedEntries___redArg___lam__1___closed__8_value),((lean_object*)&l_Lean_mkStateFromImportedEntries___redArg___lam__1___closed__6_value)}};
static const lean_object* l_Lean_mkStateFromImportedEntries___redArg___lam__1___closed__9 = (const lean_object*)&l_Lean_mkStateFromImportedEntries___redArg___lam__1___closed__9_value;
LEAN_EXPORT lean_object* l_Lean_mkStateFromImportedEntries___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkStateFromImportedEntries___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkStateFromImportedEntries(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__0 = (const lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__0_value;
static const lean_string_object l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__1 = (const lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__1_value;
static const lean_string_object l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__2 = (const lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__2_value;
static const lean_string_object l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tacticSeq"};
static const lean_object* l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__3 = (const lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__3_value;
static const lean_ctor_object l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__4_value_aux_0),((lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__4_value_aux_1),((lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__4_value_aux_2),((lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__3_value),LEAN_SCALAR_PTR_LITERAL(212, 140, 85, 215, 241, 69, 7, 118)}};
static const lean_object* l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__4 = (const lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__4_value;
static const lean_array_object l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__5 = (const lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__5_value;
static const lean_string_object l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "tacticSeq1Indented"};
static const lean_object* l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__6 = (const lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__6_value;
static const lean_ctor_object l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__7_value_aux_0),((lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__7_value_aux_1),((lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__7_value_aux_2),((lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__6_value),LEAN_SCALAR_PTR_LITERAL(223, 90, 160, 238, 133, 180, 23, 239)}};
static const lean_object* l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__7 = (const lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__7_value;
static const lean_string_object l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__8 = (const lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__8_value;
static const lean_ctor_object l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__8_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__9 = (const lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__9_value;
static const lean_string_object l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "exact"};
static const lean_object* l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__10 = (const lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__10_value;
static const lean_ctor_object l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__11_value_aux_0),((lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__11_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__11_value_aux_1),((lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__11_value_aux_2),((lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__10_value),LEAN_SCALAR_PTR_LITERAL(108, 106, 111, 83, 219, 207, 32, 208)}};
static const lean_object* l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__11 = (const lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__11_value;
static lean_once_cell_t l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__12;
static lean_once_cell_t l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__13;
static const lean_string_object l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__14 = (const lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__14_value;
static const lean_string_object l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "declName"};
static const lean_object* l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__15 = (const lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__15_value;
static const lean_ctor_object l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__16_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__16_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__16_value_aux_0),((lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__16_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__16_value_aux_1),((lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__14_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__16_value_aux_2),((lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__15_value),LEAN_SCALAR_PTR_LITERAL(113, 211, 58, 33, 138, 196, 138, 106)}};
static const lean_object* l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__16 = (const lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__16_value;
static const lean_string_object l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "decl_name%"};
static const lean_object* l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__17 = (const lean_object*)&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__17_value;
static lean_once_cell_t l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__18;
static lean_once_cell_t l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__19;
static lean_once_cell_t l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__20;
static lean_once_cell_t l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__21;
static lean_once_cell_t l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__22;
static lean_once_cell_t l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__23;
static lean_once_cell_t l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__24;
static lean_once_cell_t l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__25;
static lean_once_cell_t l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__26;
static lean_once_cell_t l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__27;
static lean_once_cell_t l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__28;
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam;
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_SimplePersistentEnvExtension_replayOfFilter_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00Lean_SimplePersistentEnvExtension_replayOfFilter_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_replayOfFilter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_replayOfFilter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_replayOfFilter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00Lean_SimplePersistentEnvExtension_replayOfFilter_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_SimplePersistentEnvExtension_replayOfFilter_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_registerSimplePersistentEnvExtension___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "number of local entries: "};
static const lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___lam__2___closed__0 = (const lean_object*)&l_Lean_registerSimplePersistentEnvExtension___redArg___lam__2___closed__0_value;
static const lean_ctor_object l_Lean_registerSimplePersistentEnvExtension___redArg___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_registerSimplePersistentEnvExtension___redArg___lam__2___closed__0_value)}};
static const lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___lam__2___closed__1 = (const lean_object*)&l_Lean_registerSimplePersistentEnvExtension___redArg___lam__2___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___lam__2(lean_object*);
static const lean_array_object l_Lean_registerSimplePersistentEnvExtension___redArg___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___lam__3___closed__0 = (const lean_object*)&l_Lean_registerSimplePersistentEnvExtension___redArg___lam__3___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___lam__3(lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___lam__3___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_registerSimplePersistentEnvExtension___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_registerSimplePersistentEnvExtension___redArg___lam__2, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___closed__0 = (const lean_object*)&l_Lean_registerSimplePersistentEnvExtension___redArg___closed__0_value;
static const lean_closure_object l_Lean_registerSimplePersistentEnvExtension___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_registerSimplePersistentEnvExtension___redArg___lam__3___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___closed__1 = (const lean_object*)&l_Lean_registerSimplePersistentEnvExtension___redArg___closed__1_value;
static const lean_array_object l_Lean_registerSimplePersistentEnvExtension___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___closed__2 = (const lean_object*)&l_Lean_registerSimplePersistentEnvExtension___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "(`Inhabited.default` for `IO.Error`)"};
static const lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__0___closed__0_value)}};
static const lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__1___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_registerSimplePersistentEnvExtension___redArg___lam__3___closed__0_value),((lean_object*)&l_Lean_registerSimplePersistentEnvExtension___redArg___lam__3___closed__0_value),((lean_object*)&l_Lean_registerSimplePersistentEnvExtension___redArg___lam__3___closed__0_value)}};
static const lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__2___closed__0 = (const lean_object*)&l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__2___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__3(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__3___boxed(lean_object*);
static const lean_closure_object l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__0 = (const lean_object*)&l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__0_value;
static const lean_closure_object l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__1 = (const lean_object*)&l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__1_value;
static const lean_closure_object l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__2 = (const lean_object*)&l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__2_value;
static const lean_closure_object l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__3___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__3 = (const lean_object*)&l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__3_value;
static lean_once_cell_t l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__4;
static lean_once_cell_t l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__5;
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg();
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___redArg();
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_SimplePersistentEnvExtension_instInhabited___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___closed__0;
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_getEntries___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_getEntries___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_getEntries(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_getEntries___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_getState___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_getState___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_getState(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_getState___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_setState___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_setState___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_setState(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_modifyState___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_modifyState___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_modifyState(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByName_x3f_goUSize___redArg(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByName_x3f_goUSize___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByName_x3f_goUSize(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByName_x3f_goUSize___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByName_x3f_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByName_x3f_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByName_x3f_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByName_x3f_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findSortedByName_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findSortedByName_x3f___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findSortedByName_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findSortedByName_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findByName_x3f_go___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findByName_x3f_go___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findByName_x3f_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findByName_x3f_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findByName_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findByName_x3f___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findByName_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findByName_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_EnvExtension_0__Lean_containsSortedName_goUSize___redArg(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_containsSortedName_goUSize___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_EnvExtension_0__Lean_containsSortedName_goUSize(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_containsSortedName_goUSize___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_EnvExtension_0__Lean_containsSortedName_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_containsSortedName_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_EnvExtension_0__Lean_containsSortedName_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_containsSortedName_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_containsSortedName(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_containsSortedName___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkTagDeclarationExtension___auto__1;
LEAN_EXPORT lean_object* l_Lean_mkTagDeclarationExtension___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkTagDeclarationExtension___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_mkTagDeclarationExtension_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_mkTagDeclarationExtension_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_mkTagDeclarationExtension_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_mkTagDeclarationExtension_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkTagDeclarationExtension___lam__1(lean_object*);
LEAN_EXPORT uint8_t l_Lean_mkTagDeclarationExtension___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkTagDeclarationExtension___lam__2___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_mkTagDeclarationExtension___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_NameSet_insert, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_mkTagDeclarationExtension___closed__0 = (const lean_object*)&l_Lean_mkTagDeclarationExtension___closed__0_value;
static const lean_closure_object l_Lean_mkTagDeclarationExtension___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_mkTagDeclarationExtension___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_mkTagDeclarationExtension___closed__1 = (const lean_object*)&l_Lean_mkTagDeclarationExtension___closed__1_value;
static const lean_closure_object l_Lean_mkTagDeclarationExtension___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_mkTagDeclarationExtension___lam__1, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_mkTagDeclarationExtension___closed__2 = (const lean_object*)&l_Lean_mkTagDeclarationExtension___closed__2_value;
static const lean_closure_object l_Lean_mkTagDeclarationExtension___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_mkTagDeclarationExtension___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_mkTagDeclarationExtension___closed__3 = (const lean_object*)&l_Lean_mkTagDeclarationExtension___closed__3_value;
static const lean_closure_object l_Lean_mkTagDeclarationExtension___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_SimplePersistentEnvExtension_replayOfFilter___boxed, .m_arity = 7, .m_num_fixed = 4, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkTagDeclarationExtension___closed__3_value),((lean_object*)&l_Lean_mkTagDeclarationExtension___closed__0_value)} };
static const lean_object* l_Lean_mkTagDeclarationExtension___closed__4 = (const lean_object*)&l_Lean_mkTagDeclarationExtension___closed__4_value;
static const lean_ctor_object l_Lean_mkTagDeclarationExtension___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_mkTagDeclarationExtension___closed__4_value)}};
static const lean_object* l_Lean_mkTagDeclarationExtension___closed__5 = (const lean_object*)&l_Lean_mkTagDeclarationExtension___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_mkTagDeclarationExtension(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_mkTagDeclarationExtension___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_mkTagDeclarationExtension_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_mkTagDeclarationExtension_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_mkTagDeclarationExtension_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_mkTagDeclarationExtension_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__1___boxed(lean_object*, lean_object*);
static const lean_array_object l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__2___closed__0 = (const lean_object*)&l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__2___closed__0_value;
static const lean_ctor_object l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__2___closed__0_value),((lean_object*)&l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__2___closed__0_value),((lean_object*)&l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__2___closed__0_value)}};
static const lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__2___closed__1 = (const lean_object*)&l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__2___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__3(lean_object*);
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__3___boxed(lean_object*);
static const lean_closure_object l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__0 = (const lean_object*)&l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__0_value;
static const lean_closure_object l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__1 = (const lean_object*)&l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__1_value;
static const lean_closure_object l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__2 = (const lean_object*)&l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__2_value;
static const lean_closure_object l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__3___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__3 = (const lean_object*)&l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__3_value;
static lean_once_cell_t l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__4;
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1;
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_instInhabited;
LEAN_EXPORT lean_object* l_panic___at___00Lean_TagDeclarationExtension_tag_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_TagDeclarationExtension_tag_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_tag___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_TagDeclarationExtension_tag___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Lean.EnvExtension"};
static const lean_object* l_Lean_TagDeclarationExtension_tag___closed__0 = (const lean_object*)&l_Lean_TagDeclarationExtension_tag___closed__0_value;
static const lean_string_object l_Lean_TagDeclarationExtension_tag___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "Lean.TagDeclarationExtension.tag"};
static const lean_object* l_Lean_TagDeclarationExtension_tag___closed__1 = (const lean_object*)&l_Lean_TagDeclarationExtension_tag___closed__1_value;
static const lean_string_object l_Lean_TagDeclarationExtension_tag___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 310, .m_capacity = 310, .m_length = 309, .m_data = "assertion violation: env.getModuleIdxFor\? declName |>.isNone -- See comment at `TagDeclarationExtension`\n    -- Only the state visible on this branch, as in `MapDeclarationExtension.insert`: a tag added on\n    -- the still-running branch of `declName` is missed, which only costs a superfluous log entry.\n    "};
static const lean_object* l_Lean_TagDeclarationExtension_tag___closed__2 = (const lean_object*)&l_Lean_TagDeclarationExtension_tag___closed__2_value;
static lean_once_cell_t l_Lean_TagDeclarationExtension_tag___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_TagDeclarationExtension_tag___closed__3;
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_tag(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_TagDeclarationExtension_isTagged___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_TagDeclarationExtension_isTagged___closed__0 = (const lean_object*)&l_Lean_TagDeclarationExtension_isTagged___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_TagDeclarationExtension_isTagged(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_isTagged___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__1___boxed(lean_object*, lean_object*);
static const lean_array_object l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__2___closed__0 = (const lean_object*)&l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__2___closed__0_value;
static const lean_ctor_object l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__2___closed__0_value),((lean_object*)&l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__2___closed__0_value),((lean_object*)&l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__2___closed__0_value)}};
static const lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__2___closed__1 = (const lean_object*)&l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__2___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__3(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__3___boxed(lean_object*);
static const lean_closure_object l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__0 = (const lean_object*)&l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__0_value;
static const lean_closure_object l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__1 = (const lean_object*)&l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__1_value;
static const lean_closure_object l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__2 = (const lean_object*)&l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__2_value;
static const lean_closure_object l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__3___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__3 = (const lean_object*)&l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__3_value;
static lean_once_cell_t l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__4;
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_instInhabitedMapDeclarationExtension_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___auto__3;
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_mkMapDeclarationExtension_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_mkMapDeclarationExtension_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__2___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__4(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_mkMapDeclarationExtension___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_mkMapDeclarationExtension___redArg___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_mkMapDeclarationExtension___redArg___closed__0 = (const lean_object*)&l_Lean_mkMapDeclarationExtension___redArg___closed__0_value;
static const lean_closure_object l_Lean_mkMapDeclarationExtension___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_mkMapDeclarationExtension___redArg___lam__3___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_mkMapDeclarationExtension___redArg___closed__1 = (const lean_object*)&l_Lean_mkMapDeclarationExtension___redArg___closed__1_value;
static const lean_closure_object l_Lean_mkMapDeclarationExtension___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_mkMapDeclarationExtension___redArg___lam__2___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_mkMapDeclarationExtension___redArg___closed__2 = (const lean_object*)&l_Lean_mkMapDeclarationExtension___redArg___closed__2_value;
static const lean_closure_object l_Lean_mkMapDeclarationExtension___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_mkMapDeclarationExtension___redArg___lam__4___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))} };
static const lean_object* l_Lean_mkMapDeclarationExtension___redArg___closed__3 = (const lean_object*)&l_Lean_mkMapDeclarationExtension___redArg___closed__3_value;
static const lean_closure_object l_Lean_mkMapDeclarationExtension___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_mkMapDeclarationExtension___redArg___lam__5___boxed, .m_arity = 4, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))} };
static const lean_object* l_Lean_mkMapDeclarationExtension___redArg___closed__4 = (const lean_object*)&l_Lean_mkMapDeclarationExtension___redArg___closed__4_value;
static const lean_ctor_object l_Lean_mkMapDeclarationExtension___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_mkMapDeclarationExtension___redArg___closed__1_value)}};
static const lean_object* l_Lean_mkMapDeclarationExtension___redArg___closed__5 = (const lean_object*)&l_Lean_mkMapDeclarationExtension___redArg___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_mkMapDeclarationExtension_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_mkMapDeclarationExtension_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_insert___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MapDeclarationExtension_insert___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Lean.MapDeclarationExtension.insert"};
static const lean_object* l_Lean_MapDeclarationExtension_insert___redArg___closed__0 = (const lean_object*)&l_Lean_MapDeclarationExtension_insert___redArg___closed__0_value;
static const lean_string_object l_Lean_MapDeclarationExtension_insert___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "cannot insert `"};
static const lean_object* l_Lean_MapDeclarationExtension_insert___redArg___closed__1 = (const lean_object*)&l_Lean_MapDeclarationExtension_insert___redArg___closed__1_value;
static const lean_string_object l_Lean_MapDeclarationExtension_insert___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "` into `"};
static const lean_object* l_Lean_MapDeclarationExtension_insert___redArg___closed__2 = (const lean_object*)&l_Lean_MapDeclarationExtension_insert___redArg___closed__2_value;
static const lean_string_object l_Lean_MapDeclarationExtension_insert___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 52, .m_capacity = 52, .m_length = 51, .m_data = "`, it is not defined in the current module but in `"};
static const lean_object* l_Lean_MapDeclarationExtension_insert___redArg___closed__3 = (const lean_object*)&l_Lean_MapDeclarationExtension_insert___redArg___closed__3_value;
static const lean_string_object l_Lean_MapDeclarationExtension_insert___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_MapDeclarationExtension_insert___redArg___closed__4 = (const lean_object*)&l_Lean_MapDeclarationExtension_insert___redArg___closed__4_value;
static const lean_string_object l_Lean_MapDeclarationExtension_insert___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 136, .m_capacity = 136, .m_length = 135, .m_data = "`, it is already present; declaration-keyed extension entries are write-once (pass `allowOverwrite := true` if this update is intended)"};
static const lean_object* l_Lean_MapDeclarationExtension_insert___redArg___closed__5 = (const lean_object*)&l_Lean_MapDeclarationExtension_insert___redArg___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_insert___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_insert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_insert___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_find_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_find_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_find_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_find_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_MapDeclarationExtension_contains___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_contains___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_MapDeclarationExtension_contains(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_contains___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkStateFromImportedEntries___redArg___lam__0(lean_object* v_addEntryFn_1_, lean_object* v_x1_2_, lean_object* v_x2_3_){
_start:
{
lean_object* v___x_4_; 
v___x_4_ = lean_apply_2(v_addEntryFn_1_, v_x1_2_, v_x2_3_);
return v___x_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkStateFromImportedEntries___redArg___lam__1(lean_object* v___f_24_, lean_object* v_x1_25_, lean_object* v_x2_26_){
_start:
{
lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; uint8_t v___x_30_; 
v___x_27_ = lean_unsigned_to_nat(0u);
v___x_28_ = lean_array_get_size(v_x2_26_);
v___x_29_ = ((lean_object*)(l_Lean_mkStateFromImportedEntries___redArg___lam__1___closed__9));
v___x_30_ = lean_nat_dec_lt(v___x_27_, v___x_28_);
if (v___x_30_ == 0)
{
lean_dec_ref(v_x2_26_);
lean_dec(v___f_24_);
return v_x1_25_;
}
else
{
size_t v___x_31_; size_t v___x_32_; lean_object* v___x_33_; 
v___x_31_ = ((size_t)0ULL);
v___x_32_ = lean_usize_of_nat(v___x_28_);
v___x_33_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_29_, v___f_24_, v_x2_26_, v___x_31_, v___x_32_, v_x1_25_);
return v___x_33_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkStateFromImportedEntries___redArg(lean_object* v_addEntryFn_34_, lean_object* v_initState_35_, lean_object* v_as_36_){
_start:
{
lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; uint8_t v___x_40_; 
v___x_37_ = lean_unsigned_to_nat(0u);
v___x_38_ = lean_array_get_size(v_as_36_);
v___x_39_ = ((lean_object*)(l_Lean_mkStateFromImportedEntries___redArg___lam__1___closed__9));
v___x_40_ = lean_nat_dec_lt(v___x_37_, v___x_38_);
if (v___x_40_ == 0)
{
lean_dec_ref(v_as_36_);
lean_dec(v_addEntryFn_34_);
return v_initState_35_;
}
else
{
lean_object* v___f_41_; lean_object* v___f_42_; size_t v___x_43_; size_t v___x_44_; lean_object* v___x_45_; 
v___f_41_ = lean_alloc_closure((void*)(l_Lean_mkStateFromImportedEntries___redArg___lam__0), 3, 1);
lean_closure_set(v___f_41_, 0, v_addEntryFn_34_);
v___f_42_ = lean_alloc_closure((void*)(l_Lean_mkStateFromImportedEntries___redArg___lam__1), 3, 1);
lean_closure_set(v___f_42_, 0, v___f_41_);
v___x_43_ = ((size_t)0ULL);
v___x_44_ = lean_usize_of_nat(v___x_38_);
v___x_45_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_39_, v___f_42_, v_as_36_, v___x_43_, v___x_44_, v_initState_35_);
return v___x_45_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkStateFromImportedEntries(lean_object* v_00_u03b1_46_, lean_object* v_00_u03c3_47_, lean_object* v_addEntryFn_48_, lean_object* v_initState_49_, lean_object* v_as_50_){
_start:
{
lean_object* v___x_51_; 
v___x_51_ = l_Lean_mkStateFromImportedEntries___redArg(v_addEntryFn_48_, v_initState_49_, v_as_50_);
return v___x_51_;
}
}
static lean_object* _init_l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__12(void){
_start:
{
lean_object* v___x_78_; lean_object* v___x_79_; 
v___x_78_ = ((lean_object*)(l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__10));
v___x_79_ = l_Lean_mkAtom(v___x_78_);
return v___x_79_;
}
}
static lean_object* _init_l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__13(void){
_start:
{
lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; 
v___x_80_ = lean_obj_once(&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__12, &l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__12_once, _init_l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__12);
v___x_81_ = ((lean_object*)(l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__5));
v___x_82_ = lean_array_push(v___x_81_, v___x_80_);
return v___x_82_;
}
}
static lean_object* _init_l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__18(void){
_start:
{
lean_object* v___x_91_; lean_object* v___x_92_; 
v___x_91_ = ((lean_object*)(l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__17));
v___x_92_ = l_Lean_mkAtom(v___x_91_);
return v___x_92_;
}
}
static lean_object* _init_l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__19(void){
_start:
{
lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; 
v___x_93_ = lean_obj_once(&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__18, &l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__18_once, _init_l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__18);
v___x_94_ = ((lean_object*)(l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__5));
v___x_95_ = lean_array_push(v___x_94_, v___x_93_);
return v___x_95_;
}
}
static lean_object* _init_l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__20(void){
_start:
{
lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; 
v___x_96_ = lean_obj_once(&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__19, &l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__19_once, _init_l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__19);
v___x_97_ = ((lean_object*)(l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__16));
v___x_98_ = lean_box(2);
v___x_99_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_99_, 0, v___x_98_);
lean_ctor_set(v___x_99_, 1, v___x_97_);
lean_ctor_set(v___x_99_, 2, v___x_96_);
return v___x_99_;
}
}
static lean_object* _init_l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__21(void){
_start:
{
lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; 
v___x_100_ = lean_obj_once(&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__20, &l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__20_once, _init_l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__20);
v___x_101_ = lean_obj_once(&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__13, &l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__13_once, _init_l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__13);
v___x_102_ = lean_array_push(v___x_101_, v___x_100_);
return v___x_102_;
}
}
static lean_object* _init_l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__22(void){
_start:
{
lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; 
v___x_103_ = lean_obj_once(&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__21, &l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__21_once, _init_l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__21);
v___x_104_ = ((lean_object*)(l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__11));
v___x_105_ = lean_box(2);
v___x_106_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_106_, 0, v___x_105_);
lean_ctor_set(v___x_106_, 1, v___x_104_);
lean_ctor_set(v___x_106_, 2, v___x_103_);
return v___x_106_;
}
}
static lean_object* _init_l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__23(void){
_start:
{
lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; 
v___x_107_ = lean_obj_once(&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__22, &l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__22_once, _init_l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__22);
v___x_108_ = ((lean_object*)(l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__5));
v___x_109_ = lean_array_push(v___x_108_, v___x_107_);
return v___x_109_;
}
}
static lean_object* _init_l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__24(void){
_start:
{
lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; 
v___x_110_ = lean_obj_once(&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__23, &l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__23_once, _init_l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__23);
v___x_111_ = ((lean_object*)(l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__9));
v___x_112_ = lean_box(2);
v___x_113_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_113_, 0, v___x_112_);
lean_ctor_set(v___x_113_, 1, v___x_111_);
lean_ctor_set(v___x_113_, 2, v___x_110_);
return v___x_113_;
}
}
static lean_object* _init_l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__25(void){
_start:
{
lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; 
v___x_114_ = lean_obj_once(&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__24, &l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__24_once, _init_l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__24);
v___x_115_ = ((lean_object*)(l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__5));
v___x_116_ = lean_array_push(v___x_115_, v___x_114_);
return v___x_116_;
}
}
static lean_object* _init_l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__26(void){
_start:
{
lean_object* v___x_117_; lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; 
v___x_117_ = lean_obj_once(&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__25, &l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__25_once, _init_l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__25);
v___x_118_ = ((lean_object*)(l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__7));
v___x_119_ = lean_box(2);
v___x_120_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_120_, 0, v___x_119_);
lean_ctor_set(v___x_120_, 1, v___x_118_);
lean_ctor_set(v___x_120_, 2, v___x_117_);
return v___x_120_;
}
}
static lean_object* _init_l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__27(void){
_start:
{
lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; 
v___x_121_ = lean_obj_once(&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__26, &l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__26_once, _init_l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__26);
v___x_122_ = ((lean_object*)(l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__5));
v___x_123_ = lean_array_push(v___x_122_, v___x_121_);
return v___x_123_;
}
}
static lean_object* _init_l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__28(void){
_start:
{
lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; 
v___x_124_ = lean_obj_once(&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__27, &l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__27_once, _init_l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__27);
v___x_125_ = ((lean_object*)(l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__4));
v___x_126_ = lean_box(2);
v___x_127_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_127_, 0, v___x_126_);
lean_ctor_set(v___x_127_, 1, v___x_125_);
lean_ctor_set(v___x_127_, 2, v___x_124_);
return v___x_127_;
}
}
static lean_object* _init_l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam(void){
_start:
{
lean_object* v___x_128_; 
v___x_128_ = lean_obj_once(&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__28, &l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__28_once, _init_l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__28);
return v___x_128_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_SimplePersistentEnvExtension_replayOfFilter_spec__1___redArg(lean_object* v_addEntryFn_129_, lean_object* v_x_130_, lean_object* v_x_131_){
_start:
{
if (lean_obj_tag(v_x_131_) == 0)
{
lean_dec(v_addEntryFn_129_);
return v_x_130_;
}
else
{
lean_object* v_head_132_; lean_object* v_tail_133_; lean_object* v___x_134_; 
v_head_132_ = lean_ctor_get(v_x_131_, 0);
lean_inc(v_head_132_);
v_tail_133_ = lean_ctor_get(v_x_131_, 1);
lean_inc(v_tail_133_);
lean_dec_ref_known(v_x_131_, 2);
lean_inc(v_addEntryFn_129_);
v___x_134_ = lean_apply_2(v_addEntryFn_129_, v_x_130_, v_head_132_);
v_x_130_ = v___x_134_;
v_x_131_ = v_tail_133_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00Lean_SimplePersistentEnvExtension_replayOfFilter_spec__0___redArg(lean_object* v___x_136_, lean_object* v_a_137_, lean_object* v_a_138_){
_start:
{
if (lean_obj_tag(v_a_137_) == 0)
{
lean_object* v___x_139_; 
lean_dec_ref(v___x_136_);
v___x_139_ = l_List_reverse___redArg(v_a_138_);
return v___x_139_;
}
else
{
lean_object* v_head_140_; lean_object* v_tail_141_; lean_object* v___x_143_; uint8_t v_isShared_144_; uint8_t v_isSharedCheck_152_; 
v_head_140_ = lean_ctor_get(v_a_137_, 0);
v_tail_141_ = lean_ctor_get(v_a_137_, 1);
v_isSharedCheck_152_ = !lean_is_exclusive(v_a_137_);
if (v_isSharedCheck_152_ == 0)
{
v___x_143_ = v_a_137_;
v_isShared_144_ = v_isSharedCheck_152_;
goto v_resetjp_142_;
}
else
{
lean_inc(v_tail_141_);
lean_inc(v_head_140_);
lean_dec(v_a_137_);
v___x_143_ = lean_box(0);
v_isShared_144_ = v_isSharedCheck_152_;
goto v_resetjp_142_;
}
v_resetjp_142_:
{
lean_object* v___x_145_; uint8_t v___x_146_; 
lean_inc_ref(v___x_136_);
lean_inc(v_head_140_);
v___x_145_ = lean_apply_1(v___x_136_, v_head_140_);
v___x_146_ = lean_unbox(v___x_145_);
if (v___x_146_ == 0)
{
lean_del_object(v___x_143_);
lean_dec(v_head_140_);
v_a_137_ = v_tail_141_;
goto _start;
}
else
{
lean_object* v___x_149_; 
if (v_isShared_144_ == 0)
{
lean_ctor_set(v___x_143_, 1, v_a_138_);
v___x_149_ = v___x_143_;
goto v_reusejp_148_;
}
else
{
lean_object* v_reuseFailAlloc_151_; 
v_reuseFailAlloc_151_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_151_, 0, v_head_140_);
lean_ctor_set(v_reuseFailAlloc_151_, 1, v_a_138_);
v___x_149_ = v_reuseFailAlloc_151_;
goto v_reusejp_148_;
}
v_reusejp_148_:
{
v_a_137_ = v_tail_141_;
v_a_138_ = v___x_149_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_replayOfFilter___redArg(lean_object* v_p_153_, lean_object* v_addEntryFn_154_, lean_object* v_newEntries_155_, lean_object* v_s_156_){
_start:
{
lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v_newEntries_159_; lean_object* v___x_160_; lean_object* v___x_161_; 
lean_inc(v_s_156_);
v___x_157_ = lean_apply_1(v_p_153_, v_s_156_);
v___x_158_ = lean_box(0);
v_newEntries_159_ = l_List_filterTR_loop___at___00Lean_SimplePersistentEnvExtension_replayOfFilter_spec__0___redArg(v___x_157_, v_newEntries_155_, v___x_158_);
lean_inc(v_newEntries_159_);
v___x_160_ = l_List_foldl___at___00Lean_SimplePersistentEnvExtension_replayOfFilter_spec__1___redArg(v_addEntryFn_154_, v_s_156_, v_newEntries_159_);
v___x_161_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_161_, 0, v_newEntries_159_);
lean_ctor_set(v___x_161_, 1, v___x_160_);
return v___x_161_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_replayOfFilter(lean_object* v_00_u03c3_162_, lean_object* v_00_u03b1_163_, lean_object* v_p_164_, lean_object* v_addEntryFn_165_, lean_object* v_newEntries_166_, lean_object* v_x_167_, lean_object* v_s_168_){
_start:
{
lean_object* v___x_169_; 
v___x_169_ = l_Lean_SimplePersistentEnvExtension_replayOfFilter___redArg(v_p_164_, v_addEntryFn_165_, v_newEntries_166_, v_s_168_);
return v___x_169_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_replayOfFilter___boxed(lean_object* v_00_u03c3_170_, lean_object* v_00_u03b1_171_, lean_object* v_p_172_, lean_object* v_addEntryFn_173_, lean_object* v_newEntries_174_, lean_object* v_x_175_, lean_object* v_s_176_){
_start:
{
lean_object* v_res_177_; 
v_res_177_ = l_Lean_SimplePersistentEnvExtension_replayOfFilter(v_00_u03c3_170_, v_00_u03b1_171_, v_p_172_, v_addEntryFn_173_, v_newEntries_174_, v_x_175_, v_s_176_);
lean_dec(v_x_175_);
return v_res_177_;
}
}
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00Lean_SimplePersistentEnvExtension_replayOfFilter_spec__0(lean_object* v_00_u03b1_178_, lean_object* v___x_179_, lean_object* v_a_180_, lean_object* v_a_181_){
_start:
{
lean_object* v___x_182_; 
v___x_182_ = l_List_filterTR_loop___at___00Lean_SimplePersistentEnvExtension_replayOfFilter_spec__0___redArg(v___x_179_, v_a_180_, v_a_181_);
return v___x_182_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_SimplePersistentEnvExtension_replayOfFilter_spec__1(lean_object* v_00_u03c3_183_, lean_object* v_00_u03b1_184_, lean_object* v_addEntryFn_185_, lean_object* v_x_186_, lean_object* v_x_187_){
_start:
{
lean_object* v___x_188_; 
v___x_188_ = l_List_foldl___at___00Lean_SimplePersistentEnvExtension_replayOfFilter_spec__1___redArg(v_addEntryFn_185_, v_x_186_, v_x_187_);
return v___x_188_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___lam__0(lean_object* v_addEntryFn_189_, lean_object* v_s_190_, lean_object* v_e_191_){
_start:
{
lean_object* v_fst_192_; lean_object* v_snd_193_; lean_object* v___x_195_; uint8_t v_isShared_196_; uint8_t v_isSharedCheck_202_; 
v_fst_192_ = lean_ctor_get(v_s_190_, 0);
v_snd_193_ = lean_ctor_get(v_s_190_, 1);
v_isSharedCheck_202_ = !lean_is_exclusive(v_s_190_);
if (v_isSharedCheck_202_ == 0)
{
v___x_195_ = v_s_190_;
v_isShared_196_ = v_isSharedCheck_202_;
goto v_resetjp_194_;
}
else
{
lean_inc(v_snd_193_);
lean_inc(v_fst_192_);
lean_dec(v_s_190_);
v___x_195_ = lean_box(0);
v_isShared_196_ = v_isSharedCheck_202_;
goto v_resetjp_194_;
}
v_resetjp_194_:
{
lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v___x_200_; 
lean_inc(v_e_191_);
v___x_197_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_197_, 0, v_e_191_);
lean_ctor_set(v___x_197_, 1, v_fst_192_);
v___x_198_ = lean_apply_2(v_addEntryFn_189_, v_snd_193_, v_e_191_);
if (v_isShared_196_ == 0)
{
lean_ctor_set(v___x_195_, 1, v___x_198_);
lean_ctor_set(v___x_195_, 0, v___x_197_);
v___x_200_ = v___x_195_;
goto v_reusejp_199_;
}
else
{
lean_object* v_reuseFailAlloc_201_; 
v_reuseFailAlloc_201_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_201_, 0, v___x_197_);
lean_ctor_set(v_reuseFailAlloc_201_, 1, v___x_198_);
v___x_200_ = v_reuseFailAlloc_201_;
goto v_reusejp_199_;
}
v_reusejp_199_:
{
return v___x_200_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___lam__1(lean_object* v_exportEntriesFnEx_x3f_203_, lean_object* v_toArrayFn_204_, lean_object* v_env_205_, lean_object* v_s_206_){
_start:
{
if (lean_obj_tag(v_exportEntriesFnEx_x3f_203_) == 0)
{
lean_object* v_fst_207_; lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___x_210_; 
lean_dec_ref(v_env_205_);
v_fst_207_ = lean_ctor_get(v_s_206_, 0);
lean_inc(v_fst_207_);
lean_dec_ref(v_s_206_);
v___x_208_ = l_List_reverse___redArg(v_fst_207_);
v___x_209_ = lean_apply_1(v_toArrayFn_204_, v___x_208_);
lean_inc_ref_n(v___x_209_, 2);
v___x_210_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_210_, 0, v___x_209_);
lean_ctor_set(v___x_210_, 1, v___x_209_);
lean_ctor_set(v___x_210_, 2, v___x_209_);
return v___x_210_;
}
else
{
lean_object* v_val_211_; lean_object* v_fst_212_; lean_object* v_snd_213_; lean_object* v___x_214_; lean_object* v___x_215_; 
lean_dec_ref(v_toArrayFn_204_);
v_val_211_ = lean_ctor_get(v_exportEntriesFnEx_x3f_203_, 0);
lean_inc(v_val_211_);
lean_dec_ref_known(v_exportEntriesFnEx_x3f_203_, 1);
v_fst_212_ = lean_ctor_get(v_s_206_, 0);
lean_inc(v_fst_212_);
v_snd_213_ = lean_ctor_get(v_s_206_, 1);
lean_inc(v_snd_213_);
lean_dec_ref(v_s_206_);
v___x_214_ = l_List_reverse___redArg(v_fst_212_);
v___x_215_ = lean_apply_3(v_val_211_, v_env_205_, v_snd_213_, v___x_214_);
return v___x_215_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___lam__2(lean_object* v_s_219_){
_start:
{
lean_object* v_fst_220_; lean_object* v___x_222_; uint8_t v_isShared_223_; uint8_t v_isSharedCheck_231_; 
v_fst_220_ = lean_ctor_get(v_s_219_, 0);
v_isSharedCheck_231_ = !lean_is_exclusive(v_s_219_);
if (v_isSharedCheck_231_ == 0)
{
lean_object* v_unused_232_; 
v_unused_232_ = lean_ctor_get(v_s_219_, 1);
lean_dec(v_unused_232_);
v___x_222_ = v_s_219_;
v_isShared_223_ = v_isSharedCheck_231_;
goto v_resetjp_221_;
}
else
{
lean_inc(v_fst_220_);
lean_dec(v_s_219_);
v___x_222_ = lean_box(0);
v_isShared_223_ = v_isSharedCheck_231_;
goto v_resetjp_221_;
}
v_resetjp_221_:
{
lean_object* v___x_224_; lean_object* v___x_225_; lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_229_; 
v___x_224_ = ((lean_object*)(l_Lean_registerSimplePersistentEnvExtension___redArg___lam__2___closed__1));
v___x_225_ = l_List_lengthTR___redArg(v_fst_220_);
lean_dec(v_fst_220_);
v___x_226_ = l_Nat_reprFast(v___x_225_);
lean_dec(v___x_225_);
v___x_227_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_227_, 0, v___x_226_);
if (v_isShared_223_ == 0)
{
lean_ctor_set_tag(v___x_222_, 5);
lean_ctor_set(v___x_222_, 1, v___x_227_);
lean_ctor_set(v___x_222_, 0, v___x_224_);
v___x_229_ = v___x_222_;
goto v_reusejp_228_;
}
else
{
lean_object* v_reuseFailAlloc_230_; 
v_reuseFailAlloc_230_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_230_, 0, v___x_224_);
lean_ctor_set(v_reuseFailAlloc_230_, 1, v___x_227_);
v___x_229_ = v_reuseFailAlloc_230_;
goto v_reusejp_228_;
}
v_reusejp_228_:
{
return v___x_229_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___lam__3(lean_object* v_x_235_){
_start:
{
lean_object* v___x_236_; 
v___x_236_ = ((lean_object*)(l_Lean_registerSimplePersistentEnvExtension___redArg___lam__3___closed__0));
return v___x_236_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___lam__3___boxed(lean_object* v_x_237_){
_start:
{
lean_object* v_res_238_; 
v_res_238_ = l_Lean_registerSimplePersistentEnvExtension___redArg___lam__3(v_x_237_);
lean_dec_ref(v_x_237_);
return v_res_238_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___lam__4(lean_object* v_addImportedFn_239_, lean_object* v___x_240_, lean_object* v_as_241_, lean_object* v___y_242_){
_start:
{
lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; 
v___x_244_ = lean_apply_1(v_addImportedFn_239_, v_as_241_);
v___x_245_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_245_, 0, v___x_240_);
lean_ctor_set(v___x_245_, 1, v___x_244_);
v___x_246_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_246_, 0, v___x_245_);
return v___x_246_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___lam__4___boxed(lean_object* v_addImportedFn_247_, lean_object* v___x_248_, lean_object* v_as_249_, lean_object* v___y_250_, lean_object* v___y_251_){
_start:
{
lean_object* v_res_252_; 
v_res_252_ = l_Lean_registerSimplePersistentEnvExtension___redArg___lam__4(v_addImportedFn_247_, v___x_248_, v_as_249_, v___y_250_);
lean_dec_ref(v___y_250_);
return v_res_252_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___lam__5(lean_object* v_val_253_, lean_object* v___y_254_, lean_object* v___y_255_, lean_object* v___y_256_, lean_object* v___y_257_){
_start:
{
lean_object* v_fst_258_; lean_object* v_snd_259_; lean_object* v_fst_260_; lean_object* v_snd_261_; lean_object* v_fst_262_; lean_object* v_newEntries_263_; lean_object* v___x_264_; lean_object* v_fst_265_; lean_object* v_snd_266_; lean_object* v___x_268_; uint8_t v_isShared_269_; uint8_t v_isSharedCheck_274_; 
v_fst_258_ = lean_ctor_get(v___y_257_, 0);
lean_inc(v_fst_258_);
v_snd_259_ = lean_ctor_get(v___y_257_, 1);
lean_inc(v_snd_259_);
lean_dec_ref(v___y_257_);
v_fst_260_ = lean_ctor_get(v___y_255_, 0);
lean_inc(v_fst_260_);
v_snd_261_ = lean_ctor_get(v___y_255_, 1);
lean_inc(v_snd_261_);
lean_dec_ref(v___y_255_);
v_fst_262_ = lean_ctor_get(v___y_254_, 0);
v_newEntries_263_ = l_Lean_takeNewEntries___redArg(v_fst_260_, v_fst_262_);
v___x_264_ = lean_apply_3(v_val_253_, v_newEntries_263_, v_snd_261_, v_snd_259_);
v_fst_265_ = lean_ctor_get(v___x_264_, 0);
v_snd_266_ = lean_ctor_get(v___x_264_, 1);
v_isSharedCheck_274_ = !lean_is_exclusive(v___x_264_);
if (v_isSharedCheck_274_ == 0)
{
v___x_268_ = v___x_264_;
v_isShared_269_ = v_isSharedCheck_274_;
goto v_resetjp_267_;
}
else
{
lean_inc(v_snd_266_);
lean_inc(v_fst_265_);
lean_dec(v___x_264_);
v___x_268_ = lean_box(0);
v_isShared_269_ = v_isSharedCheck_274_;
goto v_resetjp_267_;
}
v_resetjp_267_:
{
lean_object* v___x_270_; lean_object* v___x_272_; 
v___x_270_ = l_List_appendTR___redArg(v_fst_265_, v_fst_258_);
if (v_isShared_269_ == 0)
{
lean_ctor_set(v___x_268_, 0, v___x_270_);
v___x_272_ = v___x_268_;
goto v_reusejp_271_;
}
else
{
lean_object* v_reuseFailAlloc_273_; 
v_reuseFailAlloc_273_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_273_, 0, v___x_270_);
lean_ctor_set(v_reuseFailAlloc_273_, 1, v_snd_266_);
v___x_272_ = v_reuseFailAlloc_273_;
goto v_reusejp_271_;
}
v_reusejp_271_:
{
return v___x_272_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___lam__5___boxed(lean_object* v_val_275_, lean_object* v___y_276_, lean_object* v___y_277_, lean_object* v___y_278_, lean_object* v___y_279_){
_start:
{
lean_object* v_res_280_; 
v_res_280_ = l_Lean_registerSimplePersistentEnvExtension___redArg___lam__5(v_val_275_, v___y_276_, v___y_277_, v___y_278_, v___y_279_);
lean_dec(v___y_278_);
lean_dec_ref(v___y_276_);
return v_res_280_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg(lean_object* v_descr_285_){
_start:
{
lean_object* v_name_287_; lean_object* v_addEntryFn_288_; lean_object* v_addImportedFn_289_; lean_object* v_toArrayFn_290_; lean_object* v_exportEntriesFnEx_x3f_291_; lean_object* v_asyncMode_292_; lean_object* v_replay_x3f_293_; uint8_t v_logWrites_294_; lean_object* v___f_295_; lean_object* v___f_296_; lean_object* v___f_297_; lean_object* v___f_298_; lean_object* v___x_299_; lean_object* v___f_300_; lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___y_306_; 
v_name_287_ = lean_ctor_get(v_descr_285_, 0);
lean_inc(v_name_287_);
v_addEntryFn_288_ = lean_ctor_get(v_descr_285_, 1);
lean_inc(v_addEntryFn_288_);
v_addImportedFn_289_ = lean_ctor_get(v_descr_285_, 2);
lean_inc_n(v_addImportedFn_289_, 2);
v_toArrayFn_290_ = lean_ctor_get(v_descr_285_, 3);
lean_inc_ref(v_toArrayFn_290_);
v_exportEntriesFnEx_x3f_291_ = lean_ctor_get(v_descr_285_, 4);
lean_inc(v_exportEntriesFnEx_x3f_291_);
v_asyncMode_292_ = lean_ctor_get(v_descr_285_, 5);
lean_inc(v_asyncMode_292_);
v_replay_x3f_293_ = lean_ctor_get(v_descr_285_, 6);
lean_inc(v_replay_x3f_293_);
v_logWrites_294_ = lean_ctor_get_uint8(v_descr_285_, sizeof(void*)*7);
lean_dec_ref(v_descr_285_);
v___f_295_ = lean_alloc_closure((void*)(l_Lean_registerSimplePersistentEnvExtension___redArg___lam__0), 3, 1);
lean_closure_set(v___f_295_, 0, v_addEntryFn_288_);
v___f_296_ = lean_alloc_closure((void*)(l_Lean_registerSimplePersistentEnvExtension___redArg___lam__1), 4, 2);
lean_closure_set(v___f_296_, 0, v_exportEntriesFnEx_x3f_291_);
lean_closure_set(v___f_296_, 1, v_toArrayFn_290_);
v___f_297_ = ((lean_object*)(l_Lean_registerSimplePersistentEnvExtension___redArg___closed__0));
v___f_298_ = ((lean_object*)(l_Lean_registerSimplePersistentEnvExtension___redArg___closed__1));
v___x_299_ = lean_box(0);
v___f_300_ = lean_alloc_closure((void*)(l_Lean_registerSimplePersistentEnvExtension___redArg___lam__4___boxed), 5, 2);
lean_closure_set(v___f_300_, 0, v_addImportedFn_289_);
lean_closure_set(v___f_300_, 1, v___x_299_);
v___x_301_ = ((lean_object*)(l_Lean_registerSimplePersistentEnvExtension___redArg___closed__2));
v___x_302_ = lean_apply_1(v_addImportedFn_289_, v___x_301_);
v___x_303_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_303_, 0, v___x_299_);
lean_ctor_set(v___x_303_, 1, v___x_302_);
v___x_304_ = lean_alloc_closure((void*)(l_instMonadEIO___aux__5___boxed), 4, 3);
lean_closure_set(v___x_304_, 0, lean_box(0));
lean_closure_set(v___x_304_, 1, lean_box(0));
lean_closure_set(v___x_304_, 2, v___x_303_);
if (lean_obj_tag(v_replay_x3f_293_) == 0)
{
lean_object* v___x_311_; 
v___x_311_ = lean_box(0);
v___y_306_ = v___x_311_;
goto v___jp_305_;
}
else
{
lean_object* v_val_312_; lean_object* v___x_314_; uint8_t v_isShared_315_; uint8_t v_isSharedCheck_320_; 
v_val_312_ = lean_ctor_get(v_replay_x3f_293_, 0);
v_isSharedCheck_320_ = !lean_is_exclusive(v_replay_x3f_293_);
if (v_isSharedCheck_320_ == 0)
{
v___x_314_ = v_replay_x3f_293_;
v_isShared_315_ = v_isSharedCheck_320_;
goto v_resetjp_313_;
}
else
{
lean_inc(v_val_312_);
lean_dec(v_replay_x3f_293_);
v___x_314_ = lean_box(0);
v_isShared_315_ = v_isSharedCheck_320_;
goto v_resetjp_313_;
}
v_resetjp_313_:
{
lean_object* v___f_316_; lean_object* v___x_318_; 
v___f_316_ = lean_alloc_closure((void*)(l_Lean_registerSimplePersistentEnvExtension___redArg___lam__5___boxed), 5, 1);
lean_closure_set(v___f_316_, 0, v_val_312_);
if (v_isShared_315_ == 0)
{
lean_ctor_set(v___x_314_, 0, v___f_316_);
v___x_318_ = v___x_314_;
goto v_reusejp_317_;
}
else
{
lean_object* v_reuseFailAlloc_319_; 
v_reuseFailAlloc_319_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_319_, 0, v___f_316_);
v___x_318_ = v_reuseFailAlloc_319_;
goto v_reusejp_317_;
}
v_reusejp_317_:
{
v___y_306_ = v___x_318_;
goto v___jp_305_;
}
}
}
v___jp_305_:
{
uint8_t v___x_307_; lean_object* v___x_308_; lean_object* v___x_309_; lean_object* v___x_310_; 
v___x_307_ = 0;
v___x_308_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_308_, 0, v_name_287_);
lean_ctor_set(v___x_308_, 1, v___x_304_);
lean_ctor_set(v___x_308_, 2, v___f_300_);
lean_ctor_set(v___x_308_, 3, v___f_295_);
lean_ctor_set(v___x_308_, 4, v___f_296_);
lean_ctor_set(v___x_308_, 5, v___f_297_);
lean_ctor_set(v___x_308_, 6, v_asyncMode_292_);
lean_ctor_set(v___x_308_, 7, v___y_306_);
lean_ctor_set_uint8(v___x_308_, sizeof(void*)*8, v___x_307_);
lean_ctor_set_uint8(v___x_308_, sizeof(void*)*8 + 1, v_logWrites_294_);
v___x_309_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_309_, 0, v___x_308_);
lean_ctor_set(v___x_309_, 1, v___f_298_);
v___x_310_ = l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_309_);
return v___x_310_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___boxed(lean_object* v_descr_321_, lean_object* v_a_322_){
_start:
{
lean_object* v_res_323_; 
v_res_323_ = l_Lean_registerSimplePersistentEnvExtension___redArg(v_descr_321_);
return v_res_323_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension(lean_object* v_00_u03b1_324_, lean_object* v_00_u03c3_325_, lean_object* v_inst_326_, lean_object* v_descr_327_){
_start:
{
lean_object* v___x_329_; 
v___x_329_ = l_Lean_registerSimplePersistentEnvExtension___redArg(v_descr_327_);
return v___x_329_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___boxed(lean_object* v_00_u03b1_330_, lean_object* v_00_u03c3_331_, lean_object* v_inst_332_, lean_object* v_descr_333_, lean_object* v_a_334_){
_start:
{
lean_object* v_res_335_; 
v_res_335_ = l_Lean_registerSimplePersistentEnvExtension(v_00_u03b1_330_, v_00_u03c3_331_, v_inst_332_, v_descr_333_);
lean_dec(v_inst_332_);
return v_res_335_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__0(lean_object* v_x_339_, lean_object* v___y_340_){
_start:
{
lean_object* v___x_342_; lean_object* v___x_343_; 
v___x_342_ = ((lean_object*)(l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__0___closed__1));
v___x_343_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_343_, 0, v___x_342_);
return v___x_343_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__0___boxed(lean_object* v_x_344_, lean_object* v___y_345_, lean_object* v___y_346_){
_start:
{
lean_object* v_res_347_; 
v_res_347_ = l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__0(v_x_344_, v___y_345_);
lean_dec_ref(v___y_345_);
lean_dec_ref(v_x_344_);
return v_res_347_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__1(lean_object* v_s_348_, lean_object* v_x_349_){
_start:
{
lean_inc_ref(v_s_348_);
return v_s_348_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__1___boxed(lean_object* v_s_350_, lean_object* v_x_351_){
_start:
{
lean_object* v_res_352_; 
v_res_352_ = l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__1(v_s_350_, v_x_351_);
lean_dec(v_x_351_);
lean_dec_ref(v_s_350_);
return v_res_352_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__2(lean_object* v_x_355_, lean_object* v_x_356_){
_start:
{
lean_object* v___x_357_; 
v___x_357_ = ((lean_object*)(l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__2___closed__0));
return v___x_357_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__2___boxed(lean_object* v_x_358_, lean_object* v_x_359_){
_start:
{
lean_object* v_res_360_; 
v_res_360_ = l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__2(v_x_358_, v_x_359_);
lean_dec_ref(v_x_359_);
lean_dec_ref(v_x_358_);
return v_res_360_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__3(lean_object* v_x_361_){
_start:
{
lean_object* v___x_362_; 
v___x_362_ = lean_box(0);
return v___x_362_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__3___boxed(lean_object* v_x_363_){
_start:
{
lean_object* v_res_364_; 
v_res_364_ = l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__3(v_x_363_);
lean_dec_ref(v_x_363_);
return v_res_364_;
}
}
static lean_object* _init_l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__4(void){
_start:
{
lean_object* v___x_369_; 
v___x_369_ = l_Lean_instInhabitedEnvExtension_default___redArg();
return v___x_369_;
}
}
static lean_object* _init_l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__5(void){
_start:
{
lean_object* v___f_370_; lean_object* v___f_371_; lean_object* v___f_372_; lean_object* v___f_373_; lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v___x_376_; 
v___f_370_ = ((lean_object*)(l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__3));
v___f_371_ = ((lean_object*)(l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__2));
v___f_372_ = ((lean_object*)(l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__1));
v___f_373_ = ((lean_object*)(l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__0));
v___x_374_ = lean_box(0);
v___x_375_ = lean_obj_once(&l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__4, &l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__4_once, _init_l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__4);
v___x_376_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_376_, 0, v___x_375_);
lean_ctor_set(v___x_376_, 1, v___x_374_);
lean_ctor_set(v___x_376_, 2, v___f_373_);
lean_ctor_set(v___x_376_, 3, v___f_372_);
lean_ctor_set(v___x_376_, 4, v___f_371_);
lean_ctor_set(v___x_376_, 5, v___f_370_);
return v___x_376_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg(){
_start:
{
lean_object* v___x_378_; 
v___x_378_ = lean_obj_once(&l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__5, &l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__5_once, _init_l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__5);
return v___x_378_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___boxed(lean_object* v___dummy_379_){
_start:
{
lean_object* v_res_380_; 
v_res_380_ = l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg();
return v_res_380_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1(lean_object* v_00_u03b1_381_, lean_object* v_00_u03c3_382_){
_start:
{
lean_object* v___x_383_; 
v___x_383_ = lean_obj_once(&l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__5, &l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__5_once, _init_l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__5);
return v___x_383_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___redArg(){
_start:
{
lean_object* v___x_385_; 
v___x_385_ = lean_obj_once(&l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__5, &l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__5_once, _init_l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__5);
return v___x_385_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___redArg___boxed(lean_object* v___dummy_386_){
_start:
{
lean_object* v_res_387_; 
v_res_387_ = l_Lean_SimplePersistentEnvExtension_instInhabited___redArg();
return v_res_387_;
}
}
static lean_object* _init_l_Lean_SimplePersistentEnvExtension_instInhabited___closed__0(void){
_start:
{
lean_object* v___x_388_; 
v___x_388_ = l_Lean_SimplePersistentEnvExtension_instInhabited___redArg();
return v___x_388_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited(lean_object* v_00_u03b1_389_, lean_object* v_00_u03c3_390_, lean_object* v_inst_391_){
_start:
{
lean_object* v___x_392_; 
v___x_392_ = lean_obj_once(&l_Lean_SimplePersistentEnvExtension_instInhabited___closed__0, &l_Lean_SimplePersistentEnvExtension_instInhabited___closed__0_once, _init_l_Lean_SimplePersistentEnvExtension_instInhabited___closed__0);
return v___x_392_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___boxed(lean_object* v_00_u03b1_393_, lean_object* v_00_u03c3_394_, lean_object* v_inst_395_){
_start:
{
lean_object* v_res_396_; 
v_res_396_ = l_Lean_SimplePersistentEnvExtension_instInhabited(v_00_u03b1_393_, v_00_u03c3_394_, v_inst_395_);
lean_dec(v_inst_395_);
return v_res_396_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_getEntries___redArg(lean_object* v_inst_397_, lean_object* v_ext_398_, lean_object* v_env_399_, lean_object* v_asyncMode_400_){
_start:
{
lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v___x_403_; uint8_t v___x_404_; lean_object* v___x_405_; lean_object* v_fst_406_; 
v___x_401_ = lean_box(0);
v___x_402_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_402_, 0, v___x_401_);
lean_ctor_set(v___x_402_, 1, v_inst_397_);
v___x_403_ = lean_box(0);
v___x_404_ = 0;
v___x_405_ = l_Lean_PersistentEnvExtension_getState___redArg(v___x_402_, v_ext_398_, v_env_399_, v_asyncMode_400_, v___x_403_, v___x_404_);
v_fst_406_ = lean_ctor_get(v___x_405_, 0);
lean_inc(v_fst_406_);
lean_dec(v___x_405_);
return v_fst_406_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_getEntries___redArg___boxed(lean_object* v_inst_407_, lean_object* v_ext_408_, lean_object* v_env_409_, lean_object* v_asyncMode_410_){
_start:
{
lean_object* v_res_411_; 
v_res_411_ = l_Lean_SimplePersistentEnvExtension_getEntries___redArg(v_inst_407_, v_ext_408_, v_env_409_, v_asyncMode_410_);
lean_dec(v_asyncMode_410_);
lean_dec_ref(v_ext_408_);
return v_res_411_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_getEntries(lean_object* v_00_u03b1_412_, lean_object* v_00_u03c3_413_, lean_object* v_inst_414_, lean_object* v_ext_415_, lean_object* v_env_416_, lean_object* v_asyncMode_417_){
_start:
{
lean_object* v___x_418_; 
v___x_418_ = l_Lean_SimplePersistentEnvExtension_getEntries___redArg(v_inst_414_, v_ext_415_, v_env_416_, v_asyncMode_417_);
return v___x_418_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_getEntries___boxed(lean_object* v_00_u03b1_419_, lean_object* v_00_u03c3_420_, lean_object* v_inst_421_, lean_object* v_ext_422_, lean_object* v_env_423_, lean_object* v_asyncMode_424_){
_start:
{
lean_object* v_res_425_; 
v_res_425_ = l_Lean_SimplePersistentEnvExtension_getEntries(v_00_u03b1_419_, v_00_u03c3_420_, v_inst_421_, v_ext_422_, v_env_423_, v_asyncMode_424_);
lean_dec(v_asyncMode_424_);
lean_dec_ref(v_ext_422_);
return v_res_425_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_getState___redArg(lean_object* v_inst_426_, lean_object* v_ext_427_, lean_object* v_env_428_, lean_object* v_asyncMode_429_, lean_object* v_asyncDecl_430_){
_start:
{
lean_object* v___x_431_; lean_object* v___x_432_; uint8_t v___x_433_; lean_object* v___x_434_; lean_object* v_snd_435_; 
v___x_431_ = lean_box(0);
v___x_432_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_432_, 0, v___x_431_);
lean_ctor_set(v___x_432_, 1, v_inst_426_);
v___x_433_ = 0;
v___x_434_ = l_Lean_PersistentEnvExtension_getState___redArg(v___x_432_, v_ext_427_, v_env_428_, v_asyncMode_429_, v_asyncDecl_430_, v___x_433_);
v_snd_435_ = lean_ctor_get(v___x_434_, 1);
lean_inc(v_snd_435_);
lean_dec(v___x_434_);
return v_snd_435_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_getState___redArg___boxed(lean_object* v_inst_436_, lean_object* v_ext_437_, lean_object* v_env_438_, lean_object* v_asyncMode_439_, lean_object* v_asyncDecl_440_){
_start:
{
lean_object* v_res_441_; 
v_res_441_ = l_Lean_SimplePersistentEnvExtension_getState___redArg(v_inst_436_, v_ext_437_, v_env_438_, v_asyncMode_439_, v_asyncDecl_440_);
lean_dec(v_asyncMode_439_);
lean_dec_ref(v_ext_437_);
return v_res_441_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_getState(lean_object* v_00_u03b1_442_, lean_object* v_00_u03c3_443_, lean_object* v_inst_444_, lean_object* v_ext_445_, lean_object* v_env_446_, lean_object* v_asyncMode_447_, lean_object* v_asyncDecl_448_){
_start:
{
lean_object* v___x_449_; 
v___x_449_ = l_Lean_SimplePersistentEnvExtension_getState___redArg(v_inst_444_, v_ext_445_, v_env_446_, v_asyncMode_447_, v_asyncDecl_448_);
return v___x_449_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_getState___boxed(lean_object* v_00_u03b1_450_, lean_object* v_00_u03c3_451_, lean_object* v_inst_452_, lean_object* v_ext_453_, lean_object* v_env_454_, lean_object* v_asyncMode_455_, lean_object* v_asyncDecl_456_){
_start:
{
lean_object* v_res_457_; 
v_res_457_ = l_Lean_SimplePersistentEnvExtension_getState(v_00_u03b1_450_, v_00_u03c3_451_, v_inst_452_, v_ext_453_, v_env_454_, v_asyncMode_455_, v_asyncDecl_456_);
lean_dec(v_asyncMode_455_);
lean_dec_ref(v_ext_453_);
return v_res_457_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_setState___redArg___lam__0(lean_object* v_s_458_, lean_object* v_ps_459_){
_start:
{
lean_object* v_state_460_; lean_object* v_importedEntries_461_; lean_object* v___x_463_; uint8_t v_isShared_464_; uint8_t v_isSharedCheck_477_; 
v_state_460_ = lean_ctor_get(v_ps_459_, 1);
v_importedEntries_461_ = lean_ctor_get(v_ps_459_, 0);
v_isSharedCheck_477_ = !lean_is_exclusive(v_ps_459_);
if (v_isSharedCheck_477_ == 0)
{
v___x_463_ = v_ps_459_;
v_isShared_464_ = v_isSharedCheck_477_;
goto v_resetjp_462_;
}
else
{
lean_inc(v_state_460_);
lean_inc(v_importedEntries_461_);
lean_dec(v_ps_459_);
v___x_463_ = lean_box(0);
v_isShared_464_ = v_isSharedCheck_477_;
goto v_resetjp_462_;
}
v_resetjp_462_:
{
lean_object* v_fst_465_; lean_object* v___x_467_; uint8_t v_isShared_468_; uint8_t v_isSharedCheck_475_; 
v_fst_465_ = lean_ctor_get(v_state_460_, 0);
v_isSharedCheck_475_ = !lean_is_exclusive(v_state_460_);
if (v_isSharedCheck_475_ == 0)
{
lean_object* v_unused_476_; 
v_unused_476_ = lean_ctor_get(v_state_460_, 1);
lean_dec(v_unused_476_);
v___x_467_ = v_state_460_;
v_isShared_468_ = v_isSharedCheck_475_;
goto v_resetjp_466_;
}
else
{
lean_inc(v_fst_465_);
lean_dec(v_state_460_);
v___x_467_ = lean_box(0);
v_isShared_468_ = v_isSharedCheck_475_;
goto v_resetjp_466_;
}
v_resetjp_466_:
{
lean_object* v___x_470_; 
if (v_isShared_468_ == 0)
{
lean_ctor_set(v___x_467_, 1, v_s_458_);
v___x_470_ = v___x_467_;
goto v_reusejp_469_;
}
else
{
lean_object* v_reuseFailAlloc_474_; 
v_reuseFailAlloc_474_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_474_, 0, v_fst_465_);
lean_ctor_set(v_reuseFailAlloc_474_, 1, v_s_458_);
v___x_470_ = v_reuseFailAlloc_474_;
goto v_reusejp_469_;
}
v_reusejp_469_:
{
lean_object* v___x_472_; 
if (v_isShared_464_ == 0)
{
lean_ctor_set(v___x_463_, 1, v___x_470_);
v___x_472_ = v___x_463_;
goto v_reusejp_471_;
}
else
{
lean_object* v_reuseFailAlloc_473_; 
v_reuseFailAlloc_473_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_473_, 0, v_importedEntries_461_);
lean_ctor_set(v_reuseFailAlloc_473_, 1, v___x_470_);
v___x_472_ = v_reuseFailAlloc_473_;
goto v_reusejp_471_;
}
v_reusejp_471_:
{
return v___x_472_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_setState___redArg(lean_object* v_ext_478_, lean_object* v_env_479_, lean_object* v_s_480_){
_start:
{
lean_object* v_toEnvExtension_481_; lean_object* v_asyncMode_482_; uint8_t v_logWrites_483_; lean_object* v___f_484_; lean_object* v___x_485_; uint8_t v___x_486_; 
v_toEnvExtension_481_ = lean_ctor_get(v_ext_478_, 0);
lean_inc_ref(v_toEnvExtension_481_);
lean_dec_ref(v_ext_478_);
v_asyncMode_482_ = lean_ctor_get(v_toEnvExtension_481_, 2);
lean_inc(v_asyncMode_482_);
v_logWrites_483_ = lean_ctor_get_uint8(v_toEnvExtension_481_, sizeof(void*)*6);
v___f_484_ = lean_alloc_closure((void*)(l_Lean_SimplePersistentEnvExtension_setState___redArg___lam__0), 2, 1);
lean_closure_set(v___f_484_, 0, v_s_480_);
v___x_485_ = lean_box(0);
v___x_486_ = 1;
if (v_logWrites_483_ == 0)
{
lean_object* v___x_487_; 
v___x_487_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_481_, v_env_479_, v___f_484_, v_asyncMode_482_, v___x_485_, v___x_486_);
lean_dec(v_asyncMode_482_);
return v___x_487_;
}
else
{
lean_object* v___x_488_; lean_object* v___x_489_; 
lean_inc_ref(v_toEnvExtension_481_);
v___x_488_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_481_, v_env_479_);
lean_dec_ref(v_env_479_);
v___x_489_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_481_, v___x_488_, v___f_484_, v_asyncMode_482_, v___x_485_, v___x_486_);
lean_dec(v_asyncMode_482_);
return v___x_489_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_setState(lean_object* v_00_u03b1_490_, lean_object* v_00_u03c3_491_, lean_object* v_ext_492_, lean_object* v_env_493_, lean_object* v_s_494_){
_start:
{
lean_object* v___x_495_; 
v___x_495_ = l_Lean_SimplePersistentEnvExtension_setState___redArg(v_ext_492_, v_env_493_, v_s_494_);
return v___x_495_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_modifyState___redArg___lam__0(lean_object* v_f_496_, lean_object* v_ps_497_){
_start:
{
lean_object* v_state_498_; lean_object* v_importedEntries_499_; lean_object* v___x_501_; uint8_t v_isShared_502_; uint8_t v_isSharedCheck_516_; 
v_state_498_ = lean_ctor_get(v_ps_497_, 1);
v_importedEntries_499_ = lean_ctor_get(v_ps_497_, 0);
v_isSharedCheck_516_ = !lean_is_exclusive(v_ps_497_);
if (v_isSharedCheck_516_ == 0)
{
v___x_501_ = v_ps_497_;
v_isShared_502_ = v_isSharedCheck_516_;
goto v_resetjp_500_;
}
else
{
lean_inc(v_state_498_);
lean_inc(v_importedEntries_499_);
lean_dec(v_ps_497_);
v___x_501_ = lean_box(0);
v_isShared_502_ = v_isSharedCheck_516_;
goto v_resetjp_500_;
}
v_resetjp_500_:
{
lean_object* v_fst_503_; lean_object* v_snd_504_; lean_object* v___x_506_; uint8_t v_isShared_507_; uint8_t v_isSharedCheck_515_; 
v_fst_503_ = lean_ctor_get(v_state_498_, 0);
v_snd_504_ = lean_ctor_get(v_state_498_, 1);
v_isSharedCheck_515_ = !lean_is_exclusive(v_state_498_);
if (v_isSharedCheck_515_ == 0)
{
v___x_506_ = v_state_498_;
v_isShared_507_ = v_isSharedCheck_515_;
goto v_resetjp_505_;
}
else
{
lean_inc(v_snd_504_);
lean_inc(v_fst_503_);
lean_dec(v_state_498_);
v___x_506_ = lean_box(0);
v_isShared_507_ = v_isSharedCheck_515_;
goto v_resetjp_505_;
}
v_resetjp_505_:
{
lean_object* v___x_508_; lean_object* v___x_510_; 
v___x_508_ = lean_apply_1(v_f_496_, v_snd_504_);
if (v_isShared_507_ == 0)
{
lean_ctor_set(v___x_506_, 1, v___x_508_);
v___x_510_ = v___x_506_;
goto v_reusejp_509_;
}
else
{
lean_object* v_reuseFailAlloc_514_; 
v_reuseFailAlloc_514_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_514_, 0, v_fst_503_);
lean_ctor_set(v_reuseFailAlloc_514_, 1, v___x_508_);
v___x_510_ = v_reuseFailAlloc_514_;
goto v_reusejp_509_;
}
v_reusejp_509_:
{
lean_object* v___x_512_; 
if (v_isShared_502_ == 0)
{
lean_ctor_set(v___x_501_, 1, v___x_510_);
v___x_512_ = v___x_501_;
goto v_reusejp_511_;
}
else
{
lean_object* v_reuseFailAlloc_513_; 
v_reuseFailAlloc_513_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_513_, 0, v_importedEntries_499_);
lean_ctor_set(v_reuseFailAlloc_513_, 1, v___x_510_);
v___x_512_ = v_reuseFailAlloc_513_;
goto v_reusejp_511_;
}
v_reusejp_511_:
{
return v___x_512_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_modifyState___redArg(lean_object* v_ext_517_, lean_object* v_env_518_, lean_object* v_f_519_){
_start:
{
lean_object* v_toEnvExtension_520_; lean_object* v_asyncMode_521_; uint8_t v_logWrites_522_; lean_object* v___f_523_; lean_object* v___x_524_; uint8_t v___x_525_; 
v_toEnvExtension_520_ = lean_ctor_get(v_ext_517_, 0);
lean_inc_ref(v_toEnvExtension_520_);
lean_dec_ref(v_ext_517_);
v_asyncMode_521_ = lean_ctor_get(v_toEnvExtension_520_, 2);
lean_inc(v_asyncMode_521_);
v_logWrites_522_ = lean_ctor_get_uint8(v_toEnvExtension_520_, sizeof(void*)*6);
v___f_523_ = lean_alloc_closure((void*)(l_Lean_SimplePersistentEnvExtension_modifyState___redArg___lam__0), 2, 1);
lean_closure_set(v___f_523_, 0, v_f_519_);
v___x_524_ = lean_box(0);
v___x_525_ = 1;
if (v_logWrites_522_ == 0)
{
lean_object* v___x_526_; 
v___x_526_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_520_, v_env_518_, v___f_523_, v_asyncMode_521_, v___x_524_, v___x_525_);
lean_dec(v_asyncMode_521_);
return v___x_526_;
}
else
{
lean_object* v___x_527_; lean_object* v___x_528_; 
lean_inc_ref(v_toEnvExtension_520_);
v___x_527_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_520_, v_env_518_);
lean_dec_ref(v_env_518_);
v___x_528_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_520_, v___x_527_, v___f_523_, v_asyncMode_521_, v___x_524_, v___x_525_);
lean_dec(v_asyncMode_521_);
return v___x_528_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_modifyState(lean_object* v_00_u03b1_529_, lean_object* v_00_u03c3_530_, lean_object* v_ext_531_, lean_object* v_env_532_, lean_object* v_f_533_){
_start:
{
lean_object* v___x_534_; 
v___x_534_ = l_Lean_SimplePersistentEnvExtension_modifyState___redArg(v_ext_531_, v_env_532_, v_f_533_);
return v___x_534_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByName_x3f_goUSize___redArg(lean_object* v_entries_535_, lean_object* v_declName_536_, size_t v_lo_537_, size_t v_hi_538_){
_start:
{
size_t v___x_539_; size_t v___x_540_; size_t v_m_541_; lean_object* v_e_542_; lean_object* v_fst_543_; uint8_t v___x_544_; 
v___x_539_ = lean_usize_add(v_lo_537_, v_hi_538_);
v___x_540_ = ((size_t)1ULL);
v_m_541_ = lean_usize_shift_right(v___x_539_, v___x_540_);
v_e_542_ = lean_array_uget_borrowed(v_entries_535_, v_m_541_);
v_fst_543_ = lean_ctor_get(v_e_542_, 0);
v___x_544_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_fst_543_, v_declName_536_);
switch(v___x_544_)
{
case 0:
{
size_t v___x_545_; uint8_t v___x_546_; 
v___x_545_ = lean_usize_add(v_m_541_, v___x_540_);
v___x_546_ = lean_usize_dec_le(v___x_545_, v_hi_538_);
if (v___x_546_ == 0)
{
lean_object* v___x_547_; 
v___x_547_ = lean_box(0);
return v___x_547_;
}
else
{
v_lo_537_ = v___x_545_;
goto _start;
}
}
case 1:
{
lean_object* v___x_549_; 
lean_inc(v_e_542_);
v___x_549_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_549_, 0, v_e_542_);
return v___x_549_;
}
default: 
{
uint8_t v___x_550_; 
v___x_550_ = lean_usize_dec_lt(v_lo_537_, v_m_541_);
if (v___x_550_ == 0)
{
lean_object* v___x_551_; 
v___x_551_ = lean_box(0);
return v___x_551_;
}
else
{
size_t v___x_552_; 
v___x_552_ = lean_usize_sub(v_m_541_, v___x_540_);
v_hi_538_ = v___x_552_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByName_x3f_goUSize___redArg___boxed(lean_object* v_entries_554_, lean_object* v_declName_555_, lean_object* v_lo_556_, lean_object* v_hi_557_){
_start:
{
size_t v_lo_boxed_558_; size_t v_hi_boxed_559_; lean_object* v_res_560_; 
v_lo_boxed_558_ = lean_unbox_usize(v_lo_556_);
lean_dec(v_lo_556_);
v_hi_boxed_559_ = lean_unbox_usize(v_hi_557_);
lean_dec(v_hi_557_);
v_res_560_ = l___private_Lean_EnvExtension_0__Lean_findSortedByName_x3f_goUSize___redArg(v_entries_554_, v_declName_555_, v_lo_boxed_558_, v_hi_boxed_559_);
lean_dec(v_declName_555_);
lean_dec_ref(v_entries_554_);
return v_res_560_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByName_x3f_goUSize(lean_object* v_00_u03b1_561_, lean_object* v_entries_562_, lean_object* v_declName_563_, lean_object* v_hsize_564_, size_t v_lo_565_, size_t v_hi_566_, lean_object* v_hlo_567_, lean_object* v_hhi_568_){
_start:
{
lean_object* v___x_569_; 
v___x_569_ = l___private_Lean_EnvExtension_0__Lean_findSortedByName_x3f_goUSize___redArg(v_entries_562_, v_declName_563_, v_lo_565_, v_hi_566_);
return v___x_569_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByName_x3f_goUSize___boxed(lean_object* v_00_u03b1_570_, lean_object* v_entries_571_, lean_object* v_declName_572_, lean_object* v_hsize_573_, lean_object* v_lo_574_, lean_object* v_hi_575_, lean_object* v_hlo_576_, lean_object* v_hhi_577_){
_start:
{
size_t v_lo_boxed_578_; size_t v_hi_boxed_579_; lean_object* v_res_580_; 
v_lo_boxed_578_ = lean_unbox_usize(v_lo_574_);
lean_dec(v_lo_574_);
v_hi_boxed_579_ = lean_unbox_usize(v_hi_575_);
lean_dec(v_hi_575_);
v_res_580_ = l___private_Lean_EnvExtension_0__Lean_findSortedByName_x3f_goUSize(v_00_u03b1_570_, v_entries_571_, v_declName_572_, v_hsize_573_, v_lo_boxed_578_, v_hi_boxed_579_, v_hlo_576_, v_hhi_577_);
lean_dec(v_declName_572_);
lean_dec_ref(v_entries_571_);
return v_res_580_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByName_x3f_go___redArg(lean_object* v_entries_581_, lean_object* v_declName_582_, lean_object* v_lo_583_, lean_object* v_hi_584_){
_start:
{
lean_object* v___x_585_; lean_object* v___x_586_; lean_object* v_m_587_; lean_object* v_e_588_; lean_object* v_fst_589_; uint8_t v___x_590_; 
v___x_585_ = lean_nat_add(v_lo_583_, v_hi_584_);
v___x_586_ = lean_unsigned_to_nat(1u);
v_m_587_ = lean_nat_shiftr(v___x_585_, v___x_586_);
lean_dec(v___x_585_);
v_e_588_ = lean_array_fget_borrowed(v_entries_581_, v_m_587_);
v_fst_589_ = lean_ctor_get(v_e_588_, 0);
v___x_590_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_fst_589_, v_declName_582_);
switch(v___x_590_)
{
case 0:
{
lean_object* v___x_591_; uint8_t v___x_592_; 
lean_dec(v_lo_583_);
v___x_591_ = lean_nat_add(v_m_587_, v___x_586_);
lean_dec(v_m_587_);
v___x_592_ = lean_nat_dec_le(v___x_591_, v_hi_584_);
if (v___x_592_ == 0)
{
lean_object* v___x_593_; 
lean_dec(v___x_591_);
lean_dec(v_hi_584_);
v___x_593_ = lean_box(0);
return v___x_593_;
}
else
{
v_lo_583_ = v___x_591_;
goto _start;
}
}
case 1:
{
lean_object* v___x_595_; 
lean_dec(v_m_587_);
lean_dec(v_hi_584_);
lean_dec(v_lo_583_);
lean_inc(v_e_588_);
v___x_595_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_595_, 0, v_e_588_);
return v___x_595_;
}
default: 
{
lean_object* v___x_596_; uint8_t v___x_597_; 
lean_dec(v_hi_584_);
v___x_596_ = lean_unsigned_to_nat(0u);
v___x_597_ = lean_nat_dec_eq(v_m_587_, v___x_596_);
if (v___x_597_ == 0)
{
lean_object* v___x_598_; uint8_t v___x_599_; 
v___x_598_ = lean_nat_sub(v_m_587_, v___x_586_);
lean_dec(v_m_587_);
v___x_599_ = lean_nat_dec_lt(v___x_598_, v_lo_583_);
if (v___x_599_ == 0)
{
v_hi_584_ = v___x_598_;
goto _start;
}
else
{
lean_object* v___x_601_; 
lean_dec(v___x_598_);
lean_dec(v_lo_583_);
v___x_601_ = lean_box(0);
return v___x_601_;
}
}
else
{
lean_object* v___x_602_; 
lean_dec(v_m_587_);
lean_dec(v_lo_583_);
v___x_602_ = lean_box(0);
return v___x_602_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByName_x3f_go___redArg___boxed(lean_object* v_entries_603_, lean_object* v_declName_604_, lean_object* v_lo_605_, lean_object* v_hi_606_){
_start:
{
lean_object* v_res_607_; 
v_res_607_ = l___private_Lean_EnvExtension_0__Lean_findSortedByName_x3f_go___redArg(v_entries_603_, v_declName_604_, v_lo_605_, v_hi_606_);
lean_dec(v_declName_604_);
lean_dec_ref(v_entries_603_);
return v_res_607_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByName_x3f_go(lean_object* v_00_u03b1_608_, lean_object* v_entries_609_, lean_object* v_declName_610_, lean_object* v_lo_611_, lean_object* v_hi_612_, lean_object* v_hlo_613_, lean_object* v_hhi_614_){
_start:
{
lean_object* v___x_615_; 
v___x_615_ = l___private_Lean_EnvExtension_0__Lean_findSortedByName_x3f_go___redArg(v_entries_609_, v_declName_610_, v_lo_611_, v_hi_612_);
return v___x_615_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByName_x3f_go___boxed(lean_object* v_00_u03b1_616_, lean_object* v_entries_617_, lean_object* v_declName_618_, lean_object* v_lo_619_, lean_object* v_hi_620_, lean_object* v_hlo_621_, lean_object* v_hhi_622_){
_start:
{
lean_object* v_res_623_; 
v_res_623_ = l___private_Lean_EnvExtension_0__Lean_findSortedByName_x3f_go(v_00_u03b1_616_, v_entries_617_, v_declName_618_, v_lo_619_, v_hi_620_, v_hlo_621_, v_hhi_622_);
lean_dec(v_declName_618_);
lean_dec_ref(v_entries_617_);
return v_res_623_;
}
}
LEAN_EXPORT lean_object* l_Lean_findSortedByName_x3f___redArg(lean_object* v_entries_624_, lean_object* v_declName_625_){
_start:
{
lean_object* v___x_626_; lean_object* v___x_627_; uint8_t v___x_628_; 
v___x_626_ = lean_unsigned_to_nat(0u);
v___x_627_ = lean_array_get_size(v_entries_624_);
v___x_628_ = lean_nat_dec_lt(v___x_626_, v___x_627_);
if (v___x_628_ == 0)
{
lean_object* v___x_629_; 
v___x_629_ = lean_box(0);
return v___x_629_;
}
else
{
lean_object* v___x_630_; uint8_t v___x_631_; 
v___x_630_ = lean_unsigned_to_nat(2147483647u);
v___x_631_ = lean_nat_dec_lt(v___x_627_, v___x_630_);
if (v___x_631_ == 0)
{
lean_object* v___x_632_; lean_object* v___x_633_; lean_object* v___x_634_; 
v___x_632_ = lean_unsigned_to_nat(1u);
v___x_633_ = lean_nat_sub(v___x_627_, v___x_632_);
v___x_634_ = l___private_Lean_EnvExtension_0__Lean_findSortedByName_x3f_go___redArg(v_entries_624_, v_declName_625_, v___x_626_, v___x_633_);
return v___x_634_;
}
else
{
size_t v___x_635_; lean_object* v___x_636_; lean_object* v___x_637_; size_t v___x_638_; lean_object* v___x_639_; 
v___x_635_ = ((size_t)0ULL);
v___x_636_ = lean_unsigned_to_nat(1u);
v___x_637_ = lean_nat_sub(v___x_627_, v___x_636_);
v___x_638_ = lean_usize_of_nat(v___x_637_);
lean_dec(v___x_637_);
v___x_639_ = l___private_Lean_EnvExtension_0__Lean_findSortedByName_x3f_goUSize___redArg(v_entries_624_, v_declName_625_, v___x_635_, v___x_638_);
return v___x_639_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_findSortedByName_x3f___redArg___boxed(lean_object* v_entries_640_, lean_object* v_declName_641_){
_start:
{
lean_object* v_res_642_; 
v_res_642_ = l_Lean_findSortedByName_x3f___redArg(v_entries_640_, v_declName_641_);
lean_dec(v_declName_641_);
lean_dec_ref(v_entries_640_);
return v_res_642_;
}
}
LEAN_EXPORT lean_object* l_Lean_findSortedByName_x3f(lean_object* v_00_u03b1_643_, lean_object* v_entries_644_, lean_object* v_declName_645_){
_start:
{
lean_object* v___x_646_; 
v___x_646_ = l_Lean_findSortedByName_x3f___redArg(v_entries_644_, v_declName_645_);
return v___x_646_;
}
}
LEAN_EXPORT lean_object* l_Lean_findSortedByName_x3f___boxed(lean_object* v_00_u03b1_647_, lean_object* v_entries_648_, lean_object* v_declName_649_){
_start:
{
lean_object* v_res_650_; 
v_res_650_ = l_Lean_findSortedByName_x3f(v_00_u03b1_647_, v_entries_648_, v_declName_649_);
lean_dec(v_declName_649_);
lean_dec_ref(v_entries_648_);
return v_res_650_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findByName_x3f_go___redArg(lean_object* v_entries_651_, lean_object* v_declName_652_, lean_object* v_i_653_){
_start:
{
lean_object* v___x_654_; uint8_t v___x_655_; 
v___x_654_ = lean_array_get_size(v_entries_651_);
v___x_655_ = lean_nat_dec_lt(v_i_653_, v___x_654_);
if (v___x_655_ == 0)
{
lean_object* v___x_656_; 
lean_dec(v_i_653_);
v___x_656_ = lean_box(0);
return v___x_656_;
}
else
{
lean_object* v_e_657_; lean_object* v_fst_658_; uint8_t v___x_659_; 
v_e_657_ = lean_array_fget_borrowed(v_entries_651_, v_i_653_);
v_fst_658_ = lean_ctor_get(v_e_657_, 0);
v___x_659_ = lean_name_eq(v_fst_658_, v_declName_652_);
if (v___x_659_ == 0)
{
lean_object* v___x_660_; lean_object* v___x_661_; 
v___x_660_ = lean_unsigned_to_nat(1u);
v___x_661_ = lean_nat_add(v_i_653_, v___x_660_);
lean_dec(v_i_653_);
v_i_653_ = v___x_661_;
goto _start;
}
else
{
lean_object* v___x_663_; 
lean_dec(v_i_653_);
lean_inc(v_e_657_);
v___x_663_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_663_, 0, v_e_657_);
return v___x_663_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findByName_x3f_go___redArg___boxed(lean_object* v_entries_664_, lean_object* v_declName_665_, lean_object* v_i_666_){
_start:
{
lean_object* v_res_667_; 
v_res_667_ = l___private_Lean_EnvExtension_0__Lean_findByName_x3f_go___redArg(v_entries_664_, v_declName_665_, v_i_666_);
lean_dec(v_declName_665_);
lean_dec_ref(v_entries_664_);
return v_res_667_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findByName_x3f_go(lean_object* v_00_u03b1_668_, lean_object* v_entries_669_, lean_object* v_declName_670_, lean_object* v_i_671_){
_start:
{
lean_object* v___x_672_; 
v___x_672_ = l___private_Lean_EnvExtension_0__Lean_findByName_x3f_go___redArg(v_entries_669_, v_declName_670_, v_i_671_);
return v___x_672_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findByName_x3f_go___boxed(lean_object* v_00_u03b1_673_, lean_object* v_entries_674_, lean_object* v_declName_675_, lean_object* v_i_676_){
_start:
{
lean_object* v_res_677_; 
v_res_677_ = l___private_Lean_EnvExtension_0__Lean_findByName_x3f_go(v_00_u03b1_673_, v_entries_674_, v_declName_675_, v_i_676_);
lean_dec(v_declName_675_);
lean_dec_ref(v_entries_674_);
return v_res_677_;
}
}
LEAN_EXPORT lean_object* l_Lean_findByName_x3f___redArg(lean_object* v_entries_678_, lean_object* v_declName_679_){
_start:
{
lean_object* v___x_680_; lean_object* v___x_681_; 
v___x_680_ = lean_unsigned_to_nat(0u);
v___x_681_ = l___private_Lean_EnvExtension_0__Lean_findByName_x3f_go___redArg(v_entries_678_, v_declName_679_, v___x_680_);
return v___x_681_;
}
}
LEAN_EXPORT lean_object* l_Lean_findByName_x3f___redArg___boxed(lean_object* v_entries_682_, lean_object* v_declName_683_){
_start:
{
lean_object* v_res_684_; 
v_res_684_ = l_Lean_findByName_x3f___redArg(v_entries_682_, v_declName_683_);
lean_dec(v_declName_683_);
lean_dec_ref(v_entries_682_);
return v_res_684_;
}
}
LEAN_EXPORT lean_object* l_Lean_findByName_x3f(lean_object* v_00_u03b1_685_, lean_object* v_entries_686_, lean_object* v_declName_687_){
_start:
{
lean_object* v___x_688_; 
v___x_688_ = l_Lean_findByName_x3f___redArg(v_entries_686_, v_declName_687_);
return v___x_688_;
}
}
LEAN_EXPORT lean_object* l_Lean_findByName_x3f___boxed(lean_object* v_00_u03b1_689_, lean_object* v_entries_690_, lean_object* v_declName_691_){
_start:
{
lean_object* v_res_692_; 
v_res_692_ = l_Lean_findByName_x3f(v_00_u03b1_689_, v_entries_690_, v_declName_691_);
lean_dec(v_declName_691_);
lean_dec_ref(v_entries_690_);
return v_res_692_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_EnvExtension_0__Lean_containsSortedName_goUSize___redArg(lean_object* v_names_693_, lean_object* v_declName_694_, size_t v_lo_695_, size_t v_hi_696_){
_start:
{
size_t v___x_697_; size_t v___x_698_; size_t v_m_699_; lean_object* v___x_700_; uint8_t v___x_701_; 
v___x_697_ = lean_usize_add(v_lo_695_, v_hi_696_);
v___x_698_ = ((size_t)1ULL);
v_m_699_ = lean_usize_shift_right(v___x_697_, v___x_698_);
v___x_700_ = lean_array_uget_borrowed(v_names_693_, v_m_699_);
v___x_701_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v___x_700_, v_declName_694_);
switch(v___x_701_)
{
case 0:
{
size_t v___x_702_; uint8_t v___x_703_; 
v___x_702_ = lean_usize_add(v_m_699_, v___x_698_);
v___x_703_ = lean_usize_dec_le(v___x_702_, v_hi_696_);
if (v___x_703_ == 0)
{
return v___x_703_;
}
else
{
v_lo_695_ = v___x_702_;
goto _start;
}
}
case 1:
{
uint8_t v___x_705_; 
v___x_705_ = 1;
return v___x_705_;
}
default: 
{
uint8_t v___x_706_; 
v___x_706_ = lean_usize_dec_lt(v_lo_695_, v_m_699_);
if (v___x_706_ == 0)
{
return v___x_706_;
}
else
{
size_t v___x_707_; 
v___x_707_ = lean_usize_sub(v_m_699_, v___x_698_);
v_hi_696_ = v___x_707_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_containsSortedName_goUSize___redArg___boxed(lean_object* v_names_709_, lean_object* v_declName_710_, lean_object* v_lo_711_, lean_object* v_hi_712_){
_start:
{
size_t v_lo_boxed_713_; size_t v_hi_boxed_714_; uint8_t v_res_715_; lean_object* v_r_716_; 
v_lo_boxed_713_ = lean_unbox_usize(v_lo_711_);
lean_dec(v_lo_711_);
v_hi_boxed_714_ = lean_unbox_usize(v_hi_712_);
lean_dec(v_hi_712_);
v_res_715_ = l___private_Lean_EnvExtension_0__Lean_containsSortedName_goUSize___redArg(v_names_709_, v_declName_710_, v_lo_boxed_713_, v_hi_boxed_714_);
lean_dec(v_declName_710_);
lean_dec_ref(v_names_709_);
v_r_716_ = lean_box(v_res_715_);
return v_r_716_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_EnvExtension_0__Lean_containsSortedName_goUSize(lean_object* v_names_717_, lean_object* v_declName_718_, lean_object* v_hsize_719_, size_t v_lo_720_, size_t v_hi_721_, lean_object* v_hlo_722_, lean_object* v_hhi_723_){
_start:
{
uint8_t v___x_724_; 
v___x_724_ = l___private_Lean_EnvExtension_0__Lean_containsSortedName_goUSize___redArg(v_names_717_, v_declName_718_, v_lo_720_, v_hi_721_);
return v___x_724_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_containsSortedName_goUSize___boxed(lean_object* v_names_725_, lean_object* v_declName_726_, lean_object* v_hsize_727_, lean_object* v_lo_728_, lean_object* v_hi_729_, lean_object* v_hlo_730_, lean_object* v_hhi_731_){
_start:
{
size_t v_lo_boxed_732_; size_t v_hi_boxed_733_; uint8_t v_res_734_; lean_object* v_r_735_; 
v_lo_boxed_732_ = lean_unbox_usize(v_lo_728_);
lean_dec(v_lo_728_);
v_hi_boxed_733_ = lean_unbox_usize(v_hi_729_);
lean_dec(v_hi_729_);
v_res_734_ = l___private_Lean_EnvExtension_0__Lean_containsSortedName_goUSize(v_names_725_, v_declName_726_, v_hsize_727_, v_lo_boxed_732_, v_hi_boxed_733_, v_hlo_730_, v_hhi_731_);
lean_dec(v_declName_726_);
lean_dec_ref(v_names_725_);
v_r_735_ = lean_box(v_res_734_);
return v_r_735_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_EnvExtension_0__Lean_containsSortedName_go___redArg(lean_object* v_names_736_, lean_object* v_declName_737_, lean_object* v_lo_738_, lean_object* v_hi_739_){
_start:
{
lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v_m_742_; lean_object* v___x_743_; uint8_t v___x_744_; 
v___x_740_ = lean_nat_add(v_lo_738_, v_hi_739_);
v___x_741_ = lean_unsigned_to_nat(1u);
v_m_742_ = lean_nat_shiftr(v___x_740_, v___x_741_);
lean_dec(v___x_740_);
v___x_743_ = lean_array_fget_borrowed(v_names_736_, v_m_742_);
v___x_744_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v___x_743_, v_declName_737_);
switch(v___x_744_)
{
case 0:
{
lean_object* v___x_745_; uint8_t v___x_746_; 
lean_dec(v_lo_738_);
v___x_745_ = lean_nat_add(v_m_742_, v___x_741_);
lean_dec(v_m_742_);
v___x_746_ = lean_nat_dec_le(v___x_745_, v_hi_739_);
if (v___x_746_ == 0)
{
lean_dec(v___x_745_);
lean_dec(v_hi_739_);
return v___x_746_;
}
else
{
v_lo_738_ = v___x_745_;
goto _start;
}
}
case 1:
{
uint8_t v___x_748_; 
lean_dec(v_m_742_);
lean_dec(v_hi_739_);
lean_dec(v_lo_738_);
v___x_748_ = 1;
return v___x_748_;
}
default: 
{
lean_object* v___x_749_; uint8_t v___x_750_; 
lean_dec(v_hi_739_);
v___x_749_ = lean_unsigned_to_nat(0u);
v___x_750_ = lean_nat_dec_eq(v_m_742_, v___x_749_);
if (v___x_750_ == 0)
{
lean_object* v___x_751_; uint8_t v___x_752_; 
v___x_751_ = lean_nat_sub(v_m_742_, v___x_741_);
lean_dec(v_m_742_);
v___x_752_ = lean_nat_dec_lt(v___x_751_, v_lo_738_);
if (v___x_752_ == 0)
{
v_hi_739_ = v___x_751_;
goto _start;
}
else
{
lean_dec(v___x_751_);
lean_dec(v_lo_738_);
return v___x_750_;
}
}
else
{
uint8_t v___x_754_; 
lean_dec(v_m_742_);
lean_dec(v_lo_738_);
v___x_754_ = 0;
return v___x_754_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_containsSortedName_go___redArg___boxed(lean_object* v_names_755_, lean_object* v_declName_756_, lean_object* v_lo_757_, lean_object* v_hi_758_){
_start:
{
uint8_t v_res_759_; lean_object* v_r_760_; 
v_res_759_ = l___private_Lean_EnvExtension_0__Lean_containsSortedName_go___redArg(v_names_755_, v_declName_756_, v_lo_757_, v_hi_758_);
lean_dec(v_declName_756_);
lean_dec_ref(v_names_755_);
v_r_760_ = lean_box(v_res_759_);
return v_r_760_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_EnvExtension_0__Lean_containsSortedName_go(lean_object* v_names_761_, lean_object* v_declName_762_, lean_object* v_lo_763_, lean_object* v_hi_764_, lean_object* v_hlo_765_, lean_object* v_hhi_766_){
_start:
{
uint8_t v___x_767_; 
v___x_767_ = l___private_Lean_EnvExtension_0__Lean_containsSortedName_go___redArg(v_names_761_, v_declName_762_, v_lo_763_, v_hi_764_);
return v___x_767_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_containsSortedName_go___boxed(lean_object* v_names_768_, lean_object* v_declName_769_, lean_object* v_lo_770_, lean_object* v_hi_771_, lean_object* v_hlo_772_, lean_object* v_hhi_773_){
_start:
{
uint8_t v_res_774_; lean_object* v_r_775_; 
v_res_774_ = l___private_Lean_EnvExtension_0__Lean_containsSortedName_go(v_names_768_, v_declName_769_, v_lo_770_, v_hi_771_, v_hlo_772_, v_hhi_773_);
lean_dec(v_declName_769_);
lean_dec_ref(v_names_768_);
v_r_775_ = lean_box(v_res_774_);
return v_r_775_;
}
}
LEAN_EXPORT uint8_t l_Lean_containsSortedName(lean_object* v_names_776_, lean_object* v_declName_777_){
_start:
{
lean_object* v___x_778_; lean_object* v___x_779_; uint8_t v___x_780_; 
v___x_778_ = lean_unsigned_to_nat(0u);
v___x_779_ = lean_array_get_size(v_names_776_);
v___x_780_ = lean_nat_dec_lt(v___x_778_, v___x_779_);
if (v___x_780_ == 0)
{
return v___x_780_;
}
else
{
lean_object* v___x_781_; uint8_t v___x_782_; 
v___x_781_ = lean_unsigned_to_nat(2147483647u);
v___x_782_ = lean_nat_dec_lt(v___x_779_, v___x_781_);
if (v___x_782_ == 0)
{
lean_object* v___x_783_; lean_object* v___x_784_; uint8_t v___x_785_; 
v___x_783_ = lean_unsigned_to_nat(1u);
v___x_784_ = lean_nat_sub(v___x_779_, v___x_783_);
v___x_785_ = l___private_Lean_EnvExtension_0__Lean_containsSortedName_go___redArg(v_names_776_, v_declName_777_, v___x_778_, v___x_784_);
return v___x_785_;
}
else
{
size_t v___x_786_; lean_object* v___x_787_; lean_object* v___x_788_; size_t v___x_789_; uint8_t v___x_790_; 
v___x_786_ = ((size_t)0ULL);
v___x_787_ = lean_unsigned_to_nat(1u);
v___x_788_ = lean_nat_sub(v___x_779_, v___x_787_);
v___x_789_ = lean_usize_of_nat(v___x_788_);
lean_dec(v___x_788_);
v___x_790_ = l___private_Lean_EnvExtension_0__Lean_containsSortedName_goUSize___redArg(v_names_776_, v_declName_777_, v___x_786_, v___x_789_);
return v___x_790_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_containsSortedName___boxed(lean_object* v_names_791_, lean_object* v_declName_792_){
_start:
{
uint8_t v_res_793_; lean_object* v_r_794_; 
v_res_793_ = l_Lean_containsSortedName(v_names_791_, v_declName_792_);
lean_dec(v_declName_792_);
lean_dec_ref(v_names_791_);
v_r_794_ = lean_box(v_res_793_);
return v_r_794_;
}
}
static lean_object* _init_l_Lean_mkTagDeclarationExtension___auto__1(void){
_start:
{
lean_object* v___x_795_; 
v___x_795_ = lean_obj_once(&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__28, &l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__28_once, _init_l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__28);
return v___x_795_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkTagDeclarationExtension___lam__0(lean_object* v_x_796_){
_start:
{
lean_object* v___x_797_; 
v___x_797_ = l_Lean_NameSet_empty;
return v___x_797_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkTagDeclarationExtension___lam__0___boxed(lean_object* v_x_798_){
_start:
{
lean_object* v_res_799_; 
v_res_799_ = l_Lean_mkTagDeclarationExtension___lam__0(v_x_798_);
lean_dec_ref(v_x_798_);
return v_res_799_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_mkTagDeclarationExtension_spec__0_spec__0___redArg(lean_object* v_hi_800_, lean_object* v_pivot_801_, lean_object* v_as_802_, lean_object* v_i_803_, lean_object* v_k_804_){
_start:
{
uint8_t v___x_805_; 
v___x_805_ = lean_nat_dec_lt(v_k_804_, v_hi_800_);
if (v___x_805_ == 0)
{
lean_object* v___x_806_; lean_object* v___x_807_; 
lean_dec(v_k_804_);
v___x_806_ = lean_array_fswap(v_as_802_, v_i_803_, v_hi_800_);
v___x_807_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_807_, 0, v_i_803_);
lean_ctor_set(v___x_807_, 1, v___x_806_);
return v___x_807_;
}
else
{
lean_object* v___x_808_; uint8_t v___x_809_; 
v___x_808_ = lean_array_fget_borrowed(v_as_802_, v_k_804_);
v___x_809_ = l_Lean_Name_quickLt(v___x_808_, v_pivot_801_);
if (v___x_809_ == 0)
{
lean_object* v___x_810_; lean_object* v___x_811_; 
v___x_810_ = lean_unsigned_to_nat(1u);
v___x_811_ = lean_nat_add(v_k_804_, v___x_810_);
lean_dec(v_k_804_);
v_k_804_ = v___x_811_;
goto _start;
}
else
{
lean_object* v___x_813_; lean_object* v___x_814_; lean_object* v___x_815_; lean_object* v___x_816_; 
v___x_813_ = lean_array_fswap(v_as_802_, v_i_803_, v_k_804_);
v___x_814_ = lean_unsigned_to_nat(1u);
v___x_815_ = lean_nat_add(v_i_803_, v___x_814_);
lean_dec(v_i_803_);
v___x_816_ = lean_nat_add(v_k_804_, v___x_814_);
lean_dec(v_k_804_);
v_as_802_ = v___x_813_;
v_i_803_ = v___x_815_;
v_k_804_ = v___x_816_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_mkTagDeclarationExtension_spec__0_spec__0___redArg___boxed(lean_object* v_hi_818_, lean_object* v_pivot_819_, lean_object* v_as_820_, lean_object* v_i_821_, lean_object* v_k_822_){
_start:
{
lean_object* v_res_823_; 
v_res_823_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_mkTagDeclarationExtension_spec__0_spec__0___redArg(v_hi_818_, v_pivot_819_, v_as_820_, v_i_821_, v_k_822_);
lean_dec(v_pivot_819_);
lean_dec(v_hi_818_);
return v_res_823_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_mkTagDeclarationExtension_spec__0___redArg(lean_object* v_n_824_, lean_object* v_as_825_, lean_object* v_lo_826_, lean_object* v_hi_827_){
_start:
{
lean_object* v___y_829_; uint8_t v___x_839_; 
v___x_839_ = lean_nat_dec_lt(v_lo_826_, v_hi_827_);
if (v___x_839_ == 0)
{
lean_dec(v_lo_826_);
return v_as_825_;
}
else
{
lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v_mid_842_; lean_object* v___y_844_; lean_object* v___y_850_; lean_object* v___x_855_; lean_object* v___x_856_; uint8_t v___x_857_; 
v___x_840_ = lean_nat_add(v_lo_826_, v_hi_827_);
v___x_841_ = lean_unsigned_to_nat(1u);
v_mid_842_ = lean_nat_shiftr(v___x_840_, v___x_841_);
lean_dec(v___x_840_);
v___x_855_ = lean_array_fget_borrowed(v_as_825_, v_mid_842_);
v___x_856_ = lean_array_fget_borrowed(v_as_825_, v_lo_826_);
v___x_857_ = l_Lean_Name_quickLt(v___x_855_, v___x_856_);
if (v___x_857_ == 0)
{
v___y_850_ = v_as_825_;
goto v___jp_849_;
}
else
{
lean_object* v___x_858_; 
v___x_858_ = lean_array_fswap(v_as_825_, v_lo_826_, v_mid_842_);
v___y_850_ = v___x_858_;
goto v___jp_849_;
}
v___jp_843_:
{
lean_object* v___x_845_; lean_object* v___x_846_; uint8_t v___x_847_; 
v___x_845_ = lean_array_fget_borrowed(v___y_844_, v_mid_842_);
v___x_846_ = lean_array_fget_borrowed(v___y_844_, v_hi_827_);
v___x_847_ = l_Lean_Name_quickLt(v___x_845_, v___x_846_);
if (v___x_847_ == 0)
{
lean_dec(v_mid_842_);
v___y_829_ = v___y_844_;
goto v___jp_828_;
}
else
{
lean_object* v___x_848_; 
v___x_848_ = lean_array_fswap(v___y_844_, v_mid_842_, v_hi_827_);
lean_dec(v_mid_842_);
v___y_829_ = v___x_848_;
goto v___jp_828_;
}
}
v___jp_849_:
{
lean_object* v___x_851_; lean_object* v___x_852_; uint8_t v___x_853_; 
v___x_851_ = lean_array_fget_borrowed(v___y_850_, v_hi_827_);
v___x_852_ = lean_array_fget_borrowed(v___y_850_, v_lo_826_);
v___x_853_ = l_Lean_Name_quickLt(v___x_851_, v___x_852_);
if (v___x_853_ == 0)
{
v___y_844_ = v___y_850_;
goto v___jp_843_;
}
else
{
lean_object* v___x_854_; 
v___x_854_ = lean_array_fswap(v___y_850_, v_lo_826_, v_hi_827_);
v___y_844_ = v___x_854_;
goto v___jp_843_;
}
}
}
v___jp_828_:
{
lean_object* v_pivot_830_; lean_object* v___x_831_; lean_object* v_fst_832_; lean_object* v_snd_833_; uint8_t v___x_834_; 
v_pivot_830_ = lean_array_fget(v___y_829_, v_hi_827_);
lean_inc_n(v_lo_826_, 2);
v___x_831_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_mkTagDeclarationExtension_spec__0_spec__0___redArg(v_hi_827_, v_pivot_830_, v___y_829_, v_lo_826_, v_lo_826_);
lean_dec(v_pivot_830_);
v_fst_832_ = lean_ctor_get(v___x_831_, 0);
lean_inc(v_fst_832_);
v_snd_833_ = lean_ctor_get(v___x_831_, 1);
lean_inc(v_snd_833_);
lean_dec_ref(v___x_831_);
v___x_834_ = lean_nat_dec_le(v_hi_827_, v_fst_832_);
if (v___x_834_ == 0)
{
lean_object* v___x_835_; lean_object* v___x_836_; lean_object* v___x_837_; 
v___x_835_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_mkTagDeclarationExtension_spec__0___redArg(v_n_824_, v_snd_833_, v_lo_826_, v_fst_832_);
v___x_836_ = lean_unsigned_to_nat(1u);
v___x_837_ = lean_nat_add(v_fst_832_, v___x_836_);
lean_dec(v_fst_832_);
v_as_825_ = v___x_835_;
v_lo_826_ = v___x_837_;
goto _start;
}
else
{
lean_dec(v_fst_832_);
lean_dec(v_lo_826_);
return v_snd_833_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_mkTagDeclarationExtension_spec__0___redArg___boxed(lean_object* v_n_859_, lean_object* v_as_860_, lean_object* v_lo_861_, lean_object* v_hi_862_){
_start:
{
lean_object* v_res_863_; 
v_res_863_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_mkTagDeclarationExtension_spec__0___redArg(v_n_859_, v_as_860_, v_lo_861_, v_hi_862_);
lean_dec(v_hi_862_);
lean_dec(v_n_859_);
return v_res_863_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkTagDeclarationExtension___lam__1(lean_object* v_es_864_){
_start:
{
lean_object* v___x_865_; lean_object* v___x_866_; lean_object* v___x_867_; uint8_t v___x_868_; 
v___x_865_ = lean_array_mk(v_es_864_);
v___x_866_ = lean_array_get_size(v___x_865_);
v___x_867_ = lean_unsigned_to_nat(0u);
v___x_868_ = lean_nat_dec_eq(v___x_866_, v___x_867_);
if (v___x_868_ == 0)
{
lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___y_872_; uint8_t v___x_876_; 
v___x_869_ = lean_unsigned_to_nat(1u);
v___x_870_ = lean_nat_sub(v___x_866_, v___x_869_);
v___x_876_ = lean_nat_dec_le(v___x_867_, v___x_870_);
if (v___x_876_ == 0)
{
lean_inc(v___x_870_);
v___y_872_ = v___x_870_;
goto v___jp_871_;
}
else
{
v___y_872_ = v___x_867_;
goto v___jp_871_;
}
v___jp_871_:
{
uint8_t v___x_873_; 
v___x_873_ = lean_nat_dec_le(v___y_872_, v___x_870_);
if (v___x_873_ == 0)
{
lean_object* v___x_874_; 
lean_dec(v___x_870_);
lean_inc(v___y_872_);
v___x_874_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_mkTagDeclarationExtension_spec__0___redArg(v___x_866_, v___x_865_, v___y_872_, v___y_872_);
lean_dec(v___y_872_);
return v___x_874_;
}
else
{
lean_object* v___x_875_; 
v___x_875_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_mkTagDeclarationExtension_spec__0___redArg(v___x_866_, v___x_865_, v___y_872_, v___x_870_);
lean_dec(v___x_870_);
return v___x_875_;
}
}
}
else
{
return v___x_865_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_mkTagDeclarationExtension___lam__2(lean_object* v_x1_877_, lean_object* v_x2_878_){
_start:
{
uint8_t v___x_879_; 
v___x_879_ = l_Lean_NameSet_contains(v_x1_877_, v_x2_878_);
if (v___x_879_ == 0)
{
uint8_t v___x_880_; 
v___x_880_ = 1;
return v___x_880_;
}
else
{
uint8_t v___x_881_; 
v___x_881_ = 0;
return v___x_881_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkTagDeclarationExtension___lam__2___boxed(lean_object* v_x1_882_, lean_object* v_x2_883_){
_start:
{
uint8_t v_res_884_; lean_object* v_r_885_; 
v_res_884_ = l_Lean_mkTagDeclarationExtension___lam__2(v_x1_882_, v_x2_883_);
lean_dec(v_x2_883_);
lean_dec(v_x1_882_);
v_r_885_ = lean_box(v_res_884_);
return v_r_885_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkTagDeclarationExtension(lean_object* v_name_895_, lean_object* v_asyncMode_896_, uint8_t v_logWrites_897_){
_start:
{
lean_object* v___f_899_; lean_object* v___f_900_; lean_object* v___f_901_; lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_905_; 
v___f_899_ = ((lean_object*)(l_Lean_mkTagDeclarationExtension___closed__0));
v___f_900_ = ((lean_object*)(l_Lean_mkTagDeclarationExtension___closed__1));
v___f_901_ = ((lean_object*)(l_Lean_mkTagDeclarationExtension___closed__2));
v___x_902_ = lean_box(0);
v___x_903_ = ((lean_object*)(l_Lean_mkTagDeclarationExtension___closed__5));
v___x_904_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_904_, 0, v_name_895_);
lean_ctor_set(v___x_904_, 1, v___f_899_);
lean_ctor_set(v___x_904_, 2, v___f_900_);
lean_ctor_set(v___x_904_, 3, v___f_901_);
lean_ctor_set(v___x_904_, 4, v___x_902_);
lean_ctor_set(v___x_904_, 5, v_asyncMode_896_);
lean_ctor_set(v___x_904_, 6, v___x_903_);
lean_ctor_set_uint8(v___x_904_, sizeof(void*)*7, v_logWrites_897_);
v___x_905_ = l_Lean_registerSimplePersistentEnvExtension___redArg(v___x_904_);
return v___x_905_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkTagDeclarationExtension___boxed(lean_object* v_name_906_, lean_object* v_asyncMode_907_, lean_object* v_logWrites_908_, lean_object* v_a_909_){
_start:
{
uint8_t v_logWrites_boxed_910_; lean_object* v_res_911_; 
v_logWrites_boxed_910_ = lean_unbox(v_logWrites_908_);
v_res_911_ = l_Lean_mkTagDeclarationExtension(v_name_906_, v_asyncMode_907_, v_logWrites_boxed_910_);
return v_res_911_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_mkTagDeclarationExtension_spec__0(lean_object* v_n_912_, lean_object* v_as_913_, lean_object* v_lo_914_, lean_object* v_hi_915_, lean_object* v_w_916_, lean_object* v_hlo_917_, lean_object* v_hhi_918_){
_start:
{
lean_object* v___x_919_; 
v___x_919_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_mkTagDeclarationExtension_spec__0___redArg(v_n_912_, v_as_913_, v_lo_914_, v_hi_915_);
return v___x_919_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_mkTagDeclarationExtension_spec__0___boxed(lean_object* v_n_920_, lean_object* v_as_921_, lean_object* v_lo_922_, lean_object* v_hi_923_, lean_object* v_w_924_, lean_object* v_hlo_925_, lean_object* v_hhi_926_){
_start:
{
lean_object* v_res_927_; 
v_res_927_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_mkTagDeclarationExtension_spec__0(v_n_920_, v_as_921_, v_lo_922_, v_hi_923_, v_w_924_, v_hlo_925_, v_hhi_926_);
lean_dec(v_hi_923_);
lean_dec(v_n_920_);
return v_res_927_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_mkTagDeclarationExtension_spec__0_spec__0(lean_object* v_n_928_, lean_object* v_lo_929_, lean_object* v_hi_930_, lean_object* v_hhi_931_, lean_object* v_pivot_932_, lean_object* v_as_933_, lean_object* v_i_934_, lean_object* v_k_935_, lean_object* v_ilo_936_, lean_object* v_ik_937_, lean_object* v_w_938_){
_start:
{
lean_object* v___x_939_; 
v___x_939_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_mkTagDeclarationExtension_spec__0_spec__0___redArg(v_hi_930_, v_pivot_932_, v_as_933_, v_i_934_, v_k_935_);
return v___x_939_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_mkTagDeclarationExtension_spec__0_spec__0___boxed(lean_object* v_n_940_, lean_object* v_lo_941_, lean_object* v_hi_942_, lean_object* v_hhi_943_, lean_object* v_pivot_944_, lean_object* v_as_945_, lean_object* v_i_946_, lean_object* v_k_947_, lean_object* v_ilo_948_, lean_object* v_ik_949_, lean_object* v_w_950_){
_start:
{
lean_object* v_res_951_; 
v_res_951_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_mkTagDeclarationExtension_spec__0_spec__0(v_n_940_, v_lo_941_, v_hi_942_, v_hhi_943_, v_pivot_944_, v_as_945_, v_i_946_, v_k_947_, v_ilo_948_, v_ik_949_, v_w_950_);
lean_dec(v_pivot_944_);
lean_dec(v_hi_942_);
lean_dec(v_lo_941_);
lean_dec(v_n_940_);
return v_res_951_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__0(lean_object* v_x_952_, lean_object* v___y_953_){
_start:
{
lean_object* v___x_955_; lean_object* v___x_956_; 
v___x_955_ = ((lean_object*)(l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__0___closed__1));
v___x_956_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_956_, 0, v___x_955_);
return v___x_956_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__0___boxed(lean_object* v_x_957_, lean_object* v___y_958_, lean_object* v___y_959_){
_start:
{
lean_object* v_res_960_; 
v_res_960_ = l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__0(v_x_957_, v___y_958_);
lean_dec_ref(v___y_958_);
lean_dec_ref(v_x_957_);
return v_res_960_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__1(lean_object* v_s_961_, lean_object* v_x_962_){
_start:
{
lean_inc_ref(v_s_961_);
return v_s_961_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__1___boxed(lean_object* v_s_963_, lean_object* v_x_964_){
_start:
{
lean_object* v_res_965_; 
v_res_965_ = l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__1(v_s_963_, v_x_964_);
lean_dec(v_x_964_);
lean_dec_ref(v_s_963_);
return v_res_965_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__2(lean_object* v_x_970_, lean_object* v_x_971_){
_start:
{
lean_object* v___x_972_; 
v___x_972_ = ((lean_object*)(l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__2___closed__1));
return v___x_972_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__2___boxed(lean_object* v_x_973_, lean_object* v_x_974_){
_start:
{
lean_object* v_res_975_; 
v_res_975_ = l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__2(v_x_973_, v_x_974_);
lean_dec_ref(v_x_974_);
lean_dec_ref(v_x_973_);
return v_res_975_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__3(lean_object* v_x_976_){
_start:
{
lean_object* v___x_977_; 
v___x_977_ = lean_box(0);
return v___x_977_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__3___boxed(lean_object* v_x_978_){
_start:
{
lean_object* v_res_979_; 
v_res_979_ = l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__3(v_x_978_);
lean_dec_ref(v_x_978_);
return v_res_979_;
}
}
static lean_object* _init_l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__4(void){
_start:
{
lean_object* v___f_984_; lean_object* v___f_985_; lean_object* v___f_986_; lean_object* v___f_987_; lean_object* v___x_988_; lean_object* v___x_989_; lean_object* v___x_990_; 
v___f_984_ = ((lean_object*)(l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__3));
v___f_985_ = ((lean_object*)(l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__2));
v___f_986_ = ((lean_object*)(l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__1));
v___f_987_ = ((lean_object*)(l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__0));
v___x_988_ = lean_box(0);
v___x_989_ = lean_obj_once(&l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__4, &l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__4_once, _init_l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__4);
v___x_990_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_990_, 0, v___x_989_);
lean_ctor_set(v___x_990_, 1, v___x_988_);
lean_ctor_set(v___x_990_, 2, v___f_987_);
lean_ctor_set(v___x_990_, 3, v___f_986_);
lean_ctor_set(v___x_990_, 4, v___f_985_);
lean_ctor_set(v___x_990_, 5, v___f_984_);
return v___x_990_;
}
}
static lean_object* _init_l_Lean_TagDeclarationExtension_instInhabited___aux__1(void){
_start:
{
lean_object* v___x_991_; 
v___x_991_ = lean_obj_once(&l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__4, &l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__4_once, _init_l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__4);
return v___x_991_;
}
}
static lean_object* _init_l_Lean_TagDeclarationExtension_instInhabited(void){
_start:
{
lean_object* v___x_992_; 
v___x_992_ = lean_obj_once(&l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__4, &l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__4_once, _init_l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__4);
return v___x_992_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_TagDeclarationExtension_tag_spec__0(lean_object* v_env_993_, lean_object* v_msg_994_){
_start:
{
lean_object* v___x_995_; 
v___x_995_ = lean_panic_fn_borrowed(v_env_993_, v_msg_994_);
return v___x_995_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_TagDeclarationExtension_tag_spec__0___boxed(lean_object* v_env_996_, lean_object* v_msg_997_){
_start:
{
lean_object* v_res_998_; 
v_res_998_ = l_panic___at___00Lean_TagDeclarationExtension_tag_spec__0(v_env_996_, v_msg_997_);
lean_dec_ref(v_env_996_);
return v_res_998_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_tag___lam__0(lean_object* v_addEntryFn_999_, lean_object* v_declName_1000_, lean_object* v_s_1001_){
_start:
{
lean_object* v_importedEntries_1002_; lean_object* v_state_1003_; lean_object* v___x_1005_; uint8_t v_isShared_1006_; uint8_t v_isSharedCheck_1011_; 
v_importedEntries_1002_ = lean_ctor_get(v_s_1001_, 0);
v_state_1003_ = lean_ctor_get(v_s_1001_, 1);
v_isSharedCheck_1011_ = !lean_is_exclusive(v_s_1001_);
if (v_isSharedCheck_1011_ == 0)
{
v___x_1005_ = v_s_1001_;
v_isShared_1006_ = v_isSharedCheck_1011_;
goto v_resetjp_1004_;
}
else
{
lean_inc(v_state_1003_);
lean_inc(v_importedEntries_1002_);
lean_dec(v_s_1001_);
v___x_1005_ = lean_box(0);
v_isShared_1006_ = v_isSharedCheck_1011_;
goto v_resetjp_1004_;
}
v_resetjp_1004_:
{
lean_object* v_state_1007_; lean_object* v___x_1009_; 
v_state_1007_ = lean_apply_2(v_addEntryFn_999_, v_state_1003_, v_declName_1000_);
if (v_isShared_1006_ == 0)
{
lean_ctor_set(v___x_1005_, 1, v_state_1007_);
v___x_1009_ = v___x_1005_;
goto v_reusejp_1008_;
}
else
{
lean_object* v_reuseFailAlloc_1010_; 
v_reuseFailAlloc_1010_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1010_, 0, v_importedEntries_1002_);
lean_ctor_set(v_reuseFailAlloc_1010_, 1, v_state_1007_);
v___x_1009_ = v_reuseFailAlloc_1010_;
goto v_reusejp_1008_;
}
v_reusejp_1008_:
{
return v___x_1009_;
}
}
}
}
static lean_object* _init_l_Lean_TagDeclarationExtension_tag___closed__3(void){
_start:
{
lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; 
v___x_1015_ = ((lean_object*)(l_Lean_TagDeclarationExtension_tag___closed__2));
v___x_1016_ = lean_unsigned_to_nat(4u);
v___x_1017_ = lean_unsigned_to_nat(233u);
v___x_1018_ = ((lean_object*)(l_Lean_TagDeclarationExtension_tag___closed__1));
v___x_1019_ = ((lean_object*)(l_Lean_TagDeclarationExtension_tag___closed__0));
v___x_1020_ = l_mkPanicMessageWithDecl(v___x_1019_, v___x_1018_, v___x_1017_, v___x_1016_, v___x_1015_);
return v___x_1020_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_tag(lean_object* v_ext_1021_, lean_object* v_env_1022_, lean_object* v_declName_1023_){
_start:
{
uint8_t v___x_1024_; 
v___x_1024_ = l_Lean_Name_isAnonymous(v_declName_1023_);
if (v___x_1024_ == 0)
{
lean_object* v___x_1025_; 
v___x_1025_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1022_, v_declName_1023_);
if (lean_obj_tag(v___x_1025_) == 0)
{
lean_object* v___x_1026_; lean_object* v___x_1027_; lean_object* v___x_1028_; lean_object* v___x_1029_; uint8_t v___x_1030_; 
v___x_1026_ = lean_box(1);
v___x_1027_ = lean_box(1);
v___x_1028_ = lean_box(0);
lean_inc_ref(v_env_1022_);
v___x_1029_ = l_Lean_SimplePersistentEnvExtension_getState___redArg(v___x_1026_, v_ext_1021_, v_env_1022_, v___x_1027_, v___x_1028_);
v___x_1030_ = l_Lean_NameSet_contains(v___x_1029_, v_declName_1023_);
lean_dec(v___x_1029_);
if (v___x_1030_ == 0)
{
lean_object* v_toEnvExtension_1031_; lean_object* v_addEntryFn_1032_; lean_object* v_asyncMode_1033_; uint8_t v_logWrites_1034_; lean_object* v___f_1035_; uint8_t v___x_1036_; 
v_toEnvExtension_1031_ = lean_ctor_get(v_ext_1021_, 0);
lean_inc_ref(v_toEnvExtension_1031_);
v_addEntryFn_1032_ = lean_ctor_get(v_ext_1021_, 3);
lean_inc(v_addEntryFn_1032_);
lean_dec_ref(v_ext_1021_);
v_asyncMode_1033_ = lean_ctor_get(v_toEnvExtension_1031_, 2);
lean_inc(v_asyncMode_1033_);
v_logWrites_1034_ = lean_ctor_get_uint8(v_toEnvExtension_1031_, sizeof(void*)*6);
lean_inc(v_declName_1023_);
v___f_1035_ = lean_alloc_closure((void*)(l_Lean_TagDeclarationExtension_tag___lam__0), 3, 2);
lean_closure_set(v___f_1035_, 0, v_addEntryFn_1032_);
lean_closure_set(v___f_1035_, 1, v_declName_1023_);
v___x_1036_ = 1;
if (v_logWrites_1034_ == 0)
{
lean_object* v___x_1037_; 
v___x_1037_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1031_, v_env_1022_, v___f_1035_, v_asyncMode_1033_, v_declName_1023_, v___x_1036_);
lean_dec(v_asyncMode_1033_);
return v___x_1037_;
}
else
{
lean_object* v___x_1038_; lean_object* v___x_1039_; 
lean_inc(v_declName_1023_);
v___x_1038_ = l_Lean_Environment_logDeclChange(v_env_1022_, v_declName_1023_);
v___x_1039_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1031_, v___x_1038_, v___f_1035_, v_asyncMode_1033_, v_declName_1023_, v___x_1036_);
lean_dec(v_asyncMode_1033_);
return v___x_1039_;
}
}
else
{
lean_dec(v_declName_1023_);
lean_dec_ref(v_ext_1021_);
return v_env_1022_;
}
}
else
{
lean_object* v___x_1040_; lean_object* v___x_1041_; 
lean_dec_ref_known(v___x_1025_, 1);
lean_dec(v_declName_1023_);
lean_dec_ref(v_ext_1021_);
v___x_1040_ = lean_obj_once(&l_Lean_TagDeclarationExtension_tag___closed__3, &l_Lean_TagDeclarationExtension_tag___closed__3_once, _init_l_Lean_TagDeclarationExtension_tag___closed__3);
v___x_1041_ = lean_panic_fn_borrowed(v_env_1022_, v___x_1040_);
lean_dec_ref(v_env_1022_);
return v___x_1041_;
}
}
else
{
lean_dec(v_declName_1023_);
lean_dec_ref(v_ext_1021_);
return v_env_1022_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_TagDeclarationExtension_isTagged(lean_object* v_ext_1045_, lean_object* v_env_1046_, lean_object* v_declName_1047_, lean_object* v_asyncMode_1048_, lean_object* v_modIdx_x3f_1049_){
_start:
{
lean_object* v___x_1050_; 
v___x_1050_ = lean_box(1);
if (lean_obj_tag(v_modIdx_x3f_1049_) == 0)
{
lean_object* v___x_1051_; uint8_t v___x_1052_; 
lean_inc(v_declName_1047_);
v___x_1051_ = l_Lean_SimplePersistentEnvExtension_getState___redArg(v___x_1050_, v_ext_1045_, v_env_1046_, v_asyncMode_1048_, v_declName_1047_);
v___x_1052_ = l_Lean_NameSet_contains(v___x_1051_, v_declName_1047_);
lean_dec(v_declName_1047_);
lean_dec(v___x_1051_);
return v___x_1052_;
}
else
{
lean_object* v_val_1053_; lean_object* v___x_1054_; uint8_t v___x_1055_; lean_object* v___x_1056_; uint8_t v___x_1057_; 
v_val_1053_ = lean_ctor_get(v_modIdx_x3f_1049_, 0);
v___x_1054_ = ((lean_object*)(l_Lean_TagDeclarationExtension_isTagged___closed__0));
v___x_1055_ = 0;
v___x_1056_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_1054_, v_ext_1045_, v_env_1046_, v_val_1053_, v___x_1055_);
lean_dec_ref(v_env_1046_);
v___x_1057_ = l_Lean_containsSortedName(v___x_1056_, v_declName_1047_);
lean_dec(v_declName_1047_);
lean_dec_ref(v___x_1056_);
return v___x_1057_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_isTagged___boxed(lean_object* v_ext_1058_, lean_object* v_env_1059_, lean_object* v_declName_1060_, lean_object* v_asyncMode_1061_, lean_object* v_modIdx_x3f_1062_){
_start:
{
uint8_t v_res_1063_; lean_object* v_r_1064_; 
v_res_1063_ = l_Lean_TagDeclarationExtension_isTagged(v_ext_1058_, v_env_1059_, v_declName_1060_, v_asyncMode_1061_, v_modIdx_x3f_1062_);
lean_dec(v_modIdx_x3f_1062_);
lean_dec(v_asyncMode_1061_);
lean_dec_ref(v_ext_1058_);
v_r_1064_ = lean_box(v_res_1063_);
return v_r_1064_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__0(lean_object* v_x_1065_, lean_object* v___y_1066_){
_start:
{
lean_object* v___x_1068_; lean_object* v___x_1069_; 
v___x_1068_ = ((lean_object*)(l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__0___closed__1));
v___x_1069_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1069_, 0, v___x_1068_);
return v___x_1069_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__0___boxed(lean_object* v_x_1070_, lean_object* v___y_1071_, lean_object* v___y_1072_){
_start:
{
lean_object* v_res_1073_; 
v_res_1073_ = l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__0(v_x_1070_, v___y_1071_);
lean_dec_ref(v___y_1071_);
lean_dec_ref(v_x_1070_);
return v_res_1073_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__1(lean_object* v_s_1074_, lean_object* v_x_1075_){
_start:
{
lean_inc(v_s_1074_);
return v_s_1074_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__1___boxed(lean_object* v_s_1076_, lean_object* v_x_1077_){
_start:
{
lean_object* v_res_1078_; 
v_res_1078_ = l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__1(v_s_1076_, v_x_1077_);
lean_dec_ref(v_x_1077_);
lean_dec(v_s_1076_);
return v_res_1078_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__2(lean_object* v_x_1083_, lean_object* v_x_1084_){
_start:
{
lean_object* v___x_1085_; 
v___x_1085_ = ((lean_object*)(l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__2___closed__1));
return v___x_1085_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__2___boxed(lean_object* v_x_1086_, lean_object* v_x_1087_){
_start:
{
lean_object* v_res_1088_; 
v_res_1088_ = l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__2(v_x_1086_, v_x_1087_);
lean_dec(v_x_1087_);
lean_dec_ref(v_x_1086_);
return v_res_1088_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__3(lean_object* v_x_1089_){
_start:
{
lean_object* v___x_1090_; 
v___x_1090_ = lean_box(0);
return v___x_1090_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__3___boxed(lean_object* v_x_1091_){
_start:
{
lean_object* v_res_1092_; 
v_res_1092_ = l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__3(v_x_1091_);
lean_dec(v_x_1091_);
return v_res_1092_;
}
}
static lean_object* _init_l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__4(void){
_start:
{
lean_object* v___f_1097_; lean_object* v___f_1098_; lean_object* v___f_1099_; lean_object* v___f_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; 
v___f_1097_ = ((lean_object*)(l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__3));
v___f_1098_ = ((lean_object*)(l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__2));
v___f_1099_ = ((lean_object*)(l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__1));
v___f_1100_ = ((lean_object*)(l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__0));
v___x_1101_ = lean_box(0);
v___x_1102_ = lean_obj_once(&l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__4, &l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__4_once, _init_l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__4);
v___x_1103_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1103_, 0, v___x_1102_);
lean_ctor_set(v___x_1103_, 1, v___x_1101_);
lean_ctor_set(v___x_1103_, 2, v___f_1100_);
lean_ctor_set(v___x_1103_, 3, v___f_1099_);
lean_ctor_set(v___x_1103_, 4, v___f_1098_);
lean_ctor_set(v___x_1103_, 5, v___f_1097_);
return v___x_1103_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg(){
_start:
{
lean_object* v___x_1105_; 
v___x_1105_ = lean_obj_once(&l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__4, &l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__4_once, _init_l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__4);
return v___x_1105_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___boxed(lean_object* v___dummy_1106_){
_start:
{
lean_object* v_res_1107_; 
v_res_1107_ = l_Lean_instInhabitedMapDeclarationExtension_default___redArg();
return v_res_1107_;
}
}
static lean_object* _init_l_Lean_instInhabitedMapDeclarationExtension_default___closed__0(void){
_start:
{
lean_object* v___x_1108_; 
v___x_1108_ = l_Lean_instInhabitedMapDeclarationExtension_default___redArg();
return v___x_1108_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default(lean_object* v_00_u03b1_1109_){
_start:
{
lean_object* v___x_1110_; 
v___x_1110_ = lean_obj_once(&l_Lean_instInhabitedMapDeclarationExtension_default___closed__0, &l_Lean_instInhabitedMapDeclarationExtension_default___closed__0_once, _init_l_Lean_instInhabitedMapDeclarationExtension_default___closed__0);
return v___x_1110_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension___redArg(){
_start:
{
lean_object* v___x_1112_; 
v___x_1112_ = lean_obj_once(&l_Lean_instInhabitedMapDeclarationExtension_default___closed__0, &l_Lean_instInhabitedMapDeclarationExtension_default___closed__0_once, _init_l_Lean_instInhabitedMapDeclarationExtension_default___closed__0);
return v___x_1112_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension___redArg___boxed(lean_object* v___dummy_1113_){
_start:
{
lean_object* v_res_1114_; 
v_res_1114_ = l_Lean_instInhabitedMapDeclarationExtension___redArg();
return v_res_1114_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension(lean_object* v_a_1115_){
_start:
{
lean_object* v___x_1116_; 
v___x_1116_ = lean_obj_once(&l_Lean_instInhabitedMapDeclarationExtension_default___closed__0, &l_Lean_instInhabitedMapDeclarationExtension_default___closed__0_once, _init_l_Lean_instInhabitedMapDeclarationExtension_default___closed__0);
return v___x_1116_;
}
}
static lean_object* _init_l_Lean_mkMapDeclarationExtension___auto__3(void){
_start:
{
lean_object* v___x_1117_; 
v___x_1117_ = lean_obj_once(&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__28, &l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__28_once, _init_l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__28);
return v___x_1117_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__0(lean_object* v_s_1118_, lean_object* v_x_1119_){
_start:
{
lean_object* v_fst_1120_; lean_object* v_snd_1121_; lean_object* v___x_1122_; 
v_fst_1120_ = lean_ctor_get(v_x_1119_, 0);
lean_inc(v_fst_1120_);
v_snd_1121_ = lean_ctor_get(v_x_1119_, 1);
lean_inc(v_snd_1121_);
lean_dec_ref(v_x_1119_);
v___x_1122_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_fst_1120_, v_snd_1121_, v_s_1118_);
return v___x_1122_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__1(lean_object* v_exportEntriesFn_1123_, lean_object* v_env_1124_, lean_object* v_s_1125_){
_start:
{
lean_object* v___x_1126_; 
v___x_1126_ = lean_apply_2(v_exportEntriesFn_1123_, v_env_1124_, v_s_1125_);
return v___x_1126_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_mkMapDeclarationExtension_spec__0___redArg(lean_object* v_newState_1127_, lean_object* v_x_1128_, lean_object* v_x_1129_){
_start:
{
if (lean_obj_tag(v_x_1129_) == 0)
{
return v_x_1128_;
}
else
{
lean_object* v_head_1130_; lean_object* v_tail_1131_; lean_object* v___x_1132_; 
v_head_1130_ = lean_ctor_get(v_x_1129_, 0);
lean_inc(v_head_1130_);
v_tail_1131_ = lean_ctor_get(v_x_1129_, 1);
lean_inc(v_tail_1131_);
lean_dec_ref_known(v_x_1129_, 2);
v___x_1132_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_newState_1127_, v_head_1130_);
if (lean_obj_tag(v___x_1132_) == 1)
{
lean_object* v_val_1133_; lean_object* v___x_1134_; 
v_val_1133_ = lean_ctor_get(v___x_1132_, 0);
lean_inc(v_val_1133_);
lean_dec_ref_known(v___x_1132_, 1);
v___x_1134_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_head_1130_, v_val_1133_, v_x_1128_);
v_x_1128_ = v___x_1134_;
v_x_1129_ = v_tail_1131_;
goto _start;
}
else
{
lean_dec(v___x_1132_);
lean_dec(v_head_1130_);
v_x_1129_ = v_tail_1131_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_mkMapDeclarationExtension_spec__0___redArg___boxed(lean_object* v_newState_1137_, lean_object* v_x_1138_, lean_object* v_x_1139_){
_start:
{
lean_object* v_res_1140_; 
v_res_1140_ = l_List_foldl___at___00Lean_mkMapDeclarationExtension_spec__0___redArg(v_newState_1137_, v_x_1138_, v_x_1139_);
lean_dec(v_newState_1137_);
return v_res_1140_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__3(lean_object* v_x_1141_, lean_object* v_newState_1142_, lean_object* v_newConsts_1143_, lean_object* v_s_1144_){
_start:
{
lean_object* v___x_1145_; 
v___x_1145_ = l_List_foldl___at___00Lean_mkMapDeclarationExtension_spec__0___redArg(v_newState_1142_, v_s_1144_, v_newConsts_1143_);
return v___x_1145_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__3___boxed(lean_object* v_x_1146_, lean_object* v_newState_1147_, lean_object* v_newConsts_1148_, lean_object* v_s_1149_){
_start:
{
lean_object* v_res_1150_; 
v_res_1150_ = l_Lean_mkMapDeclarationExtension___redArg___lam__3(v_x_1146_, v_newState_1147_, v_newConsts_1148_, v_s_1149_);
lean_dec(v_newState_1147_);
lean_dec(v_x_1146_);
return v_res_1150_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__2(lean_object* v_x_1151_){
_start:
{
lean_object* v___x_1152_; 
v___x_1152_ = ((lean_object*)(l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__2___closed__0));
return v___x_1152_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__2___boxed(lean_object* v_x_1153_){
_start:
{
lean_object* v_res_1154_; 
v_res_1154_ = l_Lean_mkMapDeclarationExtension___redArg___lam__2(v_x_1153_);
lean_dec(v_x_1153_);
return v_res_1154_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__4(lean_object* v___x_1155_){
_start:
{
lean_object* v___x_1157_; 
v___x_1157_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1157_, 0, v___x_1155_);
return v___x_1157_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__4___boxed(lean_object* v___x_1158_, lean_object* v___y_1159_){
_start:
{
lean_object* v_res_1160_; 
v_res_1160_ = l_Lean_mkMapDeclarationExtension___redArg___lam__4(v___x_1158_);
return v_res_1160_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__5(lean_object* v___x_1161_, lean_object* v_x_1162_, lean_object* v___y_1163_){
_start:
{
lean_object* v___x_1165_; 
v___x_1165_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1165_, 0, v___x_1161_);
return v___x_1165_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__5___boxed(lean_object* v___x_1166_, lean_object* v_x_1167_, lean_object* v___y_1168_, lean_object* v___y_1169_){
_start:
{
lean_object* v_res_1170_; 
v_res_1170_ = l_Lean_mkMapDeclarationExtension___redArg___lam__5(v___x_1166_, v_x_1167_, v___y_1168_);
lean_dec_ref(v___y_1168_);
lean_dec_ref(v_x_1167_);
return v_res_1170_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg(lean_object* v_name_1180_, lean_object* v_asyncMode_1181_, uint8_t v_logWrites_1182_, lean_object* v_exportEntriesFn_1183_){
_start:
{
lean_object* v___f_1185_; lean_object* v___f_1186_; lean_object* v___f_1187_; lean_object* v___f_1188_; lean_object* v___f_1189_; lean_object* v___f_1190_; lean_object* v___x_1191_; uint8_t v___x_1192_; lean_object* v___x_1193_; lean_object* v___x_1194_; lean_object* v___x_1195_; 
v___f_1185_ = ((lean_object*)(l_Lean_mkMapDeclarationExtension___redArg___closed__0));
v___f_1186_ = lean_alloc_closure((void*)(l_Lean_mkMapDeclarationExtension___redArg___lam__1), 3, 1);
lean_closure_set(v___f_1186_, 0, v_exportEntriesFn_1183_);
v___f_1187_ = ((lean_object*)(l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__3));
v___f_1188_ = ((lean_object*)(l_Lean_mkMapDeclarationExtension___redArg___closed__2));
v___f_1189_ = ((lean_object*)(l_Lean_mkMapDeclarationExtension___redArg___closed__3));
v___f_1190_ = ((lean_object*)(l_Lean_mkMapDeclarationExtension___redArg___closed__4));
v___x_1191_ = ((lean_object*)(l_Lean_mkMapDeclarationExtension___redArg___closed__5));
v___x_1192_ = 0;
v___x_1193_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_1193_, 0, v_name_1180_);
lean_ctor_set(v___x_1193_, 1, v___f_1189_);
lean_ctor_set(v___x_1193_, 2, v___f_1190_);
lean_ctor_set(v___x_1193_, 3, v___f_1185_);
lean_ctor_set(v___x_1193_, 4, v___f_1186_);
lean_ctor_set(v___x_1193_, 5, v___f_1187_);
lean_ctor_set(v___x_1193_, 6, v_asyncMode_1181_);
lean_ctor_set(v___x_1193_, 7, v___x_1191_);
lean_ctor_set_uint8(v___x_1193_, sizeof(void*)*8, v___x_1192_);
lean_ctor_set_uint8(v___x_1193_, sizeof(void*)*8 + 1, v_logWrites_1182_);
v___x_1194_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1194_, 0, v___x_1193_);
lean_ctor_set(v___x_1194_, 1, v___f_1188_);
v___x_1195_ = l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_1194_);
if (lean_obj_tag(v___x_1195_) == 0)
{
lean_object* v_a_1196_; lean_object* v___x_1198_; uint8_t v_isShared_1199_; uint8_t v_isSharedCheck_1203_; 
v_a_1196_ = lean_ctor_get(v___x_1195_, 0);
v_isSharedCheck_1203_ = !lean_is_exclusive(v___x_1195_);
if (v_isSharedCheck_1203_ == 0)
{
v___x_1198_ = v___x_1195_;
v_isShared_1199_ = v_isSharedCheck_1203_;
goto v_resetjp_1197_;
}
else
{
lean_inc(v_a_1196_);
lean_dec(v___x_1195_);
v___x_1198_ = lean_box(0);
v_isShared_1199_ = v_isSharedCheck_1203_;
goto v_resetjp_1197_;
}
v_resetjp_1197_:
{
lean_object* v___x_1201_; 
if (v_isShared_1199_ == 0)
{
v___x_1201_ = v___x_1198_;
goto v_reusejp_1200_;
}
else
{
lean_object* v_reuseFailAlloc_1202_; 
v_reuseFailAlloc_1202_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1202_, 0, v_a_1196_);
v___x_1201_ = v_reuseFailAlloc_1202_;
goto v_reusejp_1200_;
}
v_reusejp_1200_:
{
return v___x_1201_;
}
}
}
else
{
lean_object* v_a_1204_; lean_object* v___x_1206_; uint8_t v_isShared_1207_; uint8_t v_isSharedCheck_1211_; 
v_a_1204_ = lean_ctor_get(v___x_1195_, 0);
v_isSharedCheck_1211_ = !lean_is_exclusive(v___x_1195_);
if (v_isSharedCheck_1211_ == 0)
{
v___x_1206_ = v___x_1195_;
v_isShared_1207_ = v_isSharedCheck_1211_;
goto v_resetjp_1205_;
}
else
{
lean_inc(v_a_1204_);
lean_dec(v___x_1195_);
v___x_1206_ = lean_box(0);
v_isShared_1207_ = v_isSharedCheck_1211_;
goto v_resetjp_1205_;
}
v_resetjp_1205_:
{
lean_object* v___x_1209_; 
if (v_isShared_1207_ == 0)
{
v___x_1209_ = v___x_1206_;
goto v_reusejp_1208_;
}
else
{
lean_object* v_reuseFailAlloc_1210_; 
v_reuseFailAlloc_1210_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1210_, 0, v_a_1204_);
v___x_1209_ = v_reuseFailAlloc_1210_;
goto v_reusejp_1208_;
}
v_reusejp_1208_:
{
return v___x_1209_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___boxed(lean_object* v_name_1212_, lean_object* v_asyncMode_1213_, lean_object* v_logWrites_1214_, lean_object* v_exportEntriesFn_1215_, lean_object* v_a_1216_){
_start:
{
uint8_t v_logWrites_boxed_1217_; lean_object* v_res_1218_; 
v_logWrites_boxed_1217_ = lean_unbox(v_logWrites_1214_);
v_res_1218_ = l_Lean_mkMapDeclarationExtension___redArg(v_name_1212_, v_asyncMode_1213_, v_logWrites_boxed_1217_, v_exportEntriesFn_1215_);
return v_res_1218_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension(lean_object* v_00_u03b1_1219_, lean_object* v_name_1220_, lean_object* v_asyncMode_1221_, uint8_t v_logWrites_1222_, lean_object* v_exportEntriesFn_1223_){
_start:
{
lean_object* v___x_1225_; 
v___x_1225_ = l_Lean_mkMapDeclarationExtension___redArg(v_name_1220_, v_asyncMode_1221_, v_logWrites_1222_, v_exportEntriesFn_1223_);
return v___x_1225_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___boxed(lean_object* v_00_u03b1_1226_, lean_object* v_name_1227_, lean_object* v_asyncMode_1228_, lean_object* v_logWrites_1229_, lean_object* v_exportEntriesFn_1230_, lean_object* v_a_1231_){
_start:
{
uint8_t v_logWrites_boxed_1232_; lean_object* v_res_1233_; 
v_logWrites_boxed_1232_ = lean_unbox(v_logWrites_1229_);
v_res_1233_ = l_Lean_mkMapDeclarationExtension(v_00_u03b1_1226_, v_name_1227_, v_asyncMode_1228_, v_logWrites_boxed_1232_, v_exportEntriesFn_1230_);
return v_res_1233_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_mkMapDeclarationExtension_spec__0(lean_object* v_00_u03b1_1234_, lean_object* v_newState_1235_, lean_object* v_x_1236_, lean_object* v_x_1237_){
_start:
{
lean_object* v___x_1238_; 
v___x_1238_ = l_List_foldl___at___00Lean_mkMapDeclarationExtension_spec__0___redArg(v_newState_1235_, v_x_1236_, v_x_1237_);
return v___x_1238_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_mkMapDeclarationExtension_spec__0___boxed(lean_object* v_00_u03b1_1239_, lean_object* v_newState_1240_, lean_object* v_x_1241_, lean_object* v_x_1242_){
_start:
{
lean_object* v_res_1243_; 
v_res_1243_ = l_List_foldl___at___00Lean_mkMapDeclarationExtension_spec__0(v_00_u03b1_1239_, v_newState_1240_, v_x_1241_, v_x_1242_);
lean_dec(v_newState_1240_);
return v_res_1243_;
}
}
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_insert___redArg___lam__0(lean_object* v_addEntryFn_1244_, lean_object* v___x_1245_, lean_object* v_s_1246_){
_start:
{
lean_object* v_importedEntries_1247_; lean_object* v_state_1248_; lean_object* v___x_1250_; uint8_t v_isShared_1251_; uint8_t v_isSharedCheck_1256_; 
v_importedEntries_1247_ = lean_ctor_get(v_s_1246_, 0);
v_state_1248_ = lean_ctor_get(v_s_1246_, 1);
v_isSharedCheck_1256_ = !lean_is_exclusive(v_s_1246_);
if (v_isSharedCheck_1256_ == 0)
{
v___x_1250_ = v_s_1246_;
v_isShared_1251_ = v_isSharedCheck_1256_;
goto v_resetjp_1249_;
}
else
{
lean_inc(v_state_1248_);
lean_inc(v_importedEntries_1247_);
lean_dec(v_s_1246_);
v___x_1250_ = lean_box(0);
v_isShared_1251_ = v_isSharedCheck_1256_;
goto v_resetjp_1249_;
}
v_resetjp_1249_:
{
lean_object* v_state_1252_; lean_object* v___x_1254_; 
v_state_1252_ = lean_apply_2(v_addEntryFn_1244_, v_state_1248_, v___x_1245_);
if (v_isShared_1251_ == 0)
{
lean_ctor_set(v___x_1250_, 1, v_state_1252_);
v___x_1254_ = v___x_1250_;
goto v_reusejp_1253_;
}
else
{
lean_object* v_reuseFailAlloc_1255_; 
v_reuseFailAlloc_1255_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1255_, 0, v_importedEntries_1247_);
lean_ctor_set(v_reuseFailAlloc_1255_, 1, v_state_1252_);
v___x_1254_ = v_reuseFailAlloc_1255_;
goto v_reusejp_1253_;
}
v_reusejp_1253_:
{
return v___x_1254_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_insert___redArg(lean_object* v_ext_1263_, lean_object* v_env_1264_, lean_object* v_declName_1265_, lean_object* v_val_1266_, uint8_t v_allowOverwrite_1267_){
_start:
{
lean_object* v___x_1279_; 
v___x_1279_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1264_, v_declName_1265_);
if (lean_obj_tag(v___x_1279_) == 1)
{
lean_object* v_val_1280_; lean_object* v_name_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; lean_object* v___x_1284_; lean_object* v___x_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; uint8_t v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; 
lean_dec(v_val_1266_);
v_val_1280_ = lean_ctor_get(v___x_1279_, 0);
lean_inc(v_val_1280_);
lean_dec_ref_known(v___x_1279_, 1);
v_name_1281_ = lean_ctor_get(v_ext_1263_, 1);
lean_inc(v_name_1281_);
lean_dec_ref(v_ext_1263_);
v___x_1282_ = lean_box(0);
v___x_1283_ = ((lean_object*)(l_Lean_TagDeclarationExtension_tag___closed__0));
v___x_1284_ = ((lean_object*)(l_Lean_MapDeclarationExtension_insert___redArg___closed__0));
v___x_1285_ = lean_unsigned_to_nat(297u);
v___x_1286_ = lean_unsigned_to_nat(4u);
v___x_1287_ = ((lean_object*)(l_Lean_MapDeclarationExtension_insert___redArg___closed__1));
v___x_1288_ = 1;
v___x_1289_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_declName_1265_, v___x_1288_);
v___x_1290_ = lean_string_append(v___x_1287_, v___x_1289_);
lean_dec_ref(v___x_1289_);
v___x_1291_ = ((lean_object*)(l_Lean_MapDeclarationExtension_insert___redArg___closed__2));
v___x_1292_ = lean_string_append(v___x_1290_, v___x_1291_);
v___x_1293_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1281_, v___x_1288_);
v___x_1294_ = lean_string_append(v___x_1292_, v___x_1293_);
lean_dec_ref(v___x_1293_);
v___x_1295_ = ((lean_object*)(l_Lean_MapDeclarationExtension_insert___redArg___closed__3));
v___x_1296_ = lean_string_append(v___x_1294_, v___x_1295_);
v___x_1297_ = l_Lean_Environment_allImportedModuleNames(v_env_1264_);
v___x_1298_ = lean_array_get(v___x_1282_, v___x_1297_, v_val_1280_);
lean_dec(v_val_1280_);
lean_dec_ref(v___x_1297_);
v___x_1299_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1298_, v___x_1288_);
v___x_1300_ = lean_string_append(v___x_1296_, v___x_1299_);
lean_dec_ref(v___x_1299_);
v___x_1301_ = ((lean_object*)(l_Lean_MapDeclarationExtension_insert___redArg___closed__4));
v___x_1302_ = lean_string_append(v___x_1300_, v___x_1301_);
v___x_1303_ = l_mkPanicMessageWithDecl(v___x_1283_, v___x_1284_, v___x_1285_, v___x_1286_, v___x_1302_);
lean_dec_ref(v___x_1302_);
v___x_1304_ = lean_panic_fn_borrowed(v_env_1264_, v___x_1303_);
lean_dec_ref(v_env_1264_);
return v___x_1304_;
}
else
{
lean_dec(v___x_1279_);
if (v_allowOverwrite_1267_ == 0)
{
lean_object* v___x_1305_; lean_object* v___x_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; uint8_t v___x_1309_; 
v___x_1305_ = lean_box(1);
v___x_1306_ = lean_box(1);
v___x_1307_ = lean_box(0);
lean_inc_ref(v_env_1264_);
v___x_1308_ = l_Lean_PersistentEnvExtension_getState___redArg(v___x_1305_, v_ext_1263_, v_env_1264_, v___x_1306_, v___x_1307_, v_allowOverwrite_1267_);
v___x_1309_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_declName_1265_, v___x_1308_);
lean_dec(v___x_1308_);
if (v___x_1309_ == 0)
{
goto v___jp_1268_;
}
else
{
lean_object* v_name_1310_; lean_object* v___x_1311_; lean_object* v___x_1312_; lean_object* v___x_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; lean_object* v___x_1323_; lean_object* v___x_1324_; lean_object* v___x_1325_; 
lean_dec(v_val_1266_);
v_name_1310_ = lean_ctor_get(v_ext_1263_, 1);
lean_inc(v_name_1310_);
lean_dec_ref(v_ext_1263_);
v___x_1311_ = ((lean_object*)(l_Lean_TagDeclarationExtension_tag___closed__0));
v___x_1312_ = ((lean_object*)(l_Lean_MapDeclarationExtension_insert___redArg___closed__0));
v___x_1313_ = lean_unsigned_to_nat(304u);
v___x_1314_ = lean_unsigned_to_nat(4u);
v___x_1315_ = ((lean_object*)(l_Lean_MapDeclarationExtension_insert___redArg___closed__1));
v___x_1316_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_declName_1265_, v___x_1309_);
v___x_1317_ = lean_string_append(v___x_1315_, v___x_1316_);
lean_dec_ref(v___x_1316_);
v___x_1318_ = ((lean_object*)(l_Lean_MapDeclarationExtension_insert___redArg___closed__2));
v___x_1319_ = lean_string_append(v___x_1317_, v___x_1318_);
v___x_1320_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1310_, v___x_1309_);
v___x_1321_ = lean_string_append(v___x_1319_, v___x_1320_);
lean_dec_ref(v___x_1320_);
v___x_1322_ = ((lean_object*)(l_Lean_MapDeclarationExtension_insert___redArg___closed__5));
v___x_1323_ = lean_string_append(v___x_1321_, v___x_1322_);
v___x_1324_ = l_mkPanicMessageWithDecl(v___x_1311_, v___x_1312_, v___x_1313_, v___x_1314_, v___x_1323_);
lean_dec_ref(v___x_1323_);
v___x_1325_ = lean_panic_fn_borrowed(v_env_1264_, v___x_1324_);
lean_dec_ref(v_env_1264_);
return v___x_1325_;
}
}
else
{
goto v___jp_1268_;
}
}
v___jp_1268_:
{
lean_object* v_toEnvExtension_1269_; lean_object* v_addEntryFn_1270_; lean_object* v_asyncMode_1271_; uint8_t v_logWrites_1272_; lean_object* v___x_1273_; lean_object* v___f_1274_; uint8_t v___x_1275_; 
v_toEnvExtension_1269_ = lean_ctor_get(v_ext_1263_, 0);
lean_inc_ref(v_toEnvExtension_1269_);
v_addEntryFn_1270_ = lean_ctor_get(v_ext_1263_, 3);
lean_inc(v_addEntryFn_1270_);
lean_dec_ref(v_ext_1263_);
v_asyncMode_1271_ = lean_ctor_get(v_toEnvExtension_1269_, 2);
lean_inc(v_asyncMode_1271_);
v_logWrites_1272_ = lean_ctor_get_uint8(v_toEnvExtension_1269_, sizeof(void*)*6);
lean_inc(v_declName_1265_);
v___x_1273_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1273_, 0, v_declName_1265_);
lean_ctor_set(v___x_1273_, 1, v_val_1266_);
v___f_1274_ = lean_alloc_closure((void*)(l_Lean_MapDeclarationExtension_insert___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1274_, 0, v_addEntryFn_1270_);
lean_closure_set(v___f_1274_, 1, v___x_1273_);
v___x_1275_ = 1;
if (v_logWrites_1272_ == 0)
{
lean_object* v___x_1276_; 
v___x_1276_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1269_, v_env_1264_, v___f_1274_, v_asyncMode_1271_, v_declName_1265_, v___x_1275_);
lean_dec(v_asyncMode_1271_);
return v___x_1276_;
}
else
{
lean_object* v___x_1277_; lean_object* v___x_1278_; 
lean_inc(v_declName_1265_);
v___x_1277_ = l_Lean_Environment_logDeclChange(v_env_1264_, v_declName_1265_);
v___x_1278_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1269_, v___x_1277_, v___f_1274_, v_asyncMode_1271_, v_declName_1265_, v___x_1275_);
lean_dec(v_asyncMode_1271_);
return v___x_1278_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_insert___redArg___boxed(lean_object* v_ext_1326_, lean_object* v_env_1327_, lean_object* v_declName_1328_, lean_object* v_val_1329_, lean_object* v_allowOverwrite_1330_){
_start:
{
uint8_t v_allowOverwrite_boxed_1331_; lean_object* v_res_1332_; 
v_allowOverwrite_boxed_1331_ = lean_unbox(v_allowOverwrite_1330_);
v_res_1332_ = l_Lean_MapDeclarationExtension_insert___redArg(v_ext_1326_, v_env_1327_, v_declName_1328_, v_val_1329_, v_allowOverwrite_boxed_1331_);
return v_res_1332_;
}
}
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_insert(lean_object* v_00_u03b1_1333_, lean_object* v_ext_1334_, lean_object* v_env_1335_, lean_object* v_declName_1336_, lean_object* v_val_1337_, uint8_t v_allowOverwrite_1338_){
_start:
{
lean_object* v___x_1339_; 
v___x_1339_ = l_Lean_MapDeclarationExtension_insert___redArg(v_ext_1334_, v_env_1335_, v_declName_1336_, v_val_1337_, v_allowOverwrite_1338_);
return v___x_1339_;
}
}
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_insert___boxed(lean_object* v_00_u03b1_1340_, lean_object* v_ext_1341_, lean_object* v_env_1342_, lean_object* v_declName_1343_, lean_object* v_val_1344_, lean_object* v_allowOverwrite_1345_){
_start:
{
uint8_t v_allowOverwrite_boxed_1346_; lean_object* v_res_1347_; 
v_allowOverwrite_boxed_1346_ = lean_unbox(v_allowOverwrite_1345_);
v_res_1347_ = l_Lean_MapDeclarationExtension_insert(v_00_u03b1_1340_, v_ext_1341_, v_env_1342_, v_declName_1343_, v_val_1344_, v_allowOverwrite_boxed_1346_);
return v_res_1347_;
}
}
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_find_x3f___redArg(lean_object* v_ext_1348_, lean_object* v_env_1349_, lean_object* v_declName_1350_, lean_object* v_asyncMode_1351_, uint8_t v_level_1352_){
_start:
{
lean_object* v___x_1353_; lean_object* v___x_1354_; 
v___x_1353_ = lean_box(1);
v___x_1354_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1349_, v_declName_1350_);
if (lean_obj_tag(v___x_1354_) == 0)
{
uint8_t v___x_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; 
v___x_1355_ = 0;
lean_inc(v_declName_1350_);
v___x_1356_ = l_Lean_PersistentEnvExtension_getState___redArg(v___x_1353_, v_ext_1348_, v_env_1349_, v_asyncMode_1351_, v_declName_1350_, v___x_1355_);
v___x_1357_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_1356_, v_declName_1350_);
lean_dec(v_declName_1350_);
lean_dec(v___x_1356_);
return v___x_1357_;
}
else
{
lean_object* v_val_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; 
v_val_1358_ = lean_ctor_get(v___x_1354_, 0);
lean_inc(v_val_1358_);
lean_dec_ref_known(v___x_1354_, 1);
v___x_1359_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_1353_, v_ext_1348_, v_env_1349_, v_val_1358_, v_level_1352_);
lean_dec(v_val_1358_);
lean_dec_ref(v_env_1349_);
v___x_1360_ = l_Lean_findSortedByName_x3f___redArg(v___x_1359_, v_declName_1350_);
lean_dec(v_declName_1350_);
lean_dec_ref(v___x_1359_);
if (lean_obj_tag(v___x_1360_) == 0)
{
lean_object* v___x_1361_; 
v___x_1361_ = lean_box(0);
return v___x_1361_;
}
else
{
lean_object* v_val_1362_; lean_object* v___x_1364_; uint8_t v_isShared_1365_; uint8_t v_isSharedCheck_1370_; 
v_val_1362_ = lean_ctor_get(v___x_1360_, 0);
v_isSharedCheck_1370_ = !lean_is_exclusive(v___x_1360_);
if (v_isSharedCheck_1370_ == 0)
{
v___x_1364_ = v___x_1360_;
v_isShared_1365_ = v_isSharedCheck_1370_;
goto v_resetjp_1363_;
}
else
{
lean_inc(v_val_1362_);
lean_dec(v___x_1360_);
v___x_1364_ = lean_box(0);
v_isShared_1365_ = v_isSharedCheck_1370_;
goto v_resetjp_1363_;
}
v_resetjp_1363_:
{
lean_object* v_snd_1366_; lean_object* v___x_1368_; 
v_snd_1366_ = lean_ctor_get(v_val_1362_, 1);
lean_inc(v_snd_1366_);
lean_dec(v_val_1362_);
if (v_isShared_1365_ == 0)
{
lean_ctor_set(v___x_1364_, 0, v_snd_1366_);
v___x_1368_ = v___x_1364_;
goto v_reusejp_1367_;
}
else
{
lean_object* v_reuseFailAlloc_1369_; 
v_reuseFailAlloc_1369_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1369_, 0, v_snd_1366_);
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
}
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_find_x3f___redArg___boxed(lean_object* v_ext_1371_, lean_object* v_env_1372_, lean_object* v_declName_1373_, lean_object* v_asyncMode_1374_, lean_object* v_level_1375_){
_start:
{
uint8_t v_level_boxed_1376_; lean_object* v_res_1377_; 
v_level_boxed_1376_ = lean_unbox(v_level_1375_);
v_res_1377_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v_ext_1371_, v_env_1372_, v_declName_1373_, v_asyncMode_1374_, v_level_boxed_1376_);
lean_dec(v_asyncMode_1374_);
lean_dec_ref(v_ext_1371_);
return v_res_1377_;
}
}
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_find_x3f(lean_object* v_00_u03b1_1378_, lean_object* v_inst_1379_, lean_object* v_ext_1380_, lean_object* v_env_1381_, lean_object* v_declName_1382_, lean_object* v_asyncMode_1383_, uint8_t v_level_1384_){
_start:
{
lean_object* v___x_1385_; 
v___x_1385_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v_ext_1380_, v_env_1381_, v_declName_1382_, v_asyncMode_1383_, v_level_1384_);
return v___x_1385_;
}
}
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_find_x3f___boxed(lean_object* v_00_u03b1_1386_, lean_object* v_inst_1387_, lean_object* v_ext_1388_, lean_object* v_env_1389_, lean_object* v_declName_1390_, lean_object* v_asyncMode_1391_, lean_object* v_level_1392_){
_start:
{
uint8_t v_level_boxed_1393_; lean_object* v_res_1394_; 
v_level_boxed_1393_ = lean_unbox(v_level_1392_);
v_res_1394_ = l_Lean_MapDeclarationExtension_find_x3f(v_00_u03b1_1386_, v_inst_1387_, v_ext_1388_, v_env_1389_, v_declName_1390_, v_asyncMode_1391_, v_level_boxed_1393_);
lean_dec(v_asyncMode_1391_);
lean_dec_ref(v_ext_1388_);
lean_dec(v_inst_1387_);
return v_res_1394_;
}
}
LEAN_EXPORT uint8_t l_Lean_MapDeclarationExtension_contains___redArg(lean_object* v_ext_1395_, lean_object* v_env_1396_, lean_object* v_declName_1397_, lean_object* v_asyncMode_1398_){
_start:
{
lean_object* v___x_1399_; lean_object* v___x_1400_; 
v___x_1399_ = lean_box(1);
v___x_1400_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1396_, v_declName_1397_);
if (lean_obj_tag(v___x_1400_) == 0)
{
uint8_t v___x_1401_; lean_object* v___x_1402_; uint8_t v___x_1403_; 
v___x_1401_ = 0;
lean_inc(v_declName_1397_);
v___x_1402_ = l_Lean_PersistentEnvExtension_getState___redArg(v___x_1399_, v_ext_1395_, v_env_1396_, v_asyncMode_1398_, v_declName_1397_, v___x_1401_);
v___x_1403_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_declName_1397_, v___x_1402_);
lean_dec(v___x_1402_);
lean_dec(v_declName_1397_);
return v___x_1403_;
}
else
{
lean_object* v_val_1404_; uint8_t v___x_1405_; lean_object* v___x_1406_; lean_object* v___x_1407_; 
v_val_1404_ = lean_ctor_get(v___x_1400_, 0);
lean_inc(v_val_1404_);
lean_dec_ref_known(v___x_1400_, 1);
v___x_1405_ = 0;
v___x_1406_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_1399_, v_ext_1395_, v_env_1396_, v_val_1404_, v___x_1405_);
lean_dec(v_val_1404_);
lean_dec_ref(v_env_1396_);
v___x_1407_ = l_Lean_findSortedByName_x3f___redArg(v___x_1406_, v_declName_1397_);
lean_dec(v_declName_1397_);
lean_dec_ref(v___x_1406_);
if (lean_obj_tag(v___x_1407_) == 0)
{
uint8_t v___x_1408_; 
v___x_1408_ = 0;
return v___x_1408_;
}
else
{
uint8_t v___x_1409_; 
lean_dec_ref_known(v___x_1407_, 1);
v___x_1409_ = 1;
return v___x_1409_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_contains___redArg___boxed(lean_object* v_ext_1410_, lean_object* v_env_1411_, lean_object* v_declName_1412_, lean_object* v_asyncMode_1413_){
_start:
{
uint8_t v_res_1414_; lean_object* v_r_1415_; 
v_res_1414_ = l_Lean_MapDeclarationExtension_contains___redArg(v_ext_1410_, v_env_1411_, v_declName_1412_, v_asyncMode_1413_);
lean_dec(v_asyncMode_1413_);
lean_dec_ref(v_ext_1410_);
v_r_1415_ = lean_box(v_res_1414_);
return v_r_1415_;
}
}
LEAN_EXPORT uint8_t l_Lean_MapDeclarationExtension_contains(lean_object* v_00_u03b1_1416_, lean_object* v_inst_1417_, lean_object* v_ext_1418_, lean_object* v_env_1419_, lean_object* v_declName_1420_, lean_object* v_asyncMode_1421_){
_start:
{
uint8_t v___x_1422_; 
v___x_1422_ = l_Lean_MapDeclarationExtension_contains___redArg(v_ext_1418_, v_env_1419_, v_declName_1420_, v_asyncMode_1421_);
return v___x_1422_;
}
}
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_contains___boxed(lean_object* v_00_u03b1_1423_, lean_object* v_inst_1424_, lean_object* v_ext_1425_, lean_object* v_env_1426_, lean_object* v_declName_1427_, lean_object* v_asyncMode_1428_){
_start:
{
uint8_t v_res_1429_; lean_object* v_r_1430_; 
v_res_1429_ = l_Lean_MapDeclarationExtension_contains(v_00_u03b1_1423_, v_inst_1424_, v_ext_1425_, v_env_1426_, v_declName_1427_, v_asyncMode_1428_);
lean_dec(v_asyncMode_1428_);
lean_dec_ref(v_ext_1425_);
lean_dec(v_inst_1424_);
v_r_1430_ = lean_box(v_res_1429_);
return v_r_1430_;
}
}
lean_object* runtime_initialize_Lean_Environment(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_UInt_Lemmas(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_EnvExtension(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Environment(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_UInt_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_TagDeclarationExtension_instInhabited___aux__1 = _init_l_Lean_TagDeclarationExtension_instInhabited___aux__1();
lean_mark_persistent(l_Lean_TagDeclarationExtension_instInhabited___aux__1);
l_Lean_TagDeclarationExtension_instInhabited = _init_l_Lean_TagDeclarationExtension_instInhabited();
lean_mark_persistent(l_Lean_TagDeclarationExtension_instInhabited);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_EnvExtension(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam = _init_l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam();
lean_mark_persistent(l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam);
l_Lean_mkTagDeclarationExtension___auto__1 = _init_l_Lean_mkTagDeclarationExtension___auto__1();
lean_mark_persistent(l_Lean_mkTagDeclarationExtension___auto__1);
l_Lean_mkMapDeclarationExtension___auto__3 = _init_l_Lean_mkMapDeclarationExtension___auto__3();
lean_mark_persistent(l_Lean_mkMapDeclarationExtension___auto__3);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Environment(uint8_t builtin);
lean_object* initialize_Init_Data_UInt_Lemmas(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_EnvExtension(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Environment(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_UInt_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_EnvExtension(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_EnvExtension(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_EnvExtension(builtin);
}
#ifdef __cplusplus
}
#endif
