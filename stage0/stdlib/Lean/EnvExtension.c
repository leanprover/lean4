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
lean_object* lean_thunk_pure(lean_object*);
lean_object* l_Lean_instInhabitedPersistentEnvExtensionState___redArg(lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_thunk_get_own(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_instInhabitedEnvExtension_default___redArg();
uint8_t l_Lean_NameSet_contains(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_mk_thunk(lean_object*);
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
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___lam__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
static lean_once_cell_t l_Lean_TagDeclarationExtension_tag___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_TagDeclarationExtension_tag___closed__0;
static lean_once_cell_t l_Lean_TagDeclarationExtension_tag___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_TagDeclarationExtension_tag___closed__1;
static lean_once_cell_t l_Lean_TagDeclarationExtension_tag___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_TagDeclarationExtension_tag___closed__2;
static const lean_string_object l_Lean_TagDeclarationExtension_tag___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Lean.EnvExtension"};
static const lean_object* l_Lean_TagDeclarationExtension_tag___closed__3 = (const lean_object*)&l_Lean_TagDeclarationExtension_tag___closed__3_value;
static const lean_string_object l_Lean_TagDeclarationExtension_tag___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "Lean.TagDeclarationExtension.tag"};
static const lean_object* l_Lean_TagDeclarationExtension_tag___closed__4 = (const lean_object*)&l_Lean_TagDeclarationExtension_tag___closed__4_value;
static const lean_string_object l_Lean_TagDeclarationExtension_tag___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 310, .m_capacity = 310, .m_length = 309, .m_data = "assertion violation: env.getModuleIdxFor\? declName |>.isNone -- See comment at `TagDeclarationExtension`\n    -- Only the state visible on this branch, as in `MapDeclarationExtension.insert`: a tag added on\n    -- the still-running branch of `declName` is missed, which only costs a superfluous log entry.\n    "};
static const lean_object* l_Lean_TagDeclarationExtension_tag___closed__5 = (const lean_object*)&l_Lean_TagDeclarationExtension_tag___closed__5_value;
static lean_once_cell_t l_Lean_TagDeclarationExtension_tag___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_TagDeclarationExtension_tag___closed__6;
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_tag(lean_object*, lean_object*, lean_object*);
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
static lean_once_cell_t l_Lean_MapDeclarationExtension_insert___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MapDeclarationExtension_insert___redArg___closed__5;
static const lean_string_object l_Lean_MapDeclarationExtension_insert___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 136, .m_capacity = 136, .m_length = 135, .m_data = "`, it is already present; declaration-keyed extension entries are write-once (pass `allowOverwrite := true` if this update is intended)"};
static const lean_object* l_Lean_MapDeclarationExtension_insert___redArg___closed__6 = (const lean_object*)&l_Lean_MapDeclarationExtension_insert___redArg___closed__6_value;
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
lean_object* v_fst_192_; lean_object* v_snd_193_; lean_object* v___x_195_; uint8_t v_isShared_196_; uint8_t v_isSharedCheck_204_; 
v_fst_192_ = lean_ctor_get(v_s_190_, 0);
v_snd_193_ = lean_ctor_get(v_s_190_, 1);
v_isSharedCheck_204_ = !lean_is_exclusive(v_s_190_);
if (v_isSharedCheck_204_ == 0)
{
v___x_195_ = v_s_190_;
v_isShared_196_ = v_isSharedCheck_204_;
goto v_resetjp_194_;
}
else
{
lean_inc(v_snd_193_);
lean_inc(v_fst_192_);
lean_dec(v_s_190_);
v___x_195_ = lean_box(0);
v_isShared_196_ = v_isSharedCheck_204_;
goto v_resetjp_194_;
}
v_resetjp_194_:
{
lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_202_; 
lean_inc(v_e_191_);
v___x_197_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_197_, 0, v_e_191_);
lean_ctor_set(v___x_197_, 1, v_fst_192_);
v___x_198_ = lean_thunk_get_own(v_snd_193_);
lean_dec(v_snd_193_);
v___x_199_ = lean_apply_2(v_addEntryFn_189_, v___x_198_, v_e_191_);
v___x_200_ = lean_thunk_pure(v___x_199_);
if (v_isShared_196_ == 0)
{
lean_ctor_set(v___x_195_, 1, v___x_200_);
lean_ctor_set(v___x_195_, 0, v___x_197_);
v___x_202_ = v___x_195_;
goto v_reusejp_201_;
}
else
{
lean_object* v_reuseFailAlloc_203_; 
v_reuseFailAlloc_203_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_203_, 0, v___x_197_);
lean_ctor_set(v_reuseFailAlloc_203_, 1, v___x_200_);
v___x_202_ = v_reuseFailAlloc_203_;
goto v_reusejp_201_;
}
v_reusejp_201_:
{
return v___x_202_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___lam__1(lean_object* v_exportEntriesFnEx_x3f_205_, lean_object* v_toArrayFn_206_, lean_object* v_env_207_, lean_object* v_s_208_){
_start:
{
if (lean_obj_tag(v_exportEntriesFnEx_x3f_205_) == 0)
{
lean_object* v_fst_209_; lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; 
lean_dec_ref(v_env_207_);
v_fst_209_ = lean_ctor_get(v_s_208_, 0);
lean_inc(v_fst_209_);
lean_dec_ref(v_s_208_);
v___x_210_ = l_List_reverse___redArg(v_fst_209_);
v___x_211_ = lean_apply_1(v_toArrayFn_206_, v___x_210_);
lean_inc_ref_n(v___x_211_, 2);
v___x_212_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_212_, 0, v___x_211_);
lean_ctor_set(v___x_212_, 1, v___x_211_);
lean_ctor_set(v___x_212_, 2, v___x_211_);
return v___x_212_;
}
else
{
lean_object* v_val_213_; lean_object* v_fst_214_; lean_object* v_snd_215_; lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; 
lean_dec_ref(v_toArrayFn_206_);
v_val_213_ = lean_ctor_get(v_exportEntriesFnEx_x3f_205_, 0);
lean_inc(v_val_213_);
lean_dec_ref_known(v_exportEntriesFnEx_x3f_205_, 1);
v_fst_214_ = lean_ctor_get(v_s_208_, 0);
lean_inc(v_fst_214_);
v_snd_215_ = lean_ctor_get(v_s_208_, 1);
lean_inc(v_snd_215_);
lean_dec_ref(v_s_208_);
v___x_216_ = lean_thunk_get_own(v_snd_215_);
lean_dec(v_snd_215_);
v___x_217_ = l_List_reverse___redArg(v_fst_214_);
v___x_218_ = lean_apply_3(v_val_213_, v_env_207_, v___x_216_, v___x_217_);
return v___x_218_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___lam__2(lean_object* v_s_222_){
_start:
{
lean_object* v_fst_223_; lean_object* v___x_225_; uint8_t v_isShared_226_; uint8_t v_isSharedCheck_234_; 
v_fst_223_ = lean_ctor_get(v_s_222_, 0);
v_isSharedCheck_234_ = !lean_is_exclusive(v_s_222_);
if (v_isSharedCheck_234_ == 0)
{
lean_object* v_unused_235_; 
v_unused_235_ = lean_ctor_get(v_s_222_, 1);
lean_dec(v_unused_235_);
v___x_225_ = v_s_222_;
v_isShared_226_ = v_isSharedCheck_234_;
goto v_resetjp_224_;
}
else
{
lean_inc(v_fst_223_);
lean_dec(v_s_222_);
v___x_225_ = lean_box(0);
v_isShared_226_ = v_isSharedCheck_234_;
goto v_resetjp_224_;
}
v_resetjp_224_:
{
lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___x_232_; 
v___x_227_ = ((lean_object*)(l_Lean_registerSimplePersistentEnvExtension___redArg___lam__2___closed__1));
v___x_228_ = l_List_lengthTR___redArg(v_fst_223_);
lean_dec(v_fst_223_);
v___x_229_ = l_Nat_reprFast(v___x_228_);
lean_dec(v___x_228_);
v___x_230_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_230_, 0, v___x_229_);
if (v_isShared_226_ == 0)
{
lean_ctor_set_tag(v___x_225_, 5);
lean_ctor_set(v___x_225_, 1, v___x_230_);
lean_ctor_set(v___x_225_, 0, v___x_227_);
v___x_232_ = v___x_225_;
goto v_reusejp_231_;
}
else
{
lean_object* v_reuseFailAlloc_233_; 
v_reuseFailAlloc_233_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_233_, 0, v___x_227_);
lean_ctor_set(v_reuseFailAlloc_233_, 1, v___x_230_);
v___x_232_ = v_reuseFailAlloc_233_;
goto v_reusejp_231_;
}
v_reusejp_231_:
{
return v___x_232_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___lam__3(lean_object* v_x_238_){
_start:
{
lean_object* v___x_239_; 
v___x_239_ = ((lean_object*)(l_Lean_registerSimplePersistentEnvExtension___redArg___lam__3___closed__0));
return v___x_239_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___lam__3___boxed(lean_object* v_x_240_){
_start:
{
lean_object* v_res_241_; 
v_res_241_ = l_Lean_registerSimplePersistentEnvExtension___redArg___lam__3(v_x_240_);
lean_dec_ref(v_x_240_);
return v_res_241_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___lam__4(lean_object* v_addImportedFn_242_, lean_object* v_as_243_, lean_object* v_x_244_){
_start:
{
lean_object* v___x_245_; 
v___x_245_ = lean_apply_1(v_addImportedFn_242_, v_as_243_);
return v___x_245_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___lam__5(lean_object* v_addImportedFn_246_, lean_object* v___x_247_, lean_object* v_as_248_, lean_object* v___y_249_){
_start:
{
lean_object* v___f_251_; lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; 
v___f_251_ = lean_alloc_closure((void*)(l_Lean_registerSimplePersistentEnvExtension___redArg___lam__4), 3, 2);
lean_closure_set(v___f_251_, 0, v_addImportedFn_246_);
lean_closure_set(v___f_251_, 1, v_as_248_);
v___x_252_ = lean_mk_thunk(v___f_251_);
v___x_253_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_253_, 0, v___x_247_);
lean_ctor_set(v___x_253_, 1, v___x_252_);
v___x_254_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_254_, 0, v___x_253_);
return v___x_254_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___lam__5___boxed(lean_object* v_addImportedFn_255_, lean_object* v___x_256_, lean_object* v_as_257_, lean_object* v___y_258_, lean_object* v___y_259_){
_start:
{
lean_object* v_res_260_; 
v_res_260_ = l_Lean_registerSimplePersistentEnvExtension___redArg___lam__5(v_addImportedFn_255_, v___x_256_, v_as_257_, v___y_258_);
lean_dec_ref(v___y_258_);
return v_res_260_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___lam__6(lean_object* v_val_261_, lean_object* v___y_262_, lean_object* v___y_263_, lean_object* v___y_264_, lean_object* v___y_265_){
_start:
{
lean_object* v_fst_266_; lean_object* v_snd_267_; lean_object* v_fst_268_; lean_object* v_snd_269_; lean_object* v_fst_270_; lean_object* v_newEntries_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v_fst_275_; lean_object* v_snd_276_; lean_object* v___x_278_; uint8_t v_isShared_279_; uint8_t v_isSharedCheck_285_; 
v_fst_266_ = lean_ctor_get(v___y_265_, 0);
lean_inc(v_fst_266_);
v_snd_267_ = lean_ctor_get(v___y_265_, 1);
lean_inc(v_snd_267_);
lean_dec_ref(v___y_265_);
v_fst_268_ = lean_ctor_get(v___y_263_, 0);
lean_inc(v_fst_268_);
v_snd_269_ = lean_ctor_get(v___y_263_, 1);
lean_inc(v_snd_269_);
lean_dec_ref(v___y_263_);
v_fst_270_ = lean_ctor_get(v___y_262_, 0);
v_newEntries_271_ = l_Lean_takeNewEntries___redArg(v_fst_268_, v_fst_270_);
v___x_272_ = lean_thunk_get_own(v_snd_269_);
lean_dec(v_snd_269_);
v___x_273_ = lean_thunk_get_own(v_snd_267_);
lean_dec(v_snd_267_);
v___x_274_ = lean_apply_3(v_val_261_, v_newEntries_271_, v___x_272_, v___x_273_);
v_fst_275_ = lean_ctor_get(v___x_274_, 0);
v_snd_276_ = lean_ctor_get(v___x_274_, 1);
v_isSharedCheck_285_ = !lean_is_exclusive(v___x_274_);
if (v_isSharedCheck_285_ == 0)
{
v___x_278_ = v___x_274_;
v_isShared_279_ = v_isSharedCheck_285_;
goto v_resetjp_277_;
}
else
{
lean_inc(v_snd_276_);
lean_inc(v_fst_275_);
lean_dec(v___x_274_);
v___x_278_ = lean_box(0);
v_isShared_279_ = v_isSharedCheck_285_;
goto v_resetjp_277_;
}
v_resetjp_277_:
{
lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_283_; 
v___x_280_ = l_List_appendTR___redArg(v_fst_275_, v_fst_266_);
v___x_281_ = lean_thunk_pure(v_snd_276_);
if (v_isShared_279_ == 0)
{
lean_ctor_set(v___x_278_, 1, v___x_281_);
lean_ctor_set(v___x_278_, 0, v___x_280_);
v___x_283_ = v___x_278_;
goto v_reusejp_282_;
}
else
{
lean_object* v_reuseFailAlloc_284_; 
v_reuseFailAlloc_284_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_284_, 0, v___x_280_);
lean_ctor_set(v_reuseFailAlloc_284_, 1, v___x_281_);
v___x_283_ = v_reuseFailAlloc_284_;
goto v_reusejp_282_;
}
v_reusejp_282_:
{
return v___x_283_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___lam__6___boxed(lean_object* v_val_286_, lean_object* v___y_287_, lean_object* v___y_288_, lean_object* v___y_289_, lean_object* v___y_290_){
_start:
{
lean_object* v_res_291_; 
v_res_291_ = l_Lean_registerSimplePersistentEnvExtension___redArg___lam__6(v_val_286_, v___y_287_, v___y_288_, v___y_289_, v___y_290_);
lean_dec(v___y_289_);
lean_dec_ref(v___y_287_);
return v_res_291_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg(lean_object* v_descr_296_){
_start:
{
lean_object* v_name_298_; lean_object* v_addEntryFn_299_; lean_object* v_addImportedFn_300_; lean_object* v_toArrayFn_301_; lean_object* v_exportEntriesFnEx_x3f_302_; lean_object* v_asyncMode_303_; lean_object* v_replay_x3f_304_; uint8_t v_logWrites_305_; lean_object* v___f_306_; lean_object* v___f_307_; lean_object* v___f_308_; lean_object* v___f_309_; lean_object* v___x_310_; lean_object* v___f_311_; lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___y_318_; 
v_name_298_ = lean_ctor_get(v_descr_296_, 0);
lean_inc(v_name_298_);
v_addEntryFn_299_ = lean_ctor_get(v_descr_296_, 1);
lean_inc(v_addEntryFn_299_);
v_addImportedFn_300_ = lean_ctor_get(v_descr_296_, 2);
lean_inc_n(v_addImportedFn_300_, 2);
v_toArrayFn_301_ = lean_ctor_get(v_descr_296_, 3);
lean_inc_ref(v_toArrayFn_301_);
v_exportEntriesFnEx_x3f_302_ = lean_ctor_get(v_descr_296_, 4);
lean_inc(v_exportEntriesFnEx_x3f_302_);
v_asyncMode_303_ = lean_ctor_get(v_descr_296_, 5);
lean_inc(v_asyncMode_303_);
v_replay_x3f_304_ = lean_ctor_get(v_descr_296_, 6);
lean_inc(v_replay_x3f_304_);
v_logWrites_305_ = lean_ctor_get_uint8(v_descr_296_, sizeof(void*)*7);
lean_dec_ref(v_descr_296_);
v___f_306_ = lean_alloc_closure((void*)(l_Lean_registerSimplePersistentEnvExtension___redArg___lam__0), 3, 1);
lean_closure_set(v___f_306_, 0, v_addEntryFn_299_);
v___f_307_ = lean_alloc_closure((void*)(l_Lean_registerSimplePersistentEnvExtension___redArg___lam__1), 4, 2);
lean_closure_set(v___f_307_, 0, v_exportEntriesFnEx_x3f_302_);
lean_closure_set(v___f_307_, 1, v_toArrayFn_301_);
v___f_308_ = ((lean_object*)(l_Lean_registerSimplePersistentEnvExtension___redArg___closed__0));
v___f_309_ = ((lean_object*)(l_Lean_registerSimplePersistentEnvExtension___redArg___closed__1));
v___x_310_ = lean_box(0);
v___f_311_ = lean_alloc_closure((void*)(l_Lean_registerSimplePersistentEnvExtension___redArg___lam__5___boxed), 5, 2);
lean_closure_set(v___f_311_, 0, v_addImportedFn_300_);
lean_closure_set(v___f_311_, 1, v___x_310_);
v___x_312_ = ((lean_object*)(l_Lean_registerSimplePersistentEnvExtension___redArg___closed__2));
v___x_313_ = lean_apply_1(v_addImportedFn_300_, v___x_312_);
v___x_314_ = lean_thunk_pure(v___x_313_);
v___x_315_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_315_, 0, v___x_310_);
lean_ctor_set(v___x_315_, 1, v___x_314_);
v___x_316_ = lean_alloc_closure((void*)(l_instMonadEIO___aux__5___boxed), 4, 3);
lean_closure_set(v___x_316_, 0, lean_box(0));
lean_closure_set(v___x_316_, 1, lean_box(0));
lean_closure_set(v___x_316_, 2, v___x_315_);
if (lean_obj_tag(v_replay_x3f_304_) == 0)
{
lean_object* v___x_323_; 
v___x_323_ = lean_box(0);
v___y_318_ = v___x_323_;
goto v___jp_317_;
}
else
{
lean_object* v_val_324_; lean_object* v___x_326_; uint8_t v_isShared_327_; uint8_t v_isSharedCheck_332_; 
v_val_324_ = lean_ctor_get(v_replay_x3f_304_, 0);
v_isSharedCheck_332_ = !lean_is_exclusive(v_replay_x3f_304_);
if (v_isSharedCheck_332_ == 0)
{
v___x_326_ = v_replay_x3f_304_;
v_isShared_327_ = v_isSharedCheck_332_;
goto v_resetjp_325_;
}
else
{
lean_inc(v_val_324_);
lean_dec(v_replay_x3f_304_);
v___x_326_ = lean_box(0);
v_isShared_327_ = v_isSharedCheck_332_;
goto v_resetjp_325_;
}
v_resetjp_325_:
{
lean_object* v___f_328_; lean_object* v___x_330_; 
v___f_328_ = lean_alloc_closure((void*)(l_Lean_registerSimplePersistentEnvExtension___redArg___lam__6___boxed), 5, 1);
lean_closure_set(v___f_328_, 0, v_val_324_);
if (v_isShared_327_ == 0)
{
lean_ctor_set(v___x_326_, 0, v___f_328_);
v___x_330_ = v___x_326_;
goto v_reusejp_329_;
}
else
{
lean_object* v_reuseFailAlloc_331_; 
v_reuseFailAlloc_331_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_331_, 0, v___f_328_);
v___x_330_ = v_reuseFailAlloc_331_;
goto v_reusejp_329_;
}
v_reusejp_329_:
{
v___y_318_ = v___x_330_;
goto v___jp_317_;
}
}
}
v___jp_317_:
{
uint8_t v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_322_; 
v___x_319_ = 0;
v___x_320_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_320_, 0, v_name_298_);
lean_ctor_set(v___x_320_, 1, v___x_316_);
lean_ctor_set(v___x_320_, 2, v___f_311_);
lean_ctor_set(v___x_320_, 3, v___f_306_);
lean_ctor_set(v___x_320_, 4, v___f_307_);
lean_ctor_set(v___x_320_, 5, v___f_308_);
lean_ctor_set(v___x_320_, 6, v_asyncMode_303_);
lean_ctor_set(v___x_320_, 7, v___y_318_);
lean_ctor_set_uint8(v___x_320_, sizeof(void*)*8, v___x_319_);
lean_ctor_set_uint8(v___x_320_, sizeof(void*)*8 + 1, v_logWrites_305_);
v___x_321_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_321_, 0, v___x_320_);
lean_ctor_set(v___x_321_, 1, v___f_309_);
v___x_322_ = l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_321_);
return v___x_322_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___boxed(lean_object* v_descr_333_, lean_object* v_a_334_){
_start:
{
lean_object* v_res_335_; 
v_res_335_ = l_Lean_registerSimplePersistentEnvExtension___redArg(v_descr_333_);
return v_res_335_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension(lean_object* v_00_u03b1_336_, lean_object* v_00_u03c3_337_, lean_object* v_inst_338_, lean_object* v_descr_339_){
_start:
{
lean_object* v___x_341_; 
v___x_341_ = l_Lean_registerSimplePersistentEnvExtension___redArg(v_descr_339_);
return v___x_341_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___boxed(lean_object* v_00_u03b1_342_, lean_object* v_00_u03c3_343_, lean_object* v_inst_344_, lean_object* v_descr_345_, lean_object* v_a_346_){
_start:
{
lean_object* v_res_347_; 
v_res_347_ = l_Lean_registerSimplePersistentEnvExtension(v_00_u03b1_342_, v_00_u03c3_343_, v_inst_344_, v_descr_345_);
lean_dec(v_inst_344_);
return v_res_347_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__0(lean_object* v_x_351_, lean_object* v___y_352_){
_start:
{
lean_object* v___x_354_; lean_object* v___x_355_; 
v___x_354_ = ((lean_object*)(l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__0___closed__1));
v___x_355_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_355_, 0, v___x_354_);
return v___x_355_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__0___boxed(lean_object* v_x_356_, lean_object* v___y_357_, lean_object* v___y_358_){
_start:
{
lean_object* v_res_359_; 
v_res_359_ = l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__0(v_x_356_, v___y_357_);
lean_dec_ref(v___y_357_);
lean_dec_ref(v_x_356_);
return v_res_359_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__1(lean_object* v_s_360_, lean_object* v_x_361_){
_start:
{
lean_inc_ref(v_s_360_);
return v_s_360_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__1___boxed(lean_object* v_s_362_, lean_object* v_x_363_){
_start:
{
lean_object* v_res_364_; 
v_res_364_ = l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__1(v_s_362_, v_x_363_);
lean_dec(v_x_363_);
lean_dec_ref(v_s_362_);
return v_res_364_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__2(lean_object* v_x_367_, lean_object* v_x_368_){
_start:
{
lean_object* v___x_369_; 
v___x_369_ = ((lean_object*)(l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__2___closed__0));
return v___x_369_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__2___boxed(lean_object* v_x_370_, lean_object* v_x_371_){
_start:
{
lean_object* v_res_372_; 
v_res_372_ = l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__2(v_x_370_, v_x_371_);
lean_dec_ref(v_x_371_);
lean_dec_ref(v_x_370_);
return v_res_372_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__3(lean_object* v_x_373_){
_start:
{
lean_object* v___x_374_; 
v___x_374_ = lean_box(0);
return v___x_374_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__3___boxed(lean_object* v_x_375_){
_start:
{
lean_object* v_res_376_; 
v_res_376_ = l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__3(v_x_375_);
lean_dec_ref(v_x_375_);
return v_res_376_;
}
}
static lean_object* _init_l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__4(void){
_start:
{
lean_object* v___x_381_; 
v___x_381_ = l_Lean_instInhabitedEnvExtension_default___redArg();
return v___x_381_;
}
}
static lean_object* _init_l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__5(void){
_start:
{
lean_object* v___f_382_; lean_object* v___f_383_; lean_object* v___f_384_; lean_object* v___f_385_; lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; 
v___f_382_ = ((lean_object*)(l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__3));
v___f_383_ = ((lean_object*)(l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__2));
v___f_384_ = ((lean_object*)(l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__1));
v___f_385_ = ((lean_object*)(l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__0));
v___x_386_ = lean_box(0);
v___x_387_ = lean_obj_once(&l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__4, &l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__4_once, _init_l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__4);
v___x_388_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_388_, 0, v___x_387_);
lean_ctor_set(v___x_388_, 1, v___x_386_);
lean_ctor_set(v___x_388_, 2, v___f_385_);
lean_ctor_set(v___x_388_, 3, v___f_384_);
lean_ctor_set(v___x_388_, 4, v___f_383_);
lean_ctor_set(v___x_388_, 5, v___f_382_);
return v___x_388_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg(){
_start:
{
lean_object* v___x_390_; 
v___x_390_ = lean_obj_once(&l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__5, &l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__5_once, _init_l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__5);
return v___x_390_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___boxed(lean_object* v___dummy_391_){
_start:
{
lean_object* v_res_392_; 
v_res_392_ = l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg();
return v_res_392_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1(lean_object* v_00_u03b1_393_, lean_object* v_00_u03c3_394_){
_start:
{
lean_object* v___x_395_; 
v___x_395_ = lean_obj_once(&l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__5, &l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__5_once, _init_l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__5);
return v___x_395_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___redArg(){
_start:
{
lean_object* v___x_397_; 
v___x_397_ = lean_obj_once(&l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__5, &l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__5_once, _init_l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__5);
return v___x_397_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___redArg___boxed(lean_object* v___dummy_398_){
_start:
{
lean_object* v_res_399_; 
v_res_399_ = l_Lean_SimplePersistentEnvExtension_instInhabited___redArg();
return v_res_399_;
}
}
static lean_object* _init_l_Lean_SimplePersistentEnvExtension_instInhabited___closed__0(void){
_start:
{
lean_object* v___x_400_; 
v___x_400_ = l_Lean_SimplePersistentEnvExtension_instInhabited___redArg();
return v___x_400_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited(lean_object* v_00_u03b1_401_, lean_object* v_00_u03c3_402_, lean_object* v_inst_403_){
_start:
{
lean_object* v___x_404_; 
v___x_404_ = lean_obj_once(&l_Lean_SimplePersistentEnvExtension_instInhabited___closed__0, &l_Lean_SimplePersistentEnvExtension_instInhabited___closed__0_once, _init_l_Lean_SimplePersistentEnvExtension_instInhabited___closed__0);
return v___x_404_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___boxed(lean_object* v_00_u03b1_405_, lean_object* v_00_u03c3_406_, lean_object* v_inst_407_){
_start:
{
lean_object* v_res_408_; 
v_res_408_ = l_Lean_SimplePersistentEnvExtension_instInhabited(v_00_u03b1_405_, v_00_u03c3_406_, v_inst_407_);
lean_dec(v_inst_407_);
return v_res_408_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_getEntries___redArg(lean_object* v_inst_409_, lean_object* v_ext_410_, lean_object* v_env_411_, lean_object* v_asyncMode_412_){
_start:
{
lean_object* v_toEnvExtension_413_; lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; uint8_t v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v_state_421_; lean_object* v_fst_422_; 
v_toEnvExtension_413_ = lean_ctor_get(v_ext_410_, 0);
v___x_414_ = lean_box(0);
v___x_415_ = lean_thunk_pure(v_inst_409_);
v___x_416_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_416_, 0, v___x_414_);
lean_ctor_set(v___x_416_, 1, v___x_415_);
v___x_417_ = lean_box(0);
v___x_418_ = 0;
v___x_419_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_416_);
v___x_420_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_419_, v_toEnvExtension_413_, v_env_411_, v_asyncMode_412_, v___x_417_, v___x_418_);
lean_dec_ref(v___x_419_);
v_state_421_ = lean_ctor_get(v___x_420_, 1);
lean_inc(v_state_421_);
lean_dec(v___x_420_);
v_fst_422_ = lean_ctor_get(v_state_421_, 0);
lean_inc(v_fst_422_);
lean_dec(v_state_421_);
return v_fst_422_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_getEntries___redArg___boxed(lean_object* v_inst_423_, lean_object* v_ext_424_, lean_object* v_env_425_, lean_object* v_asyncMode_426_){
_start:
{
lean_object* v_res_427_; 
v_res_427_ = l_Lean_SimplePersistentEnvExtension_getEntries___redArg(v_inst_423_, v_ext_424_, v_env_425_, v_asyncMode_426_);
lean_dec(v_asyncMode_426_);
lean_dec_ref(v_env_425_);
lean_dec_ref(v_ext_424_);
return v_res_427_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_getEntries(lean_object* v_00_u03b1_428_, lean_object* v_00_u03c3_429_, lean_object* v_inst_430_, lean_object* v_ext_431_, lean_object* v_env_432_, lean_object* v_asyncMode_433_){
_start:
{
lean_object* v___x_434_; 
v___x_434_ = l_Lean_SimplePersistentEnvExtension_getEntries___redArg(v_inst_430_, v_ext_431_, v_env_432_, v_asyncMode_433_);
return v___x_434_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_getEntries___boxed(lean_object* v_00_u03b1_435_, lean_object* v_00_u03c3_436_, lean_object* v_inst_437_, lean_object* v_ext_438_, lean_object* v_env_439_, lean_object* v_asyncMode_440_){
_start:
{
lean_object* v_res_441_; 
v_res_441_ = l_Lean_SimplePersistentEnvExtension_getEntries(v_00_u03b1_435_, v_00_u03c3_436_, v_inst_437_, v_ext_438_, v_env_439_, v_asyncMode_440_);
lean_dec(v_asyncMode_440_);
lean_dec_ref(v_env_439_);
lean_dec_ref(v_ext_438_);
return v_res_441_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_getState___redArg(lean_object* v_inst_442_, lean_object* v_ext_443_, lean_object* v_env_444_, lean_object* v_asyncMode_445_, lean_object* v_asyncDecl_446_){
_start:
{
lean_object* v_toEnvExtension_447_; lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v___x_450_; uint8_t v___x_451_; lean_object* v___x_452_; lean_object* v___x_453_; lean_object* v_state_454_; lean_object* v_snd_455_; lean_object* v___x_456_; 
v_toEnvExtension_447_ = lean_ctor_get(v_ext_443_, 0);
v___x_448_ = lean_box(0);
v___x_449_ = lean_thunk_pure(v_inst_442_);
v___x_450_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_450_, 0, v___x_448_);
lean_ctor_set(v___x_450_, 1, v___x_449_);
v___x_451_ = 0;
v___x_452_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_450_);
v___x_453_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_452_, v_toEnvExtension_447_, v_env_444_, v_asyncMode_445_, v_asyncDecl_446_, v___x_451_);
lean_dec_ref(v___x_452_);
v_state_454_ = lean_ctor_get(v___x_453_, 1);
lean_inc(v_state_454_);
lean_dec(v___x_453_);
v_snd_455_ = lean_ctor_get(v_state_454_, 1);
lean_inc(v_snd_455_);
lean_dec(v_state_454_);
v___x_456_ = lean_thunk_get_own(v_snd_455_);
lean_dec(v_snd_455_);
return v___x_456_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_getState___redArg___boxed(lean_object* v_inst_457_, lean_object* v_ext_458_, lean_object* v_env_459_, lean_object* v_asyncMode_460_, lean_object* v_asyncDecl_461_){
_start:
{
lean_object* v_res_462_; 
v_res_462_ = l_Lean_SimplePersistentEnvExtension_getState___redArg(v_inst_457_, v_ext_458_, v_env_459_, v_asyncMode_460_, v_asyncDecl_461_);
lean_dec(v_asyncMode_460_);
lean_dec_ref(v_env_459_);
lean_dec_ref(v_ext_458_);
return v_res_462_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_getState(lean_object* v_00_u03b1_463_, lean_object* v_00_u03c3_464_, lean_object* v_inst_465_, lean_object* v_ext_466_, lean_object* v_env_467_, lean_object* v_asyncMode_468_, lean_object* v_asyncDecl_469_){
_start:
{
lean_object* v_toEnvExtension_470_; lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; uint8_t v___x_474_; lean_object* v___x_475_; lean_object* v___x_476_; lean_object* v_state_477_; lean_object* v_snd_478_; lean_object* v___x_479_; 
v_toEnvExtension_470_ = lean_ctor_get(v_ext_466_, 0);
v___x_471_ = lean_box(0);
v___x_472_ = lean_thunk_pure(v_inst_465_);
v___x_473_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_473_, 0, v___x_471_);
lean_ctor_set(v___x_473_, 1, v___x_472_);
v___x_474_ = 0;
v___x_475_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_473_);
v___x_476_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_475_, v_toEnvExtension_470_, v_env_467_, v_asyncMode_468_, v_asyncDecl_469_, v___x_474_);
lean_dec_ref(v___x_475_);
v_state_477_ = lean_ctor_get(v___x_476_, 1);
lean_inc(v_state_477_);
lean_dec(v___x_476_);
v_snd_478_ = lean_ctor_get(v_state_477_, 1);
lean_inc(v_snd_478_);
lean_dec(v_state_477_);
v___x_479_ = lean_thunk_get_own(v_snd_478_);
lean_dec(v_snd_478_);
return v___x_479_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_getState___boxed(lean_object* v_00_u03b1_480_, lean_object* v_00_u03c3_481_, lean_object* v_inst_482_, lean_object* v_ext_483_, lean_object* v_env_484_, lean_object* v_asyncMode_485_, lean_object* v_asyncDecl_486_){
_start:
{
lean_object* v_res_487_; 
v_res_487_ = l_Lean_SimplePersistentEnvExtension_getState(v_00_u03b1_480_, v_00_u03c3_481_, v_inst_482_, v_ext_483_, v_env_484_, v_asyncMode_485_, v_asyncDecl_486_);
lean_dec(v_asyncMode_485_);
lean_dec_ref(v_env_484_);
lean_dec_ref(v_ext_483_);
return v_res_487_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_setState___redArg___lam__0(lean_object* v_s_488_, lean_object* v_ps_489_){
_start:
{
lean_object* v_state_490_; lean_object* v_importedEntries_491_; lean_object* v___x_493_; uint8_t v_isShared_494_; uint8_t v_isSharedCheck_508_; 
v_state_490_ = lean_ctor_get(v_ps_489_, 1);
v_importedEntries_491_ = lean_ctor_get(v_ps_489_, 0);
v_isSharedCheck_508_ = !lean_is_exclusive(v_ps_489_);
if (v_isSharedCheck_508_ == 0)
{
v___x_493_ = v_ps_489_;
v_isShared_494_ = v_isSharedCheck_508_;
goto v_resetjp_492_;
}
else
{
lean_inc(v_state_490_);
lean_inc(v_importedEntries_491_);
lean_dec(v_ps_489_);
v___x_493_ = lean_box(0);
v_isShared_494_ = v_isSharedCheck_508_;
goto v_resetjp_492_;
}
v_resetjp_492_:
{
lean_object* v_fst_495_; lean_object* v___x_497_; uint8_t v_isShared_498_; uint8_t v_isSharedCheck_506_; 
v_fst_495_ = lean_ctor_get(v_state_490_, 0);
v_isSharedCheck_506_ = !lean_is_exclusive(v_state_490_);
if (v_isSharedCheck_506_ == 0)
{
lean_object* v_unused_507_; 
v_unused_507_ = lean_ctor_get(v_state_490_, 1);
lean_dec(v_unused_507_);
v___x_497_ = v_state_490_;
v_isShared_498_ = v_isSharedCheck_506_;
goto v_resetjp_496_;
}
else
{
lean_inc(v_fst_495_);
lean_dec(v_state_490_);
v___x_497_ = lean_box(0);
v_isShared_498_ = v_isSharedCheck_506_;
goto v_resetjp_496_;
}
v_resetjp_496_:
{
lean_object* v___x_499_; lean_object* v___x_501_; 
v___x_499_ = lean_thunk_pure(v_s_488_);
if (v_isShared_498_ == 0)
{
lean_ctor_set(v___x_497_, 1, v___x_499_);
v___x_501_ = v___x_497_;
goto v_reusejp_500_;
}
else
{
lean_object* v_reuseFailAlloc_505_; 
v_reuseFailAlloc_505_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_505_, 0, v_fst_495_);
lean_ctor_set(v_reuseFailAlloc_505_, 1, v___x_499_);
v___x_501_ = v_reuseFailAlloc_505_;
goto v_reusejp_500_;
}
v_reusejp_500_:
{
lean_object* v___x_503_; 
if (v_isShared_494_ == 0)
{
lean_ctor_set(v___x_493_, 1, v___x_501_);
v___x_503_ = v___x_493_;
goto v_reusejp_502_;
}
else
{
lean_object* v_reuseFailAlloc_504_; 
v_reuseFailAlloc_504_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_504_, 0, v_importedEntries_491_);
lean_ctor_set(v_reuseFailAlloc_504_, 1, v___x_501_);
v___x_503_ = v_reuseFailAlloc_504_;
goto v_reusejp_502_;
}
v_reusejp_502_:
{
return v___x_503_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_setState___redArg(lean_object* v_ext_509_, lean_object* v_env_510_, lean_object* v_s_511_){
_start:
{
lean_object* v_toEnvExtension_512_; lean_object* v_asyncMode_513_; uint8_t v_logWrites_514_; lean_object* v___f_515_; lean_object* v___x_516_; uint8_t v___x_517_; 
v_toEnvExtension_512_ = lean_ctor_get(v_ext_509_, 0);
lean_inc_ref(v_toEnvExtension_512_);
lean_dec_ref(v_ext_509_);
v_asyncMode_513_ = lean_ctor_get(v_toEnvExtension_512_, 2);
lean_inc(v_asyncMode_513_);
v_logWrites_514_ = lean_ctor_get_uint8(v_toEnvExtension_512_, sizeof(void*)*6);
v___f_515_ = lean_alloc_closure((void*)(l_Lean_SimplePersistentEnvExtension_setState___redArg___lam__0), 2, 1);
lean_closure_set(v___f_515_, 0, v_s_511_);
v___x_516_ = lean_box(0);
v___x_517_ = 1;
if (v_logWrites_514_ == 0)
{
lean_object* v___x_518_; 
v___x_518_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_512_, v_env_510_, v___f_515_, v_asyncMode_513_, v___x_516_, v___x_517_);
lean_dec(v_asyncMode_513_);
return v___x_518_;
}
else
{
lean_object* v___x_519_; lean_object* v___x_520_; 
lean_inc_ref(v_toEnvExtension_512_);
v___x_519_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_512_, v_env_510_);
lean_dec_ref(v_env_510_);
v___x_520_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_512_, v___x_519_, v___f_515_, v_asyncMode_513_, v___x_516_, v___x_517_);
lean_dec(v_asyncMode_513_);
return v___x_520_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_setState(lean_object* v_00_u03b1_521_, lean_object* v_00_u03c3_522_, lean_object* v_ext_523_, lean_object* v_env_524_, lean_object* v_s_525_){
_start:
{
lean_object* v___x_526_; 
v___x_526_ = l_Lean_SimplePersistentEnvExtension_setState___redArg(v_ext_523_, v_env_524_, v_s_525_);
return v___x_526_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_modifyState___redArg___lam__0(lean_object* v_f_527_, lean_object* v_ps_528_){
_start:
{
lean_object* v_state_529_; lean_object* v_importedEntries_530_; lean_object* v___x_532_; uint8_t v_isShared_533_; uint8_t v_isSharedCheck_549_; 
v_state_529_ = lean_ctor_get(v_ps_528_, 1);
v_importedEntries_530_ = lean_ctor_get(v_ps_528_, 0);
v_isSharedCheck_549_ = !lean_is_exclusive(v_ps_528_);
if (v_isSharedCheck_549_ == 0)
{
v___x_532_ = v_ps_528_;
v_isShared_533_ = v_isSharedCheck_549_;
goto v_resetjp_531_;
}
else
{
lean_inc(v_state_529_);
lean_inc(v_importedEntries_530_);
lean_dec(v_ps_528_);
v___x_532_ = lean_box(0);
v_isShared_533_ = v_isSharedCheck_549_;
goto v_resetjp_531_;
}
v_resetjp_531_:
{
lean_object* v_fst_534_; lean_object* v_snd_535_; lean_object* v___x_537_; uint8_t v_isShared_538_; uint8_t v_isSharedCheck_548_; 
v_fst_534_ = lean_ctor_get(v_state_529_, 0);
v_snd_535_ = lean_ctor_get(v_state_529_, 1);
v_isSharedCheck_548_ = !lean_is_exclusive(v_state_529_);
if (v_isSharedCheck_548_ == 0)
{
v___x_537_ = v_state_529_;
v_isShared_538_ = v_isSharedCheck_548_;
goto v_resetjp_536_;
}
else
{
lean_inc(v_snd_535_);
lean_inc(v_fst_534_);
lean_dec(v_state_529_);
v___x_537_ = lean_box(0);
v_isShared_538_ = v_isSharedCheck_548_;
goto v_resetjp_536_;
}
v_resetjp_536_:
{
lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_543_; 
v___x_539_ = lean_thunk_get_own(v_snd_535_);
lean_dec(v_snd_535_);
v___x_540_ = lean_apply_1(v_f_527_, v___x_539_);
v___x_541_ = lean_thunk_pure(v___x_540_);
if (v_isShared_538_ == 0)
{
lean_ctor_set(v___x_537_, 1, v___x_541_);
v___x_543_ = v___x_537_;
goto v_reusejp_542_;
}
else
{
lean_object* v_reuseFailAlloc_547_; 
v_reuseFailAlloc_547_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_547_, 0, v_fst_534_);
lean_ctor_set(v_reuseFailAlloc_547_, 1, v___x_541_);
v___x_543_ = v_reuseFailAlloc_547_;
goto v_reusejp_542_;
}
v_reusejp_542_:
{
lean_object* v___x_545_; 
if (v_isShared_533_ == 0)
{
lean_ctor_set(v___x_532_, 1, v___x_543_);
v___x_545_ = v___x_532_;
goto v_reusejp_544_;
}
else
{
lean_object* v_reuseFailAlloc_546_; 
v_reuseFailAlloc_546_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_546_, 0, v_importedEntries_530_);
lean_ctor_set(v_reuseFailAlloc_546_, 1, v___x_543_);
v___x_545_ = v_reuseFailAlloc_546_;
goto v_reusejp_544_;
}
v_reusejp_544_:
{
return v___x_545_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_modifyState___redArg(lean_object* v_ext_550_, lean_object* v_env_551_, lean_object* v_f_552_){
_start:
{
lean_object* v_toEnvExtension_553_; lean_object* v_asyncMode_554_; uint8_t v_logWrites_555_; lean_object* v___f_556_; lean_object* v___x_557_; uint8_t v___x_558_; 
v_toEnvExtension_553_ = lean_ctor_get(v_ext_550_, 0);
lean_inc_ref(v_toEnvExtension_553_);
lean_dec_ref(v_ext_550_);
v_asyncMode_554_ = lean_ctor_get(v_toEnvExtension_553_, 2);
lean_inc(v_asyncMode_554_);
v_logWrites_555_ = lean_ctor_get_uint8(v_toEnvExtension_553_, sizeof(void*)*6);
v___f_556_ = lean_alloc_closure((void*)(l_Lean_SimplePersistentEnvExtension_modifyState___redArg___lam__0), 2, 1);
lean_closure_set(v___f_556_, 0, v_f_552_);
v___x_557_ = lean_box(0);
v___x_558_ = 1;
if (v_logWrites_555_ == 0)
{
lean_object* v___x_559_; 
v___x_559_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_553_, v_env_551_, v___f_556_, v_asyncMode_554_, v___x_557_, v___x_558_);
lean_dec(v_asyncMode_554_);
return v___x_559_;
}
else
{
lean_object* v___x_560_; lean_object* v___x_561_; 
lean_inc_ref(v_toEnvExtension_553_);
v___x_560_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_553_, v_env_551_);
lean_dec_ref(v_env_551_);
v___x_561_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_553_, v___x_560_, v___f_556_, v_asyncMode_554_, v___x_557_, v___x_558_);
lean_dec(v_asyncMode_554_);
return v___x_561_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_modifyState(lean_object* v_00_u03b1_562_, lean_object* v_00_u03c3_563_, lean_object* v_ext_564_, lean_object* v_env_565_, lean_object* v_f_566_){
_start:
{
lean_object* v___x_567_; 
v___x_567_ = l_Lean_SimplePersistentEnvExtension_modifyState___redArg(v_ext_564_, v_env_565_, v_f_566_);
return v___x_567_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByName_x3f_goUSize___redArg(lean_object* v_entries_568_, lean_object* v_declName_569_, size_t v_lo_570_, size_t v_hi_571_){
_start:
{
size_t v___x_572_; size_t v___x_573_; size_t v_m_574_; lean_object* v_e_575_; lean_object* v_fst_576_; uint8_t v___x_577_; 
v___x_572_ = lean_usize_add(v_lo_570_, v_hi_571_);
v___x_573_ = ((size_t)1ULL);
v_m_574_ = lean_usize_shift_right(v___x_572_, v___x_573_);
v_e_575_ = lean_array_uget_borrowed(v_entries_568_, v_m_574_);
v_fst_576_ = lean_ctor_get(v_e_575_, 0);
v___x_577_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_fst_576_, v_declName_569_);
switch(v___x_577_)
{
case 0:
{
size_t v___x_578_; uint8_t v___x_579_; 
v___x_578_ = lean_usize_add(v_m_574_, v___x_573_);
v___x_579_ = lean_usize_dec_le(v___x_578_, v_hi_571_);
if (v___x_579_ == 0)
{
lean_object* v___x_580_; 
v___x_580_ = lean_box(0);
return v___x_580_;
}
else
{
v_lo_570_ = v___x_578_;
goto _start;
}
}
case 1:
{
lean_object* v___x_582_; 
lean_inc(v_e_575_);
v___x_582_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_582_, 0, v_e_575_);
return v___x_582_;
}
default: 
{
uint8_t v___x_583_; 
v___x_583_ = lean_usize_dec_lt(v_lo_570_, v_m_574_);
if (v___x_583_ == 0)
{
lean_object* v___x_584_; 
v___x_584_ = lean_box(0);
return v___x_584_;
}
else
{
size_t v___x_585_; 
v___x_585_ = lean_usize_sub(v_m_574_, v___x_573_);
v_hi_571_ = v___x_585_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByName_x3f_goUSize___redArg___boxed(lean_object* v_entries_587_, lean_object* v_declName_588_, lean_object* v_lo_589_, lean_object* v_hi_590_){
_start:
{
size_t v_lo_boxed_591_; size_t v_hi_boxed_592_; lean_object* v_res_593_; 
v_lo_boxed_591_ = lean_unbox_usize(v_lo_589_);
lean_dec(v_lo_589_);
v_hi_boxed_592_ = lean_unbox_usize(v_hi_590_);
lean_dec(v_hi_590_);
v_res_593_ = l___private_Lean_EnvExtension_0__Lean_findSortedByName_x3f_goUSize___redArg(v_entries_587_, v_declName_588_, v_lo_boxed_591_, v_hi_boxed_592_);
lean_dec(v_declName_588_);
lean_dec_ref(v_entries_587_);
return v_res_593_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByName_x3f_goUSize(lean_object* v_00_u03b1_594_, lean_object* v_entries_595_, lean_object* v_declName_596_, lean_object* v_hsize_597_, size_t v_lo_598_, size_t v_hi_599_, lean_object* v_hlo_600_, lean_object* v_hhi_601_){
_start:
{
lean_object* v___x_602_; 
v___x_602_ = l___private_Lean_EnvExtension_0__Lean_findSortedByName_x3f_goUSize___redArg(v_entries_595_, v_declName_596_, v_lo_598_, v_hi_599_);
return v___x_602_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByName_x3f_goUSize___boxed(lean_object* v_00_u03b1_603_, lean_object* v_entries_604_, lean_object* v_declName_605_, lean_object* v_hsize_606_, lean_object* v_lo_607_, lean_object* v_hi_608_, lean_object* v_hlo_609_, lean_object* v_hhi_610_){
_start:
{
size_t v_lo_boxed_611_; size_t v_hi_boxed_612_; lean_object* v_res_613_; 
v_lo_boxed_611_ = lean_unbox_usize(v_lo_607_);
lean_dec(v_lo_607_);
v_hi_boxed_612_ = lean_unbox_usize(v_hi_608_);
lean_dec(v_hi_608_);
v_res_613_ = l___private_Lean_EnvExtension_0__Lean_findSortedByName_x3f_goUSize(v_00_u03b1_603_, v_entries_604_, v_declName_605_, v_hsize_606_, v_lo_boxed_611_, v_hi_boxed_612_, v_hlo_609_, v_hhi_610_);
lean_dec(v_declName_605_);
lean_dec_ref(v_entries_604_);
return v_res_613_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByName_x3f_go___redArg(lean_object* v_entries_614_, lean_object* v_declName_615_, lean_object* v_lo_616_, lean_object* v_hi_617_){
_start:
{
lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v_m_620_; lean_object* v_e_621_; lean_object* v_fst_622_; uint8_t v___x_623_; 
v___x_618_ = lean_nat_add(v_lo_616_, v_hi_617_);
v___x_619_ = lean_unsigned_to_nat(1u);
v_m_620_ = lean_nat_shiftr(v___x_618_, v___x_619_);
lean_dec(v___x_618_);
v_e_621_ = lean_array_fget_borrowed(v_entries_614_, v_m_620_);
v_fst_622_ = lean_ctor_get(v_e_621_, 0);
v___x_623_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_fst_622_, v_declName_615_);
switch(v___x_623_)
{
case 0:
{
lean_object* v___x_624_; uint8_t v___x_625_; 
lean_dec(v_lo_616_);
v___x_624_ = lean_nat_add(v_m_620_, v___x_619_);
lean_dec(v_m_620_);
v___x_625_ = lean_nat_dec_le(v___x_624_, v_hi_617_);
if (v___x_625_ == 0)
{
lean_object* v___x_626_; 
lean_dec(v___x_624_);
lean_dec(v_hi_617_);
v___x_626_ = lean_box(0);
return v___x_626_;
}
else
{
v_lo_616_ = v___x_624_;
goto _start;
}
}
case 1:
{
lean_object* v___x_628_; 
lean_dec(v_m_620_);
lean_dec(v_hi_617_);
lean_dec(v_lo_616_);
lean_inc(v_e_621_);
v___x_628_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_628_, 0, v_e_621_);
return v___x_628_;
}
default: 
{
lean_object* v___x_629_; uint8_t v___x_630_; 
lean_dec(v_hi_617_);
v___x_629_ = lean_unsigned_to_nat(0u);
v___x_630_ = lean_nat_dec_eq(v_m_620_, v___x_629_);
if (v___x_630_ == 0)
{
lean_object* v___x_631_; uint8_t v___x_632_; 
v___x_631_ = lean_nat_sub(v_m_620_, v___x_619_);
lean_dec(v_m_620_);
v___x_632_ = lean_nat_dec_lt(v___x_631_, v_lo_616_);
if (v___x_632_ == 0)
{
v_hi_617_ = v___x_631_;
goto _start;
}
else
{
lean_object* v___x_634_; 
lean_dec(v___x_631_);
lean_dec(v_lo_616_);
v___x_634_ = lean_box(0);
return v___x_634_;
}
}
else
{
lean_object* v___x_635_; 
lean_dec(v_m_620_);
lean_dec(v_lo_616_);
v___x_635_ = lean_box(0);
return v___x_635_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByName_x3f_go___redArg___boxed(lean_object* v_entries_636_, lean_object* v_declName_637_, lean_object* v_lo_638_, lean_object* v_hi_639_){
_start:
{
lean_object* v_res_640_; 
v_res_640_ = l___private_Lean_EnvExtension_0__Lean_findSortedByName_x3f_go___redArg(v_entries_636_, v_declName_637_, v_lo_638_, v_hi_639_);
lean_dec(v_declName_637_);
lean_dec_ref(v_entries_636_);
return v_res_640_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByName_x3f_go(lean_object* v_00_u03b1_641_, lean_object* v_entries_642_, lean_object* v_declName_643_, lean_object* v_lo_644_, lean_object* v_hi_645_, lean_object* v_hlo_646_, lean_object* v_hhi_647_){
_start:
{
lean_object* v___x_648_; 
v___x_648_ = l___private_Lean_EnvExtension_0__Lean_findSortedByName_x3f_go___redArg(v_entries_642_, v_declName_643_, v_lo_644_, v_hi_645_);
return v___x_648_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByName_x3f_go___boxed(lean_object* v_00_u03b1_649_, lean_object* v_entries_650_, lean_object* v_declName_651_, lean_object* v_lo_652_, lean_object* v_hi_653_, lean_object* v_hlo_654_, lean_object* v_hhi_655_){
_start:
{
lean_object* v_res_656_; 
v_res_656_ = l___private_Lean_EnvExtension_0__Lean_findSortedByName_x3f_go(v_00_u03b1_649_, v_entries_650_, v_declName_651_, v_lo_652_, v_hi_653_, v_hlo_654_, v_hhi_655_);
lean_dec(v_declName_651_);
lean_dec_ref(v_entries_650_);
return v_res_656_;
}
}
LEAN_EXPORT lean_object* l_Lean_findSortedByName_x3f___redArg(lean_object* v_entries_657_, lean_object* v_declName_658_){
_start:
{
lean_object* v___x_659_; lean_object* v___x_660_; uint8_t v___x_661_; 
v___x_659_ = lean_unsigned_to_nat(0u);
v___x_660_ = lean_array_get_size(v_entries_657_);
v___x_661_ = lean_nat_dec_lt(v___x_659_, v___x_660_);
if (v___x_661_ == 0)
{
lean_object* v___x_662_; 
v___x_662_ = lean_box(0);
return v___x_662_;
}
else
{
lean_object* v___x_663_; uint8_t v___x_664_; 
v___x_663_ = lean_unsigned_to_nat(2147483647u);
v___x_664_ = lean_nat_dec_lt(v___x_660_, v___x_663_);
if (v___x_664_ == 0)
{
lean_object* v___x_665_; lean_object* v___x_666_; lean_object* v___x_667_; 
v___x_665_ = lean_unsigned_to_nat(1u);
v___x_666_ = lean_nat_sub(v___x_660_, v___x_665_);
v___x_667_ = l___private_Lean_EnvExtension_0__Lean_findSortedByName_x3f_go___redArg(v_entries_657_, v_declName_658_, v___x_659_, v___x_666_);
return v___x_667_;
}
else
{
size_t v___x_668_; lean_object* v___x_669_; lean_object* v___x_670_; size_t v___x_671_; lean_object* v___x_672_; 
v___x_668_ = ((size_t)0ULL);
v___x_669_ = lean_unsigned_to_nat(1u);
v___x_670_ = lean_nat_sub(v___x_660_, v___x_669_);
v___x_671_ = lean_usize_of_nat(v___x_670_);
lean_dec(v___x_670_);
v___x_672_ = l___private_Lean_EnvExtension_0__Lean_findSortedByName_x3f_goUSize___redArg(v_entries_657_, v_declName_658_, v___x_668_, v___x_671_);
return v___x_672_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_findSortedByName_x3f___redArg___boxed(lean_object* v_entries_673_, lean_object* v_declName_674_){
_start:
{
lean_object* v_res_675_; 
v_res_675_ = l_Lean_findSortedByName_x3f___redArg(v_entries_673_, v_declName_674_);
lean_dec(v_declName_674_);
lean_dec_ref(v_entries_673_);
return v_res_675_;
}
}
LEAN_EXPORT lean_object* l_Lean_findSortedByName_x3f(lean_object* v_00_u03b1_676_, lean_object* v_entries_677_, lean_object* v_declName_678_){
_start:
{
lean_object* v___x_679_; 
v___x_679_ = l_Lean_findSortedByName_x3f___redArg(v_entries_677_, v_declName_678_);
return v___x_679_;
}
}
LEAN_EXPORT lean_object* l_Lean_findSortedByName_x3f___boxed(lean_object* v_00_u03b1_680_, lean_object* v_entries_681_, lean_object* v_declName_682_){
_start:
{
lean_object* v_res_683_; 
v_res_683_ = l_Lean_findSortedByName_x3f(v_00_u03b1_680_, v_entries_681_, v_declName_682_);
lean_dec(v_declName_682_);
lean_dec_ref(v_entries_681_);
return v_res_683_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findByName_x3f_go___redArg(lean_object* v_entries_684_, lean_object* v_declName_685_, lean_object* v_i_686_){
_start:
{
lean_object* v___x_687_; uint8_t v___x_688_; 
v___x_687_ = lean_array_get_size(v_entries_684_);
v___x_688_ = lean_nat_dec_lt(v_i_686_, v___x_687_);
if (v___x_688_ == 0)
{
lean_object* v___x_689_; 
lean_dec(v_i_686_);
v___x_689_ = lean_box(0);
return v___x_689_;
}
else
{
lean_object* v_e_690_; lean_object* v_fst_691_; uint8_t v___x_692_; 
v_e_690_ = lean_array_fget_borrowed(v_entries_684_, v_i_686_);
v_fst_691_ = lean_ctor_get(v_e_690_, 0);
v___x_692_ = lean_name_eq(v_fst_691_, v_declName_685_);
if (v___x_692_ == 0)
{
lean_object* v___x_693_; lean_object* v___x_694_; 
v___x_693_ = lean_unsigned_to_nat(1u);
v___x_694_ = lean_nat_add(v_i_686_, v___x_693_);
lean_dec(v_i_686_);
v_i_686_ = v___x_694_;
goto _start;
}
else
{
lean_object* v___x_696_; 
lean_dec(v_i_686_);
lean_inc(v_e_690_);
v___x_696_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_696_, 0, v_e_690_);
return v___x_696_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findByName_x3f_go___redArg___boxed(lean_object* v_entries_697_, lean_object* v_declName_698_, lean_object* v_i_699_){
_start:
{
lean_object* v_res_700_; 
v_res_700_ = l___private_Lean_EnvExtension_0__Lean_findByName_x3f_go___redArg(v_entries_697_, v_declName_698_, v_i_699_);
lean_dec(v_declName_698_);
lean_dec_ref(v_entries_697_);
return v_res_700_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findByName_x3f_go(lean_object* v_00_u03b1_701_, lean_object* v_entries_702_, lean_object* v_declName_703_, lean_object* v_i_704_){
_start:
{
lean_object* v___x_705_; 
v___x_705_ = l___private_Lean_EnvExtension_0__Lean_findByName_x3f_go___redArg(v_entries_702_, v_declName_703_, v_i_704_);
return v___x_705_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findByName_x3f_go___boxed(lean_object* v_00_u03b1_706_, lean_object* v_entries_707_, lean_object* v_declName_708_, lean_object* v_i_709_){
_start:
{
lean_object* v_res_710_; 
v_res_710_ = l___private_Lean_EnvExtension_0__Lean_findByName_x3f_go(v_00_u03b1_706_, v_entries_707_, v_declName_708_, v_i_709_);
lean_dec(v_declName_708_);
lean_dec_ref(v_entries_707_);
return v_res_710_;
}
}
LEAN_EXPORT lean_object* l_Lean_findByName_x3f___redArg(lean_object* v_entries_711_, lean_object* v_declName_712_){
_start:
{
lean_object* v___x_713_; lean_object* v___x_714_; 
v___x_713_ = lean_unsigned_to_nat(0u);
v___x_714_ = l___private_Lean_EnvExtension_0__Lean_findByName_x3f_go___redArg(v_entries_711_, v_declName_712_, v___x_713_);
return v___x_714_;
}
}
LEAN_EXPORT lean_object* l_Lean_findByName_x3f___redArg___boxed(lean_object* v_entries_715_, lean_object* v_declName_716_){
_start:
{
lean_object* v_res_717_; 
v_res_717_ = l_Lean_findByName_x3f___redArg(v_entries_715_, v_declName_716_);
lean_dec(v_declName_716_);
lean_dec_ref(v_entries_715_);
return v_res_717_;
}
}
LEAN_EXPORT lean_object* l_Lean_findByName_x3f(lean_object* v_00_u03b1_718_, lean_object* v_entries_719_, lean_object* v_declName_720_){
_start:
{
lean_object* v___x_721_; 
v___x_721_ = l_Lean_findByName_x3f___redArg(v_entries_719_, v_declName_720_);
return v___x_721_;
}
}
LEAN_EXPORT lean_object* l_Lean_findByName_x3f___boxed(lean_object* v_00_u03b1_722_, lean_object* v_entries_723_, lean_object* v_declName_724_){
_start:
{
lean_object* v_res_725_; 
v_res_725_ = l_Lean_findByName_x3f(v_00_u03b1_722_, v_entries_723_, v_declName_724_);
lean_dec(v_declName_724_);
lean_dec_ref(v_entries_723_);
return v_res_725_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_EnvExtension_0__Lean_containsSortedName_goUSize___redArg(lean_object* v_names_726_, lean_object* v_declName_727_, size_t v_lo_728_, size_t v_hi_729_){
_start:
{
size_t v___x_730_; size_t v___x_731_; size_t v_m_732_; lean_object* v___x_733_; uint8_t v___x_734_; 
v___x_730_ = lean_usize_add(v_lo_728_, v_hi_729_);
v___x_731_ = ((size_t)1ULL);
v_m_732_ = lean_usize_shift_right(v___x_730_, v___x_731_);
v___x_733_ = lean_array_uget_borrowed(v_names_726_, v_m_732_);
v___x_734_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v___x_733_, v_declName_727_);
switch(v___x_734_)
{
case 0:
{
size_t v___x_735_; uint8_t v___x_736_; 
v___x_735_ = lean_usize_add(v_m_732_, v___x_731_);
v___x_736_ = lean_usize_dec_le(v___x_735_, v_hi_729_);
if (v___x_736_ == 0)
{
return v___x_736_;
}
else
{
v_lo_728_ = v___x_735_;
goto _start;
}
}
case 1:
{
uint8_t v___x_738_; 
v___x_738_ = 1;
return v___x_738_;
}
default: 
{
uint8_t v___x_739_; 
v___x_739_ = lean_usize_dec_lt(v_lo_728_, v_m_732_);
if (v___x_739_ == 0)
{
return v___x_739_;
}
else
{
size_t v___x_740_; 
v___x_740_ = lean_usize_sub(v_m_732_, v___x_731_);
v_hi_729_ = v___x_740_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_containsSortedName_goUSize___redArg___boxed(lean_object* v_names_742_, lean_object* v_declName_743_, lean_object* v_lo_744_, lean_object* v_hi_745_){
_start:
{
size_t v_lo_boxed_746_; size_t v_hi_boxed_747_; uint8_t v_res_748_; lean_object* v_r_749_; 
v_lo_boxed_746_ = lean_unbox_usize(v_lo_744_);
lean_dec(v_lo_744_);
v_hi_boxed_747_ = lean_unbox_usize(v_hi_745_);
lean_dec(v_hi_745_);
v_res_748_ = l___private_Lean_EnvExtension_0__Lean_containsSortedName_goUSize___redArg(v_names_742_, v_declName_743_, v_lo_boxed_746_, v_hi_boxed_747_);
lean_dec(v_declName_743_);
lean_dec_ref(v_names_742_);
v_r_749_ = lean_box(v_res_748_);
return v_r_749_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_EnvExtension_0__Lean_containsSortedName_goUSize(lean_object* v_names_750_, lean_object* v_declName_751_, lean_object* v_hsize_752_, size_t v_lo_753_, size_t v_hi_754_, lean_object* v_hlo_755_, lean_object* v_hhi_756_){
_start:
{
uint8_t v___x_757_; 
v___x_757_ = l___private_Lean_EnvExtension_0__Lean_containsSortedName_goUSize___redArg(v_names_750_, v_declName_751_, v_lo_753_, v_hi_754_);
return v___x_757_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_containsSortedName_goUSize___boxed(lean_object* v_names_758_, lean_object* v_declName_759_, lean_object* v_hsize_760_, lean_object* v_lo_761_, lean_object* v_hi_762_, lean_object* v_hlo_763_, lean_object* v_hhi_764_){
_start:
{
size_t v_lo_boxed_765_; size_t v_hi_boxed_766_; uint8_t v_res_767_; lean_object* v_r_768_; 
v_lo_boxed_765_ = lean_unbox_usize(v_lo_761_);
lean_dec(v_lo_761_);
v_hi_boxed_766_ = lean_unbox_usize(v_hi_762_);
lean_dec(v_hi_762_);
v_res_767_ = l___private_Lean_EnvExtension_0__Lean_containsSortedName_goUSize(v_names_758_, v_declName_759_, v_hsize_760_, v_lo_boxed_765_, v_hi_boxed_766_, v_hlo_763_, v_hhi_764_);
lean_dec(v_declName_759_);
lean_dec_ref(v_names_758_);
v_r_768_ = lean_box(v_res_767_);
return v_r_768_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_EnvExtension_0__Lean_containsSortedName_go___redArg(lean_object* v_names_769_, lean_object* v_declName_770_, lean_object* v_lo_771_, lean_object* v_hi_772_){
_start:
{
lean_object* v___x_773_; lean_object* v___x_774_; lean_object* v_m_775_; lean_object* v___x_776_; uint8_t v___x_777_; 
v___x_773_ = lean_nat_add(v_lo_771_, v_hi_772_);
v___x_774_ = lean_unsigned_to_nat(1u);
v_m_775_ = lean_nat_shiftr(v___x_773_, v___x_774_);
lean_dec(v___x_773_);
v___x_776_ = lean_array_fget_borrowed(v_names_769_, v_m_775_);
v___x_777_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v___x_776_, v_declName_770_);
switch(v___x_777_)
{
case 0:
{
lean_object* v___x_778_; uint8_t v___x_779_; 
lean_dec(v_lo_771_);
v___x_778_ = lean_nat_add(v_m_775_, v___x_774_);
lean_dec(v_m_775_);
v___x_779_ = lean_nat_dec_le(v___x_778_, v_hi_772_);
if (v___x_779_ == 0)
{
lean_dec(v___x_778_);
lean_dec(v_hi_772_);
return v___x_779_;
}
else
{
v_lo_771_ = v___x_778_;
goto _start;
}
}
case 1:
{
uint8_t v___x_781_; 
lean_dec(v_m_775_);
lean_dec(v_hi_772_);
lean_dec(v_lo_771_);
v___x_781_ = 1;
return v___x_781_;
}
default: 
{
lean_object* v___x_782_; uint8_t v___x_783_; 
lean_dec(v_hi_772_);
v___x_782_ = lean_unsigned_to_nat(0u);
v___x_783_ = lean_nat_dec_eq(v_m_775_, v___x_782_);
if (v___x_783_ == 0)
{
lean_object* v___x_784_; uint8_t v___x_785_; 
v___x_784_ = lean_nat_sub(v_m_775_, v___x_774_);
lean_dec(v_m_775_);
v___x_785_ = lean_nat_dec_lt(v___x_784_, v_lo_771_);
if (v___x_785_ == 0)
{
v_hi_772_ = v___x_784_;
goto _start;
}
else
{
lean_dec(v___x_784_);
lean_dec(v_lo_771_);
return v___x_783_;
}
}
else
{
uint8_t v___x_787_; 
lean_dec(v_m_775_);
lean_dec(v_lo_771_);
v___x_787_ = 0;
return v___x_787_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_containsSortedName_go___redArg___boxed(lean_object* v_names_788_, lean_object* v_declName_789_, lean_object* v_lo_790_, lean_object* v_hi_791_){
_start:
{
uint8_t v_res_792_; lean_object* v_r_793_; 
v_res_792_ = l___private_Lean_EnvExtension_0__Lean_containsSortedName_go___redArg(v_names_788_, v_declName_789_, v_lo_790_, v_hi_791_);
lean_dec(v_declName_789_);
lean_dec_ref(v_names_788_);
v_r_793_ = lean_box(v_res_792_);
return v_r_793_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_EnvExtension_0__Lean_containsSortedName_go(lean_object* v_names_794_, lean_object* v_declName_795_, lean_object* v_lo_796_, lean_object* v_hi_797_, lean_object* v_hlo_798_, lean_object* v_hhi_799_){
_start:
{
uint8_t v___x_800_; 
v___x_800_ = l___private_Lean_EnvExtension_0__Lean_containsSortedName_go___redArg(v_names_794_, v_declName_795_, v_lo_796_, v_hi_797_);
return v___x_800_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_containsSortedName_go___boxed(lean_object* v_names_801_, lean_object* v_declName_802_, lean_object* v_lo_803_, lean_object* v_hi_804_, lean_object* v_hlo_805_, lean_object* v_hhi_806_){
_start:
{
uint8_t v_res_807_; lean_object* v_r_808_; 
v_res_807_ = l___private_Lean_EnvExtension_0__Lean_containsSortedName_go(v_names_801_, v_declName_802_, v_lo_803_, v_hi_804_, v_hlo_805_, v_hhi_806_);
lean_dec(v_declName_802_);
lean_dec_ref(v_names_801_);
v_r_808_ = lean_box(v_res_807_);
return v_r_808_;
}
}
LEAN_EXPORT uint8_t l_Lean_containsSortedName(lean_object* v_names_809_, lean_object* v_declName_810_){
_start:
{
lean_object* v___x_811_; lean_object* v___x_812_; uint8_t v___x_813_; 
v___x_811_ = lean_unsigned_to_nat(0u);
v___x_812_ = lean_array_get_size(v_names_809_);
v___x_813_ = lean_nat_dec_lt(v___x_811_, v___x_812_);
if (v___x_813_ == 0)
{
return v___x_813_;
}
else
{
lean_object* v___x_814_; uint8_t v___x_815_; 
v___x_814_ = lean_unsigned_to_nat(2147483647u);
v___x_815_ = lean_nat_dec_lt(v___x_812_, v___x_814_);
if (v___x_815_ == 0)
{
lean_object* v___x_816_; lean_object* v___x_817_; uint8_t v___x_818_; 
v___x_816_ = lean_unsigned_to_nat(1u);
v___x_817_ = lean_nat_sub(v___x_812_, v___x_816_);
v___x_818_ = l___private_Lean_EnvExtension_0__Lean_containsSortedName_go___redArg(v_names_809_, v_declName_810_, v___x_811_, v___x_817_);
return v___x_818_;
}
else
{
size_t v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; size_t v___x_822_; uint8_t v___x_823_; 
v___x_819_ = ((size_t)0ULL);
v___x_820_ = lean_unsigned_to_nat(1u);
v___x_821_ = lean_nat_sub(v___x_812_, v___x_820_);
v___x_822_ = lean_usize_of_nat(v___x_821_);
lean_dec(v___x_821_);
v___x_823_ = l___private_Lean_EnvExtension_0__Lean_containsSortedName_goUSize___redArg(v_names_809_, v_declName_810_, v___x_819_, v___x_822_);
return v___x_823_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_containsSortedName___boxed(lean_object* v_names_824_, lean_object* v_declName_825_){
_start:
{
uint8_t v_res_826_; lean_object* v_r_827_; 
v_res_826_ = l_Lean_containsSortedName(v_names_824_, v_declName_825_);
lean_dec(v_declName_825_);
lean_dec_ref(v_names_824_);
v_r_827_ = lean_box(v_res_826_);
return v_r_827_;
}
}
static lean_object* _init_l_Lean_mkTagDeclarationExtension___auto__1(void){
_start:
{
lean_object* v___x_828_; 
v___x_828_ = lean_obj_once(&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__28, &l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__28_once, _init_l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__28);
return v___x_828_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkTagDeclarationExtension___lam__0(lean_object* v_x_829_){
_start:
{
lean_object* v___x_830_; 
v___x_830_ = l_Lean_NameSet_empty;
return v___x_830_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkTagDeclarationExtension___lam__0___boxed(lean_object* v_x_831_){
_start:
{
lean_object* v_res_832_; 
v_res_832_ = l_Lean_mkTagDeclarationExtension___lam__0(v_x_831_);
lean_dec_ref(v_x_831_);
return v_res_832_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_mkTagDeclarationExtension_spec__0_spec__0___redArg(lean_object* v_hi_833_, lean_object* v_pivot_834_, lean_object* v_as_835_, lean_object* v_i_836_, lean_object* v_k_837_){
_start:
{
uint8_t v___x_838_; 
v___x_838_ = lean_nat_dec_lt(v_k_837_, v_hi_833_);
if (v___x_838_ == 0)
{
lean_object* v___x_839_; lean_object* v___x_840_; 
lean_dec(v_k_837_);
v___x_839_ = lean_array_fswap(v_as_835_, v_i_836_, v_hi_833_);
v___x_840_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_840_, 0, v_i_836_);
lean_ctor_set(v___x_840_, 1, v___x_839_);
return v___x_840_;
}
else
{
lean_object* v___x_841_; uint8_t v___x_842_; 
v___x_841_ = lean_array_fget_borrowed(v_as_835_, v_k_837_);
v___x_842_ = l_Lean_Name_quickLt(v___x_841_, v_pivot_834_);
if (v___x_842_ == 0)
{
lean_object* v___x_843_; lean_object* v___x_844_; 
v___x_843_ = lean_unsigned_to_nat(1u);
v___x_844_ = lean_nat_add(v_k_837_, v___x_843_);
lean_dec(v_k_837_);
v_k_837_ = v___x_844_;
goto _start;
}
else
{
lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___x_849_; 
v___x_846_ = lean_array_fswap(v_as_835_, v_i_836_, v_k_837_);
v___x_847_ = lean_unsigned_to_nat(1u);
v___x_848_ = lean_nat_add(v_i_836_, v___x_847_);
lean_dec(v_i_836_);
v___x_849_ = lean_nat_add(v_k_837_, v___x_847_);
lean_dec(v_k_837_);
v_as_835_ = v___x_846_;
v_i_836_ = v___x_848_;
v_k_837_ = v___x_849_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_mkTagDeclarationExtension_spec__0_spec__0___redArg___boxed(lean_object* v_hi_851_, lean_object* v_pivot_852_, lean_object* v_as_853_, lean_object* v_i_854_, lean_object* v_k_855_){
_start:
{
lean_object* v_res_856_; 
v_res_856_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_mkTagDeclarationExtension_spec__0_spec__0___redArg(v_hi_851_, v_pivot_852_, v_as_853_, v_i_854_, v_k_855_);
lean_dec(v_pivot_852_);
lean_dec(v_hi_851_);
return v_res_856_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_mkTagDeclarationExtension_spec__0___redArg(lean_object* v_n_857_, lean_object* v_as_858_, lean_object* v_lo_859_, lean_object* v_hi_860_){
_start:
{
lean_object* v___y_862_; uint8_t v___x_872_; 
v___x_872_ = lean_nat_dec_lt(v_lo_859_, v_hi_860_);
if (v___x_872_ == 0)
{
lean_dec(v_lo_859_);
return v_as_858_;
}
else
{
lean_object* v___x_873_; lean_object* v___x_874_; lean_object* v_mid_875_; lean_object* v___y_877_; lean_object* v___y_883_; lean_object* v___x_888_; lean_object* v___x_889_; uint8_t v___x_890_; 
v___x_873_ = lean_nat_add(v_lo_859_, v_hi_860_);
v___x_874_ = lean_unsigned_to_nat(1u);
v_mid_875_ = lean_nat_shiftr(v___x_873_, v___x_874_);
lean_dec(v___x_873_);
v___x_888_ = lean_array_fget_borrowed(v_as_858_, v_mid_875_);
v___x_889_ = lean_array_fget_borrowed(v_as_858_, v_lo_859_);
v___x_890_ = l_Lean_Name_quickLt(v___x_888_, v___x_889_);
if (v___x_890_ == 0)
{
v___y_883_ = v_as_858_;
goto v___jp_882_;
}
else
{
lean_object* v___x_891_; 
v___x_891_ = lean_array_fswap(v_as_858_, v_lo_859_, v_mid_875_);
v___y_883_ = v___x_891_;
goto v___jp_882_;
}
v___jp_876_:
{
lean_object* v___x_878_; lean_object* v___x_879_; uint8_t v___x_880_; 
v___x_878_ = lean_array_fget_borrowed(v___y_877_, v_mid_875_);
v___x_879_ = lean_array_fget_borrowed(v___y_877_, v_hi_860_);
v___x_880_ = l_Lean_Name_quickLt(v___x_878_, v___x_879_);
if (v___x_880_ == 0)
{
lean_dec(v_mid_875_);
v___y_862_ = v___y_877_;
goto v___jp_861_;
}
else
{
lean_object* v___x_881_; 
v___x_881_ = lean_array_fswap(v___y_877_, v_mid_875_, v_hi_860_);
lean_dec(v_mid_875_);
v___y_862_ = v___x_881_;
goto v___jp_861_;
}
}
v___jp_882_:
{
lean_object* v___x_884_; lean_object* v___x_885_; uint8_t v___x_886_; 
v___x_884_ = lean_array_fget_borrowed(v___y_883_, v_hi_860_);
v___x_885_ = lean_array_fget_borrowed(v___y_883_, v_lo_859_);
v___x_886_ = l_Lean_Name_quickLt(v___x_884_, v___x_885_);
if (v___x_886_ == 0)
{
v___y_877_ = v___y_883_;
goto v___jp_876_;
}
else
{
lean_object* v___x_887_; 
v___x_887_ = lean_array_fswap(v___y_883_, v_lo_859_, v_hi_860_);
v___y_877_ = v___x_887_;
goto v___jp_876_;
}
}
}
v___jp_861_:
{
lean_object* v_pivot_863_; lean_object* v___x_864_; lean_object* v_fst_865_; lean_object* v_snd_866_; uint8_t v___x_867_; 
v_pivot_863_ = lean_array_fget(v___y_862_, v_hi_860_);
lean_inc_n(v_lo_859_, 2);
v___x_864_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_mkTagDeclarationExtension_spec__0_spec__0___redArg(v_hi_860_, v_pivot_863_, v___y_862_, v_lo_859_, v_lo_859_);
lean_dec(v_pivot_863_);
v_fst_865_ = lean_ctor_get(v___x_864_, 0);
lean_inc(v_fst_865_);
v_snd_866_ = lean_ctor_get(v___x_864_, 1);
lean_inc(v_snd_866_);
lean_dec_ref(v___x_864_);
v___x_867_ = lean_nat_dec_le(v_hi_860_, v_fst_865_);
if (v___x_867_ == 0)
{
lean_object* v___x_868_; lean_object* v___x_869_; lean_object* v___x_870_; 
v___x_868_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_mkTagDeclarationExtension_spec__0___redArg(v_n_857_, v_snd_866_, v_lo_859_, v_fst_865_);
v___x_869_ = lean_unsigned_to_nat(1u);
v___x_870_ = lean_nat_add(v_fst_865_, v___x_869_);
lean_dec(v_fst_865_);
v_as_858_ = v___x_868_;
v_lo_859_ = v___x_870_;
goto _start;
}
else
{
lean_dec(v_fst_865_);
lean_dec(v_lo_859_);
return v_snd_866_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_mkTagDeclarationExtension_spec__0___redArg___boxed(lean_object* v_n_892_, lean_object* v_as_893_, lean_object* v_lo_894_, lean_object* v_hi_895_){
_start:
{
lean_object* v_res_896_; 
v_res_896_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_mkTagDeclarationExtension_spec__0___redArg(v_n_892_, v_as_893_, v_lo_894_, v_hi_895_);
lean_dec(v_hi_895_);
lean_dec(v_n_892_);
return v_res_896_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkTagDeclarationExtension___lam__1(lean_object* v_es_897_){
_start:
{
lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v___x_900_; uint8_t v___x_901_; 
v___x_898_ = lean_array_mk(v_es_897_);
v___x_899_ = lean_array_get_size(v___x_898_);
v___x_900_ = lean_unsigned_to_nat(0u);
v___x_901_ = lean_nat_dec_eq(v___x_899_, v___x_900_);
if (v___x_901_ == 0)
{
lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___y_905_; uint8_t v___x_909_; 
v___x_902_ = lean_unsigned_to_nat(1u);
v___x_903_ = lean_nat_sub(v___x_899_, v___x_902_);
v___x_909_ = lean_nat_dec_le(v___x_900_, v___x_903_);
if (v___x_909_ == 0)
{
lean_inc(v___x_903_);
v___y_905_ = v___x_903_;
goto v___jp_904_;
}
else
{
v___y_905_ = v___x_900_;
goto v___jp_904_;
}
v___jp_904_:
{
uint8_t v___x_906_; 
v___x_906_ = lean_nat_dec_le(v___y_905_, v___x_903_);
if (v___x_906_ == 0)
{
lean_object* v___x_907_; 
lean_dec(v___x_903_);
lean_inc(v___y_905_);
v___x_907_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_mkTagDeclarationExtension_spec__0___redArg(v___x_899_, v___x_898_, v___y_905_, v___y_905_);
lean_dec(v___y_905_);
return v___x_907_;
}
else
{
lean_object* v___x_908_; 
v___x_908_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_mkTagDeclarationExtension_spec__0___redArg(v___x_899_, v___x_898_, v___y_905_, v___x_903_);
lean_dec(v___x_903_);
return v___x_908_;
}
}
}
else
{
return v___x_898_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_mkTagDeclarationExtension___lam__2(lean_object* v_x1_910_, lean_object* v_x2_911_){
_start:
{
uint8_t v___x_912_; 
v___x_912_ = l_Lean_NameSet_contains(v_x1_910_, v_x2_911_);
if (v___x_912_ == 0)
{
uint8_t v___x_913_; 
v___x_913_ = 1;
return v___x_913_;
}
else
{
uint8_t v___x_914_; 
v___x_914_ = 0;
return v___x_914_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkTagDeclarationExtension___lam__2___boxed(lean_object* v_x1_915_, lean_object* v_x2_916_){
_start:
{
uint8_t v_res_917_; lean_object* v_r_918_; 
v_res_917_ = l_Lean_mkTagDeclarationExtension___lam__2(v_x1_915_, v_x2_916_);
lean_dec(v_x2_916_);
lean_dec(v_x1_915_);
v_r_918_ = lean_box(v_res_917_);
return v_r_918_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkTagDeclarationExtension(lean_object* v_name_928_, lean_object* v_asyncMode_929_, uint8_t v_logWrites_930_){
_start:
{
lean_object* v___f_932_; lean_object* v___f_933_; lean_object* v___f_934_; lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; 
v___f_932_ = ((lean_object*)(l_Lean_mkTagDeclarationExtension___closed__0));
v___f_933_ = ((lean_object*)(l_Lean_mkTagDeclarationExtension___closed__1));
v___f_934_ = ((lean_object*)(l_Lean_mkTagDeclarationExtension___closed__2));
v___x_935_ = lean_box(0);
v___x_936_ = ((lean_object*)(l_Lean_mkTagDeclarationExtension___closed__5));
v___x_937_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_937_, 0, v_name_928_);
lean_ctor_set(v___x_937_, 1, v___f_932_);
lean_ctor_set(v___x_937_, 2, v___f_933_);
lean_ctor_set(v___x_937_, 3, v___f_934_);
lean_ctor_set(v___x_937_, 4, v___x_935_);
lean_ctor_set(v___x_937_, 5, v_asyncMode_929_);
lean_ctor_set(v___x_937_, 6, v___x_936_);
lean_ctor_set_uint8(v___x_937_, sizeof(void*)*7, v_logWrites_930_);
v___x_938_ = l_Lean_registerSimplePersistentEnvExtension___redArg(v___x_937_);
return v___x_938_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkTagDeclarationExtension___boxed(lean_object* v_name_939_, lean_object* v_asyncMode_940_, lean_object* v_logWrites_941_, lean_object* v_a_942_){
_start:
{
uint8_t v_logWrites_boxed_943_; lean_object* v_res_944_; 
v_logWrites_boxed_943_ = lean_unbox(v_logWrites_941_);
v_res_944_ = l_Lean_mkTagDeclarationExtension(v_name_939_, v_asyncMode_940_, v_logWrites_boxed_943_);
return v_res_944_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_mkTagDeclarationExtension_spec__0(lean_object* v_n_945_, lean_object* v_as_946_, lean_object* v_lo_947_, lean_object* v_hi_948_, lean_object* v_w_949_, lean_object* v_hlo_950_, lean_object* v_hhi_951_){
_start:
{
lean_object* v___x_952_; 
v___x_952_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_mkTagDeclarationExtension_spec__0___redArg(v_n_945_, v_as_946_, v_lo_947_, v_hi_948_);
return v___x_952_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_mkTagDeclarationExtension_spec__0___boxed(lean_object* v_n_953_, lean_object* v_as_954_, lean_object* v_lo_955_, lean_object* v_hi_956_, lean_object* v_w_957_, lean_object* v_hlo_958_, lean_object* v_hhi_959_){
_start:
{
lean_object* v_res_960_; 
v_res_960_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_mkTagDeclarationExtension_spec__0(v_n_953_, v_as_954_, v_lo_955_, v_hi_956_, v_w_957_, v_hlo_958_, v_hhi_959_);
lean_dec(v_hi_956_);
lean_dec(v_n_953_);
return v_res_960_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_mkTagDeclarationExtension_spec__0_spec__0(lean_object* v_n_961_, lean_object* v_lo_962_, lean_object* v_hi_963_, lean_object* v_hhi_964_, lean_object* v_pivot_965_, lean_object* v_as_966_, lean_object* v_i_967_, lean_object* v_k_968_, lean_object* v_ilo_969_, lean_object* v_ik_970_, lean_object* v_w_971_){
_start:
{
lean_object* v___x_972_; 
v___x_972_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_mkTagDeclarationExtension_spec__0_spec__0___redArg(v_hi_963_, v_pivot_965_, v_as_966_, v_i_967_, v_k_968_);
return v___x_972_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_mkTagDeclarationExtension_spec__0_spec__0___boxed(lean_object* v_n_973_, lean_object* v_lo_974_, lean_object* v_hi_975_, lean_object* v_hhi_976_, lean_object* v_pivot_977_, lean_object* v_as_978_, lean_object* v_i_979_, lean_object* v_k_980_, lean_object* v_ilo_981_, lean_object* v_ik_982_, lean_object* v_w_983_){
_start:
{
lean_object* v_res_984_; 
v_res_984_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_mkTagDeclarationExtension_spec__0_spec__0(v_n_973_, v_lo_974_, v_hi_975_, v_hhi_976_, v_pivot_977_, v_as_978_, v_i_979_, v_k_980_, v_ilo_981_, v_ik_982_, v_w_983_);
lean_dec(v_pivot_977_);
lean_dec(v_hi_975_);
lean_dec(v_lo_974_);
lean_dec(v_n_973_);
return v_res_984_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__0(lean_object* v_x_985_, lean_object* v___y_986_){
_start:
{
lean_object* v___x_988_; lean_object* v___x_989_; 
v___x_988_ = ((lean_object*)(l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__0___closed__1));
v___x_989_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_989_, 0, v___x_988_);
return v___x_989_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__0___boxed(lean_object* v_x_990_, lean_object* v___y_991_, lean_object* v___y_992_){
_start:
{
lean_object* v_res_993_; 
v_res_993_ = l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__0(v_x_990_, v___y_991_);
lean_dec_ref(v___y_991_);
lean_dec_ref(v_x_990_);
return v_res_993_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__1(lean_object* v_s_994_, lean_object* v_x_995_){
_start:
{
lean_inc_ref(v_s_994_);
return v_s_994_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__1___boxed(lean_object* v_s_996_, lean_object* v_x_997_){
_start:
{
lean_object* v_res_998_; 
v_res_998_ = l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__1(v_s_996_, v_x_997_);
lean_dec(v_x_997_);
lean_dec_ref(v_s_996_);
return v_res_998_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__2(lean_object* v_x_1003_, lean_object* v_x_1004_){
_start:
{
lean_object* v___x_1005_; 
v___x_1005_ = ((lean_object*)(l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__2___closed__1));
return v___x_1005_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__2___boxed(lean_object* v_x_1006_, lean_object* v_x_1007_){
_start:
{
lean_object* v_res_1008_; 
v_res_1008_ = l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__2(v_x_1006_, v_x_1007_);
lean_dec_ref(v_x_1007_);
lean_dec_ref(v_x_1006_);
return v_res_1008_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__3(lean_object* v_x_1009_){
_start:
{
lean_object* v___x_1010_; 
v___x_1010_ = lean_box(0);
return v___x_1010_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__3___boxed(lean_object* v_x_1011_){
_start:
{
lean_object* v_res_1012_; 
v_res_1012_ = l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__3(v_x_1011_);
lean_dec_ref(v_x_1011_);
return v_res_1012_;
}
}
static lean_object* _init_l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__4(void){
_start:
{
lean_object* v___f_1017_; lean_object* v___f_1018_; lean_object* v___f_1019_; lean_object* v___f_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; 
v___f_1017_ = ((lean_object*)(l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__3));
v___f_1018_ = ((lean_object*)(l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__2));
v___f_1019_ = ((lean_object*)(l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__1));
v___f_1020_ = ((lean_object*)(l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__0));
v___x_1021_ = lean_box(0);
v___x_1022_ = lean_obj_once(&l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__4, &l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__4_once, _init_l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__4);
v___x_1023_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1023_, 0, v___x_1022_);
lean_ctor_set(v___x_1023_, 1, v___x_1021_);
lean_ctor_set(v___x_1023_, 2, v___f_1020_);
lean_ctor_set(v___x_1023_, 3, v___f_1019_);
lean_ctor_set(v___x_1023_, 4, v___f_1018_);
lean_ctor_set(v___x_1023_, 5, v___f_1017_);
return v___x_1023_;
}
}
static lean_object* _init_l_Lean_TagDeclarationExtension_instInhabited___aux__1(void){
_start:
{
lean_object* v___x_1024_; 
v___x_1024_ = lean_obj_once(&l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__4, &l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__4_once, _init_l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__4);
return v___x_1024_;
}
}
static lean_object* _init_l_Lean_TagDeclarationExtension_instInhabited(void){
_start:
{
lean_object* v___x_1025_; 
v___x_1025_ = lean_obj_once(&l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__4, &l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__4_once, _init_l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__4);
return v___x_1025_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_TagDeclarationExtension_tag_spec__0(lean_object* v_env_1026_, lean_object* v_msg_1027_){
_start:
{
lean_object* v___x_1028_; 
v___x_1028_ = lean_panic_fn_borrowed(v_env_1026_, v_msg_1027_);
return v___x_1028_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_TagDeclarationExtension_tag_spec__0___boxed(lean_object* v_env_1029_, lean_object* v_msg_1030_){
_start:
{
lean_object* v_res_1031_; 
v_res_1031_ = l_panic___at___00Lean_TagDeclarationExtension_tag_spec__0(v_env_1029_, v_msg_1030_);
lean_dec_ref(v_env_1029_);
return v_res_1031_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_tag___lam__0(lean_object* v_addEntryFn_1032_, lean_object* v_declName_1033_, lean_object* v_s_1034_){
_start:
{
lean_object* v_importedEntries_1035_; lean_object* v_state_1036_; lean_object* v___x_1038_; uint8_t v_isShared_1039_; uint8_t v_isSharedCheck_1044_; 
v_importedEntries_1035_ = lean_ctor_get(v_s_1034_, 0);
v_state_1036_ = lean_ctor_get(v_s_1034_, 1);
v_isSharedCheck_1044_ = !lean_is_exclusive(v_s_1034_);
if (v_isSharedCheck_1044_ == 0)
{
v___x_1038_ = v_s_1034_;
v_isShared_1039_ = v_isSharedCheck_1044_;
goto v_resetjp_1037_;
}
else
{
lean_inc(v_state_1036_);
lean_inc(v_importedEntries_1035_);
lean_dec(v_s_1034_);
v___x_1038_ = lean_box(0);
v_isShared_1039_ = v_isSharedCheck_1044_;
goto v_resetjp_1037_;
}
v_resetjp_1037_:
{
lean_object* v_state_1040_; lean_object* v___x_1042_; 
v_state_1040_ = lean_apply_2(v_addEntryFn_1032_, v_state_1036_, v_declName_1033_);
if (v_isShared_1039_ == 0)
{
lean_ctor_set(v___x_1038_, 1, v_state_1040_);
v___x_1042_ = v___x_1038_;
goto v_reusejp_1041_;
}
else
{
lean_object* v_reuseFailAlloc_1043_; 
v_reuseFailAlloc_1043_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1043_, 0, v_importedEntries_1035_);
lean_ctor_set(v_reuseFailAlloc_1043_, 1, v_state_1040_);
v___x_1042_ = v_reuseFailAlloc_1043_;
goto v_reusejp_1041_;
}
v_reusejp_1041_:
{
return v___x_1042_;
}
}
}
}
static lean_object* _init_l_Lean_TagDeclarationExtension_tag___closed__0(void){
_start:
{
lean_object* v___x_1045_; lean_object* v___x_1046_; 
v___x_1045_ = lean_box(1);
v___x_1046_ = lean_thunk_pure(v___x_1045_);
return v___x_1046_;
}
}
static lean_object* _init_l_Lean_TagDeclarationExtension_tag___closed__1(void){
_start:
{
lean_object* v___x_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; 
v___x_1047_ = lean_obj_once(&l_Lean_TagDeclarationExtension_tag___closed__0, &l_Lean_TagDeclarationExtension_tag___closed__0_once, _init_l_Lean_TagDeclarationExtension_tag___closed__0);
v___x_1048_ = lean_box(0);
v___x_1049_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1049_, 0, v___x_1048_);
lean_ctor_set(v___x_1049_, 1, v___x_1047_);
return v___x_1049_;
}
}
static lean_object* _init_l_Lean_TagDeclarationExtension_tag___closed__2(void){
_start:
{
lean_object* v___x_1050_; lean_object* v___x_1051_; 
v___x_1050_ = lean_obj_once(&l_Lean_TagDeclarationExtension_tag___closed__1, &l_Lean_TagDeclarationExtension_tag___closed__1_once, _init_l_Lean_TagDeclarationExtension_tag___closed__1);
v___x_1051_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1050_);
return v___x_1051_;
}
}
static lean_object* _init_l_Lean_TagDeclarationExtension_tag___closed__6(void){
_start:
{
lean_object* v___x_1055_; lean_object* v___x_1056_; lean_object* v___x_1057_; lean_object* v___x_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; 
v___x_1055_ = ((lean_object*)(l_Lean_TagDeclarationExtension_tag___closed__5));
v___x_1056_ = lean_unsigned_to_nat(4u);
v___x_1057_ = lean_unsigned_to_nat(238u);
v___x_1058_ = ((lean_object*)(l_Lean_TagDeclarationExtension_tag___closed__4));
v___x_1059_ = ((lean_object*)(l_Lean_TagDeclarationExtension_tag___closed__3));
v___x_1060_ = l_mkPanicMessageWithDecl(v___x_1059_, v___x_1058_, v___x_1057_, v___x_1056_, v___x_1055_);
return v___x_1060_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_tag(lean_object* v_ext_1061_, lean_object* v_env_1062_, lean_object* v_declName_1063_){
_start:
{
uint8_t v___x_1064_; 
v___x_1064_ = l_Lean_Name_isAnonymous(v_declName_1063_);
if (v___x_1064_ == 0)
{
lean_object* v___x_1065_; 
v___x_1065_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1062_, v_declName_1063_);
if (lean_obj_tag(v___x_1065_) == 0)
{
lean_object* v_toEnvExtension_1066_; lean_object* v_addEntryFn_1067_; lean_object* v___x_1068_; lean_object* v___x_1069_; lean_object* v___x_1070_; lean_object* v___x_1071_; lean_object* v_state_1072_; lean_object* v_snd_1073_; lean_object* v___x_1074_; uint8_t v___x_1075_; 
v_toEnvExtension_1066_ = lean_ctor_get(v_ext_1061_, 0);
lean_inc_ref(v_toEnvExtension_1066_);
v_addEntryFn_1067_ = lean_ctor_get(v_ext_1061_, 3);
lean_inc(v_addEntryFn_1067_);
lean_dec_ref(v_ext_1061_);
v___x_1068_ = lean_box(1);
v___x_1069_ = lean_box(0);
v___x_1070_ = lean_obj_once(&l_Lean_TagDeclarationExtension_tag___closed__2, &l_Lean_TagDeclarationExtension_tag___closed__2_once, _init_l_Lean_TagDeclarationExtension_tag___closed__2);
v___x_1071_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1070_, v_toEnvExtension_1066_, v_env_1062_, v___x_1068_, v___x_1069_, v___x_1064_);
v_state_1072_ = lean_ctor_get(v___x_1071_, 1);
lean_inc(v_state_1072_);
lean_dec(v___x_1071_);
v_snd_1073_ = lean_ctor_get(v_state_1072_, 1);
lean_inc(v_snd_1073_);
lean_dec(v_state_1072_);
v___x_1074_ = lean_thunk_get_own(v_snd_1073_);
lean_dec(v_snd_1073_);
v___x_1075_ = l_Lean_NameSet_contains(v___x_1074_, v_declName_1063_);
lean_dec(v___x_1074_);
if (v___x_1075_ == 0)
{
lean_object* v_asyncMode_1076_; uint8_t v_logWrites_1077_; lean_object* v___f_1078_; uint8_t v___x_1079_; 
v_asyncMode_1076_ = lean_ctor_get(v_toEnvExtension_1066_, 2);
lean_inc(v_asyncMode_1076_);
v_logWrites_1077_ = lean_ctor_get_uint8(v_toEnvExtension_1066_, sizeof(void*)*6);
lean_inc(v_declName_1063_);
v___f_1078_ = lean_alloc_closure((void*)(l_Lean_TagDeclarationExtension_tag___lam__0), 3, 2);
lean_closure_set(v___f_1078_, 0, v_addEntryFn_1067_);
lean_closure_set(v___f_1078_, 1, v_declName_1063_);
v___x_1079_ = 1;
if (v_logWrites_1077_ == 0)
{
lean_object* v___x_1080_; 
v___x_1080_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1066_, v_env_1062_, v___f_1078_, v_asyncMode_1076_, v_declName_1063_, v___x_1079_);
lean_dec(v_asyncMode_1076_);
return v___x_1080_;
}
else
{
lean_object* v___x_1081_; lean_object* v___x_1082_; 
lean_inc(v_declName_1063_);
v___x_1081_ = l_Lean_Environment_logDeclChange(v_env_1062_, v_declName_1063_);
v___x_1082_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1066_, v___x_1081_, v___f_1078_, v_asyncMode_1076_, v_declName_1063_, v___x_1079_);
lean_dec(v_asyncMode_1076_);
return v___x_1082_;
}
}
else
{
lean_dec(v_addEntryFn_1067_);
lean_dec_ref(v_toEnvExtension_1066_);
lean_dec(v_declName_1063_);
return v_env_1062_;
}
}
else
{
lean_object* v___x_1083_; lean_object* v___x_1084_; 
lean_dec_ref_known(v___x_1065_, 1);
lean_dec(v_declName_1063_);
lean_dec_ref(v_ext_1061_);
v___x_1083_ = lean_obj_once(&l_Lean_TagDeclarationExtension_tag___closed__6, &l_Lean_TagDeclarationExtension_tag___closed__6_once, _init_l_Lean_TagDeclarationExtension_tag___closed__6);
v___x_1084_ = lean_panic_fn_borrowed(v_env_1062_, v___x_1083_);
lean_dec_ref(v_env_1062_);
return v___x_1084_;
}
}
else
{
lean_dec(v_declName_1063_);
lean_dec_ref(v_ext_1061_);
return v_env_1062_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_TagDeclarationExtension_isTagged(lean_object* v_ext_1085_, lean_object* v_env_1086_, lean_object* v_declName_1087_, lean_object* v_asyncMode_1088_, lean_object* v_modIdx_x3f_1089_){
_start:
{
lean_object* v___x_1090_; 
v___x_1090_ = lean_obj_once(&l_Lean_TagDeclarationExtension_tag___closed__1, &l_Lean_TagDeclarationExtension_tag___closed__1_once, _init_l_Lean_TagDeclarationExtension_tag___closed__1);
if (lean_obj_tag(v_modIdx_x3f_1089_) == 0)
{
lean_object* v_toEnvExtension_1091_; uint8_t v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; lean_object* v_state_1095_; lean_object* v_snd_1096_; lean_object* v___x_1097_; uint8_t v___x_1098_; 
v_toEnvExtension_1091_ = lean_ctor_get(v_ext_1085_, 0);
v___x_1092_ = 0;
v___x_1093_ = lean_obj_once(&l_Lean_TagDeclarationExtension_tag___closed__2, &l_Lean_TagDeclarationExtension_tag___closed__2_once, _init_l_Lean_TagDeclarationExtension_tag___closed__2);
lean_inc(v_declName_1087_);
v___x_1094_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1093_, v_toEnvExtension_1091_, v_env_1086_, v_asyncMode_1088_, v_declName_1087_, v___x_1092_);
v_state_1095_ = lean_ctor_get(v___x_1094_, 1);
lean_inc(v_state_1095_);
lean_dec(v___x_1094_);
v_snd_1096_ = lean_ctor_get(v_state_1095_, 1);
lean_inc(v_snd_1096_);
lean_dec(v_state_1095_);
v___x_1097_ = lean_thunk_get_own(v_snd_1096_);
lean_dec(v_snd_1096_);
v___x_1098_ = l_Lean_NameSet_contains(v___x_1097_, v_declName_1087_);
lean_dec(v_declName_1087_);
lean_dec(v___x_1097_);
return v___x_1098_;
}
else
{
lean_object* v_val_1099_; uint8_t v___x_1100_; lean_object* v___x_1101_; uint8_t v___x_1102_; 
v_val_1099_ = lean_ctor_get(v_modIdx_x3f_1089_, 0);
v___x_1100_ = 0;
v___x_1101_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_1090_, v_ext_1085_, v_env_1086_, v_val_1099_, v___x_1100_);
v___x_1102_ = l_Lean_containsSortedName(v___x_1101_, v_declName_1087_);
lean_dec(v_declName_1087_);
lean_dec_ref(v___x_1101_);
return v___x_1102_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_isTagged___boxed(lean_object* v_ext_1103_, lean_object* v_env_1104_, lean_object* v_declName_1105_, lean_object* v_asyncMode_1106_, lean_object* v_modIdx_x3f_1107_){
_start:
{
uint8_t v_res_1108_; lean_object* v_r_1109_; 
v_res_1108_ = l_Lean_TagDeclarationExtension_isTagged(v_ext_1103_, v_env_1104_, v_declName_1105_, v_asyncMode_1106_, v_modIdx_x3f_1107_);
lean_dec(v_modIdx_x3f_1107_);
lean_dec(v_asyncMode_1106_);
lean_dec_ref(v_env_1104_);
lean_dec_ref(v_ext_1103_);
v_r_1109_ = lean_box(v_res_1108_);
return v_r_1109_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__0(lean_object* v_x_1110_, lean_object* v___y_1111_){
_start:
{
lean_object* v___x_1113_; lean_object* v___x_1114_; 
v___x_1113_ = ((lean_object*)(l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__0___closed__1));
v___x_1114_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1114_, 0, v___x_1113_);
return v___x_1114_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__0___boxed(lean_object* v_x_1115_, lean_object* v___y_1116_, lean_object* v___y_1117_){
_start:
{
lean_object* v_res_1118_; 
v_res_1118_ = l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__0(v_x_1115_, v___y_1116_);
lean_dec_ref(v___y_1116_);
lean_dec_ref(v_x_1115_);
return v_res_1118_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__1(lean_object* v_s_1119_, lean_object* v_x_1120_){
_start:
{
lean_inc(v_s_1119_);
return v_s_1119_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__1___boxed(lean_object* v_s_1121_, lean_object* v_x_1122_){
_start:
{
lean_object* v_res_1123_; 
v_res_1123_ = l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__1(v_s_1121_, v_x_1122_);
lean_dec_ref(v_x_1122_);
lean_dec(v_s_1121_);
return v_res_1123_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__2(lean_object* v_x_1128_, lean_object* v_x_1129_){
_start:
{
lean_object* v___x_1130_; 
v___x_1130_ = ((lean_object*)(l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__2___closed__1));
return v___x_1130_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__2___boxed(lean_object* v_x_1131_, lean_object* v_x_1132_){
_start:
{
lean_object* v_res_1133_; 
v_res_1133_ = l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__2(v_x_1131_, v_x_1132_);
lean_dec(v_x_1132_);
lean_dec_ref(v_x_1131_);
return v_res_1133_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__3(lean_object* v_x_1134_){
_start:
{
lean_object* v___x_1135_; 
v___x_1135_ = lean_box(0);
return v___x_1135_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__3___boxed(lean_object* v_x_1136_){
_start:
{
lean_object* v_res_1137_; 
v_res_1137_ = l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__3(v_x_1136_);
lean_dec(v_x_1136_);
return v_res_1137_;
}
}
static lean_object* _init_l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__4(void){
_start:
{
lean_object* v___f_1142_; lean_object* v___f_1143_; lean_object* v___f_1144_; lean_object* v___f_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; 
v___f_1142_ = ((lean_object*)(l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__3));
v___f_1143_ = ((lean_object*)(l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__2));
v___f_1144_ = ((lean_object*)(l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__1));
v___f_1145_ = ((lean_object*)(l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__0));
v___x_1146_ = lean_box(0);
v___x_1147_ = lean_obj_once(&l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__4, &l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__4_once, _init_l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__4);
v___x_1148_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1148_, 0, v___x_1147_);
lean_ctor_set(v___x_1148_, 1, v___x_1146_);
lean_ctor_set(v___x_1148_, 2, v___f_1145_);
lean_ctor_set(v___x_1148_, 3, v___f_1144_);
lean_ctor_set(v___x_1148_, 4, v___f_1143_);
lean_ctor_set(v___x_1148_, 5, v___f_1142_);
return v___x_1148_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg(){
_start:
{
lean_object* v___x_1150_; 
v___x_1150_ = lean_obj_once(&l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__4, &l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__4_once, _init_l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__4);
return v___x_1150_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___boxed(lean_object* v___dummy_1151_){
_start:
{
lean_object* v_res_1152_; 
v_res_1152_ = l_Lean_instInhabitedMapDeclarationExtension_default___redArg();
return v_res_1152_;
}
}
static lean_object* _init_l_Lean_instInhabitedMapDeclarationExtension_default___closed__0(void){
_start:
{
lean_object* v___x_1153_; 
v___x_1153_ = l_Lean_instInhabitedMapDeclarationExtension_default___redArg();
return v___x_1153_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default(lean_object* v_00_u03b1_1154_){
_start:
{
lean_object* v___x_1155_; 
v___x_1155_ = lean_obj_once(&l_Lean_instInhabitedMapDeclarationExtension_default___closed__0, &l_Lean_instInhabitedMapDeclarationExtension_default___closed__0_once, _init_l_Lean_instInhabitedMapDeclarationExtension_default___closed__0);
return v___x_1155_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension___redArg(){
_start:
{
lean_object* v___x_1157_; 
v___x_1157_ = lean_obj_once(&l_Lean_instInhabitedMapDeclarationExtension_default___closed__0, &l_Lean_instInhabitedMapDeclarationExtension_default___closed__0_once, _init_l_Lean_instInhabitedMapDeclarationExtension_default___closed__0);
return v___x_1157_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension___redArg___boxed(lean_object* v___dummy_1158_){
_start:
{
lean_object* v_res_1159_; 
v_res_1159_ = l_Lean_instInhabitedMapDeclarationExtension___redArg();
return v_res_1159_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension(lean_object* v_a_1160_){
_start:
{
lean_object* v___x_1161_; 
v___x_1161_ = lean_obj_once(&l_Lean_instInhabitedMapDeclarationExtension_default___closed__0, &l_Lean_instInhabitedMapDeclarationExtension_default___closed__0_once, _init_l_Lean_instInhabitedMapDeclarationExtension_default___closed__0);
return v___x_1161_;
}
}
static lean_object* _init_l_Lean_mkMapDeclarationExtension___auto__3(void){
_start:
{
lean_object* v___x_1162_; 
v___x_1162_ = lean_obj_once(&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__28, &l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__28_once, _init_l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__28);
return v___x_1162_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__0(lean_object* v_s_1163_, lean_object* v_x_1164_){
_start:
{
lean_object* v_fst_1165_; lean_object* v_snd_1166_; lean_object* v___x_1167_; 
v_fst_1165_ = lean_ctor_get(v_x_1164_, 0);
lean_inc(v_fst_1165_);
v_snd_1166_ = lean_ctor_get(v_x_1164_, 1);
lean_inc(v_snd_1166_);
lean_dec_ref(v_x_1164_);
v___x_1167_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_fst_1165_, v_snd_1166_, v_s_1163_);
return v___x_1167_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__1(lean_object* v_exportEntriesFn_1168_, lean_object* v_env_1169_, lean_object* v_s_1170_){
_start:
{
lean_object* v___x_1171_; 
v___x_1171_ = lean_apply_2(v_exportEntriesFn_1168_, v_env_1169_, v_s_1170_);
return v___x_1171_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_mkMapDeclarationExtension_spec__0___redArg(lean_object* v_newState_1172_, lean_object* v_x_1173_, lean_object* v_x_1174_){
_start:
{
if (lean_obj_tag(v_x_1174_) == 0)
{
return v_x_1173_;
}
else
{
lean_object* v_head_1175_; lean_object* v_tail_1176_; lean_object* v___x_1177_; 
v_head_1175_ = lean_ctor_get(v_x_1174_, 0);
lean_inc(v_head_1175_);
v_tail_1176_ = lean_ctor_get(v_x_1174_, 1);
lean_inc(v_tail_1176_);
lean_dec_ref_known(v_x_1174_, 2);
v___x_1177_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_newState_1172_, v_head_1175_);
if (lean_obj_tag(v___x_1177_) == 1)
{
lean_object* v_val_1178_; lean_object* v___x_1179_; 
v_val_1178_ = lean_ctor_get(v___x_1177_, 0);
lean_inc(v_val_1178_);
lean_dec_ref_known(v___x_1177_, 1);
v___x_1179_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_head_1175_, v_val_1178_, v_x_1173_);
v_x_1173_ = v___x_1179_;
v_x_1174_ = v_tail_1176_;
goto _start;
}
else
{
lean_dec(v___x_1177_);
lean_dec(v_head_1175_);
v_x_1174_ = v_tail_1176_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_mkMapDeclarationExtension_spec__0___redArg___boxed(lean_object* v_newState_1182_, lean_object* v_x_1183_, lean_object* v_x_1184_){
_start:
{
lean_object* v_res_1185_; 
v_res_1185_ = l_List_foldl___at___00Lean_mkMapDeclarationExtension_spec__0___redArg(v_newState_1182_, v_x_1183_, v_x_1184_);
lean_dec(v_newState_1182_);
return v_res_1185_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__3(lean_object* v_x_1186_, lean_object* v_newState_1187_, lean_object* v_newConsts_1188_, lean_object* v_s_1189_){
_start:
{
lean_object* v___x_1190_; 
v___x_1190_ = l_List_foldl___at___00Lean_mkMapDeclarationExtension_spec__0___redArg(v_newState_1187_, v_s_1189_, v_newConsts_1188_);
return v___x_1190_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__3___boxed(lean_object* v_x_1191_, lean_object* v_newState_1192_, lean_object* v_newConsts_1193_, lean_object* v_s_1194_){
_start:
{
lean_object* v_res_1195_; 
v_res_1195_ = l_Lean_mkMapDeclarationExtension___redArg___lam__3(v_x_1191_, v_newState_1192_, v_newConsts_1193_, v_s_1194_);
lean_dec(v_newState_1192_);
lean_dec(v_x_1191_);
return v_res_1195_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__2(lean_object* v_x_1196_){
_start:
{
lean_object* v___x_1197_; 
v___x_1197_ = ((lean_object*)(l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__2___closed__0));
return v___x_1197_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__2___boxed(lean_object* v_x_1198_){
_start:
{
lean_object* v_res_1199_; 
v_res_1199_ = l_Lean_mkMapDeclarationExtension___redArg___lam__2(v_x_1198_);
lean_dec(v_x_1198_);
return v_res_1199_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__4(lean_object* v___x_1200_){
_start:
{
lean_object* v___x_1202_; 
v___x_1202_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1202_, 0, v___x_1200_);
return v___x_1202_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__4___boxed(lean_object* v___x_1203_, lean_object* v___y_1204_){
_start:
{
lean_object* v_res_1205_; 
v_res_1205_ = l_Lean_mkMapDeclarationExtension___redArg___lam__4(v___x_1203_);
return v_res_1205_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__5(lean_object* v___x_1206_, lean_object* v_x_1207_, lean_object* v___y_1208_){
_start:
{
lean_object* v___x_1210_; 
v___x_1210_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1210_, 0, v___x_1206_);
return v___x_1210_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__5___boxed(lean_object* v___x_1211_, lean_object* v_x_1212_, lean_object* v___y_1213_, lean_object* v___y_1214_){
_start:
{
lean_object* v_res_1215_; 
v_res_1215_ = l_Lean_mkMapDeclarationExtension___redArg___lam__5(v___x_1211_, v_x_1212_, v___y_1213_);
lean_dec_ref(v___y_1213_);
lean_dec_ref(v_x_1212_);
return v_res_1215_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg(lean_object* v_name_1225_, lean_object* v_asyncMode_1226_, uint8_t v_logWrites_1227_, lean_object* v_exportEntriesFn_1228_){
_start:
{
lean_object* v___f_1230_; lean_object* v___f_1231_; lean_object* v___f_1232_; lean_object* v___f_1233_; lean_object* v___f_1234_; lean_object* v___f_1235_; lean_object* v___x_1236_; uint8_t v___x_1237_; lean_object* v___x_1238_; lean_object* v___x_1239_; lean_object* v___x_1240_; 
v___f_1230_ = ((lean_object*)(l_Lean_mkMapDeclarationExtension___redArg___closed__0));
v___f_1231_ = lean_alloc_closure((void*)(l_Lean_mkMapDeclarationExtension___redArg___lam__1), 3, 1);
lean_closure_set(v___f_1231_, 0, v_exportEntriesFn_1228_);
v___f_1232_ = ((lean_object*)(l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__3));
v___f_1233_ = ((lean_object*)(l_Lean_mkMapDeclarationExtension___redArg___closed__2));
v___f_1234_ = ((lean_object*)(l_Lean_mkMapDeclarationExtension___redArg___closed__3));
v___f_1235_ = ((lean_object*)(l_Lean_mkMapDeclarationExtension___redArg___closed__4));
v___x_1236_ = ((lean_object*)(l_Lean_mkMapDeclarationExtension___redArg___closed__5));
v___x_1237_ = 0;
v___x_1238_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_1238_, 0, v_name_1225_);
lean_ctor_set(v___x_1238_, 1, v___f_1234_);
lean_ctor_set(v___x_1238_, 2, v___f_1235_);
lean_ctor_set(v___x_1238_, 3, v___f_1230_);
lean_ctor_set(v___x_1238_, 4, v___f_1231_);
lean_ctor_set(v___x_1238_, 5, v___f_1232_);
lean_ctor_set(v___x_1238_, 6, v_asyncMode_1226_);
lean_ctor_set(v___x_1238_, 7, v___x_1236_);
lean_ctor_set_uint8(v___x_1238_, sizeof(void*)*8, v___x_1237_);
lean_ctor_set_uint8(v___x_1238_, sizeof(void*)*8 + 1, v_logWrites_1227_);
v___x_1239_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1239_, 0, v___x_1238_);
lean_ctor_set(v___x_1239_, 1, v___f_1233_);
v___x_1240_ = l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_1239_);
if (lean_obj_tag(v___x_1240_) == 0)
{
lean_object* v_a_1241_; lean_object* v___x_1243_; uint8_t v_isShared_1244_; uint8_t v_isSharedCheck_1248_; 
v_a_1241_ = lean_ctor_get(v___x_1240_, 0);
v_isSharedCheck_1248_ = !lean_is_exclusive(v___x_1240_);
if (v_isSharedCheck_1248_ == 0)
{
v___x_1243_ = v___x_1240_;
v_isShared_1244_ = v_isSharedCheck_1248_;
goto v_resetjp_1242_;
}
else
{
lean_inc(v_a_1241_);
lean_dec(v___x_1240_);
v___x_1243_ = lean_box(0);
v_isShared_1244_ = v_isSharedCheck_1248_;
goto v_resetjp_1242_;
}
v_resetjp_1242_:
{
lean_object* v___x_1246_; 
if (v_isShared_1244_ == 0)
{
v___x_1246_ = v___x_1243_;
goto v_reusejp_1245_;
}
else
{
lean_object* v_reuseFailAlloc_1247_; 
v_reuseFailAlloc_1247_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1247_, 0, v_a_1241_);
v___x_1246_ = v_reuseFailAlloc_1247_;
goto v_reusejp_1245_;
}
v_reusejp_1245_:
{
return v___x_1246_;
}
}
}
else
{
lean_object* v_a_1249_; lean_object* v___x_1251_; uint8_t v_isShared_1252_; uint8_t v_isSharedCheck_1256_; 
v_a_1249_ = lean_ctor_get(v___x_1240_, 0);
v_isSharedCheck_1256_ = !lean_is_exclusive(v___x_1240_);
if (v_isSharedCheck_1256_ == 0)
{
v___x_1251_ = v___x_1240_;
v_isShared_1252_ = v_isSharedCheck_1256_;
goto v_resetjp_1250_;
}
else
{
lean_inc(v_a_1249_);
lean_dec(v___x_1240_);
v___x_1251_ = lean_box(0);
v_isShared_1252_ = v_isSharedCheck_1256_;
goto v_resetjp_1250_;
}
v_resetjp_1250_:
{
lean_object* v___x_1254_; 
if (v_isShared_1252_ == 0)
{
v___x_1254_ = v___x_1251_;
goto v_reusejp_1253_;
}
else
{
lean_object* v_reuseFailAlloc_1255_; 
v_reuseFailAlloc_1255_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1255_, 0, v_a_1249_);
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
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___boxed(lean_object* v_name_1257_, lean_object* v_asyncMode_1258_, lean_object* v_logWrites_1259_, lean_object* v_exportEntriesFn_1260_, lean_object* v_a_1261_){
_start:
{
uint8_t v_logWrites_boxed_1262_; lean_object* v_res_1263_; 
v_logWrites_boxed_1262_ = lean_unbox(v_logWrites_1259_);
v_res_1263_ = l_Lean_mkMapDeclarationExtension___redArg(v_name_1257_, v_asyncMode_1258_, v_logWrites_boxed_1262_, v_exportEntriesFn_1260_);
return v_res_1263_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension(lean_object* v_00_u03b1_1264_, lean_object* v_name_1265_, lean_object* v_asyncMode_1266_, uint8_t v_logWrites_1267_, lean_object* v_exportEntriesFn_1268_){
_start:
{
lean_object* v___x_1270_; 
v___x_1270_ = l_Lean_mkMapDeclarationExtension___redArg(v_name_1265_, v_asyncMode_1266_, v_logWrites_1267_, v_exportEntriesFn_1268_);
return v___x_1270_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___boxed(lean_object* v_00_u03b1_1271_, lean_object* v_name_1272_, lean_object* v_asyncMode_1273_, lean_object* v_logWrites_1274_, lean_object* v_exportEntriesFn_1275_, lean_object* v_a_1276_){
_start:
{
uint8_t v_logWrites_boxed_1277_; lean_object* v_res_1278_; 
v_logWrites_boxed_1277_ = lean_unbox(v_logWrites_1274_);
v_res_1278_ = l_Lean_mkMapDeclarationExtension(v_00_u03b1_1271_, v_name_1272_, v_asyncMode_1273_, v_logWrites_boxed_1277_, v_exportEntriesFn_1275_);
return v_res_1278_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_mkMapDeclarationExtension_spec__0(lean_object* v_00_u03b1_1279_, lean_object* v_newState_1280_, lean_object* v_x_1281_, lean_object* v_x_1282_){
_start:
{
lean_object* v___x_1283_; 
v___x_1283_ = l_List_foldl___at___00Lean_mkMapDeclarationExtension_spec__0___redArg(v_newState_1280_, v_x_1281_, v_x_1282_);
return v___x_1283_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_mkMapDeclarationExtension_spec__0___boxed(lean_object* v_00_u03b1_1284_, lean_object* v_newState_1285_, lean_object* v_x_1286_, lean_object* v_x_1287_){
_start:
{
lean_object* v_res_1288_; 
v_res_1288_ = l_List_foldl___at___00Lean_mkMapDeclarationExtension_spec__0(v_00_u03b1_1284_, v_newState_1285_, v_x_1286_, v_x_1287_);
lean_dec(v_newState_1285_);
return v_res_1288_;
}
}
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_insert___redArg___lam__0(lean_object* v_addEntryFn_1289_, lean_object* v___x_1290_, lean_object* v_s_1291_){
_start:
{
lean_object* v_importedEntries_1292_; lean_object* v_state_1293_; lean_object* v___x_1295_; uint8_t v_isShared_1296_; uint8_t v_isSharedCheck_1301_; 
v_importedEntries_1292_ = lean_ctor_get(v_s_1291_, 0);
v_state_1293_ = lean_ctor_get(v_s_1291_, 1);
v_isSharedCheck_1301_ = !lean_is_exclusive(v_s_1291_);
if (v_isSharedCheck_1301_ == 0)
{
v___x_1295_ = v_s_1291_;
v_isShared_1296_ = v_isSharedCheck_1301_;
goto v_resetjp_1294_;
}
else
{
lean_inc(v_state_1293_);
lean_inc(v_importedEntries_1292_);
lean_dec(v_s_1291_);
v___x_1295_ = lean_box(0);
v_isShared_1296_ = v_isSharedCheck_1301_;
goto v_resetjp_1294_;
}
v_resetjp_1294_:
{
lean_object* v_state_1297_; lean_object* v___x_1299_; 
v_state_1297_ = lean_apply_2(v_addEntryFn_1289_, v_state_1293_, v___x_1290_);
if (v_isShared_1296_ == 0)
{
lean_ctor_set(v___x_1295_, 1, v_state_1297_);
v___x_1299_ = v___x_1295_;
goto v_reusejp_1298_;
}
else
{
lean_object* v_reuseFailAlloc_1300_; 
v_reuseFailAlloc_1300_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1300_, 0, v_importedEntries_1292_);
lean_ctor_set(v_reuseFailAlloc_1300_, 1, v_state_1297_);
v___x_1299_ = v_reuseFailAlloc_1300_;
goto v_reusejp_1298_;
}
v_reusejp_1298_:
{
return v___x_1299_;
}
}
}
}
static lean_object* _init_l_Lean_MapDeclarationExtension_insert___redArg___closed__5(void){
_start:
{
lean_object* v___x_1307_; lean_object* v___x_1308_; 
v___x_1307_ = lean_box(1);
v___x_1308_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1307_);
return v___x_1308_;
}
}
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_insert___redArg(lean_object* v_ext_1310_, lean_object* v_env_1311_, lean_object* v_declName_1312_, lean_object* v_val_1313_, uint8_t v_allowOverwrite_1314_){
_start:
{
lean_object* v___x_1326_; 
v___x_1326_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1311_, v_declName_1312_);
if (lean_obj_tag(v___x_1326_) == 1)
{
lean_object* v_val_1327_; lean_object* v_name_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; lean_object* v___x_1334_; uint8_t v___x_1335_; lean_object* v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; lean_object* v___x_1345_; lean_object* v___x_1346_; lean_object* v___x_1347_; lean_object* v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; 
lean_dec(v_val_1313_);
v_val_1327_ = lean_ctor_get(v___x_1326_, 0);
lean_inc(v_val_1327_);
lean_dec_ref_known(v___x_1326_, 1);
v_name_1328_ = lean_ctor_get(v_ext_1310_, 1);
lean_inc(v_name_1328_);
lean_dec_ref(v_ext_1310_);
v___x_1329_ = lean_box(0);
v___x_1330_ = ((lean_object*)(l_Lean_TagDeclarationExtension_tag___closed__3));
v___x_1331_ = ((lean_object*)(l_Lean_MapDeclarationExtension_insert___redArg___closed__0));
v___x_1332_ = lean_unsigned_to_nat(302u);
v___x_1333_ = lean_unsigned_to_nat(4u);
v___x_1334_ = ((lean_object*)(l_Lean_MapDeclarationExtension_insert___redArg___closed__1));
v___x_1335_ = 1;
v___x_1336_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_declName_1312_, v___x_1335_);
v___x_1337_ = lean_string_append(v___x_1334_, v___x_1336_);
lean_dec_ref(v___x_1336_);
v___x_1338_ = ((lean_object*)(l_Lean_MapDeclarationExtension_insert___redArg___closed__2));
v___x_1339_ = lean_string_append(v___x_1337_, v___x_1338_);
v___x_1340_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1328_, v___x_1335_);
v___x_1341_ = lean_string_append(v___x_1339_, v___x_1340_);
lean_dec_ref(v___x_1340_);
v___x_1342_ = ((lean_object*)(l_Lean_MapDeclarationExtension_insert___redArg___closed__3));
v___x_1343_ = lean_string_append(v___x_1341_, v___x_1342_);
v___x_1344_ = l_Lean_Environment_allImportedModuleNames(v_env_1311_);
v___x_1345_ = lean_array_get(v___x_1329_, v___x_1344_, v_val_1327_);
lean_dec(v_val_1327_);
lean_dec_ref(v___x_1344_);
v___x_1346_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1345_, v___x_1335_);
v___x_1347_ = lean_string_append(v___x_1343_, v___x_1346_);
lean_dec_ref(v___x_1346_);
v___x_1348_ = ((lean_object*)(l_Lean_MapDeclarationExtension_insert___redArg___closed__4));
v___x_1349_ = lean_string_append(v___x_1347_, v___x_1348_);
v___x_1350_ = l_mkPanicMessageWithDecl(v___x_1330_, v___x_1331_, v___x_1332_, v___x_1333_, v___x_1349_);
lean_dec_ref(v___x_1349_);
v___x_1351_ = lean_panic_fn_borrowed(v_env_1311_, v___x_1350_);
lean_dec_ref(v_env_1311_);
return v___x_1351_;
}
else
{
lean_dec(v___x_1326_);
if (v_allowOverwrite_1314_ == 0)
{
lean_object* v_toEnvExtension_1352_; lean_object* v_name_1353_; lean_object* v___x_1354_; lean_object* v___x_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v_state_1358_; uint8_t v___x_1359_; 
v_toEnvExtension_1352_ = lean_ctor_get(v_ext_1310_, 0);
v_name_1353_ = lean_ctor_get(v_ext_1310_, 1);
v___x_1354_ = lean_box(1);
v___x_1355_ = lean_box(0);
v___x_1356_ = lean_obj_once(&l_Lean_MapDeclarationExtension_insert___redArg___closed__5, &l_Lean_MapDeclarationExtension_insert___redArg___closed__5_once, _init_l_Lean_MapDeclarationExtension_insert___redArg___closed__5);
v___x_1357_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1356_, v_toEnvExtension_1352_, v_env_1311_, v___x_1354_, v___x_1355_, v_allowOverwrite_1314_);
v_state_1358_ = lean_ctor_get(v___x_1357_, 1);
lean_inc(v_state_1358_);
lean_dec(v___x_1357_);
v___x_1359_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_declName_1312_, v_state_1358_);
lean_dec(v_state_1358_);
if (v___x_1359_ == 0)
{
goto v___jp_1315_;
}
else
{
lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; lean_object* v___x_1365_; lean_object* v___x_1366_; lean_object* v___x_1367_; lean_object* v___x_1368_; lean_object* v___x_1369_; lean_object* v___x_1370_; lean_object* v___x_1371_; lean_object* v___x_1372_; lean_object* v___x_1373_; lean_object* v___x_1374_; 
lean_inc(v_name_1353_);
lean_dec(v_val_1313_);
lean_dec_ref(v_ext_1310_);
v___x_1360_ = ((lean_object*)(l_Lean_TagDeclarationExtension_tag___closed__3));
v___x_1361_ = ((lean_object*)(l_Lean_MapDeclarationExtension_insert___redArg___closed__0));
v___x_1362_ = lean_unsigned_to_nat(309u);
v___x_1363_ = lean_unsigned_to_nat(4u);
v___x_1364_ = ((lean_object*)(l_Lean_MapDeclarationExtension_insert___redArg___closed__1));
v___x_1365_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_declName_1312_, v___x_1359_);
v___x_1366_ = lean_string_append(v___x_1364_, v___x_1365_);
lean_dec_ref(v___x_1365_);
v___x_1367_ = ((lean_object*)(l_Lean_MapDeclarationExtension_insert___redArg___closed__2));
v___x_1368_ = lean_string_append(v___x_1366_, v___x_1367_);
v___x_1369_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1353_, v___x_1359_);
v___x_1370_ = lean_string_append(v___x_1368_, v___x_1369_);
lean_dec_ref(v___x_1369_);
v___x_1371_ = ((lean_object*)(l_Lean_MapDeclarationExtension_insert___redArg___closed__6));
v___x_1372_ = lean_string_append(v___x_1370_, v___x_1371_);
v___x_1373_ = l_mkPanicMessageWithDecl(v___x_1360_, v___x_1361_, v___x_1362_, v___x_1363_, v___x_1372_);
lean_dec_ref(v___x_1372_);
v___x_1374_ = lean_panic_fn_borrowed(v_env_1311_, v___x_1373_);
lean_dec_ref(v_env_1311_);
return v___x_1374_;
}
}
else
{
goto v___jp_1315_;
}
}
v___jp_1315_:
{
lean_object* v_toEnvExtension_1316_; lean_object* v_addEntryFn_1317_; lean_object* v_asyncMode_1318_; uint8_t v_logWrites_1319_; lean_object* v___x_1320_; lean_object* v___f_1321_; uint8_t v___x_1322_; 
v_toEnvExtension_1316_ = lean_ctor_get(v_ext_1310_, 0);
lean_inc_ref(v_toEnvExtension_1316_);
v_addEntryFn_1317_ = lean_ctor_get(v_ext_1310_, 3);
lean_inc(v_addEntryFn_1317_);
lean_dec_ref(v_ext_1310_);
v_asyncMode_1318_ = lean_ctor_get(v_toEnvExtension_1316_, 2);
lean_inc(v_asyncMode_1318_);
v_logWrites_1319_ = lean_ctor_get_uint8(v_toEnvExtension_1316_, sizeof(void*)*6);
lean_inc(v_declName_1312_);
v___x_1320_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1320_, 0, v_declName_1312_);
lean_ctor_set(v___x_1320_, 1, v_val_1313_);
v___f_1321_ = lean_alloc_closure((void*)(l_Lean_MapDeclarationExtension_insert___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1321_, 0, v_addEntryFn_1317_);
lean_closure_set(v___f_1321_, 1, v___x_1320_);
v___x_1322_ = 1;
if (v_logWrites_1319_ == 0)
{
lean_object* v___x_1323_; 
v___x_1323_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1316_, v_env_1311_, v___f_1321_, v_asyncMode_1318_, v_declName_1312_, v___x_1322_);
lean_dec(v_asyncMode_1318_);
return v___x_1323_;
}
else
{
lean_object* v___x_1324_; lean_object* v___x_1325_; 
lean_inc(v_declName_1312_);
v___x_1324_ = l_Lean_Environment_logDeclChange(v_env_1311_, v_declName_1312_);
v___x_1325_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1316_, v___x_1324_, v___f_1321_, v_asyncMode_1318_, v_declName_1312_, v___x_1322_);
lean_dec(v_asyncMode_1318_);
return v___x_1325_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_insert___redArg___boxed(lean_object* v_ext_1375_, lean_object* v_env_1376_, lean_object* v_declName_1377_, lean_object* v_val_1378_, lean_object* v_allowOverwrite_1379_){
_start:
{
uint8_t v_allowOverwrite_boxed_1380_; lean_object* v_res_1381_; 
v_allowOverwrite_boxed_1380_ = lean_unbox(v_allowOverwrite_1379_);
v_res_1381_ = l_Lean_MapDeclarationExtension_insert___redArg(v_ext_1375_, v_env_1376_, v_declName_1377_, v_val_1378_, v_allowOverwrite_boxed_1380_);
return v_res_1381_;
}
}
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_insert(lean_object* v_00_u03b1_1382_, lean_object* v_ext_1383_, lean_object* v_env_1384_, lean_object* v_declName_1385_, lean_object* v_val_1386_, uint8_t v_allowOverwrite_1387_){
_start:
{
lean_object* v___x_1388_; 
v___x_1388_ = l_Lean_MapDeclarationExtension_insert___redArg(v_ext_1383_, v_env_1384_, v_declName_1385_, v_val_1386_, v_allowOverwrite_1387_);
return v___x_1388_;
}
}
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_insert___boxed(lean_object* v_00_u03b1_1389_, lean_object* v_ext_1390_, lean_object* v_env_1391_, lean_object* v_declName_1392_, lean_object* v_val_1393_, lean_object* v_allowOverwrite_1394_){
_start:
{
uint8_t v_allowOverwrite_boxed_1395_; lean_object* v_res_1396_; 
v_allowOverwrite_boxed_1395_ = lean_unbox(v_allowOverwrite_1394_);
v_res_1396_ = l_Lean_MapDeclarationExtension_insert(v_00_u03b1_1389_, v_ext_1390_, v_env_1391_, v_declName_1392_, v_val_1393_, v_allowOverwrite_boxed_1395_);
return v_res_1396_;
}
}
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_find_x3f___redArg(lean_object* v_ext_1397_, lean_object* v_env_1398_, lean_object* v_declName_1399_, lean_object* v_asyncMode_1400_, uint8_t v_level_1401_){
_start:
{
lean_object* v___x_1402_; lean_object* v___x_1403_; 
v___x_1402_ = lean_box(1);
v___x_1403_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1398_, v_declName_1399_);
if (lean_obj_tag(v___x_1403_) == 0)
{
lean_object* v_toEnvExtension_1404_; uint8_t v___x_1405_; lean_object* v___x_1406_; lean_object* v___x_1407_; lean_object* v_state_1408_; lean_object* v___x_1409_; 
v_toEnvExtension_1404_ = lean_ctor_get(v_ext_1397_, 0);
v___x_1405_ = 0;
v___x_1406_ = lean_obj_once(&l_Lean_MapDeclarationExtension_insert___redArg___closed__5, &l_Lean_MapDeclarationExtension_insert___redArg___closed__5_once, _init_l_Lean_MapDeclarationExtension_insert___redArg___closed__5);
lean_inc(v_declName_1399_);
v___x_1407_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1406_, v_toEnvExtension_1404_, v_env_1398_, v_asyncMode_1400_, v_declName_1399_, v___x_1405_);
v_state_1408_ = lean_ctor_get(v___x_1407_, 1);
lean_inc(v_state_1408_);
lean_dec(v___x_1407_);
v___x_1409_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_state_1408_, v_declName_1399_);
lean_dec(v_declName_1399_);
lean_dec(v_state_1408_);
return v___x_1409_;
}
else
{
lean_object* v_val_1410_; lean_object* v___x_1411_; lean_object* v___x_1412_; 
v_val_1410_ = lean_ctor_get(v___x_1403_, 0);
lean_inc(v_val_1410_);
lean_dec_ref_known(v___x_1403_, 1);
v___x_1411_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_1402_, v_ext_1397_, v_env_1398_, v_val_1410_, v_level_1401_);
lean_dec(v_val_1410_);
v___x_1412_ = l_Lean_findSortedByName_x3f___redArg(v___x_1411_, v_declName_1399_);
lean_dec(v_declName_1399_);
lean_dec_ref(v___x_1411_);
if (lean_obj_tag(v___x_1412_) == 0)
{
lean_object* v___x_1413_; 
v___x_1413_ = lean_box(0);
return v___x_1413_;
}
else
{
lean_object* v_val_1414_; lean_object* v___x_1416_; uint8_t v_isShared_1417_; uint8_t v_isSharedCheck_1422_; 
v_val_1414_ = lean_ctor_get(v___x_1412_, 0);
v_isSharedCheck_1422_ = !lean_is_exclusive(v___x_1412_);
if (v_isSharedCheck_1422_ == 0)
{
v___x_1416_ = v___x_1412_;
v_isShared_1417_ = v_isSharedCheck_1422_;
goto v_resetjp_1415_;
}
else
{
lean_inc(v_val_1414_);
lean_dec(v___x_1412_);
v___x_1416_ = lean_box(0);
v_isShared_1417_ = v_isSharedCheck_1422_;
goto v_resetjp_1415_;
}
v_resetjp_1415_:
{
lean_object* v_snd_1418_; lean_object* v___x_1420_; 
v_snd_1418_ = lean_ctor_get(v_val_1414_, 1);
lean_inc(v_snd_1418_);
lean_dec(v_val_1414_);
if (v_isShared_1417_ == 0)
{
lean_ctor_set(v___x_1416_, 0, v_snd_1418_);
v___x_1420_ = v___x_1416_;
goto v_reusejp_1419_;
}
else
{
lean_object* v_reuseFailAlloc_1421_; 
v_reuseFailAlloc_1421_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1421_, 0, v_snd_1418_);
v___x_1420_ = v_reuseFailAlloc_1421_;
goto v_reusejp_1419_;
}
v_reusejp_1419_:
{
return v___x_1420_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_find_x3f___redArg___boxed(lean_object* v_ext_1423_, lean_object* v_env_1424_, lean_object* v_declName_1425_, lean_object* v_asyncMode_1426_, lean_object* v_level_1427_){
_start:
{
uint8_t v_level_boxed_1428_; lean_object* v_res_1429_; 
v_level_boxed_1428_ = lean_unbox(v_level_1427_);
v_res_1429_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v_ext_1423_, v_env_1424_, v_declName_1425_, v_asyncMode_1426_, v_level_boxed_1428_);
lean_dec(v_asyncMode_1426_);
lean_dec_ref(v_env_1424_);
lean_dec_ref(v_ext_1423_);
return v_res_1429_;
}
}
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_find_x3f(lean_object* v_00_u03b1_1430_, lean_object* v_inst_1431_, lean_object* v_ext_1432_, lean_object* v_env_1433_, lean_object* v_declName_1434_, lean_object* v_asyncMode_1435_, uint8_t v_level_1436_){
_start:
{
lean_object* v___x_1437_; 
v___x_1437_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v_ext_1432_, v_env_1433_, v_declName_1434_, v_asyncMode_1435_, v_level_1436_);
return v___x_1437_;
}
}
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_find_x3f___boxed(lean_object* v_00_u03b1_1438_, lean_object* v_inst_1439_, lean_object* v_ext_1440_, lean_object* v_env_1441_, lean_object* v_declName_1442_, lean_object* v_asyncMode_1443_, lean_object* v_level_1444_){
_start:
{
uint8_t v_level_boxed_1445_; lean_object* v_res_1446_; 
v_level_boxed_1445_ = lean_unbox(v_level_1444_);
v_res_1446_ = l_Lean_MapDeclarationExtension_find_x3f(v_00_u03b1_1438_, v_inst_1439_, v_ext_1440_, v_env_1441_, v_declName_1442_, v_asyncMode_1443_, v_level_boxed_1445_);
lean_dec(v_asyncMode_1443_);
lean_dec_ref(v_env_1441_);
lean_dec_ref(v_ext_1440_);
lean_dec(v_inst_1439_);
return v_res_1446_;
}
}
LEAN_EXPORT uint8_t l_Lean_MapDeclarationExtension_contains___redArg(lean_object* v_ext_1447_, lean_object* v_env_1448_, lean_object* v_declName_1449_, lean_object* v_asyncMode_1450_){
_start:
{
lean_object* v___x_1451_; lean_object* v___x_1452_; 
v___x_1451_ = lean_box(1);
v___x_1452_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1448_, v_declName_1449_);
if (lean_obj_tag(v___x_1452_) == 0)
{
lean_object* v_toEnvExtension_1453_; uint8_t v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v_state_1457_; uint8_t v___x_1458_; 
v_toEnvExtension_1453_ = lean_ctor_get(v_ext_1447_, 0);
v___x_1454_ = 0;
v___x_1455_ = lean_obj_once(&l_Lean_MapDeclarationExtension_insert___redArg___closed__5, &l_Lean_MapDeclarationExtension_insert___redArg___closed__5_once, _init_l_Lean_MapDeclarationExtension_insert___redArg___closed__5);
lean_inc(v_declName_1449_);
v___x_1456_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1455_, v_toEnvExtension_1453_, v_env_1448_, v_asyncMode_1450_, v_declName_1449_, v___x_1454_);
v_state_1457_ = lean_ctor_get(v___x_1456_, 1);
lean_inc(v_state_1457_);
lean_dec(v___x_1456_);
v___x_1458_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_declName_1449_, v_state_1457_);
lean_dec(v_state_1457_);
lean_dec(v_declName_1449_);
return v___x_1458_;
}
else
{
lean_object* v_val_1459_; uint8_t v___x_1460_; lean_object* v___x_1461_; lean_object* v___x_1462_; 
v_val_1459_ = lean_ctor_get(v___x_1452_, 0);
lean_inc(v_val_1459_);
lean_dec_ref_known(v___x_1452_, 1);
v___x_1460_ = 0;
v___x_1461_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_1451_, v_ext_1447_, v_env_1448_, v_val_1459_, v___x_1460_);
lean_dec(v_val_1459_);
v___x_1462_ = l_Lean_findSortedByName_x3f___redArg(v___x_1461_, v_declName_1449_);
lean_dec(v_declName_1449_);
lean_dec_ref(v___x_1461_);
if (lean_obj_tag(v___x_1462_) == 0)
{
uint8_t v___x_1463_; 
v___x_1463_ = 0;
return v___x_1463_;
}
else
{
uint8_t v___x_1464_; 
lean_dec_ref_known(v___x_1462_, 1);
v___x_1464_ = 1;
return v___x_1464_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_contains___redArg___boxed(lean_object* v_ext_1465_, lean_object* v_env_1466_, lean_object* v_declName_1467_, lean_object* v_asyncMode_1468_){
_start:
{
uint8_t v_res_1469_; lean_object* v_r_1470_; 
v_res_1469_ = l_Lean_MapDeclarationExtension_contains___redArg(v_ext_1465_, v_env_1466_, v_declName_1467_, v_asyncMode_1468_);
lean_dec(v_asyncMode_1468_);
lean_dec_ref(v_env_1466_);
lean_dec_ref(v_ext_1465_);
v_r_1470_ = lean_box(v_res_1469_);
return v_r_1470_;
}
}
LEAN_EXPORT uint8_t l_Lean_MapDeclarationExtension_contains(lean_object* v_00_u03b1_1471_, lean_object* v_inst_1472_, lean_object* v_ext_1473_, lean_object* v_env_1474_, lean_object* v_declName_1475_, lean_object* v_asyncMode_1476_){
_start:
{
uint8_t v___x_1477_; 
v___x_1477_ = l_Lean_MapDeclarationExtension_contains___redArg(v_ext_1473_, v_env_1474_, v_declName_1475_, v_asyncMode_1476_);
return v___x_1477_;
}
}
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_contains___boxed(lean_object* v_00_u03b1_1478_, lean_object* v_inst_1479_, lean_object* v_ext_1480_, lean_object* v_env_1481_, lean_object* v_declName_1482_, lean_object* v_asyncMode_1483_){
_start:
{
uint8_t v_res_1484_; lean_object* v_r_1485_; 
v_res_1484_ = l_Lean_MapDeclarationExtension_contains(v_00_u03b1_1478_, v_inst_1479_, v_ext_1480_, v_env_1481_, v_declName_1482_, v_asyncMode_1483_);
lean_dec(v_asyncMode_1483_);
lean_dec_ref(v_env_1481_);
lean_dec_ref(v_ext_1480_);
lean_dec(v_inst_1479_);
v_r_1485_ = lean_box(v_res_1484_);
return v_r_1485_;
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
