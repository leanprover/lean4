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
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_add(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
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
extern lean_object* l_Lean_NameSet_empty;
uint8_t l_Lean_Name_quickLt(lean_object*, lean_object*);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* l_Lean_Name_quickLt___boxed(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Environment_logDeclChange(lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_Environment_allImportedModuleNames(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_NameSet_insert(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findSortedByNameCore_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findSortedByNameCore_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findSortedByNameCore_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findSortedByNameCore_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___at___00Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___at___00Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___at___00Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0_spec__1___redArg(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___at___00Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findSortedByName_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findSortedByName_x3f___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findSortedByName_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findSortedByName_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___at___00Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___at___00Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___at___00Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___at___00Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_mkTagDeclarationExtension_spec__0___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_mkTagDeclarationExtension_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_mkTagDeclarationExtension___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_quickLt___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_mkTagDeclarationExtension___lam__1___closed__0 = (const lean_object*)&l_Lean_mkTagDeclarationExtension___lam__1___closed__0_value;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_mkTagDeclarationExtension_spec__0(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_mkTagDeclarationExtension_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
if (!lean_is_scalar(v_x_131_))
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
else
{
lean_dec(v_addEntryFn_129_);
return v_x_130_;
}
}
}
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00Lean_SimplePersistentEnvExtension_replayOfFilter_spec__0___redArg(lean_object* v___x_136_, lean_object* v_a_137_, lean_object* v_a_138_){
_start:
{
if (!lean_is_scalar(v_a_137_))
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
else
{
lean_object* v___x_139_; 
lean_dec_ref(v___x_136_);
v___x_139_ = l_List_reverse___redArg(v_a_138_);
return v___x_139_;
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
if (!lean_is_scalar(v_exportEntriesFnEx_x3f_205_))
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
else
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
if (!lean_is_scalar(v_replay_x3f_304_))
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
else
{
lean_object* v___x_323_; 
v___x_323_ = lean_box(0);
v___y_318_ = v___x_323_;
goto v___jp_317_;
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
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___redArg(lean_object* v_key_568_, lean_object* v_entries_569_, lean_object* v_declName_570_, size_t v_lo_571_, size_t v_hi_572_){
_start:
{
size_t v___x_573_; size_t v___x_574_; size_t v_m_575_; lean_object* v_e_576_; lean_object* v___x_577_; uint8_t v___x_578_; 
v___x_573_ = lean_usize_add(v_lo_571_, v_hi_572_);
v___x_574_ = ((size_t)1ULL);
v_m_575_ = lean_usize_shift_right(v___x_573_, v___x_574_);
v_e_576_ = lean_array_uget_borrowed(v_entries_569_, v_m_575_);
lean_inc_ref(v_key_568_);
lean_inc(v_e_576_);
v___x_577_ = lean_apply_1(v_key_568_, v_e_576_);
v___x_578_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v___x_577_, v_declName_570_);
lean_dec(v___x_577_);
switch(v___x_578_)
{
case 0:
{
size_t v___x_579_; uint8_t v___x_580_; 
v___x_579_ = lean_usize_add(v_m_575_, v___x_574_);
v___x_580_ = lean_usize_dec_le(v___x_579_, v_hi_572_);
if (v___x_580_ == 0)
{
lean_object* v___x_581_; 
lean_dec_ref(v_key_568_);
v___x_581_ = lean_box(0);
return v___x_581_;
}
else
{
v_lo_571_ = v___x_579_;
goto _start;
}
}
case 1:
{
lean_object* v___x_583_; 
lean_dec_ref(v_key_568_);
lean_inc(v_e_576_);
v___x_583_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_583_, 0, v_e_576_);
return v___x_583_;
}
case 2:
{
uint8_t v___x_584_; 
v___x_584_ = lean_usize_dec_lt(v_lo_571_, v_m_575_);
if (v___x_584_ == 0)
{
lean_object* v___x_585_; 
lean_dec_ref(v_key_568_);
v___x_585_ = lean_box(0);
return v___x_585_;
}
else
{
size_t v___x_586_; 
v___x_586_ = lean_usize_sub(v_m_575_, v___x_574_);
v_hi_572_ = v___x_586_;
goto _start;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___redArg___boxed(lean_object* v_key_588_, lean_object* v_entries_589_, lean_object* v_declName_590_, lean_object* v_lo_591_, lean_object* v_hi_592_){
_start:
{
size_t v_lo_boxed_593_; size_t v_hi_boxed_594_; lean_object* v_res_595_; 
v_lo_boxed_593_ = lean_unbox_usize(v_lo_591_);
lean_dec(v_lo_591_);
v_hi_boxed_594_ = lean_unbox_usize(v_hi_592_);
lean_dec(v_hi_592_);
v_res_595_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___redArg(v_key_588_, v_entries_589_, v_declName_590_, v_lo_boxed_593_, v_hi_boxed_594_);
lean_dec(v_declName_590_);
lean_dec_ref(v_entries_589_);
return v_res_595_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize(lean_object* v_00_u03b1_596_, lean_object* v_key_597_, lean_object* v_entries_598_, lean_object* v_declName_599_, lean_object* v_hsize_600_, size_t v_lo_601_, size_t v_hi_602_, lean_object* v_hlo_603_, lean_object* v_hhi_604_){
_start:
{
lean_object* v___x_605_; 
v___x_605_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___redArg(v_key_597_, v_entries_598_, v_declName_599_, v_lo_601_, v_hi_602_);
return v___x_605_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___boxed(lean_object* v_00_u03b1_606_, lean_object* v_key_607_, lean_object* v_entries_608_, lean_object* v_declName_609_, lean_object* v_hsize_610_, lean_object* v_lo_611_, lean_object* v_hi_612_, lean_object* v_hlo_613_, lean_object* v_hhi_614_){
_start:
{
size_t v_lo_boxed_615_; size_t v_hi_boxed_616_; lean_object* v_res_617_; 
v_lo_boxed_615_ = lean_unbox_usize(v_lo_611_);
lean_dec(v_lo_611_);
v_hi_boxed_616_ = lean_unbox_usize(v_hi_612_);
lean_dec(v_hi_612_);
v_res_617_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize(v_00_u03b1_606_, v_key_607_, v_entries_608_, v_declName_609_, v_hsize_610_, v_lo_boxed_615_, v_hi_boxed_616_, v_hlo_613_, v_hhi_614_);
lean_dec(v_declName_609_);
lean_dec_ref(v_entries_608_);
return v_res_617_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___redArg(lean_object* v_key_618_, lean_object* v_entries_619_, lean_object* v_declName_620_, lean_object* v_lo_621_, lean_object* v_hi_622_){
_start:
{
lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v_m_625_; lean_object* v_e_626_; lean_object* v___x_627_; uint8_t v___x_628_; 
v___x_623_ = lean_nat_add(v_lo_621_, v_hi_622_);
v___x_624_ = lean_unsigned_to_nat(1u);
v_m_625_ = lean_nat_shiftr(v___x_623_, v___x_624_);
lean_dec(v___x_623_);
v_e_626_ = lean_array_fget_borrowed(v_entries_619_, v_m_625_);
lean_inc_ref(v_key_618_);
lean_inc(v_e_626_);
v___x_627_ = lean_apply_1(v_key_618_, v_e_626_);
v___x_628_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v___x_627_, v_declName_620_);
lean_dec(v___x_627_);
switch(v___x_628_)
{
case 0:
{
uint8_t v___x_629_; 
lean_dec(v_lo_621_);
v___x_629_ = lean_nat_dec_lt(v_m_625_, v_hi_622_);
if (v___x_629_ == 0)
{
lean_object* v___x_630_; 
lean_dec(v_m_625_);
lean_dec(v_hi_622_);
lean_dec_ref(v_key_618_);
v___x_630_ = lean_box(0);
return v___x_630_;
}
else
{
lean_object* v___x_631_; 
v___x_631_ = lean_nat_add(v_m_625_, v___x_624_);
lean_dec(v_m_625_);
v_lo_621_ = v___x_631_;
goto _start;
}
}
case 1:
{
lean_object* v___x_633_; 
lean_dec(v_m_625_);
lean_dec(v_hi_622_);
lean_dec(v_lo_621_);
lean_dec_ref(v_key_618_);
lean_inc(v_e_626_);
v___x_633_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_633_, 0, v_e_626_);
return v___x_633_;
}
case 2:
{
lean_object* v___x_634_; uint8_t v___x_635_; 
lean_dec(v_hi_622_);
v___x_634_ = lean_unsigned_to_nat(0u);
v___x_635_ = lean_nat_dec_eq(v_m_625_, v___x_634_);
if (v___x_635_ == 0)
{
lean_object* v___x_636_; uint8_t v___x_637_; 
v___x_636_ = lean_nat_sub(v_m_625_, v___x_624_);
lean_dec(v_m_625_);
v___x_637_ = lean_nat_dec_lt(v___x_636_, v_lo_621_);
if (v___x_637_ == 0)
{
v_hi_622_ = v___x_636_;
goto _start;
}
else
{
lean_object* v___x_639_; 
lean_dec(v___x_636_);
lean_dec(v_lo_621_);
lean_dec_ref(v_key_618_);
v___x_639_ = lean_box(0);
return v___x_639_;
}
}
else
{
lean_object* v___x_640_; 
lean_dec(v_m_625_);
lean_dec(v_lo_621_);
lean_dec_ref(v_key_618_);
v___x_640_ = lean_box(0);
return v___x_640_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___redArg___boxed(lean_object* v_key_641_, lean_object* v_entries_642_, lean_object* v_declName_643_, lean_object* v_lo_644_, lean_object* v_hi_645_){
_start:
{
lean_object* v_res_646_; 
v_res_646_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___redArg(v_key_641_, v_entries_642_, v_declName_643_, v_lo_644_, v_hi_645_);
lean_dec(v_declName_643_);
lean_dec_ref(v_entries_642_);
return v_res_646_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go(lean_object* v_00_u03b1_647_, lean_object* v_key_648_, lean_object* v_entries_649_, lean_object* v_declName_650_, lean_object* v_lo_651_, lean_object* v_hi_652_, lean_object* v_hlo_653_, lean_object* v_hhi_654_){
_start:
{
lean_object* v___x_655_; 
v___x_655_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___redArg(v_key_648_, v_entries_649_, v_declName_650_, v_lo_651_, v_hi_652_);
return v___x_655_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___boxed(lean_object* v_00_u03b1_656_, lean_object* v_key_657_, lean_object* v_entries_658_, lean_object* v_declName_659_, lean_object* v_lo_660_, lean_object* v_hi_661_, lean_object* v_hlo_662_, lean_object* v_hhi_663_){
_start:
{
lean_object* v_res_664_; 
v_res_664_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go(v_00_u03b1_656_, v_key_657_, v_entries_658_, v_declName_659_, v_lo_660_, v_hi_661_, v_hlo_662_, v_hhi_663_);
lean_dec(v_declName_659_);
lean_dec_ref(v_entries_658_);
return v_res_664_;
}
}
LEAN_EXPORT lean_object* l_Lean_findSortedByNameCore_x3f___redArg(lean_object* v_key_665_, lean_object* v_entries_666_, lean_object* v_declName_667_){
_start:
{
lean_object* v___x_668_; lean_object* v___x_669_; uint8_t v___x_670_; 
v___x_668_ = lean_unsigned_to_nat(0u);
v___x_669_ = lean_array_get_size(v_entries_666_);
v___x_670_ = lean_nat_dec_lt(v___x_668_, v___x_669_);
if (v___x_670_ == 0)
{
lean_object* v___x_671_; 
lean_dec_ref(v_key_665_);
v___x_671_ = lean_box(0);
return v___x_671_;
}
else
{
lean_object* v___x_672_; uint8_t v___x_673_; 
v___x_672_ = lean_unsigned_to_nat(2147483647u);
v___x_673_ = lean_nat_dec_lt(v___x_669_, v___x_672_);
if (v___x_673_ == 0)
{
lean_object* v___x_674_; lean_object* v___x_675_; lean_object* v___x_676_; 
v___x_674_ = lean_unsigned_to_nat(1u);
v___x_675_ = lean_nat_sub(v___x_669_, v___x_674_);
v___x_676_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___redArg(v_key_665_, v_entries_666_, v_declName_667_, v___x_668_, v___x_675_);
return v___x_676_;
}
else
{
size_t v___x_677_; lean_object* v___x_678_; lean_object* v___x_679_; size_t v___x_680_; lean_object* v___x_681_; 
v___x_677_ = ((size_t)0ULL);
v___x_678_ = lean_unsigned_to_nat(1u);
v___x_679_ = lean_nat_sub(v___x_669_, v___x_678_);
v___x_680_ = lean_usize_of_nat(v___x_679_);
lean_dec(v___x_679_);
v___x_681_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___redArg(v_key_665_, v_entries_666_, v_declName_667_, v___x_677_, v___x_680_);
return v___x_681_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_findSortedByNameCore_x3f___redArg___boxed(lean_object* v_key_682_, lean_object* v_entries_683_, lean_object* v_declName_684_){
_start:
{
lean_object* v_res_685_; 
v_res_685_ = l_Lean_findSortedByNameCore_x3f___redArg(v_key_682_, v_entries_683_, v_declName_684_);
lean_dec(v_declName_684_);
lean_dec_ref(v_entries_683_);
return v_res_685_;
}
}
LEAN_EXPORT lean_object* l_Lean_findSortedByNameCore_x3f(lean_object* v_00_u03b1_686_, lean_object* v_key_687_, lean_object* v_entries_688_, lean_object* v_declName_689_){
_start:
{
lean_object* v___x_690_; 
v___x_690_ = l_Lean_findSortedByNameCore_x3f___redArg(v_key_687_, v_entries_688_, v_declName_689_);
return v___x_690_;
}
}
LEAN_EXPORT lean_object* l_Lean_findSortedByNameCore_x3f___boxed(lean_object* v_00_u03b1_691_, lean_object* v_key_692_, lean_object* v_entries_693_, lean_object* v_declName_694_){
_start:
{
lean_object* v_res_695_; 
v_res_695_ = l_Lean_findSortedByNameCore_x3f(v_00_u03b1_691_, v_key_692_, v_entries_693_, v_declName_694_);
lean_dec(v_declName_694_);
lean_dec_ref(v_entries_693_);
return v_res_695_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___at___00Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0_spec__0___redArg(lean_object* v_entries_696_, lean_object* v_declName_697_, lean_object* v_lo_698_, lean_object* v_hi_699_){
_start:
{
lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v_m_702_; lean_object* v_e_703_; lean_object* v_fst_704_; uint8_t v___x_705_; 
v___x_700_ = lean_nat_add(v_lo_698_, v_hi_699_);
v___x_701_ = lean_unsigned_to_nat(1u);
v_m_702_ = lean_nat_shiftr(v___x_700_, v___x_701_);
lean_dec(v___x_700_);
v_e_703_ = lean_array_fget_borrowed(v_entries_696_, v_m_702_);
v_fst_704_ = lean_ctor_get(v_e_703_, 0);
v___x_705_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_fst_704_, v_declName_697_);
switch(v___x_705_)
{
case 0:
{
uint8_t v___x_706_; 
lean_dec(v_lo_698_);
v___x_706_ = lean_nat_dec_lt(v_m_702_, v_hi_699_);
if (v___x_706_ == 0)
{
lean_object* v___x_707_; 
lean_dec(v_m_702_);
lean_dec(v_hi_699_);
v___x_707_ = lean_box(0);
return v___x_707_;
}
else
{
lean_object* v___x_708_; 
v___x_708_ = lean_nat_add(v_m_702_, v___x_701_);
lean_dec(v_m_702_);
v_lo_698_ = v___x_708_;
goto _start;
}
}
case 1:
{
lean_object* v___x_710_; 
lean_dec(v_m_702_);
lean_dec(v_hi_699_);
lean_dec(v_lo_698_);
lean_inc(v_e_703_);
v___x_710_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_710_, 0, v_e_703_);
return v___x_710_;
}
case 2:
{
lean_object* v___x_711_; uint8_t v___x_712_; 
lean_dec(v_hi_699_);
v___x_711_ = lean_unsigned_to_nat(0u);
v___x_712_ = lean_nat_dec_eq(v_m_702_, v___x_711_);
if (v___x_712_ == 0)
{
lean_object* v___x_713_; uint8_t v___x_714_; 
v___x_713_ = lean_nat_sub(v_m_702_, v___x_701_);
lean_dec(v_m_702_);
v___x_714_ = lean_nat_dec_lt(v___x_713_, v_lo_698_);
if (v___x_714_ == 0)
{
v_hi_699_ = v___x_713_;
goto _start;
}
else
{
lean_object* v___x_716_; 
lean_dec(v___x_713_);
lean_dec(v_lo_698_);
v___x_716_ = lean_box(0);
return v___x_716_;
}
}
else
{
lean_object* v___x_717_; 
lean_dec(v_m_702_);
lean_dec(v_lo_698_);
v___x_717_ = lean_box(0);
return v___x_717_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___at___00Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_entries_718_, lean_object* v_declName_719_, lean_object* v_lo_720_, lean_object* v_hi_721_){
_start:
{
lean_object* v_res_722_; 
v_res_722_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___at___00Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0_spec__0___redArg(v_entries_718_, v_declName_719_, v_lo_720_, v_hi_721_);
lean_dec(v_declName_719_);
lean_dec_ref(v_entries_718_);
return v_res_722_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___at___00Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0_spec__1___redArg(lean_object* v_entries_723_, lean_object* v_declName_724_, size_t v_lo_725_, size_t v_hi_726_){
_start:
{
size_t v___x_727_; size_t v___x_728_; size_t v_m_729_; lean_object* v_e_730_; lean_object* v_fst_731_; uint8_t v___x_732_; 
v___x_727_ = lean_usize_add(v_lo_725_, v_hi_726_);
v___x_728_ = ((size_t)1ULL);
v_m_729_ = lean_usize_shift_right(v___x_727_, v___x_728_);
v_e_730_ = lean_array_uget_borrowed(v_entries_723_, v_m_729_);
v_fst_731_ = lean_ctor_get(v_e_730_, 0);
v___x_732_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_fst_731_, v_declName_724_);
switch(v___x_732_)
{
case 0:
{
size_t v___x_733_; uint8_t v___x_734_; 
v___x_733_ = lean_usize_add(v_m_729_, v___x_728_);
v___x_734_ = lean_usize_dec_le(v___x_733_, v_hi_726_);
if (v___x_734_ == 0)
{
lean_object* v___x_735_; 
v___x_735_ = lean_box(0);
return v___x_735_;
}
else
{
v_lo_725_ = v___x_733_;
goto _start;
}
}
case 1:
{
lean_object* v___x_737_; 
lean_inc(v_e_730_);
v___x_737_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_737_, 0, v_e_730_);
return v___x_737_;
}
case 2:
{
uint8_t v___x_738_; 
v___x_738_ = lean_usize_dec_lt(v_lo_725_, v_m_729_);
if (v___x_738_ == 0)
{
lean_object* v___x_739_; 
v___x_739_ = lean_box(0);
return v___x_739_;
}
else
{
size_t v___x_740_; 
v___x_740_ = lean_usize_sub(v_m_729_, v___x_728_);
v_hi_726_ = v___x_740_;
goto _start;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___at___00Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0_spec__1___redArg___boxed(lean_object* v_entries_742_, lean_object* v_declName_743_, lean_object* v_lo_744_, lean_object* v_hi_745_){
_start:
{
size_t v_lo_boxed_746_; size_t v_hi_boxed_747_; lean_object* v_res_748_; 
v_lo_boxed_746_ = lean_unbox_usize(v_lo_744_);
lean_dec(v_lo_744_);
v_hi_boxed_747_ = lean_unbox_usize(v_hi_745_);
lean_dec(v_hi_745_);
v_res_748_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___at___00Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0_spec__1___redArg(v_entries_742_, v_declName_743_, v_lo_boxed_746_, v_hi_boxed_747_);
lean_dec(v_declName_743_);
lean_dec_ref(v_entries_742_);
return v_res_748_;
}
}
LEAN_EXPORT lean_object* l_Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0___redArg(lean_object* v_entries_749_, lean_object* v_declName_750_){
_start:
{
lean_object* v___x_751_; lean_object* v___x_752_; uint8_t v___x_753_; 
v___x_751_ = lean_unsigned_to_nat(0u);
v___x_752_ = lean_array_get_size(v_entries_749_);
v___x_753_ = lean_nat_dec_lt(v___x_751_, v___x_752_);
if (v___x_753_ == 0)
{
lean_object* v___x_754_; 
v___x_754_ = lean_box(0);
return v___x_754_;
}
else
{
lean_object* v___x_755_; uint8_t v___x_756_; 
v___x_755_ = lean_unsigned_to_nat(2147483647u);
v___x_756_ = lean_nat_dec_lt(v___x_752_, v___x_755_);
if (v___x_756_ == 0)
{
lean_object* v___x_757_; lean_object* v___x_758_; lean_object* v___x_759_; 
v___x_757_ = lean_unsigned_to_nat(1u);
v___x_758_ = lean_nat_sub(v___x_752_, v___x_757_);
v___x_759_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___at___00Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0_spec__0___redArg(v_entries_749_, v_declName_750_, v___x_751_, v___x_758_);
return v___x_759_;
}
else
{
size_t v___x_760_; lean_object* v___x_761_; lean_object* v___x_762_; size_t v___x_763_; lean_object* v___x_764_; 
v___x_760_ = ((size_t)0ULL);
v___x_761_ = lean_unsigned_to_nat(1u);
v___x_762_ = lean_nat_sub(v___x_752_, v___x_761_);
v___x_763_ = lean_usize_of_nat(v___x_762_);
lean_dec(v___x_762_);
v___x_764_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___at___00Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0_spec__1___redArg(v_entries_749_, v_declName_750_, v___x_760_, v___x_763_);
return v___x_764_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0___redArg___boxed(lean_object* v_entries_765_, lean_object* v_declName_766_){
_start:
{
lean_object* v_res_767_; 
v_res_767_ = l_Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0___redArg(v_entries_765_, v_declName_766_);
lean_dec(v_declName_766_);
lean_dec_ref(v_entries_765_);
return v_res_767_;
}
}
LEAN_EXPORT lean_object* l_Lean_findSortedByName_x3f___redArg(lean_object* v_entries_768_, lean_object* v_declName_769_){
_start:
{
lean_object* v___x_770_; 
v___x_770_ = l_Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0___redArg(v_entries_768_, v_declName_769_);
return v___x_770_;
}
}
LEAN_EXPORT lean_object* l_Lean_findSortedByName_x3f___redArg___boxed(lean_object* v_entries_771_, lean_object* v_declName_772_){
_start:
{
lean_object* v_res_773_; 
v_res_773_ = l_Lean_findSortedByName_x3f___redArg(v_entries_771_, v_declName_772_);
lean_dec(v_declName_772_);
lean_dec_ref(v_entries_771_);
return v_res_773_;
}
}
LEAN_EXPORT lean_object* l_Lean_findSortedByName_x3f(lean_object* v_00_u03b1_774_, lean_object* v_entries_775_, lean_object* v_declName_776_){
_start:
{
lean_object* v___x_777_; 
v___x_777_ = l_Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0___redArg(v_entries_775_, v_declName_776_);
return v___x_777_;
}
}
LEAN_EXPORT lean_object* l_Lean_findSortedByName_x3f___boxed(lean_object* v_00_u03b1_778_, lean_object* v_entries_779_, lean_object* v_declName_780_){
_start:
{
lean_object* v_res_781_; 
v_res_781_ = l_Lean_findSortedByName_x3f(v_00_u03b1_778_, v_entries_779_, v_declName_780_);
lean_dec(v_declName_780_);
lean_dec_ref(v_entries_779_);
return v_res_781_;
}
}
LEAN_EXPORT lean_object* l_Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0(lean_object* v_00_u03b1_782_, lean_object* v_entries_783_, lean_object* v_declName_784_){
_start:
{
lean_object* v___x_785_; 
v___x_785_ = l_Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0___redArg(v_entries_783_, v_declName_784_);
return v___x_785_;
}
}
LEAN_EXPORT lean_object* l_Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0___boxed(lean_object* v_00_u03b1_786_, lean_object* v_entries_787_, lean_object* v_declName_788_){
_start:
{
lean_object* v_res_789_; 
v_res_789_ = l_Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0(v_00_u03b1_786_, v_entries_787_, v_declName_788_);
lean_dec(v_declName_788_);
lean_dec_ref(v_entries_787_);
return v_res_789_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___at___00Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0_spec__0(lean_object* v_00_u03b1_790_, lean_object* v_entries_791_, lean_object* v_declName_792_, lean_object* v_lo_793_, lean_object* v_hi_794_, lean_object* v_hlo_795_, lean_object* v_hhi_796_){
_start:
{
lean_object* v___x_797_; 
v___x_797_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___at___00Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0_spec__0___redArg(v_entries_791_, v_declName_792_, v_lo_793_, v_hi_794_);
return v___x_797_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___at___00Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b1_798_, lean_object* v_entries_799_, lean_object* v_declName_800_, lean_object* v_lo_801_, lean_object* v_hi_802_, lean_object* v_hlo_803_, lean_object* v_hhi_804_){
_start:
{
lean_object* v_res_805_; 
v_res_805_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___at___00Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0_spec__0(v_00_u03b1_798_, v_entries_799_, v_declName_800_, v_lo_801_, v_hi_802_, v_hlo_803_, v_hhi_804_);
lean_dec(v_declName_800_);
lean_dec_ref(v_entries_799_);
return v_res_805_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___at___00Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0_spec__1(lean_object* v_00_u03b1_806_, lean_object* v_entries_807_, lean_object* v_declName_808_, lean_object* v_hsize_809_, size_t v_lo_810_, size_t v_hi_811_, lean_object* v_hlo_812_, lean_object* v_hhi_813_){
_start:
{
lean_object* v___x_814_; 
v___x_814_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___at___00Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0_spec__1___redArg(v_entries_807_, v_declName_808_, v_lo_810_, v_hi_811_);
return v___x_814_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___at___00Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0_spec__1___boxed(lean_object* v_00_u03b1_815_, lean_object* v_entries_816_, lean_object* v_declName_817_, lean_object* v_hsize_818_, lean_object* v_lo_819_, lean_object* v_hi_820_, lean_object* v_hlo_821_, lean_object* v_hhi_822_){
_start:
{
size_t v_lo_boxed_823_; size_t v_hi_boxed_824_; lean_object* v_res_825_; 
v_lo_boxed_823_ = lean_unbox_usize(v_lo_819_);
lean_dec(v_lo_819_);
v_hi_boxed_824_ = lean_unbox_usize(v_hi_820_);
lean_dec(v_hi_820_);
v_res_825_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___at___00Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0_spec__1(v_00_u03b1_815_, v_entries_816_, v_declName_817_, v_hsize_818_, v_lo_boxed_823_, v_hi_boxed_824_, v_hlo_821_, v_hhi_822_);
lean_dec(v_declName_817_);
lean_dec_ref(v_entries_816_);
return v_res_825_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findByName_x3f_go___redArg(lean_object* v_entries_826_, lean_object* v_declName_827_, lean_object* v_i_828_){
_start:
{
lean_object* v___x_829_; uint8_t v___x_830_; 
v___x_829_ = lean_array_get_size(v_entries_826_);
v___x_830_ = lean_nat_dec_lt(v_i_828_, v___x_829_);
if (v___x_830_ == 0)
{
lean_object* v___x_831_; 
lean_dec(v_i_828_);
v___x_831_ = lean_box(0);
return v___x_831_;
}
else
{
lean_object* v_e_832_; lean_object* v_fst_833_; uint8_t v___x_834_; 
v_e_832_ = lean_array_fget_borrowed(v_entries_826_, v_i_828_);
v_fst_833_ = lean_ctor_get(v_e_832_, 0);
v___x_834_ = lean_name_eq(v_fst_833_, v_declName_827_);
if (v___x_834_ == 0)
{
lean_object* v___x_835_; lean_object* v___x_836_; 
v___x_835_ = lean_unsigned_to_nat(1u);
v___x_836_ = lean_nat_add(v_i_828_, v___x_835_);
lean_dec(v_i_828_);
v_i_828_ = v___x_836_;
goto _start;
}
else
{
lean_object* v___x_838_; 
lean_dec(v_i_828_);
lean_inc(v_e_832_);
v___x_838_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_838_, 0, v_e_832_);
return v___x_838_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findByName_x3f_go___redArg___boxed(lean_object* v_entries_839_, lean_object* v_declName_840_, lean_object* v_i_841_){
_start:
{
lean_object* v_res_842_; 
v_res_842_ = l___private_Lean_EnvExtension_0__Lean_findByName_x3f_go___redArg(v_entries_839_, v_declName_840_, v_i_841_);
lean_dec(v_declName_840_);
lean_dec_ref(v_entries_839_);
return v_res_842_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findByName_x3f_go(lean_object* v_00_u03b1_843_, lean_object* v_entries_844_, lean_object* v_declName_845_, lean_object* v_i_846_){
_start:
{
lean_object* v___x_847_; 
v___x_847_ = l___private_Lean_EnvExtension_0__Lean_findByName_x3f_go___redArg(v_entries_844_, v_declName_845_, v_i_846_);
return v___x_847_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findByName_x3f_go___boxed(lean_object* v_00_u03b1_848_, lean_object* v_entries_849_, lean_object* v_declName_850_, lean_object* v_i_851_){
_start:
{
lean_object* v_res_852_; 
v_res_852_ = l___private_Lean_EnvExtension_0__Lean_findByName_x3f_go(v_00_u03b1_848_, v_entries_849_, v_declName_850_, v_i_851_);
lean_dec(v_declName_850_);
lean_dec_ref(v_entries_849_);
return v_res_852_;
}
}
LEAN_EXPORT lean_object* l_Lean_findByName_x3f___redArg(lean_object* v_entries_853_, lean_object* v_declName_854_){
_start:
{
lean_object* v___x_855_; lean_object* v___x_856_; 
v___x_855_ = lean_unsigned_to_nat(0u);
v___x_856_ = l___private_Lean_EnvExtension_0__Lean_findByName_x3f_go___redArg(v_entries_853_, v_declName_854_, v___x_855_);
return v___x_856_;
}
}
LEAN_EXPORT lean_object* l_Lean_findByName_x3f___redArg___boxed(lean_object* v_entries_857_, lean_object* v_declName_858_){
_start:
{
lean_object* v_res_859_; 
v_res_859_ = l_Lean_findByName_x3f___redArg(v_entries_857_, v_declName_858_);
lean_dec(v_declName_858_);
lean_dec_ref(v_entries_857_);
return v_res_859_;
}
}
LEAN_EXPORT lean_object* l_Lean_findByName_x3f(lean_object* v_00_u03b1_860_, lean_object* v_entries_861_, lean_object* v_declName_862_){
_start:
{
lean_object* v___x_863_; 
v___x_863_ = l_Lean_findByName_x3f___redArg(v_entries_861_, v_declName_862_);
return v___x_863_;
}
}
LEAN_EXPORT lean_object* l_Lean_findByName_x3f___boxed(lean_object* v_00_u03b1_864_, lean_object* v_entries_865_, lean_object* v_declName_866_){
_start:
{
lean_object* v_res_867_; 
v_res_867_ = l_Lean_findByName_x3f(v_00_u03b1_864_, v_entries_865_, v_declName_866_);
lean_dec(v_declName_866_);
lean_dec_ref(v_entries_865_);
return v_res_867_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_EnvExtension_0__Lean_containsSortedName_goUSize___redArg(lean_object* v_names_868_, lean_object* v_declName_869_, size_t v_lo_870_, size_t v_hi_871_){
_start:
{
size_t v___x_872_; size_t v___x_873_; size_t v_m_874_; lean_object* v___x_875_; uint8_t v___x_876_; 
v___x_872_ = lean_usize_add(v_lo_870_, v_hi_871_);
v___x_873_ = ((size_t)1ULL);
v_m_874_ = lean_usize_shift_right(v___x_872_, v___x_873_);
v___x_875_ = lean_array_uget_borrowed(v_names_868_, v_m_874_);
v___x_876_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v___x_875_, v_declName_869_);
switch(v___x_876_)
{
case 0:
{
size_t v___x_877_; uint8_t v___x_878_; 
v___x_877_ = lean_usize_add(v_m_874_, v___x_873_);
v___x_878_ = lean_usize_dec_le(v___x_877_, v_hi_871_);
if (v___x_878_ == 0)
{
return v___x_878_;
}
else
{
v_lo_870_ = v___x_877_;
goto _start;
}
}
case 1:
{
uint8_t v___x_880_; 
v___x_880_ = 1;
return v___x_880_;
}
case 2:
{
uint8_t v___x_881_; 
v___x_881_ = lean_usize_dec_lt(v_lo_870_, v_m_874_);
if (v___x_881_ == 0)
{
return v___x_881_;
}
else
{
size_t v___x_882_; 
v___x_882_ = lean_usize_sub(v_m_874_, v___x_873_);
v_hi_871_ = v___x_882_;
goto _start;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_containsSortedName_goUSize___redArg___boxed(lean_object* v_names_884_, lean_object* v_declName_885_, lean_object* v_lo_886_, lean_object* v_hi_887_){
_start:
{
size_t v_lo_boxed_888_; size_t v_hi_boxed_889_; uint8_t v_res_890_; lean_object* v_r_891_; 
v_lo_boxed_888_ = lean_unbox_usize(v_lo_886_);
lean_dec(v_lo_886_);
v_hi_boxed_889_ = lean_unbox_usize(v_hi_887_);
lean_dec(v_hi_887_);
v_res_890_ = l___private_Lean_EnvExtension_0__Lean_containsSortedName_goUSize___redArg(v_names_884_, v_declName_885_, v_lo_boxed_888_, v_hi_boxed_889_);
lean_dec(v_declName_885_);
lean_dec_ref(v_names_884_);
v_r_891_ = lean_box(v_res_890_);
return v_r_891_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_EnvExtension_0__Lean_containsSortedName_goUSize(lean_object* v_names_892_, lean_object* v_declName_893_, lean_object* v_hsize_894_, size_t v_lo_895_, size_t v_hi_896_, lean_object* v_hlo_897_, lean_object* v_hhi_898_){
_start:
{
uint8_t v___x_899_; 
v___x_899_ = l___private_Lean_EnvExtension_0__Lean_containsSortedName_goUSize___redArg(v_names_892_, v_declName_893_, v_lo_895_, v_hi_896_);
return v___x_899_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_containsSortedName_goUSize___boxed(lean_object* v_names_900_, lean_object* v_declName_901_, lean_object* v_hsize_902_, lean_object* v_lo_903_, lean_object* v_hi_904_, lean_object* v_hlo_905_, lean_object* v_hhi_906_){
_start:
{
size_t v_lo_boxed_907_; size_t v_hi_boxed_908_; uint8_t v_res_909_; lean_object* v_r_910_; 
v_lo_boxed_907_ = lean_unbox_usize(v_lo_903_);
lean_dec(v_lo_903_);
v_hi_boxed_908_ = lean_unbox_usize(v_hi_904_);
lean_dec(v_hi_904_);
v_res_909_ = l___private_Lean_EnvExtension_0__Lean_containsSortedName_goUSize(v_names_900_, v_declName_901_, v_hsize_902_, v_lo_boxed_907_, v_hi_boxed_908_, v_hlo_905_, v_hhi_906_);
lean_dec(v_declName_901_);
lean_dec_ref(v_names_900_);
v_r_910_ = lean_box(v_res_909_);
return v_r_910_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_EnvExtension_0__Lean_containsSortedName_go___redArg(lean_object* v_names_911_, lean_object* v_declName_912_, lean_object* v_lo_913_, lean_object* v_hi_914_){
_start:
{
lean_object* v___x_915_; lean_object* v___x_916_; lean_object* v_m_917_; lean_object* v___x_918_; uint8_t v___x_919_; 
v___x_915_ = lean_nat_add(v_lo_913_, v_hi_914_);
v___x_916_ = lean_unsigned_to_nat(1u);
v_m_917_ = lean_nat_shiftr(v___x_915_, v___x_916_);
lean_dec(v___x_915_);
v___x_918_ = lean_array_fget_borrowed(v_names_911_, v_m_917_);
v___x_919_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v___x_918_, v_declName_912_);
switch(v___x_919_)
{
case 0:
{
uint8_t v___x_920_; 
lean_dec(v_lo_913_);
v___x_920_ = lean_nat_dec_lt(v_m_917_, v_hi_914_);
if (v___x_920_ == 0)
{
lean_dec(v_m_917_);
lean_dec(v_hi_914_);
return v___x_920_;
}
else
{
lean_object* v___x_921_; 
v___x_921_ = lean_nat_add(v_m_917_, v___x_916_);
lean_dec(v_m_917_);
v_lo_913_ = v___x_921_;
goto _start;
}
}
case 1:
{
uint8_t v___x_923_; 
lean_dec(v_m_917_);
lean_dec(v_hi_914_);
lean_dec(v_lo_913_);
v___x_923_ = 1;
return v___x_923_;
}
case 2:
{
lean_object* v___x_924_; uint8_t v___x_925_; 
lean_dec(v_hi_914_);
v___x_924_ = lean_unsigned_to_nat(0u);
v___x_925_ = lean_nat_dec_eq(v_m_917_, v___x_924_);
if (v___x_925_ == 0)
{
lean_object* v___x_926_; uint8_t v___x_927_; 
v___x_926_ = lean_nat_sub(v_m_917_, v___x_916_);
lean_dec(v_m_917_);
v___x_927_ = lean_nat_dec_lt(v___x_926_, v_lo_913_);
if (v___x_927_ == 0)
{
v_hi_914_ = v___x_926_;
goto _start;
}
else
{
lean_dec(v___x_926_);
lean_dec(v_lo_913_);
return v___x_925_;
}
}
else
{
uint8_t v___x_929_; 
lean_dec(v_m_917_);
lean_dec(v_lo_913_);
v___x_929_ = 0;
return v___x_929_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_containsSortedName_go___redArg___boxed(lean_object* v_names_930_, lean_object* v_declName_931_, lean_object* v_lo_932_, lean_object* v_hi_933_){
_start:
{
uint8_t v_res_934_; lean_object* v_r_935_; 
v_res_934_ = l___private_Lean_EnvExtension_0__Lean_containsSortedName_go___redArg(v_names_930_, v_declName_931_, v_lo_932_, v_hi_933_);
lean_dec(v_declName_931_);
lean_dec_ref(v_names_930_);
v_r_935_ = lean_box(v_res_934_);
return v_r_935_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_EnvExtension_0__Lean_containsSortedName_go(lean_object* v_names_936_, lean_object* v_declName_937_, lean_object* v_lo_938_, lean_object* v_hi_939_, lean_object* v_hlo_940_, lean_object* v_hhi_941_){
_start:
{
uint8_t v___x_942_; 
v___x_942_ = l___private_Lean_EnvExtension_0__Lean_containsSortedName_go___redArg(v_names_936_, v_declName_937_, v_lo_938_, v_hi_939_);
return v___x_942_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_containsSortedName_go___boxed(lean_object* v_names_943_, lean_object* v_declName_944_, lean_object* v_lo_945_, lean_object* v_hi_946_, lean_object* v_hlo_947_, lean_object* v_hhi_948_){
_start:
{
uint8_t v_res_949_; lean_object* v_r_950_; 
v_res_949_ = l___private_Lean_EnvExtension_0__Lean_containsSortedName_go(v_names_943_, v_declName_944_, v_lo_945_, v_hi_946_, v_hlo_947_, v_hhi_948_);
lean_dec(v_declName_944_);
lean_dec_ref(v_names_943_);
v_r_950_ = lean_box(v_res_949_);
return v_r_950_;
}
}
LEAN_EXPORT uint8_t l_Lean_containsSortedName(lean_object* v_names_951_, lean_object* v_declName_952_){
_start:
{
lean_object* v___x_953_; lean_object* v___x_954_; uint8_t v___x_955_; 
v___x_953_ = lean_unsigned_to_nat(0u);
v___x_954_ = lean_array_get_size(v_names_951_);
v___x_955_ = lean_nat_dec_lt(v___x_953_, v___x_954_);
if (v___x_955_ == 0)
{
return v___x_955_;
}
else
{
lean_object* v___x_956_; uint8_t v___x_957_; 
v___x_956_ = lean_unsigned_to_nat(2147483647u);
v___x_957_ = lean_nat_dec_lt(v___x_954_, v___x_956_);
if (v___x_957_ == 0)
{
lean_object* v___x_958_; lean_object* v___x_959_; uint8_t v___x_960_; 
v___x_958_ = lean_unsigned_to_nat(1u);
v___x_959_ = lean_nat_sub(v___x_954_, v___x_958_);
v___x_960_ = l___private_Lean_EnvExtension_0__Lean_containsSortedName_go___redArg(v_names_951_, v_declName_952_, v___x_953_, v___x_959_);
return v___x_960_;
}
else
{
size_t v___x_961_; lean_object* v___x_962_; lean_object* v___x_963_; size_t v___x_964_; uint8_t v___x_965_; 
v___x_961_ = ((size_t)0ULL);
v___x_962_ = lean_unsigned_to_nat(1u);
v___x_963_ = lean_nat_sub(v___x_954_, v___x_962_);
v___x_964_ = lean_usize_of_nat(v___x_963_);
lean_dec(v___x_963_);
v___x_965_ = l___private_Lean_EnvExtension_0__Lean_containsSortedName_goUSize___redArg(v_names_951_, v_declName_952_, v___x_961_, v___x_964_);
return v___x_965_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_containsSortedName___boxed(lean_object* v_names_966_, lean_object* v_declName_967_){
_start:
{
uint8_t v_res_968_; lean_object* v_r_969_; 
v_res_968_ = l_Lean_containsSortedName(v_names_966_, v_declName_967_);
lean_dec(v_declName_967_);
lean_dec_ref(v_names_966_);
v_r_969_ = lean_box(v_res_968_);
return v_r_969_;
}
}
static lean_object* _init_l_Lean_mkTagDeclarationExtension___auto__1(void){
_start:
{
lean_object* v___x_970_; 
v___x_970_ = lean_obj_once(&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__28, &l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__28_once, _init_l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__28);
return v___x_970_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkTagDeclarationExtension___lam__0(lean_object* v_x_971_){
_start:
{
lean_object* v___x_972_; 
v___x_972_ = l_Lean_NameSet_empty;
return v___x_972_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkTagDeclarationExtension___lam__0___boxed(lean_object* v_x_973_){
_start:
{
lean_object* v_res_974_; 
v_res_974_ = l_Lean_mkTagDeclarationExtension___lam__0(v_x_973_);
lean_dec_ref(v_x_973_);
return v_res_974_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_mkTagDeclarationExtension_spec__0___redArg(lean_object* v_as_975_, size_t v_lo_976_, size_t v_hi_977_, size_t v_i_978_, size_t v_k_979_){
_start:
{
lean_object* v___y_981_; uint8_t v___x_993_; 
v___x_993_ = lean_usize_dec_lt(v_k_979_, v_hi_977_);
if (v___x_993_ == 0)
{
uint8_t v___x_994_; 
v___x_994_ = lean_usize_dec_eq(v_lo_976_, v_hi_977_);
if (v___x_994_ == 0)
{
lean_object* v_as_995_; uint8_t v___x_996_; 
v_as_995_ = lean_array_uswap(v_as_975_, v_i_978_, v_hi_977_);
v___x_996_ = lean_usize_dec_le(v_hi_977_, v_i_978_);
if (v___x_996_ == 0)
{
lean_object* v___x_997_; size_t v___x_998_; size_t v___x_999_; 
v___x_997_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_mkTagDeclarationExtension_spec__0___redArg(v_as_995_, v_lo_976_, v_i_978_, v_lo_976_, v_lo_976_);
v___x_998_ = ((size_t)1ULL);
v___x_999_ = lean_usize_add(v_i_978_, v___x_998_);
v_as_975_ = v___x_997_;
v_lo_976_ = v___x_999_;
v_i_978_ = v___x_999_;
v_k_979_ = v___x_999_;
goto _start;
}
else
{
return v_as_995_;
}
}
else
{
return v_as_975_;
}
}
else
{
uint8_t v___x_1001_; 
v___x_1001_ = lean_usize_dec_eq(v_k_979_, v_lo_976_);
if (v___x_1001_ == 0)
{
v___y_981_ = v_as_975_;
goto v___jp_980_;
}
else
{
size_t v___x_1002_; size_t v___x_1003_; size_t v___x_1004_; size_t v_mid_1005_; lean_object* v___y_1007_; lean_object* v___y_1013_; lean_object* v___x_1018_; lean_object* v___x_1019_; uint8_t v___x_1020_; 
v___x_1002_ = lean_usize_sub(v_hi_977_, v_lo_976_);
v___x_1003_ = ((size_t)1ULL);
v___x_1004_ = lean_usize_shift_right(v___x_1002_, v___x_1003_);
v_mid_1005_ = lean_usize_add(v_lo_976_, v___x_1004_);
v___x_1018_ = lean_array_uget_borrowed(v_as_975_, v_mid_1005_);
v___x_1019_ = lean_array_uget_borrowed(v_as_975_, v_lo_976_);
v___x_1020_ = l_Lean_Name_quickLt(v___x_1018_, v___x_1019_);
if (v___x_1020_ == 0)
{
v___y_1013_ = v_as_975_;
goto v___jp_1012_;
}
else
{
lean_object* v___x_1021_; 
v___x_1021_ = lean_array_uswap(v_as_975_, v_lo_976_, v_mid_1005_);
v___y_1013_ = v___x_1021_;
goto v___jp_1012_;
}
v___jp_1006_:
{
lean_object* v___x_1008_; lean_object* v___x_1009_; uint8_t v___x_1010_; 
v___x_1008_ = lean_array_uget_borrowed(v___y_1007_, v_mid_1005_);
v___x_1009_ = lean_array_uget_borrowed(v___y_1007_, v_hi_977_);
v___x_1010_ = l_Lean_Name_quickLt(v___x_1008_, v___x_1009_);
if (v___x_1010_ == 0)
{
v___y_981_ = v___y_1007_;
goto v___jp_980_;
}
else
{
lean_object* v___x_1011_; 
v___x_1011_ = lean_array_uswap(v___y_1007_, v_mid_1005_, v_hi_977_);
v___y_981_ = v___x_1011_;
goto v___jp_980_;
}
}
v___jp_1012_:
{
lean_object* v___x_1014_; lean_object* v___x_1015_; uint8_t v___x_1016_; 
v___x_1014_ = lean_array_uget_borrowed(v___y_1013_, v_hi_977_);
v___x_1015_ = lean_array_uget_borrowed(v___y_1013_, v_lo_976_);
v___x_1016_ = l_Lean_Name_quickLt(v___x_1014_, v___x_1015_);
if (v___x_1016_ == 0)
{
v___y_1007_ = v___y_1013_;
goto v___jp_1006_;
}
else
{
lean_object* v___x_1017_; 
v___x_1017_ = lean_array_uswap(v___y_1013_, v_lo_976_, v_hi_977_);
v___y_1007_ = v___x_1017_;
goto v___jp_1006_;
}
}
}
}
v___jp_980_:
{
lean_object* v___x_982_; lean_object* v___x_983_; uint8_t v___x_984_; 
v___x_982_ = lean_array_uget_borrowed(v___y_981_, v_k_979_);
v___x_983_ = lean_array_uget_borrowed(v___y_981_, v_hi_977_);
v___x_984_ = l_Lean_Name_quickLt(v___x_982_, v___x_983_);
if (v___x_984_ == 0)
{
size_t v___x_985_; size_t v___x_986_; 
v___x_985_ = ((size_t)1ULL);
v___x_986_ = lean_usize_add(v_k_979_, v___x_985_);
v_as_975_ = v___y_981_;
v_k_979_ = v___x_986_;
goto _start;
}
else
{
lean_object* v___x_988_; size_t v___x_989_; size_t v___x_990_; size_t v___x_991_; 
v___x_988_ = lean_array_uswap(v___y_981_, v_i_978_, v_k_979_);
v___x_989_ = ((size_t)1ULL);
v___x_990_ = lean_usize_add(v_i_978_, v___x_989_);
v___x_991_ = lean_usize_add(v_k_979_, v___x_989_);
v_as_975_ = v___x_988_;
v_i_978_ = v___x_990_;
v_k_979_ = v___x_991_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_mkTagDeclarationExtension_spec__0___redArg___boxed(lean_object* v_as_1022_, lean_object* v_lo_1023_, lean_object* v_hi_1024_, lean_object* v_i_1025_, lean_object* v_k_1026_){
_start:
{
size_t v_lo_boxed_1027_; size_t v_hi_boxed_1028_; size_t v_i_boxed_1029_; size_t v_k_boxed_1030_; lean_object* v_res_1031_; 
v_lo_boxed_1027_ = lean_unbox_usize(v_lo_1023_);
lean_dec(v_lo_1023_);
v_hi_boxed_1028_ = lean_unbox_usize(v_hi_1024_);
lean_dec(v_hi_1024_);
v_i_boxed_1029_ = lean_unbox_usize(v_i_1025_);
lean_dec(v_i_1025_);
v_k_boxed_1030_ = lean_unbox_usize(v_k_1026_);
lean_dec(v_k_1026_);
v_res_1031_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_mkTagDeclarationExtension_spec__0___redArg(v_as_1022_, v_lo_boxed_1027_, v_hi_boxed_1028_, v_i_boxed_1029_, v_k_boxed_1030_);
return v_res_1031_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkTagDeclarationExtension___lam__1(lean_object* v_es_1033_){
_start:
{
lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; uint8_t v___x_1037_; 
v___x_1034_ = lean_array_mk(v_es_1033_);
v___x_1035_ = lean_array_get_size(v___x_1034_);
v___x_1036_ = lean_unsigned_to_nat(0u);
v___x_1037_ = lean_nat_dec_eq(v___x_1035_, v___x_1036_);
if (v___x_1037_ == 0)
{
lean_object* v___x_1038_; lean_object* v___y_1040_; lean_object* v___y_1041_; lean_object* v___x_1049_; lean_object* v___x_1050_; lean_object* v___y_1052_; uint8_t v___x_1054_; 
v___x_1038_ = ((lean_object*)(l_Lean_mkTagDeclarationExtension___lam__1___closed__0));
v___x_1049_ = lean_unsigned_to_nat(1u);
v___x_1050_ = lean_nat_sub(v___x_1035_, v___x_1049_);
v___x_1054_ = lean_nat_dec_le(v___x_1036_, v___x_1050_);
if (v___x_1054_ == 0)
{
lean_inc(v___x_1050_);
v___y_1052_ = v___x_1050_;
goto v___jp_1051_;
}
else
{
v___y_1052_ = v___x_1036_;
goto v___jp_1051_;
}
v___jp_1039_:
{
size_t v___x_1042_; lean_object* v___x_1043_; uint8_t v___x_1044_; 
v___x_1042_ = lean_usize_of_nat(v___x_1035_);
v___x_1043_ = lean_usize_to_nat(v___x_1042_);
v___x_1044_ = lean_nat_dec_eq(v___x_1043_, v___x_1035_);
lean_dec(v___x_1043_);
if (v___x_1044_ == 0)
{
lean_object* v___x_1045_; 
v___x_1045_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___x_1038_, v___x_1035_, v___x_1034_, v___y_1040_, v___y_1041_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_1041_);
return v___x_1045_;
}
else
{
size_t v_lo_1046_; size_t v_hi_1047_; lean_object* v___x_1048_; 
v_lo_1046_ = lean_usize_of_nat(v___y_1040_);
lean_dec(v___y_1040_);
v_hi_1047_ = lean_usize_of_nat(v___y_1041_);
lean_dec(v___y_1041_);
v___x_1048_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_mkTagDeclarationExtension_spec__0___redArg(v___x_1034_, v_lo_1046_, v_hi_1047_, v_lo_1046_, v_lo_1046_);
return v___x_1048_;
}
}
v___jp_1051_:
{
uint8_t v___x_1053_; 
v___x_1053_ = lean_nat_dec_le(v___y_1052_, v___x_1050_);
if (v___x_1053_ == 0)
{
lean_dec(v___x_1050_);
lean_inc(v___y_1052_);
v___y_1040_ = v___y_1052_;
v___y_1041_ = v___y_1052_;
goto v___jp_1039_;
}
else
{
v___y_1040_ = v___y_1052_;
v___y_1041_ = v___x_1050_;
goto v___jp_1039_;
}
}
}
else
{
return v___x_1034_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_mkTagDeclarationExtension___lam__2(lean_object* v_x1_1055_, lean_object* v_x2_1056_){
_start:
{
uint8_t v___x_1057_; 
v___x_1057_ = l_Lean_NameSet_contains(v_x1_1055_, v_x2_1056_);
if (v___x_1057_ == 0)
{
uint8_t v___x_1058_; 
v___x_1058_ = 1;
return v___x_1058_;
}
else
{
uint8_t v___x_1059_; 
v___x_1059_ = 0;
return v___x_1059_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkTagDeclarationExtension___lam__2___boxed(lean_object* v_x1_1060_, lean_object* v_x2_1061_){
_start:
{
uint8_t v_res_1062_; lean_object* v_r_1063_; 
v_res_1062_ = l_Lean_mkTagDeclarationExtension___lam__2(v_x1_1060_, v_x2_1061_);
lean_dec(v_x2_1061_);
lean_dec(v_x1_1060_);
v_r_1063_ = lean_box(v_res_1062_);
return v_r_1063_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkTagDeclarationExtension(lean_object* v_name_1073_, lean_object* v_asyncMode_1074_, uint8_t v_logWrites_1075_){
_start:
{
lean_object* v___f_1077_; lean_object* v___f_1078_; lean_object* v___f_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; 
v___f_1077_ = ((lean_object*)(l_Lean_mkTagDeclarationExtension___closed__0));
v___f_1078_ = ((lean_object*)(l_Lean_mkTagDeclarationExtension___closed__1));
v___f_1079_ = ((lean_object*)(l_Lean_mkTagDeclarationExtension___closed__2));
v___x_1080_ = lean_box(0);
v___x_1081_ = ((lean_object*)(l_Lean_mkTagDeclarationExtension___closed__5));
v___x_1082_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_1082_, 0, v_name_1073_);
lean_ctor_set(v___x_1082_, 1, v___f_1077_);
lean_ctor_set(v___x_1082_, 2, v___f_1078_);
lean_ctor_set(v___x_1082_, 3, v___f_1079_);
lean_ctor_set(v___x_1082_, 4, v___x_1080_);
lean_ctor_set(v___x_1082_, 5, v_asyncMode_1074_);
lean_ctor_set(v___x_1082_, 6, v___x_1081_);
lean_ctor_set_uint8(v___x_1082_, sizeof(void*)*7, v_logWrites_1075_);
v___x_1083_ = l_Lean_registerSimplePersistentEnvExtension___redArg(v___x_1082_);
return v___x_1083_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkTagDeclarationExtension___boxed(lean_object* v_name_1084_, lean_object* v_asyncMode_1085_, lean_object* v_logWrites_1086_, lean_object* v_a_1087_){
_start:
{
uint8_t v_logWrites_boxed_1088_; lean_object* v_res_1089_; 
v_logWrites_boxed_1088_ = lean_unbox(v_logWrites_1086_);
v_res_1089_ = l_Lean_mkTagDeclarationExtension(v_name_1084_, v_asyncMode_1085_, v_logWrites_boxed_1088_);
return v_res_1089_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_mkTagDeclarationExtension_spec__0(lean_object* v_n_1090_, lean_object* v_as_1091_, size_t v_lo_1092_, size_t v_hi_1093_, size_t v_i_1094_, size_t v_k_1095_, lean_object* v_hli_1096_, lean_object* v_hik_1097_, lean_object* v_hkh_1098_, lean_object* v_hhn_1099_){
_start:
{
lean_object* v___x_1100_; 
v___x_1100_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_mkTagDeclarationExtension_spec__0___redArg(v_as_1091_, v_lo_1092_, v_hi_1093_, v_i_1094_, v_k_1095_);
return v___x_1100_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_mkTagDeclarationExtension_spec__0___boxed(lean_object* v_n_1101_, lean_object* v_as_1102_, lean_object* v_lo_1103_, lean_object* v_hi_1104_, lean_object* v_i_1105_, lean_object* v_k_1106_, lean_object* v_hli_1107_, lean_object* v_hik_1108_, lean_object* v_hkh_1109_, lean_object* v_hhn_1110_){
_start:
{
size_t v_lo_boxed_1111_; size_t v_hi_boxed_1112_; size_t v_i_boxed_1113_; size_t v_k_boxed_1114_; lean_object* v_res_1115_; 
v_lo_boxed_1111_ = lean_unbox_usize(v_lo_1103_);
lean_dec(v_lo_1103_);
v_hi_boxed_1112_ = lean_unbox_usize(v_hi_1104_);
lean_dec(v_hi_1104_);
v_i_boxed_1113_ = lean_unbox_usize(v_i_1105_);
lean_dec(v_i_1105_);
v_k_boxed_1114_ = lean_unbox_usize(v_k_1106_);
lean_dec(v_k_1106_);
v_res_1115_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_mkTagDeclarationExtension_spec__0(v_n_1101_, v_as_1102_, v_lo_boxed_1111_, v_hi_boxed_1112_, v_i_boxed_1113_, v_k_boxed_1114_, v_hli_1107_, v_hik_1108_, v_hkh_1109_, v_hhn_1110_);
lean_dec(v_n_1101_);
return v_res_1115_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__0(lean_object* v_x_1116_, lean_object* v___y_1117_){
_start:
{
lean_object* v___x_1119_; lean_object* v___x_1120_; 
v___x_1119_ = ((lean_object*)(l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__0___closed__1));
v___x_1120_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1120_, 0, v___x_1119_);
return v___x_1120_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__0___boxed(lean_object* v_x_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_){
_start:
{
lean_object* v_res_1124_; 
v_res_1124_ = l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__0(v_x_1121_, v___y_1122_);
lean_dec_ref(v___y_1122_);
lean_dec_ref(v_x_1121_);
return v_res_1124_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__1(lean_object* v_s_1125_, lean_object* v_x_1126_){
_start:
{
lean_inc_ref(v_s_1125_);
return v_s_1125_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__1___boxed(lean_object* v_s_1127_, lean_object* v_x_1128_){
_start:
{
lean_object* v_res_1129_; 
v_res_1129_ = l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__1(v_s_1127_, v_x_1128_);
lean_dec(v_x_1128_);
lean_dec_ref(v_s_1127_);
return v_res_1129_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__2(lean_object* v_x_1134_, lean_object* v_x_1135_){
_start:
{
lean_object* v___x_1136_; 
v___x_1136_ = ((lean_object*)(l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__2___closed__1));
return v___x_1136_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__2___boxed(lean_object* v_x_1137_, lean_object* v_x_1138_){
_start:
{
lean_object* v_res_1139_; 
v_res_1139_ = l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__2(v_x_1137_, v_x_1138_);
lean_dec_ref(v_x_1138_);
lean_dec_ref(v_x_1137_);
return v_res_1139_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__3(lean_object* v_x_1140_){
_start:
{
lean_object* v___x_1141_; 
v___x_1141_ = lean_box(0);
return v___x_1141_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__3___boxed(lean_object* v_x_1142_){
_start:
{
lean_object* v_res_1143_; 
v_res_1143_ = l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__3(v_x_1142_);
lean_dec_ref(v_x_1142_);
return v_res_1143_;
}
}
static lean_object* _init_l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__4(void){
_start:
{
lean_object* v___f_1148_; lean_object* v___f_1149_; lean_object* v___f_1150_; lean_object* v___f_1151_; lean_object* v___x_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; 
v___f_1148_ = ((lean_object*)(l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__3));
v___f_1149_ = ((lean_object*)(l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__2));
v___f_1150_ = ((lean_object*)(l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__1));
v___f_1151_ = ((lean_object*)(l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__0));
v___x_1152_ = lean_box(0);
v___x_1153_ = lean_obj_once(&l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__4, &l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__4_once, _init_l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__4);
v___x_1154_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1154_, 0, v___x_1153_);
lean_ctor_set(v___x_1154_, 1, v___x_1152_);
lean_ctor_set(v___x_1154_, 2, v___f_1151_);
lean_ctor_set(v___x_1154_, 3, v___f_1150_);
lean_ctor_set(v___x_1154_, 4, v___f_1149_);
lean_ctor_set(v___x_1154_, 5, v___f_1148_);
return v___x_1154_;
}
}
static lean_object* _init_l_Lean_TagDeclarationExtension_instInhabited___aux__1(void){
_start:
{
lean_object* v___x_1155_; 
v___x_1155_ = lean_obj_once(&l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__4, &l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__4_once, _init_l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__4);
return v___x_1155_;
}
}
static lean_object* _init_l_Lean_TagDeclarationExtension_instInhabited(void){
_start:
{
lean_object* v___x_1156_; 
v___x_1156_ = lean_obj_once(&l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__4, &l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__4_once, _init_l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__4);
return v___x_1156_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_TagDeclarationExtension_tag_spec__0(lean_object* v_env_1157_, lean_object* v_msg_1158_){
_start:
{
lean_object* v___x_1159_; 
v___x_1159_ = lean_panic_fn_borrowed(v_env_1157_, v_msg_1158_);
return v___x_1159_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_TagDeclarationExtension_tag_spec__0___boxed(lean_object* v_env_1160_, lean_object* v_msg_1161_){
_start:
{
lean_object* v_res_1162_; 
v_res_1162_ = l_panic___at___00Lean_TagDeclarationExtension_tag_spec__0(v_env_1160_, v_msg_1161_);
lean_dec_ref(v_env_1160_);
return v_res_1162_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_tag___lam__0(lean_object* v_addEntryFn_1163_, lean_object* v_declName_1164_, lean_object* v_s_1165_){
_start:
{
lean_object* v_importedEntries_1166_; lean_object* v_state_1167_; lean_object* v___x_1169_; uint8_t v_isShared_1170_; uint8_t v_isSharedCheck_1175_; 
v_importedEntries_1166_ = lean_ctor_get(v_s_1165_, 0);
v_state_1167_ = lean_ctor_get(v_s_1165_, 1);
v_isSharedCheck_1175_ = !lean_is_exclusive(v_s_1165_);
if (v_isSharedCheck_1175_ == 0)
{
v___x_1169_ = v_s_1165_;
v_isShared_1170_ = v_isSharedCheck_1175_;
goto v_resetjp_1168_;
}
else
{
lean_inc(v_state_1167_);
lean_inc(v_importedEntries_1166_);
lean_dec(v_s_1165_);
v___x_1169_ = lean_box(0);
v_isShared_1170_ = v_isSharedCheck_1175_;
goto v_resetjp_1168_;
}
v_resetjp_1168_:
{
lean_object* v_state_1171_; lean_object* v___x_1173_; 
v_state_1171_ = lean_apply_2(v_addEntryFn_1163_, v_state_1167_, v_declName_1164_);
if (v_isShared_1170_ == 0)
{
lean_ctor_set(v___x_1169_, 1, v_state_1171_);
v___x_1173_ = v___x_1169_;
goto v_reusejp_1172_;
}
else
{
lean_object* v_reuseFailAlloc_1174_; 
v_reuseFailAlloc_1174_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1174_, 0, v_importedEntries_1166_);
lean_ctor_set(v_reuseFailAlloc_1174_, 1, v_state_1171_);
v___x_1173_ = v_reuseFailAlloc_1174_;
goto v_reusejp_1172_;
}
v_reusejp_1172_:
{
return v___x_1173_;
}
}
}
}
static lean_object* _init_l_Lean_TagDeclarationExtension_tag___closed__0(void){
_start:
{
lean_object* v___x_1176_; lean_object* v___x_1177_; 
v___x_1176_ = lean_box(1);
v___x_1177_ = lean_thunk_pure(v___x_1176_);
return v___x_1177_;
}
}
static lean_object* _init_l_Lean_TagDeclarationExtension_tag___closed__1(void){
_start:
{
lean_object* v___x_1178_; lean_object* v___x_1179_; lean_object* v___x_1180_; 
v___x_1178_ = lean_obj_once(&l_Lean_TagDeclarationExtension_tag___closed__0, &l_Lean_TagDeclarationExtension_tag___closed__0_once, _init_l_Lean_TagDeclarationExtension_tag___closed__0);
v___x_1179_ = lean_box(0);
v___x_1180_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1180_, 0, v___x_1179_);
lean_ctor_set(v___x_1180_, 1, v___x_1178_);
return v___x_1180_;
}
}
static lean_object* _init_l_Lean_TagDeclarationExtension_tag___closed__2(void){
_start:
{
lean_object* v___x_1181_; lean_object* v___x_1182_; 
v___x_1181_ = lean_obj_once(&l_Lean_TagDeclarationExtension_tag___closed__1, &l_Lean_TagDeclarationExtension_tag___closed__1_once, _init_l_Lean_TagDeclarationExtension_tag___closed__1);
v___x_1182_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1181_);
return v___x_1182_;
}
}
static lean_object* _init_l_Lean_TagDeclarationExtension_tag___closed__6(void){
_start:
{
lean_object* v___x_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; lean_object* v___x_1191_; 
v___x_1186_ = ((lean_object*)(l_Lean_TagDeclarationExtension_tag___closed__5));
v___x_1187_ = lean_unsigned_to_nat(4u);
v___x_1188_ = lean_unsigned_to_nat(242u);
v___x_1189_ = ((lean_object*)(l_Lean_TagDeclarationExtension_tag___closed__4));
v___x_1190_ = ((lean_object*)(l_Lean_TagDeclarationExtension_tag___closed__3));
v___x_1191_ = l_mkPanicMessageWithDecl(v___x_1190_, v___x_1189_, v___x_1188_, v___x_1187_, v___x_1186_);
return v___x_1191_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_tag(lean_object* v_ext_1192_, lean_object* v_env_1193_, lean_object* v_declName_1194_){
_start:
{
uint8_t v___x_1195_; 
v___x_1195_ = l_Lean_Name_isAnonymous(v_declName_1194_);
if (v___x_1195_ == 0)
{
lean_object* v___x_1196_; 
v___x_1196_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1193_, v_declName_1194_);
if (!lean_is_scalar(v___x_1196_))
{
lean_object* v___x_1214_; lean_object* v___x_1215_; 
lean_dec_ref_known(v___x_1196_, 1);
lean_dec(v_declName_1194_);
lean_dec_ref(v_ext_1192_);
v___x_1214_ = lean_obj_once(&l_Lean_TagDeclarationExtension_tag___closed__6, &l_Lean_TagDeclarationExtension_tag___closed__6_once, _init_l_Lean_TagDeclarationExtension_tag___closed__6);
v___x_1215_ = lean_panic_fn_borrowed(v_env_1193_, v___x_1214_);
lean_dec_ref(v_env_1193_);
return v___x_1215_;
}
else
{
lean_object* v_toEnvExtension_1197_; lean_object* v_addEntryFn_1198_; lean_object* v___x_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v_state_1203_; lean_object* v_snd_1204_; lean_object* v___x_1205_; uint8_t v___x_1206_; 
v_toEnvExtension_1197_ = lean_ctor_get(v_ext_1192_, 0);
lean_inc_ref(v_toEnvExtension_1197_);
v_addEntryFn_1198_ = lean_ctor_get(v_ext_1192_, 3);
lean_inc(v_addEntryFn_1198_);
lean_dec_ref(v_ext_1192_);
v___x_1199_ = lean_box(1);
v___x_1200_ = lean_box(0);
v___x_1201_ = lean_obj_once(&l_Lean_TagDeclarationExtension_tag___closed__2, &l_Lean_TagDeclarationExtension_tag___closed__2_once, _init_l_Lean_TagDeclarationExtension_tag___closed__2);
v___x_1202_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1201_, v_toEnvExtension_1197_, v_env_1193_, v___x_1199_, v___x_1200_, v___x_1195_);
v_state_1203_ = lean_ctor_get(v___x_1202_, 1);
lean_inc(v_state_1203_);
lean_dec(v___x_1202_);
v_snd_1204_ = lean_ctor_get(v_state_1203_, 1);
lean_inc(v_snd_1204_);
lean_dec(v_state_1203_);
v___x_1205_ = lean_thunk_get_own(v_snd_1204_);
lean_dec(v_snd_1204_);
v___x_1206_ = l_Lean_NameSet_contains(v___x_1205_, v_declName_1194_);
lean_dec(v___x_1205_);
if (v___x_1206_ == 0)
{
lean_object* v_asyncMode_1207_; uint8_t v_logWrites_1208_; lean_object* v___f_1209_; uint8_t v___x_1210_; 
v_asyncMode_1207_ = lean_ctor_get(v_toEnvExtension_1197_, 2);
lean_inc(v_asyncMode_1207_);
v_logWrites_1208_ = lean_ctor_get_uint8(v_toEnvExtension_1197_, sizeof(void*)*6);
lean_inc(v_declName_1194_);
v___f_1209_ = lean_alloc_closure((void*)(l_Lean_TagDeclarationExtension_tag___lam__0), 3, 2);
lean_closure_set(v___f_1209_, 0, v_addEntryFn_1198_);
lean_closure_set(v___f_1209_, 1, v_declName_1194_);
v___x_1210_ = 1;
if (v_logWrites_1208_ == 0)
{
lean_object* v___x_1211_; 
v___x_1211_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1197_, v_env_1193_, v___f_1209_, v_asyncMode_1207_, v_declName_1194_, v___x_1210_);
lean_dec(v_asyncMode_1207_);
return v___x_1211_;
}
else
{
lean_object* v___x_1212_; lean_object* v___x_1213_; 
lean_inc(v_declName_1194_);
v___x_1212_ = l_Lean_Environment_logDeclChange(v_env_1193_, v_declName_1194_);
v___x_1213_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1197_, v___x_1212_, v___f_1209_, v_asyncMode_1207_, v_declName_1194_, v___x_1210_);
lean_dec(v_asyncMode_1207_);
return v___x_1213_;
}
}
else
{
lean_dec(v_addEntryFn_1198_);
lean_dec_ref(v_toEnvExtension_1197_);
lean_dec(v_declName_1194_);
return v_env_1193_;
}
}
}
else
{
lean_dec(v_declName_1194_);
lean_dec_ref(v_ext_1192_);
return v_env_1193_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_TagDeclarationExtension_isTagged(lean_object* v_ext_1216_, lean_object* v_env_1217_, lean_object* v_declName_1218_, lean_object* v_asyncMode_1219_, lean_object* v_modIdx_x3f_1220_){
_start:
{
lean_object* v___x_1221_; 
v___x_1221_ = lean_obj_once(&l_Lean_TagDeclarationExtension_tag___closed__1, &l_Lean_TagDeclarationExtension_tag___closed__1_once, _init_l_Lean_TagDeclarationExtension_tag___closed__1);
if (!lean_is_scalar(v_modIdx_x3f_1220_))
{
lean_object* v_val_1230_; uint8_t v___x_1231_; lean_object* v___x_1232_; uint8_t v___x_1233_; 
v_val_1230_ = lean_ctor_get(v_modIdx_x3f_1220_, 0);
v___x_1231_ = 0;
v___x_1232_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_1221_, v_ext_1216_, v_env_1217_, v_val_1230_, v___x_1231_);
v___x_1233_ = l_Lean_containsSortedName(v___x_1232_, v_declName_1218_);
lean_dec(v_declName_1218_);
lean_dec_ref(v___x_1232_);
return v___x_1233_;
}
else
{
lean_object* v_toEnvExtension_1222_; uint8_t v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; lean_object* v_state_1226_; lean_object* v_snd_1227_; lean_object* v___x_1228_; uint8_t v___x_1229_; 
v_toEnvExtension_1222_ = lean_ctor_get(v_ext_1216_, 0);
v___x_1223_ = 0;
v___x_1224_ = lean_obj_once(&l_Lean_TagDeclarationExtension_tag___closed__2, &l_Lean_TagDeclarationExtension_tag___closed__2_once, _init_l_Lean_TagDeclarationExtension_tag___closed__2);
lean_inc(v_declName_1218_);
v___x_1225_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1224_, v_toEnvExtension_1222_, v_env_1217_, v_asyncMode_1219_, v_declName_1218_, v___x_1223_);
v_state_1226_ = lean_ctor_get(v___x_1225_, 1);
lean_inc(v_state_1226_);
lean_dec(v___x_1225_);
v_snd_1227_ = lean_ctor_get(v_state_1226_, 1);
lean_inc(v_snd_1227_);
lean_dec(v_state_1226_);
v___x_1228_ = lean_thunk_get_own(v_snd_1227_);
lean_dec(v_snd_1227_);
v___x_1229_ = l_Lean_NameSet_contains(v___x_1228_, v_declName_1218_);
lean_dec(v_declName_1218_);
lean_dec(v___x_1228_);
return v___x_1229_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_isTagged___boxed(lean_object* v_ext_1234_, lean_object* v_env_1235_, lean_object* v_declName_1236_, lean_object* v_asyncMode_1237_, lean_object* v_modIdx_x3f_1238_){
_start:
{
uint8_t v_res_1239_; lean_object* v_r_1240_; 
v_res_1239_ = l_Lean_TagDeclarationExtension_isTagged(v_ext_1234_, v_env_1235_, v_declName_1236_, v_asyncMode_1237_, v_modIdx_x3f_1238_);
lean_dec(v_modIdx_x3f_1238_);
lean_dec(v_asyncMode_1237_);
lean_dec_ref(v_env_1235_);
lean_dec_ref(v_ext_1234_);
v_r_1240_ = lean_box(v_res_1239_);
return v_r_1240_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__0(lean_object* v_x_1241_, lean_object* v___y_1242_){
_start:
{
lean_object* v___x_1244_; lean_object* v___x_1245_; 
v___x_1244_ = ((lean_object*)(l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__0___closed__1));
v___x_1245_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1245_, 0, v___x_1244_);
return v___x_1245_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__0___boxed(lean_object* v_x_1246_, lean_object* v___y_1247_, lean_object* v___y_1248_){
_start:
{
lean_object* v_res_1249_; 
v_res_1249_ = l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__0(v_x_1246_, v___y_1247_);
lean_dec_ref(v___y_1247_);
lean_dec_ref(v_x_1246_);
return v_res_1249_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__1(lean_object* v_s_1250_, lean_object* v_x_1251_){
_start:
{
lean_inc(v_s_1250_);
return v_s_1250_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__1___boxed(lean_object* v_s_1252_, lean_object* v_x_1253_){
_start:
{
lean_object* v_res_1254_; 
v_res_1254_ = l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__1(v_s_1252_, v_x_1253_);
lean_dec_ref(v_x_1253_);
lean_dec(v_s_1252_);
return v_res_1254_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__2(lean_object* v_x_1259_, lean_object* v_x_1260_){
_start:
{
lean_object* v___x_1261_; 
v___x_1261_ = ((lean_object*)(l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__2___closed__1));
return v___x_1261_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__2___boxed(lean_object* v_x_1262_, lean_object* v_x_1263_){
_start:
{
lean_object* v_res_1264_; 
v_res_1264_ = l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__2(v_x_1262_, v_x_1263_);
lean_dec(v_x_1263_);
lean_dec_ref(v_x_1262_);
return v_res_1264_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__3(lean_object* v_x_1265_){
_start:
{
lean_object* v___x_1266_; 
v___x_1266_ = lean_box(0);
return v___x_1266_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__3___boxed(lean_object* v_x_1267_){
_start:
{
lean_object* v_res_1268_; 
v_res_1268_ = l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__3(v_x_1267_);
lean_dec(v_x_1267_);
return v_res_1268_;
}
}
static lean_object* _init_l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__4(void){
_start:
{
lean_object* v___f_1273_; lean_object* v___f_1274_; lean_object* v___f_1275_; lean_object* v___f_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; 
v___f_1273_ = ((lean_object*)(l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__3));
v___f_1274_ = ((lean_object*)(l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__2));
v___f_1275_ = ((lean_object*)(l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__1));
v___f_1276_ = ((lean_object*)(l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__0));
v___x_1277_ = lean_box(0);
v___x_1278_ = lean_obj_once(&l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__4, &l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__4_once, _init_l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__4);
v___x_1279_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1279_, 0, v___x_1278_);
lean_ctor_set(v___x_1279_, 1, v___x_1277_);
lean_ctor_set(v___x_1279_, 2, v___f_1276_);
lean_ctor_set(v___x_1279_, 3, v___f_1275_);
lean_ctor_set(v___x_1279_, 4, v___f_1274_);
lean_ctor_set(v___x_1279_, 5, v___f_1273_);
return v___x_1279_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg(){
_start:
{
lean_object* v___x_1281_; 
v___x_1281_ = lean_obj_once(&l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__4, &l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__4_once, _init_l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__4);
return v___x_1281_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___boxed(lean_object* v___dummy_1282_){
_start:
{
lean_object* v_res_1283_; 
v_res_1283_ = l_Lean_instInhabitedMapDeclarationExtension_default___redArg();
return v_res_1283_;
}
}
static lean_object* _init_l_Lean_instInhabitedMapDeclarationExtension_default___closed__0(void){
_start:
{
lean_object* v___x_1284_; 
v___x_1284_ = l_Lean_instInhabitedMapDeclarationExtension_default___redArg();
return v___x_1284_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default(lean_object* v_00_u03b1_1285_){
_start:
{
lean_object* v___x_1286_; 
v___x_1286_ = lean_obj_once(&l_Lean_instInhabitedMapDeclarationExtension_default___closed__0, &l_Lean_instInhabitedMapDeclarationExtension_default___closed__0_once, _init_l_Lean_instInhabitedMapDeclarationExtension_default___closed__0);
return v___x_1286_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension___redArg(){
_start:
{
lean_object* v___x_1288_; 
v___x_1288_ = lean_obj_once(&l_Lean_instInhabitedMapDeclarationExtension_default___closed__0, &l_Lean_instInhabitedMapDeclarationExtension_default___closed__0_once, _init_l_Lean_instInhabitedMapDeclarationExtension_default___closed__0);
return v___x_1288_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension___redArg___boxed(lean_object* v___dummy_1289_){
_start:
{
lean_object* v_res_1290_; 
v_res_1290_ = l_Lean_instInhabitedMapDeclarationExtension___redArg();
return v_res_1290_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension(lean_object* v_a_1291_){
_start:
{
lean_object* v___x_1292_; 
v___x_1292_ = lean_obj_once(&l_Lean_instInhabitedMapDeclarationExtension_default___closed__0, &l_Lean_instInhabitedMapDeclarationExtension_default___closed__0_once, _init_l_Lean_instInhabitedMapDeclarationExtension_default___closed__0);
return v___x_1292_;
}
}
static lean_object* _init_l_Lean_mkMapDeclarationExtension___auto__3(void){
_start:
{
lean_object* v___x_1293_; 
v___x_1293_ = lean_obj_once(&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__28, &l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__28_once, _init_l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__28);
return v___x_1293_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__0(lean_object* v_s_1294_, lean_object* v_x_1295_){
_start:
{
lean_object* v_fst_1296_; lean_object* v_snd_1297_; lean_object* v___x_1298_; 
v_fst_1296_ = lean_ctor_get(v_x_1295_, 0);
lean_inc(v_fst_1296_);
v_snd_1297_ = lean_ctor_get(v_x_1295_, 1);
lean_inc(v_snd_1297_);
lean_dec_ref(v_x_1295_);
v___x_1298_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_fst_1296_, v_snd_1297_, v_s_1294_);
return v___x_1298_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__1(lean_object* v_exportEntriesFn_1299_, lean_object* v_env_1300_, lean_object* v_s_1301_){
_start:
{
lean_object* v___x_1302_; 
v___x_1302_ = lean_apply_2(v_exportEntriesFn_1299_, v_env_1300_, v_s_1301_);
return v___x_1302_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_mkMapDeclarationExtension_spec__0___redArg(lean_object* v_newState_1303_, lean_object* v_x_1304_, lean_object* v_x_1305_){
_start:
{
if (!lean_is_scalar(v_x_1305_))
{
lean_object* v_head_1306_; lean_object* v_tail_1307_; lean_object* v___x_1308_; 
v_head_1306_ = lean_ctor_get(v_x_1305_, 0);
lean_inc(v_head_1306_);
v_tail_1307_ = lean_ctor_get(v_x_1305_, 1);
lean_inc(v_tail_1307_);
lean_dec_ref_known(v_x_1305_, 2);
v___x_1308_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_newState_1303_, v_head_1306_);
if (lean_obj_tag(v___x_1308_) == 1)
{
lean_object* v_val_1309_; lean_object* v___x_1310_; 
v_val_1309_ = lean_ctor_get(v___x_1308_, 0);
lean_inc(v_val_1309_);
lean_dec_ref_known(v___x_1308_, 1);
v___x_1310_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_head_1306_, v_val_1309_, v_x_1304_);
v_x_1304_ = v___x_1310_;
v_x_1305_ = v_tail_1307_;
goto _start;
}
else
{
lean_dec(v___x_1308_);
lean_dec(v_head_1306_);
v_x_1305_ = v_tail_1307_;
goto _start;
}
}
else
{
return v_x_1304_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_mkMapDeclarationExtension_spec__0___redArg___boxed(lean_object* v_newState_1313_, lean_object* v_x_1314_, lean_object* v_x_1315_){
_start:
{
lean_object* v_res_1316_; 
v_res_1316_ = l_List_foldl___at___00Lean_mkMapDeclarationExtension_spec__0___redArg(v_newState_1313_, v_x_1314_, v_x_1315_);
lean_dec(v_newState_1313_);
return v_res_1316_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__3(lean_object* v_x_1317_, lean_object* v_newState_1318_, lean_object* v_newConsts_1319_, lean_object* v_s_1320_){
_start:
{
lean_object* v___x_1321_; 
v___x_1321_ = l_List_foldl___at___00Lean_mkMapDeclarationExtension_spec__0___redArg(v_newState_1318_, v_s_1320_, v_newConsts_1319_);
return v___x_1321_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__3___boxed(lean_object* v_x_1322_, lean_object* v_newState_1323_, lean_object* v_newConsts_1324_, lean_object* v_s_1325_){
_start:
{
lean_object* v_res_1326_; 
v_res_1326_ = l_Lean_mkMapDeclarationExtension___redArg___lam__3(v_x_1322_, v_newState_1323_, v_newConsts_1324_, v_s_1325_);
lean_dec(v_newState_1323_);
lean_dec(v_x_1322_);
return v_res_1326_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__2(lean_object* v_x_1327_){
_start:
{
lean_object* v___x_1328_; 
v___x_1328_ = ((lean_object*)(l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__2___closed__0));
return v___x_1328_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__2___boxed(lean_object* v_x_1329_){
_start:
{
lean_object* v_res_1330_; 
v_res_1330_ = l_Lean_mkMapDeclarationExtension___redArg___lam__2(v_x_1329_);
lean_dec(v_x_1329_);
return v_res_1330_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__4(lean_object* v___x_1331_){
_start:
{
lean_object* v___x_1333_; 
v___x_1333_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1333_, 0, v___x_1331_);
return v___x_1333_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__4___boxed(lean_object* v___x_1334_, lean_object* v___y_1335_){
_start:
{
lean_object* v_res_1336_; 
v_res_1336_ = l_Lean_mkMapDeclarationExtension___redArg___lam__4(v___x_1334_);
return v_res_1336_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__5(lean_object* v___x_1337_, lean_object* v_x_1338_, lean_object* v___y_1339_){
_start:
{
lean_object* v___x_1341_; 
v___x_1341_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1341_, 0, v___x_1337_);
return v___x_1341_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__5___boxed(lean_object* v___x_1342_, lean_object* v_x_1343_, lean_object* v___y_1344_, lean_object* v___y_1345_){
_start:
{
lean_object* v_res_1346_; 
v_res_1346_ = l_Lean_mkMapDeclarationExtension___redArg___lam__5(v___x_1342_, v_x_1343_, v___y_1344_);
lean_dec_ref(v___y_1344_);
lean_dec_ref(v_x_1343_);
return v_res_1346_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg(lean_object* v_name_1356_, lean_object* v_asyncMode_1357_, uint8_t v_logWrites_1358_, lean_object* v_exportEntriesFn_1359_){
_start:
{
lean_object* v___f_1361_; lean_object* v___f_1362_; lean_object* v___f_1363_; lean_object* v___f_1364_; lean_object* v___f_1365_; lean_object* v___f_1366_; lean_object* v___x_1367_; uint8_t v___x_1368_; lean_object* v___x_1369_; lean_object* v___x_1370_; lean_object* v___x_1371_; 
v___f_1361_ = ((lean_object*)(l_Lean_mkMapDeclarationExtension___redArg___closed__0));
v___f_1362_ = lean_alloc_closure((void*)(l_Lean_mkMapDeclarationExtension___redArg___lam__1), 3, 1);
lean_closure_set(v___f_1362_, 0, v_exportEntriesFn_1359_);
v___f_1363_ = ((lean_object*)(l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__3));
v___f_1364_ = ((lean_object*)(l_Lean_mkMapDeclarationExtension___redArg___closed__2));
v___f_1365_ = ((lean_object*)(l_Lean_mkMapDeclarationExtension___redArg___closed__3));
v___f_1366_ = ((lean_object*)(l_Lean_mkMapDeclarationExtension___redArg___closed__4));
v___x_1367_ = ((lean_object*)(l_Lean_mkMapDeclarationExtension___redArg___closed__5));
v___x_1368_ = 0;
v___x_1369_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_1369_, 0, v_name_1356_);
lean_ctor_set(v___x_1369_, 1, v___f_1365_);
lean_ctor_set(v___x_1369_, 2, v___f_1366_);
lean_ctor_set(v___x_1369_, 3, v___f_1361_);
lean_ctor_set(v___x_1369_, 4, v___f_1362_);
lean_ctor_set(v___x_1369_, 5, v___f_1363_);
lean_ctor_set(v___x_1369_, 6, v_asyncMode_1357_);
lean_ctor_set(v___x_1369_, 7, v___x_1367_);
lean_ctor_set_uint8(v___x_1369_, sizeof(void*)*8, v___x_1368_);
lean_ctor_set_uint8(v___x_1369_, sizeof(void*)*8 + 1, v_logWrites_1358_);
v___x_1370_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1370_, 0, v___x_1369_);
lean_ctor_set(v___x_1370_, 1, v___f_1364_);
v___x_1371_ = l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_1370_);
if (lean_ptr_tag(v___x_1371_) == 0)
{
lean_object* v_a_1372_; lean_object* v___x_1374_; uint8_t v_isShared_1375_; uint8_t v_isSharedCheck_1379_; 
v_a_1372_ = lean_ctor_get(v___x_1371_, 0);
v_isSharedCheck_1379_ = !lean_is_exclusive(v___x_1371_);
if (v_isSharedCheck_1379_ == 0)
{
v___x_1374_ = v___x_1371_;
v_isShared_1375_ = v_isSharedCheck_1379_;
goto v_resetjp_1373_;
}
else
{
lean_inc(v_a_1372_);
lean_dec(v___x_1371_);
v___x_1374_ = lean_box(0);
v_isShared_1375_ = v_isSharedCheck_1379_;
goto v_resetjp_1373_;
}
v_resetjp_1373_:
{
lean_object* v___x_1377_; 
if (v_isShared_1375_ == 0)
{
v___x_1377_ = v___x_1374_;
goto v_reusejp_1376_;
}
else
{
lean_object* v_reuseFailAlloc_1378_; 
v_reuseFailAlloc_1378_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1378_, 0, v_a_1372_);
v___x_1377_ = v_reuseFailAlloc_1378_;
goto v_reusejp_1376_;
}
v_reusejp_1376_:
{
return v___x_1377_;
}
}
}
else
{
lean_object* v_a_1380_; lean_object* v___x_1382_; uint8_t v_isShared_1383_; uint8_t v_isSharedCheck_1387_; 
v_a_1380_ = lean_ctor_get(v___x_1371_, 0);
v_isSharedCheck_1387_ = !lean_is_exclusive(v___x_1371_);
if (v_isSharedCheck_1387_ == 0)
{
v___x_1382_ = v___x_1371_;
v_isShared_1383_ = v_isSharedCheck_1387_;
goto v_resetjp_1381_;
}
else
{
lean_inc(v_a_1380_);
lean_dec(v___x_1371_);
v___x_1382_ = lean_box(0);
v_isShared_1383_ = v_isSharedCheck_1387_;
goto v_resetjp_1381_;
}
v_resetjp_1381_:
{
lean_object* v___x_1385_; 
if (v_isShared_1383_ == 0)
{
v___x_1385_ = v___x_1382_;
goto v_reusejp_1384_;
}
else
{
lean_object* v_reuseFailAlloc_1386_; 
v_reuseFailAlloc_1386_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1386_, 0, v_a_1380_);
v___x_1385_ = v_reuseFailAlloc_1386_;
goto v_reusejp_1384_;
}
v_reusejp_1384_:
{
return v___x_1385_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___boxed(lean_object* v_name_1388_, lean_object* v_asyncMode_1389_, lean_object* v_logWrites_1390_, lean_object* v_exportEntriesFn_1391_, lean_object* v_a_1392_){
_start:
{
uint8_t v_logWrites_boxed_1393_; lean_object* v_res_1394_; 
v_logWrites_boxed_1393_ = lean_unbox(v_logWrites_1390_);
v_res_1394_ = l_Lean_mkMapDeclarationExtension___redArg(v_name_1388_, v_asyncMode_1389_, v_logWrites_boxed_1393_, v_exportEntriesFn_1391_);
return v_res_1394_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension(lean_object* v_00_u03b1_1395_, lean_object* v_name_1396_, lean_object* v_asyncMode_1397_, uint8_t v_logWrites_1398_, lean_object* v_exportEntriesFn_1399_){
_start:
{
lean_object* v___x_1401_; 
v___x_1401_ = l_Lean_mkMapDeclarationExtension___redArg(v_name_1396_, v_asyncMode_1397_, v_logWrites_1398_, v_exportEntriesFn_1399_);
return v___x_1401_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___boxed(lean_object* v_00_u03b1_1402_, lean_object* v_name_1403_, lean_object* v_asyncMode_1404_, lean_object* v_logWrites_1405_, lean_object* v_exportEntriesFn_1406_, lean_object* v_a_1407_){
_start:
{
uint8_t v_logWrites_boxed_1408_; lean_object* v_res_1409_; 
v_logWrites_boxed_1408_ = lean_unbox(v_logWrites_1405_);
v_res_1409_ = l_Lean_mkMapDeclarationExtension(v_00_u03b1_1402_, v_name_1403_, v_asyncMode_1404_, v_logWrites_boxed_1408_, v_exportEntriesFn_1406_);
return v_res_1409_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_mkMapDeclarationExtension_spec__0(lean_object* v_00_u03b1_1410_, lean_object* v_newState_1411_, lean_object* v_x_1412_, lean_object* v_x_1413_){
_start:
{
lean_object* v___x_1414_; 
v___x_1414_ = l_List_foldl___at___00Lean_mkMapDeclarationExtension_spec__0___redArg(v_newState_1411_, v_x_1412_, v_x_1413_);
return v___x_1414_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_mkMapDeclarationExtension_spec__0___boxed(lean_object* v_00_u03b1_1415_, lean_object* v_newState_1416_, lean_object* v_x_1417_, lean_object* v_x_1418_){
_start:
{
lean_object* v_res_1419_; 
v_res_1419_ = l_List_foldl___at___00Lean_mkMapDeclarationExtension_spec__0(v_00_u03b1_1415_, v_newState_1416_, v_x_1417_, v_x_1418_);
lean_dec(v_newState_1416_);
return v_res_1419_;
}
}
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_insert___redArg___lam__0(lean_object* v_addEntryFn_1420_, lean_object* v___x_1421_, lean_object* v_s_1422_){
_start:
{
lean_object* v_importedEntries_1423_; lean_object* v_state_1424_; lean_object* v___x_1426_; uint8_t v_isShared_1427_; uint8_t v_isSharedCheck_1432_; 
v_importedEntries_1423_ = lean_ctor_get(v_s_1422_, 0);
v_state_1424_ = lean_ctor_get(v_s_1422_, 1);
v_isSharedCheck_1432_ = !lean_is_exclusive(v_s_1422_);
if (v_isSharedCheck_1432_ == 0)
{
v___x_1426_ = v_s_1422_;
v_isShared_1427_ = v_isSharedCheck_1432_;
goto v_resetjp_1425_;
}
else
{
lean_inc(v_state_1424_);
lean_inc(v_importedEntries_1423_);
lean_dec(v_s_1422_);
v___x_1426_ = lean_box(0);
v_isShared_1427_ = v_isSharedCheck_1432_;
goto v_resetjp_1425_;
}
v_resetjp_1425_:
{
lean_object* v_state_1428_; lean_object* v___x_1430_; 
v_state_1428_ = lean_apply_2(v_addEntryFn_1420_, v_state_1424_, v___x_1421_);
if (v_isShared_1427_ == 0)
{
lean_ctor_set(v___x_1426_, 1, v_state_1428_);
v___x_1430_ = v___x_1426_;
goto v_reusejp_1429_;
}
else
{
lean_object* v_reuseFailAlloc_1431_; 
v_reuseFailAlloc_1431_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1431_, 0, v_importedEntries_1423_);
lean_ctor_set(v_reuseFailAlloc_1431_, 1, v_state_1428_);
v___x_1430_ = v_reuseFailAlloc_1431_;
goto v_reusejp_1429_;
}
v_reusejp_1429_:
{
return v___x_1430_;
}
}
}
}
static lean_object* _init_l_Lean_MapDeclarationExtension_insert___redArg___closed__5(void){
_start:
{
lean_object* v___x_1438_; lean_object* v___x_1439_; 
v___x_1438_ = lean_box(1);
v___x_1439_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1438_);
return v___x_1439_;
}
}
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_insert___redArg(lean_object* v_ext_1441_, lean_object* v_env_1442_, lean_object* v_declName_1443_, lean_object* v_val_1444_, uint8_t v_allowOverwrite_1445_){
_start:
{
lean_object* v___x_1457_; 
v___x_1457_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1442_, v_declName_1443_);
if (lean_obj_tag(v___x_1457_) == 1)
{
lean_object* v_val_1458_; lean_object* v_name_1459_; lean_object* v___x_1460_; lean_object* v___x_1461_; lean_object* v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; uint8_t v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; lean_object* v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; lean_object* v___x_1482_; 
lean_dec(v_val_1444_);
v_val_1458_ = lean_ctor_get(v___x_1457_, 0);
lean_inc(v_val_1458_);
lean_dec_ref_known(v___x_1457_, 1);
v_name_1459_ = lean_ctor_get(v_ext_1441_, 1);
lean_inc(v_name_1459_);
lean_dec_ref(v_ext_1441_);
v___x_1460_ = lean_box(0);
v___x_1461_ = ((lean_object*)(l_Lean_TagDeclarationExtension_tag___closed__3));
v___x_1462_ = ((lean_object*)(l_Lean_MapDeclarationExtension_insert___redArg___closed__0));
v___x_1463_ = lean_unsigned_to_nat(306u);
v___x_1464_ = lean_unsigned_to_nat(4u);
v___x_1465_ = ((lean_object*)(l_Lean_MapDeclarationExtension_insert___redArg___closed__1));
v___x_1466_ = 1;
v___x_1467_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_declName_1443_, v___x_1466_);
v___x_1468_ = lean_string_append(v___x_1465_, v___x_1467_);
lean_dec_ref(v___x_1467_);
v___x_1469_ = ((lean_object*)(l_Lean_MapDeclarationExtension_insert___redArg___closed__2));
v___x_1470_ = lean_string_append(v___x_1468_, v___x_1469_);
v___x_1471_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1459_, v___x_1466_);
v___x_1472_ = lean_string_append(v___x_1470_, v___x_1471_);
lean_dec_ref(v___x_1471_);
v___x_1473_ = ((lean_object*)(l_Lean_MapDeclarationExtension_insert___redArg___closed__3));
v___x_1474_ = lean_string_append(v___x_1472_, v___x_1473_);
v___x_1475_ = l_Lean_Environment_allImportedModuleNames(v_env_1442_);
v___x_1476_ = lean_array_get(v___x_1460_, v___x_1475_, v_val_1458_);
lean_dec(v_val_1458_);
lean_dec_ref(v___x_1475_);
v___x_1477_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1476_, v___x_1466_);
v___x_1478_ = lean_string_append(v___x_1474_, v___x_1477_);
lean_dec_ref(v___x_1477_);
v___x_1479_ = ((lean_object*)(l_Lean_MapDeclarationExtension_insert___redArg___closed__4));
v___x_1480_ = lean_string_append(v___x_1478_, v___x_1479_);
v___x_1481_ = l_mkPanicMessageWithDecl(v___x_1461_, v___x_1462_, v___x_1463_, v___x_1464_, v___x_1480_);
lean_dec_ref(v___x_1480_);
v___x_1482_ = lean_panic_fn_borrowed(v_env_1442_, v___x_1481_);
lean_dec_ref(v_env_1442_);
return v___x_1482_;
}
else
{
lean_dec(v___x_1457_);
if (v_allowOverwrite_1445_ == 0)
{
lean_object* v_toEnvExtension_1483_; lean_object* v_name_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; lean_object* v_state_1489_; uint8_t v___x_1490_; 
v_toEnvExtension_1483_ = lean_ctor_get(v_ext_1441_, 0);
v_name_1484_ = lean_ctor_get(v_ext_1441_, 1);
v___x_1485_ = lean_box(1);
v___x_1486_ = lean_box(0);
v___x_1487_ = lean_obj_once(&l_Lean_MapDeclarationExtension_insert___redArg___closed__5, &l_Lean_MapDeclarationExtension_insert___redArg___closed__5_once, _init_l_Lean_MapDeclarationExtension_insert___redArg___closed__5);
v___x_1488_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1487_, v_toEnvExtension_1483_, v_env_1442_, v___x_1485_, v___x_1486_, v_allowOverwrite_1445_);
v_state_1489_ = lean_ctor_get(v___x_1488_, 1);
lean_inc(v_state_1489_);
lean_dec(v___x_1488_);
v___x_1490_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_declName_1443_, v_state_1489_);
lean_dec(v_state_1489_);
if (v___x_1490_ == 0)
{
goto v___jp_1446_;
}
else
{
lean_object* v___x_1491_; lean_object* v___x_1492_; lean_object* v___x_1493_; lean_object* v___x_1494_; lean_object* v___x_1495_; lean_object* v___x_1496_; lean_object* v___x_1497_; lean_object* v___x_1498_; lean_object* v___x_1499_; lean_object* v___x_1500_; lean_object* v___x_1501_; lean_object* v___x_1502_; lean_object* v___x_1503_; lean_object* v___x_1504_; lean_object* v___x_1505_; 
lean_inc(v_name_1484_);
lean_dec(v_val_1444_);
lean_dec_ref(v_ext_1441_);
v___x_1491_ = ((lean_object*)(l_Lean_TagDeclarationExtension_tag___closed__3));
v___x_1492_ = ((lean_object*)(l_Lean_MapDeclarationExtension_insert___redArg___closed__0));
v___x_1493_ = lean_unsigned_to_nat(313u);
v___x_1494_ = lean_unsigned_to_nat(4u);
v___x_1495_ = ((lean_object*)(l_Lean_MapDeclarationExtension_insert___redArg___closed__1));
v___x_1496_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_declName_1443_, v___x_1490_);
v___x_1497_ = lean_string_append(v___x_1495_, v___x_1496_);
lean_dec_ref(v___x_1496_);
v___x_1498_ = ((lean_object*)(l_Lean_MapDeclarationExtension_insert___redArg___closed__2));
v___x_1499_ = lean_string_append(v___x_1497_, v___x_1498_);
v___x_1500_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1484_, v___x_1490_);
v___x_1501_ = lean_string_append(v___x_1499_, v___x_1500_);
lean_dec_ref(v___x_1500_);
v___x_1502_ = ((lean_object*)(l_Lean_MapDeclarationExtension_insert___redArg___closed__6));
v___x_1503_ = lean_string_append(v___x_1501_, v___x_1502_);
v___x_1504_ = l_mkPanicMessageWithDecl(v___x_1491_, v___x_1492_, v___x_1493_, v___x_1494_, v___x_1503_);
lean_dec_ref(v___x_1503_);
v___x_1505_ = lean_panic_fn_borrowed(v_env_1442_, v___x_1504_);
lean_dec_ref(v_env_1442_);
return v___x_1505_;
}
}
else
{
goto v___jp_1446_;
}
}
v___jp_1446_:
{
lean_object* v_toEnvExtension_1447_; lean_object* v_addEntryFn_1448_; lean_object* v_asyncMode_1449_; uint8_t v_logWrites_1450_; lean_object* v___x_1451_; lean_object* v___f_1452_; uint8_t v___x_1453_; 
v_toEnvExtension_1447_ = lean_ctor_get(v_ext_1441_, 0);
lean_inc_ref(v_toEnvExtension_1447_);
v_addEntryFn_1448_ = lean_ctor_get(v_ext_1441_, 3);
lean_inc(v_addEntryFn_1448_);
lean_dec_ref(v_ext_1441_);
v_asyncMode_1449_ = lean_ctor_get(v_toEnvExtension_1447_, 2);
lean_inc(v_asyncMode_1449_);
v_logWrites_1450_ = lean_ctor_get_uint8(v_toEnvExtension_1447_, sizeof(void*)*6);
lean_inc(v_declName_1443_);
v___x_1451_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1451_, 0, v_declName_1443_);
lean_ctor_set(v___x_1451_, 1, v_val_1444_);
v___f_1452_ = lean_alloc_closure((void*)(l_Lean_MapDeclarationExtension_insert___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1452_, 0, v_addEntryFn_1448_);
lean_closure_set(v___f_1452_, 1, v___x_1451_);
v___x_1453_ = 1;
if (v_logWrites_1450_ == 0)
{
lean_object* v___x_1454_; 
v___x_1454_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1447_, v_env_1442_, v___f_1452_, v_asyncMode_1449_, v_declName_1443_, v___x_1453_);
lean_dec(v_asyncMode_1449_);
return v___x_1454_;
}
else
{
lean_object* v___x_1455_; lean_object* v___x_1456_; 
lean_inc(v_declName_1443_);
v___x_1455_ = l_Lean_Environment_logDeclChange(v_env_1442_, v_declName_1443_);
v___x_1456_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1447_, v___x_1455_, v___f_1452_, v_asyncMode_1449_, v_declName_1443_, v___x_1453_);
lean_dec(v_asyncMode_1449_);
return v___x_1456_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_insert___redArg___boxed(lean_object* v_ext_1506_, lean_object* v_env_1507_, lean_object* v_declName_1508_, lean_object* v_val_1509_, lean_object* v_allowOverwrite_1510_){
_start:
{
uint8_t v_allowOverwrite_boxed_1511_; lean_object* v_res_1512_; 
v_allowOverwrite_boxed_1511_ = lean_unbox(v_allowOverwrite_1510_);
v_res_1512_ = l_Lean_MapDeclarationExtension_insert___redArg(v_ext_1506_, v_env_1507_, v_declName_1508_, v_val_1509_, v_allowOverwrite_boxed_1511_);
return v_res_1512_;
}
}
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_insert(lean_object* v_00_u03b1_1513_, lean_object* v_ext_1514_, lean_object* v_env_1515_, lean_object* v_declName_1516_, lean_object* v_val_1517_, uint8_t v_allowOverwrite_1518_){
_start:
{
lean_object* v___x_1519_; 
v___x_1519_ = l_Lean_MapDeclarationExtension_insert___redArg(v_ext_1514_, v_env_1515_, v_declName_1516_, v_val_1517_, v_allowOverwrite_1518_);
return v___x_1519_;
}
}
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_insert___boxed(lean_object* v_00_u03b1_1520_, lean_object* v_ext_1521_, lean_object* v_env_1522_, lean_object* v_declName_1523_, lean_object* v_val_1524_, lean_object* v_allowOverwrite_1525_){
_start:
{
uint8_t v_allowOverwrite_boxed_1526_; lean_object* v_res_1527_; 
v_allowOverwrite_boxed_1526_ = lean_unbox(v_allowOverwrite_1525_);
v_res_1527_ = l_Lean_MapDeclarationExtension_insert(v_00_u03b1_1520_, v_ext_1521_, v_env_1522_, v_declName_1523_, v_val_1524_, v_allowOverwrite_boxed_1526_);
return v_res_1527_;
}
}
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_find_x3f___redArg(lean_object* v_ext_1528_, lean_object* v_env_1529_, lean_object* v_declName_1530_, lean_object* v_asyncMode_1531_, uint8_t v_level_1532_){
_start:
{
lean_object* v___x_1533_; lean_object* v___x_1534_; 
v___x_1533_ = lean_box(1);
v___x_1534_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1529_, v_declName_1530_);
if (!lean_is_scalar(v___x_1534_))
{
lean_object* v_val_1541_; lean_object* v___x_1542_; lean_object* v___x_1543_; 
v_val_1541_ = lean_ctor_get(v___x_1534_, 0);
lean_inc(v_val_1541_);
lean_dec_ref_known(v___x_1534_, 1);
v___x_1542_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_1533_, v_ext_1528_, v_env_1529_, v_val_1541_, v_level_1532_);
lean_dec(v_val_1541_);
v___x_1543_ = l_Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0___redArg(v___x_1542_, v_declName_1530_);
lean_dec(v_declName_1530_);
lean_dec_ref(v___x_1542_);
if (!lean_is_scalar(v___x_1543_))
{
lean_object* v_val_1545_; lean_object* v___x_1547_; uint8_t v_isShared_1548_; uint8_t v_isSharedCheck_1553_; 
v_val_1545_ = lean_ctor_get(v___x_1543_, 0);
v_isSharedCheck_1553_ = !lean_is_exclusive(v___x_1543_);
if (v_isSharedCheck_1553_ == 0)
{
v___x_1547_ = v___x_1543_;
v_isShared_1548_ = v_isSharedCheck_1553_;
goto v_resetjp_1546_;
}
else
{
lean_inc(v_val_1545_);
lean_dec(v___x_1543_);
v___x_1547_ = lean_box(0);
v_isShared_1548_ = v_isSharedCheck_1553_;
goto v_resetjp_1546_;
}
v_resetjp_1546_:
{
lean_object* v_snd_1549_; lean_object* v___x_1551_; 
v_snd_1549_ = lean_ctor_get(v_val_1545_, 1);
lean_inc(v_snd_1549_);
lean_dec(v_val_1545_);
if (v_isShared_1548_ == 0)
{
lean_ctor_set(v___x_1547_, 0, v_snd_1549_);
v___x_1551_ = v___x_1547_;
goto v_reusejp_1550_;
}
else
{
lean_object* v_reuseFailAlloc_1552_; 
v_reuseFailAlloc_1552_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1552_, 0, v_snd_1549_);
v___x_1551_ = v_reuseFailAlloc_1552_;
goto v_reusejp_1550_;
}
v_reusejp_1550_:
{
return v___x_1551_;
}
}
}
else
{
lean_object* v___x_1544_; 
v___x_1544_ = lean_box(0);
return v___x_1544_;
}
}
else
{
lean_object* v_toEnvExtension_1535_; uint8_t v___x_1536_; lean_object* v___x_1537_; lean_object* v___x_1538_; lean_object* v_state_1539_; lean_object* v___x_1540_; 
v_toEnvExtension_1535_ = lean_ctor_get(v_ext_1528_, 0);
v___x_1536_ = 0;
v___x_1537_ = lean_obj_once(&l_Lean_MapDeclarationExtension_insert___redArg___closed__5, &l_Lean_MapDeclarationExtension_insert___redArg___closed__5_once, _init_l_Lean_MapDeclarationExtension_insert___redArg___closed__5);
lean_inc(v_declName_1530_);
v___x_1538_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1537_, v_toEnvExtension_1535_, v_env_1529_, v_asyncMode_1531_, v_declName_1530_, v___x_1536_);
v_state_1539_ = lean_ctor_get(v___x_1538_, 1);
lean_inc(v_state_1539_);
lean_dec(v___x_1538_);
v___x_1540_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_state_1539_, v_declName_1530_);
lean_dec(v_declName_1530_);
lean_dec(v_state_1539_);
return v___x_1540_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_find_x3f___redArg___boxed(lean_object* v_ext_1554_, lean_object* v_env_1555_, lean_object* v_declName_1556_, lean_object* v_asyncMode_1557_, lean_object* v_level_1558_){
_start:
{
uint8_t v_level_boxed_1559_; lean_object* v_res_1560_; 
v_level_boxed_1559_ = lean_unbox(v_level_1558_);
v_res_1560_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v_ext_1554_, v_env_1555_, v_declName_1556_, v_asyncMode_1557_, v_level_boxed_1559_);
lean_dec(v_asyncMode_1557_);
lean_dec_ref(v_env_1555_);
lean_dec_ref(v_ext_1554_);
return v_res_1560_;
}
}
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_find_x3f(lean_object* v_00_u03b1_1561_, lean_object* v_inst_1562_, lean_object* v_ext_1563_, lean_object* v_env_1564_, lean_object* v_declName_1565_, lean_object* v_asyncMode_1566_, uint8_t v_level_1567_){
_start:
{
lean_object* v___x_1568_; 
v___x_1568_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v_ext_1563_, v_env_1564_, v_declName_1565_, v_asyncMode_1566_, v_level_1567_);
return v___x_1568_;
}
}
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_find_x3f___boxed(lean_object* v_00_u03b1_1569_, lean_object* v_inst_1570_, lean_object* v_ext_1571_, lean_object* v_env_1572_, lean_object* v_declName_1573_, lean_object* v_asyncMode_1574_, lean_object* v_level_1575_){
_start:
{
uint8_t v_level_boxed_1576_; lean_object* v_res_1577_; 
v_level_boxed_1576_ = lean_unbox(v_level_1575_);
v_res_1577_ = l_Lean_MapDeclarationExtension_find_x3f(v_00_u03b1_1569_, v_inst_1570_, v_ext_1571_, v_env_1572_, v_declName_1573_, v_asyncMode_1574_, v_level_boxed_1576_);
lean_dec(v_asyncMode_1574_);
lean_dec_ref(v_env_1572_);
lean_dec_ref(v_ext_1571_);
lean_dec(v_inst_1570_);
return v_res_1577_;
}
}
LEAN_EXPORT uint8_t l_Lean_MapDeclarationExtension_contains___redArg(lean_object* v_ext_1578_, lean_object* v_env_1579_, lean_object* v_declName_1580_, lean_object* v_asyncMode_1581_){
_start:
{
lean_object* v___x_1582_; lean_object* v___x_1583_; 
v___x_1582_ = lean_box(1);
v___x_1583_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1579_, v_declName_1580_);
if (!lean_is_scalar(v___x_1583_))
{
lean_object* v_val_1590_; uint8_t v___x_1591_; lean_object* v___x_1592_; lean_object* v___x_1593_; 
v_val_1590_ = lean_ctor_get(v___x_1583_, 0);
lean_inc(v_val_1590_);
lean_dec_ref_known(v___x_1583_, 1);
v___x_1591_ = 0;
v___x_1592_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_1582_, v_ext_1578_, v_env_1579_, v_val_1590_, v___x_1591_);
lean_dec(v_val_1590_);
v___x_1593_ = l_Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0___redArg(v___x_1592_, v_declName_1580_);
lean_dec(v_declName_1580_);
lean_dec_ref(v___x_1592_);
if (!lean_is_scalar(v___x_1593_))
{
uint8_t v___x_1595_; 
lean_dec_ref_known(v___x_1593_, 1);
v___x_1595_ = 1;
return v___x_1595_;
}
else
{
uint8_t v___x_1594_; 
v___x_1594_ = 0;
return v___x_1594_;
}
}
else
{
lean_object* v_toEnvExtension_1584_; uint8_t v___x_1585_; lean_object* v___x_1586_; lean_object* v___x_1587_; lean_object* v_state_1588_; uint8_t v___x_1589_; 
v_toEnvExtension_1584_ = lean_ctor_get(v_ext_1578_, 0);
v___x_1585_ = 0;
v___x_1586_ = lean_obj_once(&l_Lean_MapDeclarationExtension_insert___redArg___closed__5, &l_Lean_MapDeclarationExtension_insert___redArg___closed__5_once, _init_l_Lean_MapDeclarationExtension_insert___redArg___closed__5);
lean_inc(v_declName_1580_);
v___x_1587_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1586_, v_toEnvExtension_1584_, v_env_1579_, v_asyncMode_1581_, v_declName_1580_, v___x_1585_);
v_state_1588_ = lean_ctor_get(v___x_1587_, 1);
lean_inc(v_state_1588_);
lean_dec(v___x_1587_);
v___x_1589_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_declName_1580_, v_state_1588_);
lean_dec(v_state_1588_);
lean_dec(v_declName_1580_);
return v___x_1589_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_contains___redArg___boxed(lean_object* v_ext_1596_, lean_object* v_env_1597_, lean_object* v_declName_1598_, lean_object* v_asyncMode_1599_){
_start:
{
uint8_t v_res_1600_; lean_object* v_r_1601_; 
v_res_1600_ = l_Lean_MapDeclarationExtension_contains___redArg(v_ext_1596_, v_env_1597_, v_declName_1598_, v_asyncMode_1599_);
lean_dec(v_asyncMode_1599_);
lean_dec_ref(v_env_1597_);
lean_dec_ref(v_ext_1596_);
v_r_1601_ = lean_box(v_res_1600_);
return v_r_1601_;
}
}
LEAN_EXPORT uint8_t l_Lean_MapDeclarationExtension_contains(lean_object* v_00_u03b1_1602_, lean_object* v_inst_1603_, lean_object* v_ext_1604_, lean_object* v_env_1605_, lean_object* v_declName_1606_, lean_object* v_asyncMode_1607_){
_start:
{
uint8_t v___x_1608_; 
v___x_1608_ = l_Lean_MapDeclarationExtension_contains___redArg(v_ext_1604_, v_env_1605_, v_declName_1606_, v_asyncMode_1607_);
return v___x_1608_;
}
}
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_contains___boxed(lean_object* v_00_u03b1_1609_, lean_object* v_inst_1610_, lean_object* v_ext_1611_, lean_object* v_env_1612_, lean_object* v_declName_1613_, lean_object* v_asyncMode_1614_){
_start:
{
uint8_t v_res_1615_; lean_object* v_r_1616_; 
v_res_1615_ = l_Lean_MapDeclarationExtension_contains(v_00_u03b1_1609_, v_inst_1610_, v_ext_1611_, v_env_1612_, v_declName_1613_, v_asyncMode_1614_);
lean_dec(v_asyncMode_1614_);
lean_dec_ref(v_env_1612_);
lean_dec_ref(v_ext_1611_);
lean_dec(v_inst_1610_);
v_r_1616_ = lean_box(v_res_1615_);
return v_r_1616_;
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
