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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_registerPersistentEnvExtensionUnsafe___redArg(lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_registerSimplePersistentEnvExtension___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_registerSimplePersistentEnvExtension___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_registerSimplePersistentEnvExtension___redArg___lam__2, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___closed__0 = (const lean_object*)&l_Lean_registerSimplePersistentEnvExtension___redArg___closed__0_value;
static const lean_closure_object l_Lean_registerSimplePersistentEnvExtension___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_registerSimplePersistentEnvExtension___redArg___lam__3___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___closed__1 = (const lean_object*)&l_Lean_registerSimplePersistentEnvExtension___redArg___closed__1_value;
static const lean_array_object l_Lean_registerSimplePersistentEnvExtension___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___closed__2 = (const lean_object*)&l_Lean_registerSimplePersistentEnvExtension___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_registerSimplePersistentEnvExtension___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_registerSimplePersistentEnvExtension(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "(`Inhabited.default` for `IO.Error`)"};
static const lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__0___closed__0_value)}};
static const lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__0(lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_mkTagDeclarationExtension(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_mkTagDeclarationExtension___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_mkTagDeclarationExtension_spec__0(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_mkTagDeclarationExtension_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__0(lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__0(lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_mkMapDeclarationExtension___redArg___lam__4(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkMapDeclarationExtension___redArg___lam__5(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_mkMapDeclarationExtension___redArg(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkMapDeclarationExtension(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_registerSimplePersistentEnvExtension___redArg___lam__5(lean_object* v_addImportedFn_246_, lean_object* v___x_247_, lean_object* v_as_248_, lean_object* v___y_249_){
_start:
{
lean_object* v___f_251_; lean_object* v___x_252_; lean_object* v___x_253_; uint8_t v_tag_254_; 
v___f_251_ = lean_alloc_closure((void*)(l_Lean_registerSimplePersistentEnvExtension___redArg___lam__4), 3, 2);
lean_closure_set(v___f_251_, 0, v_addImportedFn_246_);
lean_closure_set(v___f_251_, 1, v_as_248_);
v___x_252_ = lean_mk_thunk(v___f_251_);
v___x_253_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_253_, 0, v___x_247_);
lean_ctor_set(v___x_253_, 1, v___x_252_);
v_tag_254_ = 0;
struct lean_results_1 _res = {v___x_253_, v_tag_254_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___lam__5___boxed(lean_object* v_addImportedFn_255_, lean_object* v___x_256_, lean_object* v_as_257_, lean_object* v___y_258_, lean_object* v___y_259_){
_start:
{
lean_object* v_res_260_; 
{
struct lean_results_1 _res = l_Lean_registerSimplePersistentEnvExtension___redArg___lam__5(v_addImportedFn_255_, v___x_256_, v_as_257_, v___y_258_);
v_res_260_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_260_, 0, _res.v0);
}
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
LEAN_EXPORT struct lean_results_1 l_Lean_registerSimplePersistentEnvExtension___redArg(lean_object* v_descr_296_){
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
lean_object* v_val_325_; lean_object* v___x_327_; uint8_t v_isShared_328_; uint8_t v_isSharedCheck_333_; 
v_val_325_ = lean_ctor_get(v_replay_x3f_304_, 0);
v_isSharedCheck_333_ = !lean_is_exclusive(v_replay_x3f_304_);
if (v_isSharedCheck_333_ == 0)
{
v___x_327_ = v_replay_x3f_304_;
v_isShared_328_ = v_isSharedCheck_333_;
goto v_resetjp_326_;
}
else
{
lean_inc(v_val_325_);
lean_dec(v_replay_x3f_304_);
v___x_327_ = lean_box(0);
v_isShared_328_ = v_isSharedCheck_333_;
goto v_resetjp_326_;
}
v_resetjp_326_:
{
lean_object* v___f_329_; lean_object* v___x_331_; 
v___f_329_ = lean_alloc_closure((void*)(l_Lean_registerSimplePersistentEnvExtension___redArg___lam__6___boxed), 5, 1);
lean_closure_set(v___f_329_, 0, v_val_325_);
if (v_isShared_328_ == 0)
{
lean_ctor_set(v___x_327_, 0, v___f_329_);
v___x_331_ = v___x_327_;
goto v_reusejp_330_;
}
else
{
lean_object* v_reuseFailAlloc_332_; 
v_reuseFailAlloc_332_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_332_, 0, v___f_329_);
v___x_331_ = v_reuseFailAlloc_332_;
goto v_reusejp_330_;
}
v_reusejp_330_:
{
v___y_318_ = v___x_331_;
goto v___jp_317_;
}
}
}
else
{
lean_object* v___x_324_; 
v___x_324_ = lean_box(0);
v___y_318_ = v___x_324_;
goto v___jp_317_;
}
v___jp_317_:
{
uint8_t v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; 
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
return l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_321_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg___boxed(lean_object* v_descr_334_, lean_object* v_a_335_){
_start:
{
lean_object* v_res_336_; 
{
struct lean_results_1 _res = l_Lean_registerSimplePersistentEnvExtension___redArg(v_descr_334_);
v_res_336_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_336_, 0, _res.v0);
}
return v_res_336_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_registerSimplePersistentEnvExtension(lean_object* v_00_u03b1_337_, lean_object* v_00_u03c3_338_, lean_object* v_inst_339_, lean_object* v_descr_340_){
_start:
{
return l_Lean_registerSimplePersistentEnvExtension___redArg(v_descr_340_);
}
}
LEAN_EXPORT lean_object* l_Lean_registerSimplePersistentEnvExtension___boxed(lean_object* v_00_u03b1_344_, lean_object* v_00_u03c3_345_, lean_object* v_inst_346_, lean_object* v_descr_347_, lean_object* v_a_348_){
_start:
{
lean_object* v_res_349_; 
{
struct lean_results_1 _res = l_Lean_registerSimplePersistentEnvExtension(v_00_u03b1_344_, v_00_u03c3_345_, v_inst_346_, v_descr_347_);
v_res_349_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_349_, 0, _res.v0);
}
lean_dec(v_inst_346_);
return v_res_349_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__0(lean_object* v_x_353_, lean_object* v___y_354_){
_start:
{
lean_object* v___x_356_; uint8_t v_tag_357_; 
v___x_356_ = ((lean_object*)(l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__0___closed__1));
v_tag_357_ = 1;
struct lean_results_1 _res = {v___x_356_, v_tag_357_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__0___boxed(lean_object* v_x_358_, lean_object* v___y_359_, lean_object* v___y_360_){
_start:
{
lean_object* v_res_361_; 
{
struct lean_results_1 _res = l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__0(v_x_358_, v___y_359_);
v_res_361_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_361_, 0, _res.v0);
}
lean_dec_ref(v___y_359_);
lean_dec_ref(v_x_358_);
return v_res_361_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__1(lean_object* v_s_362_, lean_object* v_x_363_){
_start:
{
lean_inc_ref(v_s_362_);
return v_s_362_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__1___boxed(lean_object* v_s_364_, lean_object* v_x_365_){
_start:
{
lean_object* v_res_366_; 
v_res_366_ = l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__1(v_s_364_, v_x_365_);
lean_dec(v_x_365_);
lean_dec_ref(v_s_364_);
return v_res_366_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__2(lean_object* v_x_369_, lean_object* v_x_370_){
_start:
{
lean_object* v___x_371_; 
v___x_371_ = ((lean_object*)(l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__2___closed__0));
return v___x_371_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__2___boxed(lean_object* v_x_372_, lean_object* v_x_373_){
_start:
{
lean_object* v_res_374_; 
v_res_374_ = l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__2(v_x_372_, v_x_373_);
lean_dec_ref(v_x_373_);
lean_dec_ref(v_x_372_);
return v_res_374_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__3(lean_object* v_x_375_){
_start:
{
lean_object* v___x_376_; 
v___x_376_ = lean_box(0);
return v___x_376_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__3___boxed(lean_object* v_x_377_){
_start:
{
lean_object* v_res_378_; 
v_res_378_ = l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__3(v_x_377_);
lean_dec_ref(v_x_377_);
return v_res_378_;
}
}
static lean_object* _init_l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__4(void){
_start:
{
lean_object* v___x_383_; 
v___x_383_ = l_Lean_instInhabitedEnvExtension_default___redArg();
return v___x_383_;
}
}
static lean_object* _init_l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__5(void){
_start:
{
lean_object* v___f_384_; lean_object* v___f_385_; lean_object* v___f_386_; lean_object* v___f_387_; lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; 
v___f_384_ = ((lean_object*)(l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__3));
v___f_385_ = ((lean_object*)(l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__2));
v___f_386_ = ((lean_object*)(l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__1));
v___f_387_ = ((lean_object*)(l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__0));
v___x_388_ = lean_box(0);
v___x_389_ = lean_obj_once(&l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__4, &l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__4_once, _init_l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__4);
v___x_390_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_390_, 0, v___x_389_);
lean_ctor_set(v___x_390_, 1, v___x_388_);
lean_ctor_set(v___x_390_, 2, v___f_387_);
lean_ctor_set(v___x_390_, 3, v___f_386_);
lean_ctor_set(v___x_390_, 4, v___f_385_);
lean_ctor_set(v___x_390_, 5, v___f_384_);
return v___x_390_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg(){
_start:
{
lean_object* v___x_392_; 
v___x_392_ = lean_obj_once(&l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__5, &l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__5_once, _init_l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__5);
return v___x_392_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___boxed(lean_object* v___dummy_393_){
_start:
{
lean_object* v_res_394_; 
v_res_394_ = l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg();
return v_res_394_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1(lean_object* v_00_u03b1_395_, lean_object* v_00_u03c3_396_){
_start:
{
lean_object* v___x_397_; 
v___x_397_ = lean_obj_once(&l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__5, &l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__5_once, _init_l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__5);
return v___x_397_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___redArg(){
_start:
{
lean_object* v___x_399_; 
v___x_399_ = lean_obj_once(&l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__5, &l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__5_once, _init_l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__5);
return v___x_399_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___redArg___boxed(lean_object* v___dummy_400_){
_start:
{
lean_object* v_res_401_; 
v_res_401_ = l_Lean_SimplePersistentEnvExtension_instInhabited___redArg();
return v_res_401_;
}
}
static lean_object* _init_l_Lean_SimplePersistentEnvExtension_instInhabited___closed__0(void){
_start:
{
lean_object* v___x_402_; 
v___x_402_ = l_Lean_SimplePersistentEnvExtension_instInhabited___redArg();
return v___x_402_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited(lean_object* v_00_u03b1_403_, lean_object* v_00_u03c3_404_, lean_object* v_inst_405_){
_start:
{
lean_object* v___x_406_; 
v___x_406_ = lean_obj_once(&l_Lean_SimplePersistentEnvExtension_instInhabited___closed__0, &l_Lean_SimplePersistentEnvExtension_instInhabited___closed__0_once, _init_l_Lean_SimplePersistentEnvExtension_instInhabited___closed__0);
return v___x_406_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_instInhabited___boxed(lean_object* v_00_u03b1_407_, lean_object* v_00_u03c3_408_, lean_object* v_inst_409_){
_start:
{
lean_object* v_res_410_; 
v_res_410_ = l_Lean_SimplePersistentEnvExtension_instInhabited(v_00_u03b1_407_, v_00_u03c3_408_, v_inst_409_);
lean_dec(v_inst_409_);
return v_res_410_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_getEntries___redArg(lean_object* v_inst_411_, lean_object* v_ext_412_, lean_object* v_env_413_, lean_object* v_asyncMode_414_){
_start:
{
lean_object* v_toEnvExtension_415_; lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; uint8_t v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v_state_423_; lean_object* v_fst_424_; 
v_toEnvExtension_415_ = lean_ctor_get(v_ext_412_, 0);
v___x_416_ = lean_box(0);
v___x_417_ = lean_thunk_pure(v_inst_411_);
v___x_418_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_418_, 0, v___x_416_);
lean_ctor_set(v___x_418_, 1, v___x_417_);
v___x_419_ = lean_box(0);
v___x_420_ = 0;
v___x_421_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_418_);
v___x_422_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_421_, v_toEnvExtension_415_, v_env_413_, v_asyncMode_414_, v___x_419_, v___x_420_);
lean_dec_ref(v___x_421_);
v_state_423_ = lean_ctor_get(v___x_422_, 1);
lean_inc(v_state_423_);
lean_dec(v___x_422_);
v_fst_424_ = lean_ctor_get(v_state_423_, 0);
lean_inc(v_fst_424_);
lean_dec(v_state_423_);
return v_fst_424_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_getEntries___redArg___boxed(lean_object* v_inst_425_, lean_object* v_ext_426_, lean_object* v_env_427_, lean_object* v_asyncMode_428_){
_start:
{
lean_object* v_res_429_; 
v_res_429_ = l_Lean_SimplePersistentEnvExtension_getEntries___redArg(v_inst_425_, v_ext_426_, v_env_427_, v_asyncMode_428_);
lean_dec(v_asyncMode_428_);
lean_dec_ref(v_env_427_);
lean_dec_ref(v_ext_426_);
return v_res_429_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_getEntries(lean_object* v_00_u03b1_430_, lean_object* v_00_u03c3_431_, lean_object* v_inst_432_, lean_object* v_ext_433_, lean_object* v_env_434_, lean_object* v_asyncMode_435_){
_start:
{
lean_object* v___x_436_; 
v___x_436_ = l_Lean_SimplePersistentEnvExtension_getEntries___redArg(v_inst_432_, v_ext_433_, v_env_434_, v_asyncMode_435_);
return v___x_436_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_getEntries___boxed(lean_object* v_00_u03b1_437_, lean_object* v_00_u03c3_438_, lean_object* v_inst_439_, lean_object* v_ext_440_, lean_object* v_env_441_, lean_object* v_asyncMode_442_){
_start:
{
lean_object* v_res_443_; 
v_res_443_ = l_Lean_SimplePersistentEnvExtension_getEntries(v_00_u03b1_437_, v_00_u03c3_438_, v_inst_439_, v_ext_440_, v_env_441_, v_asyncMode_442_);
lean_dec(v_asyncMode_442_);
lean_dec_ref(v_env_441_);
lean_dec_ref(v_ext_440_);
return v_res_443_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_getState___redArg(lean_object* v_inst_444_, lean_object* v_ext_445_, lean_object* v_env_446_, lean_object* v_asyncMode_447_, lean_object* v_asyncDecl_448_){
_start:
{
lean_object* v_toEnvExtension_449_; lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v___x_452_; uint8_t v___x_453_; lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v_state_456_; lean_object* v_snd_457_; lean_object* v___x_458_; 
v_toEnvExtension_449_ = lean_ctor_get(v_ext_445_, 0);
v___x_450_ = lean_box(0);
v___x_451_ = lean_thunk_pure(v_inst_444_);
v___x_452_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_452_, 0, v___x_450_);
lean_ctor_set(v___x_452_, 1, v___x_451_);
v___x_453_ = 0;
v___x_454_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_452_);
v___x_455_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_454_, v_toEnvExtension_449_, v_env_446_, v_asyncMode_447_, v_asyncDecl_448_, v___x_453_);
lean_dec_ref(v___x_454_);
v_state_456_ = lean_ctor_get(v___x_455_, 1);
lean_inc(v_state_456_);
lean_dec(v___x_455_);
v_snd_457_ = lean_ctor_get(v_state_456_, 1);
lean_inc(v_snd_457_);
lean_dec(v_state_456_);
v___x_458_ = lean_thunk_get_own(v_snd_457_);
lean_dec(v_snd_457_);
return v___x_458_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_getState___redArg___boxed(lean_object* v_inst_459_, lean_object* v_ext_460_, lean_object* v_env_461_, lean_object* v_asyncMode_462_, lean_object* v_asyncDecl_463_){
_start:
{
lean_object* v_res_464_; 
v_res_464_ = l_Lean_SimplePersistentEnvExtension_getState___redArg(v_inst_459_, v_ext_460_, v_env_461_, v_asyncMode_462_, v_asyncDecl_463_);
lean_dec(v_asyncMode_462_);
lean_dec_ref(v_env_461_);
lean_dec_ref(v_ext_460_);
return v_res_464_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_getState(lean_object* v_00_u03b1_465_, lean_object* v_00_u03c3_466_, lean_object* v_inst_467_, lean_object* v_ext_468_, lean_object* v_env_469_, lean_object* v_asyncMode_470_, lean_object* v_asyncDecl_471_){
_start:
{
lean_object* v_toEnvExtension_472_; lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; uint8_t v___x_476_; lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v_state_479_; lean_object* v_snd_480_; lean_object* v___x_481_; 
v_toEnvExtension_472_ = lean_ctor_get(v_ext_468_, 0);
v___x_473_ = lean_box(0);
v___x_474_ = lean_thunk_pure(v_inst_467_);
v___x_475_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_475_, 0, v___x_473_);
lean_ctor_set(v___x_475_, 1, v___x_474_);
v___x_476_ = 0;
v___x_477_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_475_);
v___x_478_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_477_, v_toEnvExtension_472_, v_env_469_, v_asyncMode_470_, v_asyncDecl_471_, v___x_476_);
lean_dec_ref(v___x_477_);
v_state_479_ = lean_ctor_get(v___x_478_, 1);
lean_inc(v_state_479_);
lean_dec(v___x_478_);
v_snd_480_ = lean_ctor_get(v_state_479_, 1);
lean_inc(v_snd_480_);
lean_dec(v_state_479_);
v___x_481_ = lean_thunk_get_own(v_snd_480_);
lean_dec(v_snd_480_);
return v___x_481_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_getState___boxed(lean_object* v_00_u03b1_482_, lean_object* v_00_u03c3_483_, lean_object* v_inst_484_, lean_object* v_ext_485_, lean_object* v_env_486_, lean_object* v_asyncMode_487_, lean_object* v_asyncDecl_488_){
_start:
{
lean_object* v_res_489_; 
v_res_489_ = l_Lean_SimplePersistentEnvExtension_getState(v_00_u03b1_482_, v_00_u03c3_483_, v_inst_484_, v_ext_485_, v_env_486_, v_asyncMode_487_, v_asyncDecl_488_);
lean_dec(v_asyncMode_487_);
lean_dec_ref(v_env_486_);
lean_dec_ref(v_ext_485_);
return v_res_489_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_setState___redArg___lam__0(lean_object* v_s_490_, lean_object* v_ps_491_){
_start:
{
lean_object* v_state_492_; lean_object* v_importedEntries_493_; lean_object* v___x_495_; uint8_t v_isShared_496_; uint8_t v_isSharedCheck_510_; 
v_state_492_ = lean_ctor_get(v_ps_491_, 1);
v_importedEntries_493_ = lean_ctor_get(v_ps_491_, 0);
v_isSharedCheck_510_ = !lean_is_exclusive(v_ps_491_);
if (v_isSharedCheck_510_ == 0)
{
v___x_495_ = v_ps_491_;
v_isShared_496_ = v_isSharedCheck_510_;
goto v_resetjp_494_;
}
else
{
lean_inc(v_state_492_);
lean_inc(v_importedEntries_493_);
lean_dec(v_ps_491_);
v___x_495_ = lean_box(0);
v_isShared_496_ = v_isSharedCheck_510_;
goto v_resetjp_494_;
}
v_resetjp_494_:
{
lean_object* v_fst_497_; lean_object* v___x_499_; uint8_t v_isShared_500_; uint8_t v_isSharedCheck_508_; 
v_fst_497_ = lean_ctor_get(v_state_492_, 0);
v_isSharedCheck_508_ = !lean_is_exclusive(v_state_492_);
if (v_isSharedCheck_508_ == 0)
{
lean_object* v_unused_509_; 
v_unused_509_ = lean_ctor_get(v_state_492_, 1);
lean_dec(v_unused_509_);
v___x_499_ = v_state_492_;
v_isShared_500_ = v_isSharedCheck_508_;
goto v_resetjp_498_;
}
else
{
lean_inc(v_fst_497_);
lean_dec(v_state_492_);
v___x_499_ = lean_box(0);
v_isShared_500_ = v_isSharedCheck_508_;
goto v_resetjp_498_;
}
v_resetjp_498_:
{
lean_object* v___x_501_; lean_object* v___x_503_; 
v___x_501_ = lean_thunk_pure(v_s_490_);
if (v_isShared_500_ == 0)
{
lean_ctor_set(v___x_499_, 1, v___x_501_);
v___x_503_ = v___x_499_;
goto v_reusejp_502_;
}
else
{
lean_object* v_reuseFailAlloc_507_; 
v_reuseFailAlloc_507_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_507_, 0, v_fst_497_);
lean_ctor_set(v_reuseFailAlloc_507_, 1, v___x_501_);
v___x_503_ = v_reuseFailAlloc_507_;
goto v_reusejp_502_;
}
v_reusejp_502_:
{
lean_object* v___x_505_; 
if (v_isShared_496_ == 0)
{
lean_ctor_set(v___x_495_, 1, v___x_503_);
v___x_505_ = v___x_495_;
goto v_reusejp_504_;
}
else
{
lean_object* v_reuseFailAlloc_506_; 
v_reuseFailAlloc_506_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_506_, 0, v_importedEntries_493_);
lean_ctor_set(v_reuseFailAlloc_506_, 1, v___x_503_);
v___x_505_ = v_reuseFailAlloc_506_;
goto v_reusejp_504_;
}
v_reusejp_504_:
{
return v___x_505_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_setState___redArg(lean_object* v_ext_511_, lean_object* v_env_512_, lean_object* v_s_513_){
_start:
{
lean_object* v_toEnvExtension_514_; lean_object* v_asyncMode_515_; uint8_t v_logWrites_516_; lean_object* v___f_517_; lean_object* v___x_518_; uint8_t v___x_519_; 
v_toEnvExtension_514_ = lean_ctor_get(v_ext_511_, 0);
lean_inc_ref(v_toEnvExtension_514_);
lean_dec_ref(v_ext_511_);
v_asyncMode_515_ = lean_ctor_get(v_toEnvExtension_514_, 2);
lean_inc(v_asyncMode_515_);
v_logWrites_516_ = lean_ctor_get_uint8(v_toEnvExtension_514_, sizeof(void*)*6);
v___f_517_ = lean_alloc_closure((void*)(l_Lean_SimplePersistentEnvExtension_setState___redArg___lam__0), 2, 1);
lean_closure_set(v___f_517_, 0, v_s_513_);
v___x_518_ = lean_box(0);
v___x_519_ = 1;
if (v_logWrites_516_ == 0)
{
lean_object* v___x_520_; 
v___x_520_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_514_, v_env_512_, v___f_517_, v_asyncMode_515_, v___x_518_, v___x_519_);
lean_dec(v_asyncMode_515_);
return v___x_520_;
}
else
{
lean_object* v___x_521_; lean_object* v___x_522_; 
lean_inc_ref(v_toEnvExtension_514_);
v___x_521_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_514_, v_env_512_);
lean_dec_ref(v_env_512_);
v___x_522_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_514_, v___x_521_, v___f_517_, v_asyncMode_515_, v___x_518_, v___x_519_);
lean_dec(v_asyncMode_515_);
return v___x_522_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_setState(lean_object* v_00_u03b1_523_, lean_object* v_00_u03c3_524_, lean_object* v_ext_525_, lean_object* v_env_526_, lean_object* v_s_527_){
_start:
{
lean_object* v___x_528_; 
v___x_528_ = l_Lean_SimplePersistentEnvExtension_setState___redArg(v_ext_525_, v_env_526_, v_s_527_);
return v___x_528_;
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_modifyState___redArg___lam__0(lean_object* v_f_529_, lean_object* v_ps_530_){
_start:
{
lean_object* v_state_531_; lean_object* v_importedEntries_532_; lean_object* v___x_534_; uint8_t v_isShared_535_; uint8_t v_isSharedCheck_551_; 
v_state_531_ = lean_ctor_get(v_ps_530_, 1);
v_importedEntries_532_ = lean_ctor_get(v_ps_530_, 0);
v_isSharedCheck_551_ = !lean_is_exclusive(v_ps_530_);
if (v_isSharedCheck_551_ == 0)
{
v___x_534_ = v_ps_530_;
v_isShared_535_ = v_isSharedCheck_551_;
goto v_resetjp_533_;
}
else
{
lean_inc(v_state_531_);
lean_inc(v_importedEntries_532_);
lean_dec(v_ps_530_);
v___x_534_ = lean_box(0);
v_isShared_535_ = v_isSharedCheck_551_;
goto v_resetjp_533_;
}
v_resetjp_533_:
{
lean_object* v_fst_536_; lean_object* v_snd_537_; lean_object* v___x_539_; uint8_t v_isShared_540_; uint8_t v_isSharedCheck_550_; 
v_fst_536_ = lean_ctor_get(v_state_531_, 0);
v_snd_537_ = lean_ctor_get(v_state_531_, 1);
v_isSharedCheck_550_ = !lean_is_exclusive(v_state_531_);
if (v_isSharedCheck_550_ == 0)
{
v___x_539_ = v_state_531_;
v_isShared_540_ = v_isSharedCheck_550_;
goto v_resetjp_538_;
}
else
{
lean_inc(v_snd_537_);
lean_inc(v_fst_536_);
lean_dec(v_state_531_);
v___x_539_ = lean_box(0);
v_isShared_540_ = v_isSharedCheck_550_;
goto v_resetjp_538_;
}
v_resetjp_538_:
{
lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_545_; 
v___x_541_ = lean_thunk_get_own(v_snd_537_);
lean_dec(v_snd_537_);
v___x_542_ = lean_apply_1(v_f_529_, v___x_541_);
v___x_543_ = lean_thunk_pure(v___x_542_);
if (v_isShared_540_ == 0)
{
lean_ctor_set(v___x_539_, 1, v___x_543_);
v___x_545_ = v___x_539_;
goto v_reusejp_544_;
}
else
{
lean_object* v_reuseFailAlloc_549_; 
v_reuseFailAlloc_549_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_549_, 0, v_fst_536_);
lean_ctor_set(v_reuseFailAlloc_549_, 1, v___x_543_);
v___x_545_ = v_reuseFailAlloc_549_;
goto v_reusejp_544_;
}
v_reusejp_544_:
{
lean_object* v___x_547_; 
if (v_isShared_535_ == 0)
{
lean_ctor_set(v___x_534_, 1, v___x_545_);
v___x_547_ = v___x_534_;
goto v_reusejp_546_;
}
else
{
lean_object* v_reuseFailAlloc_548_; 
v_reuseFailAlloc_548_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_548_, 0, v_importedEntries_532_);
lean_ctor_set(v_reuseFailAlloc_548_, 1, v___x_545_);
v___x_547_ = v_reuseFailAlloc_548_;
goto v_reusejp_546_;
}
v_reusejp_546_:
{
return v___x_547_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_modifyState___redArg(lean_object* v_ext_552_, lean_object* v_env_553_, lean_object* v_f_554_){
_start:
{
lean_object* v_toEnvExtension_555_; lean_object* v_asyncMode_556_; uint8_t v_logWrites_557_; lean_object* v___f_558_; lean_object* v___x_559_; uint8_t v___x_560_; 
v_toEnvExtension_555_ = lean_ctor_get(v_ext_552_, 0);
lean_inc_ref(v_toEnvExtension_555_);
lean_dec_ref(v_ext_552_);
v_asyncMode_556_ = lean_ctor_get(v_toEnvExtension_555_, 2);
lean_inc(v_asyncMode_556_);
v_logWrites_557_ = lean_ctor_get_uint8(v_toEnvExtension_555_, sizeof(void*)*6);
v___f_558_ = lean_alloc_closure((void*)(l_Lean_SimplePersistentEnvExtension_modifyState___redArg___lam__0), 2, 1);
lean_closure_set(v___f_558_, 0, v_f_554_);
v___x_559_ = lean_box(0);
v___x_560_ = 1;
if (v_logWrites_557_ == 0)
{
lean_object* v___x_561_; 
v___x_561_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_555_, v_env_553_, v___f_558_, v_asyncMode_556_, v___x_559_, v___x_560_);
lean_dec(v_asyncMode_556_);
return v___x_561_;
}
else
{
lean_object* v___x_562_; lean_object* v___x_563_; 
lean_inc_ref(v_toEnvExtension_555_);
v___x_562_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_555_, v_env_553_);
lean_dec_ref(v_env_553_);
v___x_563_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_555_, v___x_562_, v___f_558_, v_asyncMode_556_, v___x_559_, v___x_560_);
lean_dec(v_asyncMode_556_);
return v___x_563_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SimplePersistentEnvExtension_modifyState(lean_object* v_00_u03b1_564_, lean_object* v_00_u03c3_565_, lean_object* v_ext_566_, lean_object* v_env_567_, lean_object* v_f_568_){
_start:
{
lean_object* v___x_569_; 
v___x_569_ = l_Lean_SimplePersistentEnvExtension_modifyState___redArg(v_ext_566_, v_env_567_, v_f_568_);
return v___x_569_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___redArg(lean_object* v_key_570_, lean_object* v_entries_571_, lean_object* v_declName_572_, size_t v_lo_573_, size_t v_hi_574_){
_start:
{
size_t v___x_575_; size_t v___x_576_; size_t v_m_577_; lean_object* v_e_578_; lean_object* v___x_579_; uint8_t v___x_580_; 
v___x_575_ = lean_usize_add(v_lo_573_, v_hi_574_);
v___x_576_ = ((size_t)1ULL);
v_m_577_ = lean_usize_shift_right(v___x_575_, v___x_576_);
v_e_578_ = lean_array_uget_borrowed(v_entries_571_, v_m_577_);
lean_inc_ref(v_key_570_);
lean_inc(v_e_578_);
v___x_579_ = lean_apply_1(v_key_570_, v_e_578_);
v___x_580_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v___x_579_, v_declName_572_);
lean_dec(v___x_579_);
switch(v___x_580_)
{
case 0:
{
size_t v___x_581_; uint8_t v___x_582_; 
v___x_581_ = lean_usize_add(v_m_577_, v___x_576_);
v___x_582_ = lean_usize_dec_le(v___x_581_, v_hi_574_);
if (v___x_582_ == 0)
{
lean_object* v___x_583_; 
lean_dec_ref(v_key_570_);
v___x_583_ = lean_box(0);
return v___x_583_;
}
else
{
v_lo_573_ = v___x_581_;
goto _start;
}
}
case 1:
{
lean_object* v___x_585_; 
lean_dec_ref(v_key_570_);
lean_inc(v_e_578_);
v___x_585_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_585_, 0, v_e_578_);
return v___x_585_;
}
case 2:
{
uint8_t v___x_586_; 
v___x_586_ = lean_usize_dec_lt(v_lo_573_, v_m_577_);
if (v___x_586_ == 0)
{
lean_object* v___x_587_; 
lean_dec_ref(v_key_570_);
v___x_587_ = lean_box(0);
return v___x_587_;
}
else
{
size_t v___x_588_; 
v___x_588_ = lean_usize_sub(v_m_577_, v___x_576_);
v_hi_574_ = v___x_588_;
goto _start;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___redArg___boxed(lean_object* v_key_590_, lean_object* v_entries_591_, lean_object* v_declName_592_, lean_object* v_lo_593_, lean_object* v_hi_594_){
_start:
{
size_t v_lo_boxed_595_; size_t v_hi_boxed_596_; lean_object* v_res_597_; 
v_lo_boxed_595_ = lean_unbox_usize(v_lo_593_);
lean_dec(v_lo_593_);
v_hi_boxed_596_ = lean_unbox_usize(v_hi_594_);
lean_dec(v_hi_594_);
v_res_597_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___redArg(v_key_590_, v_entries_591_, v_declName_592_, v_lo_boxed_595_, v_hi_boxed_596_);
lean_dec(v_declName_592_);
lean_dec_ref(v_entries_591_);
return v_res_597_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize(lean_object* v_00_u03b1_598_, lean_object* v_key_599_, lean_object* v_entries_600_, lean_object* v_declName_601_, lean_object* v_hsize_602_, size_t v_lo_603_, size_t v_hi_604_, lean_object* v_hlo_605_, lean_object* v_hhi_606_){
_start:
{
lean_object* v___x_607_; 
v___x_607_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___redArg(v_key_599_, v_entries_600_, v_declName_601_, v_lo_603_, v_hi_604_);
return v___x_607_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___boxed(lean_object* v_00_u03b1_608_, lean_object* v_key_609_, lean_object* v_entries_610_, lean_object* v_declName_611_, lean_object* v_hsize_612_, lean_object* v_lo_613_, lean_object* v_hi_614_, lean_object* v_hlo_615_, lean_object* v_hhi_616_){
_start:
{
size_t v_lo_boxed_617_; size_t v_hi_boxed_618_; lean_object* v_res_619_; 
v_lo_boxed_617_ = lean_unbox_usize(v_lo_613_);
lean_dec(v_lo_613_);
v_hi_boxed_618_ = lean_unbox_usize(v_hi_614_);
lean_dec(v_hi_614_);
v_res_619_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize(v_00_u03b1_608_, v_key_609_, v_entries_610_, v_declName_611_, v_hsize_612_, v_lo_boxed_617_, v_hi_boxed_618_, v_hlo_615_, v_hhi_616_);
lean_dec(v_declName_611_);
lean_dec_ref(v_entries_610_);
return v_res_619_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___redArg(lean_object* v_key_620_, lean_object* v_entries_621_, lean_object* v_declName_622_, lean_object* v_lo_623_, lean_object* v_hi_624_){
_start:
{
lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v_m_627_; lean_object* v_e_628_; lean_object* v___x_629_; uint8_t v___x_630_; 
v___x_625_ = lean_nat_add(v_lo_623_, v_hi_624_);
v___x_626_ = lean_unsigned_to_nat(1u);
v_m_627_ = lean_nat_shiftr(v___x_625_, v___x_626_);
lean_dec(v___x_625_);
v_e_628_ = lean_array_fget_borrowed(v_entries_621_, v_m_627_);
lean_inc_ref(v_key_620_);
lean_inc(v_e_628_);
v___x_629_ = lean_apply_1(v_key_620_, v_e_628_);
v___x_630_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v___x_629_, v_declName_622_);
lean_dec(v___x_629_);
switch(v___x_630_)
{
case 0:
{
uint8_t v___x_631_; 
lean_dec(v_lo_623_);
v___x_631_ = lean_nat_dec_lt(v_m_627_, v_hi_624_);
if (v___x_631_ == 0)
{
lean_object* v___x_632_; 
lean_dec(v_m_627_);
lean_dec(v_hi_624_);
lean_dec_ref(v_key_620_);
v___x_632_ = lean_box(0);
return v___x_632_;
}
else
{
lean_object* v___x_633_; 
v___x_633_ = lean_nat_add(v_m_627_, v___x_626_);
lean_dec(v_m_627_);
v_lo_623_ = v___x_633_;
goto _start;
}
}
case 1:
{
lean_object* v___x_635_; 
lean_dec(v_m_627_);
lean_dec(v_hi_624_);
lean_dec(v_lo_623_);
lean_dec_ref(v_key_620_);
lean_inc(v_e_628_);
v___x_635_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_635_, 0, v_e_628_);
return v___x_635_;
}
case 2:
{
lean_object* v___x_636_; uint8_t v___x_637_; 
lean_dec(v_hi_624_);
v___x_636_ = lean_unsigned_to_nat(0u);
v___x_637_ = lean_nat_dec_eq(v_m_627_, v___x_636_);
if (v___x_637_ == 0)
{
lean_object* v___x_638_; uint8_t v___x_639_; 
v___x_638_ = lean_nat_sub(v_m_627_, v___x_626_);
lean_dec(v_m_627_);
v___x_639_ = lean_nat_dec_lt(v___x_638_, v_lo_623_);
if (v___x_639_ == 0)
{
v_hi_624_ = v___x_638_;
goto _start;
}
else
{
lean_object* v___x_641_; 
lean_dec(v___x_638_);
lean_dec(v_lo_623_);
lean_dec_ref(v_key_620_);
v___x_641_ = lean_box(0);
return v___x_641_;
}
}
else
{
lean_object* v___x_642_; 
lean_dec(v_m_627_);
lean_dec(v_lo_623_);
lean_dec_ref(v_key_620_);
v___x_642_ = lean_box(0);
return v___x_642_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___redArg___boxed(lean_object* v_key_643_, lean_object* v_entries_644_, lean_object* v_declName_645_, lean_object* v_lo_646_, lean_object* v_hi_647_){
_start:
{
lean_object* v_res_648_; 
v_res_648_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___redArg(v_key_643_, v_entries_644_, v_declName_645_, v_lo_646_, v_hi_647_);
lean_dec(v_declName_645_);
lean_dec_ref(v_entries_644_);
return v_res_648_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go(lean_object* v_00_u03b1_649_, lean_object* v_key_650_, lean_object* v_entries_651_, lean_object* v_declName_652_, lean_object* v_lo_653_, lean_object* v_hi_654_, lean_object* v_hlo_655_, lean_object* v_hhi_656_){
_start:
{
lean_object* v___x_657_; 
v___x_657_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___redArg(v_key_650_, v_entries_651_, v_declName_652_, v_lo_653_, v_hi_654_);
return v___x_657_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___boxed(lean_object* v_00_u03b1_658_, lean_object* v_key_659_, lean_object* v_entries_660_, lean_object* v_declName_661_, lean_object* v_lo_662_, lean_object* v_hi_663_, lean_object* v_hlo_664_, lean_object* v_hhi_665_){
_start:
{
lean_object* v_res_666_; 
v_res_666_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go(v_00_u03b1_658_, v_key_659_, v_entries_660_, v_declName_661_, v_lo_662_, v_hi_663_, v_hlo_664_, v_hhi_665_);
lean_dec(v_declName_661_);
lean_dec_ref(v_entries_660_);
return v_res_666_;
}
}
LEAN_EXPORT lean_object* l_Lean_findSortedByNameCore_x3f___redArg(lean_object* v_key_667_, lean_object* v_entries_668_, lean_object* v_declName_669_){
_start:
{
lean_object* v___x_670_; lean_object* v___x_671_; uint8_t v___x_672_; 
v___x_670_ = lean_unsigned_to_nat(0u);
v___x_671_ = lean_array_get_size(v_entries_668_);
v___x_672_ = lean_nat_dec_lt(v___x_670_, v___x_671_);
if (v___x_672_ == 0)
{
lean_object* v___x_673_; 
lean_dec_ref(v_key_667_);
v___x_673_ = lean_box(0);
return v___x_673_;
}
else
{
lean_object* v___x_674_; uint8_t v___x_675_; 
v___x_674_ = lean_unsigned_to_nat(2147483647u);
v___x_675_ = lean_nat_dec_lt(v___x_671_, v___x_674_);
if (v___x_675_ == 0)
{
lean_object* v___x_676_; lean_object* v___x_677_; lean_object* v___x_678_; 
v___x_676_ = lean_unsigned_to_nat(1u);
v___x_677_ = lean_nat_sub(v___x_671_, v___x_676_);
v___x_678_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___redArg(v_key_667_, v_entries_668_, v_declName_669_, v___x_670_, v___x_677_);
return v___x_678_;
}
else
{
size_t v___x_679_; lean_object* v___x_680_; lean_object* v___x_681_; size_t v___x_682_; lean_object* v___x_683_; 
v___x_679_ = ((size_t)0ULL);
v___x_680_ = lean_unsigned_to_nat(1u);
v___x_681_ = lean_nat_sub(v___x_671_, v___x_680_);
v___x_682_ = lean_usize_of_nat(v___x_681_);
lean_dec(v___x_681_);
v___x_683_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___redArg(v_key_667_, v_entries_668_, v_declName_669_, v___x_679_, v___x_682_);
return v___x_683_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_findSortedByNameCore_x3f___redArg___boxed(lean_object* v_key_684_, lean_object* v_entries_685_, lean_object* v_declName_686_){
_start:
{
lean_object* v_res_687_; 
v_res_687_ = l_Lean_findSortedByNameCore_x3f___redArg(v_key_684_, v_entries_685_, v_declName_686_);
lean_dec(v_declName_686_);
lean_dec_ref(v_entries_685_);
return v_res_687_;
}
}
LEAN_EXPORT lean_object* l_Lean_findSortedByNameCore_x3f(lean_object* v_00_u03b1_688_, lean_object* v_key_689_, lean_object* v_entries_690_, lean_object* v_declName_691_){
_start:
{
lean_object* v___x_692_; 
v___x_692_ = l_Lean_findSortedByNameCore_x3f___redArg(v_key_689_, v_entries_690_, v_declName_691_);
return v___x_692_;
}
}
LEAN_EXPORT lean_object* l_Lean_findSortedByNameCore_x3f___boxed(lean_object* v_00_u03b1_693_, lean_object* v_key_694_, lean_object* v_entries_695_, lean_object* v_declName_696_){
_start:
{
lean_object* v_res_697_; 
v_res_697_ = l_Lean_findSortedByNameCore_x3f(v_00_u03b1_693_, v_key_694_, v_entries_695_, v_declName_696_);
lean_dec(v_declName_696_);
lean_dec_ref(v_entries_695_);
return v_res_697_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___at___00Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0_spec__0___redArg(lean_object* v_entries_698_, lean_object* v_declName_699_, lean_object* v_lo_700_, lean_object* v_hi_701_){
_start:
{
lean_object* v___x_702_; lean_object* v___x_703_; lean_object* v_m_704_; lean_object* v_e_705_; lean_object* v_fst_706_; uint8_t v___x_707_; 
v___x_702_ = lean_nat_add(v_lo_700_, v_hi_701_);
v___x_703_ = lean_unsigned_to_nat(1u);
v_m_704_ = lean_nat_shiftr(v___x_702_, v___x_703_);
lean_dec(v___x_702_);
v_e_705_ = lean_array_fget_borrowed(v_entries_698_, v_m_704_);
v_fst_706_ = lean_ctor_get(v_e_705_, 0);
v___x_707_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_fst_706_, v_declName_699_);
switch(v___x_707_)
{
case 0:
{
uint8_t v___x_708_; 
lean_dec(v_lo_700_);
v___x_708_ = lean_nat_dec_lt(v_m_704_, v_hi_701_);
if (v___x_708_ == 0)
{
lean_object* v___x_709_; 
lean_dec(v_m_704_);
lean_dec(v_hi_701_);
v___x_709_ = lean_box(0);
return v___x_709_;
}
else
{
lean_object* v___x_710_; 
v___x_710_ = lean_nat_add(v_m_704_, v___x_703_);
lean_dec(v_m_704_);
v_lo_700_ = v___x_710_;
goto _start;
}
}
case 1:
{
lean_object* v___x_712_; 
lean_dec(v_m_704_);
lean_dec(v_hi_701_);
lean_dec(v_lo_700_);
lean_inc(v_e_705_);
v___x_712_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_712_, 0, v_e_705_);
return v___x_712_;
}
case 2:
{
lean_object* v___x_713_; uint8_t v___x_714_; 
lean_dec(v_hi_701_);
v___x_713_ = lean_unsigned_to_nat(0u);
v___x_714_ = lean_nat_dec_eq(v_m_704_, v___x_713_);
if (v___x_714_ == 0)
{
lean_object* v___x_715_; uint8_t v___x_716_; 
v___x_715_ = lean_nat_sub(v_m_704_, v___x_703_);
lean_dec(v_m_704_);
v___x_716_ = lean_nat_dec_lt(v___x_715_, v_lo_700_);
if (v___x_716_ == 0)
{
v_hi_701_ = v___x_715_;
goto _start;
}
else
{
lean_object* v___x_718_; 
lean_dec(v___x_715_);
lean_dec(v_lo_700_);
v___x_718_ = lean_box(0);
return v___x_718_;
}
}
else
{
lean_object* v___x_719_; 
lean_dec(v_m_704_);
lean_dec(v_lo_700_);
v___x_719_ = lean_box(0);
return v___x_719_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___at___00Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_entries_720_, lean_object* v_declName_721_, lean_object* v_lo_722_, lean_object* v_hi_723_){
_start:
{
lean_object* v_res_724_; 
v_res_724_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___at___00Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0_spec__0___redArg(v_entries_720_, v_declName_721_, v_lo_722_, v_hi_723_);
lean_dec(v_declName_721_);
lean_dec_ref(v_entries_720_);
return v_res_724_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___at___00Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0_spec__1___redArg(lean_object* v_entries_725_, lean_object* v_declName_726_, size_t v_lo_727_, size_t v_hi_728_){
_start:
{
size_t v___x_729_; size_t v___x_730_; size_t v_m_731_; lean_object* v_e_732_; lean_object* v_fst_733_; uint8_t v___x_734_; 
v___x_729_ = lean_usize_add(v_lo_727_, v_hi_728_);
v___x_730_ = ((size_t)1ULL);
v_m_731_ = lean_usize_shift_right(v___x_729_, v___x_730_);
v_e_732_ = lean_array_uget_borrowed(v_entries_725_, v_m_731_);
v_fst_733_ = lean_ctor_get(v_e_732_, 0);
v___x_734_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_fst_733_, v_declName_726_);
switch(v___x_734_)
{
case 0:
{
size_t v___x_735_; uint8_t v___x_736_; 
v___x_735_ = lean_usize_add(v_m_731_, v___x_730_);
v___x_736_ = lean_usize_dec_le(v___x_735_, v_hi_728_);
if (v___x_736_ == 0)
{
lean_object* v___x_737_; 
v___x_737_ = lean_box(0);
return v___x_737_;
}
else
{
v_lo_727_ = v___x_735_;
goto _start;
}
}
case 1:
{
lean_object* v___x_739_; 
lean_inc(v_e_732_);
v___x_739_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_739_, 0, v_e_732_);
return v___x_739_;
}
case 2:
{
uint8_t v___x_740_; 
v___x_740_ = lean_usize_dec_lt(v_lo_727_, v_m_731_);
if (v___x_740_ == 0)
{
lean_object* v___x_741_; 
v___x_741_ = lean_box(0);
return v___x_741_;
}
else
{
size_t v___x_742_; 
v___x_742_ = lean_usize_sub(v_m_731_, v___x_730_);
v_hi_728_ = v___x_742_;
goto _start;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___at___00Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0_spec__1___redArg___boxed(lean_object* v_entries_744_, lean_object* v_declName_745_, lean_object* v_lo_746_, lean_object* v_hi_747_){
_start:
{
size_t v_lo_boxed_748_; size_t v_hi_boxed_749_; lean_object* v_res_750_; 
v_lo_boxed_748_ = lean_unbox_usize(v_lo_746_);
lean_dec(v_lo_746_);
v_hi_boxed_749_ = lean_unbox_usize(v_hi_747_);
lean_dec(v_hi_747_);
v_res_750_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___at___00Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0_spec__1___redArg(v_entries_744_, v_declName_745_, v_lo_boxed_748_, v_hi_boxed_749_);
lean_dec(v_declName_745_);
lean_dec_ref(v_entries_744_);
return v_res_750_;
}
}
LEAN_EXPORT lean_object* l_Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0___redArg(lean_object* v_entries_751_, lean_object* v_declName_752_){
_start:
{
lean_object* v___x_753_; lean_object* v___x_754_; uint8_t v___x_755_; 
v___x_753_ = lean_unsigned_to_nat(0u);
v___x_754_ = lean_array_get_size(v_entries_751_);
v___x_755_ = lean_nat_dec_lt(v___x_753_, v___x_754_);
if (v___x_755_ == 0)
{
lean_object* v___x_756_; 
v___x_756_ = lean_box(0);
return v___x_756_;
}
else
{
lean_object* v___x_757_; uint8_t v___x_758_; 
v___x_757_ = lean_unsigned_to_nat(2147483647u);
v___x_758_ = lean_nat_dec_lt(v___x_754_, v___x_757_);
if (v___x_758_ == 0)
{
lean_object* v___x_759_; lean_object* v___x_760_; lean_object* v___x_761_; 
v___x_759_ = lean_unsigned_to_nat(1u);
v___x_760_ = lean_nat_sub(v___x_754_, v___x_759_);
v___x_761_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___at___00Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0_spec__0___redArg(v_entries_751_, v_declName_752_, v___x_753_, v___x_760_);
return v___x_761_;
}
else
{
size_t v___x_762_; lean_object* v___x_763_; lean_object* v___x_764_; size_t v___x_765_; lean_object* v___x_766_; 
v___x_762_ = ((size_t)0ULL);
v___x_763_ = lean_unsigned_to_nat(1u);
v___x_764_ = lean_nat_sub(v___x_754_, v___x_763_);
v___x_765_ = lean_usize_of_nat(v___x_764_);
lean_dec(v___x_764_);
v___x_766_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___at___00Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0_spec__1___redArg(v_entries_751_, v_declName_752_, v___x_762_, v___x_765_);
return v___x_766_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0___redArg___boxed(lean_object* v_entries_767_, lean_object* v_declName_768_){
_start:
{
lean_object* v_res_769_; 
v_res_769_ = l_Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0___redArg(v_entries_767_, v_declName_768_);
lean_dec(v_declName_768_);
lean_dec_ref(v_entries_767_);
return v_res_769_;
}
}
LEAN_EXPORT lean_object* l_Lean_findSortedByName_x3f___redArg(lean_object* v_entries_770_, lean_object* v_declName_771_){
_start:
{
lean_object* v___x_772_; 
v___x_772_ = l_Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0___redArg(v_entries_770_, v_declName_771_);
return v___x_772_;
}
}
LEAN_EXPORT lean_object* l_Lean_findSortedByName_x3f___redArg___boxed(lean_object* v_entries_773_, lean_object* v_declName_774_){
_start:
{
lean_object* v_res_775_; 
v_res_775_ = l_Lean_findSortedByName_x3f___redArg(v_entries_773_, v_declName_774_);
lean_dec(v_declName_774_);
lean_dec_ref(v_entries_773_);
return v_res_775_;
}
}
LEAN_EXPORT lean_object* l_Lean_findSortedByName_x3f(lean_object* v_00_u03b1_776_, lean_object* v_entries_777_, lean_object* v_declName_778_){
_start:
{
lean_object* v___x_779_; 
v___x_779_ = l_Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0___redArg(v_entries_777_, v_declName_778_);
return v___x_779_;
}
}
LEAN_EXPORT lean_object* l_Lean_findSortedByName_x3f___boxed(lean_object* v_00_u03b1_780_, lean_object* v_entries_781_, lean_object* v_declName_782_){
_start:
{
lean_object* v_res_783_; 
v_res_783_ = l_Lean_findSortedByName_x3f(v_00_u03b1_780_, v_entries_781_, v_declName_782_);
lean_dec(v_declName_782_);
lean_dec_ref(v_entries_781_);
return v_res_783_;
}
}
LEAN_EXPORT lean_object* l_Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0(lean_object* v_00_u03b1_784_, lean_object* v_entries_785_, lean_object* v_declName_786_){
_start:
{
lean_object* v___x_787_; 
v___x_787_ = l_Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0___redArg(v_entries_785_, v_declName_786_);
return v___x_787_;
}
}
LEAN_EXPORT lean_object* l_Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0___boxed(lean_object* v_00_u03b1_788_, lean_object* v_entries_789_, lean_object* v_declName_790_){
_start:
{
lean_object* v_res_791_; 
v_res_791_ = l_Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0(v_00_u03b1_788_, v_entries_789_, v_declName_790_);
lean_dec(v_declName_790_);
lean_dec_ref(v_entries_789_);
return v_res_791_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___at___00Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0_spec__0(lean_object* v_00_u03b1_792_, lean_object* v_entries_793_, lean_object* v_declName_794_, lean_object* v_lo_795_, lean_object* v_hi_796_, lean_object* v_hlo_797_, lean_object* v_hhi_798_){
_start:
{
lean_object* v___x_799_; 
v___x_799_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___at___00Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0_spec__0___redArg(v_entries_793_, v_declName_794_, v_lo_795_, v_hi_796_);
return v___x_799_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___at___00Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b1_800_, lean_object* v_entries_801_, lean_object* v_declName_802_, lean_object* v_lo_803_, lean_object* v_hi_804_, lean_object* v_hlo_805_, lean_object* v_hhi_806_){
_start:
{
lean_object* v_res_807_; 
v_res_807_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___at___00Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0_spec__0(v_00_u03b1_800_, v_entries_801_, v_declName_802_, v_lo_803_, v_hi_804_, v_hlo_805_, v_hhi_806_);
lean_dec(v_declName_802_);
lean_dec_ref(v_entries_801_);
return v_res_807_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___at___00Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0_spec__1(lean_object* v_00_u03b1_808_, lean_object* v_entries_809_, lean_object* v_declName_810_, lean_object* v_hsize_811_, size_t v_lo_812_, size_t v_hi_813_, lean_object* v_hlo_814_, lean_object* v_hhi_815_){
_start:
{
lean_object* v___x_816_; 
v___x_816_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___at___00Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0_spec__1___redArg(v_entries_809_, v_declName_810_, v_lo_812_, v_hi_813_);
return v___x_816_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___at___00Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0_spec__1___boxed(lean_object* v_00_u03b1_817_, lean_object* v_entries_818_, lean_object* v_declName_819_, lean_object* v_hsize_820_, lean_object* v_lo_821_, lean_object* v_hi_822_, lean_object* v_hlo_823_, lean_object* v_hhi_824_){
_start:
{
size_t v_lo_boxed_825_; size_t v_hi_boxed_826_; lean_object* v_res_827_; 
v_lo_boxed_825_ = lean_unbox_usize(v_lo_821_);
lean_dec(v_lo_821_);
v_hi_boxed_826_ = lean_unbox_usize(v_hi_822_);
lean_dec(v_hi_822_);
v_res_827_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___at___00Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0_spec__1(v_00_u03b1_817_, v_entries_818_, v_declName_819_, v_hsize_820_, v_lo_boxed_825_, v_hi_boxed_826_, v_hlo_823_, v_hhi_824_);
lean_dec(v_declName_819_);
lean_dec_ref(v_entries_818_);
return v_res_827_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findByName_x3f_go___redArg(lean_object* v_entries_828_, lean_object* v_declName_829_, lean_object* v_i_830_){
_start:
{
lean_object* v___x_831_; uint8_t v___x_832_; 
v___x_831_ = lean_array_get_size(v_entries_828_);
v___x_832_ = lean_nat_dec_lt(v_i_830_, v___x_831_);
if (v___x_832_ == 0)
{
lean_object* v___x_833_; 
lean_dec(v_i_830_);
v___x_833_ = lean_box(0);
return v___x_833_;
}
else
{
lean_object* v_e_834_; lean_object* v_fst_835_; uint8_t v___x_836_; 
v_e_834_ = lean_array_fget_borrowed(v_entries_828_, v_i_830_);
v_fst_835_ = lean_ctor_get(v_e_834_, 0);
v___x_836_ = lean_name_eq(v_fst_835_, v_declName_829_);
if (v___x_836_ == 0)
{
lean_object* v___x_837_; lean_object* v___x_838_; 
v___x_837_ = lean_unsigned_to_nat(1u);
v___x_838_ = lean_nat_add(v_i_830_, v___x_837_);
lean_dec(v_i_830_);
v_i_830_ = v___x_838_;
goto _start;
}
else
{
lean_object* v___x_840_; 
lean_dec(v_i_830_);
lean_inc(v_e_834_);
v___x_840_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_840_, 0, v_e_834_);
return v___x_840_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findByName_x3f_go___redArg___boxed(lean_object* v_entries_841_, lean_object* v_declName_842_, lean_object* v_i_843_){
_start:
{
lean_object* v_res_844_; 
v_res_844_ = l___private_Lean_EnvExtension_0__Lean_findByName_x3f_go___redArg(v_entries_841_, v_declName_842_, v_i_843_);
lean_dec(v_declName_842_);
lean_dec_ref(v_entries_841_);
return v_res_844_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findByName_x3f_go(lean_object* v_00_u03b1_845_, lean_object* v_entries_846_, lean_object* v_declName_847_, lean_object* v_i_848_){
_start:
{
lean_object* v___x_849_; 
v___x_849_ = l___private_Lean_EnvExtension_0__Lean_findByName_x3f_go___redArg(v_entries_846_, v_declName_847_, v_i_848_);
return v___x_849_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findByName_x3f_go___boxed(lean_object* v_00_u03b1_850_, lean_object* v_entries_851_, lean_object* v_declName_852_, lean_object* v_i_853_){
_start:
{
lean_object* v_res_854_; 
v_res_854_ = l___private_Lean_EnvExtension_0__Lean_findByName_x3f_go(v_00_u03b1_850_, v_entries_851_, v_declName_852_, v_i_853_);
lean_dec(v_declName_852_);
lean_dec_ref(v_entries_851_);
return v_res_854_;
}
}
LEAN_EXPORT lean_object* l_Lean_findByName_x3f___redArg(lean_object* v_entries_855_, lean_object* v_declName_856_){
_start:
{
lean_object* v___x_857_; lean_object* v___x_858_; 
v___x_857_ = lean_unsigned_to_nat(0u);
v___x_858_ = l___private_Lean_EnvExtension_0__Lean_findByName_x3f_go___redArg(v_entries_855_, v_declName_856_, v___x_857_);
return v___x_858_;
}
}
LEAN_EXPORT lean_object* l_Lean_findByName_x3f___redArg___boxed(lean_object* v_entries_859_, lean_object* v_declName_860_){
_start:
{
lean_object* v_res_861_; 
v_res_861_ = l_Lean_findByName_x3f___redArg(v_entries_859_, v_declName_860_);
lean_dec(v_declName_860_);
lean_dec_ref(v_entries_859_);
return v_res_861_;
}
}
LEAN_EXPORT lean_object* l_Lean_findByName_x3f(lean_object* v_00_u03b1_862_, lean_object* v_entries_863_, lean_object* v_declName_864_){
_start:
{
lean_object* v___x_865_; 
v___x_865_ = l_Lean_findByName_x3f___redArg(v_entries_863_, v_declName_864_);
return v___x_865_;
}
}
LEAN_EXPORT lean_object* l_Lean_findByName_x3f___boxed(lean_object* v_00_u03b1_866_, lean_object* v_entries_867_, lean_object* v_declName_868_){
_start:
{
lean_object* v_res_869_; 
v_res_869_ = l_Lean_findByName_x3f(v_00_u03b1_866_, v_entries_867_, v_declName_868_);
lean_dec(v_declName_868_);
lean_dec_ref(v_entries_867_);
return v_res_869_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_EnvExtension_0__Lean_containsSortedName_goUSize___redArg(lean_object* v_names_870_, lean_object* v_declName_871_, size_t v_lo_872_, size_t v_hi_873_){
_start:
{
size_t v___x_874_; size_t v___x_875_; size_t v_m_876_; lean_object* v___x_877_; uint8_t v___x_878_; 
v___x_874_ = lean_usize_add(v_lo_872_, v_hi_873_);
v___x_875_ = ((size_t)1ULL);
v_m_876_ = lean_usize_shift_right(v___x_874_, v___x_875_);
v___x_877_ = lean_array_uget_borrowed(v_names_870_, v_m_876_);
v___x_878_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v___x_877_, v_declName_871_);
switch(v___x_878_)
{
case 0:
{
size_t v___x_879_; uint8_t v___x_880_; 
v___x_879_ = lean_usize_add(v_m_876_, v___x_875_);
v___x_880_ = lean_usize_dec_le(v___x_879_, v_hi_873_);
if (v___x_880_ == 0)
{
return v___x_880_;
}
else
{
v_lo_872_ = v___x_879_;
goto _start;
}
}
case 1:
{
uint8_t v___x_882_; 
v___x_882_ = 1;
return v___x_882_;
}
case 2:
{
uint8_t v___x_883_; 
v___x_883_ = lean_usize_dec_lt(v_lo_872_, v_m_876_);
if (v___x_883_ == 0)
{
return v___x_883_;
}
else
{
size_t v___x_884_; 
v___x_884_ = lean_usize_sub(v_m_876_, v___x_875_);
v_hi_873_ = v___x_884_;
goto _start;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_containsSortedName_goUSize___redArg___boxed(lean_object* v_names_886_, lean_object* v_declName_887_, lean_object* v_lo_888_, lean_object* v_hi_889_){
_start:
{
size_t v_lo_boxed_890_; size_t v_hi_boxed_891_; uint8_t v_res_892_; lean_object* v_r_893_; 
v_lo_boxed_890_ = lean_unbox_usize(v_lo_888_);
lean_dec(v_lo_888_);
v_hi_boxed_891_ = lean_unbox_usize(v_hi_889_);
lean_dec(v_hi_889_);
v_res_892_ = l___private_Lean_EnvExtension_0__Lean_containsSortedName_goUSize___redArg(v_names_886_, v_declName_887_, v_lo_boxed_890_, v_hi_boxed_891_);
lean_dec(v_declName_887_);
lean_dec_ref(v_names_886_);
v_r_893_ = lean_box(v_res_892_);
return v_r_893_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_EnvExtension_0__Lean_containsSortedName_goUSize(lean_object* v_names_894_, lean_object* v_declName_895_, lean_object* v_hsize_896_, size_t v_lo_897_, size_t v_hi_898_, lean_object* v_hlo_899_, lean_object* v_hhi_900_){
_start:
{
uint8_t v___x_901_; 
v___x_901_ = l___private_Lean_EnvExtension_0__Lean_containsSortedName_goUSize___redArg(v_names_894_, v_declName_895_, v_lo_897_, v_hi_898_);
return v___x_901_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_containsSortedName_goUSize___boxed(lean_object* v_names_902_, lean_object* v_declName_903_, lean_object* v_hsize_904_, lean_object* v_lo_905_, lean_object* v_hi_906_, lean_object* v_hlo_907_, lean_object* v_hhi_908_){
_start:
{
size_t v_lo_boxed_909_; size_t v_hi_boxed_910_; uint8_t v_res_911_; lean_object* v_r_912_; 
v_lo_boxed_909_ = lean_unbox_usize(v_lo_905_);
lean_dec(v_lo_905_);
v_hi_boxed_910_ = lean_unbox_usize(v_hi_906_);
lean_dec(v_hi_906_);
v_res_911_ = l___private_Lean_EnvExtension_0__Lean_containsSortedName_goUSize(v_names_902_, v_declName_903_, v_hsize_904_, v_lo_boxed_909_, v_hi_boxed_910_, v_hlo_907_, v_hhi_908_);
lean_dec(v_declName_903_);
lean_dec_ref(v_names_902_);
v_r_912_ = lean_box(v_res_911_);
return v_r_912_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_EnvExtension_0__Lean_containsSortedName_go___redArg(lean_object* v_names_913_, lean_object* v_declName_914_, lean_object* v_lo_915_, lean_object* v_hi_916_){
_start:
{
lean_object* v___x_917_; lean_object* v___x_918_; lean_object* v_m_919_; lean_object* v___x_920_; uint8_t v___x_921_; 
v___x_917_ = lean_nat_add(v_lo_915_, v_hi_916_);
v___x_918_ = lean_unsigned_to_nat(1u);
v_m_919_ = lean_nat_shiftr(v___x_917_, v___x_918_);
lean_dec(v___x_917_);
v___x_920_ = lean_array_fget_borrowed(v_names_913_, v_m_919_);
v___x_921_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v___x_920_, v_declName_914_);
switch(v___x_921_)
{
case 0:
{
uint8_t v___x_922_; 
lean_dec(v_lo_915_);
v___x_922_ = lean_nat_dec_lt(v_m_919_, v_hi_916_);
if (v___x_922_ == 0)
{
lean_dec(v_m_919_);
lean_dec(v_hi_916_);
return v___x_922_;
}
else
{
lean_object* v___x_923_; 
v___x_923_ = lean_nat_add(v_m_919_, v___x_918_);
lean_dec(v_m_919_);
v_lo_915_ = v___x_923_;
goto _start;
}
}
case 1:
{
uint8_t v___x_925_; 
lean_dec(v_m_919_);
lean_dec(v_hi_916_);
lean_dec(v_lo_915_);
v___x_925_ = 1;
return v___x_925_;
}
case 2:
{
lean_object* v___x_926_; uint8_t v___x_927_; 
lean_dec(v_hi_916_);
v___x_926_ = lean_unsigned_to_nat(0u);
v___x_927_ = lean_nat_dec_eq(v_m_919_, v___x_926_);
if (v___x_927_ == 0)
{
lean_object* v___x_928_; uint8_t v___x_929_; 
v___x_928_ = lean_nat_sub(v_m_919_, v___x_918_);
lean_dec(v_m_919_);
v___x_929_ = lean_nat_dec_lt(v___x_928_, v_lo_915_);
if (v___x_929_ == 0)
{
v_hi_916_ = v___x_928_;
goto _start;
}
else
{
lean_dec(v___x_928_);
lean_dec(v_lo_915_);
return v___x_927_;
}
}
else
{
uint8_t v___x_931_; 
lean_dec(v_m_919_);
lean_dec(v_lo_915_);
v___x_931_ = 0;
return v___x_931_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_containsSortedName_go___redArg___boxed(lean_object* v_names_932_, lean_object* v_declName_933_, lean_object* v_lo_934_, lean_object* v_hi_935_){
_start:
{
uint8_t v_res_936_; lean_object* v_r_937_; 
v_res_936_ = l___private_Lean_EnvExtension_0__Lean_containsSortedName_go___redArg(v_names_932_, v_declName_933_, v_lo_934_, v_hi_935_);
lean_dec(v_declName_933_);
lean_dec_ref(v_names_932_);
v_r_937_ = lean_box(v_res_936_);
return v_r_937_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_EnvExtension_0__Lean_containsSortedName_go(lean_object* v_names_938_, lean_object* v_declName_939_, lean_object* v_lo_940_, lean_object* v_hi_941_, lean_object* v_hlo_942_, lean_object* v_hhi_943_){
_start:
{
uint8_t v___x_944_; 
v___x_944_ = l___private_Lean_EnvExtension_0__Lean_containsSortedName_go___redArg(v_names_938_, v_declName_939_, v_lo_940_, v_hi_941_);
return v___x_944_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_containsSortedName_go___boxed(lean_object* v_names_945_, lean_object* v_declName_946_, lean_object* v_lo_947_, lean_object* v_hi_948_, lean_object* v_hlo_949_, lean_object* v_hhi_950_){
_start:
{
uint8_t v_res_951_; lean_object* v_r_952_; 
v_res_951_ = l___private_Lean_EnvExtension_0__Lean_containsSortedName_go(v_names_945_, v_declName_946_, v_lo_947_, v_hi_948_, v_hlo_949_, v_hhi_950_);
lean_dec(v_declName_946_);
lean_dec_ref(v_names_945_);
v_r_952_ = lean_box(v_res_951_);
return v_r_952_;
}
}
LEAN_EXPORT uint8_t l_Lean_containsSortedName(lean_object* v_names_953_, lean_object* v_declName_954_){
_start:
{
lean_object* v___x_955_; lean_object* v___x_956_; uint8_t v___x_957_; 
v___x_955_ = lean_unsigned_to_nat(0u);
v___x_956_ = lean_array_get_size(v_names_953_);
v___x_957_ = lean_nat_dec_lt(v___x_955_, v___x_956_);
if (v___x_957_ == 0)
{
return v___x_957_;
}
else
{
lean_object* v___x_958_; uint8_t v___x_959_; 
v___x_958_ = lean_unsigned_to_nat(2147483647u);
v___x_959_ = lean_nat_dec_lt(v___x_956_, v___x_958_);
if (v___x_959_ == 0)
{
lean_object* v___x_960_; lean_object* v___x_961_; uint8_t v___x_962_; 
v___x_960_ = lean_unsigned_to_nat(1u);
v___x_961_ = lean_nat_sub(v___x_956_, v___x_960_);
v___x_962_ = l___private_Lean_EnvExtension_0__Lean_containsSortedName_go___redArg(v_names_953_, v_declName_954_, v___x_955_, v___x_961_);
return v___x_962_;
}
else
{
size_t v___x_963_; lean_object* v___x_964_; lean_object* v___x_965_; size_t v___x_966_; uint8_t v___x_967_; 
v___x_963_ = ((size_t)0ULL);
v___x_964_ = lean_unsigned_to_nat(1u);
v___x_965_ = lean_nat_sub(v___x_956_, v___x_964_);
v___x_966_ = lean_usize_of_nat(v___x_965_);
lean_dec(v___x_965_);
v___x_967_ = l___private_Lean_EnvExtension_0__Lean_containsSortedName_goUSize___redArg(v_names_953_, v_declName_954_, v___x_963_, v___x_966_);
return v___x_967_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_containsSortedName___boxed(lean_object* v_names_968_, lean_object* v_declName_969_){
_start:
{
uint8_t v_res_970_; lean_object* v_r_971_; 
v_res_970_ = l_Lean_containsSortedName(v_names_968_, v_declName_969_);
lean_dec(v_declName_969_);
lean_dec_ref(v_names_968_);
v_r_971_ = lean_box(v_res_970_);
return v_r_971_;
}
}
static lean_object* _init_l_Lean_mkTagDeclarationExtension___auto__1(void){
_start:
{
lean_object* v___x_972_; 
v___x_972_ = lean_obj_once(&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__28, &l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__28_once, _init_l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__28);
return v___x_972_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkTagDeclarationExtension___lam__0(lean_object* v_x_973_){
_start:
{
lean_object* v___x_974_; 
v___x_974_ = l_Lean_NameSet_empty;
return v___x_974_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkTagDeclarationExtension___lam__0___boxed(lean_object* v_x_975_){
_start:
{
lean_object* v_res_976_; 
v_res_976_ = l_Lean_mkTagDeclarationExtension___lam__0(v_x_975_);
lean_dec_ref(v_x_975_);
return v_res_976_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_mkTagDeclarationExtension_spec__0___redArg(lean_object* v_as_977_, size_t v_lo_978_, size_t v_hi_979_, size_t v_i_980_, size_t v_k_981_){
_start:
{
lean_object* v___y_983_; uint8_t v___x_995_; 
v___x_995_ = lean_usize_dec_lt(v_k_981_, v_hi_979_);
if (v___x_995_ == 0)
{
uint8_t v___x_996_; 
v___x_996_ = lean_usize_dec_eq(v_lo_978_, v_hi_979_);
if (v___x_996_ == 0)
{
lean_object* v_as_997_; uint8_t v___x_998_; 
v_as_997_ = lean_array_uswap(v_as_977_, v_i_980_, v_hi_979_);
v___x_998_ = lean_usize_dec_le(v_hi_979_, v_i_980_);
if (v___x_998_ == 0)
{
lean_object* v___x_999_; size_t v___x_1000_; size_t v___x_1001_; 
v___x_999_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_mkTagDeclarationExtension_spec__0___redArg(v_as_997_, v_lo_978_, v_i_980_, v_lo_978_, v_lo_978_);
v___x_1000_ = ((size_t)1ULL);
v___x_1001_ = lean_usize_add(v_i_980_, v___x_1000_);
v_as_977_ = v___x_999_;
v_lo_978_ = v___x_1001_;
v_i_980_ = v___x_1001_;
v_k_981_ = v___x_1001_;
goto _start;
}
else
{
return v_as_997_;
}
}
else
{
return v_as_977_;
}
}
else
{
uint8_t v___x_1003_; 
v___x_1003_ = lean_usize_dec_eq(v_k_981_, v_lo_978_);
if (v___x_1003_ == 0)
{
v___y_983_ = v_as_977_;
goto v___jp_982_;
}
else
{
size_t v___x_1004_; size_t v___x_1005_; size_t v___x_1006_; size_t v_mid_1007_; lean_object* v___y_1009_; lean_object* v___y_1015_; lean_object* v___x_1020_; lean_object* v___x_1021_; uint8_t v___x_1022_; 
v___x_1004_ = lean_usize_sub(v_hi_979_, v_lo_978_);
v___x_1005_ = ((size_t)1ULL);
v___x_1006_ = lean_usize_shift_right(v___x_1004_, v___x_1005_);
v_mid_1007_ = lean_usize_add(v_lo_978_, v___x_1006_);
v___x_1020_ = lean_array_uget_borrowed(v_as_977_, v_mid_1007_);
v___x_1021_ = lean_array_uget_borrowed(v_as_977_, v_lo_978_);
v___x_1022_ = l_Lean_Name_quickLt(v___x_1020_, v___x_1021_);
if (v___x_1022_ == 0)
{
v___y_1015_ = v_as_977_;
goto v___jp_1014_;
}
else
{
lean_object* v___x_1023_; 
v___x_1023_ = lean_array_uswap(v_as_977_, v_lo_978_, v_mid_1007_);
v___y_1015_ = v___x_1023_;
goto v___jp_1014_;
}
v___jp_1008_:
{
lean_object* v___x_1010_; lean_object* v___x_1011_; uint8_t v___x_1012_; 
v___x_1010_ = lean_array_uget_borrowed(v___y_1009_, v_mid_1007_);
v___x_1011_ = lean_array_uget_borrowed(v___y_1009_, v_hi_979_);
v___x_1012_ = l_Lean_Name_quickLt(v___x_1010_, v___x_1011_);
if (v___x_1012_ == 0)
{
v___y_983_ = v___y_1009_;
goto v___jp_982_;
}
else
{
lean_object* v___x_1013_; 
v___x_1013_ = lean_array_uswap(v___y_1009_, v_mid_1007_, v_hi_979_);
v___y_983_ = v___x_1013_;
goto v___jp_982_;
}
}
v___jp_1014_:
{
lean_object* v___x_1016_; lean_object* v___x_1017_; uint8_t v___x_1018_; 
v___x_1016_ = lean_array_uget_borrowed(v___y_1015_, v_hi_979_);
v___x_1017_ = lean_array_uget_borrowed(v___y_1015_, v_lo_978_);
v___x_1018_ = l_Lean_Name_quickLt(v___x_1016_, v___x_1017_);
if (v___x_1018_ == 0)
{
v___y_1009_ = v___y_1015_;
goto v___jp_1008_;
}
else
{
lean_object* v___x_1019_; 
v___x_1019_ = lean_array_uswap(v___y_1015_, v_lo_978_, v_hi_979_);
v___y_1009_ = v___x_1019_;
goto v___jp_1008_;
}
}
}
}
v___jp_982_:
{
lean_object* v___x_984_; lean_object* v___x_985_; uint8_t v___x_986_; 
v___x_984_ = lean_array_uget_borrowed(v___y_983_, v_k_981_);
v___x_985_ = lean_array_uget_borrowed(v___y_983_, v_hi_979_);
v___x_986_ = l_Lean_Name_quickLt(v___x_984_, v___x_985_);
if (v___x_986_ == 0)
{
size_t v___x_987_; size_t v___x_988_; 
v___x_987_ = ((size_t)1ULL);
v___x_988_ = lean_usize_add(v_k_981_, v___x_987_);
v_as_977_ = v___y_983_;
v_k_981_ = v___x_988_;
goto _start;
}
else
{
lean_object* v___x_990_; size_t v___x_991_; size_t v___x_992_; size_t v___x_993_; 
v___x_990_ = lean_array_uswap(v___y_983_, v_i_980_, v_k_981_);
v___x_991_ = ((size_t)1ULL);
v___x_992_ = lean_usize_add(v_i_980_, v___x_991_);
v___x_993_ = lean_usize_add(v_k_981_, v___x_991_);
v_as_977_ = v___x_990_;
v_i_980_ = v___x_992_;
v_k_981_ = v___x_993_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_mkTagDeclarationExtension_spec__0___redArg___boxed(lean_object* v_as_1024_, lean_object* v_lo_1025_, lean_object* v_hi_1026_, lean_object* v_i_1027_, lean_object* v_k_1028_){
_start:
{
size_t v_lo_boxed_1029_; size_t v_hi_boxed_1030_; size_t v_i_boxed_1031_; size_t v_k_boxed_1032_; lean_object* v_res_1033_; 
v_lo_boxed_1029_ = lean_unbox_usize(v_lo_1025_);
lean_dec(v_lo_1025_);
v_hi_boxed_1030_ = lean_unbox_usize(v_hi_1026_);
lean_dec(v_hi_1026_);
v_i_boxed_1031_ = lean_unbox_usize(v_i_1027_);
lean_dec(v_i_1027_);
v_k_boxed_1032_ = lean_unbox_usize(v_k_1028_);
lean_dec(v_k_1028_);
v_res_1033_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_mkTagDeclarationExtension_spec__0___redArg(v_as_1024_, v_lo_boxed_1029_, v_hi_boxed_1030_, v_i_boxed_1031_, v_k_boxed_1032_);
return v_res_1033_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkTagDeclarationExtension___lam__1(lean_object* v_es_1035_){
_start:
{
lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v___x_1038_; uint8_t v___x_1039_; 
v___x_1036_ = lean_array_mk(v_es_1035_);
v___x_1037_ = lean_array_get_size(v___x_1036_);
v___x_1038_ = lean_unsigned_to_nat(0u);
v___x_1039_ = lean_nat_dec_eq(v___x_1037_, v___x_1038_);
if (v___x_1039_ == 0)
{
lean_object* v___x_1040_; lean_object* v___y_1042_; lean_object* v___y_1043_; lean_object* v___x_1051_; lean_object* v___x_1052_; lean_object* v___y_1054_; uint8_t v___x_1056_; 
v___x_1040_ = ((lean_object*)(l_Lean_mkTagDeclarationExtension___lam__1___closed__0));
v___x_1051_ = lean_unsigned_to_nat(1u);
v___x_1052_ = lean_nat_sub(v___x_1037_, v___x_1051_);
v___x_1056_ = lean_nat_dec_le(v___x_1038_, v___x_1052_);
if (v___x_1056_ == 0)
{
lean_inc(v___x_1052_);
v___y_1054_ = v___x_1052_;
goto v___jp_1053_;
}
else
{
v___y_1054_ = v___x_1038_;
goto v___jp_1053_;
}
v___jp_1041_:
{
size_t v___x_1044_; lean_object* v___x_1045_; uint8_t v___x_1046_; 
v___x_1044_ = lean_usize_of_nat(v___x_1037_);
v___x_1045_ = lean_usize_to_nat(v___x_1044_);
v___x_1046_ = lean_nat_dec_eq(v___x_1045_, v___x_1037_);
lean_dec(v___x_1045_);
if (v___x_1046_ == 0)
{
lean_object* v___x_1047_; 
v___x_1047_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___x_1040_, v___x_1037_, v___x_1036_, v___y_1042_, v___y_1043_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_1043_);
return v___x_1047_;
}
else
{
size_t v_lo_1048_; size_t v_hi_1049_; lean_object* v___x_1050_; 
v_lo_1048_ = lean_usize_of_nat(v___y_1042_);
lean_dec(v___y_1042_);
v_hi_1049_ = lean_usize_of_nat(v___y_1043_);
lean_dec(v___y_1043_);
v___x_1050_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_mkTagDeclarationExtension_spec__0___redArg(v___x_1036_, v_lo_1048_, v_hi_1049_, v_lo_1048_, v_lo_1048_);
return v___x_1050_;
}
}
v___jp_1053_:
{
uint8_t v___x_1055_; 
v___x_1055_ = lean_nat_dec_le(v___y_1054_, v___x_1052_);
if (v___x_1055_ == 0)
{
lean_dec(v___x_1052_);
lean_inc(v___y_1054_);
v___y_1042_ = v___y_1054_;
v___y_1043_ = v___y_1054_;
goto v___jp_1041_;
}
else
{
v___y_1042_ = v___y_1054_;
v___y_1043_ = v___x_1052_;
goto v___jp_1041_;
}
}
}
else
{
return v___x_1036_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_mkTagDeclarationExtension___lam__2(lean_object* v_x1_1057_, lean_object* v_x2_1058_){
_start:
{
uint8_t v___x_1059_; 
v___x_1059_ = l_Lean_NameSet_contains(v_x1_1057_, v_x2_1058_);
if (v___x_1059_ == 0)
{
uint8_t v___x_1060_; 
v___x_1060_ = 1;
return v___x_1060_;
}
else
{
uint8_t v___x_1061_; 
v___x_1061_ = 0;
return v___x_1061_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkTagDeclarationExtension___lam__2___boxed(lean_object* v_x1_1062_, lean_object* v_x2_1063_){
_start:
{
uint8_t v_res_1064_; lean_object* v_r_1065_; 
v_res_1064_ = l_Lean_mkTagDeclarationExtension___lam__2(v_x1_1062_, v_x2_1063_);
lean_dec(v_x2_1063_);
lean_dec(v_x1_1062_);
v_r_1065_ = lean_box(v_res_1064_);
return v_r_1065_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkTagDeclarationExtension(lean_object* v_name_1075_, lean_object* v_asyncMode_1076_, uint8_t v_logWrites_1077_){
_start:
{
lean_object* v___f_1079_; lean_object* v___f_1080_; lean_object* v___f_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; 
v___f_1079_ = ((lean_object*)(l_Lean_mkTagDeclarationExtension___closed__0));
v___f_1080_ = ((lean_object*)(l_Lean_mkTagDeclarationExtension___closed__1));
v___f_1081_ = ((lean_object*)(l_Lean_mkTagDeclarationExtension___closed__2));
v___x_1082_ = lean_box(0);
v___x_1083_ = ((lean_object*)(l_Lean_mkTagDeclarationExtension___closed__5));
v___x_1084_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_1084_, 0, v_name_1075_);
lean_ctor_set(v___x_1084_, 1, v___f_1079_);
lean_ctor_set(v___x_1084_, 2, v___f_1080_);
lean_ctor_set(v___x_1084_, 3, v___f_1081_);
lean_ctor_set(v___x_1084_, 4, v___x_1082_);
lean_ctor_set(v___x_1084_, 5, v_asyncMode_1076_);
lean_ctor_set(v___x_1084_, 6, v___x_1083_);
lean_ctor_set_uint8(v___x_1084_, sizeof(void*)*7, v_logWrites_1077_);
return l_Lean_registerSimplePersistentEnvExtension___redArg(v___x_1084_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkTagDeclarationExtension___boxed(lean_object* v_name_1087_, lean_object* v_asyncMode_1088_, lean_object* v_logWrites_1089_, lean_object* v_a_1090_){
_start:
{
uint8_t v_logWrites_boxed_1091_; lean_object* v_res_1092_; 
v_logWrites_boxed_1091_ = lean_unbox(v_logWrites_1089_);
{
struct lean_results_1 _res = l_Lean_mkTagDeclarationExtension(v_name_1087_, v_asyncMode_1088_, v_logWrites_boxed_1091_);
v_res_1092_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1092_, 0, _res.v0);
}
return v_res_1092_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_mkTagDeclarationExtension_spec__0(lean_object* v_n_1093_, lean_object* v_as_1094_, size_t v_lo_1095_, size_t v_hi_1096_, size_t v_i_1097_, size_t v_k_1098_, lean_object* v_hli_1099_, lean_object* v_hik_1100_, lean_object* v_hkh_1101_, lean_object* v_hhn_1102_){
_start:
{
lean_object* v___x_1103_; 
v___x_1103_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_mkTagDeclarationExtension_spec__0___redArg(v_as_1094_, v_lo_1095_, v_hi_1096_, v_i_1097_, v_k_1098_);
return v___x_1103_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_mkTagDeclarationExtension_spec__0___boxed(lean_object* v_n_1104_, lean_object* v_as_1105_, lean_object* v_lo_1106_, lean_object* v_hi_1107_, lean_object* v_i_1108_, lean_object* v_k_1109_, lean_object* v_hli_1110_, lean_object* v_hik_1111_, lean_object* v_hkh_1112_, lean_object* v_hhn_1113_){
_start:
{
size_t v_lo_boxed_1114_; size_t v_hi_boxed_1115_; size_t v_i_boxed_1116_; size_t v_k_boxed_1117_; lean_object* v_res_1118_; 
v_lo_boxed_1114_ = lean_unbox_usize(v_lo_1106_);
lean_dec(v_lo_1106_);
v_hi_boxed_1115_ = lean_unbox_usize(v_hi_1107_);
lean_dec(v_hi_1107_);
v_i_boxed_1116_ = lean_unbox_usize(v_i_1108_);
lean_dec(v_i_1108_);
v_k_boxed_1117_ = lean_unbox_usize(v_k_1109_);
lean_dec(v_k_1109_);
v_res_1118_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_mkTagDeclarationExtension_spec__0(v_n_1104_, v_as_1105_, v_lo_boxed_1114_, v_hi_boxed_1115_, v_i_boxed_1116_, v_k_boxed_1117_, v_hli_1110_, v_hik_1111_, v_hkh_1112_, v_hhn_1113_);
lean_dec(v_n_1104_);
return v_res_1118_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__0(lean_object* v_x_1119_, lean_object* v___y_1120_){
_start:
{
lean_object* v___x_1122_; uint8_t v_tag_1123_; 
v___x_1122_ = ((lean_object*)(l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__0___closed__1));
v_tag_1123_ = 1;
struct lean_results_1 _res = {v___x_1122_, v_tag_1123_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__0___boxed(lean_object* v_x_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_){
_start:
{
lean_object* v_res_1127_; 
{
struct lean_results_1 _res = l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__0(v_x_1124_, v___y_1125_);
v_res_1127_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1127_, 0, _res.v0);
}
lean_dec_ref(v___y_1125_);
lean_dec_ref(v_x_1124_);
return v_res_1127_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__1(lean_object* v_s_1128_, lean_object* v_x_1129_){
_start:
{
lean_inc_ref(v_s_1128_);
return v_s_1128_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__1___boxed(lean_object* v_s_1130_, lean_object* v_x_1131_){
_start:
{
lean_object* v_res_1132_; 
v_res_1132_ = l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__1(v_s_1130_, v_x_1131_);
lean_dec(v_x_1131_);
lean_dec_ref(v_s_1130_);
return v_res_1132_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__2(lean_object* v_x_1137_, lean_object* v_x_1138_){
_start:
{
lean_object* v___x_1139_; 
v___x_1139_ = ((lean_object*)(l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__2___closed__1));
return v___x_1139_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__2___boxed(lean_object* v_x_1140_, lean_object* v_x_1141_){
_start:
{
lean_object* v_res_1142_; 
v_res_1142_ = l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__2(v_x_1140_, v_x_1141_);
lean_dec_ref(v_x_1141_);
lean_dec_ref(v_x_1140_);
return v_res_1142_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__3(lean_object* v_x_1143_){
_start:
{
lean_object* v___x_1144_; 
v___x_1144_ = lean_box(0);
return v___x_1144_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__3___boxed(lean_object* v_x_1145_){
_start:
{
lean_object* v_res_1146_; 
v_res_1146_ = l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__3(v_x_1145_);
lean_dec_ref(v_x_1145_);
return v_res_1146_;
}
}
static lean_object* _init_l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__4(void){
_start:
{
lean_object* v___f_1151_; lean_object* v___f_1152_; lean_object* v___f_1153_; lean_object* v___f_1154_; lean_object* v___x_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; 
v___f_1151_ = ((lean_object*)(l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__3));
v___f_1152_ = ((lean_object*)(l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__2));
v___f_1153_ = ((lean_object*)(l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__1));
v___f_1154_ = ((lean_object*)(l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__0));
v___x_1155_ = lean_box(0);
v___x_1156_ = lean_obj_once(&l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__4, &l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__4_once, _init_l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__4);
v___x_1157_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1157_, 0, v___x_1156_);
lean_ctor_set(v___x_1157_, 1, v___x_1155_);
lean_ctor_set(v___x_1157_, 2, v___f_1154_);
lean_ctor_set(v___x_1157_, 3, v___f_1153_);
lean_ctor_set(v___x_1157_, 4, v___f_1152_);
lean_ctor_set(v___x_1157_, 5, v___f_1151_);
return v___x_1157_;
}
}
static lean_object* _init_l_Lean_TagDeclarationExtension_instInhabited___aux__1(void){
_start:
{
lean_object* v___x_1158_; 
v___x_1158_ = lean_obj_once(&l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__4, &l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__4_once, _init_l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__4);
return v___x_1158_;
}
}
static lean_object* _init_l_Lean_TagDeclarationExtension_instInhabited(void){
_start:
{
lean_object* v___x_1159_; 
v___x_1159_ = lean_obj_once(&l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__4, &l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__4_once, _init_l_Lean_TagDeclarationExtension_instInhabited___aux__1___closed__4);
return v___x_1159_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_TagDeclarationExtension_tag_spec__0(lean_object* v_env_1160_, lean_object* v_msg_1161_){
_start:
{
lean_object* v___x_1162_; 
v___x_1162_ = lean_panic_fn_borrowed(v_env_1160_, v_msg_1161_);
return v___x_1162_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_TagDeclarationExtension_tag_spec__0___boxed(lean_object* v_env_1163_, lean_object* v_msg_1164_){
_start:
{
lean_object* v_res_1165_; 
v_res_1165_ = l_panic___at___00Lean_TagDeclarationExtension_tag_spec__0(v_env_1163_, v_msg_1164_);
lean_dec_ref(v_env_1163_);
return v_res_1165_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_tag___lam__0(lean_object* v_addEntryFn_1166_, lean_object* v_declName_1167_, lean_object* v_s_1168_){
_start:
{
lean_object* v_importedEntries_1169_; lean_object* v_state_1170_; lean_object* v___x_1172_; uint8_t v_isShared_1173_; uint8_t v_isSharedCheck_1178_; 
v_importedEntries_1169_ = lean_ctor_get(v_s_1168_, 0);
v_state_1170_ = lean_ctor_get(v_s_1168_, 1);
v_isSharedCheck_1178_ = !lean_is_exclusive(v_s_1168_);
if (v_isSharedCheck_1178_ == 0)
{
v___x_1172_ = v_s_1168_;
v_isShared_1173_ = v_isSharedCheck_1178_;
goto v_resetjp_1171_;
}
else
{
lean_inc(v_state_1170_);
lean_inc(v_importedEntries_1169_);
lean_dec(v_s_1168_);
v___x_1172_ = lean_box(0);
v_isShared_1173_ = v_isSharedCheck_1178_;
goto v_resetjp_1171_;
}
v_resetjp_1171_:
{
lean_object* v_state_1174_; lean_object* v___x_1176_; 
v_state_1174_ = lean_apply_2(v_addEntryFn_1166_, v_state_1170_, v_declName_1167_);
if (v_isShared_1173_ == 0)
{
lean_ctor_set(v___x_1172_, 1, v_state_1174_);
v___x_1176_ = v___x_1172_;
goto v_reusejp_1175_;
}
else
{
lean_object* v_reuseFailAlloc_1177_; 
v_reuseFailAlloc_1177_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1177_, 0, v_importedEntries_1169_);
lean_ctor_set(v_reuseFailAlloc_1177_, 1, v_state_1174_);
v___x_1176_ = v_reuseFailAlloc_1177_;
goto v_reusejp_1175_;
}
v_reusejp_1175_:
{
return v___x_1176_;
}
}
}
}
static lean_object* _init_l_Lean_TagDeclarationExtension_tag___closed__0(void){
_start:
{
lean_object* v___x_1179_; lean_object* v___x_1180_; 
v___x_1179_ = lean_box(1);
v___x_1180_ = lean_thunk_pure(v___x_1179_);
return v___x_1180_;
}
}
static lean_object* _init_l_Lean_TagDeclarationExtension_tag___closed__1(void){
_start:
{
lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; 
v___x_1181_ = lean_obj_once(&l_Lean_TagDeclarationExtension_tag___closed__0, &l_Lean_TagDeclarationExtension_tag___closed__0_once, _init_l_Lean_TagDeclarationExtension_tag___closed__0);
v___x_1182_ = lean_box(0);
v___x_1183_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1183_, 0, v___x_1182_);
lean_ctor_set(v___x_1183_, 1, v___x_1181_);
return v___x_1183_;
}
}
static lean_object* _init_l_Lean_TagDeclarationExtension_tag___closed__2(void){
_start:
{
lean_object* v___x_1184_; lean_object* v___x_1185_; 
v___x_1184_ = lean_obj_once(&l_Lean_TagDeclarationExtension_tag___closed__1, &l_Lean_TagDeclarationExtension_tag___closed__1_once, _init_l_Lean_TagDeclarationExtension_tag___closed__1);
v___x_1185_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1184_);
return v___x_1185_;
}
}
static lean_object* _init_l_Lean_TagDeclarationExtension_tag___closed__6(void){
_start:
{
lean_object* v___x_1189_; lean_object* v___x_1190_; lean_object* v___x_1191_; lean_object* v___x_1192_; lean_object* v___x_1193_; lean_object* v___x_1194_; 
v___x_1189_ = ((lean_object*)(l_Lean_TagDeclarationExtension_tag___closed__5));
v___x_1190_ = lean_unsigned_to_nat(4u);
v___x_1191_ = lean_unsigned_to_nat(242u);
v___x_1192_ = ((lean_object*)(l_Lean_TagDeclarationExtension_tag___closed__4));
v___x_1193_ = ((lean_object*)(l_Lean_TagDeclarationExtension_tag___closed__3));
v___x_1194_ = l_mkPanicMessageWithDecl(v___x_1193_, v___x_1192_, v___x_1191_, v___x_1190_, v___x_1189_);
return v___x_1194_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_tag(lean_object* v_ext_1195_, lean_object* v_env_1196_, lean_object* v_declName_1197_){
_start:
{
uint8_t v___x_1198_; 
v___x_1198_ = l_Lean_Name_isAnonymous(v_declName_1197_);
if (v___x_1198_ == 0)
{
lean_object* v___x_1199_; 
v___x_1199_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1196_, v_declName_1197_);
if (!lean_is_scalar(v___x_1199_))
{
lean_object* v___x_1217_; lean_object* v___x_1218_; 
lean_dec_ref_known(v___x_1199_, 1);
lean_dec(v_declName_1197_);
lean_dec_ref(v_ext_1195_);
v___x_1217_ = lean_obj_once(&l_Lean_TagDeclarationExtension_tag___closed__6, &l_Lean_TagDeclarationExtension_tag___closed__6_once, _init_l_Lean_TagDeclarationExtension_tag___closed__6);
v___x_1218_ = lean_panic_fn_borrowed(v_env_1196_, v___x_1217_);
lean_dec_ref(v_env_1196_);
return v___x_1218_;
}
else
{
lean_object* v_toEnvExtension_1200_; lean_object* v_addEntryFn_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; lean_object* v_state_1206_; lean_object* v_snd_1207_; lean_object* v___x_1208_; uint8_t v___x_1209_; 
v_toEnvExtension_1200_ = lean_ctor_get(v_ext_1195_, 0);
lean_inc_ref(v_toEnvExtension_1200_);
v_addEntryFn_1201_ = lean_ctor_get(v_ext_1195_, 3);
lean_inc(v_addEntryFn_1201_);
lean_dec_ref(v_ext_1195_);
v___x_1202_ = lean_box(1);
v___x_1203_ = lean_box(0);
v___x_1204_ = lean_obj_once(&l_Lean_TagDeclarationExtension_tag___closed__2, &l_Lean_TagDeclarationExtension_tag___closed__2_once, _init_l_Lean_TagDeclarationExtension_tag___closed__2);
v___x_1205_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1204_, v_toEnvExtension_1200_, v_env_1196_, v___x_1202_, v___x_1203_, v___x_1198_);
v_state_1206_ = lean_ctor_get(v___x_1205_, 1);
lean_inc(v_state_1206_);
lean_dec(v___x_1205_);
v_snd_1207_ = lean_ctor_get(v_state_1206_, 1);
lean_inc(v_snd_1207_);
lean_dec(v_state_1206_);
v___x_1208_ = lean_thunk_get_own(v_snd_1207_);
lean_dec(v_snd_1207_);
v___x_1209_ = l_Lean_NameSet_contains(v___x_1208_, v_declName_1197_);
lean_dec(v___x_1208_);
if (v___x_1209_ == 0)
{
lean_object* v_asyncMode_1210_; uint8_t v_logWrites_1211_; lean_object* v___f_1212_; uint8_t v___x_1213_; 
v_asyncMode_1210_ = lean_ctor_get(v_toEnvExtension_1200_, 2);
lean_inc(v_asyncMode_1210_);
v_logWrites_1211_ = lean_ctor_get_uint8(v_toEnvExtension_1200_, sizeof(void*)*6);
lean_inc(v_declName_1197_);
v___f_1212_ = lean_alloc_closure((void*)(l_Lean_TagDeclarationExtension_tag___lam__0), 3, 2);
lean_closure_set(v___f_1212_, 0, v_addEntryFn_1201_);
lean_closure_set(v___f_1212_, 1, v_declName_1197_);
v___x_1213_ = 1;
if (v_logWrites_1211_ == 0)
{
lean_object* v___x_1214_; 
v___x_1214_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1200_, v_env_1196_, v___f_1212_, v_asyncMode_1210_, v_declName_1197_, v___x_1213_);
lean_dec(v_asyncMode_1210_);
return v___x_1214_;
}
else
{
lean_object* v___x_1215_; lean_object* v___x_1216_; 
lean_inc(v_declName_1197_);
v___x_1215_ = l_Lean_Environment_logDeclChange(v_env_1196_, v_declName_1197_);
v___x_1216_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1200_, v___x_1215_, v___f_1212_, v_asyncMode_1210_, v_declName_1197_, v___x_1213_);
lean_dec(v_asyncMode_1210_);
return v___x_1216_;
}
}
else
{
lean_dec(v_addEntryFn_1201_);
lean_dec_ref(v_toEnvExtension_1200_);
lean_dec(v_declName_1197_);
return v_env_1196_;
}
}
}
else
{
lean_dec(v_declName_1197_);
lean_dec_ref(v_ext_1195_);
return v_env_1196_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_TagDeclarationExtension_isTagged(lean_object* v_ext_1219_, lean_object* v_env_1220_, lean_object* v_declName_1221_, lean_object* v_asyncMode_1222_, lean_object* v_modIdx_x3f_1223_){
_start:
{
lean_object* v___x_1224_; 
v___x_1224_ = lean_obj_once(&l_Lean_TagDeclarationExtension_tag___closed__1, &l_Lean_TagDeclarationExtension_tag___closed__1_once, _init_l_Lean_TagDeclarationExtension_tag___closed__1);
if (!lean_is_scalar(v_modIdx_x3f_1223_))
{
lean_object* v_val_1233_; uint8_t v___x_1234_; lean_object* v___x_1235_; uint8_t v___x_1236_; 
v_val_1233_ = lean_ctor_get(v_modIdx_x3f_1223_, 0);
v___x_1234_ = 0;
v___x_1235_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_1224_, v_ext_1219_, v_env_1220_, v_val_1233_, v___x_1234_);
v___x_1236_ = l_Lean_containsSortedName(v___x_1235_, v_declName_1221_);
lean_dec(v_declName_1221_);
lean_dec_ref(v___x_1235_);
return v___x_1236_;
}
else
{
lean_object* v_toEnvExtension_1225_; uint8_t v___x_1226_; lean_object* v___x_1227_; lean_object* v___x_1228_; lean_object* v_state_1229_; lean_object* v_snd_1230_; lean_object* v___x_1231_; uint8_t v___x_1232_; 
v_toEnvExtension_1225_ = lean_ctor_get(v_ext_1219_, 0);
v___x_1226_ = 0;
v___x_1227_ = lean_obj_once(&l_Lean_TagDeclarationExtension_tag___closed__2, &l_Lean_TagDeclarationExtension_tag___closed__2_once, _init_l_Lean_TagDeclarationExtension_tag___closed__2);
lean_inc(v_declName_1221_);
v___x_1228_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1227_, v_toEnvExtension_1225_, v_env_1220_, v_asyncMode_1222_, v_declName_1221_, v___x_1226_);
v_state_1229_ = lean_ctor_get(v___x_1228_, 1);
lean_inc(v_state_1229_);
lean_dec(v___x_1228_);
v_snd_1230_ = lean_ctor_get(v_state_1229_, 1);
lean_inc(v_snd_1230_);
lean_dec(v_state_1229_);
v___x_1231_ = lean_thunk_get_own(v_snd_1230_);
lean_dec(v_snd_1230_);
v___x_1232_ = l_Lean_NameSet_contains(v___x_1231_, v_declName_1221_);
lean_dec(v_declName_1221_);
lean_dec(v___x_1231_);
return v___x_1232_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagDeclarationExtension_isTagged___boxed(lean_object* v_ext_1237_, lean_object* v_env_1238_, lean_object* v_declName_1239_, lean_object* v_asyncMode_1240_, lean_object* v_modIdx_x3f_1241_){
_start:
{
uint8_t v_res_1242_; lean_object* v_r_1243_; 
v_res_1242_ = l_Lean_TagDeclarationExtension_isTagged(v_ext_1237_, v_env_1238_, v_declName_1239_, v_asyncMode_1240_, v_modIdx_x3f_1241_);
lean_dec(v_modIdx_x3f_1241_);
lean_dec(v_asyncMode_1240_);
lean_dec_ref(v_env_1238_);
lean_dec_ref(v_ext_1237_);
v_r_1243_ = lean_box(v_res_1242_);
return v_r_1243_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__0(lean_object* v_x_1244_, lean_object* v___y_1245_){
_start:
{
lean_object* v___x_1247_; uint8_t v_tag_1248_; 
v___x_1247_ = ((lean_object*)(l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___lam__0___closed__1));
v_tag_1248_ = 1;
struct lean_results_1 _res = {v___x_1247_, v_tag_1248_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__0___boxed(lean_object* v_x_1249_, lean_object* v___y_1250_, lean_object* v___y_1251_){
_start:
{
lean_object* v_res_1252_; 
{
struct lean_results_1 _res = l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__0(v_x_1249_, v___y_1250_);
v_res_1252_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1252_, 0, _res.v0);
}
lean_dec_ref(v___y_1250_);
lean_dec_ref(v_x_1249_);
return v_res_1252_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__1(lean_object* v_s_1253_, lean_object* v_x_1254_){
_start:
{
lean_inc(v_s_1253_);
return v_s_1253_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__1___boxed(lean_object* v_s_1255_, lean_object* v_x_1256_){
_start:
{
lean_object* v_res_1257_; 
v_res_1257_ = l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__1(v_s_1255_, v_x_1256_);
lean_dec_ref(v_x_1256_);
lean_dec(v_s_1255_);
return v_res_1257_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__2(lean_object* v_x_1262_, lean_object* v_x_1263_){
_start:
{
lean_object* v___x_1264_; 
v___x_1264_ = ((lean_object*)(l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__2___closed__1));
return v___x_1264_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__2___boxed(lean_object* v_x_1265_, lean_object* v_x_1266_){
_start:
{
lean_object* v_res_1267_; 
v_res_1267_ = l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__2(v_x_1265_, v_x_1266_);
lean_dec(v_x_1266_);
lean_dec_ref(v_x_1265_);
return v_res_1267_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__3(lean_object* v_x_1268_){
_start:
{
lean_object* v___x_1269_; 
v___x_1269_ = lean_box(0);
return v___x_1269_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__3___boxed(lean_object* v_x_1270_){
_start:
{
lean_object* v_res_1271_; 
v_res_1271_ = l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__3(v_x_1270_);
lean_dec(v_x_1270_);
return v_res_1271_;
}
}
static lean_object* _init_l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__4(void){
_start:
{
lean_object* v___f_1276_; lean_object* v___f_1277_; lean_object* v___f_1278_; lean_object* v___f_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; 
v___f_1276_ = ((lean_object*)(l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__3));
v___f_1277_ = ((lean_object*)(l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__2));
v___f_1278_ = ((lean_object*)(l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__1));
v___f_1279_ = ((lean_object*)(l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__0));
v___x_1280_ = lean_box(0);
v___x_1281_ = lean_obj_once(&l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__4, &l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__4_once, _init_l_Lean_SimplePersistentEnvExtension_instInhabited___aux__1___redArg___closed__4);
v___x_1282_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1282_, 0, v___x_1281_);
lean_ctor_set(v___x_1282_, 1, v___x_1280_);
lean_ctor_set(v___x_1282_, 2, v___f_1279_);
lean_ctor_set(v___x_1282_, 3, v___f_1278_);
lean_ctor_set(v___x_1282_, 4, v___f_1277_);
lean_ctor_set(v___x_1282_, 5, v___f_1276_);
return v___x_1282_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg(){
_start:
{
lean_object* v___x_1284_; 
v___x_1284_ = lean_obj_once(&l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__4, &l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__4_once, _init_l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__4);
return v___x_1284_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default___redArg___boxed(lean_object* v___dummy_1285_){
_start:
{
lean_object* v_res_1286_; 
v_res_1286_ = l_Lean_instInhabitedMapDeclarationExtension_default___redArg();
return v_res_1286_;
}
}
static lean_object* _init_l_Lean_instInhabitedMapDeclarationExtension_default___closed__0(void){
_start:
{
lean_object* v___x_1287_; 
v___x_1287_ = l_Lean_instInhabitedMapDeclarationExtension_default___redArg();
return v___x_1287_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension_default(lean_object* v_00_u03b1_1288_){
_start:
{
lean_object* v___x_1289_; 
v___x_1289_ = lean_obj_once(&l_Lean_instInhabitedMapDeclarationExtension_default___closed__0, &l_Lean_instInhabitedMapDeclarationExtension_default___closed__0_once, _init_l_Lean_instInhabitedMapDeclarationExtension_default___closed__0);
return v___x_1289_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension___redArg(){
_start:
{
lean_object* v___x_1291_; 
v___x_1291_ = lean_obj_once(&l_Lean_instInhabitedMapDeclarationExtension_default___closed__0, &l_Lean_instInhabitedMapDeclarationExtension_default___closed__0_once, _init_l_Lean_instInhabitedMapDeclarationExtension_default___closed__0);
return v___x_1291_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension___redArg___boxed(lean_object* v___dummy_1292_){
_start:
{
lean_object* v_res_1293_; 
v_res_1293_ = l_Lean_instInhabitedMapDeclarationExtension___redArg();
return v_res_1293_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedMapDeclarationExtension(lean_object* v_a_1294_){
_start:
{
lean_object* v___x_1295_; 
v___x_1295_ = lean_obj_once(&l_Lean_instInhabitedMapDeclarationExtension_default___closed__0, &l_Lean_instInhabitedMapDeclarationExtension_default___closed__0_once, _init_l_Lean_instInhabitedMapDeclarationExtension_default___closed__0);
return v___x_1295_;
}
}
static lean_object* _init_l_Lean_mkMapDeclarationExtension___auto__3(void){
_start:
{
lean_object* v___x_1296_; 
v___x_1296_ = lean_obj_once(&l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__28, &l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__28_once, _init_l_Lean_SimplePersistentEnvExtensionDescr_name___autoParam___closed__28);
return v___x_1296_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__0(lean_object* v_s_1297_, lean_object* v_x_1298_){
_start:
{
lean_object* v_fst_1299_; lean_object* v_snd_1300_; lean_object* v___x_1301_; 
v_fst_1299_ = lean_ctor_get(v_x_1298_, 0);
lean_inc(v_fst_1299_);
v_snd_1300_ = lean_ctor_get(v_x_1298_, 1);
lean_inc(v_snd_1300_);
lean_dec_ref(v_x_1298_);
v___x_1301_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_fst_1299_, v_snd_1300_, v_s_1297_);
return v___x_1301_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__1(lean_object* v_exportEntriesFn_1302_, lean_object* v_env_1303_, lean_object* v_s_1304_){
_start:
{
lean_object* v___x_1305_; 
v___x_1305_ = lean_apply_2(v_exportEntriesFn_1302_, v_env_1303_, v_s_1304_);
return v___x_1305_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_mkMapDeclarationExtension_spec__0___redArg(lean_object* v_newState_1306_, lean_object* v_x_1307_, lean_object* v_x_1308_){
_start:
{
if (!lean_is_scalar(v_x_1308_))
{
lean_object* v_head_1309_; lean_object* v_tail_1310_; lean_object* v___x_1311_; 
v_head_1309_ = lean_ctor_get(v_x_1308_, 0);
lean_inc(v_head_1309_);
v_tail_1310_ = lean_ctor_get(v_x_1308_, 1);
lean_inc(v_tail_1310_);
lean_dec_ref_known(v_x_1308_, 2);
v___x_1311_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_newState_1306_, v_head_1309_);
if (lean_obj_tag(v___x_1311_) == 1)
{
lean_object* v_val_1312_; lean_object* v___x_1313_; 
v_val_1312_ = lean_ctor_get(v___x_1311_, 0);
lean_inc(v_val_1312_);
lean_dec_ref_known(v___x_1311_, 1);
v___x_1313_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_head_1309_, v_val_1312_, v_x_1307_);
v_x_1307_ = v___x_1313_;
v_x_1308_ = v_tail_1310_;
goto _start;
}
else
{
lean_dec(v___x_1311_);
lean_dec(v_head_1309_);
v_x_1308_ = v_tail_1310_;
goto _start;
}
}
else
{
return v_x_1307_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_mkMapDeclarationExtension_spec__0___redArg___boxed(lean_object* v_newState_1316_, lean_object* v_x_1317_, lean_object* v_x_1318_){
_start:
{
lean_object* v_res_1319_; 
v_res_1319_ = l_List_foldl___at___00Lean_mkMapDeclarationExtension_spec__0___redArg(v_newState_1316_, v_x_1317_, v_x_1318_);
lean_dec(v_newState_1316_);
return v_res_1319_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__3(lean_object* v_x_1320_, lean_object* v_newState_1321_, lean_object* v_newConsts_1322_, lean_object* v_s_1323_){
_start:
{
lean_object* v___x_1324_; 
v___x_1324_ = l_List_foldl___at___00Lean_mkMapDeclarationExtension_spec__0___redArg(v_newState_1321_, v_s_1323_, v_newConsts_1322_);
return v___x_1324_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__3___boxed(lean_object* v_x_1325_, lean_object* v_newState_1326_, lean_object* v_newConsts_1327_, lean_object* v_s_1328_){
_start:
{
lean_object* v_res_1329_; 
v_res_1329_ = l_Lean_mkMapDeclarationExtension___redArg___lam__3(v_x_1325_, v_newState_1326_, v_newConsts_1327_, v_s_1328_);
lean_dec(v_newState_1326_);
lean_dec(v_x_1325_);
return v_res_1329_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__2(lean_object* v_x_1330_){
_start:
{
lean_object* v___x_1331_; 
v___x_1331_ = ((lean_object*)(l_Lean_instInhabitedMapDeclarationExtension_default___redArg___lam__2___closed__0));
return v___x_1331_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__2___boxed(lean_object* v_x_1332_){
_start:
{
lean_object* v_res_1333_; 
v_res_1333_ = l_Lean_mkMapDeclarationExtension___redArg___lam__2(v_x_1332_);
lean_dec(v_x_1332_);
return v_res_1333_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkMapDeclarationExtension___redArg___lam__4(lean_object* v___x_1334_){
_start:
{
uint8_t v_tag_1336_; 
v_tag_1336_ = 0;
struct lean_results_1 _res = {v___x_1334_, v_tag_1336_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__4___boxed(lean_object* v___x_1337_, lean_object* v___y_1338_){
_start:
{
lean_object* v_res_1339_; 
{
struct lean_results_1 _res = l_Lean_mkMapDeclarationExtension___redArg___lam__4(v___x_1337_);
v_res_1339_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1339_, 0, _res.v0);
}
return v_res_1339_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkMapDeclarationExtension___redArg___lam__5(lean_object* v___x_1340_, lean_object* v_x_1341_, lean_object* v___y_1342_){
_start:
{
uint8_t v_tag_1344_; 
v_tag_1344_ = 0;
struct lean_results_1 _res = {v___x_1340_, v_tag_1344_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___lam__5___boxed(lean_object* v___x_1345_, lean_object* v_x_1346_, lean_object* v___y_1347_, lean_object* v___y_1348_){
_start:
{
lean_object* v_res_1349_; 
{
struct lean_results_1 _res = l_Lean_mkMapDeclarationExtension___redArg___lam__5(v___x_1345_, v_x_1346_, v___y_1347_);
v_res_1349_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1349_, 0, _res.v0);
}
lean_dec_ref(v___y_1347_);
lean_dec_ref(v_x_1346_);
return v_res_1349_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkMapDeclarationExtension___redArg(lean_object* v_name_1359_, lean_object* v_asyncMode_1360_, uint8_t v_logWrites_1361_, lean_object* v_exportEntriesFn_1362_){
_start:
{
lean_object* v___f_1364_; lean_object* v___f_1365_; lean_object* v___f_1366_; lean_object* v___f_1367_; lean_object* v___f_1368_; lean_object* v___f_1369_; lean_object* v___x_1370_; uint8_t v___x_1371_; lean_object* v___x_1372_; lean_object* v___x_1373_; lean_object* v___y_1374_; uint8_t v___y_1375_; 
v___f_1364_ = ((lean_object*)(l_Lean_mkMapDeclarationExtension___redArg___closed__0));
v___f_1365_ = lean_alloc_closure((void*)(l_Lean_mkMapDeclarationExtension___redArg___lam__1), 3, 1);
lean_closure_set(v___f_1365_, 0, v_exportEntriesFn_1362_);
v___f_1366_ = ((lean_object*)(l_Lean_instInhabitedMapDeclarationExtension_default___redArg___closed__3));
v___f_1367_ = ((lean_object*)(l_Lean_mkMapDeclarationExtension___redArg___closed__2));
v___f_1368_ = ((lean_object*)(l_Lean_mkMapDeclarationExtension___redArg___closed__3));
v___f_1369_ = ((lean_object*)(l_Lean_mkMapDeclarationExtension___redArg___closed__4));
v___x_1370_ = ((lean_object*)(l_Lean_mkMapDeclarationExtension___redArg___closed__5));
v___x_1371_ = 0;
v___x_1372_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_1372_, 0, v_name_1359_);
lean_ctor_set(v___x_1372_, 1, v___f_1368_);
lean_ctor_set(v___x_1372_, 2, v___f_1369_);
lean_ctor_set(v___x_1372_, 3, v___f_1364_);
lean_ctor_set(v___x_1372_, 4, v___f_1365_);
lean_ctor_set(v___x_1372_, 5, v___f_1366_);
lean_ctor_set(v___x_1372_, 6, v_asyncMode_1360_);
lean_ctor_set(v___x_1372_, 7, v___x_1370_);
lean_ctor_set_uint8(v___x_1372_, sizeof(void*)*8, v___x_1371_);
lean_ctor_set_uint8(v___x_1372_, sizeof(void*)*8 + 1, v_logWrites_1361_);
v___x_1373_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1373_, 0, v___x_1372_);
lean_ctor_set(v___x_1373_, 1, v___f_1367_);
{
struct lean_results_1 _res = l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_1373_);
v___y_1374_ = _res.v0;
v___y_1375_ = _res.v1;
}
if (v___y_1375_ == 0)
{
uint8_t v_tag_1376_; 
v_tag_1376_ = 0;
struct lean_results_1 _res = {v___y_1374_, v_tag_1376_};
return _res;
}
else
{
uint8_t v_tag_1377_; 
v_tag_1377_ = 1;
struct lean_results_1 _res = {v___y_1374_, v_tag_1377_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___redArg___boxed(lean_object* v_name_1378_, lean_object* v_asyncMode_1379_, lean_object* v_logWrites_1380_, lean_object* v_exportEntriesFn_1381_, lean_object* v_a_1382_){
_start:
{
uint8_t v_logWrites_boxed_1383_; lean_object* v_res_1384_; 
v_logWrites_boxed_1383_ = lean_unbox(v_logWrites_1380_);
{
struct lean_results_1 _res = l_Lean_mkMapDeclarationExtension___redArg(v_name_1378_, v_asyncMode_1379_, v_logWrites_boxed_1383_, v_exportEntriesFn_1381_);
v_res_1384_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1384_, 0, _res.v0);
}
return v_res_1384_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkMapDeclarationExtension(lean_object* v_00_u03b1_1385_, lean_object* v_name_1386_, lean_object* v_asyncMode_1387_, uint8_t v_logWrites_1388_, lean_object* v_exportEntriesFn_1389_){
_start:
{
return l_Lean_mkMapDeclarationExtension___redArg(v_name_1386_, v_asyncMode_1387_, v_logWrites_1388_, v_exportEntriesFn_1389_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkMapDeclarationExtension___boxed(lean_object* v_00_u03b1_1393_, lean_object* v_name_1394_, lean_object* v_asyncMode_1395_, lean_object* v_logWrites_1396_, lean_object* v_exportEntriesFn_1397_, lean_object* v_a_1398_){
_start:
{
uint8_t v_logWrites_boxed_1399_; lean_object* v_res_1400_; 
v_logWrites_boxed_1399_ = lean_unbox(v_logWrites_1396_);
{
struct lean_results_1 _res = l_Lean_mkMapDeclarationExtension(v_00_u03b1_1393_, v_name_1394_, v_asyncMode_1395_, v_logWrites_boxed_1399_, v_exportEntriesFn_1397_);
v_res_1400_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1400_, 0, _res.v0);
}
return v_res_1400_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_mkMapDeclarationExtension_spec__0(lean_object* v_00_u03b1_1401_, lean_object* v_newState_1402_, lean_object* v_x_1403_, lean_object* v_x_1404_){
_start:
{
lean_object* v___x_1405_; 
v___x_1405_ = l_List_foldl___at___00Lean_mkMapDeclarationExtension_spec__0___redArg(v_newState_1402_, v_x_1403_, v_x_1404_);
return v___x_1405_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_mkMapDeclarationExtension_spec__0___boxed(lean_object* v_00_u03b1_1406_, lean_object* v_newState_1407_, lean_object* v_x_1408_, lean_object* v_x_1409_){
_start:
{
lean_object* v_res_1410_; 
v_res_1410_ = l_List_foldl___at___00Lean_mkMapDeclarationExtension_spec__0(v_00_u03b1_1406_, v_newState_1407_, v_x_1408_, v_x_1409_);
lean_dec(v_newState_1407_);
return v_res_1410_;
}
}
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_insert___redArg___lam__0(lean_object* v_addEntryFn_1411_, lean_object* v___x_1412_, lean_object* v_s_1413_){
_start:
{
lean_object* v_importedEntries_1414_; lean_object* v_state_1415_; lean_object* v___x_1417_; uint8_t v_isShared_1418_; uint8_t v_isSharedCheck_1423_; 
v_importedEntries_1414_ = lean_ctor_get(v_s_1413_, 0);
v_state_1415_ = lean_ctor_get(v_s_1413_, 1);
v_isSharedCheck_1423_ = !lean_is_exclusive(v_s_1413_);
if (v_isSharedCheck_1423_ == 0)
{
v___x_1417_ = v_s_1413_;
v_isShared_1418_ = v_isSharedCheck_1423_;
goto v_resetjp_1416_;
}
else
{
lean_inc(v_state_1415_);
lean_inc(v_importedEntries_1414_);
lean_dec(v_s_1413_);
v___x_1417_ = lean_box(0);
v_isShared_1418_ = v_isSharedCheck_1423_;
goto v_resetjp_1416_;
}
v_resetjp_1416_:
{
lean_object* v_state_1419_; lean_object* v___x_1421_; 
v_state_1419_ = lean_apply_2(v_addEntryFn_1411_, v_state_1415_, v___x_1412_);
if (v_isShared_1418_ == 0)
{
lean_ctor_set(v___x_1417_, 1, v_state_1419_);
v___x_1421_ = v___x_1417_;
goto v_reusejp_1420_;
}
else
{
lean_object* v_reuseFailAlloc_1422_; 
v_reuseFailAlloc_1422_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1422_, 0, v_importedEntries_1414_);
lean_ctor_set(v_reuseFailAlloc_1422_, 1, v_state_1419_);
v___x_1421_ = v_reuseFailAlloc_1422_;
goto v_reusejp_1420_;
}
v_reusejp_1420_:
{
return v___x_1421_;
}
}
}
}
static lean_object* _init_l_Lean_MapDeclarationExtension_insert___redArg___closed__5(void){
_start:
{
lean_object* v___x_1429_; lean_object* v___x_1430_; 
v___x_1429_ = lean_box(1);
v___x_1430_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1429_);
return v___x_1430_;
}
}
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_insert___redArg(lean_object* v_ext_1432_, lean_object* v_env_1433_, lean_object* v_declName_1434_, lean_object* v_val_1435_, uint8_t v_allowOverwrite_1436_){
_start:
{
lean_object* v___x_1448_; 
v___x_1448_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1433_, v_declName_1434_);
if (lean_obj_tag(v___x_1448_) == 1)
{
lean_object* v_val_1449_; lean_object* v_name_1450_; lean_object* v___x_1451_; lean_object* v___x_1452_; lean_object* v___x_1453_; lean_object* v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; uint8_t v___x_1457_; lean_object* v___x_1458_; lean_object* v___x_1459_; lean_object* v___x_1460_; lean_object* v___x_1461_; lean_object* v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; lean_object* v___x_1473_; 
lean_dec(v_val_1435_);
v_val_1449_ = lean_ctor_get(v___x_1448_, 0);
lean_inc(v_val_1449_);
lean_dec_ref_known(v___x_1448_, 1);
v_name_1450_ = lean_ctor_get(v_ext_1432_, 1);
lean_inc(v_name_1450_);
lean_dec_ref(v_ext_1432_);
v___x_1451_ = lean_box(0);
v___x_1452_ = ((lean_object*)(l_Lean_TagDeclarationExtension_tag___closed__3));
v___x_1453_ = ((lean_object*)(l_Lean_MapDeclarationExtension_insert___redArg___closed__0));
v___x_1454_ = lean_unsigned_to_nat(306u);
v___x_1455_ = lean_unsigned_to_nat(4u);
v___x_1456_ = ((lean_object*)(l_Lean_MapDeclarationExtension_insert___redArg___closed__1));
v___x_1457_ = 1;
v___x_1458_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_declName_1434_, v___x_1457_);
v___x_1459_ = lean_string_append(v___x_1456_, v___x_1458_);
lean_dec_ref(v___x_1458_);
v___x_1460_ = ((lean_object*)(l_Lean_MapDeclarationExtension_insert___redArg___closed__2));
v___x_1461_ = lean_string_append(v___x_1459_, v___x_1460_);
v___x_1462_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1450_, v___x_1457_);
v___x_1463_ = lean_string_append(v___x_1461_, v___x_1462_);
lean_dec_ref(v___x_1462_);
v___x_1464_ = ((lean_object*)(l_Lean_MapDeclarationExtension_insert___redArg___closed__3));
v___x_1465_ = lean_string_append(v___x_1463_, v___x_1464_);
v___x_1466_ = l_Lean_Environment_allImportedModuleNames(v_env_1433_);
v___x_1467_ = lean_array_get(v___x_1451_, v___x_1466_, v_val_1449_);
lean_dec(v_val_1449_);
lean_dec_ref(v___x_1466_);
v___x_1468_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1467_, v___x_1457_);
v___x_1469_ = lean_string_append(v___x_1465_, v___x_1468_);
lean_dec_ref(v___x_1468_);
v___x_1470_ = ((lean_object*)(l_Lean_MapDeclarationExtension_insert___redArg___closed__4));
v___x_1471_ = lean_string_append(v___x_1469_, v___x_1470_);
v___x_1472_ = l_mkPanicMessageWithDecl(v___x_1452_, v___x_1453_, v___x_1454_, v___x_1455_, v___x_1471_);
lean_dec_ref(v___x_1471_);
v___x_1473_ = lean_panic_fn_borrowed(v_env_1433_, v___x_1472_);
lean_dec_ref(v_env_1433_);
return v___x_1473_;
}
else
{
lean_dec(v___x_1448_);
if (v_allowOverwrite_1436_ == 0)
{
lean_object* v_toEnvExtension_1474_; lean_object* v_name_1475_; lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; lean_object* v_state_1480_; uint8_t v___x_1481_; 
v_toEnvExtension_1474_ = lean_ctor_get(v_ext_1432_, 0);
v_name_1475_ = lean_ctor_get(v_ext_1432_, 1);
v___x_1476_ = lean_box(1);
v___x_1477_ = lean_box(0);
v___x_1478_ = lean_obj_once(&l_Lean_MapDeclarationExtension_insert___redArg___closed__5, &l_Lean_MapDeclarationExtension_insert___redArg___closed__5_once, _init_l_Lean_MapDeclarationExtension_insert___redArg___closed__5);
v___x_1479_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1478_, v_toEnvExtension_1474_, v_env_1433_, v___x_1476_, v___x_1477_, v_allowOverwrite_1436_);
v_state_1480_ = lean_ctor_get(v___x_1479_, 1);
lean_inc(v_state_1480_);
lean_dec(v___x_1479_);
v___x_1481_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_declName_1434_, v_state_1480_);
lean_dec(v_state_1480_);
if (v___x_1481_ == 0)
{
goto v___jp_1437_;
}
else
{
lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; lean_object* v___x_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; lean_object* v___x_1492_; lean_object* v___x_1493_; lean_object* v___x_1494_; lean_object* v___x_1495_; lean_object* v___x_1496_; 
lean_inc(v_name_1475_);
lean_dec(v_val_1435_);
lean_dec_ref(v_ext_1432_);
v___x_1482_ = ((lean_object*)(l_Lean_TagDeclarationExtension_tag___closed__3));
v___x_1483_ = ((lean_object*)(l_Lean_MapDeclarationExtension_insert___redArg___closed__0));
v___x_1484_ = lean_unsigned_to_nat(313u);
v___x_1485_ = lean_unsigned_to_nat(4u);
v___x_1486_ = ((lean_object*)(l_Lean_MapDeclarationExtension_insert___redArg___closed__1));
v___x_1487_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_declName_1434_, v___x_1481_);
v___x_1488_ = lean_string_append(v___x_1486_, v___x_1487_);
lean_dec_ref(v___x_1487_);
v___x_1489_ = ((lean_object*)(l_Lean_MapDeclarationExtension_insert___redArg___closed__2));
v___x_1490_ = lean_string_append(v___x_1488_, v___x_1489_);
v___x_1491_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1475_, v___x_1481_);
v___x_1492_ = lean_string_append(v___x_1490_, v___x_1491_);
lean_dec_ref(v___x_1491_);
v___x_1493_ = ((lean_object*)(l_Lean_MapDeclarationExtension_insert___redArg___closed__6));
v___x_1494_ = lean_string_append(v___x_1492_, v___x_1493_);
v___x_1495_ = l_mkPanicMessageWithDecl(v___x_1482_, v___x_1483_, v___x_1484_, v___x_1485_, v___x_1494_);
lean_dec_ref(v___x_1494_);
v___x_1496_ = lean_panic_fn_borrowed(v_env_1433_, v___x_1495_);
lean_dec_ref(v_env_1433_);
return v___x_1496_;
}
}
else
{
goto v___jp_1437_;
}
}
v___jp_1437_:
{
lean_object* v_toEnvExtension_1438_; lean_object* v_addEntryFn_1439_; lean_object* v_asyncMode_1440_; uint8_t v_logWrites_1441_; lean_object* v___x_1442_; lean_object* v___f_1443_; uint8_t v___x_1444_; 
v_toEnvExtension_1438_ = lean_ctor_get(v_ext_1432_, 0);
lean_inc_ref(v_toEnvExtension_1438_);
v_addEntryFn_1439_ = lean_ctor_get(v_ext_1432_, 3);
lean_inc(v_addEntryFn_1439_);
lean_dec_ref(v_ext_1432_);
v_asyncMode_1440_ = lean_ctor_get(v_toEnvExtension_1438_, 2);
lean_inc(v_asyncMode_1440_);
v_logWrites_1441_ = lean_ctor_get_uint8(v_toEnvExtension_1438_, sizeof(void*)*6);
lean_inc(v_declName_1434_);
v___x_1442_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1442_, 0, v_declName_1434_);
lean_ctor_set(v___x_1442_, 1, v_val_1435_);
v___f_1443_ = lean_alloc_closure((void*)(l_Lean_MapDeclarationExtension_insert___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1443_, 0, v_addEntryFn_1439_);
lean_closure_set(v___f_1443_, 1, v___x_1442_);
v___x_1444_ = 1;
if (v_logWrites_1441_ == 0)
{
lean_object* v___x_1445_; 
v___x_1445_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1438_, v_env_1433_, v___f_1443_, v_asyncMode_1440_, v_declName_1434_, v___x_1444_);
lean_dec(v_asyncMode_1440_);
return v___x_1445_;
}
else
{
lean_object* v___x_1446_; lean_object* v___x_1447_; 
lean_inc(v_declName_1434_);
v___x_1446_ = l_Lean_Environment_logDeclChange(v_env_1433_, v_declName_1434_);
v___x_1447_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1438_, v___x_1446_, v___f_1443_, v_asyncMode_1440_, v_declName_1434_, v___x_1444_);
lean_dec(v_asyncMode_1440_);
return v___x_1447_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_insert___redArg___boxed(lean_object* v_ext_1497_, lean_object* v_env_1498_, lean_object* v_declName_1499_, lean_object* v_val_1500_, lean_object* v_allowOverwrite_1501_){
_start:
{
uint8_t v_allowOverwrite_boxed_1502_; lean_object* v_res_1503_; 
v_allowOverwrite_boxed_1502_ = lean_unbox(v_allowOverwrite_1501_);
v_res_1503_ = l_Lean_MapDeclarationExtension_insert___redArg(v_ext_1497_, v_env_1498_, v_declName_1499_, v_val_1500_, v_allowOverwrite_boxed_1502_);
return v_res_1503_;
}
}
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_insert(lean_object* v_00_u03b1_1504_, lean_object* v_ext_1505_, lean_object* v_env_1506_, lean_object* v_declName_1507_, lean_object* v_val_1508_, uint8_t v_allowOverwrite_1509_){
_start:
{
lean_object* v___x_1510_; 
v___x_1510_ = l_Lean_MapDeclarationExtension_insert___redArg(v_ext_1505_, v_env_1506_, v_declName_1507_, v_val_1508_, v_allowOverwrite_1509_);
return v___x_1510_;
}
}
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_insert___boxed(lean_object* v_00_u03b1_1511_, lean_object* v_ext_1512_, lean_object* v_env_1513_, lean_object* v_declName_1514_, lean_object* v_val_1515_, lean_object* v_allowOverwrite_1516_){
_start:
{
uint8_t v_allowOverwrite_boxed_1517_; lean_object* v_res_1518_; 
v_allowOverwrite_boxed_1517_ = lean_unbox(v_allowOverwrite_1516_);
v_res_1518_ = l_Lean_MapDeclarationExtension_insert(v_00_u03b1_1511_, v_ext_1512_, v_env_1513_, v_declName_1514_, v_val_1515_, v_allowOverwrite_boxed_1517_);
return v_res_1518_;
}
}
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_find_x3f___redArg(lean_object* v_ext_1519_, lean_object* v_env_1520_, lean_object* v_declName_1521_, lean_object* v_asyncMode_1522_, uint8_t v_level_1523_){
_start:
{
lean_object* v___x_1524_; lean_object* v___x_1525_; 
v___x_1524_ = lean_box(1);
v___x_1525_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1520_, v_declName_1521_);
if (!lean_is_scalar(v___x_1525_))
{
lean_object* v_val_1532_; lean_object* v___x_1533_; lean_object* v___x_1534_; 
v_val_1532_ = lean_ctor_get(v___x_1525_, 0);
lean_inc(v_val_1532_);
lean_dec_ref_known(v___x_1525_, 1);
v___x_1533_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_1524_, v_ext_1519_, v_env_1520_, v_val_1532_, v_level_1523_);
lean_dec(v_val_1532_);
v___x_1534_ = l_Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0___redArg(v___x_1533_, v_declName_1521_);
lean_dec(v_declName_1521_);
lean_dec_ref(v___x_1533_);
if (!lean_is_scalar(v___x_1534_))
{
lean_object* v_val_1536_; lean_object* v___x_1538_; uint8_t v_isShared_1539_; uint8_t v_isSharedCheck_1544_; 
v_val_1536_ = lean_ctor_get(v___x_1534_, 0);
v_isSharedCheck_1544_ = !lean_is_exclusive(v___x_1534_);
if (v_isSharedCheck_1544_ == 0)
{
v___x_1538_ = v___x_1534_;
v_isShared_1539_ = v_isSharedCheck_1544_;
goto v_resetjp_1537_;
}
else
{
lean_inc(v_val_1536_);
lean_dec(v___x_1534_);
v___x_1538_ = lean_box(0);
v_isShared_1539_ = v_isSharedCheck_1544_;
goto v_resetjp_1537_;
}
v_resetjp_1537_:
{
lean_object* v_snd_1540_; lean_object* v___x_1542_; 
v_snd_1540_ = lean_ctor_get(v_val_1536_, 1);
lean_inc(v_snd_1540_);
lean_dec(v_val_1536_);
if (v_isShared_1539_ == 0)
{
lean_ctor_set(v___x_1538_, 0, v_snd_1540_);
v___x_1542_ = v___x_1538_;
goto v_reusejp_1541_;
}
else
{
lean_object* v_reuseFailAlloc_1543_; 
v_reuseFailAlloc_1543_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1543_, 0, v_snd_1540_);
v___x_1542_ = v_reuseFailAlloc_1543_;
goto v_reusejp_1541_;
}
v_reusejp_1541_:
{
return v___x_1542_;
}
}
}
else
{
lean_object* v___x_1535_; 
v___x_1535_ = lean_box(0);
return v___x_1535_;
}
}
else
{
lean_object* v_toEnvExtension_1526_; uint8_t v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; lean_object* v_state_1530_; lean_object* v___x_1531_; 
v_toEnvExtension_1526_ = lean_ctor_get(v_ext_1519_, 0);
v___x_1527_ = 0;
v___x_1528_ = lean_obj_once(&l_Lean_MapDeclarationExtension_insert___redArg___closed__5, &l_Lean_MapDeclarationExtension_insert___redArg___closed__5_once, _init_l_Lean_MapDeclarationExtension_insert___redArg___closed__5);
lean_inc(v_declName_1521_);
v___x_1529_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1528_, v_toEnvExtension_1526_, v_env_1520_, v_asyncMode_1522_, v_declName_1521_, v___x_1527_);
v_state_1530_ = lean_ctor_get(v___x_1529_, 1);
lean_inc(v_state_1530_);
lean_dec(v___x_1529_);
v___x_1531_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_state_1530_, v_declName_1521_);
lean_dec(v_declName_1521_);
lean_dec(v_state_1530_);
return v___x_1531_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_find_x3f___redArg___boxed(lean_object* v_ext_1545_, lean_object* v_env_1546_, lean_object* v_declName_1547_, lean_object* v_asyncMode_1548_, lean_object* v_level_1549_){
_start:
{
uint8_t v_level_boxed_1550_; lean_object* v_res_1551_; 
v_level_boxed_1550_ = lean_unbox(v_level_1549_);
v_res_1551_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v_ext_1545_, v_env_1546_, v_declName_1547_, v_asyncMode_1548_, v_level_boxed_1550_);
lean_dec(v_asyncMode_1548_);
lean_dec_ref(v_env_1546_);
lean_dec_ref(v_ext_1545_);
return v_res_1551_;
}
}
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_find_x3f(lean_object* v_00_u03b1_1552_, lean_object* v_inst_1553_, lean_object* v_ext_1554_, lean_object* v_env_1555_, lean_object* v_declName_1556_, lean_object* v_asyncMode_1557_, uint8_t v_level_1558_){
_start:
{
lean_object* v___x_1559_; 
v___x_1559_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v_ext_1554_, v_env_1555_, v_declName_1556_, v_asyncMode_1557_, v_level_1558_);
return v___x_1559_;
}
}
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_find_x3f___boxed(lean_object* v_00_u03b1_1560_, lean_object* v_inst_1561_, lean_object* v_ext_1562_, lean_object* v_env_1563_, lean_object* v_declName_1564_, lean_object* v_asyncMode_1565_, lean_object* v_level_1566_){
_start:
{
uint8_t v_level_boxed_1567_; lean_object* v_res_1568_; 
v_level_boxed_1567_ = lean_unbox(v_level_1566_);
v_res_1568_ = l_Lean_MapDeclarationExtension_find_x3f(v_00_u03b1_1560_, v_inst_1561_, v_ext_1562_, v_env_1563_, v_declName_1564_, v_asyncMode_1565_, v_level_boxed_1567_);
lean_dec(v_asyncMode_1565_);
lean_dec_ref(v_env_1563_);
lean_dec_ref(v_ext_1562_);
lean_dec(v_inst_1561_);
return v_res_1568_;
}
}
LEAN_EXPORT uint8_t l_Lean_MapDeclarationExtension_contains___redArg(lean_object* v_ext_1569_, lean_object* v_env_1570_, lean_object* v_declName_1571_, lean_object* v_asyncMode_1572_){
_start:
{
lean_object* v___x_1573_; lean_object* v___x_1574_; 
v___x_1573_ = lean_box(1);
v___x_1574_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1570_, v_declName_1571_);
if (!lean_is_scalar(v___x_1574_))
{
lean_object* v_val_1581_; uint8_t v___x_1582_; lean_object* v___x_1583_; lean_object* v___x_1584_; 
v_val_1581_ = lean_ctor_get(v___x_1574_, 0);
lean_inc(v_val_1581_);
lean_dec_ref_known(v___x_1574_, 1);
v___x_1582_ = 0;
v___x_1583_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_1573_, v_ext_1569_, v_env_1570_, v_val_1581_, v___x_1582_);
lean_dec(v_val_1581_);
v___x_1584_ = l_Lean_findSortedByNameCore_x3f___at___00Lean_findSortedByName_x3f_spec__0___redArg(v___x_1583_, v_declName_1571_);
lean_dec(v_declName_1571_);
lean_dec_ref(v___x_1583_);
if (!lean_is_scalar(v___x_1584_))
{
uint8_t v___x_1586_; 
lean_dec_ref_known(v___x_1584_, 1);
v___x_1586_ = 1;
return v___x_1586_;
}
else
{
uint8_t v___x_1585_; 
v___x_1585_ = 0;
return v___x_1585_;
}
}
else
{
lean_object* v_toEnvExtension_1575_; uint8_t v___x_1576_; lean_object* v___x_1577_; lean_object* v___x_1578_; lean_object* v_state_1579_; uint8_t v___x_1580_; 
v_toEnvExtension_1575_ = lean_ctor_get(v_ext_1569_, 0);
v___x_1576_ = 0;
v___x_1577_ = lean_obj_once(&l_Lean_MapDeclarationExtension_insert___redArg___closed__5, &l_Lean_MapDeclarationExtension_insert___redArg___closed__5_once, _init_l_Lean_MapDeclarationExtension_insert___redArg___closed__5);
lean_inc(v_declName_1571_);
v___x_1578_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1577_, v_toEnvExtension_1575_, v_env_1570_, v_asyncMode_1572_, v_declName_1571_, v___x_1576_);
v_state_1579_ = lean_ctor_get(v___x_1578_, 1);
lean_inc(v_state_1579_);
lean_dec(v___x_1578_);
v___x_1580_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_declName_1571_, v_state_1579_);
lean_dec(v_state_1579_);
lean_dec(v_declName_1571_);
return v___x_1580_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_contains___redArg___boxed(lean_object* v_ext_1587_, lean_object* v_env_1588_, lean_object* v_declName_1589_, lean_object* v_asyncMode_1590_){
_start:
{
uint8_t v_res_1591_; lean_object* v_r_1592_; 
v_res_1591_ = l_Lean_MapDeclarationExtension_contains___redArg(v_ext_1587_, v_env_1588_, v_declName_1589_, v_asyncMode_1590_);
lean_dec(v_asyncMode_1590_);
lean_dec_ref(v_env_1588_);
lean_dec_ref(v_ext_1587_);
v_r_1592_ = lean_box(v_res_1591_);
return v_r_1592_;
}
}
LEAN_EXPORT uint8_t l_Lean_MapDeclarationExtension_contains(lean_object* v_00_u03b1_1593_, lean_object* v_inst_1594_, lean_object* v_ext_1595_, lean_object* v_env_1596_, lean_object* v_declName_1597_, lean_object* v_asyncMode_1598_){
_start:
{
uint8_t v___x_1599_; 
v___x_1599_ = l_Lean_MapDeclarationExtension_contains___redArg(v_ext_1595_, v_env_1596_, v_declName_1597_, v_asyncMode_1598_);
return v___x_1599_;
}
}
LEAN_EXPORT lean_object* l_Lean_MapDeclarationExtension_contains___boxed(lean_object* v_00_u03b1_1600_, lean_object* v_inst_1601_, lean_object* v_ext_1602_, lean_object* v_env_1603_, lean_object* v_declName_1604_, lean_object* v_asyncMode_1605_){
_start:
{
uint8_t v_res_1606_; lean_object* v_r_1607_; 
v_res_1606_ = l_Lean_MapDeclarationExtension_contains(v_00_u03b1_1600_, v_inst_1601_, v_ext_1602_, v_env_1603_, v_declName_1604_, v_asyncMode_1605_);
lean_dec(v_asyncMode_1605_);
lean_dec_ref(v_env_1603_);
lean_dec_ref(v_ext_1602_);
lean_dec(v_inst_1601_);
v_r_1607_ = lean_box(v_res_1606_);
return v_r_1607_;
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
