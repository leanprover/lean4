// Lean compiler output
// Module: Lean.Structure
// Imports: public import Lean.ProjFns public import Lean.Exception public import Init.While public import Init.Data.Range.Polymorphic.RangeIterator import Init.Data.Range.Polymorphic.Iterators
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
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Array_eraseReps___redArg(lean_object*, lean_object*);
uint8_t l_Array_contains___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Name_lt___boxed(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t);
lean_object* l_Array_instInhabited___redArg();
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_WellFounded_opaqueFix_u2083___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_While_0__repeatM_erased___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t l_Lean_NameSet_contains(lean_object*, lean_object*);
lean_object* l_Lean_NameSet_insert(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fswap(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_quickLt(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_registerPersistentEnvExtensionUnsafe___redArg(lean_object*);
lean_object* l_Lean_instInhabitedPersistentEnvExtensionState___redArg(lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_PersistentEnvExtension_getModuleEntries___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Environment_logDeclChange(lean_object*, lean_object*);
lean_object* l_Lean_Name_beq___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Name_hash___override___boxed(lean_object*);
lean_object* l_Lean_PersistentHashMap_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_registerEnvExtension___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_Name_isSuffixOf(lean_object*, lean_object*);
lean_object* l_Array_erase___redArg(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_NameSet_empty;
lean_object* l_Lean_PersistentHashMap_find_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_throwError___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Lean_Name_reprPrec(lean_object*, lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
lean_object* l_Lean_instReprBinderInfo_repr(uint8_t, lean_object*);
lean_object* l_Lean_instReprExpr_repr(lean_object*, lean_object*);
lean_object* lean_string_length(lean_object*);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Environment_getProjectionFnInfo_x3f(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedConstructorVal_default;
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_string_append(lean_object*, lean_object*);
static const lean_ctor_object l_Lean_instInhabitedStructureFieldInfo_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 8, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_instInhabitedStructureFieldInfo_default___closed__0 = (const lean_object*)&l_Lean_instInhabitedStructureFieldInfo_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedStructureFieldInfo_default = (const lean_object*)&l_Lean_instInhabitedStructureFieldInfo_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedStructureFieldInfo = (const lean_object*)&l_Lean_instInhabitedStructureFieldInfo_default___closed__0_value;
static const lean_string_object l_Option_repr___at___00Lean_instReprStructureFieldInfo_repr_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "none"};
static const lean_object* l_Option_repr___at___00Lean_instReprStructureFieldInfo_repr_spec__0___closed__0 = (const lean_object*)&l_Option_repr___at___00Lean_instReprStructureFieldInfo_repr_spec__0___closed__0_value;
static const lean_ctor_object l_Option_repr___at___00Lean_instReprStructureFieldInfo_repr_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Option_repr___at___00Lean_instReprStructureFieldInfo_repr_spec__0___closed__0_value)}};
static const lean_object* l_Option_repr___at___00Lean_instReprStructureFieldInfo_repr_spec__0___closed__1 = (const lean_object*)&l_Option_repr___at___00Lean_instReprStructureFieldInfo_repr_spec__0___closed__1_value;
static const lean_string_object l_Option_repr___at___00Lean_instReprStructureFieldInfo_repr_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "some "};
static const lean_object* l_Option_repr___at___00Lean_instReprStructureFieldInfo_repr_spec__0___closed__2 = (const lean_object*)&l_Option_repr___at___00Lean_instReprStructureFieldInfo_repr_spec__0___closed__2_value;
static const lean_ctor_object l_Option_repr___at___00Lean_instReprStructureFieldInfo_repr_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Option_repr___at___00Lean_instReprStructureFieldInfo_repr_spec__0___closed__2_value)}};
static const lean_object* l_Option_repr___at___00Lean_instReprStructureFieldInfo_repr_spec__0___closed__3 = (const lean_object*)&l_Option_repr___at___00Lean_instReprStructureFieldInfo_repr_spec__0___closed__3_value;
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_instReprStructureFieldInfo_repr_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_instReprStructureFieldInfo_repr_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_instReprStructureFieldInfo_repr_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_instReprStructureFieldInfo_repr_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_instReprStructureFieldInfo_repr_spec__2(lean_object*);
static const lean_string_object l_Lean_instReprStructureFieldInfo_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "{ "};
static const lean_object* l_Lean_instReprStructureFieldInfo_repr___redArg___closed__0 = (const lean_object*)&l_Lean_instReprStructureFieldInfo_repr___redArg___closed__0_value;
static const lean_string_object l_Lean_instReprStructureFieldInfo_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "fieldName"};
static const lean_object* l_Lean_instReprStructureFieldInfo_repr___redArg___closed__1 = (const lean_object*)&l_Lean_instReprStructureFieldInfo_repr___redArg___closed__1_value;
static const lean_ctor_object l_Lean_instReprStructureFieldInfo_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprStructureFieldInfo_repr___redArg___closed__1_value)}};
static const lean_object* l_Lean_instReprStructureFieldInfo_repr___redArg___closed__2 = (const lean_object*)&l_Lean_instReprStructureFieldInfo_repr___redArg___closed__2_value;
static const lean_ctor_object l_Lean_instReprStructureFieldInfo_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instReprStructureFieldInfo_repr___redArg___closed__2_value)}};
static const lean_object* l_Lean_instReprStructureFieldInfo_repr___redArg___closed__3 = (const lean_object*)&l_Lean_instReprStructureFieldInfo_repr___redArg___closed__3_value;
static const lean_string_object l_Lean_instReprStructureFieldInfo_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l_Lean_instReprStructureFieldInfo_repr___redArg___closed__4 = (const lean_object*)&l_Lean_instReprStructureFieldInfo_repr___redArg___closed__4_value;
static const lean_ctor_object l_Lean_instReprStructureFieldInfo_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprStructureFieldInfo_repr___redArg___closed__4_value)}};
static const lean_object* l_Lean_instReprStructureFieldInfo_repr___redArg___closed__5 = (const lean_object*)&l_Lean_instReprStructureFieldInfo_repr___redArg___closed__5_value;
static const lean_ctor_object l_Lean_instReprStructureFieldInfo_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprStructureFieldInfo_repr___redArg___closed__3_value),((lean_object*)&l_Lean_instReprStructureFieldInfo_repr___redArg___closed__5_value)}};
static const lean_object* l_Lean_instReprStructureFieldInfo_repr___redArg___closed__6 = (const lean_object*)&l_Lean_instReprStructureFieldInfo_repr___redArg___closed__6_value;
static lean_once_cell_t l_Lean_instReprStructureFieldInfo_repr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instReprStructureFieldInfo_repr___redArg___closed__7;
static const lean_string_object l_Lean_instReprStructureFieldInfo_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Lean_instReprStructureFieldInfo_repr___redArg___closed__8 = (const lean_object*)&l_Lean_instReprStructureFieldInfo_repr___redArg___closed__8_value;
static const lean_ctor_object l_Lean_instReprStructureFieldInfo_repr___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprStructureFieldInfo_repr___redArg___closed__8_value)}};
static const lean_object* l_Lean_instReprStructureFieldInfo_repr___redArg___closed__9 = (const lean_object*)&l_Lean_instReprStructureFieldInfo_repr___redArg___closed__9_value;
static const lean_string_object l_Lean_instReprStructureFieldInfo_repr___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "projFn"};
static const lean_object* l_Lean_instReprStructureFieldInfo_repr___redArg___closed__10 = (const lean_object*)&l_Lean_instReprStructureFieldInfo_repr___redArg___closed__10_value;
static const lean_ctor_object l_Lean_instReprStructureFieldInfo_repr___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprStructureFieldInfo_repr___redArg___closed__10_value)}};
static const lean_object* l_Lean_instReprStructureFieldInfo_repr___redArg___closed__11 = (const lean_object*)&l_Lean_instReprStructureFieldInfo_repr___redArg___closed__11_value;
static lean_once_cell_t l_Lean_instReprStructureFieldInfo_repr___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instReprStructureFieldInfo_repr___redArg___closed__12;
static const lean_string_object l_Lean_instReprStructureFieldInfo_repr___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "subobject\?"};
static const lean_object* l_Lean_instReprStructureFieldInfo_repr___redArg___closed__13 = (const lean_object*)&l_Lean_instReprStructureFieldInfo_repr___redArg___closed__13_value;
static const lean_ctor_object l_Lean_instReprStructureFieldInfo_repr___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprStructureFieldInfo_repr___redArg___closed__13_value)}};
static const lean_object* l_Lean_instReprStructureFieldInfo_repr___redArg___closed__14 = (const lean_object*)&l_Lean_instReprStructureFieldInfo_repr___redArg___closed__14_value;
static lean_once_cell_t l_Lean_instReprStructureFieldInfo_repr___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instReprStructureFieldInfo_repr___redArg___closed__15;
static const lean_string_object l_Lean_instReprStructureFieldInfo_repr___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "binderInfo"};
static const lean_object* l_Lean_instReprStructureFieldInfo_repr___redArg___closed__16 = (const lean_object*)&l_Lean_instReprStructureFieldInfo_repr___redArg___closed__16_value;
static const lean_ctor_object l_Lean_instReprStructureFieldInfo_repr___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprStructureFieldInfo_repr___redArg___closed__16_value)}};
static const lean_object* l_Lean_instReprStructureFieldInfo_repr___redArg___closed__17 = (const lean_object*)&l_Lean_instReprStructureFieldInfo_repr___redArg___closed__17_value;
static const lean_string_object l_Lean_instReprStructureFieldInfo_repr___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "autoParam\?"};
static const lean_object* l_Lean_instReprStructureFieldInfo_repr___redArg___closed__18 = (const lean_object*)&l_Lean_instReprStructureFieldInfo_repr___redArg___closed__18_value;
static const lean_ctor_object l_Lean_instReprStructureFieldInfo_repr___redArg___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprStructureFieldInfo_repr___redArg___closed__18_value)}};
static const lean_object* l_Lean_instReprStructureFieldInfo_repr___redArg___closed__19 = (const lean_object*)&l_Lean_instReprStructureFieldInfo_repr___redArg___closed__19_value;
static const lean_string_object l_Lean_instReprStructureFieldInfo_repr___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " }"};
static const lean_object* l_Lean_instReprStructureFieldInfo_repr___redArg___closed__20 = (const lean_object*)&l_Lean_instReprStructureFieldInfo_repr___redArg___closed__20_value;
static lean_once_cell_t l_Lean_instReprStructureFieldInfo_repr___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instReprStructureFieldInfo_repr___redArg___closed__21;
static lean_once_cell_t l_Lean_instReprStructureFieldInfo_repr___redArg___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instReprStructureFieldInfo_repr___redArg___closed__22;
static const lean_ctor_object l_Lean_instReprStructureFieldInfo_repr___redArg___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprStructureFieldInfo_repr___redArg___closed__0_value)}};
static const lean_object* l_Lean_instReprStructureFieldInfo_repr___redArg___closed__23 = (const lean_object*)&l_Lean_instReprStructureFieldInfo_repr___redArg___closed__23_value;
static const lean_ctor_object l_Lean_instReprStructureFieldInfo_repr___redArg___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprStructureFieldInfo_repr___redArg___closed__20_value)}};
static const lean_object* l_Lean_instReprStructureFieldInfo_repr___redArg___closed__24 = (const lean_object*)&l_Lean_instReprStructureFieldInfo_repr___redArg___closed__24_value;
LEAN_EXPORT lean_object* l_Lean_instReprStructureFieldInfo_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instReprStructureFieldInfo_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instReprStructureFieldInfo_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instReprStructureFieldInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instReprStructureFieldInfo_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instReprStructureFieldInfo___closed__0 = (const lean_object*)&l_Lean_instReprStructureFieldInfo___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instReprStructureFieldInfo = (const lean_object*)&l_Lean_instReprStructureFieldInfo___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_StructureFieldInfo_lt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_StructureFieldInfo_lt___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_Lean_instInhabitedStructureParentInfo_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_instInhabitedStructureParentInfo_default___closed__0 = (const lean_object*)&l_Lean_instInhabitedStructureParentInfo_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedStructureParentInfo_default = (const lean_object*)&l_Lean_instInhabitedStructureParentInfo_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedStructureParentInfo = (const lean_object*)&l_Lean_instInhabitedStructureParentInfo_default___closed__0_value;
static const lean_array_object l_Lean_instInhabitedStructureInfo_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_instInhabitedStructureInfo_default___closed__0 = (const lean_object*)&l_Lean_instInhabitedStructureInfo_default___closed__0_value;
static const lean_ctor_object l_Lean_instInhabitedStructureInfo_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instInhabitedStructureInfo_default___closed__0_value),((lean_object*)&l_Lean_instInhabitedStructureInfo_default___closed__0_value),((lean_object*)&l_Lean_instInhabitedStructureInfo_default___closed__0_value)}};
static const lean_object* l_Lean_instInhabitedStructureInfo_default___closed__1 = (const lean_object*)&l_Lean_instInhabitedStructureInfo_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedStructureInfo_default = (const lean_object*)&l_Lean_instInhabitedStructureInfo_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedStructureInfo = (const lean_object*)&l_Lean_instInhabitedStructureInfo_default___closed__1_value;
LEAN_EXPORT uint8_t l_Lean_StructureInfo_lt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_StructureInfo_lt___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_StructureInfo_getProjFn_x3f_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_StructureInfo_getProjFn_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_StructureInfo_getProjFn_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_StructureInfo_getProjFn_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_StructureInfo_getProjFn_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_StructureInfo_getProjFn_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_instInhabitedStructureState_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedStructureState_default___closed__0;
static lean_once_cell_t l_Lean_instInhabitedStructureState_default___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedStructureState_default___closed__1;
LEAN_EXPORT lean_object* l_Lean_instInhabitedStructureState_default;
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_instInhabitedStructureState;
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__0_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__0_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__8___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0___redArg___lam__0, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0___redArg___closed__0_value;
static const lean_array_object l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0___redArg___closed__1 = (const lean_object*)&l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__1_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__1_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__2_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__2_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5_spec__7_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5_spec__7___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5_spec__8___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__3_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__4_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__4_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__5_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__5_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Structure_0__Lean_initFn___closed__0_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Structure_0__Lean_initFn___lam__0_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2____boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Structure_0__Lean_initFn___closed__0_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Structure_0__Lean_initFn___closed__0_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Structure_0__Lean_initFn___closed__1_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Structure_0__Lean_initFn___closed__1_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Structure_0__Lean_initFn___closed__1_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Structure_0__Lean_initFn___closed__2_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Structure_0__Lean_initFn___closed__1_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Structure_0__Lean_initFn___closed__2_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Structure_0__Lean_initFn___closed__2_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Structure_0__Lean_initFn___closed__3_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Structure_0__Lean_initFn___closed__3_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Structure_0__Lean_initFn___closed__3_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Structure_0__Lean_initFn___closed__4_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Structure_0__Lean_initFn___closed__2_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Structure_0__Lean_initFn___closed__3_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Structure_0__Lean_initFn___closed__4_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Structure_0__Lean_initFn___closed__4_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Structure_0__Lean_initFn___closed__5_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Structure"};
static const lean_object* l___private_Lean_Structure_0__Lean_initFn___closed__5_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Structure_0__Lean_initFn___closed__5_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Structure_0__Lean_initFn___closed__6_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Structure_0__Lean_initFn___closed__4_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Structure_0__Lean_initFn___closed__5_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(182, 99, 41, 156, 128, 75, 220, 191)}};
static const lean_object* l___private_Lean_Structure_0__Lean_initFn___closed__6_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Structure_0__Lean_initFn___closed__6_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Structure_0__Lean_initFn___closed__7_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Structure_0__Lean_initFn___lam__1_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2____boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Structure_0__Lean_initFn___closed__7_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Structure_0__Lean_initFn___closed__7_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Structure_0__Lean_initFn___closed__8_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Structure_0__Lean_initFn___lam__2_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2____boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Structure_0__Lean_initFn___closed__8_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Structure_0__Lean_initFn___closed__8_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Structure_0__Lean_initFn___closed__9_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Structure_0__Lean_initFn___closed__6_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(95, 65, 245, 208, 160, 42, 187, 12)}};
static const lean_object* l___private_Lean_Structure_0__Lean_initFn___closed__9_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Structure_0__Lean_initFn___closed__9_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Structure_0__Lean_initFn___closed__10_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Structure_0__Lean_initFn___closed__9_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Structure_0__Lean_initFn___closed__3_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(18, 218, 80, 170, 109, 89, 69, 212)}};
static const lean_object* l___private_Lean_Structure_0__Lean_initFn___closed__10_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Structure_0__Lean_initFn___closed__10_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Structure_0__Lean_initFn___closed__11_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "structureExt"};
static const lean_object* l___private_Lean_Structure_0__Lean_initFn___closed__11_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Structure_0__Lean_initFn___closed__11_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Structure_0__Lean_initFn___closed__12_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Structure_0__Lean_initFn___closed__10_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Structure_0__Lean_initFn___closed__11_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(159, 77, 126, 118, 66, 118, 83, 124)}};
static const lean_object* l___private_Lean_Structure_0__Lean_initFn___closed__12_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Structure_0__Lean_initFn___closed__12_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Structure_0__Lean_initFn___closed__13_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Structure_0__Lean_initFn___lam__3_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Structure_0__Lean_initFn___closed__13_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Structure_0__Lean_initFn___closed__13_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Structure_0__Lean_initFn___closed__14_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Structure_0__Lean_initFn___closed__14_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Structure_0__Lean_initFn___closed__15_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Structure_0__Lean_initFn___closed__15_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Structure_0__Lean_initFn___closed__16_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Structure_0__Lean_initFn___closed__16_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Structure_0__Lean_initFn___closed__17_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Structure_0__Lean_initFn___closed__17_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Structure_0__Lean_initFn___closed__18_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Structure_0__Lean_initFn___closed__18_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_;
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5_spec__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5_spec__8(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5_spec__7_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_structureExt;
static const lean_array_object l_Lean_instInhabitedStructureDescr_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_instInhabitedStructureDescr_default___closed__0 = (const lean_object*)&l_Lean_instInhabitedStructureDescr_default___closed__0_value;
static const lean_ctor_object l_Lean_instInhabitedStructureDescr_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instInhabitedStructureDescr_default___closed__0_value)}};
static const lean_object* l_Lean_instInhabitedStructureDescr_default___closed__1 = (const lean_object*)&l_Lean_instInhabitedStructureDescr_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedStructureDescr_default = (const lean_object*)&l_Lean_instInhabitedStructureDescr_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedStructureDescr = (const lean_object*)&l_Lean_instInhabitedStructureDescr_default___closed__1_value;
LEAN_EXPORT lean_object* l_panic___at___00Lean_registerStructure_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_registerStructure_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerStructure___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_registerStructure_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_registerStructure_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerStructure_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerStructure_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerStructure_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerStructure_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0___redArg___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_registerStructure___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_registerStructure___closed__0;
static lean_once_cell_t l_Lean_registerStructure___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_registerStructure___closed__1;
static const lean_array_object l_Lean_registerStructure___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_registerStructure___closed__2 = (const lean_object*)&l_Lean_registerStructure___closed__2_value;
static const lean_string_object l_Lean_registerStructure___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Lean.Structure"};
static const lean_object* l_Lean_registerStructure___closed__3 = (const lean_object*)&l_Lean_registerStructure___closed__3_value;
static const lean_string_object l_Lean_registerStructure___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Lean.registerStructure"};
static const lean_object* l_Lean_registerStructure___closed__4 = (const lean_object*)&l_Lean_registerStructure___closed__4_value;
static const lean_string_object l_Lean_registerStructure___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "structure `"};
static const lean_object* l_Lean_registerStructure___closed__5 = (const lean_object*)&l_Lean_registerStructure___closed__5_value;
static const lean_string_object l_Lean_registerStructure___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "` is already registered"};
static const lean_object* l_Lean_registerStructure___closed__6 = (const lean_object*)&l_Lean_registerStructure___closed__6_value;
LEAN_EXPORT lean_object* l_Lean_registerStructure(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerStructure_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerStructure_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerStructure_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerStructure_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setStructureParents___redArg___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setStructureParents___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_setStructureParents___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "cannot set structure parents for `"};
static const lean_object* l_Lean_setStructureParents___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_setStructureParents___redArg___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_setStructureParents___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setStructureParents___redArg___lam__0___closed__1;
static const lean_string_object l_Lean_setStructureParents___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "`, structure not defined in current module"};
static const lean_object* l_Lean_setStructureParents___redArg___lam__0___closed__2 = (const lean_object*)&l_Lean_setStructureParents___redArg___lam__0___closed__2_value;
static lean_once_cell_t l_Lean_setStructureParents___redArg___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setStructureParents___redArg___lam__0___closed__3;
LEAN_EXPORT lean_object* l_Lean_setStructureParents___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setStructureParents___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_setStructureParents___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_setStructureParents___redArg___closed__0 = (const lean_object*)&l_Lean_setStructureParents___redArg___closed__0_value;
static const lean_closure_object l_Lean_setStructureParents___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_hash___override___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_setStructureParents___redArg___closed__1 = (const lean_object*)&l_Lean_setStructureParents___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_setStructureParents___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setStructureParents(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_getStructureInfo_x3f_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_getStructureInfo_x3f_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getStructureInfo_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getStructureInfo_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_getStructureInfo_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_getStructureInfo_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_getStructureInfo_spec__0(lean_object*);
static const lean_string_object l_Lean_getStructureInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.getStructureInfo"};
static const lean_object* l_Lean_getStructureInfo___closed__0 = (const lean_object*)&l_Lean_getStructureInfo___closed__0_value;
static const lean_string_object l_Lean_getStructureInfo___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "structure expected"};
static const lean_object* l_Lean_getStructureInfo___closed__1 = (const lean_object*)&l_Lean_getStructureInfo___closed__1_value;
static lean_once_cell_t l_Lean_getStructureInfo___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getStructureInfo___closed__2;
LEAN_EXPORT lean_object* l_Lean_getStructureInfo(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getStructureInfo___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_getStructureCtor_spec__0(lean_object*);
static const lean_string_object l_Lean_getStructureCtor___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.getStructureCtor"};
static const lean_object* l_Lean_getStructureCtor___closed__0 = (const lean_object*)&l_Lean_getStructureCtor___closed__0_value;
static lean_once_cell_t l_Lean_getStructureCtor___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getStructureCtor___closed__1;
static const lean_string_object l_Lean_getStructureCtor___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "ill-formed environment"};
static const lean_object* l_Lean_getStructureCtor___closed__2 = (const lean_object*)&l_Lean_getStructureCtor___closed__2_value;
static lean_once_cell_t l_Lean_getStructureCtor___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getStructureCtor___closed__3;
LEAN_EXPORT lean_object* l_Lean_getStructureCtor(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getStructureCtor___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getStructureFields(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getStructureFields___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getFieldInfo_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getFieldInfo_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isSubobjectField_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isSubobjectField_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getStructureParentInfo(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getStructureParentInfo___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_getStructureSubobjects_spec__0_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_getStructureSubobjects_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_getStructureSubobjects_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_getStructureSubobjects_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getStructureSubobjects(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getStructureSubobjects___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_findField_x3f_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_findField_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_findField_x3f_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_findField_x3f_spec__0___boxed(lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_findField_x3f_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_findField_x3f_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_findField_x3f_spec__1___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_findField_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_findField_x3f_spec__1(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_findField_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findField_x3f___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Structure_0__Lean_findParentProjStruct_x3f_go_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Structure_0__Lean_findParentProjStruct_x3f_go_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Structure_0__Lean_findParentProjStruct_x3f_go_spec__1___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Structure_0__Lean_findParentProjStruct_x3f_go_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Structure_0__Lean_findParentProjStruct_x3f_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_findParentProjStruct_x3f_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Structure_0__Lean_findParentProjStruct_x3f_go_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Structure_0__Lean_findParentProjStruct_x3f_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_findParentProjStruct_x3f_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findParentProjStruct_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findParentProjStruct_x3f___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_mkFlatCtorOfStructCtorName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "_flat_ctor"};
static const lean_object* l_Lean_mkFlatCtorOfStructCtorName___closed__0 = (const lean_object*)&l_Lean_mkFlatCtorOfStructCtorName___closed__0_value;
static const lean_ctor_object l_Lean_mkFlatCtorOfStructCtorName___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkFlatCtorOfStructCtorName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(72, 244, 96, 108, 193, 103, 182, 1)}};
static const lean_object* l_Lean_mkFlatCtorOfStructCtorName___closed__1 = (const lean_object*)&l_Lean_mkFlatCtorOfStructCtorName___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_mkFlatCtorOfStructCtorName(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Structure_0__Lean_getStructureFieldsFlattenedAux_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_getStructureFieldsFlattenedAux(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_getStructureFieldsFlattenedAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Structure_0__Lean_getStructureFieldsFlattenedAux_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getStructureFieldsFlattened(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_getStructureFieldsFlattened___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_isStructure(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isStructure___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getProjFnForField_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getProjFnForField_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getProjFnInfoForField_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getProjFnInfoForField_x3f___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_mkDefaultFnOfProjFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_default"};
static const lean_object* l_Lean_mkDefaultFnOfProjFn___closed__0 = (const lean_object*)&l_Lean_mkDefaultFnOfProjFn___closed__0_value;
static const lean_ctor_object l_Lean_mkDefaultFnOfProjFn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkDefaultFnOfProjFn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(150, 118, 55, 225, 252, 34, 96, 112)}};
static const lean_object* l_Lean_mkDefaultFnOfProjFn___closed__1 = (const lean_object*)&l_Lean_mkDefaultFnOfProjFn___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_mkDefaultFnOfProjFn(lean_object*);
static const lean_string_object l_Lean_mkInheritedDefaultFnOfProjFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "_inherited_default"};
static const lean_object* l_Lean_mkInheritedDefaultFnOfProjFn___closed__0 = (const lean_object*)&l_Lean_mkInheritedDefaultFnOfProjFn___closed__0_value;
static const lean_ctor_object l_Lean_mkInheritedDefaultFnOfProjFn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkInheritedDefaultFnOfProjFn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(85, 137, 199, 23, 68, 254, 123, 5)}};
static const lean_object* l_Lean_mkInheritedDefaultFnOfProjFn___closed__1 = (const lean_object*)&l_Lean_mkInheritedDefaultFnOfProjFn___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_mkInheritedDefaultFnOfProjFn(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_getFnForFieldUsing_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_getFnForFieldUsing_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_getDefaultFnForField_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_mkDefaultFnOfProjFn, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_getDefaultFnForField_x3f___closed__0 = (const lean_object*)&l_Lean_getDefaultFnForField_x3f___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_getDefaultFnForField_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getDefaultFnForField_x3f___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_getEffectiveDefaultFnForField_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_mkInheritedDefaultFnOfProjFn, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_getEffectiveDefaultFnForField_x3f___closed__0 = (const lean_object*)&l_Lean_getEffectiveDefaultFnForField_x3f___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_getEffectiveDefaultFnForField_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getEffectiveDefaultFnForField_x3f___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_mkAutoParamFnOfProjFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "_autoParam"};
static const lean_object* l_Lean_mkAutoParamFnOfProjFn___closed__0 = (const lean_object*)&l_Lean_mkAutoParamFnOfProjFn___closed__0_value;
static const lean_ctor_object l_Lean_mkAutoParamFnOfProjFn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkAutoParamFnOfProjFn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(126, 175, 123, 123, 31, 136, 163, 222)}};
static const lean_object* l_Lean_mkAutoParamFnOfProjFn___closed__1 = (const lean_object*)&l_Lean_mkAutoParamFnOfProjFn___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_mkAutoParamFnOfProjFn(lean_object*);
static const lean_closure_object l_Lean_getAutoParamFnForField_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_mkAutoParamFnOfProjFn, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_getAutoParamFnForField_x3f___closed__0 = (const lean_object*)&l_Lean_getAutoParamFnForField_x3f___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_getAutoParamFnForField_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getAutoParamFnForField_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00__private_Lean_Structure_0__Lean_getPathToBaseStructure_x3f_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_getPathToBaseStructure_x3f_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00__private_Lean_Structure_0__Lean_getPathToBaseStructure_x3f_go_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00__private_Lean_Structure_0__Lean_getPathToBaseStructure_x3f_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00__private_Lean_Structure_0__Lean_getPathToBaseStructure_x3f_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_getPathToBaseStructure_x3f_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getPathToBaseStructure_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getPathToBaseStructure_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_hasEta(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_hasEta___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_isNonRecStructure(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isNonRecStructure___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_getNonRecStructureCtor_x3f_spec__0(lean_object*);
static const lean_string_object l_Lean_getNonRecStructureCtor_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Lean.getNonRecStructureCtor\?"};
static const lean_object* l_Lean_getNonRecStructureCtor_x3f___closed__0 = (const lean_object*)&l_Lean_getNonRecStructureCtor_x3f___closed__0_value;
static lean_once_cell_t l_Lean_getNonRecStructureCtor_x3f___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getNonRecStructureCtor_x3f___closed__1;
LEAN_EXPORT lean_object* l_Lean_getNonRecStructureCtor_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getNonRecStructureCtor_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getNonRecStructureNumFields(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getNonRecStructureNumFields___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_instInhabitedStructureResolutionState_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedStructureResolutionState_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_instInhabitedStructureResolutionState_default;
LEAN_EXPORT lean_object* l_Lean_instInhabitedStructureResolutionState;
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__0_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__0_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Structure_0__Lean_initFn___closed__0_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Structure_0__Lean_initFn___closed__0_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Structure_0__Lean_initFn___closed__1_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "structureResolutionExt"};
static const lean_object* l___private_Lean_Structure_0__Lean_initFn___closed__1_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Structure_0__Lean_initFn___closed__1_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Structure_0__Lean_initFn___closed__2_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Structure_0__Lean_initFn___closed__3_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Structure_0__Lean_initFn___closed__2_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Structure_0__Lean_initFn___closed__2_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Structure_0__Lean_initFn___closed__1_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(237, 224, 121, 249, 250, 207, 252, 156)}};
static const lean_object* l___private_Lean_Structure_0__Lean_initFn___closed__2_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Structure_0__Lean_initFn___closed__2_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_structureResolutionExt;
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_getStructureResolutionOrder_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_getStructureResolutionOrder_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_setStructureResolutionOrder___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_setStructureResolutionOrder___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_setStructureResolutionOrder___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_setStructureResolutionOrder(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_instInhabitedStructureResolutionOrderConflict_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_instInhabitedStructureResolutionOrderConflict_default___closed__0 = (const lean_object*)&l_Lean_instInhabitedStructureResolutionOrderConflict_default___closed__0_value;
static const lean_ctor_object l_Lean_instInhabitedStructureResolutionOrderConflict_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instInhabitedStructureResolutionOrderConflict_default___closed__0_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_instInhabitedStructureResolutionOrderConflict_default___closed__1 = (const lean_object*)&l_Lean_instInhabitedStructureResolutionOrderConflict_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedStructureResolutionOrderConflict_default = (const lean_object*)&l_Lean_instInhabitedStructureResolutionOrderConflict_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedStructureResolutionOrderConflict = (const lean_object*)&l_Lean_instInhabitedStructureResolutionOrderConflict_default___closed__1_value;
static const lean_array_object l_Lean_instInhabitedStructureResolutionOrderResult_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_instInhabitedStructureResolutionOrderResult_default___closed__0 = (const lean_object*)&l_Lean_instInhabitedStructureResolutionOrderResult_default___closed__0_value;
static const lean_array_object l_Lean_instInhabitedStructureResolutionOrderResult_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_instInhabitedStructureResolutionOrderResult_default___closed__1 = (const lean_object*)&l_Lean_instInhabitedStructureResolutionOrderResult_default___closed__1_value;
static const lean_ctor_object l_Lean_instInhabitedStructureResolutionOrderResult_default___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_instInhabitedStructureResolutionOrderResult_default___closed__0_value),((lean_object*)&l_Lean_instInhabitedStructureResolutionOrderResult_default___closed__1_value)}};
static const lean_object* l_Lean_instInhabitedStructureResolutionOrderResult_default___closed__2 = (const lean_object*)&l_Lean_instInhabitedStructureResolutionOrderResult_default___closed__2_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedStructureResolutionOrderResult_default = (const lean_object*)&l_Lean_instInhabitedStructureResolutionOrderResult_default___closed__2_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedStructureResolutionOrderResult = (const lean_object*)&l_Lean_instInhabitedStructureResolutionOrderResult_default___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__5(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__0 = (const lean_object*)&l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__0_value;
static const lean_closure_object l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__1 = (const lean_object*)&l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__1_value;
static const lean_closure_object l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__2 = (const lean_object*)&l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__2_value;
static const lean_closure_object l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__3 = (const lean_object*)&l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__3_value;
static const lean_closure_object l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__4 = (const lean_object*)&l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__4_value;
static const lean_closure_object l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__5 = (const lean_object*)&l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__5_value;
static const lean_closure_object l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__6 = (const lean_object*)&l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__6_value;
static const lean_ctor_object l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__0_value),((lean_object*)&l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__1_value)}};
static const lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__7 = (const lean_object*)&l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__7_value;
static const lean_ctor_object l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__7_value),((lean_object*)&l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__2_value),((lean_object*)&l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__3_value),((lean_object*)&l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__4_value),((lean_object*)&l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__5_value)}};
static const lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__8 = (const lean_object*)&l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__8_value;
static const lean_ctor_object l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__8_value),((lean_object*)&l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__6_value)}};
static const lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__9 = (const lean_object*)&l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__9_value;
LEAN_EXPORT uint8_t l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__6(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__7(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___closed__0;
static const lean_ctor_object l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___closed__1 = (const lean_object*)&l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_computeStructureResolutionOrder___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_computeStructureResolutionOrder___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_computeStructureResolutionOrder___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_computeStructureResolutionOrder___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__8(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__11(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_mergeStructureResolutionOrders___redArg___lam__10(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__10___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_mergeStructureResolutionOrders___redArg___lam__12___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_lt___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__12___closed__0 = (const lean_object*)&l_Lean_mergeStructureResolutionOrders___redArg___lam__12___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__13(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_mergeStructureResolutionOrders___redArg___lam__14___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__14___closed__0 = (const lean_object*)&l_Lean_mergeStructureResolutionOrders___redArg___lam__14___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__14(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_mergeStructureResolutionOrders___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__3(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_computeStructureResolutionOrder___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_computeStructureResolutionOrder___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_computeStructureResolutionOrder___redArg___closed__0 = (const lean_object*)&l_Lean_computeStructureResolutionOrder___redArg___closed__0_value;
static const lean_closure_object l_Lean_mergeStructureResolutionOrders___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_mergeStructureResolutionOrders___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_mergeStructureResolutionOrders___redArg___closed__0 = (const lean_object*)&l_Lean_mergeStructureResolutionOrders___redArg___closed__0_value;
static const lean_closure_object l_Lean_mergeStructureResolutionOrders___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_mergeStructureResolutionOrders___redArg___lam__1, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_mergeStructureResolutionOrders___redArg___closed__0_value)} };
static const lean_object* l_Lean_mergeStructureResolutionOrders___redArg___closed__1 = (const lean_object*)&l_Lean_mergeStructureResolutionOrders___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_computeStructureResolutionOrder___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_computeStructureResolutionOrder___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_computeStructureResolutionOrder___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_computeStructureResolutionOrder___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_computeStructureResolutionOrder(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_computeStructureResolutionOrder___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getStructureResolutionOrder___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_getStructureResolutionOrder___redArg___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_getStructureResolutionOrder___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_getStructureResolutionOrder___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_getStructureResolutionOrder___redArg___closed__0 = (const lean_object*)&l_Lean_getStructureResolutionOrder___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_getStructureResolutionOrder___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getStructureResolutionOrder(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getAllParentStructures___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getAllParentStructures___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getAllParentStructures(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_instReprStructureFieldInfo_repr_spec__0(lean_object* v_x_13_, lean_object* v_x_14_){
_start:
{
if (!lean_is_scalar(v_x_13_))
{
lean_object* v_val_16_; lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___x_20_; lean_object* v___x_21_; 
v_val_16_ = lean_ctor_get(v_x_13_, 0);
lean_inc(v_val_16_);
lean_dec_ref_known(v_x_13_, 1);
v___x_17_ = ((lean_object*)(l_Option_repr___at___00Lean_instReprStructureFieldInfo_repr_spec__0___closed__3));
v___x_18_ = lean_unsigned_to_nat(1024u);
v___x_19_ = l_Lean_Name_reprPrec(v_val_16_, v___x_18_);
v___x_20_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_20_, 0, v___x_17_);
lean_ctor_set(v___x_20_, 1, v___x_19_);
v___x_21_ = l_Repr_addAppParen(v___x_20_, v_x_14_);
return v___x_21_;
}
else
{
lean_object* v___x_15_; 
v___x_15_ = ((lean_object*)(l_Option_repr___at___00Lean_instReprStructureFieldInfo_repr_spec__0___closed__1));
return v___x_15_;
}
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_instReprStructureFieldInfo_repr_spec__0___boxed(lean_object* v_x_22_, lean_object* v_x_23_){
_start:
{
lean_object* v_res_24_; 
v_res_24_ = l_Option_repr___at___00Lean_instReprStructureFieldInfo_repr_spec__0(v_x_22_, v_x_23_);
lean_dec(v_x_23_);
return v_res_24_;
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_instReprStructureFieldInfo_repr_spec__1(lean_object* v_x_25_, lean_object* v_x_26_){
_start:
{
if (!lean_is_scalar(v_x_25_))
{
lean_object* v_val_28_; lean_object* v___x_29_; lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; 
v_val_28_ = lean_ctor_get(v_x_25_, 0);
lean_inc(v_val_28_);
lean_dec_ref_known(v_x_25_, 1);
v___x_29_ = ((lean_object*)(l_Option_repr___at___00Lean_instReprStructureFieldInfo_repr_spec__0___closed__3));
v___x_30_ = lean_unsigned_to_nat(1024u);
v___x_31_ = l_Lean_instReprExpr_repr(v_val_28_, v___x_30_);
v___x_32_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_32_, 0, v___x_29_);
lean_ctor_set(v___x_32_, 1, v___x_31_);
v___x_33_ = l_Repr_addAppParen(v___x_32_, v_x_26_);
return v___x_33_;
}
else
{
lean_object* v___x_27_; 
v___x_27_ = ((lean_object*)(l_Option_repr___at___00Lean_instReprStructureFieldInfo_repr_spec__0___closed__1));
return v___x_27_;
}
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_instReprStructureFieldInfo_repr_spec__1___boxed(lean_object* v_x_34_, lean_object* v_x_35_){
_start:
{
lean_object* v_res_36_; 
v_res_36_ = l_Option_repr___at___00Lean_instReprStructureFieldInfo_repr_spec__1(v_x_34_, v_x_35_);
lean_dec(v_x_35_);
return v_res_36_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_instReprStructureFieldInfo_repr_spec__2(lean_object* v_a_37_){
_start:
{
lean_object* v___x_38_; 
v___x_38_ = lean_nat_to_int(v_a_37_);
return v___x_38_;
}
}
static lean_object* _init_l_Lean_instReprStructureFieldInfo_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_52_; lean_object* v___x_53_; 
v___x_52_ = lean_unsigned_to_nat(13u);
v___x_53_ = lean_nat_to_int(v___x_52_);
return v___x_53_;
}
}
static lean_object* _init_l_Lean_instReprStructureFieldInfo_repr___redArg___closed__12(void){
_start:
{
lean_object* v___x_60_; lean_object* v___x_61_; 
v___x_60_ = lean_unsigned_to_nat(10u);
v___x_61_ = lean_nat_to_int(v___x_60_);
return v___x_61_;
}
}
static lean_object* _init_l_Lean_instReprStructureFieldInfo_repr___redArg___closed__15(void){
_start:
{
lean_object* v___x_65_; lean_object* v___x_66_; 
v___x_65_ = lean_unsigned_to_nat(14u);
v___x_66_ = lean_nat_to_int(v___x_65_);
return v___x_66_;
}
}
static lean_object* _init_l_Lean_instReprStructureFieldInfo_repr___redArg___closed__21(void){
_start:
{
lean_object* v___x_74_; lean_object* v___x_75_; 
v___x_74_ = ((lean_object*)(l_Lean_instReprStructureFieldInfo_repr___redArg___closed__0));
v___x_75_ = lean_string_length(v___x_74_);
return v___x_75_;
}
}
static lean_object* _init_l_Lean_instReprStructureFieldInfo_repr___redArg___closed__22(void){
_start:
{
lean_object* v___x_76_; lean_object* v___x_77_; 
v___x_76_ = lean_obj_once(&l_Lean_instReprStructureFieldInfo_repr___redArg___closed__21, &l_Lean_instReprStructureFieldInfo_repr___redArg___closed__21_once, _init_l_Lean_instReprStructureFieldInfo_repr___redArg___closed__21);
v___x_77_ = lean_nat_to_int(v___x_76_);
return v___x_77_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprStructureFieldInfo_repr___redArg(lean_object* v_x_82_){
_start:
{
lean_object* v_fieldName_83_; lean_object* v_projFn_84_; lean_object* v_subobject_x3f_85_; uint8_t v_binderInfo_86_; lean_object* v_autoParam_x3f_87_; lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; uint8_t v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; lean_object* v___x_131_; lean_object* v___x_132_; lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v___x_142_; lean_object* v___x_143_; 
v_fieldName_83_ = lean_ctor_get(v_x_82_, 0);
lean_inc(v_fieldName_83_);
v_projFn_84_ = lean_ctor_get(v_x_82_, 1);
lean_inc(v_projFn_84_);
v_subobject_x3f_85_ = lean_ctor_get(v_x_82_, 2);
lean_inc(v_subobject_x3f_85_);
v_binderInfo_86_ = lean_ctor_get_uint8(v_x_82_, sizeof(void*)*4);
v_autoParam_x3f_87_ = lean_ctor_get(v_x_82_, 3);
lean_inc(v_autoParam_x3f_87_);
lean_dec_ref(v_x_82_);
v___x_88_ = ((lean_object*)(l_Lean_instReprStructureFieldInfo_repr___redArg___closed__5));
v___x_89_ = ((lean_object*)(l_Lean_instReprStructureFieldInfo_repr___redArg___closed__6));
v___x_90_ = lean_obj_once(&l_Lean_instReprStructureFieldInfo_repr___redArg___closed__7, &l_Lean_instReprStructureFieldInfo_repr___redArg___closed__7_once, _init_l_Lean_instReprStructureFieldInfo_repr___redArg___closed__7);
v___x_91_ = lean_unsigned_to_nat(0u);
v___x_92_ = l_Lean_Name_reprPrec(v_fieldName_83_, v___x_91_);
v___x_93_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_93_, 0, v___x_90_);
lean_ctor_set(v___x_93_, 1, v___x_92_);
v___x_94_ = 0;
v___x_95_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_95_, 0, v___x_93_);
lean_ctor_set_uint8(v___x_95_, sizeof(void*)*1, v___x_94_);
v___x_96_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_96_, 0, v___x_89_);
lean_ctor_set(v___x_96_, 1, v___x_95_);
v___x_97_ = ((lean_object*)(l_Lean_instReprStructureFieldInfo_repr___redArg___closed__9));
v___x_98_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_98_, 0, v___x_96_);
lean_ctor_set(v___x_98_, 1, v___x_97_);
v___x_99_ = lean_box(1);
v___x_100_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_100_, 0, v___x_98_);
lean_ctor_set(v___x_100_, 1, v___x_99_);
v___x_101_ = ((lean_object*)(l_Lean_instReprStructureFieldInfo_repr___redArg___closed__11));
v___x_102_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_102_, 0, v___x_100_);
lean_ctor_set(v___x_102_, 1, v___x_101_);
v___x_103_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_103_, 0, v___x_102_);
lean_ctor_set(v___x_103_, 1, v___x_88_);
v___x_104_ = lean_obj_once(&l_Lean_instReprStructureFieldInfo_repr___redArg___closed__12, &l_Lean_instReprStructureFieldInfo_repr___redArg___closed__12_once, _init_l_Lean_instReprStructureFieldInfo_repr___redArg___closed__12);
v___x_105_ = l_Lean_Name_reprPrec(v_projFn_84_, v___x_91_);
v___x_106_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_106_, 0, v___x_104_);
lean_ctor_set(v___x_106_, 1, v___x_105_);
v___x_107_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_107_, 0, v___x_106_);
lean_ctor_set_uint8(v___x_107_, sizeof(void*)*1, v___x_94_);
v___x_108_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_108_, 0, v___x_103_);
lean_ctor_set(v___x_108_, 1, v___x_107_);
v___x_109_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_109_, 0, v___x_108_);
lean_ctor_set(v___x_109_, 1, v___x_97_);
v___x_110_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_110_, 0, v___x_109_);
lean_ctor_set(v___x_110_, 1, v___x_99_);
v___x_111_ = ((lean_object*)(l_Lean_instReprStructureFieldInfo_repr___redArg___closed__14));
v___x_112_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_112_, 0, v___x_110_);
lean_ctor_set(v___x_112_, 1, v___x_111_);
v___x_113_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_113_, 0, v___x_112_);
lean_ctor_set(v___x_113_, 1, v___x_88_);
v___x_114_ = lean_obj_once(&l_Lean_instReprStructureFieldInfo_repr___redArg___closed__15, &l_Lean_instReprStructureFieldInfo_repr___redArg___closed__15_once, _init_l_Lean_instReprStructureFieldInfo_repr___redArg___closed__15);
v___x_115_ = l_Option_repr___at___00Lean_instReprStructureFieldInfo_repr_spec__0(v_subobject_x3f_85_, v___x_91_);
v___x_116_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_116_, 0, v___x_114_);
lean_ctor_set(v___x_116_, 1, v___x_115_);
v___x_117_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_117_, 0, v___x_116_);
lean_ctor_set_uint8(v___x_117_, sizeof(void*)*1, v___x_94_);
v___x_118_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_118_, 0, v___x_113_);
lean_ctor_set(v___x_118_, 1, v___x_117_);
v___x_119_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_119_, 0, v___x_118_);
lean_ctor_set(v___x_119_, 1, v___x_97_);
v___x_120_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_120_, 0, v___x_119_);
lean_ctor_set(v___x_120_, 1, v___x_99_);
v___x_121_ = ((lean_object*)(l_Lean_instReprStructureFieldInfo_repr___redArg___closed__17));
v___x_122_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_122_, 0, v___x_120_);
lean_ctor_set(v___x_122_, 1, v___x_121_);
v___x_123_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_123_, 0, v___x_122_);
lean_ctor_set(v___x_123_, 1, v___x_88_);
v___x_124_ = l_Lean_instReprBinderInfo_repr(v_binderInfo_86_, v___x_91_);
v___x_125_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_125_, 0, v___x_114_);
lean_ctor_set(v___x_125_, 1, v___x_124_);
v___x_126_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_126_, 0, v___x_125_);
lean_ctor_set_uint8(v___x_126_, sizeof(void*)*1, v___x_94_);
v___x_127_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_127_, 0, v___x_123_);
lean_ctor_set(v___x_127_, 1, v___x_126_);
v___x_128_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_128_, 0, v___x_127_);
lean_ctor_set(v___x_128_, 1, v___x_97_);
v___x_129_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_129_, 0, v___x_128_);
lean_ctor_set(v___x_129_, 1, v___x_99_);
v___x_130_ = ((lean_object*)(l_Lean_instReprStructureFieldInfo_repr___redArg___closed__19));
v___x_131_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_131_, 0, v___x_129_);
lean_ctor_set(v___x_131_, 1, v___x_130_);
v___x_132_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_132_, 0, v___x_131_);
lean_ctor_set(v___x_132_, 1, v___x_88_);
v___x_133_ = l_Option_repr___at___00Lean_instReprStructureFieldInfo_repr_spec__1(v_autoParam_x3f_87_, v___x_91_);
v___x_134_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_134_, 0, v___x_114_);
lean_ctor_set(v___x_134_, 1, v___x_133_);
v___x_135_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_135_, 0, v___x_134_);
lean_ctor_set_uint8(v___x_135_, sizeof(void*)*1, v___x_94_);
v___x_136_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_136_, 0, v___x_132_);
lean_ctor_set(v___x_136_, 1, v___x_135_);
v___x_137_ = lean_obj_once(&l_Lean_instReprStructureFieldInfo_repr___redArg___closed__22, &l_Lean_instReprStructureFieldInfo_repr___redArg___closed__22_once, _init_l_Lean_instReprStructureFieldInfo_repr___redArg___closed__22);
v___x_138_ = ((lean_object*)(l_Lean_instReprStructureFieldInfo_repr___redArg___closed__23));
v___x_139_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_139_, 0, v___x_138_);
lean_ctor_set(v___x_139_, 1, v___x_136_);
v___x_140_ = ((lean_object*)(l_Lean_instReprStructureFieldInfo_repr___redArg___closed__24));
v___x_141_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_141_, 0, v___x_139_);
lean_ctor_set(v___x_141_, 1, v___x_140_);
v___x_142_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_142_, 0, v___x_137_);
lean_ctor_set(v___x_142_, 1, v___x_141_);
v___x_143_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_143_, 0, v___x_142_);
lean_ctor_set_uint8(v___x_143_, sizeof(void*)*1, v___x_94_);
return v___x_143_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprStructureFieldInfo_repr(lean_object* v_x_144_, lean_object* v_prec_145_){
_start:
{
lean_object* v___x_146_; 
v___x_146_ = l_Lean_instReprStructureFieldInfo_repr___redArg(v_x_144_);
return v___x_146_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprStructureFieldInfo_repr___boxed(lean_object* v_x_147_, lean_object* v_prec_148_){
_start:
{
lean_object* v_res_149_; 
v_res_149_ = l_Lean_instReprStructureFieldInfo_repr(v_x_147_, v_prec_148_);
lean_dec(v_prec_148_);
return v_res_149_;
}
}
LEAN_EXPORT uint8_t l_Lean_StructureFieldInfo_lt(lean_object* v_i_u2081_152_, lean_object* v_i_u2082_153_){
_start:
{
lean_object* v_fieldName_154_; lean_object* v_fieldName_155_; uint8_t v___x_156_; 
v_fieldName_154_ = lean_ctor_get(v_i_u2081_152_, 0);
v_fieldName_155_ = lean_ctor_get(v_i_u2082_153_, 0);
v___x_156_ = l_Lean_Name_quickLt(v_fieldName_154_, v_fieldName_155_);
return v___x_156_;
}
}
LEAN_EXPORT lean_object* l_Lean_StructureFieldInfo_lt___boxed(lean_object* v_i_u2081_157_, lean_object* v_i_u2082_158_){
_start:
{
uint8_t v_res_159_; lean_object* v_r_160_; 
v_res_159_ = l_Lean_StructureFieldInfo_lt(v_i_u2081_157_, v_i_u2082_158_);
lean_dec_ref(v_i_u2082_158_);
lean_dec_ref(v_i_u2081_157_);
v_r_160_ = lean_box(v_res_159_);
return v_r_160_;
}
}
LEAN_EXPORT uint8_t l_Lean_StructureInfo_lt(lean_object* v_i_u2081_173_, lean_object* v_i_u2082_174_){
_start:
{
lean_object* v_structName_175_; lean_object* v_structName_176_; uint8_t v___x_177_; 
v_structName_175_ = lean_ctor_get(v_i_u2081_173_, 0);
v_structName_176_ = lean_ctor_get(v_i_u2082_174_, 0);
v___x_177_ = l_Lean_Name_quickLt(v_structName_175_, v_structName_176_);
return v___x_177_;
}
}
LEAN_EXPORT lean_object* l_Lean_StructureInfo_lt___boxed(lean_object* v_i_u2081_178_, lean_object* v_i_u2082_179_){
_start:
{
uint8_t v_res_180_; lean_object* v_r_181_; 
v_res_180_ = l_Lean_StructureInfo_lt(v_i_u2081_178_, v_i_u2082_179_);
lean_dec_ref(v_i_u2082_179_);
lean_dec_ref(v_i_u2081_178_);
v_r_181_ = lean_box(v_res_180_);
return v_r_181_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_StructureInfo_getProjFn_x3f_spec__0___redArg(lean_object* v_as_182_, lean_object* v_k_183_, lean_object* v_x_184_, lean_object* v_x_185_){
_start:
{
lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v_m_188_; lean_object* v_a_189_; uint8_t v___x_190_; 
v___x_186_ = lean_nat_add(v_x_184_, v_x_185_);
v___x_187_ = lean_unsigned_to_nat(1u);
v_m_188_ = lean_nat_shiftr(v___x_186_, v___x_187_);
lean_dec(v___x_186_);
v_a_189_ = lean_array_fget_borrowed(v_as_182_, v_m_188_);
v___x_190_ = l_Lean_StructureFieldInfo_lt(v_a_189_, v_k_183_);
if (v___x_190_ == 0)
{
uint8_t v___x_191_; 
lean_dec(v_x_185_);
v___x_191_ = l_Lean_StructureFieldInfo_lt(v_k_183_, v_a_189_);
if (v___x_191_ == 0)
{
lean_object* v___x_192_; 
lean_dec(v_m_188_);
lean_dec(v_x_184_);
lean_inc(v_a_189_);
v___x_192_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_192_, 0, v_a_189_);
return v___x_192_;
}
else
{
lean_object* v___x_193_; uint8_t v___x_194_; 
v___x_193_ = lean_unsigned_to_nat(0u);
v___x_194_ = lean_nat_dec_eq(v_m_188_, v___x_193_);
if (v___x_194_ == 0)
{
lean_object* v___x_195_; uint8_t v___x_196_; 
v___x_195_ = lean_nat_sub(v_m_188_, v___x_187_);
lean_dec(v_m_188_);
v___x_196_ = lean_nat_dec_lt(v___x_195_, v_x_184_);
if (v___x_196_ == 0)
{
v_x_185_ = v___x_195_;
goto _start;
}
else
{
lean_object* v___x_198_; 
lean_dec(v___x_195_);
lean_dec(v_x_184_);
v___x_198_ = lean_box(0);
return v___x_198_;
}
}
else
{
lean_object* v___x_199_; 
lean_dec(v_m_188_);
lean_dec(v_x_184_);
v___x_199_ = lean_box(0);
return v___x_199_;
}
}
}
else
{
uint8_t v___x_200_; 
lean_dec(v_x_184_);
v___x_200_ = lean_nat_dec_lt(v_m_188_, v_x_185_);
if (v___x_200_ == 0)
{
lean_object* v___x_201_; 
lean_dec(v_m_188_);
lean_dec(v_x_185_);
v___x_201_ = lean_box(0);
return v___x_201_;
}
else
{
lean_object* v___x_202_; 
v___x_202_ = lean_nat_add(v_m_188_, v___x_187_);
lean_dec(v_m_188_);
v_x_184_ = v___x_202_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_StructureInfo_getProjFn_x3f_spec__0___redArg___boxed(lean_object* v_as_204_, lean_object* v_k_205_, lean_object* v_x_206_, lean_object* v_x_207_){
_start:
{
lean_object* v_res_208_; 
v_res_208_ = l_Array_binSearchAux___at___00Lean_StructureInfo_getProjFn_x3f_spec__0___redArg(v_as_204_, v_k_205_, v_x_206_, v_x_207_);
lean_dec_ref(v_k_205_);
lean_dec_ref(v_as_204_);
return v_res_208_;
}
}
LEAN_EXPORT lean_object* l_Lean_StructureInfo_getProjFn_x3f(lean_object* v_info_209_, lean_object* v_i_210_){
_start:
{
lean_object* v_fieldNames_211_; lean_object* v_fieldInfo_212_; lean_object* v___x_213_; uint8_t v___x_214_; 
v_fieldNames_211_ = lean_ctor_get(v_info_209_, 1);
v_fieldInfo_212_ = lean_ctor_get(v_info_209_, 2);
v___x_213_ = lean_array_get_size(v_fieldNames_211_);
v___x_214_ = lean_nat_dec_lt(v_i_210_, v___x_213_);
if (v___x_214_ == 0)
{
lean_object* v___x_215_; 
v___x_215_ = lean_box(0);
return v___x_215_;
}
else
{
lean_object* v___x_216_; lean_object* v___x_217_; uint8_t v___x_218_; 
v___x_216_ = lean_unsigned_to_nat(0u);
v___x_217_ = lean_array_get_size(v_fieldInfo_212_);
v___x_218_ = lean_nat_dec_lt(v___x_216_, v___x_217_);
if (v___x_218_ == 0)
{
lean_object* v___x_219_; 
v___x_219_ = lean_box(0);
return v___x_219_;
}
else
{
lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; uint8_t v___x_223_; 
v___x_220_ = lean_box(0);
v___x_221_ = lean_unsigned_to_nat(1u);
v___x_222_ = lean_nat_sub(v___x_217_, v___x_221_);
v___x_223_ = lean_nat_dec_le(v___x_216_, v___x_222_);
if (v___x_223_ == 0)
{
lean_dec(v___x_222_);
return v___x_220_;
}
else
{
lean_object* v_fieldName_224_; lean_object* v___x_225_; uint8_t v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; 
v_fieldName_224_ = lean_array_fget_borrowed(v_fieldNames_211_, v_i_210_);
v___x_225_ = lean_box(0);
v___x_226_ = 0;
lean_inc(v_fieldName_224_);
v___x_227_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_227_, 0, v_fieldName_224_);
lean_ctor_set(v___x_227_, 1, v___x_225_);
lean_ctor_set(v___x_227_, 2, v___x_220_);
lean_ctor_set(v___x_227_, 3, v___x_220_);
lean_ctor_set_uint8(v___x_227_, sizeof(void*)*4, v___x_226_);
v___x_228_ = l_Array_binSearchAux___at___00Lean_StructureInfo_getProjFn_x3f_spec__0___redArg(v_fieldInfo_212_, v___x_227_, v___x_216_, v___x_222_);
lean_dec_ref_known(v___x_227_, 4);
if (!lean_is_scalar(v___x_228_))
{
lean_object* v_val_229_; lean_object* v___x_231_; uint8_t v_isShared_232_; uint8_t v_isSharedCheck_237_; 
v_val_229_ = lean_ctor_get(v___x_228_, 0);
v_isSharedCheck_237_ = !lean_is_exclusive(v___x_228_);
if (v_isSharedCheck_237_ == 0)
{
v___x_231_ = v___x_228_;
v_isShared_232_ = v_isSharedCheck_237_;
goto v_resetjp_230_;
}
else
{
lean_inc(v_val_229_);
lean_dec(v___x_228_);
v___x_231_ = lean_box(0);
v_isShared_232_ = v_isSharedCheck_237_;
goto v_resetjp_230_;
}
v_resetjp_230_:
{
lean_object* v_projFn_233_; lean_object* v___x_235_; 
v_projFn_233_ = lean_ctor_get(v_val_229_, 1);
lean_inc(v_projFn_233_);
lean_dec(v_val_229_);
if (v_isShared_232_ == 0)
{
lean_ctor_set(v___x_231_, 0, v_projFn_233_);
v___x_235_ = v___x_231_;
goto v_reusejp_234_;
}
else
{
lean_object* v_reuseFailAlloc_236_; 
v_reuseFailAlloc_236_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_236_, 0, v_projFn_233_);
v___x_235_ = v_reuseFailAlloc_236_;
goto v_reusejp_234_;
}
v_reusejp_234_:
{
return v___x_235_;
}
}
}
else
{
return v___x_220_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_StructureInfo_getProjFn_x3f___boxed(lean_object* v_info_238_, lean_object* v_i_239_){
_start:
{
lean_object* v_res_240_; 
v_res_240_ = l_Lean_StructureInfo_getProjFn_x3f(v_info_238_, v_i_239_);
lean_dec(v_i_239_);
lean_dec_ref(v_info_238_);
return v_res_240_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_StructureInfo_getProjFn_x3f_spec__0(lean_object* v_as_241_, lean_object* v_k_242_, lean_object* v_x_243_, lean_object* v_x_244_, lean_object* v_x_245_){
_start:
{
lean_object* v___x_246_; 
v___x_246_ = l_Array_binSearchAux___at___00Lean_StructureInfo_getProjFn_x3f_spec__0___redArg(v_as_241_, v_k_242_, v_x_243_, v_x_244_);
return v___x_246_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_StructureInfo_getProjFn_x3f_spec__0___boxed(lean_object* v_as_247_, lean_object* v_k_248_, lean_object* v_x_249_, lean_object* v_x_250_, lean_object* v_x_251_){
_start:
{
lean_object* v_res_252_; 
v_res_252_ = l_Array_binSearchAux___at___00Lean_StructureInfo_getProjFn_x3f_spec__0(v_as_247_, v_k_248_, v_x_249_, v_x_250_, v_x_251_);
lean_dec_ref(v_k_248_);
lean_dec_ref(v_as_247_);
return v_res_252_;
}
}
static lean_object* _init_l_Lean_instInhabitedStructureState_default___closed__0(void){
_start:
{
lean_object* v___x_253_; 
v___x_253_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_253_;
}
}
static lean_object* _init_l_Lean_instInhabitedStructureState_default___closed__1(void){
_start:
{
lean_object* v___x_254_; lean_object* v___x_255_; 
v___x_254_ = lean_obj_once(&l_Lean_instInhabitedStructureState_default___closed__0, &l_Lean_instInhabitedStructureState_default___closed__0_once, _init_l_Lean_instInhabitedStructureState_default___closed__0);
v___x_255_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_255_, 0, v___x_254_);
return v___x_255_;
}
}
static lean_object* _init_l_Lean_instInhabitedStructureState_default(void){
_start:
{
lean_object* v___x_256_; 
v___x_256_ = lean_obj_once(&l_Lean_instInhabitedStructureState_default___closed__1, &l_Lean_instInhabitedStructureState_default___closed__1_once, _init_l_Lean_instInhabitedStructureState_default___closed__1);
return v___x_256_;
}
}
static lean_object* _init_l___private_Lean_Structure_0__Lean_instInhabitedStructureState(void){
_start:
{
lean_object* v___x_257_; 
v___x_257_ = l_Lean_instInhabitedStructureState_default;
return v___x_257_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__0_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(lean_object* v_x_258_){
_start:
{
lean_object* v___x_259_; 
v___x_259_ = lean_box(0);
return v___x_259_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__0_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2____boxed(lean_object* v_x_260_){
_start:
{
lean_object* v_res_261_; 
v_res_261_ = l___private_Lean_Structure_0__Lean_initFn___lam__0_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(v_x_260_);
lean_dec_ref(v_x_260_);
return v_res_261_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__1(size_t v_sz_262_, size_t v_i_263_, lean_object* v_bs_264_){
_start:
{
uint8_t v___x_265_; 
v___x_265_ = lean_usize_dec_lt(v_i_263_, v_sz_262_);
if (v___x_265_ == 0)
{
return v_bs_264_;
}
else
{
lean_object* v_v_266_; lean_object* v_snd_267_; lean_object* v___x_268_; lean_object* v_bs_x27_269_; size_t v___x_270_; size_t v___x_271_; lean_object* v___x_272_; 
v_v_266_ = lean_array_uget_borrowed(v_bs_264_, v_i_263_);
v_snd_267_ = lean_ctor_get(v_v_266_, 1);
lean_inc(v_snd_267_);
v___x_268_ = lean_unsigned_to_nat(0u);
v_bs_x27_269_ = lean_array_uset(v_bs_264_, v_i_263_, v___x_268_);
v___x_270_ = ((size_t)1ULL);
v___x_271_ = lean_usize_add(v_i_263_, v___x_270_);
v___x_272_ = lean_array_uset(v_bs_x27_269_, v_i_263_, v_snd_267_);
v_i_263_ = v___x_271_;
v_bs_264_ = v___x_272_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__1___boxed(lean_object* v_sz_274_, lean_object* v_i_275_, lean_object* v_bs_276_){
_start:
{
size_t v_sz_boxed_277_; size_t v_i_boxed_278_; lean_object* v_res_279_; 
v_sz_boxed_277_ = lean_unbox_usize(v_sz_274_);
lean_dec(v_sz_274_);
v_i_boxed_278_ = lean_unbox_usize(v_i_275_);
lean_dec(v_i_275_);
v_res_279_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__1(v_sz_boxed_277_, v_i_boxed_278_, v_bs_276_);
return v_res_279_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0___redArg___lam__0(lean_object* v_f_280_, lean_object* v_x1_281_, lean_object* v_x2_282_, lean_object* v_x3_283_){
_start:
{
lean_object* v___x_284_; 
v___x_284_ = lean_apply_3(v_f_280_, v_x1_281_, v_x2_282_, v_x3_283_);
return v___x_284_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__9___redArg(lean_object* v_f_285_, lean_object* v_keys_286_, lean_object* v_vals_287_, lean_object* v_i_288_, lean_object* v_acc_289_){
_start:
{
lean_object* v___x_290_; uint8_t v___x_291_; 
v___x_290_ = lean_array_get_size(v_keys_286_);
v___x_291_ = lean_nat_dec_lt(v_i_288_, v___x_290_);
if (v___x_291_ == 0)
{
lean_dec(v_i_288_);
lean_dec(v_f_285_);
return v_acc_289_;
}
else
{
lean_object* v_k_292_; lean_object* v_v_293_; lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; 
v_k_292_ = lean_array_fget_borrowed(v_keys_286_, v_i_288_);
v_v_293_ = lean_array_fget_borrowed(v_vals_287_, v_i_288_);
lean_inc(v_f_285_);
lean_inc(v_v_293_);
lean_inc(v_k_292_);
v___x_294_ = lean_apply_3(v_f_285_, v_acc_289_, v_k_292_, v_v_293_);
v___x_295_ = lean_unsigned_to_nat(1u);
v___x_296_ = lean_nat_add(v_i_288_, v___x_295_);
lean_dec(v_i_288_);
v_i_288_ = v___x_296_;
v_acc_289_ = v___x_294_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__9___redArg___boxed(lean_object* v_f_298_, lean_object* v_keys_299_, lean_object* v_vals_300_, lean_object* v_i_301_, lean_object* v_acc_302_){
_start:
{
lean_object* v_res_303_; 
v_res_303_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__9___redArg(v_f_298_, v_keys_299_, v_vals_300_, v_i_301_, v_acc_302_);
lean_dec_ref(v_vals_300_);
lean_dec_ref(v_keys_299_);
return v_res_303_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__8___redArg(lean_object* v_f_304_, lean_object* v_as_305_, size_t v_i_306_, size_t v_stop_307_, lean_object* v_b_308_){
_start:
{
lean_object* v___y_310_; uint8_t v___x_314_; 
v___x_314_ = lean_usize_dec_eq(v_i_306_, v_stop_307_);
if (v___x_314_ == 0)
{
lean_object* v___x_315_; 
v___x_315_ = lean_array_uget_borrowed(v_as_305_, v_i_306_);
switch(lean_obj_tag(v___x_315_))
{
case 0:
{
lean_object* v_key_316_; lean_object* v_val_317_; lean_object* v___x_318_; 
v_key_316_ = lean_ctor_get(v___x_315_, 0);
v_val_317_ = lean_ctor_get(v___x_315_, 1);
lean_inc(v_f_304_);
lean_inc(v_val_317_);
lean_inc(v_key_316_);
v___x_318_ = lean_apply_3(v_f_304_, v_b_308_, v_key_316_, v_val_317_);
v___y_310_ = v___x_318_;
goto v___jp_309_;
}
case 1:
{
lean_object* v_node_319_; lean_object* v___x_320_; 
v_node_319_ = lean_ctor_get(v___x_315_, 0);
lean_inc(v_f_304_);
v___x_320_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5___redArg(v_f_304_, v_node_319_, v_b_308_);
v___y_310_ = v___x_320_;
goto v___jp_309_;
}
default: 
{
v___y_310_ = v_b_308_;
goto v___jp_309_;
}
}
}
else
{
lean_dec(v_f_304_);
return v_b_308_;
}
v___jp_309_:
{
size_t v___x_311_; size_t v___x_312_; 
v___x_311_ = ((size_t)1ULL);
v___x_312_ = lean_usize_add(v_i_306_, v___x_311_);
v_i_306_ = v___x_312_;
v_b_308_ = v___y_310_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5___redArg(lean_object* v_f_321_, lean_object* v_x_322_, lean_object* v_x_323_){
_start:
{
if (lean_ptr_tag(v_x_322_) == 0)
{
lean_object* v_es_324_; lean_object* v___x_325_; lean_object* v___x_326_; uint8_t v___x_327_; 
v_es_324_ = lean_ctor_get(v_x_322_, 0);
v___x_325_ = lean_unsigned_to_nat(0u);
v___x_326_ = lean_array_get_size(v_es_324_);
v___x_327_ = lean_nat_dec_lt(v___x_325_, v___x_326_);
if (v___x_327_ == 0)
{
lean_dec(v_f_321_);
return v_x_323_;
}
else
{
size_t v___x_328_; size_t v___x_329_; lean_object* v___x_330_; 
v___x_328_ = ((size_t)0ULL);
v___x_329_ = lean_usize_of_nat(v___x_326_);
v___x_330_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__8___redArg(v_f_321_, v_es_324_, v___x_328_, v___x_329_, v_x_323_);
return v___x_330_;
}
}
else
{
lean_object* v_ks_331_; lean_object* v_vs_332_; lean_object* v___x_333_; lean_object* v___x_334_; 
v_ks_331_ = lean_ctor_get(v_x_322_, 0);
v_vs_332_ = lean_ctor_get(v_x_322_, 1);
v___x_333_ = lean_unsigned_to_nat(0u);
v___x_334_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__9___redArg(v_f_321_, v_ks_331_, v_vs_332_, v___x_333_, v_x_323_);
return v___x_334_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5___redArg___boxed(lean_object* v_f_335_, lean_object* v_x_336_, lean_object* v_x_337_){
_start:
{
lean_object* v_res_338_; 
v_res_338_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5___redArg(v_f_335_, v_x_336_, v_x_337_);
lean_dec_ref(v_x_336_);
return v_res_338_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__8___redArg___boxed(lean_object* v_f_339_, lean_object* v_as_340_, lean_object* v_i_341_, lean_object* v_stop_342_, lean_object* v_b_343_){
_start:
{
size_t v_i_boxed_344_; size_t v_stop_boxed_345_; lean_object* v_res_346_; 
v_i_boxed_344_ = lean_unbox_usize(v_i_341_);
lean_dec(v_i_341_);
v_stop_boxed_345_ = lean_unbox_usize(v_stop_342_);
lean_dec(v_stop_342_);
v_res_346_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__8___redArg(v_f_339_, v_as_340_, v_i_boxed_344_, v_stop_boxed_345_, v_b_343_);
lean_dec_ref(v_as_340_);
return v_res_346_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0___redArg(lean_object* v_map_347_, lean_object* v_f_348_, lean_object* v_init_349_){
_start:
{
lean_object* v___f_350_; lean_object* v___x_351_; 
v___f_350_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0___redArg___lam__0), 4, 1);
lean_closure_set(v___f_350_, 0, v_f_348_);
v___x_351_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5___redArg(v___f_350_, v_map_347_, v_init_349_);
return v___x_351_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0___redArg___boxed(lean_object* v_map_352_, lean_object* v_f_353_, lean_object* v_init_354_){
_start:
{
lean_object* v_res_355_; 
v_res_355_ = l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0___redArg(v_map_352_, v_f_353_, v_init_354_);
lean_dec_ref(v_map_352_);
return v_res_355_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0___redArg___lam__0(lean_object* v_ps_356_, lean_object* v_k_357_, lean_object* v_v_358_){
_start:
{
lean_object* v___x_359_; lean_object* v___x_360_; 
v___x_359_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_359_, 0, v_k_357_);
lean_ctor_set(v___x_359_, 1, v_v_358_);
v___x_360_ = lean_array_push(v_ps_356_, v___x_359_);
return v___x_360_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0___redArg(lean_object* v_m_364_){
_start:
{
lean_object* v___f_365_; lean_object* v___x_366_; lean_object* v___x_367_; 
v___f_365_ = ((lean_object*)(l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0___redArg___closed__0));
v___x_366_ = ((lean_object*)(l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0___redArg___closed__1));
v___x_367_ = l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0___redArg(v_m_364_, v___f_365_, v___x_366_);
return v___x_367_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object* v_m_368_){
_start:
{
lean_object* v_res_369_; 
v_res_369_ = l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0___redArg(v_m_368_);
lean_dec_ref(v_m_368_);
return v_res_369_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2_spec__3___redArg(lean_object* v_hi_370_, lean_object* v_pivot_371_, lean_object* v_as_372_, lean_object* v_i_373_, lean_object* v_k_374_){
_start:
{
uint8_t v___x_375_; 
v___x_375_ = lean_nat_dec_lt(v_k_374_, v_hi_370_);
if (v___x_375_ == 0)
{
lean_object* v___x_376_; lean_object* v___x_377_; 
lean_dec(v_k_374_);
v___x_376_ = lean_array_fswap(v_as_372_, v_i_373_, v_hi_370_);
v___x_377_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_377_, 0, v_i_373_);
lean_ctor_set(v___x_377_, 1, v___x_376_);
return v___x_377_;
}
else
{
lean_object* v___x_378_; uint8_t v___x_379_; 
v___x_378_ = lean_array_fget_borrowed(v_as_372_, v_k_374_);
v___x_379_ = l_Lean_StructureInfo_lt(v___x_378_, v_pivot_371_);
if (v___x_379_ == 0)
{
lean_object* v___x_380_; lean_object* v___x_381_; 
v___x_380_ = lean_unsigned_to_nat(1u);
v___x_381_ = lean_nat_add(v_k_374_, v___x_380_);
lean_dec(v_k_374_);
v_k_374_ = v___x_381_;
goto _start;
}
else
{
lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___x_386_; 
v___x_383_ = lean_array_fswap(v_as_372_, v_i_373_, v_k_374_);
v___x_384_ = lean_unsigned_to_nat(1u);
v___x_385_ = lean_nat_add(v_i_373_, v___x_384_);
lean_dec(v_i_373_);
v___x_386_ = lean_nat_add(v_k_374_, v___x_384_);
lean_dec(v_k_374_);
v_as_372_ = v___x_383_;
v_i_373_ = v___x_385_;
v_k_374_ = v___x_386_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2_spec__3___redArg___boxed(lean_object* v_hi_388_, lean_object* v_pivot_389_, lean_object* v_as_390_, lean_object* v_i_391_, lean_object* v_k_392_){
_start:
{
lean_object* v_res_393_; 
v_res_393_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2_spec__3___redArg(v_hi_388_, v_pivot_389_, v_as_390_, v_i_391_, v_k_392_);
lean_dec_ref(v_pivot_389_);
lean_dec(v_hi_388_);
return v_res_393_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2___redArg(lean_object* v_n_394_, lean_object* v_as_395_, lean_object* v_lo_396_, lean_object* v_hi_397_){
_start:
{
lean_object* v___y_399_; uint8_t v___x_409_; 
v___x_409_ = lean_nat_dec_lt(v_lo_396_, v_hi_397_);
if (v___x_409_ == 0)
{
lean_dec(v_lo_396_);
return v_as_395_;
}
else
{
lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v_mid_412_; lean_object* v___y_414_; lean_object* v___y_420_; lean_object* v___x_425_; lean_object* v___x_426_; uint8_t v___x_427_; 
v___x_410_ = lean_nat_add(v_lo_396_, v_hi_397_);
v___x_411_ = lean_unsigned_to_nat(1u);
v_mid_412_ = lean_nat_shiftr(v___x_410_, v___x_411_);
lean_dec(v___x_410_);
v___x_425_ = lean_array_fget_borrowed(v_as_395_, v_mid_412_);
v___x_426_ = lean_array_fget_borrowed(v_as_395_, v_lo_396_);
v___x_427_ = l_Lean_StructureInfo_lt(v___x_425_, v___x_426_);
if (v___x_427_ == 0)
{
v___y_420_ = v_as_395_;
goto v___jp_419_;
}
else
{
lean_object* v___x_428_; 
v___x_428_ = lean_array_fswap(v_as_395_, v_lo_396_, v_mid_412_);
v___y_420_ = v___x_428_;
goto v___jp_419_;
}
v___jp_413_:
{
lean_object* v___x_415_; lean_object* v___x_416_; uint8_t v___x_417_; 
v___x_415_ = lean_array_fget_borrowed(v___y_414_, v_mid_412_);
v___x_416_ = lean_array_fget_borrowed(v___y_414_, v_hi_397_);
v___x_417_ = l_Lean_StructureInfo_lt(v___x_415_, v___x_416_);
if (v___x_417_ == 0)
{
lean_dec(v_mid_412_);
v___y_399_ = v___y_414_;
goto v___jp_398_;
}
else
{
lean_object* v___x_418_; 
v___x_418_ = lean_array_fswap(v___y_414_, v_mid_412_, v_hi_397_);
lean_dec(v_mid_412_);
v___y_399_ = v___x_418_;
goto v___jp_398_;
}
}
v___jp_419_:
{
lean_object* v___x_421_; lean_object* v___x_422_; uint8_t v___x_423_; 
v___x_421_ = lean_array_fget_borrowed(v___y_420_, v_hi_397_);
v___x_422_ = lean_array_fget_borrowed(v___y_420_, v_lo_396_);
v___x_423_ = l_Lean_StructureInfo_lt(v___x_421_, v___x_422_);
if (v___x_423_ == 0)
{
v___y_414_ = v___y_420_;
goto v___jp_413_;
}
else
{
lean_object* v___x_424_; 
v___x_424_ = lean_array_fswap(v___y_420_, v_lo_396_, v_hi_397_);
v___y_414_ = v___x_424_;
goto v___jp_413_;
}
}
}
v___jp_398_:
{
lean_object* v_pivot_400_; lean_object* v___x_401_; lean_object* v_fst_402_; lean_object* v_snd_403_; uint8_t v___x_404_; 
v_pivot_400_ = lean_array_fget(v___y_399_, v_hi_397_);
lean_inc_n(v_lo_396_, 2);
v___x_401_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2_spec__3___redArg(v_hi_397_, v_pivot_400_, v___y_399_, v_lo_396_, v_lo_396_);
lean_dec(v_pivot_400_);
v_fst_402_ = lean_ctor_get(v___x_401_, 0);
lean_inc(v_fst_402_);
v_snd_403_ = lean_ctor_get(v___x_401_, 1);
lean_inc(v_snd_403_);
lean_dec_ref(v___x_401_);
v___x_404_ = lean_nat_dec_le(v_hi_397_, v_fst_402_);
if (v___x_404_ == 0)
{
lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; 
v___x_405_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2___redArg(v_n_394_, v_snd_403_, v_lo_396_, v_fst_402_);
v___x_406_ = lean_unsigned_to_nat(1u);
v___x_407_ = lean_nat_add(v_fst_402_, v___x_406_);
lean_dec(v_fst_402_);
v_as_395_ = v___x_405_;
v_lo_396_ = v___x_407_;
goto _start;
}
else
{
lean_dec(v_fst_402_);
lean_dec(v_lo_396_);
return v_snd_403_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2___redArg___boxed(lean_object* v_n_429_, lean_object* v_as_430_, lean_object* v_lo_431_, lean_object* v_hi_432_){
_start:
{
lean_object* v_res_433_; 
v_res_433_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2___redArg(v_n_429_, v_as_430_, v_lo_431_, v_hi_432_);
lean_dec(v_hi_432_);
lean_dec(v_n_429_);
return v_res_433_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__1_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(lean_object* v___x_434_, lean_object* v_x_435_, lean_object* v_s_436_){
_start:
{
lean_object* v_snd_437_; lean_object* v___x_438_; size_t v_sz_439_; size_t v___x_440_; lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___y_444_; lean_object* v___y_445_; uint8_t v___x_448_; 
v_snd_437_ = lean_ctor_get(v_s_436_, 1);
v___x_438_ = l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0___redArg(v_snd_437_);
v_sz_439_ = lean_array_size(v___x_438_);
v___x_440_ = ((size_t)0ULL);
v___x_441_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__1(v_sz_439_, v___x_440_, v___x_438_);
v___x_442_ = lean_array_get_size(v___x_441_);
v___x_448_ = lean_nat_dec_eq(v___x_442_, v___x_434_);
if (v___x_448_ == 0)
{
lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___y_452_; uint8_t v___x_454_; 
v___x_449_ = lean_unsigned_to_nat(1u);
v___x_450_ = lean_nat_sub(v___x_442_, v___x_449_);
v___x_454_ = lean_nat_dec_le(v___x_434_, v___x_450_);
if (v___x_454_ == 0)
{
lean_dec(v___x_434_);
lean_inc(v___x_450_);
v___y_452_ = v___x_450_;
goto v___jp_451_;
}
else
{
v___y_452_ = v___x_434_;
goto v___jp_451_;
}
v___jp_451_:
{
uint8_t v___x_453_; 
v___x_453_ = lean_nat_dec_le(v___y_452_, v___x_450_);
if (v___x_453_ == 0)
{
lean_dec(v___x_450_);
lean_inc(v___y_452_);
v___y_444_ = v___y_452_;
v___y_445_ = v___y_452_;
goto v___jp_443_;
}
else
{
v___y_444_ = v___y_452_;
v___y_445_ = v___x_450_;
goto v___jp_443_;
}
}
}
else
{
lean_object* v___x_455_; 
lean_dec(v___x_434_);
lean_inc_ref_n(v___x_441_, 2);
v___x_455_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_455_, 0, v___x_441_);
lean_ctor_set(v___x_455_, 1, v___x_441_);
lean_ctor_set(v___x_455_, 2, v___x_441_);
return v___x_455_;
}
v___jp_443_:
{
lean_object* v___x_446_; lean_object* v___x_447_; 
v___x_446_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2___redArg(v___x_442_, v___x_441_, v___y_444_, v___y_445_);
lean_dec(v___y_445_);
lean_inc_ref_n(v___x_446_, 2);
v___x_447_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_447_, 0, v___x_446_);
lean_ctor_set(v___x_447_, 1, v___x_446_);
lean_ctor_set(v___x_447_, 2, v___x_446_);
return v___x_447_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__1_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2____boxed(lean_object* v___x_456_, lean_object* v_x_457_, lean_object* v_s_458_){
_start:
{
lean_object* v_res_459_; 
v_res_459_ = l___private_Lean_Structure_0__Lean_initFn___lam__1_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(v___x_456_, v_x_457_, v_s_458_);
lean_dec_ref(v_s_458_);
lean_dec_ref(v_x_457_);
return v_res_459_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__2_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(lean_object* v___x_460_, lean_object* v_x_461_){
_start:
{
lean_object* v_snd_462_; lean_object* v___x_463_; size_t v_sz_464_; size_t v___x_465_; lean_object* v___x_466_; lean_object* v___x_467_; uint8_t v___x_468_; 
v_snd_462_ = lean_ctor_get(v_x_461_, 1);
v___x_463_ = l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0___redArg(v_snd_462_);
v_sz_464_ = lean_array_size(v___x_463_);
v___x_465_ = ((size_t)0ULL);
v___x_466_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__1(v_sz_464_, v___x_465_, v___x_463_);
v___x_467_ = lean_array_get_size(v___x_466_);
v___x_468_ = lean_nat_dec_eq(v___x_467_, v___x_460_);
if (v___x_468_ == 0)
{
lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v___y_472_; uint8_t v___x_476_; 
v___x_469_ = lean_unsigned_to_nat(1u);
v___x_470_ = lean_nat_sub(v___x_467_, v___x_469_);
v___x_476_ = lean_nat_dec_le(v___x_460_, v___x_470_);
if (v___x_476_ == 0)
{
lean_dec(v___x_460_);
lean_inc(v___x_470_);
v___y_472_ = v___x_470_;
goto v___jp_471_;
}
else
{
v___y_472_ = v___x_460_;
goto v___jp_471_;
}
v___jp_471_:
{
uint8_t v___x_473_; 
v___x_473_ = lean_nat_dec_le(v___y_472_, v___x_470_);
if (v___x_473_ == 0)
{
lean_object* v___x_474_; 
lean_dec(v___x_470_);
lean_inc(v___y_472_);
v___x_474_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2___redArg(v___x_467_, v___x_466_, v___y_472_, v___y_472_);
lean_dec(v___y_472_);
return v___x_474_;
}
else
{
lean_object* v___x_475_; 
v___x_475_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2___redArg(v___x_467_, v___x_466_, v___y_472_, v___x_470_);
lean_dec(v___x_470_);
return v___x_475_;
}
}
}
else
{
lean_dec(v___x_460_);
return v___x_466_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__2_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2____boxed(lean_object* v___x_477_, lean_object* v_x_478_){
_start:
{
lean_object* v_res_479_; 
v_res_479_ = l___private_Lean_Structure_0__Lean_initFn___lam__2_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(v___x_477_, v_x_478_);
lean_dec_ref(v_x_478_);
return v_res_479_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5_spec__7_spec__9___redArg(lean_object* v_x_480_, lean_object* v_x_481_, lean_object* v_x_482_, lean_object* v_x_483_){
_start:
{
lean_object* v_ks_484_; lean_object* v_vs_485_; lean_object* v___x_487_; uint8_t v_isShared_488_; uint8_t v_isSharedCheck_509_; 
v_ks_484_ = lean_ctor_get(v_x_480_, 0);
v_vs_485_ = lean_ctor_get(v_x_480_, 1);
v_isSharedCheck_509_ = !lean_is_exclusive(v_x_480_);
if (v_isSharedCheck_509_ == 0)
{
v___x_487_ = v_x_480_;
v_isShared_488_ = v_isSharedCheck_509_;
goto v_resetjp_486_;
}
else
{
lean_inc(v_vs_485_);
lean_inc(v_ks_484_);
lean_dec(v_x_480_);
v___x_487_ = lean_box(0);
v_isShared_488_ = v_isSharedCheck_509_;
goto v_resetjp_486_;
}
v_resetjp_486_:
{
lean_object* v___x_489_; uint8_t v___x_490_; 
v___x_489_ = lean_array_get_size(v_ks_484_);
v___x_490_ = lean_nat_dec_lt(v_x_481_, v___x_489_);
if (v___x_490_ == 0)
{
lean_object* v___x_491_; lean_object* v___x_492_; lean_object* v___x_494_; 
lean_dec(v_x_481_);
v___x_491_ = lean_array_push(v_ks_484_, v_x_482_);
v___x_492_ = lean_array_push(v_vs_485_, v_x_483_);
if (v_isShared_488_ == 0)
{
lean_ctor_set(v___x_487_, 1, v___x_492_);
lean_ctor_set(v___x_487_, 0, v___x_491_);
v___x_494_ = v___x_487_;
goto v_reusejp_493_;
}
else
{
lean_object* v_reuseFailAlloc_495_; 
v_reuseFailAlloc_495_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_495_, 0, v___x_491_);
lean_ctor_set(v_reuseFailAlloc_495_, 1, v___x_492_);
v___x_494_ = v_reuseFailAlloc_495_;
goto v_reusejp_493_;
}
v_reusejp_493_:
{
return v___x_494_;
}
}
else
{
lean_object* v_k_x27_496_; uint8_t v___x_497_; 
v_k_x27_496_ = lean_array_fget_borrowed(v_ks_484_, v_x_481_);
v___x_497_ = lean_name_eq(v_x_482_, v_k_x27_496_);
if (v___x_497_ == 0)
{
lean_object* v___x_499_; 
if (v_isShared_488_ == 0)
{
v___x_499_ = v___x_487_;
goto v_reusejp_498_;
}
else
{
lean_object* v_reuseFailAlloc_503_; 
v_reuseFailAlloc_503_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_503_, 0, v_ks_484_);
lean_ctor_set(v_reuseFailAlloc_503_, 1, v_vs_485_);
v___x_499_ = v_reuseFailAlloc_503_;
goto v_reusejp_498_;
}
v_reusejp_498_:
{
lean_object* v___x_500_; lean_object* v___x_501_; 
v___x_500_ = lean_unsigned_to_nat(1u);
v___x_501_ = lean_nat_add(v_x_481_, v___x_500_);
lean_dec(v_x_481_);
v_x_480_ = v___x_499_;
v_x_481_ = v___x_501_;
goto _start;
}
}
else
{
lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_507_; 
v___x_504_ = lean_array_fset(v_ks_484_, v_x_481_, v_x_482_);
v___x_505_ = lean_array_fset(v_vs_485_, v_x_481_, v_x_483_);
lean_dec(v_x_481_);
if (v_isShared_488_ == 0)
{
lean_ctor_set(v___x_487_, 1, v___x_505_);
lean_ctor_set(v___x_487_, 0, v___x_504_);
v___x_507_ = v___x_487_;
goto v_reusejp_506_;
}
else
{
lean_object* v_reuseFailAlloc_508_; 
v_reuseFailAlloc_508_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_508_, 0, v___x_504_);
lean_ctor_set(v_reuseFailAlloc_508_, 1, v___x_505_);
v___x_507_ = v_reuseFailAlloc_508_;
goto v_reusejp_506_;
}
v_reusejp_506_:
{
return v___x_507_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5_spec__7___redArg(lean_object* v_n_510_, lean_object* v_k_511_, lean_object* v_v_512_){
_start:
{
lean_object* v___x_513_; lean_object* v___x_514_; 
v___x_513_ = lean_unsigned_to_nat(0u);
v___x_514_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5_spec__7_spec__9___redArg(v_n_510_, v___x_513_, v_k_511_, v_v_512_);
return v___x_514_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_515_; 
v___x_515_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_515_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5___redArg(lean_object* v_x_516_, size_t v_x_517_, size_t v_x_518_, lean_object* v_x_519_, lean_object* v_x_520_){
_start:
{
if (lean_ptr_tag(v_x_516_) == 0)
{
lean_object* v_es_521_; size_t v___x_522_; size_t v___x_523_; lean_object* v_j_524_; lean_object* v___x_525_; uint8_t v___x_526_; 
v_es_521_ = lean_ctor_get(v_x_516_, 0);
v___x_522_ = ((size_t)31ULL);
v___x_523_ = lean_usize_land(v_x_517_, v___x_522_);
v_j_524_ = lean_usize_to_nat(v___x_523_);
v___x_525_ = lean_array_get_size(v_es_521_);
v___x_526_ = lean_nat_dec_lt(v_j_524_, v___x_525_);
if (v___x_526_ == 0)
{
lean_dec(v_j_524_);
lean_dec(v_x_520_);
lean_dec(v_x_519_);
return v_x_516_;
}
else
{
lean_object* v___x_528_; uint8_t v_isShared_529_; uint8_t v_isSharedCheck_566_; 
lean_inc_ref(v_es_521_);
v_isSharedCheck_566_ = !lean_is_exclusive(v_x_516_);
if (v_isSharedCheck_566_ == 0)
{
lean_object* v_unused_567_; 
v_unused_567_ = lean_ctor_get(v_x_516_, 0);
lean_dec(v_unused_567_);
v___x_528_ = v_x_516_;
v_isShared_529_ = v_isSharedCheck_566_;
goto v_resetjp_527_;
}
else
{
lean_dec(v_x_516_);
v___x_528_ = lean_box(0);
v_isShared_529_ = v_isSharedCheck_566_;
goto v_resetjp_527_;
}
v_resetjp_527_:
{
lean_object* v_xs_530_; lean_object* v_v_531_; lean_object* v___x_532_; lean_object* v_xs_x27_533_; lean_object* v___y_535_; 
v_xs_530_ = lean_ensure_exclusive_array(v_es_521_);
v_v_531_ = lean_array_fget_borrowed(v_xs_530_, v_j_524_);
v___x_532_ = lean_box(0);
v_xs_x27_533_ = lean_array_fset_exclusive_no_dec(v_xs_530_, v_j_524_, v___x_532_);
switch(lean_obj_tag(v_v_531_))
{
case 0:
{
lean_object* v_key_540_; lean_object* v_val_541_; lean_object* v___x_543_; uint8_t v_isShared_544_; uint8_t v_isSharedCheck_551_; 
v_key_540_ = lean_ctor_get(v_v_531_, 0);
v_val_541_ = lean_ctor_get(v_v_531_, 1);
v_isSharedCheck_551_ = !lean_is_exclusive(v_v_531_);
if (v_isSharedCheck_551_ == 0)
{
v___x_543_ = v_v_531_;
v_isShared_544_ = v_isSharedCheck_551_;
goto v_resetjp_542_;
}
else
{
lean_inc(v_val_541_);
lean_inc(v_key_540_);
lean_dec(v_v_531_);
v___x_543_ = lean_box(0);
v_isShared_544_ = v_isSharedCheck_551_;
goto v_resetjp_542_;
}
v_resetjp_542_:
{
uint8_t v___x_545_; 
v___x_545_ = lean_name_eq(v_x_519_, v_key_540_);
if (v___x_545_ == 0)
{
lean_object* v___x_546_; lean_object* v___x_547_; 
lean_del_object(v___x_543_);
v___x_546_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_540_, v_val_541_, v_x_519_, v_x_520_);
v___x_547_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_547_, 0, v___x_546_);
v___y_535_ = v___x_547_;
goto v___jp_534_;
}
else
{
lean_object* v___x_549_; 
lean_dec(v_val_541_);
lean_dec(v_key_540_);
if (v_isShared_544_ == 0)
{
lean_ctor_set(v___x_543_, 1, v_x_520_);
lean_ctor_set(v___x_543_, 0, v_x_519_);
v___x_549_ = v___x_543_;
goto v_reusejp_548_;
}
else
{
lean_object* v_reuseFailAlloc_550_; 
v_reuseFailAlloc_550_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_550_, 0, v_x_519_);
lean_ctor_set(v_reuseFailAlloc_550_, 1, v_x_520_);
v___x_549_ = v_reuseFailAlloc_550_;
goto v_reusejp_548_;
}
v_reusejp_548_:
{
v___y_535_ = v___x_549_;
goto v___jp_534_;
}
}
}
}
case 1:
{
lean_object* v_node_552_; lean_object* v___x_554_; uint8_t v_isShared_555_; uint8_t v_isSharedCheck_564_; 
v_node_552_ = lean_ctor_get(v_v_531_, 0);
v_isSharedCheck_564_ = !lean_is_exclusive(v_v_531_);
if (v_isSharedCheck_564_ == 0)
{
v___x_554_ = v_v_531_;
v_isShared_555_ = v_isSharedCheck_564_;
goto v_resetjp_553_;
}
else
{
lean_inc(v_node_552_);
lean_dec(v_v_531_);
v___x_554_ = lean_box(0);
v_isShared_555_ = v_isSharedCheck_564_;
goto v_resetjp_553_;
}
v_resetjp_553_:
{
size_t v___x_556_; size_t v___x_557_; size_t v___x_558_; size_t v___x_559_; lean_object* v___x_560_; lean_object* v___x_562_; 
v___x_556_ = ((size_t)5ULL);
v___x_557_ = lean_usize_shift_right(v_x_517_, v___x_556_);
v___x_558_ = ((size_t)1ULL);
v___x_559_ = lean_usize_add(v_x_518_, v___x_558_);
v___x_560_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5___redArg(v_node_552_, v___x_557_, v___x_559_, v_x_519_, v_x_520_);
if (v_isShared_555_ == 0)
{
lean_ctor_set(v___x_554_, 0, v___x_560_);
v___x_562_ = v___x_554_;
goto v_reusejp_561_;
}
else
{
lean_object* v_reuseFailAlloc_563_; 
v_reuseFailAlloc_563_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_563_, 0, v___x_560_);
v___x_562_ = v_reuseFailAlloc_563_;
goto v_reusejp_561_;
}
v_reusejp_561_:
{
v___y_535_ = v___x_562_;
goto v___jp_534_;
}
}
}
default: 
{
lean_object* v___x_565_; 
v___x_565_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_565_, 0, v_x_519_);
lean_ctor_set(v___x_565_, 1, v_x_520_);
v___y_535_ = v___x_565_;
goto v___jp_534_;
}
}
v___jp_534_:
{
lean_object* v___x_536_; lean_object* v___x_538_; 
v___x_536_ = lean_array_fset(v_xs_x27_533_, v_j_524_, v___y_535_);
lean_dec(v_j_524_);
if (v_isShared_529_ == 0)
{
lean_ctor_set(v___x_528_, 0, v___x_536_);
v___x_538_ = v___x_528_;
goto v_reusejp_537_;
}
else
{
lean_object* v_reuseFailAlloc_539_; 
v_reuseFailAlloc_539_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_539_, 0, v___x_536_);
v___x_538_ = v_reuseFailAlloc_539_;
goto v_reusejp_537_;
}
v_reusejp_537_:
{
return v___x_538_;
}
}
}
}
}
else
{
lean_object* v_ks_568_; lean_object* v_vs_569_; lean_object* v___x_571_; uint8_t v_isShared_572_; uint8_t v_isSharedCheck_587_; 
v_ks_568_ = lean_ctor_get(v_x_516_, 0);
v_vs_569_ = lean_ctor_get(v_x_516_, 1);
v_isSharedCheck_587_ = !lean_is_exclusive(v_x_516_);
if (v_isSharedCheck_587_ == 0)
{
v___x_571_ = v_x_516_;
v_isShared_572_ = v_isSharedCheck_587_;
goto v_resetjp_570_;
}
else
{
lean_inc(v_vs_569_);
lean_inc(v_ks_568_);
lean_dec(v_x_516_);
v___x_571_ = lean_box(0);
v_isShared_572_ = v_isSharedCheck_587_;
goto v_resetjp_570_;
}
v_resetjp_570_:
{
lean_object* v___x_574_; 
if (v_isShared_572_ == 0)
{
v___x_574_ = v___x_571_;
goto v_reusejp_573_;
}
else
{
lean_object* v_reuseFailAlloc_586_; 
v_reuseFailAlloc_586_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_586_, 0, v_ks_568_);
lean_ctor_set(v_reuseFailAlloc_586_, 1, v_vs_569_);
v___x_574_ = v_reuseFailAlloc_586_;
goto v_reusejp_573_;
}
v_reusejp_573_:
{
lean_object* v_newNode_575_; size_t v___x_576_; uint8_t v___x_577_; 
v_newNode_575_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5_spec__7___redArg(v___x_574_, v_x_519_, v_x_520_);
v___x_576_ = ((size_t)7ULL);
v___x_577_ = lean_usize_dec_le(v___x_576_, v_x_518_);
if (v___x_577_ == 0)
{
lean_object* v___x_578_; lean_object* v___x_579_; uint8_t v___x_580_; 
v___x_578_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_575_);
v___x_579_ = lean_unsigned_to_nat(4u);
v___x_580_ = lean_nat_dec_lt(v___x_578_, v___x_579_);
lean_dec(v___x_578_);
if (v___x_580_ == 0)
{
lean_object* v_ks_581_; lean_object* v_vs_582_; lean_object* v___x_583_; lean_object* v___x_584_; lean_object* v___x_585_; 
v_ks_581_ = lean_ctor_get(v_newNode_575_, 0);
lean_inc_ref(v_ks_581_);
v_vs_582_ = lean_ctor_get(v_newNode_575_, 1);
lean_inc_ref(v_vs_582_);
lean_dec_ref(v_newNode_575_);
v___x_583_ = lean_unsigned_to_nat(0u);
v___x_584_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5___redArg___closed__0);
v___x_585_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5_spec__8___redArg(v_x_518_, v_ks_581_, v_vs_582_, v___x_583_, v___x_584_);
lean_dec_ref(v_vs_582_);
lean_dec_ref(v_ks_581_);
return v___x_585_;
}
else
{
return v_newNode_575_;
}
}
else
{
return v_newNode_575_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5_spec__8___redArg(size_t v_depth_588_, lean_object* v_keys_589_, lean_object* v_vals_590_, lean_object* v_i_591_, lean_object* v_entries_592_){
_start:
{
lean_object* v___x_593_; uint8_t v___x_594_; 
v___x_593_ = lean_array_get_size(v_keys_589_);
v___x_594_ = lean_nat_dec_lt(v_i_591_, v___x_593_);
if (v___x_594_ == 0)
{
lean_dec(v_i_591_);
return v_entries_592_;
}
else
{
lean_object* v_k_595_; lean_object* v_v_596_; uint64_t v___y_598_; 
v_k_595_ = lean_array_fget_borrowed(v_keys_589_, v_i_591_);
v_v_596_ = lean_array_fget_borrowed(v_vals_590_, v_i_591_);
if (lean_obj_tag(v_k_595_) == 0)
{
uint64_t v___x_609_; 
v___x_609_ = 1723ULL;
v___y_598_ = v___x_609_;
goto v___jp_597_;
}
else
{
uint64_t v_hash_610_; 
v_hash_610_ = lean_ctor_get_uint64(v_k_595_, sizeof(void*)*2);
v___y_598_ = v_hash_610_;
goto v___jp_597_;
}
v___jp_597_:
{
size_t v_h_599_; size_t v___x_600_; lean_object* v___x_601_; size_t v___x_602_; size_t v___x_603_; size_t v___x_604_; size_t v_h_605_; lean_object* v___x_606_; lean_object* v___x_607_; 
v_h_599_ = lean_uint64_to_usize(v___y_598_);
v___x_600_ = ((size_t)5ULL);
v___x_601_ = lean_unsigned_to_nat(1u);
v___x_602_ = ((size_t)1ULL);
v___x_603_ = lean_usize_sub(v_depth_588_, v___x_602_);
v___x_604_ = lean_usize_mul(v___x_600_, v___x_603_);
v_h_605_ = lean_usize_shift_right(v_h_599_, v___x_604_);
v___x_606_ = lean_nat_add(v_i_591_, v___x_601_);
lean_dec(v_i_591_);
lean_inc(v_v_596_);
lean_inc(v_k_595_);
v___x_607_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5___redArg(v_entries_592_, v_h_605_, v_depth_588_, v_k_595_, v_v_596_);
v_i_591_ = v___x_606_;
v_entries_592_ = v___x_607_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5_spec__8___redArg___boxed(lean_object* v_depth_611_, lean_object* v_keys_612_, lean_object* v_vals_613_, lean_object* v_i_614_, lean_object* v_entries_615_){
_start:
{
size_t v_depth_boxed_616_; lean_object* v_res_617_; 
v_depth_boxed_616_ = lean_unbox_usize(v_depth_611_);
lean_dec(v_depth_611_);
v_res_617_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5_spec__8___redArg(v_depth_boxed_616_, v_keys_612_, v_vals_613_, v_i_614_, v_entries_615_);
lean_dec_ref(v_vals_613_);
lean_dec_ref(v_keys_612_);
return v_res_617_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5___redArg___boxed(lean_object* v_x_618_, lean_object* v_x_619_, lean_object* v_x_620_, lean_object* v_x_621_, lean_object* v_x_622_){
_start:
{
size_t v_x_1488__boxed_623_; size_t v_x_1489__boxed_624_; lean_object* v_res_625_; 
v_x_1488__boxed_623_ = lean_unbox_usize(v_x_619_);
lean_dec(v_x_619_);
v_x_1489__boxed_624_ = lean_unbox_usize(v_x_620_);
lean_dec(v_x_620_);
v_res_625_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5___redArg(v_x_618_, v_x_1488__boxed_623_, v_x_1489__boxed_624_, v_x_621_, v_x_622_);
return v_res_625_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3___redArg(lean_object* v_x_626_, lean_object* v_x_627_, lean_object* v_x_628_){
_start:
{
uint64_t v___y_630_; 
if (lean_obj_tag(v_x_627_) == 0)
{
uint64_t v___x_634_; 
v___x_634_ = 1723ULL;
v___y_630_ = v___x_634_;
goto v___jp_629_;
}
else
{
uint64_t v_hash_635_; 
v_hash_635_ = lean_ctor_get_uint64(v_x_627_, sizeof(void*)*2);
v___y_630_ = v_hash_635_;
goto v___jp_629_;
}
v___jp_629_:
{
size_t v___x_631_; size_t v___x_632_; lean_object* v___x_633_; 
v___x_631_ = lean_uint64_to_usize(v___y_630_);
v___x_632_ = ((size_t)1ULL);
v___x_633_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5___redArg(v_x_626_, v___x_631_, v___x_632_, v_x_627_, v_x_628_);
return v___x_633_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__3_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(lean_object* v___x_636_, lean_object* v_x_637_, lean_object* v_e_638_){
_start:
{
lean_object* v_snd_639_; lean_object* v___x_641_; uint8_t v_isShared_642_; uint8_t v_isSharedCheck_648_; 
v_snd_639_ = lean_ctor_get(v_x_637_, 1);
v_isSharedCheck_648_ = !lean_is_exclusive(v_x_637_);
if (v_isSharedCheck_648_ == 0)
{
lean_object* v_unused_649_; 
v_unused_649_ = lean_ctor_get(v_x_637_, 0);
lean_dec(v_unused_649_);
v___x_641_ = v_x_637_;
v_isShared_642_ = v_isSharedCheck_648_;
goto v_resetjp_640_;
}
else
{
lean_inc(v_snd_639_);
lean_dec(v_x_637_);
v___x_641_ = lean_box(0);
v_isShared_642_ = v_isSharedCheck_648_;
goto v_resetjp_640_;
}
v_resetjp_640_:
{
lean_object* v_structName_643_; lean_object* v___x_644_; lean_object* v___x_646_; 
v_structName_643_ = lean_ctor_get(v_e_638_, 0);
lean_inc(v_structName_643_);
v___x_644_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3___redArg(v_snd_639_, v_structName_643_, v_e_638_);
if (v_isShared_642_ == 0)
{
lean_ctor_set(v___x_641_, 1, v___x_644_);
lean_ctor_set(v___x_641_, 0, v___x_636_);
v___x_646_ = v___x_641_;
goto v_reusejp_645_;
}
else
{
lean_object* v_reuseFailAlloc_647_; 
v_reuseFailAlloc_647_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_647_, 0, v___x_636_);
lean_ctor_set(v_reuseFailAlloc_647_, 1, v___x_644_);
v___x_646_ = v_reuseFailAlloc_647_;
goto v_reusejp_645_;
}
v_reusejp_645_:
{
return v___x_646_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__4_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(lean_object* v___x_650_){
_start:
{
lean_object* v___x_652_; 
v___x_652_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_652_, 0, v___x_650_);
return v___x_652_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__4_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2____boxed(lean_object* v___x_653_, lean_object* v___y_654_){
_start:
{
lean_object* v_res_655_; 
v_res_655_ = l___private_Lean_Structure_0__Lean_initFn___lam__4_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(v___x_653_);
return v_res_655_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__5_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(lean_object* v___x_656_, lean_object* v_x_657_, lean_object* v___y_658_){
_start:
{
lean_object* v___x_660_; 
v___x_660_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_660_, 0, v___x_656_);
return v___x_660_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__5_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2____boxed(lean_object* v___x_661_, lean_object* v_x_662_, lean_object* v___y_663_, lean_object* v___y_664_){
_start:
{
lean_object* v_res_665_; 
v_res_665_ = l___private_Lean_Structure_0__Lean_initFn___lam__5_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(v___x_661_, v_x_662_, v___y_663_);
lean_dec_ref(v___y_663_);
lean_dec_ref(v_x_662_);
return v_res_665_;
}
}
static lean_object* _init_l___private_Lean_Structure_0__Lean_initFn___closed__14_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_695_; lean_object* v___x_696_; lean_object* v___x_697_; 
v___x_695_ = lean_obj_once(&l_Lean_instInhabitedStructureState_default___closed__1, &l_Lean_instInhabitedStructureState_default___closed__1_once, _init_l_Lean_instInhabitedStructureState_default___closed__1);
v___x_696_ = lean_box(0);
v___x_697_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_697_, 0, v___x_696_);
lean_ctor_set(v___x_697_, 1, v___x_695_);
return v___x_697_;
}
}
static lean_object* _init_l___private_Lean_Structure_0__Lean_initFn___closed__15_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_698_; lean_object* v___f_699_; 
v___x_698_ = lean_obj_once(&l___private_Lean_Structure_0__Lean_initFn___closed__14_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_, &l___private_Lean_Structure_0__Lean_initFn___closed__14_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__once, _init_l___private_Lean_Structure_0__Lean_initFn___closed__14_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_);
v___f_699_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_initFn___lam__4_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2____boxed), 2, 1);
lean_closure_set(v___f_699_, 0, v___x_698_);
return v___f_699_;
}
}
static lean_object* _init_l___private_Lean_Structure_0__Lean_initFn___closed__16_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_700_; lean_object* v___f_701_; 
v___x_700_ = lean_obj_once(&l___private_Lean_Structure_0__Lean_initFn___closed__14_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_, &l___private_Lean_Structure_0__Lean_initFn___closed__14_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__once, _init_l___private_Lean_Structure_0__Lean_initFn___closed__14_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_);
v___f_701_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_initFn___lam__5_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2____boxed), 4, 1);
lean_closure_set(v___f_701_, 0, v___x_700_);
return v___f_701_;
}
}
static lean_object* _init_l___private_Lean_Structure_0__Lean_initFn___closed__17_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(void){
_start:
{
uint8_t v___x_702_; uint8_t v___x_703_; lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___f_706_; lean_object* v___f_707_; lean_object* v___f_708_; lean_object* v___f_709_; lean_object* v___f_710_; lean_object* v___x_711_; lean_object* v___x_712_; 
v___x_702_ = 1;
v___x_703_ = 0;
v___x_704_ = lean_box(0);
v___x_705_ = lean_box(2);
v___f_706_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_initFn___closed__0_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_));
v___f_707_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_initFn___closed__7_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_));
v___f_708_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_initFn___closed__13_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_));
v___f_709_ = lean_obj_once(&l___private_Lean_Structure_0__Lean_initFn___closed__16_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_, &l___private_Lean_Structure_0__Lean_initFn___closed__16_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__once, _init_l___private_Lean_Structure_0__Lean_initFn___closed__16_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_);
v___f_710_ = lean_obj_once(&l___private_Lean_Structure_0__Lean_initFn___closed__15_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_, &l___private_Lean_Structure_0__Lean_initFn___closed__15_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__once, _init_l___private_Lean_Structure_0__Lean_initFn___closed__15_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_);
v___x_711_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_initFn___closed__12_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_));
v___x_712_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_712_, 0, v___x_711_);
lean_ctor_set(v___x_712_, 1, v___f_710_);
lean_ctor_set(v___x_712_, 2, v___f_709_);
lean_ctor_set(v___x_712_, 3, v___f_708_);
lean_ctor_set(v___x_712_, 4, v___f_707_);
lean_ctor_set(v___x_712_, 5, v___f_706_);
lean_ctor_set(v___x_712_, 6, v___x_705_);
lean_ctor_set(v___x_712_, 7, v___x_704_);
lean_ctor_set_uint8(v___x_712_, sizeof(void*)*8, v___x_703_);
lean_ctor_set_uint8(v___x_712_, sizeof(void*)*8 + 1, v___x_702_);
return v___x_712_;
}
}
static lean_object* _init_l___private_Lean_Structure_0__Lean_initFn___closed__18_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___f_713_; lean_object* v___x_714_; lean_object* v___x_715_; 
v___f_713_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_initFn___closed__8_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_));
v___x_714_ = lean_obj_once(&l___private_Lean_Structure_0__Lean_initFn___closed__17_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_, &l___private_Lean_Structure_0__Lean_initFn___closed__17_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__once, _init_l___private_Lean_Structure_0__Lean_initFn___closed__17_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_);
v___x_715_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_715_, 0, v___x_714_);
lean_ctor_set(v___x_715_, 1, v___f_713_);
return v___x_715_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_717_; lean_object* v___x_718_; 
v___x_717_ = lean_obj_once(&l___private_Lean_Structure_0__Lean_initFn___closed__18_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_, &l___private_Lean_Structure_0__Lean_initFn___closed__18_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__once, _init_l___private_Lean_Structure_0__Lean_initFn___closed__18_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_);
v___x_718_ = l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_717_);
return v___x_718_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2____boxed(lean_object* v_a_719_){
_start:
{
lean_object* v_res_720_; 
v_res_720_ = l___private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_();
return v_res_720_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0(lean_object* v_00_u03b2_721_, lean_object* v_m_722_){
_start:
{
lean_object* v___x_723_; 
v___x_723_ = l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0___redArg(v_m_722_);
return v___x_723_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0___boxed(lean_object* v_00_u03b2_724_, lean_object* v_m_725_){
_start:
{
lean_object* v_res_726_; 
v_res_726_ = l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0(v_00_u03b2_724_, v_m_725_);
lean_dec_ref(v_m_725_);
return v_res_726_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2(lean_object* v_n_727_, lean_object* v_as_728_, lean_object* v_lo_729_, lean_object* v_hi_730_, lean_object* v_w_731_, lean_object* v_hlo_732_, lean_object* v_hhi_733_){
_start:
{
lean_object* v___x_734_; 
v___x_734_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2___redArg(v_n_727_, v_as_728_, v_lo_729_, v_hi_730_);
return v___x_734_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2___boxed(lean_object* v_n_735_, lean_object* v_as_736_, lean_object* v_lo_737_, lean_object* v_hi_738_, lean_object* v_w_739_, lean_object* v_hlo_740_, lean_object* v_hhi_741_){
_start:
{
lean_object* v_res_742_; 
v_res_742_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2(v_n_735_, v_as_736_, v_lo_737_, v_hi_738_, v_w_739_, v_hlo_740_, v_hhi_741_);
lean_dec(v_hi_738_);
lean_dec(v_n_735_);
return v_res_742_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3(lean_object* v_00_u03b2_743_, lean_object* v_x_744_, lean_object* v_x_745_, lean_object* v_x_746_){
_start:
{
lean_object* v___x_747_; 
v___x_747_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3___redArg(v_x_744_, v_x_745_, v_x_746_);
return v___x_747_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_00_u03c3_748_, lean_object* v_00_u03b2_749_, lean_object* v_map_750_, lean_object* v_f_751_, lean_object* v_init_752_){
_start:
{
lean_object* v___x_753_; 
v___x_753_ = l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0___redArg(v_map_750_, v_f_751_, v_init_752_);
return v___x_753_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_00_u03c3_754_, lean_object* v_00_u03b2_755_, lean_object* v_map_756_, lean_object* v_f_757_, lean_object* v_init_758_){
_start:
{
lean_object* v_res_759_; 
v_res_759_ = l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0(v_00_u03c3_754_, v_00_u03b2_755_, v_map_756_, v_f_757_, v_init_758_);
lean_dec_ref(v_map_756_);
return v_res_759_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2_spec__3(lean_object* v_n_760_, lean_object* v_lo_761_, lean_object* v_hi_762_, lean_object* v_hhi_763_, lean_object* v_pivot_764_, lean_object* v_as_765_, lean_object* v_i_766_, lean_object* v_k_767_, lean_object* v_ilo_768_, lean_object* v_ik_769_, lean_object* v_w_770_){
_start:
{
lean_object* v___x_771_; 
v___x_771_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2_spec__3___redArg(v_hi_762_, v_pivot_764_, v_as_765_, v_i_766_, v_k_767_);
return v___x_771_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2_spec__3___boxed(lean_object* v_n_772_, lean_object* v_lo_773_, lean_object* v_hi_774_, lean_object* v_hhi_775_, lean_object* v_pivot_776_, lean_object* v_as_777_, lean_object* v_i_778_, lean_object* v_k_779_, lean_object* v_ilo_780_, lean_object* v_ik_781_, lean_object* v_w_782_){
_start:
{
lean_object* v_res_783_; 
v_res_783_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2_spec__3(v_n_772_, v_lo_773_, v_hi_774_, v_hhi_775_, v_pivot_776_, v_as_777_, v_i_778_, v_k_779_, v_ilo_780_, v_ik_781_, v_w_782_);
lean_dec_ref(v_pivot_776_);
lean_dec(v_hi_774_);
lean_dec(v_lo_773_);
lean_dec(v_n_772_);
return v_res_783_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5(lean_object* v_00_u03b2_784_, lean_object* v_x_785_, size_t v_x_786_, size_t v_x_787_, lean_object* v_x_788_, lean_object* v_x_789_){
_start:
{
lean_object* v___x_790_; 
v___x_790_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5___redArg(v_x_785_, v_x_786_, v_x_787_, v_x_788_, v_x_789_);
return v___x_790_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5___boxed(lean_object* v_00_u03b2_791_, lean_object* v_x_792_, lean_object* v_x_793_, lean_object* v_x_794_, lean_object* v_x_795_, lean_object* v_x_796_){
_start:
{
size_t v_x_1884__boxed_797_; size_t v_x_1885__boxed_798_; lean_object* v_res_799_; 
v_x_1884__boxed_797_ = lean_unbox_usize(v_x_793_);
lean_dec(v_x_793_);
v_x_1885__boxed_798_ = lean_unbox_usize(v_x_794_);
lean_dec(v_x_794_);
v_res_799_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5(v_00_u03b2_791_, v_x_792_, v_x_1884__boxed_797_, v_x_1885__boxed_798_, v_x_795_, v_x_796_);
return v_res_799_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg(lean_object* v_map_800_, lean_object* v_f_801_, lean_object* v_init_802_){
_start:
{
lean_object* v___x_803_; 
v___x_803_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5___redArg(v_f_801_, v_map_800_, v_init_802_);
return v___x_803_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_map_804_, lean_object* v_f_805_, lean_object* v_init_806_){
_start:
{
lean_object* v_res_807_; 
v_res_807_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg(v_map_804_, v_f_805_, v_init_806_);
lean_dec_ref(v_map_804_);
return v_res_807_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1(lean_object* v_00_u03c3_808_, lean_object* v_00_u03b2_809_, lean_object* v_map_810_, lean_object* v_f_811_, lean_object* v_init_812_){
_start:
{
lean_object* v___x_813_; 
v___x_813_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5___redArg(v_f_811_, v_map_810_, v_init_812_);
return v___x_813_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03c3_814_, lean_object* v_00_u03b2_815_, lean_object* v_map_816_, lean_object* v_f_817_, lean_object* v_init_818_){
_start:
{
lean_object* v_res_819_; 
v_res_819_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1(v_00_u03c3_814_, v_00_u03b2_815_, v_map_816_, v_f_817_, v_init_818_);
lean_dec_ref(v_map_816_);
return v_res_819_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5_spec__7(lean_object* v_00_u03b2_820_, lean_object* v_n_821_, lean_object* v_k_822_, lean_object* v_v_823_){
_start:
{
lean_object* v___x_824_; 
v___x_824_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5_spec__7___redArg(v_n_821_, v_k_822_, v_v_823_);
return v___x_824_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5_spec__8(lean_object* v_00_u03b2_825_, size_t v_depth_826_, lean_object* v_keys_827_, lean_object* v_vals_828_, lean_object* v_heq_829_, lean_object* v_i_830_, lean_object* v_entries_831_){
_start:
{
lean_object* v___x_832_; 
v___x_832_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5_spec__8___redArg(v_depth_826_, v_keys_827_, v_vals_828_, v_i_830_, v_entries_831_);
return v___x_832_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5_spec__8___boxed(lean_object* v_00_u03b2_833_, lean_object* v_depth_834_, lean_object* v_keys_835_, lean_object* v_vals_836_, lean_object* v_heq_837_, lean_object* v_i_838_, lean_object* v_entries_839_){
_start:
{
size_t v_depth_boxed_840_; lean_object* v_res_841_; 
v_depth_boxed_840_ = lean_unbox_usize(v_depth_834_);
lean_dec(v_depth_834_);
v_res_841_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5_spec__8(v_00_u03b2_833_, v_depth_boxed_840_, v_keys_835_, v_vals_836_, v_heq_837_, v_i_838_, v_entries_839_);
lean_dec_ref(v_vals_836_);
lean_dec_ref(v_keys_835_);
return v_res_841_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5(lean_object* v_00_u03c3_842_, lean_object* v_00_u03b1_843_, lean_object* v_00_u03b2_844_, lean_object* v_f_845_, lean_object* v_x_846_, lean_object* v_x_847_){
_start:
{
lean_object* v___x_848_; 
v___x_848_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5___redArg(v_f_845_, v_x_846_, v_x_847_);
return v___x_848_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5___boxed(lean_object* v_00_u03c3_849_, lean_object* v_00_u03b1_850_, lean_object* v_00_u03b2_851_, lean_object* v_f_852_, lean_object* v_x_853_, lean_object* v_x_854_){
_start:
{
lean_object* v_res_855_; 
v_res_855_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5(v_00_u03c3_849_, v_00_u03b1_850_, v_00_u03b2_851_, v_f_852_, v_x_853_, v_x_854_);
lean_dec_ref(v_x_853_);
return v_res_855_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5_spec__7_spec__9(lean_object* v_00_u03b2_856_, lean_object* v_x_857_, lean_object* v_x_858_, lean_object* v_x_859_, lean_object* v_x_860_){
_start:
{
lean_object* v___x_861_; 
v___x_861_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5_spec__7_spec__9___redArg(v_x_857_, v_x_858_, v_x_859_, v_x_860_);
return v___x_861_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__8(lean_object* v_00_u03b1_862_, lean_object* v_00_u03b2_863_, lean_object* v_00_u03c3_864_, lean_object* v_f_865_, lean_object* v_as_866_, size_t v_i_867_, size_t v_stop_868_, lean_object* v_b_869_){
_start:
{
lean_object* v___x_870_; 
v___x_870_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__8___redArg(v_f_865_, v_as_866_, v_i_867_, v_stop_868_, v_b_869_);
return v___x_870_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__8___boxed(lean_object* v_00_u03b1_871_, lean_object* v_00_u03b2_872_, lean_object* v_00_u03c3_873_, lean_object* v_f_874_, lean_object* v_as_875_, lean_object* v_i_876_, lean_object* v_stop_877_, lean_object* v_b_878_){
_start:
{
size_t v_i_boxed_879_; size_t v_stop_boxed_880_; lean_object* v_res_881_; 
v_i_boxed_879_ = lean_unbox_usize(v_i_876_);
lean_dec(v_i_876_);
v_stop_boxed_880_ = lean_unbox_usize(v_stop_877_);
lean_dec(v_stop_877_);
v_res_881_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__8(v_00_u03b1_871_, v_00_u03b2_872_, v_00_u03c3_873_, v_f_874_, v_as_875_, v_i_boxed_879_, v_stop_boxed_880_, v_b_878_);
lean_dec_ref(v_as_875_);
return v_res_881_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__9(lean_object* v_00_u03c3_882_, lean_object* v_00_u03b1_883_, lean_object* v_00_u03b2_884_, lean_object* v_f_885_, lean_object* v_keys_886_, lean_object* v_vals_887_, lean_object* v_heq_888_, lean_object* v_i_889_, lean_object* v_acc_890_){
_start:
{
lean_object* v___x_891_; 
v___x_891_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__9___redArg(v_f_885_, v_keys_886_, v_vals_887_, v_i_889_, v_acc_890_);
return v___x_891_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__9___boxed(lean_object* v_00_u03c3_892_, lean_object* v_00_u03b1_893_, lean_object* v_00_u03b2_894_, lean_object* v_f_895_, lean_object* v_keys_896_, lean_object* v_vals_897_, lean_object* v_heq_898_, lean_object* v_i_899_, lean_object* v_acc_900_){
_start:
{
lean_object* v_res_901_; 
v_res_901_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__9(v_00_u03c3_892_, v_00_u03b1_893_, v_00_u03b2_894_, v_f_895_, v_keys_896_, v_vals_897_, v_heq_898_, v_i_899_, v_acc_900_);
lean_dec_ref(v_vals_897_);
lean_dec_ref(v_keys_896_);
return v_res_901_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_registerStructure_spec__3(lean_object* v_env_909_, lean_object* v_msg_910_){
_start:
{
lean_object* v___x_911_; 
v___x_911_ = lean_panic_fn_borrowed(v_env_909_, v_msg_910_);
return v___x_911_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_registerStructure_spec__3___boxed(lean_object* v_env_912_, lean_object* v_msg_913_){
_start:
{
lean_object* v_res_914_; 
v_res_914_ = l_panic___at___00Lean_registerStructure_spec__3(v_env_912_, v_msg_913_);
lean_dec_ref(v_env_912_);
return v_res_914_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerStructure___lam__0(lean_object* v_addEntryFn_915_, lean_object* v___x_916_, lean_object* v_s_917_){
_start:
{
lean_object* v_importedEntries_918_; lean_object* v_state_919_; lean_object* v___x_921_; uint8_t v_isShared_922_; uint8_t v_isSharedCheck_927_; 
v_importedEntries_918_ = lean_ctor_get(v_s_917_, 0);
v_state_919_ = lean_ctor_get(v_s_917_, 1);
v_isSharedCheck_927_ = !lean_is_exclusive(v_s_917_);
if (v_isSharedCheck_927_ == 0)
{
v___x_921_ = v_s_917_;
v_isShared_922_ = v_isSharedCheck_927_;
goto v_resetjp_920_;
}
else
{
lean_inc(v_state_919_);
lean_inc(v_importedEntries_918_);
lean_dec(v_s_917_);
v___x_921_ = lean_box(0);
v_isShared_922_ = v_isSharedCheck_927_;
goto v_resetjp_920_;
}
v_resetjp_920_:
{
lean_object* v_state_923_; lean_object* v___x_925_; 
v_state_923_ = lean_apply_2(v_addEntryFn_915_, v_state_919_, v___x_916_);
if (v_isShared_922_ == 0)
{
lean_ctor_set(v___x_921_, 1, v_state_923_);
v___x_925_ = v___x_921_;
goto v_reusejp_924_;
}
else
{
lean_object* v_reuseFailAlloc_926_; 
v_reuseFailAlloc_926_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_926_, 0, v_importedEntries_918_);
lean_ctor_set(v_reuseFailAlloc_926_, 1, v_state_923_);
v___x_925_ = v_reuseFailAlloc_926_;
goto v_reusejp_924_;
}
v_reusejp_924_:
{
return v___x_925_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_registerStructure_spec__1(size_t v_sz_928_, size_t v_i_929_, lean_object* v_bs_930_){
_start:
{
uint8_t v___x_931_; 
v___x_931_ = lean_usize_dec_lt(v_i_929_, v_sz_928_);
if (v___x_931_ == 0)
{
return v_bs_930_;
}
else
{
lean_object* v_v_932_; lean_object* v_fieldName_933_; lean_object* v___x_934_; lean_object* v_bs_x27_935_; size_t v___x_936_; size_t v___x_937_; lean_object* v___x_938_; 
v_v_932_ = lean_array_uget_borrowed(v_bs_930_, v_i_929_);
v_fieldName_933_ = lean_ctor_get(v_v_932_, 0);
lean_inc(v_fieldName_933_);
v___x_934_ = lean_unsigned_to_nat(0u);
v_bs_x27_935_ = lean_array_uset(v_bs_930_, v_i_929_, v___x_934_);
v___x_936_ = ((size_t)1ULL);
v___x_937_ = lean_usize_add(v_i_929_, v___x_936_);
v___x_938_ = lean_array_uset(v_bs_x27_935_, v_i_929_, v_fieldName_933_);
v_i_929_ = v___x_937_;
v_bs_930_ = v___x_938_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_registerStructure_spec__1___boxed(lean_object* v_sz_940_, lean_object* v_i_941_, lean_object* v_bs_942_){
_start:
{
size_t v_sz_boxed_943_; size_t v_i_boxed_944_; lean_object* v_res_945_; 
v_sz_boxed_943_ = lean_unbox_usize(v_sz_940_);
lean_dec(v_sz_940_);
v_i_boxed_944_ = lean_unbox_usize(v_i_941_);
lean_dec(v_i_941_);
v_res_945_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_registerStructure_spec__1(v_sz_boxed_943_, v_i_boxed_944_, v_bs_942_);
return v_res_945_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerStructure_spec__2_spec__3___redArg(lean_object* v_hi_946_, lean_object* v_pivot_947_, lean_object* v_as_948_, lean_object* v_i_949_, lean_object* v_k_950_){
_start:
{
uint8_t v___x_951_; 
v___x_951_ = lean_nat_dec_lt(v_k_950_, v_hi_946_);
if (v___x_951_ == 0)
{
lean_object* v___x_952_; lean_object* v___x_953_; 
lean_dec(v_k_950_);
v___x_952_ = lean_array_fswap(v_as_948_, v_i_949_, v_hi_946_);
v___x_953_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_953_, 0, v_i_949_);
lean_ctor_set(v___x_953_, 1, v___x_952_);
return v___x_953_;
}
else
{
lean_object* v___x_954_; uint8_t v___x_955_; 
v___x_954_ = lean_array_fget_borrowed(v_as_948_, v_k_950_);
v___x_955_ = l_Lean_StructureFieldInfo_lt(v___x_954_, v_pivot_947_);
if (v___x_955_ == 0)
{
lean_object* v___x_956_; lean_object* v___x_957_; 
v___x_956_ = lean_unsigned_to_nat(1u);
v___x_957_ = lean_nat_add(v_k_950_, v___x_956_);
lean_dec(v_k_950_);
v_k_950_ = v___x_957_;
goto _start;
}
else
{
lean_object* v___x_959_; lean_object* v___x_960_; lean_object* v___x_961_; lean_object* v___x_962_; 
v___x_959_ = lean_array_fswap(v_as_948_, v_i_949_, v_k_950_);
v___x_960_ = lean_unsigned_to_nat(1u);
v___x_961_ = lean_nat_add(v_i_949_, v___x_960_);
lean_dec(v_i_949_);
v___x_962_ = lean_nat_add(v_k_950_, v___x_960_);
lean_dec(v_k_950_);
v_as_948_ = v___x_959_;
v_i_949_ = v___x_961_;
v_k_950_ = v___x_962_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerStructure_spec__2_spec__3___redArg___boxed(lean_object* v_hi_964_, lean_object* v_pivot_965_, lean_object* v_as_966_, lean_object* v_i_967_, lean_object* v_k_968_){
_start:
{
lean_object* v_res_969_; 
v_res_969_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerStructure_spec__2_spec__3___redArg(v_hi_964_, v_pivot_965_, v_as_966_, v_i_967_, v_k_968_);
lean_dec_ref(v_pivot_965_);
lean_dec(v_hi_964_);
return v_res_969_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerStructure_spec__2___redArg(lean_object* v_n_970_, lean_object* v_as_971_, lean_object* v_lo_972_, lean_object* v_hi_973_){
_start:
{
lean_object* v___y_975_; uint8_t v___x_985_; 
v___x_985_ = lean_nat_dec_lt(v_lo_972_, v_hi_973_);
if (v___x_985_ == 0)
{
lean_dec(v_lo_972_);
return v_as_971_;
}
else
{
lean_object* v___x_986_; lean_object* v___x_987_; lean_object* v_mid_988_; lean_object* v___y_990_; lean_object* v___y_996_; lean_object* v___x_1001_; lean_object* v___x_1002_; uint8_t v___x_1003_; 
v___x_986_ = lean_nat_add(v_lo_972_, v_hi_973_);
v___x_987_ = lean_unsigned_to_nat(1u);
v_mid_988_ = lean_nat_shiftr(v___x_986_, v___x_987_);
lean_dec(v___x_986_);
v___x_1001_ = lean_array_fget_borrowed(v_as_971_, v_mid_988_);
v___x_1002_ = lean_array_fget_borrowed(v_as_971_, v_lo_972_);
v___x_1003_ = l_Lean_StructureFieldInfo_lt(v___x_1001_, v___x_1002_);
if (v___x_1003_ == 0)
{
v___y_996_ = v_as_971_;
goto v___jp_995_;
}
else
{
lean_object* v___x_1004_; 
v___x_1004_ = lean_array_fswap(v_as_971_, v_lo_972_, v_mid_988_);
v___y_996_ = v___x_1004_;
goto v___jp_995_;
}
v___jp_989_:
{
lean_object* v___x_991_; lean_object* v___x_992_; uint8_t v___x_993_; 
v___x_991_ = lean_array_fget_borrowed(v___y_990_, v_mid_988_);
v___x_992_ = lean_array_fget_borrowed(v___y_990_, v_hi_973_);
v___x_993_ = l_Lean_StructureFieldInfo_lt(v___x_991_, v___x_992_);
if (v___x_993_ == 0)
{
lean_dec(v_mid_988_);
v___y_975_ = v___y_990_;
goto v___jp_974_;
}
else
{
lean_object* v___x_994_; 
v___x_994_ = lean_array_fswap(v___y_990_, v_mid_988_, v_hi_973_);
lean_dec(v_mid_988_);
v___y_975_ = v___x_994_;
goto v___jp_974_;
}
}
v___jp_995_:
{
lean_object* v___x_997_; lean_object* v___x_998_; uint8_t v___x_999_; 
v___x_997_ = lean_array_fget_borrowed(v___y_996_, v_hi_973_);
v___x_998_ = lean_array_fget_borrowed(v___y_996_, v_lo_972_);
v___x_999_ = l_Lean_StructureFieldInfo_lt(v___x_997_, v___x_998_);
if (v___x_999_ == 0)
{
v___y_990_ = v___y_996_;
goto v___jp_989_;
}
else
{
lean_object* v___x_1000_; 
v___x_1000_ = lean_array_fswap(v___y_996_, v_lo_972_, v_hi_973_);
v___y_990_ = v___x_1000_;
goto v___jp_989_;
}
}
}
v___jp_974_:
{
lean_object* v_pivot_976_; lean_object* v___x_977_; lean_object* v_fst_978_; lean_object* v_snd_979_; uint8_t v___x_980_; 
v_pivot_976_ = lean_array_fget(v___y_975_, v_hi_973_);
lean_inc_n(v_lo_972_, 2);
v___x_977_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerStructure_spec__2_spec__3___redArg(v_hi_973_, v_pivot_976_, v___y_975_, v_lo_972_, v_lo_972_);
lean_dec(v_pivot_976_);
v_fst_978_ = lean_ctor_get(v___x_977_, 0);
lean_inc(v_fst_978_);
v_snd_979_ = lean_ctor_get(v___x_977_, 1);
lean_inc(v_snd_979_);
lean_dec_ref(v___x_977_);
v___x_980_ = lean_nat_dec_le(v_hi_973_, v_fst_978_);
if (v___x_980_ == 0)
{
lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; 
v___x_981_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerStructure_spec__2___redArg(v_n_970_, v_snd_979_, v_lo_972_, v_fst_978_);
v___x_982_ = lean_unsigned_to_nat(1u);
v___x_983_ = lean_nat_add(v_fst_978_, v___x_982_);
lean_dec(v_fst_978_);
v_as_971_ = v___x_981_;
v_lo_972_ = v___x_983_;
goto _start;
}
else
{
lean_dec(v_fst_978_);
lean_dec(v_lo_972_);
return v_snd_979_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerStructure_spec__2___redArg___boxed(lean_object* v_n_1005_, lean_object* v_as_1006_, lean_object* v_lo_1007_, lean_object* v_hi_1008_){
_start:
{
lean_object* v_res_1009_; 
v_res_1009_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerStructure_spec__2___redArg(v_n_1005_, v_as_1006_, v_lo_1007_, v_hi_1008_);
lean_dec(v_hi_1008_);
lean_dec(v_n_1005_);
return v_res_1009_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0_spec__2___redArg(lean_object* v_keys_1010_, lean_object* v_i_1011_, lean_object* v_k_1012_){
_start:
{
lean_object* v___x_1013_; uint8_t v___x_1014_; 
v___x_1013_ = lean_array_get_size(v_keys_1010_);
v___x_1014_ = lean_nat_dec_lt(v_i_1011_, v___x_1013_);
if (v___x_1014_ == 0)
{
lean_dec(v_i_1011_);
return v___x_1014_;
}
else
{
lean_object* v_k_x27_1015_; uint8_t v___x_1016_; 
v_k_x27_1015_ = lean_array_fget_borrowed(v_keys_1010_, v_i_1011_);
v___x_1016_ = lean_name_eq(v_k_1012_, v_k_x27_1015_);
if (v___x_1016_ == 0)
{
lean_object* v___x_1017_; lean_object* v___x_1018_; 
v___x_1017_ = lean_unsigned_to_nat(1u);
v___x_1018_ = lean_nat_add(v_i_1011_, v___x_1017_);
lean_dec(v_i_1011_);
v_i_1011_ = v___x_1018_;
goto _start;
}
else
{
lean_dec(v_i_1011_);
return v___x_1014_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_keys_1020_, lean_object* v_i_1021_, lean_object* v_k_1022_){
_start:
{
uint8_t v_res_1023_; lean_object* v_r_1024_; 
v_res_1023_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0_spec__2___redArg(v_keys_1020_, v_i_1021_, v_k_1022_);
lean_dec(v_k_1022_);
lean_dec_ref(v_keys_1020_);
v_r_1024_ = lean_box(v_res_1023_);
return v_r_1024_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0___redArg(lean_object* v_x_1025_, size_t v_x_1026_, lean_object* v_x_1027_){
_start:
{
if (lean_ptr_tag(v_x_1025_) == 0)
{
lean_object* v_es_1028_; lean_object* v___x_1029_; size_t v___x_1030_; size_t v___x_1031_; lean_object* v_j_1032_; lean_object* v___x_1033_; 
v_es_1028_ = lean_ctor_get(v_x_1025_, 0);
v___x_1029_ = lean_box(2);
v___x_1030_ = ((size_t)31ULL);
v___x_1031_ = lean_usize_land(v_x_1026_, v___x_1030_);
v_j_1032_ = lean_usize_to_nat(v___x_1031_);
v___x_1033_ = lean_array_get_borrowed(v___x_1029_, v_es_1028_, v_j_1032_);
lean_dec(v_j_1032_);
switch(lean_obj_tag(v___x_1033_))
{
case 0:
{
lean_object* v_key_1034_; uint8_t v___x_1035_; 
v_key_1034_ = lean_ctor_get(v___x_1033_, 0);
v___x_1035_ = lean_name_eq(v_x_1027_, v_key_1034_);
return v___x_1035_;
}
case 1:
{
lean_object* v_node_1036_; size_t v___x_1037_; size_t v___x_1038_; 
v_node_1036_ = lean_ctor_get(v___x_1033_, 0);
v___x_1037_ = ((size_t)5ULL);
v___x_1038_ = lean_usize_shift_right(v_x_1026_, v___x_1037_);
v_x_1025_ = v_node_1036_;
v_x_1026_ = v___x_1038_;
goto _start;
}
default: 
{
uint8_t v___x_1040_; 
v___x_1040_ = 0;
return v___x_1040_;
}
}
}
else
{
lean_object* v_ks_1041_; lean_object* v___x_1042_; uint8_t v___x_1043_; 
v_ks_1041_ = lean_ctor_get(v_x_1025_, 0);
v___x_1042_ = lean_unsigned_to_nat(0u);
v___x_1043_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0_spec__2___redArg(v_ks_1041_, v___x_1042_, v_x_1027_);
return v___x_1043_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0___redArg___boxed(lean_object* v_x_1044_, lean_object* v_x_1045_, lean_object* v_x_1046_){
_start:
{
size_t v_x_593__boxed_1047_; uint8_t v_res_1048_; lean_object* v_r_1049_; 
v_x_593__boxed_1047_ = lean_unbox_usize(v_x_1045_);
lean_dec(v_x_1045_);
v_res_1048_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0___redArg(v_x_1044_, v_x_593__boxed_1047_, v_x_1046_);
lean_dec(v_x_1046_);
lean_dec_ref(v_x_1044_);
v_r_1049_ = lean_box(v_res_1048_);
return v_r_1049_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0___redArg(lean_object* v_x_1050_, lean_object* v_x_1051_){
_start:
{
uint64_t v___y_1053_; 
if (lean_obj_tag(v_x_1051_) == 0)
{
uint64_t v___x_1056_; 
v___x_1056_ = 1723ULL;
v___y_1053_ = v___x_1056_;
goto v___jp_1052_;
}
else
{
uint64_t v_hash_1057_; 
v_hash_1057_ = lean_ctor_get_uint64(v_x_1051_, sizeof(void*)*2);
v___y_1053_ = v_hash_1057_;
goto v___jp_1052_;
}
v___jp_1052_:
{
size_t v___x_1054_; uint8_t v___x_1055_; 
v___x_1054_ = lean_uint64_to_usize(v___y_1053_);
v___x_1055_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0___redArg(v_x_1050_, v___x_1054_, v_x_1051_);
return v___x_1055_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0___redArg___boxed(lean_object* v_x_1058_, lean_object* v_x_1059_){
_start:
{
uint8_t v_res_1060_; lean_object* v_r_1061_; 
v_res_1060_ = l_Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0___redArg(v_x_1058_, v_x_1059_);
lean_dec(v_x_1059_);
lean_dec_ref(v_x_1058_);
v_r_1061_ = lean_box(v_res_1060_);
return v_r_1061_;
}
}
static lean_object* _init_l_Lean_registerStructure___closed__0(void){
_start:
{
lean_object* v___x_1062_; lean_object* v___x_1063_; lean_object* v___x_1064_; 
v___x_1062_ = l_Lean_instInhabitedStructureState_default;
v___x_1063_ = lean_box(0);
v___x_1064_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1064_, 0, v___x_1063_);
lean_ctor_set(v___x_1064_, 1, v___x_1062_);
return v___x_1064_;
}
}
static lean_object* _init_l_Lean_registerStructure___closed__1(void){
_start:
{
lean_object* v___x_1065_; lean_object* v___x_1066_; 
v___x_1065_ = lean_obj_once(&l_Lean_registerStructure___closed__0, &l_Lean_registerStructure___closed__0_once, _init_l_Lean_registerStructure___closed__0);
v___x_1066_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1065_);
return v___x_1066_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerStructure(lean_object* v_env_1073_, lean_object* v_e_1074_){
_start:
{
lean_object* v___x_1075_; lean_object* v_toEnvExtension_1076_; lean_object* v_addEntryFn_1077_; lean_object* v_asyncMode_1078_; uint8_t v_logWrites_1079_; lean_object* v___x_1080_; uint8_t v___x_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v_state_1084_; lean_object* v_snd_1085_; lean_object* v_structName_1086_; lean_object* v_fields_1087_; uint8_t v___x_1088_; 
v___x_1075_ = l___private_Lean_Structure_0__Lean_structureExt;
v_toEnvExtension_1076_ = lean_ctor_get(v___x_1075_, 0);
v_addEntryFn_1077_ = lean_ctor_get(v___x_1075_, 3);
v_asyncMode_1078_ = lean_ctor_get(v_toEnvExtension_1076_, 2);
v_logWrites_1079_ = lean_ctor_get_uint8(v_toEnvExtension_1076_, sizeof(void*)*6);
v___x_1080_ = lean_box(0);
v___x_1081_ = 0;
v___x_1082_ = lean_obj_once(&l_Lean_registerStructure___closed__1, &l_Lean_registerStructure___closed__1_once, _init_l_Lean_registerStructure___closed__1);
v___x_1083_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1082_, v_toEnvExtension_1076_, v_env_1073_, v_asyncMode_1078_, v___x_1080_, v___x_1081_);
v_state_1084_ = lean_ctor_get(v___x_1083_, 1);
lean_inc(v_state_1084_);
lean_dec(v___x_1083_);
v_snd_1085_ = lean_ctor_get(v_state_1084_, 1);
lean_inc(v_snd_1085_);
lean_dec(v_state_1084_);
v_structName_1086_ = lean_ctor_get(v_e_1074_, 0);
lean_inc(v_structName_1086_);
v_fields_1087_ = lean_ctor_get(v_e_1074_, 1);
lean_inc_ref(v_fields_1087_);
lean_dec_ref(v_e_1074_);
v___x_1088_ = l_Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0___redArg(v_snd_1085_, v_structName_1086_);
lean_dec(v_snd_1085_);
if (v___x_1088_ == 0)
{
size_t v_sz_1089_; size_t v___x_1090_; lean_object* v___x_1091_; lean_object* v___y_1093_; lean_object* v___x_1101_; lean_object* v___y_1103_; lean_object* v___y_1104_; lean_object* v___x_1106_; uint8_t v___x_1107_; 
v_sz_1089_ = lean_array_size(v_fields_1087_);
v___x_1090_ = ((size_t)0ULL);
lean_inc_ref(v_fields_1087_);
v___x_1091_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_registerStructure_spec__1(v_sz_1089_, v___x_1090_, v_fields_1087_);
v___x_1101_ = lean_array_get_size(v_fields_1087_);
v___x_1106_ = lean_unsigned_to_nat(0u);
v___x_1107_ = lean_nat_dec_eq(v___x_1101_, v___x_1106_);
if (v___x_1107_ == 0)
{
lean_object* v___x_1108_; lean_object* v___x_1109_; lean_object* v___y_1111_; uint8_t v___x_1113_; 
v___x_1108_ = lean_unsigned_to_nat(1u);
v___x_1109_ = lean_nat_sub(v___x_1101_, v___x_1108_);
v___x_1113_ = lean_nat_dec_le(v___x_1106_, v___x_1109_);
if (v___x_1113_ == 0)
{
lean_inc(v___x_1109_);
v___y_1111_ = v___x_1109_;
goto v___jp_1110_;
}
else
{
v___y_1111_ = v___x_1106_;
goto v___jp_1110_;
}
v___jp_1110_:
{
uint8_t v___x_1112_; 
v___x_1112_ = lean_nat_dec_le(v___y_1111_, v___x_1109_);
if (v___x_1112_ == 0)
{
lean_dec(v___x_1109_);
lean_inc(v___y_1111_);
v___y_1103_ = v___y_1111_;
v___y_1104_ = v___y_1111_;
goto v___jp_1102_;
}
else
{
v___y_1103_ = v___y_1111_;
v___y_1104_ = v___x_1109_;
goto v___jp_1102_;
}
}
}
else
{
v___y_1093_ = v_fields_1087_;
goto v___jp_1092_;
}
v___jp_1092_:
{
lean_object* v___x_1094_; lean_object* v___x_1095_; lean_object* v___f_1096_; uint8_t v___x_1097_; 
v___x_1094_ = ((lean_object*)(l_Lean_registerStructure___closed__2));
lean_inc(v_structName_1086_);
v___x_1095_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1095_, 0, v_structName_1086_);
lean_ctor_set(v___x_1095_, 1, v___x_1091_);
lean_ctor_set(v___x_1095_, 2, v___y_1093_);
lean_ctor_set(v___x_1095_, 3, v___x_1094_);
lean_inc(v_addEntryFn_1077_);
v___f_1096_ = lean_alloc_closure((void*)(l_Lean_registerStructure___lam__0), 3, 2);
lean_closure_set(v___f_1096_, 0, v_addEntryFn_1077_);
lean_closure_set(v___f_1096_, 1, v___x_1095_);
v___x_1097_ = 1;
if (v_logWrites_1079_ == 0)
{
lean_object* v___x_1098_; 
lean_dec(v_structName_1086_);
lean_inc_ref(v_toEnvExtension_1076_);
v___x_1098_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1076_, v_env_1073_, v___f_1096_, v_asyncMode_1078_, v___x_1080_, v___x_1097_);
return v___x_1098_;
}
else
{
lean_object* v___x_1099_; lean_object* v___x_1100_; 
v___x_1099_ = l_Lean_Environment_logDeclChange(v_env_1073_, v_structName_1086_);
lean_inc_ref(v_toEnvExtension_1076_);
v___x_1100_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1076_, v___x_1099_, v___f_1096_, v_asyncMode_1078_, v___x_1080_, v___x_1097_);
return v___x_1100_;
}
}
v___jp_1102_:
{
lean_object* v___x_1105_; 
v___x_1105_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerStructure_spec__2___redArg(v___x_1101_, v_fields_1087_, v___y_1103_, v___y_1104_);
lean_dec(v___y_1104_);
v___y_1093_ = v___x_1105_;
goto v___jp_1092_;
}
}
else
{
lean_object* v___x_1114_; lean_object* v___x_1115_; lean_object* v___x_1116_; lean_object* v___x_1117_; lean_object* v___x_1118_; lean_object* v___x_1119_; lean_object* v___x_1120_; lean_object* v___x_1121_; lean_object* v___x_1122_; lean_object* v___x_1123_; lean_object* v___x_1124_; 
lean_dec_ref(v_fields_1087_);
v___x_1114_ = ((lean_object*)(l_Lean_registerStructure___closed__3));
v___x_1115_ = ((lean_object*)(l_Lean_registerStructure___closed__4));
v___x_1116_ = lean_unsigned_to_nat(116u);
v___x_1117_ = lean_unsigned_to_nat(4u);
v___x_1118_ = ((lean_object*)(l_Lean_registerStructure___closed__5));
v___x_1119_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_structName_1086_, v___x_1088_);
v___x_1120_ = lean_string_append(v___x_1118_, v___x_1119_);
lean_dec_ref(v___x_1119_);
v___x_1121_ = ((lean_object*)(l_Lean_registerStructure___closed__6));
v___x_1122_ = lean_string_append(v___x_1120_, v___x_1121_);
v___x_1123_ = l_mkPanicMessageWithDecl(v___x_1114_, v___x_1115_, v___x_1116_, v___x_1117_, v___x_1122_);
lean_dec_ref(v___x_1122_);
v___x_1124_ = lean_panic_fn_borrowed(v_env_1073_, v___x_1123_);
lean_dec_ref(v_env_1073_);
return v___x_1124_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0(lean_object* v_00_u03b2_1125_, lean_object* v_x_1126_, lean_object* v_x_1127_){
_start:
{
uint8_t v___x_1128_; 
v___x_1128_ = l_Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0___redArg(v_x_1126_, v_x_1127_);
return v___x_1128_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0___boxed(lean_object* v_00_u03b2_1129_, lean_object* v_x_1130_, lean_object* v_x_1131_){
_start:
{
uint8_t v_res_1132_; lean_object* v_r_1133_; 
v_res_1132_ = l_Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0(v_00_u03b2_1129_, v_x_1130_, v_x_1131_);
lean_dec(v_x_1131_);
lean_dec_ref(v_x_1130_);
v_r_1133_ = lean_box(v_res_1132_);
return v_r_1133_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerStructure_spec__2(lean_object* v_n_1134_, lean_object* v_as_1135_, lean_object* v_lo_1136_, lean_object* v_hi_1137_, lean_object* v_w_1138_, lean_object* v_hlo_1139_, lean_object* v_hhi_1140_){
_start:
{
lean_object* v___x_1141_; 
v___x_1141_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerStructure_spec__2___redArg(v_n_1134_, v_as_1135_, v_lo_1136_, v_hi_1137_);
return v___x_1141_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerStructure_spec__2___boxed(lean_object* v_n_1142_, lean_object* v_as_1143_, lean_object* v_lo_1144_, lean_object* v_hi_1145_, lean_object* v_w_1146_, lean_object* v_hlo_1147_, lean_object* v_hhi_1148_){
_start:
{
lean_object* v_res_1149_; 
v_res_1149_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerStructure_spec__2(v_n_1142_, v_as_1143_, v_lo_1144_, v_hi_1145_, v_w_1146_, v_hlo_1147_, v_hhi_1148_);
lean_dec(v_hi_1145_);
lean_dec(v_n_1142_);
return v_res_1149_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0(lean_object* v_00_u03b2_1150_, lean_object* v_x_1151_, size_t v_x_1152_, lean_object* v_x_1153_){
_start:
{
uint8_t v___x_1154_; 
v___x_1154_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0___redArg(v_x_1151_, v_x_1152_, v_x_1153_);
return v___x_1154_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1155_, lean_object* v_x_1156_, lean_object* v_x_1157_, lean_object* v_x_1158_){
_start:
{
size_t v_x_776__boxed_1159_; uint8_t v_res_1160_; lean_object* v_r_1161_; 
v_x_776__boxed_1159_ = lean_unbox_usize(v_x_1157_);
lean_dec(v_x_1157_);
v_res_1160_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0(v_00_u03b2_1155_, v_x_1156_, v_x_776__boxed_1159_, v_x_1158_);
lean_dec(v_x_1158_);
lean_dec_ref(v_x_1156_);
v_r_1161_ = lean_box(v_res_1160_);
return v_r_1161_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerStructure_spec__2_spec__3(lean_object* v_n_1162_, lean_object* v_lo_1163_, lean_object* v_hi_1164_, lean_object* v_hhi_1165_, lean_object* v_pivot_1166_, lean_object* v_as_1167_, lean_object* v_i_1168_, lean_object* v_k_1169_, lean_object* v_ilo_1170_, lean_object* v_ik_1171_, lean_object* v_w_1172_){
_start:
{
lean_object* v___x_1173_; 
v___x_1173_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerStructure_spec__2_spec__3___redArg(v_hi_1164_, v_pivot_1166_, v_as_1167_, v_i_1168_, v_k_1169_);
return v___x_1173_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerStructure_spec__2_spec__3___boxed(lean_object* v_n_1174_, lean_object* v_lo_1175_, lean_object* v_hi_1176_, lean_object* v_hhi_1177_, lean_object* v_pivot_1178_, lean_object* v_as_1179_, lean_object* v_i_1180_, lean_object* v_k_1181_, lean_object* v_ilo_1182_, lean_object* v_ik_1183_, lean_object* v_w_1184_){
_start:
{
lean_object* v_res_1185_; 
v_res_1185_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerStructure_spec__2_spec__3(v_n_1174_, v_lo_1175_, v_hi_1176_, v_hhi_1177_, v_pivot_1178_, v_as_1179_, v_i_1180_, v_k_1181_, v_ilo_1182_, v_ik_1183_, v_w_1184_);
lean_dec_ref(v_pivot_1178_);
lean_dec(v_hi_1176_);
lean_dec(v_lo_1175_);
lean_dec(v_n_1174_);
return v_res_1185_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_1186_, lean_object* v_keys_1187_, lean_object* v_vals_1188_, lean_object* v_heq_1189_, lean_object* v_i_1190_, lean_object* v_k_1191_){
_start:
{
uint8_t v___x_1192_; 
v___x_1192_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0_spec__2___redArg(v_keys_1187_, v_i_1190_, v_k_1191_);
return v___x_1192_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_1193_, lean_object* v_keys_1194_, lean_object* v_vals_1195_, lean_object* v_heq_1196_, lean_object* v_i_1197_, lean_object* v_k_1198_){
_start:
{
uint8_t v_res_1199_; lean_object* v_r_1200_; 
v_res_1199_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0_spec__2(v_00_u03b2_1193_, v_keys_1194_, v_vals_1195_, v_heq_1196_, v_i_1197_, v_k_1198_);
lean_dec(v_k_1198_);
lean_dec_ref(v_vals_1195_);
lean_dec_ref(v_keys_1194_);
v_r_1200_ = lean_box(v_res_1199_);
return v_r_1200_;
}
}
LEAN_EXPORT lean_object* l_Lean_setStructureParents___redArg___lam__1(lean_object* v_val_1201_, lean_object* v_parentInfo_1202_, lean_object* v_addEntryFn_1203_, uint8_t v_logWrites_1204_, lean_object* v_toEnvExtension_1205_, lean_object* v_asyncMode_1206_, lean_object* v___x_1207_, lean_object* v_structName_1208_, lean_object* v_x_1209_){
_start:
{
lean_object* v_structName_1210_; lean_object* v_fieldNames_1211_; lean_object* v_fieldInfo_1212_; lean_object* v___x_1214_; uint8_t v_isShared_1215_; uint8_t v_isSharedCheck_1224_; 
v_structName_1210_ = lean_ctor_get(v_val_1201_, 0);
v_fieldNames_1211_ = lean_ctor_get(v_val_1201_, 1);
v_fieldInfo_1212_ = lean_ctor_get(v_val_1201_, 2);
v_isSharedCheck_1224_ = !lean_is_exclusive(v_val_1201_);
if (v_isSharedCheck_1224_ == 0)
{
lean_object* v_unused_1225_; 
v_unused_1225_ = lean_ctor_get(v_val_1201_, 3);
lean_dec(v_unused_1225_);
v___x_1214_ = v_val_1201_;
v_isShared_1215_ = v_isSharedCheck_1224_;
goto v_resetjp_1213_;
}
else
{
lean_inc(v_fieldInfo_1212_);
lean_inc(v_fieldNames_1211_);
lean_inc(v_structName_1210_);
lean_dec(v_val_1201_);
v___x_1214_ = lean_box(0);
v_isShared_1215_ = v_isSharedCheck_1224_;
goto v_resetjp_1213_;
}
v_resetjp_1213_:
{
lean_object* v___x_1217_; 
if (v_isShared_1215_ == 0)
{
lean_ctor_set(v___x_1214_, 3, v_parentInfo_1202_);
v___x_1217_ = v___x_1214_;
goto v_reusejp_1216_;
}
else
{
lean_object* v_reuseFailAlloc_1223_; 
v_reuseFailAlloc_1223_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1223_, 0, v_structName_1210_);
lean_ctor_set(v_reuseFailAlloc_1223_, 1, v_fieldNames_1211_);
lean_ctor_set(v_reuseFailAlloc_1223_, 2, v_fieldInfo_1212_);
lean_ctor_set(v_reuseFailAlloc_1223_, 3, v_parentInfo_1202_);
v___x_1217_ = v_reuseFailAlloc_1223_;
goto v_reusejp_1216_;
}
v_reusejp_1216_:
{
lean_object* v___f_1218_; uint8_t v___x_1219_; 
v___f_1218_ = lean_alloc_closure((void*)(l_Lean_registerStructure___lam__0), 3, 2);
lean_closure_set(v___f_1218_, 0, v_addEntryFn_1203_);
lean_closure_set(v___f_1218_, 1, v___x_1217_);
v___x_1219_ = 1;
if (v_logWrites_1204_ == 0)
{
lean_object* v___x_1220_; 
lean_dec(v_structName_1208_);
v___x_1220_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1205_, v_x_1209_, v___f_1218_, v_asyncMode_1206_, v___x_1207_, v___x_1219_);
return v___x_1220_;
}
else
{
lean_object* v___x_1221_; lean_object* v___x_1222_; 
v___x_1221_ = l_Lean_Environment_logDeclChange(v_x_1209_, v_structName_1208_);
v___x_1222_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1205_, v___x_1221_, v___f_1218_, v_asyncMode_1206_, v___x_1207_, v___x_1219_);
return v___x_1222_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setStructureParents___redArg___lam__1___boxed(lean_object* v_val_1226_, lean_object* v_parentInfo_1227_, lean_object* v_addEntryFn_1228_, lean_object* v_logWrites_1229_, lean_object* v_toEnvExtension_1230_, lean_object* v_asyncMode_1231_, lean_object* v___x_1232_, lean_object* v_structName_1233_, lean_object* v_x_1234_){
_start:
{
uint8_t v_logWrites_boxed_1235_; lean_object* v_res_1236_; 
v_logWrites_boxed_1235_ = lean_unbox(v_logWrites_1229_);
v_res_1236_ = l_Lean_setStructureParents___redArg___lam__1(v_val_1226_, v_parentInfo_1227_, v_addEntryFn_1228_, v_logWrites_boxed_1235_, v_toEnvExtension_1230_, v_asyncMode_1231_, v___x_1232_, v_structName_1233_, v_x_1234_);
lean_dec(v_asyncMode_1231_);
return v_res_1236_;
}
}
static lean_object* _init_l_Lean_setStructureParents___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1238_; lean_object* v___x_1239_; 
v___x_1238_ = ((lean_object*)(l_Lean_setStructureParents___redArg___lam__0___closed__0));
v___x_1239_ = l_Lean_stringToMessageData(v___x_1238_);
return v___x_1239_;
}
}
static lean_object* _init_l_Lean_setStructureParents___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_1241_; lean_object* v___x_1242_; 
v___x_1241_ = ((lean_object*)(l_Lean_setStructureParents___redArg___lam__0___closed__2));
v___x_1242_ = l_Lean_stringToMessageData(v___x_1241_);
return v___x_1242_;
}
}
LEAN_EXPORT lean_object* l_Lean_setStructureParents___redArg___lam__0(lean_object* v___x_1243_, lean_object* v___x_1244_, lean_object* v___x_1245_, lean_object* v_structName_1246_, lean_object* v_parentInfo_1247_, lean_object* v_modifyEnv_1248_, lean_object* v_inst_1249_, lean_object* v_inst_1250_, lean_object* v_____do__lift_1251_){
_start:
{
lean_object* v___x_1252_; lean_object* v_toEnvExtension_1253_; lean_object* v_addEntryFn_1254_; lean_object* v_asyncMode_1255_; uint8_t v_logWrites_1256_; lean_object* v___x_1257_; uint8_t v___x_1258_; lean_object* v___x_1259_; lean_object* v___x_1260_; lean_object* v_state_1261_; lean_object* v___x_1263_; uint8_t v_isShared_1264_; uint8_t v_isSharedCheck_1286_; 
v___x_1252_ = l___private_Lean_Structure_0__Lean_structureExt;
v_toEnvExtension_1253_ = lean_ctor_get(v___x_1252_, 0);
v_addEntryFn_1254_ = lean_ctor_get(v___x_1252_, 3);
v_asyncMode_1255_ = lean_ctor_get(v_toEnvExtension_1253_, 2);
v_logWrites_1256_ = lean_ctor_get_uint8(v_toEnvExtension_1253_, sizeof(void*)*6);
v___x_1257_ = lean_box(0);
v___x_1258_ = 0;
v___x_1259_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1243_);
v___x_1260_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1259_, v_toEnvExtension_1253_, v_____do__lift_1251_, v_asyncMode_1255_, v___x_1257_, v___x_1258_);
lean_dec_ref(v___x_1259_);
v_state_1261_ = lean_ctor_get(v___x_1260_, 1);
v_isSharedCheck_1286_ = !lean_is_exclusive(v___x_1260_);
if (v_isSharedCheck_1286_ == 0)
{
lean_object* v_unused_1287_; 
v_unused_1287_ = lean_ctor_get(v___x_1260_, 0);
lean_dec(v_unused_1287_);
v___x_1263_ = v___x_1260_;
v_isShared_1264_ = v_isSharedCheck_1286_;
goto v_resetjp_1262_;
}
else
{
lean_inc(v_state_1261_);
lean_dec(v___x_1260_);
v___x_1263_ = lean_box(0);
v_isShared_1264_ = v_isSharedCheck_1286_;
goto v_resetjp_1262_;
}
v_resetjp_1262_:
{
lean_object* v_snd_1265_; lean_object* v___x_1267_; uint8_t v_isShared_1268_; uint8_t v_isSharedCheck_1284_; 
v_snd_1265_ = lean_ctor_get(v_state_1261_, 1);
v_isSharedCheck_1284_ = !lean_is_exclusive(v_state_1261_);
if (v_isSharedCheck_1284_ == 0)
{
lean_object* v_unused_1285_; 
v_unused_1285_ = lean_ctor_get(v_state_1261_, 0);
lean_dec(v_unused_1285_);
v___x_1267_ = v_state_1261_;
v_isShared_1268_ = v_isSharedCheck_1284_;
goto v_resetjp_1266_;
}
else
{
lean_inc(v_snd_1265_);
lean_dec(v_state_1261_);
v___x_1267_ = lean_box(0);
v_isShared_1268_ = v_isSharedCheck_1284_;
goto v_resetjp_1266_;
}
v_resetjp_1266_:
{
lean_object* v___x_1269_; 
lean_inc(v_structName_1246_);
v___x_1269_ = l_Lean_PersistentHashMap_find_x3f___redArg(v___x_1244_, v___x_1245_, v_snd_1265_, v_structName_1246_);
lean_dec(v_snd_1265_);
if (lean_obj_tag(v___x_1269_) == 1)
{
lean_object* v_val_1270_; lean_object* v___x_1271_; lean_object* v___f_1272_; lean_object* v___x_1273_; 
lean_del_object(v___x_1267_);
lean_del_object(v___x_1263_);
lean_dec_ref(v_inst_1250_);
lean_dec_ref(v_inst_1249_);
v_val_1270_ = lean_ctor_get(v___x_1269_, 0);
lean_inc(v_val_1270_);
lean_dec_ref_known(v___x_1269_, 1);
v___x_1271_ = lean_box(v_logWrites_1256_);
lean_inc(v_asyncMode_1255_);
lean_inc_ref(v_toEnvExtension_1253_);
lean_inc(v_addEntryFn_1254_);
v___f_1272_ = lean_alloc_closure((void*)(l_Lean_setStructureParents___redArg___lam__1___boxed), 9, 8);
lean_closure_set(v___f_1272_, 0, v_val_1270_);
lean_closure_set(v___f_1272_, 1, v_parentInfo_1247_);
lean_closure_set(v___f_1272_, 2, v_addEntryFn_1254_);
lean_closure_set(v___f_1272_, 3, v___x_1271_);
lean_closure_set(v___f_1272_, 4, v_toEnvExtension_1253_);
lean_closure_set(v___f_1272_, 5, v_asyncMode_1255_);
lean_closure_set(v___f_1272_, 6, v___x_1257_);
lean_closure_set(v___f_1272_, 7, v_structName_1246_);
v___x_1273_ = lean_apply_1(v_modifyEnv_1248_, v___f_1272_);
return v___x_1273_;
}
else
{
lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1277_; 
lean_dec(v___x_1269_);
lean_dec(v_modifyEnv_1248_);
lean_dec_ref(v_parentInfo_1247_);
v___x_1274_ = lean_obj_once(&l_Lean_setStructureParents___redArg___lam__0___closed__1, &l_Lean_setStructureParents___redArg___lam__0___closed__1_once, _init_l_Lean_setStructureParents___redArg___lam__0___closed__1);
v___x_1275_ = l_Lean_MessageData_ofName(v_structName_1246_);
if (v_isShared_1268_ == 0)
{
lean_ctor_set_tag(v___x_1267_, 7);
lean_ctor_set(v___x_1267_, 1, v___x_1275_);
lean_ctor_set(v___x_1267_, 0, v___x_1274_);
v___x_1277_ = v___x_1267_;
goto v_reusejp_1276_;
}
else
{
lean_object* v_reuseFailAlloc_1283_; 
v_reuseFailAlloc_1283_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1283_, 0, v___x_1274_);
lean_ctor_set(v_reuseFailAlloc_1283_, 1, v___x_1275_);
v___x_1277_ = v_reuseFailAlloc_1283_;
goto v_reusejp_1276_;
}
v_reusejp_1276_:
{
lean_object* v___x_1278_; lean_object* v___x_1280_; 
v___x_1278_ = lean_obj_once(&l_Lean_setStructureParents___redArg___lam__0___closed__3, &l_Lean_setStructureParents___redArg___lam__0___closed__3_once, _init_l_Lean_setStructureParents___redArg___lam__0___closed__3);
if (v_isShared_1264_ == 0)
{
lean_ctor_set_tag(v___x_1263_, 7);
lean_ctor_set(v___x_1263_, 1, v___x_1278_);
lean_ctor_set(v___x_1263_, 0, v___x_1277_);
v___x_1280_ = v___x_1263_;
goto v_reusejp_1279_;
}
else
{
lean_object* v_reuseFailAlloc_1282_; 
v_reuseFailAlloc_1282_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1282_, 0, v___x_1277_);
lean_ctor_set(v_reuseFailAlloc_1282_, 1, v___x_1278_);
v___x_1280_ = v_reuseFailAlloc_1282_;
goto v_reusejp_1279_;
}
v_reusejp_1279_:
{
lean_object* v___x_1281_; 
v___x_1281_ = l_Lean_throwError___redArg(v_inst_1249_, v_inst_1250_, v___x_1280_);
return v___x_1281_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setStructureParents___redArg___lam__0___boxed(lean_object* v___x_1288_, lean_object* v___x_1289_, lean_object* v___x_1290_, lean_object* v_structName_1291_, lean_object* v_parentInfo_1292_, lean_object* v_modifyEnv_1293_, lean_object* v_inst_1294_, lean_object* v_inst_1295_, lean_object* v_____do__lift_1296_){
_start:
{
lean_object* v_res_1297_; 
v_res_1297_ = l_Lean_setStructureParents___redArg___lam__0(v___x_1288_, v___x_1289_, v___x_1290_, v_structName_1291_, v_parentInfo_1292_, v_modifyEnv_1293_, v_inst_1294_, v_inst_1295_, v_____do__lift_1296_);
lean_dec_ref(v_____do__lift_1296_);
return v_res_1297_;
}
}
LEAN_EXPORT lean_object* l_Lean_setStructureParents___redArg(lean_object* v_inst_1300_, lean_object* v_inst_1301_, lean_object* v_inst_1302_, lean_object* v_structName_1303_, lean_object* v_parentInfo_1304_){
_start:
{
lean_object* v_toBind_1305_; lean_object* v_getEnv_1306_; lean_object* v_modifyEnv_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; lean_object* v___f_1311_; lean_object* v___x_1312_; 
v_toBind_1305_ = lean_ctor_get(v_inst_1300_, 1);
lean_inc(v_toBind_1305_);
v_getEnv_1306_ = lean_ctor_get(v_inst_1301_, 0);
lean_inc(v_getEnv_1306_);
v_modifyEnv_1307_ = lean_ctor_get(v_inst_1301_, 1);
lean_inc(v_modifyEnv_1307_);
lean_dec_ref(v_inst_1301_);
v___x_1308_ = ((lean_object*)(l_Lean_setStructureParents___redArg___closed__0));
v___x_1309_ = ((lean_object*)(l_Lean_setStructureParents___redArg___closed__1));
v___x_1310_ = lean_obj_once(&l_Lean_registerStructure___closed__0, &l_Lean_registerStructure___closed__0_once, _init_l_Lean_registerStructure___closed__0);
v___f_1311_ = lean_alloc_closure((void*)(l_Lean_setStructureParents___redArg___lam__0___boxed), 9, 8);
lean_closure_set(v___f_1311_, 0, v___x_1310_);
lean_closure_set(v___f_1311_, 1, v___x_1308_);
lean_closure_set(v___f_1311_, 2, v___x_1309_);
lean_closure_set(v___f_1311_, 3, v_structName_1303_);
lean_closure_set(v___f_1311_, 4, v_parentInfo_1304_);
lean_closure_set(v___f_1311_, 5, v_modifyEnv_1307_);
lean_closure_set(v___f_1311_, 6, v_inst_1300_);
lean_closure_set(v___f_1311_, 7, v_inst_1302_);
v___x_1312_ = lean_apply_4(v_toBind_1305_, lean_box(0), lean_box(0), v_getEnv_1306_, v___f_1311_);
return v___x_1312_;
}
}
LEAN_EXPORT lean_object* l_Lean_setStructureParents(lean_object* v_m_1313_, lean_object* v_inst_1314_, lean_object* v_inst_1315_, lean_object* v_inst_1316_, lean_object* v_structName_1317_, lean_object* v_parentInfo_1318_){
_start:
{
lean_object* v___x_1319_; 
v___x_1319_ = l_Lean_setStructureParents___redArg(v_inst_1314_, v_inst_1315_, v_inst_1316_, v_structName_1317_, v_parentInfo_1318_);
return v___x_1319_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_getStructureInfo_x3f_spec__1___redArg(lean_object* v_as_1320_, lean_object* v_k_1321_, lean_object* v_x_1322_, lean_object* v_x_1323_){
_start:
{
lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v_m_1326_; lean_object* v_a_1327_; uint8_t v___x_1328_; 
v___x_1324_ = lean_nat_add(v_x_1322_, v_x_1323_);
v___x_1325_ = lean_unsigned_to_nat(1u);
v_m_1326_ = lean_nat_shiftr(v___x_1324_, v___x_1325_);
lean_dec(v___x_1324_);
v_a_1327_ = lean_array_fget_borrowed(v_as_1320_, v_m_1326_);
v___x_1328_ = l_Lean_StructureInfo_lt(v_a_1327_, v_k_1321_);
if (v___x_1328_ == 0)
{
uint8_t v___x_1329_; 
lean_dec(v_x_1323_);
v___x_1329_ = l_Lean_StructureInfo_lt(v_k_1321_, v_a_1327_);
if (v___x_1329_ == 0)
{
lean_object* v___x_1330_; 
lean_dec(v_m_1326_);
lean_dec(v_x_1322_);
lean_inc(v_a_1327_);
v___x_1330_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1330_, 0, v_a_1327_);
return v___x_1330_;
}
else
{
lean_object* v___x_1331_; uint8_t v___x_1332_; 
v___x_1331_ = lean_unsigned_to_nat(0u);
v___x_1332_ = lean_nat_dec_eq(v_m_1326_, v___x_1331_);
if (v___x_1332_ == 0)
{
lean_object* v___x_1333_; uint8_t v___x_1334_; 
v___x_1333_ = lean_nat_sub(v_m_1326_, v___x_1325_);
lean_dec(v_m_1326_);
v___x_1334_ = lean_nat_dec_lt(v___x_1333_, v_x_1322_);
if (v___x_1334_ == 0)
{
v_x_1323_ = v___x_1333_;
goto _start;
}
else
{
lean_object* v___x_1336_; 
lean_dec(v___x_1333_);
lean_dec(v_x_1322_);
v___x_1336_ = lean_box(0);
return v___x_1336_;
}
}
else
{
lean_object* v___x_1337_; 
lean_dec(v_m_1326_);
lean_dec(v_x_1322_);
v___x_1337_ = lean_box(0);
return v___x_1337_;
}
}
}
else
{
uint8_t v___x_1338_; 
lean_dec(v_x_1322_);
v___x_1338_ = lean_nat_dec_lt(v_m_1326_, v_x_1323_);
if (v___x_1338_ == 0)
{
lean_object* v___x_1339_; 
lean_dec(v_m_1326_);
lean_dec(v_x_1323_);
v___x_1339_ = lean_box(0);
return v___x_1339_;
}
else
{
lean_object* v___x_1340_; 
v___x_1340_ = lean_nat_add(v_m_1326_, v___x_1325_);
lean_dec(v_m_1326_);
v_x_1322_ = v___x_1340_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_getStructureInfo_x3f_spec__1___redArg___boxed(lean_object* v_as_1342_, lean_object* v_k_1343_, lean_object* v_x_1344_, lean_object* v_x_1345_){
_start:
{
lean_object* v_res_1346_; 
v_res_1346_ = l_Array_binSearchAux___at___00Lean_getStructureInfo_x3f_spec__1___redArg(v_as_1342_, v_k_1343_, v_x_1344_, v_x_1345_);
lean_dec_ref(v_k_1343_);
lean_dec_ref(v_as_1342_);
return v_res_1346_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_1347_, lean_object* v_vals_1348_, lean_object* v_i_1349_, lean_object* v_k_1350_){
_start:
{
lean_object* v___x_1351_; uint8_t v___x_1352_; 
v___x_1351_ = lean_array_get_size(v_keys_1347_);
v___x_1352_ = lean_nat_dec_lt(v_i_1349_, v___x_1351_);
if (v___x_1352_ == 0)
{
lean_object* v___x_1353_; 
lean_dec(v_i_1349_);
v___x_1353_ = lean_box(0);
return v___x_1353_;
}
else
{
lean_object* v_k_x27_1354_; uint8_t v___x_1355_; 
v_k_x27_1354_ = lean_array_fget_borrowed(v_keys_1347_, v_i_1349_);
v___x_1355_ = lean_name_eq(v_k_1350_, v_k_x27_1354_);
if (v___x_1355_ == 0)
{
lean_object* v___x_1356_; lean_object* v___x_1357_; 
v___x_1356_ = lean_unsigned_to_nat(1u);
v___x_1357_ = lean_nat_add(v_i_1349_, v___x_1356_);
lean_dec(v_i_1349_);
v_i_1349_ = v___x_1357_;
goto _start;
}
else
{
lean_object* v___x_1359_; lean_object* v___x_1360_; 
v___x_1359_ = lean_array_fget_borrowed(v_vals_1348_, v_i_1349_);
lean_dec(v_i_1349_);
lean_inc(v___x_1359_);
v___x_1360_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1360_, 0, v___x_1359_);
return v___x_1360_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_1361_, lean_object* v_vals_1362_, lean_object* v_i_1363_, lean_object* v_k_1364_){
_start:
{
lean_object* v_res_1365_; 
v_res_1365_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0_spec__1___redArg(v_keys_1361_, v_vals_1362_, v_i_1363_, v_k_1364_);
lean_dec(v_k_1364_);
lean_dec_ref(v_vals_1362_);
lean_dec_ref(v_keys_1361_);
return v_res_1365_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0___redArg(lean_object* v_x_1366_, size_t v_x_1367_, lean_object* v_x_1368_){
_start:
{
if (lean_ptr_tag(v_x_1366_) == 0)
{
lean_object* v_es_1369_; lean_object* v___x_1370_; size_t v___x_1371_; size_t v___x_1372_; lean_object* v_j_1373_; lean_object* v___x_1374_; 
v_es_1369_ = lean_ctor_get(v_x_1366_, 0);
v___x_1370_ = lean_box(2);
v___x_1371_ = ((size_t)31ULL);
v___x_1372_ = lean_usize_land(v_x_1367_, v___x_1371_);
v_j_1373_ = lean_usize_to_nat(v___x_1372_);
v___x_1374_ = lean_array_get_borrowed(v___x_1370_, v_es_1369_, v_j_1373_);
lean_dec(v_j_1373_);
switch(lean_obj_tag(v___x_1374_))
{
case 0:
{
lean_object* v_key_1375_; lean_object* v_val_1376_; uint8_t v___x_1377_; 
v_key_1375_ = lean_ctor_get(v___x_1374_, 0);
v_val_1376_ = lean_ctor_get(v___x_1374_, 1);
v___x_1377_ = lean_name_eq(v_x_1368_, v_key_1375_);
if (v___x_1377_ == 0)
{
lean_object* v___x_1378_; 
v___x_1378_ = lean_box(0);
return v___x_1378_;
}
else
{
lean_object* v___x_1379_; 
lean_inc(v_val_1376_);
v___x_1379_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1379_, 0, v_val_1376_);
return v___x_1379_;
}
}
case 1:
{
lean_object* v_node_1380_; size_t v___x_1381_; size_t v___x_1382_; 
v_node_1380_ = lean_ctor_get(v___x_1374_, 0);
v___x_1381_ = ((size_t)5ULL);
v___x_1382_ = lean_usize_shift_right(v_x_1367_, v___x_1381_);
v_x_1366_ = v_node_1380_;
v_x_1367_ = v___x_1382_;
goto _start;
}
default: 
{
lean_object* v___x_1384_; 
v___x_1384_ = lean_box(0);
return v___x_1384_;
}
}
}
else
{
lean_object* v_ks_1385_; lean_object* v_vs_1386_; lean_object* v___x_1387_; lean_object* v___x_1388_; 
v_ks_1385_ = lean_ctor_get(v_x_1366_, 0);
v_vs_1386_ = lean_ctor_get(v_x_1366_, 1);
v___x_1387_ = lean_unsigned_to_nat(0u);
v___x_1388_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0_spec__1___redArg(v_ks_1385_, v_vs_1386_, v___x_1387_, v_x_1368_);
return v___x_1388_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_1389_, lean_object* v_x_1390_, lean_object* v_x_1391_){
_start:
{
size_t v_x_404__boxed_1392_; lean_object* v_res_1393_; 
v_x_404__boxed_1392_ = lean_unbox_usize(v_x_1390_);
lean_dec(v_x_1390_);
v_res_1393_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0___redArg(v_x_1389_, v_x_404__boxed_1392_, v_x_1391_);
lean_dec(v_x_1391_);
lean_dec_ref(v_x_1389_);
return v_res_1393_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0___redArg(lean_object* v_x_1394_, lean_object* v_x_1395_){
_start:
{
uint64_t v___y_1397_; 
if (lean_obj_tag(v_x_1395_) == 0)
{
uint64_t v___x_1400_; 
v___x_1400_ = 1723ULL;
v___y_1397_ = v___x_1400_;
goto v___jp_1396_;
}
else
{
uint64_t v_hash_1401_; 
v_hash_1401_ = lean_ctor_get_uint64(v_x_1395_, sizeof(void*)*2);
v___y_1397_ = v_hash_1401_;
goto v___jp_1396_;
}
v___jp_1396_:
{
size_t v___x_1398_; lean_object* v___x_1399_; 
v___x_1398_ = lean_uint64_to_usize(v___y_1397_);
v___x_1399_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0___redArg(v_x_1394_, v___x_1398_, v_x_1395_);
return v___x_1399_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0___redArg___boxed(lean_object* v_x_1402_, lean_object* v_x_1403_){
_start:
{
lean_object* v_res_1404_; 
v_res_1404_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0___redArg(v_x_1402_, v_x_1403_);
lean_dec(v_x_1403_);
lean_dec_ref(v_x_1402_);
return v_res_1404_;
}
}
LEAN_EXPORT lean_object* l_Lean_getStructureInfo_x3f(lean_object* v_env_1405_, lean_object* v_structName_1406_){
_start:
{
lean_object* v___x_1407_; lean_object* v___x_1408_; 
v___x_1407_ = lean_obj_once(&l_Lean_registerStructure___closed__0, &l_Lean_registerStructure___closed__0_once, _init_l_Lean_registerStructure___closed__0);
v___x_1408_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1405_, v_structName_1406_);
if (!lean_is_scalar(v___x_1408_))
{
lean_object* v_val_1419_; lean_object* v___x_1420_; uint8_t v___x_1421_; lean_object* v___x_1422_; lean_object* v___x_1423_; lean_object* v___x_1424_; uint8_t v___x_1425_; 
v_val_1419_ = lean_ctor_get(v___x_1408_, 0);
lean_inc(v_val_1419_);
lean_dec_ref_known(v___x_1408_, 1);
v___x_1420_ = l___private_Lean_Structure_0__Lean_structureExt;
v___x_1421_ = 0;
v___x_1422_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_1407_, v___x_1420_, v_env_1405_, v_val_1419_, v___x_1421_);
lean_dec(v_val_1419_);
v___x_1423_ = lean_unsigned_to_nat(0u);
v___x_1424_ = lean_array_get_size(v___x_1422_);
v___x_1425_ = lean_nat_dec_lt(v___x_1423_, v___x_1424_);
if (v___x_1425_ == 0)
{
lean_object* v___x_1426_; 
lean_dec_ref(v___x_1422_);
lean_dec(v_structName_1406_);
v___x_1426_ = lean_box(0);
return v___x_1426_;
}
else
{
lean_object* v___x_1427_; lean_object* v___x_1428_; uint8_t v___x_1429_; 
v___x_1427_ = lean_unsigned_to_nat(1u);
v___x_1428_ = lean_nat_sub(v___x_1424_, v___x_1427_);
v___x_1429_ = lean_nat_dec_le(v___x_1423_, v___x_1428_);
if (v___x_1429_ == 0)
{
lean_object* v___x_1430_; 
lean_dec(v___x_1428_);
lean_dec_ref(v___x_1422_);
lean_dec(v_structName_1406_);
v___x_1430_ = lean_box(0);
return v___x_1430_;
}
else
{
lean_object* v___x_1431_; lean_object* v___x_1432_; lean_object* v___x_1433_; 
v___x_1431_ = ((lean_object*)(l_Lean_instInhabitedStructureInfo_default___closed__0));
v___x_1432_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1432_, 0, v_structName_1406_);
lean_ctor_set(v___x_1432_, 1, v___x_1431_);
lean_ctor_set(v___x_1432_, 2, v___x_1431_);
lean_ctor_set(v___x_1432_, 3, v___x_1431_);
v___x_1433_ = l_Array_binSearchAux___at___00Lean_getStructureInfo_x3f_spec__1___redArg(v___x_1422_, v___x_1432_, v___x_1423_, v___x_1428_);
lean_dec_ref_known(v___x_1432_, 4);
lean_dec_ref(v___x_1422_);
return v___x_1433_;
}
}
}
else
{
lean_object* v___x_1409_; lean_object* v_toEnvExtension_1410_; lean_object* v_asyncMode_1411_; lean_object* v___x_1412_; uint8_t v___x_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; lean_object* v_state_1416_; lean_object* v_snd_1417_; lean_object* v___x_1418_; 
v___x_1409_ = l___private_Lean_Structure_0__Lean_structureExt;
v_toEnvExtension_1410_ = lean_ctor_get(v___x_1409_, 0);
v_asyncMode_1411_ = lean_ctor_get(v_toEnvExtension_1410_, 2);
v___x_1412_ = lean_box(0);
v___x_1413_ = 0;
v___x_1414_ = lean_obj_once(&l_Lean_registerStructure___closed__1, &l_Lean_registerStructure___closed__1_once, _init_l_Lean_registerStructure___closed__1);
v___x_1415_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1414_, v_toEnvExtension_1410_, v_env_1405_, v_asyncMode_1411_, v___x_1412_, v___x_1413_);
v_state_1416_ = lean_ctor_get(v___x_1415_, 1);
lean_inc(v_state_1416_);
lean_dec(v___x_1415_);
v_snd_1417_ = lean_ctor_get(v_state_1416_, 1);
lean_inc(v_snd_1417_);
lean_dec(v_state_1416_);
v___x_1418_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0___redArg(v_snd_1417_, v_structName_1406_);
lean_dec(v_structName_1406_);
lean_dec(v_snd_1417_);
return v___x_1418_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getStructureInfo_x3f___boxed(lean_object* v_env_1434_, lean_object* v_structName_1435_){
_start:
{
lean_object* v_res_1436_; 
v_res_1436_ = l_Lean_getStructureInfo_x3f(v_env_1434_, v_structName_1435_);
lean_dec_ref(v_env_1434_);
return v_res_1436_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0(lean_object* v_00_u03b2_1437_, lean_object* v_x_1438_, lean_object* v_x_1439_){
_start:
{
lean_object* v___x_1440_; 
v___x_1440_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0___redArg(v_x_1438_, v_x_1439_);
return v___x_1440_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0___boxed(lean_object* v_00_u03b2_1441_, lean_object* v_x_1442_, lean_object* v_x_1443_){
_start:
{
lean_object* v_res_1444_; 
v_res_1444_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0(v_00_u03b2_1441_, v_x_1442_, v_x_1443_);
lean_dec(v_x_1443_);
lean_dec_ref(v_x_1442_);
return v_res_1444_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_getStructureInfo_x3f_spec__1(lean_object* v_as_1445_, lean_object* v_k_1446_, lean_object* v_x_1447_, lean_object* v_x_1448_, lean_object* v_x_1449_){
_start:
{
lean_object* v___x_1450_; 
v___x_1450_ = l_Array_binSearchAux___at___00Lean_getStructureInfo_x3f_spec__1___redArg(v_as_1445_, v_k_1446_, v_x_1447_, v_x_1448_);
return v___x_1450_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_getStructureInfo_x3f_spec__1___boxed(lean_object* v_as_1451_, lean_object* v_k_1452_, lean_object* v_x_1453_, lean_object* v_x_1454_, lean_object* v_x_1455_){
_start:
{
lean_object* v_res_1456_; 
v_res_1456_ = l_Array_binSearchAux___at___00Lean_getStructureInfo_x3f_spec__1(v_as_1451_, v_k_1452_, v_x_1453_, v_x_1454_, v_x_1455_);
lean_dec_ref(v_k_1452_);
lean_dec_ref(v_as_1451_);
return v_res_1456_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0(lean_object* v_00_u03b2_1457_, lean_object* v_x_1458_, size_t v_x_1459_, lean_object* v_x_1460_){
_start:
{
lean_object* v___x_1461_; 
v___x_1461_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0___redArg(v_x_1458_, v_x_1459_, v_x_1460_);
return v___x_1461_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1462_, lean_object* v_x_1463_, lean_object* v_x_1464_, lean_object* v_x_1465_){
_start:
{
size_t v_x_541__boxed_1466_; lean_object* v_res_1467_; 
v_x_541__boxed_1466_ = lean_unbox_usize(v_x_1464_);
lean_dec(v_x_1464_);
v_res_1467_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0(v_00_u03b2_1462_, v_x_1463_, v_x_541__boxed_1466_, v_x_1465_);
lean_dec(v_x_1465_);
lean_dec_ref(v_x_1463_);
return v_res_1467_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1468_, lean_object* v_keys_1469_, lean_object* v_vals_1470_, lean_object* v_heq_1471_, lean_object* v_i_1472_, lean_object* v_k_1473_){
_start:
{
lean_object* v___x_1474_; 
v___x_1474_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0_spec__1___redArg(v_keys_1469_, v_vals_1470_, v_i_1472_, v_k_1473_);
return v___x_1474_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1475_, lean_object* v_keys_1476_, lean_object* v_vals_1477_, lean_object* v_heq_1478_, lean_object* v_i_1479_, lean_object* v_k_1480_){
_start:
{
lean_object* v_res_1481_; 
v_res_1481_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0_spec__1(v_00_u03b2_1475_, v_keys_1476_, v_vals_1477_, v_heq_1478_, v_i_1479_, v_k_1480_);
lean_dec(v_k_1480_);
lean_dec_ref(v_vals_1477_);
lean_dec_ref(v_keys_1476_);
return v_res_1481_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_getStructureInfo_spec__0(lean_object* v_msg_1482_){
_start:
{
lean_object* v___x_1483_; lean_object* v___x_1484_; 
v___x_1483_ = ((lean_object*)(l_Lean_instInhabitedStructureInfo_default));
v___x_1484_ = lean_panic_fn_borrowed(v___x_1483_, v_msg_1482_);
return v___x_1484_;
}
}
static lean_object* _init_l_Lean_getStructureInfo___closed__2(void){
_start:
{
lean_object* v___x_1487_; lean_object* v___x_1488_; lean_object* v___x_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; lean_object* v___x_1492_; 
v___x_1487_ = ((lean_object*)(l_Lean_getStructureInfo___closed__1));
v___x_1488_ = lean_unsigned_to_nat(4u);
v___x_1489_ = lean_unsigned_to_nat(147u);
v___x_1490_ = ((lean_object*)(l_Lean_getStructureInfo___closed__0));
v___x_1491_ = ((lean_object*)(l_Lean_registerStructure___closed__3));
v___x_1492_ = l_mkPanicMessageWithDecl(v___x_1491_, v___x_1490_, v___x_1489_, v___x_1488_, v___x_1487_);
return v___x_1492_;
}
}
LEAN_EXPORT lean_object* l_Lean_getStructureInfo(lean_object* v_env_1493_, lean_object* v_structName_1494_){
_start:
{
lean_object* v___x_1495_; 
v___x_1495_ = l_Lean_getStructureInfo_x3f(v_env_1493_, v_structName_1494_);
if (lean_obj_tag(v___x_1495_) == 1)
{
lean_object* v_val_1496_; 
v_val_1496_ = lean_ctor_get(v___x_1495_, 0);
lean_inc(v_val_1496_);
lean_dec_ref_known(v___x_1495_, 1);
return v_val_1496_;
}
else
{
lean_object* v___x_1497_; lean_object* v___x_1498_; 
lean_dec(v___x_1495_);
v___x_1497_ = lean_obj_once(&l_Lean_getStructureInfo___closed__2, &l_Lean_getStructureInfo___closed__2_once, _init_l_Lean_getStructureInfo___closed__2);
v___x_1498_ = l_panic___at___00Lean_getStructureInfo_spec__0(v___x_1497_);
return v___x_1498_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getStructureInfo___boxed(lean_object* v_env_1499_, lean_object* v_structName_1500_){
_start:
{
lean_object* v_res_1501_; 
v_res_1501_ = l_Lean_getStructureInfo(v_env_1499_, v_structName_1500_);
lean_dec_ref(v_env_1499_);
return v_res_1501_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_getStructureCtor_spec__0(lean_object* v_msg_1502_){
_start:
{
lean_object* v___x_1503_; lean_object* v___x_1504_; 
v___x_1503_ = l_Lean_instInhabitedConstructorVal_default;
v___x_1504_ = lean_panic_fn_borrowed(v___x_1503_, v_msg_1502_);
return v___x_1504_;
}
}
static lean_object* _init_l_Lean_getStructureCtor___closed__1(void){
_start:
{
lean_object* v___x_1506_; lean_object* v___x_1507_; lean_object* v___x_1508_; lean_object* v___x_1509_; lean_object* v___x_1510_; lean_object* v___x_1511_; 
v___x_1506_ = ((lean_object*)(l_Lean_getStructureInfo___closed__1));
v___x_1507_ = lean_unsigned_to_nat(9u);
v___x_1508_ = lean_unsigned_to_nat(162u);
v___x_1509_ = ((lean_object*)(l_Lean_getStructureCtor___closed__0));
v___x_1510_ = ((lean_object*)(l_Lean_registerStructure___closed__3));
v___x_1511_ = l_mkPanicMessageWithDecl(v___x_1510_, v___x_1509_, v___x_1508_, v___x_1507_, v___x_1506_);
return v___x_1511_;
}
}
static lean_object* _init_l_Lean_getStructureCtor___closed__3(void){
_start:
{
lean_object* v___x_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; lean_object* v___x_1517_; lean_object* v___x_1518_; 
v___x_1513_ = ((lean_object*)(l_Lean_getStructureCtor___closed__2));
v___x_1514_ = lean_unsigned_to_nat(11u);
v___x_1515_ = lean_unsigned_to_nat(161u);
v___x_1516_ = ((lean_object*)(l_Lean_getStructureCtor___closed__0));
v___x_1517_ = ((lean_object*)(l_Lean_registerStructure___closed__3));
v___x_1518_ = l_mkPanicMessageWithDecl(v___x_1517_, v___x_1516_, v___x_1515_, v___x_1514_, v___x_1513_);
return v___x_1518_;
}
}
LEAN_EXPORT lean_object* l_Lean_getStructureCtor(lean_object* v_env_1519_, lean_object* v_constName_1520_){
_start:
{
uint8_t v___x_1527_; lean_object* v___x_1528_; 
v___x_1527_ = 0;
v___x_1528_ = l_Lean_Environment_find_x3f(v_env_1519_, v_constName_1520_, v___x_1527_);
if (lean_obj_tag(v___x_1528_) == 1)
{
lean_object* v_val_1529_; 
v_val_1529_ = lean_ctor_get(v___x_1528_, 0);
lean_inc(v_val_1529_);
lean_dec_ref_known(v___x_1528_, 1);
if (lean_obj_tag(v_val_1529_) == 5)
{
lean_object* v_val_1530_; lean_object* v_ctors_1531_; 
v_val_1530_ = lean_ctor_get(v_val_1529_, 0);
lean_inc_ref(v_val_1530_);
lean_dec_ref_known(v_val_1529_, 1);
v_ctors_1531_ = lean_ctor_get(v_val_1530_, 4);
lean_inc(v_ctors_1531_);
lean_dec_ref(v_val_1530_);
if (lean_obj_tag(v_ctors_1531_) == 1)
{
lean_object* v_tail_1532_; 
v_tail_1532_ = lean_ctor_get(v_ctors_1531_, 1);
if (lean_obj_tag(v_tail_1532_) == 0)
{
lean_object* v_head_1533_; lean_object* v___x_1534_; 
v_head_1533_ = lean_ctor_get(v_ctors_1531_, 0);
lean_inc(v_head_1533_);
lean_dec_ref_known(v_ctors_1531_, 2);
v___x_1534_ = l_Lean_Environment_find_x3f(v_env_1519_, v_head_1533_, v___x_1527_);
lean_dec(v_head_1533_);
if (lean_obj_tag(v___x_1534_) == 1)
{
lean_object* v_val_1535_; 
v_val_1535_ = lean_ctor_get(v___x_1534_, 0);
lean_inc(v_val_1535_);
lean_dec_ref_known(v___x_1534_, 1);
if (lean_obj_tag(v_val_1535_) == 6)
{
lean_object* v_val_1536_; 
v_val_1536_ = lean_ctor_get(v_val_1535_, 0);
lean_inc_ref(v_val_1536_);
lean_dec_ref_known(v_val_1535_, 1);
return v_val_1536_;
}
else
{
lean_dec(v_val_1535_);
goto v___jp_1524_;
}
}
else
{
lean_dec(v___x_1534_);
goto v___jp_1524_;
}
}
else
{
lean_dec_ref_known(v_ctors_1531_, 2);
goto v___jp_1521_;
}
}
else
{
lean_dec(v_ctors_1531_);
goto v___jp_1521_;
}
}
else
{
lean_dec(v_val_1529_);
goto v___jp_1521_;
}
}
else
{
lean_dec(v___x_1528_);
goto v___jp_1521_;
}
v___jp_1521_:
{
lean_object* v___x_1522_; lean_object* v___x_1523_; 
v___x_1522_ = lean_obj_once(&l_Lean_getStructureCtor___closed__1, &l_Lean_getStructureCtor___closed__1_once, _init_l_Lean_getStructureCtor___closed__1);
v___x_1523_ = l_panic___at___00Lean_getStructureCtor_spec__0(v___x_1522_);
return v___x_1523_;
}
v___jp_1524_:
{
lean_object* v___x_1525_; lean_object* v___x_1526_; 
v___x_1525_ = lean_obj_once(&l_Lean_getStructureCtor___closed__3, &l_Lean_getStructureCtor___closed__3_once, _init_l_Lean_getStructureCtor___closed__3);
v___x_1526_ = l_panic___at___00Lean_getStructureCtor_spec__0(v___x_1525_);
return v___x_1526_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getStructureCtor___boxed(lean_object* v_env_1537_, lean_object* v_constName_1538_){
_start:
{
lean_object* v_res_1539_; 
v_res_1539_ = l_Lean_getStructureCtor(v_env_1537_, v_constName_1538_);
lean_dec(v_constName_1538_);
lean_dec_ref(v_env_1537_);
return v_res_1539_;
}
}
LEAN_EXPORT lean_object* l_Lean_getStructureFields(lean_object* v_env_1540_, lean_object* v_structName_1541_){
_start:
{
lean_object* v___x_1542_; lean_object* v_fieldNames_1543_; 
v___x_1542_ = l_Lean_getStructureInfo(v_env_1540_, v_structName_1541_);
v_fieldNames_1543_ = lean_ctor_get(v___x_1542_, 1);
lean_inc_ref(v_fieldNames_1543_);
lean_dec_ref(v___x_1542_);
return v_fieldNames_1543_;
}
}
LEAN_EXPORT lean_object* l_Lean_getStructureFields___boxed(lean_object* v_env_1544_, lean_object* v_structName_1545_){
_start:
{
lean_object* v_res_1546_; 
v_res_1546_ = l_Lean_getStructureFields(v_env_1544_, v_structName_1545_);
lean_dec_ref(v_env_1544_);
return v_res_1546_;
}
}
LEAN_EXPORT lean_object* l_Lean_getFieldInfo_x3f(lean_object* v_env_1547_, lean_object* v_structName_1548_, lean_object* v_fieldName_1549_){
_start:
{
lean_object* v___x_1550_; 
v___x_1550_ = l_Lean_getStructureInfo_x3f(v_env_1547_, v_structName_1548_);
if (lean_obj_tag(v___x_1550_) == 1)
{
lean_object* v_val_1551_; lean_object* v_fieldInfo_1552_; lean_object* v___x_1553_; lean_object* v___x_1554_; uint8_t v___x_1555_; 
v_val_1551_ = lean_ctor_get(v___x_1550_, 0);
lean_inc(v_val_1551_);
lean_dec_ref_known(v___x_1550_, 1);
v_fieldInfo_1552_ = lean_ctor_get(v_val_1551_, 2);
lean_inc_ref(v_fieldInfo_1552_);
lean_dec(v_val_1551_);
v___x_1553_ = lean_unsigned_to_nat(0u);
v___x_1554_ = lean_array_get_size(v_fieldInfo_1552_);
v___x_1555_ = lean_nat_dec_lt(v___x_1553_, v___x_1554_);
if (v___x_1555_ == 0)
{
lean_object* v___x_1556_; 
lean_dec_ref(v_fieldInfo_1552_);
lean_dec(v_fieldName_1549_);
v___x_1556_ = lean_box(0);
return v___x_1556_;
}
else
{
lean_object* v___x_1557_; lean_object* v___x_1558_; uint8_t v___x_1559_; 
v___x_1557_ = lean_unsigned_to_nat(1u);
v___x_1558_ = lean_nat_sub(v___x_1554_, v___x_1557_);
v___x_1559_ = lean_nat_dec_le(v___x_1553_, v___x_1558_);
if (v___x_1559_ == 0)
{
lean_object* v___x_1560_; 
lean_dec(v___x_1558_);
lean_dec_ref(v_fieldInfo_1552_);
lean_dec(v_fieldName_1549_);
v___x_1560_ = lean_box(0);
return v___x_1560_;
}
else
{
lean_object* v___x_1561_; lean_object* v___x_1562_; uint8_t v___x_1563_; lean_object* v___x_1564_; lean_object* v___x_1565_; 
v___x_1561_ = lean_box(0);
v___x_1562_ = lean_box(0);
v___x_1563_ = 0;
v___x_1564_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_1564_, 0, v_fieldName_1549_);
lean_ctor_set(v___x_1564_, 1, v___x_1561_);
lean_ctor_set(v___x_1564_, 2, v___x_1562_);
lean_ctor_set(v___x_1564_, 3, v___x_1562_);
lean_ctor_set_uint8(v___x_1564_, sizeof(void*)*4, v___x_1563_);
v___x_1565_ = l_Array_binSearchAux___at___00Lean_StructureInfo_getProjFn_x3f_spec__0___redArg(v_fieldInfo_1552_, v___x_1564_, v___x_1553_, v___x_1558_);
lean_dec_ref_known(v___x_1564_, 4);
lean_dec_ref(v_fieldInfo_1552_);
return v___x_1565_;
}
}
}
else
{
lean_object* v___x_1566_; 
lean_dec(v___x_1550_);
lean_dec(v_fieldName_1549_);
v___x_1566_ = lean_box(0);
return v___x_1566_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getFieldInfo_x3f___boxed(lean_object* v_env_1567_, lean_object* v_structName_1568_, lean_object* v_fieldName_1569_){
_start:
{
lean_object* v_res_1570_; 
v_res_1570_ = l_Lean_getFieldInfo_x3f(v_env_1567_, v_structName_1568_, v_fieldName_1569_);
lean_dec_ref(v_env_1567_);
return v_res_1570_;
}
}
LEAN_EXPORT lean_object* l_Lean_isSubobjectField_x3f(lean_object* v_env_1571_, lean_object* v_structName_1572_, lean_object* v_fieldName_1573_){
_start:
{
lean_object* v___x_1574_; 
v___x_1574_ = l_Lean_getFieldInfo_x3f(v_env_1571_, v_structName_1572_, v_fieldName_1573_);
if (lean_obj_tag(v___x_1574_) == 1)
{
lean_object* v_val_1575_; lean_object* v_subobject_x3f_1576_; 
v_val_1575_ = lean_ctor_get(v___x_1574_, 0);
lean_inc(v_val_1575_);
lean_dec_ref_known(v___x_1574_, 1);
v_subobject_x3f_1576_ = lean_ctor_get(v_val_1575_, 2);
lean_inc(v_subobject_x3f_1576_);
lean_dec(v_val_1575_);
return v_subobject_x3f_1576_;
}
else
{
lean_object* v___x_1577_; 
lean_dec(v___x_1574_);
v___x_1577_ = lean_box(0);
return v___x_1577_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isSubobjectField_x3f___boxed(lean_object* v_env_1578_, lean_object* v_structName_1579_, lean_object* v_fieldName_1580_){
_start:
{
lean_object* v_res_1581_; 
v_res_1581_ = l_Lean_isSubobjectField_x3f(v_env_1578_, v_structName_1579_, v_fieldName_1580_);
lean_dec_ref(v_env_1578_);
return v_res_1581_;
}
}
LEAN_EXPORT lean_object* l_Lean_getStructureParentInfo(lean_object* v_env_1582_, lean_object* v_structName_1583_){
_start:
{
lean_object* v___x_1584_; lean_object* v_parentInfo_1585_; 
v___x_1584_ = l_Lean_getStructureInfo(v_env_1582_, v_structName_1583_);
v_parentInfo_1585_ = lean_ctor_get(v___x_1584_, 3);
lean_inc_ref(v_parentInfo_1585_);
lean_dec_ref(v___x_1584_);
return v_parentInfo_1585_;
}
}
LEAN_EXPORT lean_object* l_Lean_getStructureParentInfo___boxed(lean_object* v_env_1586_, lean_object* v_structName_1587_){
_start:
{
lean_object* v_res_1588_; 
v_res_1588_ = l_Lean_getStructureParentInfo(v_env_1586_, v_structName_1587_);
lean_dec_ref(v_env_1586_);
return v_res_1588_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_getStructureSubobjects_spec__0_spec__0(lean_object* v_env_1589_, lean_object* v_structName_1590_, lean_object* v_as_1591_, size_t v_i_1592_, size_t v_stop_1593_, lean_object* v_b_1594_){
_start:
{
lean_object* v___y_1596_; uint8_t v___x_1600_; 
v___x_1600_ = lean_usize_dec_eq(v_i_1592_, v_stop_1593_);
if (v___x_1600_ == 0)
{
lean_object* v___x_1601_; lean_object* v___x_1602_; 
v___x_1601_ = lean_array_uget_borrowed(v_as_1591_, v_i_1592_);
lean_inc(v___x_1601_);
lean_inc(v_structName_1590_);
v___x_1602_ = l_Lean_isSubobjectField_x3f(v_env_1589_, v_structName_1590_, v___x_1601_);
if (!lean_is_scalar(v___x_1602_))
{
lean_object* v_val_1603_; lean_object* v___x_1604_; 
v_val_1603_ = lean_ctor_get(v___x_1602_, 0);
lean_inc(v_val_1603_);
lean_dec_ref_known(v___x_1602_, 1);
v___x_1604_ = lean_array_push(v_b_1594_, v_val_1603_);
v___y_1596_ = v___x_1604_;
goto v___jp_1595_;
}
else
{
v___y_1596_ = v_b_1594_;
goto v___jp_1595_;
}
}
else
{
lean_dec(v_structName_1590_);
return v_b_1594_;
}
v___jp_1595_:
{
size_t v___x_1597_; size_t v___x_1598_; 
v___x_1597_ = ((size_t)1ULL);
v___x_1598_ = lean_usize_add(v_i_1592_, v___x_1597_);
v_i_1592_ = v___x_1598_;
v_b_1594_ = v___y_1596_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_getStructureSubobjects_spec__0_spec__0___boxed(lean_object* v_env_1605_, lean_object* v_structName_1606_, lean_object* v_as_1607_, lean_object* v_i_1608_, lean_object* v_stop_1609_, lean_object* v_b_1610_){
_start:
{
size_t v_i_boxed_1611_; size_t v_stop_boxed_1612_; lean_object* v_res_1613_; 
v_i_boxed_1611_ = lean_unbox_usize(v_i_1608_);
lean_dec(v_i_1608_);
v_stop_boxed_1612_ = lean_unbox_usize(v_stop_1609_);
lean_dec(v_stop_1609_);
v_res_1613_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_getStructureSubobjects_spec__0_spec__0(v_env_1605_, v_structName_1606_, v_as_1607_, v_i_boxed_1611_, v_stop_boxed_1612_, v_b_1610_);
lean_dec_ref(v_as_1607_);
lean_dec_ref(v_env_1605_);
return v_res_1613_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_getStructureSubobjects_spec__0(lean_object* v_env_1614_, lean_object* v_structName_1615_, lean_object* v_as_1616_, lean_object* v_start_1617_, lean_object* v_stop_1618_){
_start:
{
lean_object* v___x_1619_; uint8_t v___x_1620_; 
v___x_1619_ = ((lean_object*)(l_Lean_instInhabitedStructureInfo_default___closed__0));
v___x_1620_ = lean_nat_dec_lt(v_start_1617_, v_stop_1618_);
if (v___x_1620_ == 0)
{
lean_dec(v_structName_1615_);
return v___x_1619_;
}
else
{
lean_object* v___x_1621_; uint8_t v___x_1622_; 
v___x_1621_ = lean_array_get_size(v_as_1616_);
v___x_1622_ = lean_nat_dec_le(v_stop_1618_, v___x_1621_);
if (v___x_1622_ == 0)
{
uint8_t v___x_1623_; 
v___x_1623_ = lean_nat_dec_lt(v_start_1617_, v___x_1621_);
if (v___x_1623_ == 0)
{
lean_dec(v_structName_1615_);
return v___x_1619_;
}
else
{
size_t v___x_1624_; size_t v___x_1625_; lean_object* v___x_1626_; 
v___x_1624_ = lean_usize_of_nat(v_start_1617_);
v___x_1625_ = lean_usize_of_nat(v___x_1621_);
v___x_1626_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_getStructureSubobjects_spec__0_spec__0(v_env_1614_, v_structName_1615_, v_as_1616_, v___x_1624_, v___x_1625_, v___x_1619_);
return v___x_1626_;
}
}
else
{
size_t v___x_1627_; size_t v___x_1628_; lean_object* v___x_1629_; 
v___x_1627_ = lean_usize_of_nat(v_start_1617_);
v___x_1628_ = lean_usize_of_nat(v_stop_1618_);
v___x_1629_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_getStructureSubobjects_spec__0_spec__0(v_env_1614_, v_structName_1615_, v_as_1616_, v___x_1627_, v___x_1628_, v___x_1619_);
return v___x_1629_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_getStructureSubobjects_spec__0___boxed(lean_object* v_env_1630_, lean_object* v_structName_1631_, lean_object* v_as_1632_, lean_object* v_start_1633_, lean_object* v_stop_1634_){
_start:
{
lean_object* v_res_1635_; 
v_res_1635_ = l_Array_filterMapM___at___00Lean_getStructureSubobjects_spec__0(v_env_1630_, v_structName_1631_, v_as_1632_, v_start_1633_, v_stop_1634_);
lean_dec(v_stop_1634_);
lean_dec(v_start_1633_);
lean_dec_ref(v_as_1632_);
lean_dec_ref(v_env_1630_);
return v_res_1635_;
}
}
LEAN_EXPORT lean_object* l_Lean_getStructureSubobjects(lean_object* v_env_1636_, lean_object* v_structName_1637_){
_start:
{
lean_object* v___x_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; lean_object* v___x_1641_; 
lean_inc(v_structName_1637_);
v___x_1638_ = l_Lean_getStructureFields(v_env_1636_, v_structName_1637_);
v___x_1639_ = lean_unsigned_to_nat(0u);
v___x_1640_ = lean_array_get_size(v___x_1638_);
v___x_1641_ = l_Array_filterMapM___at___00Lean_getStructureSubobjects_spec__0(v_env_1636_, v_structName_1637_, v___x_1638_, v___x_1639_, v___x_1640_);
lean_dec_ref(v___x_1638_);
return v___x_1641_;
}
}
LEAN_EXPORT lean_object* l_Lean_getStructureSubobjects___boxed(lean_object* v_env_1642_, lean_object* v_structName_1643_){
_start:
{
lean_object* v_res_1644_; 
v_res_1644_ = l_Lean_getStructureSubobjects(v_env_1642_, v_structName_1643_);
lean_dec_ref(v_env_1642_);
return v_res_1644_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_findField_x3f_spec__0_spec__0(lean_object* v_a_1645_, lean_object* v_as_1646_, size_t v_i_1647_, size_t v_stop_1648_){
_start:
{
uint8_t v___x_1649_; 
v___x_1649_ = lean_usize_dec_eq(v_i_1647_, v_stop_1648_);
if (v___x_1649_ == 0)
{
lean_object* v___x_1650_; uint8_t v___x_1651_; 
v___x_1650_ = lean_array_uget_borrowed(v_as_1646_, v_i_1647_);
v___x_1651_ = lean_name_eq(v_a_1645_, v___x_1650_);
if (v___x_1651_ == 0)
{
size_t v___x_1652_; size_t v___x_1653_; 
v___x_1652_ = ((size_t)1ULL);
v___x_1653_ = lean_usize_add(v_i_1647_, v___x_1652_);
v_i_1647_ = v___x_1653_;
goto _start;
}
else
{
return v___x_1651_;
}
}
else
{
uint8_t v___x_1655_; 
v___x_1655_ = 0;
return v___x_1655_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_findField_x3f_spec__0_spec__0___boxed(lean_object* v_a_1656_, lean_object* v_as_1657_, lean_object* v_i_1658_, lean_object* v_stop_1659_){
_start:
{
size_t v_i_boxed_1660_; size_t v_stop_boxed_1661_; uint8_t v_res_1662_; lean_object* v_r_1663_; 
v_i_boxed_1660_ = lean_unbox_usize(v_i_1658_);
lean_dec(v_i_1658_);
v_stop_boxed_1661_ = lean_unbox_usize(v_stop_1659_);
lean_dec(v_stop_1659_);
v_res_1662_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_findField_x3f_spec__0_spec__0(v_a_1656_, v_as_1657_, v_i_boxed_1660_, v_stop_boxed_1661_);
lean_dec_ref(v_as_1657_);
lean_dec(v_a_1656_);
v_r_1663_ = lean_box(v_res_1662_);
return v_r_1663_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_findField_x3f_spec__0(lean_object* v_as_1664_, lean_object* v_a_1665_){
_start:
{
lean_object* v___x_1666_; lean_object* v___x_1667_; uint8_t v___x_1668_; 
v___x_1666_ = lean_unsigned_to_nat(0u);
v___x_1667_ = lean_array_get_size(v_as_1664_);
v___x_1668_ = lean_nat_dec_lt(v___x_1666_, v___x_1667_);
if (v___x_1668_ == 0)
{
return v___x_1668_;
}
else
{
size_t v___x_1669_; size_t v___x_1670_; uint8_t v___x_1671_; 
v___x_1669_ = ((size_t)0ULL);
v___x_1670_ = lean_usize_of_nat(v___x_1667_);
v___x_1671_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_findField_x3f_spec__0_spec__0(v_a_1665_, v_as_1664_, v___x_1669_, v___x_1670_);
return v___x_1671_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_findField_x3f_spec__0___boxed(lean_object* v_as_1672_, lean_object* v_a_1673_){
_start:
{
uint8_t v_res_1674_; lean_object* v_r_1675_; 
v_res_1674_ = l_Array_contains___at___00Lean_findField_x3f_spec__0(v_as_1672_, v_a_1673_);
lean_dec(v_a_1673_);
lean_dec_ref(v_as_1672_);
v_r_1675_ = lean_box(v_res_1674_);
return v_r_1675_;
}
}
LEAN_EXPORT lean_object* l_Lean_findField_x3f(lean_object* v_env_1679_, lean_object* v_structName_1680_, lean_object* v_fieldName_1681_){
_start:
{
lean_object* v___x_1682_; uint8_t v___x_1683_; 
lean_inc(v_structName_1680_);
v___x_1682_ = l_Lean_getStructureFields(v_env_1679_, v_structName_1680_);
v___x_1683_ = l_Array_contains___at___00Lean_findField_x3f_spec__0(v___x_1682_, v_fieldName_1681_);
lean_dec_ref(v___x_1682_);
if (v___x_1683_ == 0)
{
lean_object* v___x_1684_; lean_object* v___x_1685_; lean_object* v___x_1686_; size_t v_sz_1687_; size_t v___x_1688_; lean_object* v___x_1689_; lean_object* v_fst_1690_; 
v___x_1684_ = l_Lean_getStructureSubobjects(v_env_1679_, v_structName_1680_);
v___x_1685_ = lean_box(0);
v___x_1686_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_findField_x3f_spec__1___closed__0));
v_sz_1687_ = lean_array_size(v___x_1684_);
v___x_1688_ = ((size_t)0ULL);
v___x_1689_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_findField_x3f_spec__1(v_env_1679_, v_fieldName_1681_, v___x_1684_, v_sz_1687_, v___x_1688_, v___x_1686_);
lean_dec_ref(v___x_1684_);
v_fst_1690_ = lean_ctor_get(v___x_1689_, 0);
lean_inc(v_fst_1690_);
lean_dec_ref(v___x_1689_);
if (!lean_is_scalar(v_fst_1690_))
{
lean_object* v_val_1691_; 
v_val_1691_ = lean_ctor_get(v_fst_1690_, 0);
lean_inc(v_val_1691_);
lean_dec_ref_known(v_fst_1690_, 1);
return v_val_1691_;
}
else
{
return v___x_1685_;
}
}
else
{
lean_object* v___x_1692_; 
v___x_1692_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1692_, 0, v_structName_1680_);
return v___x_1692_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_findField_x3f_spec__1(lean_object* v_env_1693_, lean_object* v_fieldName_1694_, lean_object* v_as_1695_, size_t v_sz_1696_, size_t v_i_1697_, lean_object* v_b_1698_){
_start:
{
uint8_t v___x_1699_; 
v___x_1699_ = lean_usize_dec_lt(v_i_1697_, v_sz_1696_);
if (v___x_1699_ == 0)
{
lean_inc_ref(v_b_1698_);
return v_b_1698_;
}
else
{
lean_object* v___x_1700_; lean_object* v_a_1701_; lean_object* v___x_1702_; 
v___x_1700_ = lean_box(0);
v_a_1701_ = lean_array_uget_borrowed(v_as_1695_, v_i_1697_);
lean_inc(v_a_1701_);
v___x_1702_ = l_Lean_findField_x3f(v_env_1693_, v_a_1701_, v_fieldName_1694_);
if (!lean_is_scalar(v___x_1702_))
{
lean_object* v___x_1707_; lean_object* v___x_1708_; 
v___x_1707_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1707_, 0, v___x_1702_);
v___x_1708_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1708_, 0, v___x_1707_);
lean_ctor_set(v___x_1708_, 1, v___x_1700_);
return v___x_1708_;
}
else
{
lean_object* v___x_1703_; size_t v___x_1704_; size_t v___x_1705_; 
v___x_1703_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_findField_x3f_spec__1___closed__0));
v___x_1704_ = ((size_t)1ULL);
v___x_1705_ = lean_usize_add(v_i_1697_, v___x_1704_);
v_i_1697_ = v___x_1705_;
v_b_1698_ = v___x_1703_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_findField_x3f_spec__1___boxed(lean_object* v_env_1709_, lean_object* v_fieldName_1710_, lean_object* v_as_1711_, lean_object* v_sz_1712_, lean_object* v_i_1713_, lean_object* v_b_1714_){
_start:
{
size_t v_sz_boxed_1715_; size_t v_i_boxed_1716_; lean_object* v_res_1717_; 
v_sz_boxed_1715_ = lean_unbox_usize(v_sz_1712_);
lean_dec(v_sz_1712_);
v_i_boxed_1716_ = lean_unbox_usize(v_i_1713_);
lean_dec(v_i_1713_);
v_res_1717_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_findField_x3f_spec__1(v_env_1709_, v_fieldName_1710_, v_as_1711_, v_sz_boxed_1715_, v_i_boxed_1716_, v_b_1714_);
lean_dec_ref(v_b_1714_);
lean_dec_ref(v_as_1711_);
lean_dec(v_fieldName_1710_);
lean_dec_ref(v_env_1709_);
return v_res_1717_;
}
}
LEAN_EXPORT lean_object* l_Lean_findField_x3f___boxed(lean_object* v_env_1718_, lean_object* v_structName_1719_, lean_object* v_fieldName_1720_){
_start:
{
lean_object* v_res_1721_; 
v_res_1721_ = l_Lean_findField_x3f(v_env_1718_, v_structName_1719_, v_fieldName_1720_);
lean_dec(v_fieldName_1720_);
lean_dec_ref(v_env_1718_);
return v_res_1721_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Structure_0__Lean_findParentProjStruct_x3f_go_spec__1(lean_object* v_projName_1725_, lean_object* v_as_1726_, size_t v_sz_1727_, size_t v_i_1728_, lean_object* v_b_1729_){
_start:
{
uint8_t v___x_1730_; 
v___x_1730_ = lean_usize_dec_lt(v_i_1728_, v_sz_1727_);
if (v___x_1730_ == 0)
{
lean_inc_ref(v_b_1729_);
return v_b_1729_;
}
else
{
lean_object* v_a_1731_; lean_object* v_projFn_1732_; lean_object* v___x_1733_; uint8_t v___x_1734_; 
v_a_1731_ = lean_array_uget_borrowed(v_as_1726_, v_i_1728_);
v_projFn_1732_ = lean_ctor_get(v_a_1731_, 1);
v___x_1733_ = lean_box(0);
v___x_1734_ = l_Lean_Name_isSuffixOf(v_projName_1725_, v_projFn_1732_);
if (v___x_1734_ == 0)
{
lean_object* v___x_1735_; size_t v___x_1736_; size_t v___x_1737_; 
v___x_1735_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Structure_0__Lean_findParentProjStruct_x3f_go_spec__1___closed__0));
v___x_1736_ = ((size_t)1ULL);
v___x_1737_ = lean_usize_add(v_i_1728_, v___x_1736_);
v_i_1728_ = v___x_1737_;
v_b_1729_ = v___x_1735_;
goto _start;
}
else
{
lean_object* v___x_1739_; lean_object* v___x_1740_; lean_object* v___x_1741_; 
lean_inc(v_a_1731_);
v___x_1739_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1739_, 0, v_a_1731_);
v___x_1740_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1740_, 0, v___x_1739_);
v___x_1741_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1741_, 0, v___x_1740_);
lean_ctor_set(v___x_1741_, 1, v___x_1733_);
return v___x_1741_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Structure_0__Lean_findParentProjStruct_x3f_go_spec__1___boxed(lean_object* v_projName_1742_, lean_object* v_as_1743_, lean_object* v_sz_1744_, lean_object* v_i_1745_, lean_object* v_b_1746_){
_start:
{
size_t v_sz_boxed_1747_; size_t v_i_boxed_1748_; lean_object* v_res_1749_; 
v_sz_boxed_1747_ = lean_unbox_usize(v_sz_1744_);
lean_dec(v_sz_1744_);
v_i_boxed_1748_ = lean_unbox_usize(v_i_1745_);
lean_dec(v_i_1745_);
v_res_1749_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Structure_0__Lean_findParentProjStruct_x3f_go_spec__1(v_projName_1742_, v_as_1743_, v_sz_boxed_1747_, v_i_boxed_1748_, v_b_1746_);
lean_dec_ref(v_b_1746_);
lean_dec_ref(v_as_1743_);
lean_dec(v_projName_1742_);
return v_res_1749_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_findParentProjStruct_x3f_go(lean_object* v_env_1750_, lean_object* v_projName_1751_, lean_object* v_structName_1752_, lean_object* v_a_1753_){
_start:
{
uint8_t v___x_1754_; 
v___x_1754_ = l_Lean_NameSet_contains(v_a_1753_, v_structName_1752_);
if (v___x_1754_ == 0)
{
lean_object* v___x_1755_; lean_object* v___x_1779_; size_t v_sz_1780_; size_t v___x_1781_; lean_object* v___x_1782_; lean_object* v_fst_1783_; lean_object* v___x_1785_; uint8_t v_isShared_1786_; uint8_t v_isSharedCheck_1800_; 
lean_inc(v_structName_1752_);
v___x_1755_ = l_Lean_getStructureParentInfo(v_env_1750_, v_structName_1752_);
v___x_1779_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Structure_0__Lean_findParentProjStruct_x3f_go_spec__1___closed__0));
v_sz_1780_ = lean_array_size(v___x_1755_);
v___x_1781_ = ((size_t)0ULL);
v___x_1782_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Structure_0__Lean_findParentProjStruct_x3f_go_spec__1(v_projName_1751_, v___x_1755_, v_sz_1780_, v___x_1781_, v___x_1779_);
v_fst_1783_ = lean_ctor_get(v___x_1782_, 0);
v_isSharedCheck_1800_ = !lean_is_exclusive(v___x_1782_);
if (v_isSharedCheck_1800_ == 0)
{
lean_object* v_unused_1801_; 
v_unused_1801_ = lean_ctor_get(v___x_1782_, 1);
lean_dec(v_unused_1801_);
v___x_1785_ = v___x_1782_;
v_isShared_1786_ = v_isSharedCheck_1800_;
goto v_resetjp_1784_;
}
else
{
lean_inc(v_fst_1783_);
lean_dec(v___x_1782_);
v___x_1785_ = lean_box(0);
v_isShared_1786_ = v_isSharedCheck_1800_;
goto v_resetjp_1784_;
}
v___jp_1756_:
{
lean_object* v___x_1757_; lean_object* v___x_1758_; lean_object* v___x_1759_; size_t v_sz_1760_; size_t v___x_1761_; lean_object* v___x_1762_; lean_object* v_fst_1763_; lean_object* v_fst_1764_; lean_object* v___x_1766_; uint8_t v_isShared_1767_; uint8_t v_isSharedCheck_1777_; 
v___x_1757_ = l_Lean_NameSet_insert(v_a_1753_, v_structName_1752_);
v___x_1758_ = lean_box(0);
v___x_1759_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_findField_x3f_spec__1___closed__0));
v_sz_1760_ = lean_array_size(v___x_1755_);
v___x_1761_ = ((size_t)0ULL);
v___x_1762_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Structure_0__Lean_findParentProjStruct_x3f_go_spec__0(v_env_1750_, v_projName_1751_, v___x_1755_, v_sz_1760_, v___x_1761_, v___x_1759_, v___x_1757_);
lean_dec_ref(v___x_1755_);
v_fst_1763_ = lean_ctor_get(v___x_1762_, 0);
lean_inc(v_fst_1763_);
v_fst_1764_ = lean_ctor_get(v_fst_1763_, 0);
v_isSharedCheck_1777_ = !lean_is_exclusive(v_fst_1763_);
if (v_isSharedCheck_1777_ == 0)
{
lean_object* v_unused_1778_; 
v_unused_1778_ = lean_ctor_get(v_fst_1763_, 1);
lean_dec(v_unused_1778_);
v___x_1766_ = v_fst_1763_;
v_isShared_1767_ = v_isSharedCheck_1777_;
goto v_resetjp_1765_;
}
else
{
lean_inc(v_fst_1764_);
lean_dec(v_fst_1763_);
v___x_1766_ = lean_box(0);
v_isShared_1767_ = v_isSharedCheck_1777_;
goto v_resetjp_1765_;
}
v_resetjp_1765_:
{
if (!lean_is_scalar(v_fst_1764_))
{
lean_object* v_snd_1772_; lean_object* v_val_1773_; lean_object* v___x_1775_; 
v_snd_1772_ = lean_ctor_get(v___x_1762_, 1);
lean_inc(v_snd_1772_);
lean_dec_ref(v___x_1762_);
v_val_1773_ = lean_ctor_get(v_fst_1764_, 0);
lean_inc(v_val_1773_);
lean_dec_ref_known(v_fst_1764_, 1);
if (v_isShared_1767_ == 0)
{
lean_ctor_set(v___x_1766_, 1, v_snd_1772_);
lean_ctor_set(v___x_1766_, 0, v_val_1773_);
v___x_1775_ = v___x_1766_;
goto v_reusejp_1774_;
}
else
{
lean_object* v_reuseFailAlloc_1776_; 
v_reuseFailAlloc_1776_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1776_, 0, v_val_1773_);
lean_ctor_set(v_reuseFailAlloc_1776_, 1, v_snd_1772_);
v___x_1775_ = v_reuseFailAlloc_1776_;
goto v_reusejp_1774_;
}
v_reusejp_1774_:
{
return v___x_1775_;
}
}
else
{
lean_object* v_snd_1768_; lean_object* v___x_1770_; 
v_snd_1768_ = lean_ctor_get(v___x_1762_, 1);
lean_inc(v_snd_1768_);
lean_dec_ref(v___x_1762_);
if (v_isShared_1767_ == 0)
{
lean_ctor_set(v___x_1766_, 1, v_snd_1768_);
lean_ctor_set(v___x_1766_, 0, v___x_1758_);
v___x_1770_ = v___x_1766_;
goto v_reusejp_1769_;
}
else
{
lean_object* v_reuseFailAlloc_1771_; 
v_reuseFailAlloc_1771_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1771_, 0, v___x_1758_);
lean_ctor_set(v_reuseFailAlloc_1771_, 1, v_snd_1768_);
v___x_1770_ = v_reuseFailAlloc_1771_;
goto v_reusejp_1769_;
}
v_reusejp_1769_:
{
return v___x_1770_;
}
}
}
}
v_resetjp_1784_:
{
if (!lean_is_scalar(v_fst_1783_))
{
lean_object* v_val_1787_; 
v_val_1787_ = lean_ctor_get(v_fst_1783_, 0);
lean_inc(v_val_1787_);
lean_dec_ref_known(v_fst_1783_, 1);
if (lean_obj_tag(v_val_1787_) == 1)
{
lean_object* v_val_1788_; lean_object* v___x_1790_; uint8_t v_isShared_1791_; uint8_t v_isSharedCheck_1799_; 
lean_dec_ref(v___x_1755_);
lean_dec(v_structName_1752_);
v_val_1788_ = lean_ctor_get(v_val_1787_, 0);
v_isSharedCheck_1799_ = !lean_is_exclusive(v_val_1787_);
if (v_isSharedCheck_1799_ == 0)
{
v___x_1790_ = v_val_1787_;
v_isShared_1791_ = v_isSharedCheck_1799_;
goto v_resetjp_1789_;
}
else
{
lean_inc(v_val_1788_);
lean_dec(v_val_1787_);
v___x_1790_ = lean_box(0);
v_isShared_1791_ = v_isSharedCheck_1799_;
goto v_resetjp_1789_;
}
v_resetjp_1789_:
{
lean_object* v_structName_1792_; lean_object* v___x_1794_; 
v_structName_1792_ = lean_ctor_get(v_val_1788_, 0);
lean_inc(v_structName_1792_);
lean_dec(v_val_1788_);
if (v_isShared_1791_ == 0)
{
lean_ctor_set(v___x_1790_, 0, v_structName_1792_);
v___x_1794_ = v___x_1790_;
goto v_reusejp_1793_;
}
else
{
lean_object* v_reuseFailAlloc_1798_; 
v_reuseFailAlloc_1798_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1798_, 0, v_structName_1792_);
v___x_1794_ = v_reuseFailAlloc_1798_;
goto v_reusejp_1793_;
}
v_reusejp_1793_:
{
lean_object* v___x_1796_; 
if (v_isShared_1786_ == 0)
{
lean_ctor_set(v___x_1785_, 1, v_a_1753_);
lean_ctor_set(v___x_1785_, 0, v___x_1794_);
v___x_1796_ = v___x_1785_;
goto v_reusejp_1795_;
}
else
{
lean_object* v_reuseFailAlloc_1797_; 
v_reuseFailAlloc_1797_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1797_, 0, v___x_1794_);
lean_ctor_set(v_reuseFailAlloc_1797_, 1, v_a_1753_);
v___x_1796_ = v_reuseFailAlloc_1797_;
goto v_reusejp_1795_;
}
v_reusejp_1795_:
{
return v___x_1796_;
}
}
}
}
else
{
lean_dec(v_val_1787_);
lean_del_object(v___x_1785_);
goto v___jp_1756_;
}
}
else
{
lean_del_object(v___x_1785_);
goto v___jp_1756_;
}
}
}
else
{
lean_object* v___x_1802_; lean_object* v___x_1803_; 
lean_dec(v_structName_1752_);
v___x_1802_ = lean_box(0);
v___x_1803_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1803_, 0, v___x_1802_);
lean_ctor_set(v___x_1803_, 1, v_a_1753_);
return v___x_1803_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Structure_0__Lean_findParentProjStruct_x3f_go_spec__0(lean_object* v_env_1804_, lean_object* v_projName_1805_, lean_object* v_as_1806_, size_t v_sz_1807_, size_t v_i_1808_, lean_object* v_b_1809_, lean_object* v___y_1810_){
_start:
{
uint8_t v___x_1811_; 
v___x_1811_ = lean_usize_dec_lt(v_i_1808_, v_sz_1807_);
if (v___x_1811_ == 0)
{
lean_object* v___x_1812_; 
v___x_1812_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1812_, 0, v_b_1809_);
lean_ctor_set(v___x_1812_, 1, v___y_1810_);
return v___x_1812_;
}
else
{
lean_object* v_a_1813_; lean_object* v_structName_1814_; lean_object* v___x_1815_; lean_object* v_fst_1816_; lean_object* v_snd_1817_; lean_object* v___x_1819_; uint8_t v_isShared_1820_; uint8_t v_isSharedCheck_1831_; 
lean_dec_ref(v_b_1809_);
v_a_1813_ = lean_array_uget_borrowed(v_as_1806_, v_i_1808_);
v_structName_1814_ = lean_ctor_get(v_a_1813_, 0);
lean_inc(v_structName_1814_);
v___x_1815_ = l___private_Lean_Structure_0__Lean_findParentProjStruct_x3f_go(v_env_1804_, v_projName_1805_, v_structName_1814_, v___y_1810_);
v_fst_1816_ = lean_ctor_get(v___x_1815_, 0);
v_snd_1817_ = lean_ctor_get(v___x_1815_, 1);
v_isSharedCheck_1831_ = !lean_is_exclusive(v___x_1815_);
if (v_isSharedCheck_1831_ == 0)
{
v___x_1819_ = v___x_1815_;
v_isShared_1820_ = v_isSharedCheck_1831_;
goto v_resetjp_1818_;
}
else
{
lean_inc(v_snd_1817_);
lean_inc(v_fst_1816_);
lean_dec(v___x_1815_);
v___x_1819_ = lean_box(0);
v_isShared_1820_ = v_isSharedCheck_1831_;
goto v_resetjp_1818_;
}
v_resetjp_1818_:
{
lean_object* v___x_1821_; 
v___x_1821_ = lean_box(0);
if (!lean_is_scalar(v_fst_1816_))
{
lean_object* v___x_1826_; lean_object* v___x_1828_; 
v___x_1826_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1826_, 0, v_fst_1816_);
if (v_isShared_1820_ == 0)
{
lean_ctor_set(v___x_1819_, 1, v___x_1821_);
lean_ctor_set(v___x_1819_, 0, v___x_1826_);
v___x_1828_ = v___x_1819_;
goto v_reusejp_1827_;
}
else
{
lean_object* v_reuseFailAlloc_1830_; 
v_reuseFailAlloc_1830_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1830_, 0, v___x_1826_);
lean_ctor_set(v_reuseFailAlloc_1830_, 1, v___x_1821_);
v___x_1828_ = v_reuseFailAlloc_1830_;
goto v_reusejp_1827_;
}
v_reusejp_1827_:
{
lean_object* v___x_1829_; 
v___x_1829_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1829_, 0, v___x_1828_);
lean_ctor_set(v___x_1829_, 1, v_snd_1817_);
return v___x_1829_;
}
}
else
{
lean_object* v___x_1822_; size_t v___x_1823_; size_t v___x_1824_; 
lean_del_object(v___x_1819_);
v___x_1822_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_findField_x3f_spec__1___closed__0));
v___x_1823_ = ((size_t)1ULL);
v___x_1824_ = lean_usize_add(v_i_1808_, v___x_1823_);
v_i_1808_ = v___x_1824_;
v_b_1809_ = v___x_1822_;
v___y_1810_ = v_snd_1817_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Structure_0__Lean_findParentProjStruct_x3f_go_spec__0___boxed(lean_object* v_env_1832_, lean_object* v_projName_1833_, lean_object* v_as_1834_, lean_object* v_sz_1835_, lean_object* v_i_1836_, lean_object* v_b_1837_, lean_object* v___y_1838_){
_start:
{
size_t v_sz_boxed_1839_; size_t v_i_boxed_1840_; lean_object* v_res_1841_; 
v_sz_boxed_1839_ = lean_unbox_usize(v_sz_1835_);
lean_dec(v_sz_1835_);
v_i_boxed_1840_ = lean_unbox_usize(v_i_1836_);
lean_dec(v_i_1836_);
v_res_1841_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Structure_0__Lean_findParentProjStruct_x3f_go_spec__0(v_env_1832_, v_projName_1833_, v_as_1834_, v_sz_boxed_1839_, v_i_boxed_1840_, v_b_1837_, v___y_1838_);
lean_dec_ref(v_as_1834_);
lean_dec(v_projName_1833_);
lean_dec_ref(v_env_1832_);
return v_res_1841_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_findParentProjStruct_x3f_go___boxed(lean_object* v_env_1842_, lean_object* v_projName_1843_, lean_object* v_structName_1844_, lean_object* v_a_1845_){
_start:
{
lean_object* v_res_1846_; 
v_res_1846_ = l___private_Lean_Structure_0__Lean_findParentProjStruct_x3f_go(v_env_1842_, v_projName_1843_, v_structName_1844_, v_a_1845_);
lean_dec(v_projName_1843_);
lean_dec_ref(v_env_1842_);
return v_res_1846_;
}
}
LEAN_EXPORT lean_object* l_Lean_findParentProjStruct_x3f(lean_object* v_env_1847_, lean_object* v_structName_1848_, lean_object* v_projName_1849_){
_start:
{
lean_object* v___x_1850_; lean_object* v___x_1851_; lean_object* v_fst_1852_; 
v___x_1850_ = l_Lean_NameSet_empty;
v___x_1851_ = l___private_Lean_Structure_0__Lean_findParentProjStruct_x3f_go(v_env_1847_, v_projName_1849_, v_structName_1848_, v___x_1850_);
v_fst_1852_ = lean_ctor_get(v___x_1851_, 0);
lean_inc(v_fst_1852_);
lean_dec_ref(v___x_1851_);
return v_fst_1852_;
}
}
LEAN_EXPORT lean_object* l_Lean_findParentProjStruct_x3f___boxed(lean_object* v_env_1853_, lean_object* v_structName_1854_, lean_object* v_projName_1855_){
_start:
{
lean_object* v_res_1856_; 
v_res_1856_ = l_Lean_findParentProjStruct_x3f(v_env_1853_, v_structName_1854_, v_projName_1855_);
lean_dec(v_projName_1855_);
lean_dec_ref(v_env_1853_);
return v_res_1856_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFlatCtorOfStructCtorName(lean_object* v_structCtorName_1860_){
_start:
{
lean_object* v___x_1861_; lean_object* v___x_1862_; 
v___x_1861_ = ((lean_object*)(l_Lean_mkFlatCtorOfStructCtorName___closed__1));
v___x_1862_ = l_Lean_Name_append(v_structCtorName_1860_, v___x_1861_);
return v___x_1862_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Structure_0__Lean_getStructureFieldsFlattenedAux_spec__0(lean_object* v_env_1863_, lean_object* v_structName_1864_, uint8_t v_includeSubobjectFields_1865_, lean_object* v_as_1866_, size_t v_i_1867_, size_t v_stop_1868_, lean_object* v_b_1869_){
_start:
{
lean_object* v___y_1871_; uint8_t v___x_1875_; 
v___x_1875_ = lean_usize_dec_eq(v_i_1867_, v_stop_1868_);
if (v___x_1875_ == 0)
{
lean_object* v___x_1876_; lean_object* v___x_1877_; 
v___x_1876_ = lean_array_uget_borrowed(v_as_1866_, v_i_1867_);
lean_inc(v___x_1876_);
lean_inc(v_structName_1864_);
v___x_1877_ = l_Lean_isSubobjectField_x3f(v_env_1863_, v_structName_1864_, v___x_1876_);
if (!lean_is_scalar(v___x_1877_))
{
if (v_includeSubobjectFields_1865_ == 0)
{
lean_object* v_val_1879_; lean_object* v___x_1880_; 
v_val_1879_ = lean_ctor_get(v___x_1877_, 0);
lean_inc(v_val_1879_);
lean_dec_ref_known(v___x_1877_, 1);
v___x_1880_ = l___private_Lean_Structure_0__Lean_getStructureFieldsFlattenedAux(v_env_1863_, v_val_1879_, v_b_1869_, v_includeSubobjectFields_1865_);
v___y_1871_ = v___x_1880_;
goto v___jp_1870_;
}
else
{
lean_object* v_val_1881_; lean_object* v___x_1882_; lean_object* v___x_1883_; 
v_val_1881_ = lean_ctor_get(v___x_1877_, 0);
lean_inc(v_val_1881_);
lean_dec_ref_known(v___x_1877_, 1);
lean_inc(v___x_1876_);
v___x_1882_ = lean_array_push(v_b_1869_, v___x_1876_);
v___x_1883_ = l___private_Lean_Structure_0__Lean_getStructureFieldsFlattenedAux(v_env_1863_, v_val_1881_, v___x_1882_, v_includeSubobjectFields_1865_);
v___y_1871_ = v___x_1883_;
goto v___jp_1870_;
}
}
else
{
lean_object* v___x_1878_; 
lean_inc(v___x_1876_);
v___x_1878_ = lean_array_push(v_b_1869_, v___x_1876_);
v___y_1871_ = v___x_1878_;
goto v___jp_1870_;
}
}
else
{
lean_dec(v_structName_1864_);
return v_b_1869_;
}
v___jp_1870_:
{
size_t v___x_1872_; size_t v___x_1873_; 
v___x_1872_ = ((size_t)1ULL);
v___x_1873_ = lean_usize_add(v_i_1867_, v___x_1872_);
v_i_1867_ = v___x_1873_;
v_b_1869_ = v___y_1871_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_getStructureFieldsFlattenedAux(lean_object* v_env_1884_, lean_object* v_structName_1885_, lean_object* v_fullNames_1886_, uint8_t v_includeSubobjectFields_1887_){
_start:
{
lean_object* v___x_1888_; lean_object* v___x_1889_; lean_object* v___x_1890_; uint8_t v___x_1891_; 
lean_inc(v_structName_1885_);
v___x_1888_ = l_Lean_getStructureFields(v_env_1884_, v_structName_1885_);
v___x_1889_ = lean_unsigned_to_nat(0u);
v___x_1890_ = lean_array_get_size(v___x_1888_);
v___x_1891_ = lean_nat_dec_lt(v___x_1889_, v___x_1890_);
if (v___x_1891_ == 0)
{
lean_dec_ref(v___x_1888_);
lean_dec(v_structName_1885_);
return v_fullNames_1886_;
}
else
{
size_t v___x_1892_; size_t v___x_1893_; lean_object* v___x_1894_; 
v___x_1892_ = ((size_t)0ULL);
v___x_1893_ = lean_usize_of_nat(v___x_1890_);
v___x_1894_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Structure_0__Lean_getStructureFieldsFlattenedAux_spec__0(v_env_1884_, v_structName_1885_, v_includeSubobjectFields_1887_, v___x_1888_, v___x_1892_, v___x_1893_, v_fullNames_1886_);
lean_dec_ref(v___x_1888_);
return v___x_1894_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_getStructureFieldsFlattenedAux___boxed(lean_object* v_env_1895_, lean_object* v_structName_1896_, lean_object* v_fullNames_1897_, lean_object* v_includeSubobjectFields_1898_){
_start:
{
uint8_t v_includeSubobjectFields_boxed_1899_; lean_object* v_res_1900_; 
v_includeSubobjectFields_boxed_1899_ = lean_unbox(v_includeSubobjectFields_1898_);
v_res_1900_ = l___private_Lean_Structure_0__Lean_getStructureFieldsFlattenedAux(v_env_1895_, v_structName_1896_, v_fullNames_1897_, v_includeSubobjectFields_boxed_1899_);
lean_dec_ref(v_env_1895_);
return v_res_1900_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Structure_0__Lean_getStructureFieldsFlattenedAux_spec__0___boxed(lean_object* v_env_1901_, lean_object* v_structName_1902_, lean_object* v_includeSubobjectFields_1903_, lean_object* v_as_1904_, lean_object* v_i_1905_, lean_object* v_stop_1906_, lean_object* v_b_1907_){
_start:
{
uint8_t v_includeSubobjectFields_boxed_1908_; size_t v_i_boxed_1909_; size_t v_stop_boxed_1910_; lean_object* v_res_1911_; 
v_includeSubobjectFields_boxed_1908_ = lean_unbox(v_includeSubobjectFields_1903_);
v_i_boxed_1909_ = lean_unbox_usize(v_i_1905_);
lean_dec(v_i_1905_);
v_stop_boxed_1910_ = lean_unbox_usize(v_stop_1906_);
lean_dec(v_stop_1906_);
v_res_1911_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Structure_0__Lean_getStructureFieldsFlattenedAux_spec__0(v_env_1901_, v_structName_1902_, v_includeSubobjectFields_boxed_1908_, v_as_1904_, v_i_boxed_1909_, v_stop_boxed_1910_, v_b_1907_);
lean_dec_ref(v_as_1904_);
lean_dec_ref(v_env_1901_);
return v_res_1911_;
}
}
LEAN_EXPORT lean_object* l_Lean_getStructureFieldsFlattened(lean_object* v_env_1912_, lean_object* v_structName_1913_, uint8_t v_includeSubobjectFields_1914_){
_start:
{
lean_object* v___x_1915_; lean_object* v___x_1916_; 
v___x_1915_ = ((lean_object*)(l_Lean_instInhabitedStructureInfo_default___closed__0));
v___x_1916_ = l___private_Lean_Structure_0__Lean_getStructureFieldsFlattenedAux(v_env_1912_, v_structName_1913_, v___x_1915_, v_includeSubobjectFields_1914_);
return v___x_1916_;
}
}
LEAN_EXPORT lean_object* l_Lean_getStructureFieldsFlattened___boxed(lean_object* v_env_1917_, lean_object* v_structName_1918_, lean_object* v_includeSubobjectFields_1919_){
_start:
{
uint8_t v_includeSubobjectFields_boxed_1920_; lean_object* v_res_1921_; 
v_includeSubobjectFields_boxed_1920_ = lean_unbox(v_includeSubobjectFields_1919_);
v_res_1921_ = l_Lean_getStructureFieldsFlattened(v_env_1917_, v_structName_1918_, v_includeSubobjectFields_boxed_1920_);
lean_dec_ref(v_env_1917_);
return v_res_1921_;
}
}
LEAN_EXPORT uint8_t l_Lean_isStructure(lean_object* v_env_1922_, lean_object* v_constName_1923_){
_start:
{
lean_object* v___x_1924_; 
v___x_1924_ = l_Lean_getStructureInfo_x3f(v_env_1922_, v_constName_1923_);
if (!lean_is_scalar(v___x_1924_))
{
uint8_t v___x_1926_; 
lean_dec_ref_known(v___x_1924_, 1);
v___x_1926_ = 1;
return v___x_1926_;
}
else
{
uint8_t v___x_1925_; 
v___x_1925_ = 0;
return v___x_1925_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isStructure___boxed(lean_object* v_env_1927_, lean_object* v_constName_1928_){
_start:
{
uint8_t v_res_1929_; lean_object* v_r_1930_; 
v_res_1929_ = l_Lean_isStructure(v_env_1927_, v_constName_1928_);
lean_dec_ref(v_env_1927_);
v_r_1930_ = lean_box(v_res_1929_);
return v_r_1930_;
}
}
LEAN_EXPORT lean_object* l_Lean_getProjFnForField_x3f(lean_object* v_env_1931_, lean_object* v_structName_1932_, lean_object* v_fieldName_1933_){
_start:
{
lean_object* v___x_1934_; 
v___x_1934_ = l_Lean_getFieldInfo_x3f(v_env_1931_, v_structName_1932_, v_fieldName_1933_);
if (lean_obj_tag(v___x_1934_) == 1)
{
lean_object* v_val_1935_; lean_object* v___x_1937_; uint8_t v_isShared_1938_; uint8_t v_isSharedCheck_1943_; 
v_val_1935_ = lean_ctor_get(v___x_1934_, 0);
v_isSharedCheck_1943_ = !lean_is_exclusive(v___x_1934_);
if (v_isSharedCheck_1943_ == 0)
{
v___x_1937_ = v___x_1934_;
v_isShared_1938_ = v_isSharedCheck_1943_;
goto v_resetjp_1936_;
}
else
{
lean_inc(v_val_1935_);
lean_dec(v___x_1934_);
v___x_1937_ = lean_box(0);
v_isShared_1938_ = v_isSharedCheck_1943_;
goto v_resetjp_1936_;
}
v_resetjp_1936_:
{
lean_object* v_projFn_1939_; lean_object* v___x_1941_; 
v_projFn_1939_ = lean_ctor_get(v_val_1935_, 1);
lean_inc(v_projFn_1939_);
lean_dec(v_val_1935_);
if (v_isShared_1938_ == 0)
{
lean_ctor_set(v___x_1937_, 0, v_projFn_1939_);
v___x_1941_ = v___x_1937_;
goto v_reusejp_1940_;
}
else
{
lean_object* v_reuseFailAlloc_1942_; 
v_reuseFailAlloc_1942_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1942_, 0, v_projFn_1939_);
v___x_1941_ = v_reuseFailAlloc_1942_;
goto v_reusejp_1940_;
}
v_reusejp_1940_:
{
return v___x_1941_;
}
}
}
else
{
lean_object* v___x_1944_; 
lean_dec(v___x_1934_);
v___x_1944_ = lean_box(0);
return v___x_1944_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getProjFnForField_x3f___boxed(lean_object* v_env_1945_, lean_object* v_structName_1946_, lean_object* v_fieldName_1947_){
_start:
{
lean_object* v_res_1948_; 
v_res_1948_ = l_Lean_getProjFnForField_x3f(v_env_1945_, v_structName_1946_, v_fieldName_1947_);
lean_dec_ref(v_env_1945_);
return v_res_1948_;
}
}
LEAN_EXPORT lean_object* l_Lean_getProjFnInfoForField_x3f(lean_object* v_env_1949_, lean_object* v_structName_1950_, lean_object* v_fieldName_1951_){
_start:
{
lean_object* v___x_1952_; 
v___x_1952_ = l_Lean_getProjFnForField_x3f(v_env_1949_, v_structName_1950_, v_fieldName_1951_);
if (lean_obj_tag(v___x_1952_) == 1)
{
lean_object* v_val_1953_; lean_object* v___x_1954_; 
v_val_1953_ = lean_ctor_get(v___x_1952_, 0);
lean_inc_n(v_val_1953_, 2);
lean_dec_ref_known(v___x_1952_, 1);
v___x_1954_ = l_Lean_Environment_getProjectionFnInfo_x3f(v_env_1949_, v_val_1953_);
if (!lean_is_scalar(v___x_1954_))
{
lean_object* v_val_1956_; lean_object* v___x_1958_; uint8_t v_isShared_1959_; uint8_t v_isSharedCheck_1964_; 
v_val_1956_ = lean_ctor_get(v___x_1954_, 0);
v_isSharedCheck_1964_ = !lean_is_exclusive(v___x_1954_);
if (v_isSharedCheck_1964_ == 0)
{
v___x_1958_ = v___x_1954_;
v_isShared_1959_ = v_isSharedCheck_1964_;
goto v_resetjp_1957_;
}
else
{
lean_inc(v_val_1956_);
lean_dec(v___x_1954_);
v___x_1958_ = lean_box(0);
v_isShared_1959_ = v_isSharedCheck_1964_;
goto v_resetjp_1957_;
}
v_resetjp_1957_:
{
lean_object* v___x_1960_; lean_object* v___x_1962_; 
v___x_1960_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1960_, 0, v_val_1953_);
lean_ctor_set(v___x_1960_, 1, v_val_1956_);
if (v_isShared_1959_ == 0)
{
lean_ctor_set(v___x_1958_, 0, v___x_1960_);
v___x_1962_ = v___x_1958_;
goto v_reusejp_1961_;
}
else
{
lean_object* v_reuseFailAlloc_1963_; 
v_reuseFailAlloc_1963_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1963_, 0, v___x_1960_);
v___x_1962_ = v_reuseFailAlloc_1963_;
goto v_reusejp_1961_;
}
v_reusejp_1961_:
{
return v___x_1962_;
}
}
}
else
{
lean_object* v___x_1955_; 
lean_dec(v_val_1953_);
v___x_1955_ = lean_box(0);
return v___x_1955_;
}
}
else
{
lean_object* v___x_1965_; 
lean_dec(v___x_1952_);
v___x_1965_ = lean_box(0);
return v___x_1965_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getProjFnInfoForField_x3f___boxed(lean_object* v_env_1966_, lean_object* v_structName_1967_, lean_object* v_fieldName_1968_){
_start:
{
lean_object* v_res_1969_; 
v_res_1969_ = l_Lean_getProjFnInfoForField_x3f(v_env_1966_, v_structName_1967_, v_fieldName_1968_);
lean_dec_ref(v_env_1966_);
return v_res_1969_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefaultFnOfProjFn(lean_object* v_projFn_1973_){
_start:
{
lean_object* v___x_1974_; lean_object* v___x_1975_; 
v___x_1974_ = ((lean_object*)(l_Lean_mkDefaultFnOfProjFn___closed__1));
v___x_1975_ = l_Lean_Name_append(v_projFn_1973_, v___x_1974_);
return v___x_1975_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkInheritedDefaultFnOfProjFn(lean_object* v_projFn_1979_){
_start:
{
lean_object* v___x_1980_; lean_object* v___x_1981_; 
v___x_1980_ = ((lean_object*)(l_Lean_mkInheritedDefaultFnOfProjFn___closed__1));
v___x_1981_ = l_Lean_Name_append(v_projFn_1979_, v___x_1980_);
return v___x_1981_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_getFnForFieldUsing_x3f(lean_object* v_mkName_1982_, lean_object* v_env_1983_, lean_object* v_structName_1984_, lean_object* v_fieldName_1985_){
_start:
{
lean_object* v___x_1986_; 
lean_inc(v_fieldName_1985_);
lean_inc(v_structName_1984_);
v___x_1986_ = l_Lean_getProjFnForField_x3f(v_env_1983_, v_structName_1984_, v_fieldName_1985_);
if (lean_obj_tag(v___x_1986_) == 1)
{
lean_object* v_val_1987_; lean_object* v___x_1989_; uint8_t v_isShared_1990_; uint8_t v_isSharedCheck_1998_; 
lean_dec(v_fieldName_1985_);
lean_dec(v_structName_1984_);
v_val_1987_ = lean_ctor_get(v___x_1986_, 0);
v_isSharedCheck_1998_ = !lean_is_exclusive(v___x_1986_);
if (v_isSharedCheck_1998_ == 0)
{
v___x_1989_ = v___x_1986_;
v_isShared_1990_ = v_isSharedCheck_1998_;
goto v_resetjp_1988_;
}
else
{
lean_inc(v_val_1987_);
lean_dec(v___x_1986_);
v___x_1989_ = lean_box(0);
v_isShared_1990_ = v_isSharedCheck_1998_;
goto v_resetjp_1988_;
}
v_resetjp_1988_:
{
lean_object* v_defFn_1991_; uint8_t v___x_1992_; uint8_t v___x_1993_; 
v_defFn_1991_ = lean_apply_1(v_mkName_1982_, v_val_1987_);
v___x_1992_ = 1;
v___x_1993_ = l_Lean_Environment_contains(v_env_1983_, v_defFn_1991_, v___x_1992_);
if (v___x_1993_ == 0)
{
lean_object* v___x_1994_; 
lean_dec(v_defFn_1991_);
lean_del_object(v___x_1989_);
v___x_1994_ = lean_box(0);
return v___x_1994_;
}
else
{
lean_object* v___x_1996_; 
if (v_isShared_1990_ == 0)
{
lean_ctor_set(v___x_1989_, 0, v_defFn_1991_);
v___x_1996_ = v___x_1989_;
goto v_reusejp_1995_;
}
else
{
lean_object* v_reuseFailAlloc_1997_; 
v_reuseFailAlloc_1997_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1997_, 0, v_defFn_1991_);
v___x_1996_ = v_reuseFailAlloc_1997_;
goto v_reusejp_1995_;
}
v_reusejp_1995_:
{
return v___x_1996_;
}
}
}
}
else
{
lean_object* v___x_1999_; lean_object* v_defFn_2000_; uint8_t v___x_2001_; uint8_t v___x_2002_; 
lean_dec(v___x_1986_);
v___x_1999_ = l_Lean_Name_append(v_structName_1984_, v_fieldName_1985_);
v_defFn_2000_ = lean_apply_1(v_mkName_1982_, v___x_1999_);
v___x_2001_ = 1;
v___x_2002_ = l_Lean_Environment_contains(v_env_1983_, v_defFn_2000_, v___x_2001_);
if (v___x_2002_ == 0)
{
lean_object* v___x_2003_; 
lean_dec(v_defFn_2000_);
v___x_2003_ = lean_box(0);
return v___x_2003_;
}
else
{
lean_object* v___x_2004_; 
v___x_2004_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2004_, 0, v_defFn_2000_);
return v___x_2004_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_getFnForFieldUsing_x3f___boxed(lean_object* v_mkName_2005_, lean_object* v_env_2006_, lean_object* v_structName_2007_, lean_object* v_fieldName_2008_){
_start:
{
lean_object* v_res_2009_; 
v_res_2009_ = l___private_Lean_Structure_0__Lean_getFnForFieldUsing_x3f(v_mkName_2005_, v_env_2006_, v_structName_2007_, v_fieldName_2008_);
lean_dec_ref(v_env_2006_);
return v_res_2009_;
}
}
LEAN_EXPORT lean_object* l_Lean_getDefaultFnForField_x3f(lean_object* v_env_2011_, lean_object* v_structName_2012_, lean_object* v_fieldName_2013_){
_start:
{
lean_object* v___x_2014_; lean_object* v___x_2015_; 
v___x_2014_ = ((lean_object*)(l_Lean_getDefaultFnForField_x3f___closed__0));
v___x_2015_ = l___private_Lean_Structure_0__Lean_getFnForFieldUsing_x3f(v___x_2014_, v_env_2011_, v_structName_2012_, v_fieldName_2013_);
return v___x_2015_;
}
}
LEAN_EXPORT lean_object* l_Lean_getDefaultFnForField_x3f___boxed(lean_object* v_env_2016_, lean_object* v_structName_2017_, lean_object* v_fieldName_2018_){
_start:
{
lean_object* v_res_2019_; 
v_res_2019_ = l_Lean_getDefaultFnForField_x3f(v_env_2016_, v_structName_2017_, v_fieldName_2018_);
lean_dec_ref(v_env_2016_);
return v_res_2019_;
}
}
LEAN_EXPORT lean_object* l_Lean_getEffectiveDefaultFnForField_x3f(lean_object* v_env_2021_, lean_object* v_structName_2022_, lean_object* v_fieldName_2023_){
_start:
{
lean_object* v___x_2024_; 
lean_inc(v_fieldName_2023_);
lean_inc(v_structName_2022_);
v___x_2024_ = l_Lean_getDefaultFnForField_x3f(v_env_2021_, v_structName_2022_, v_fieldName_2023_);
if (!lean_is_scalar(v___x_2024_))
{
lean_dec(v_fieldName_2023_);
lean_dec(v_structName_2022_);
return v___x_2024_;
}
else
{
lean_object* v___x_2025_; lean_object* v___x_2026_; 
v___x_2025_ = ((lean_object*)(l_Lean_getEffectiveDefaultFnForField_x3f___closed__0));
v___x_2026_ = l___private_Lean_Structure_0__Lean_getFnForFieldUsing_x3f(v___x_2025_, v_env_2021_, v_structName_2022_, v_fieldName_2023_);
return v___x_2026_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getEffectiveDefaultFnForField_x3f___boxed(lean_object* v_env_2027_, lean_object* v_structName_2028_, lean_object* v_fieldName_2029_){
_start:
{
lean_object* v_res_2030_; 
v_res_2030_ = l_Lean_getEffectiveDefaultFnForField_x3f(v_env_2027_, v_structName_2028_, v_fieldName_2029_);
lean_dec_ref(v_env_2027_);
return v_res_2030_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAutoParamFnOfProjFn(lean_object* v_projFn_2034_){
_start:
{
lean_object* v___x_2035_; lean_object* v___x_2036_; 
v___x_2035_ = ((lean_object*)(l_Lean_mkAutoParamFnOfProjFn___closed__1));
v___x_2036_ = l_Lean_Name_append(v_projFn_2034_, v___x_2035_);
return v___x_2036_;
}
}
LEAN_EXPORT lean_object* l_Lean_getAutoParamFnForField_x3f(lean_object* v_env_2038_, lean_object* v_structName_2039_, lean_object* v_fieldName_2040_){
_start:
{
lean_object* v___x_2041_; lean_object* v___x_2042_; 
v___x_2041_ = ((lean_object*)(l_Lean_getAutoParamFnForField_x3f___closed__0));
v___x_2042_ = l___private_Lean_Structure_0__Lean_getFnForFieldUsing_x3f(v___x_2041_, v_env_2038_, v_structName_2039_, v_fieldName_2040_);
return v___x_2042_;
}
}
LEAN_EXPORT lean_object* l_Lean_getAutoParamFnForField_x3f___boxed(lean_object* v_env_2043_, lean_object* v_structName_2044_, lean_object* v_fieldName_2045_){
_start:
{
lean_object* v_res_2046_; 
v_res_2046_ = l_Lean_getAutoParamFnForField_x3f(v_env_2043_, v_structName_2044_, v_fieldName_2045_);
lean_dec_ref(v_env_2043_);
return v_res_2046_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00__private_Lean_Structure_0__Lean_getPathToBaseStructure_x3f_go_spec__0(lean_object* v_path_2047_, lean_object* v_env_2048_, lean_object* v_baseStructName_2049_, lean_object* v_as_2050_, lean_object* v_i_2051_, lean_object* v___y_2052_){
_start:
{
lean_object* v_snd_2054_; lean_object* v___x_2058_; uint8_t v___x_2059_; 
v___x_2058_ = lean_array_get_size(v_as_2050_);
v___x_2059_ = lean_nat_dec_lt(v_i_2051_, v___x_2058_);
if (v___x_2059_ == 0)
{
lean_object* v___x_2060_; lean_object* v___x_2061_; 
lean_dec(v_i_2051_);
lean_dec(v_path_2047_);
v___x_2060_ = lean_box(0);
v___x_2061_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2061_, 0, v___x_2060_);
lean_ctor_set(v___x_2061_, 1, v___y_2052_);
return v___x_2061_;
}
else
{
lean_object* v___x_2062_; lean_object* v_subobject_x3f_2063_; 
v___x_2062_ = lean_array_fget_borrowed(v_as_2050_, v_i_2051_);
v_subobject_x3f_2063_ = lean_ctor_get(v___x_2062_, 2);
if (lean_obj_tag(v_subobject_x3f_2063_) == 1)
{
lean_object* v_projFn_2064_; lean_object* v_val_2065_; lean_object* v___x_2066_; lean_object* v___x_2067_; lean_object* v_fst_2068_; 
v_projFn_2064_ = lean_ctor_get(v___x_2062_, 1);
v_val_2065_ = lean_ctor_get(v_subobject_x3f_2063_, 0);
lean_inc(v_path_2047_);
lean_inc(v_projFn_2064_);
v___x_2066_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2066_, 0, v_projFn_2064_);
lean_ctor_set(v___x_2066_, 1, v_path_2047_);
lean_inc(v_val_2065_);
v___x_2067_ = l___private_Lean_Structure_0__Lean_getPathToBaseStructure_x3f_go(v_env_2048_, v_baseStructName_2049_, v_val_2065_, v___x_2066_, v___y_2052_);
v_fst_2068_ = lean_ctor_get(v___x_2067_, 0);
if (!lean_is_scalar(v_fst_2068_))
{
lean_dec(v_i_2051_);
lean_dec(v_path_2047_);
return v___x_2067_;
}
else
{
lean_object* v_snd_2069_; 
v_snd_2069_ = lean_ctor_get(v___x_2067_, 1);
lean_inc(v_snd_2069_);
lean_dec_ref(v___x_2067_);
v_snd_2054_ = v_snd_2069_;
goto v___jp_2053_;
}
}
else
{
v_snd_2054_ = v___y_2052_;
goto v___jp_2053_;
}
}
v___jp_2053_:
{
lean_object* v___x_2055_; lean_object* v___x_2056_; 
v___x_2055_ = lean_unsigned_to_nat(1u);
v___x_2056_ = lean_nat_add(v_i_2051_, v___x_2055_);
lean_dec(v_i_2051_);
v_i_2051_ = v___x_2056_;
v___y_2052_ = v_snd_2054_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_getPathToBaseStructure_x3f_go(lean_object* v_env_2070_, lean_object* v_baseStructName_2071_, lean_object* v_structName_2072_, lean_object* v_path_2073_, lean_object* v_a_2074_){
_start:
{
uint8_t v___x_2075_; 
v___x_2075_ = lean_name_eq(v_baseStructName_2071_, v_structName_2072_);
if (v___x_2075_ == 0)
{
uint8_t v___x_2076_; 
v___x_2076_ = l_Lean_NameSet_contains(v_a_2074_, v_structName_2072_);
if (v___x_2076_ == 0)
{
lean_object* v___x_2077_; lean_object* v___x_2078_; 
lean_inc(v_structName_2072_);
v___x_2077_ = l_Lean_NameSet_insert(v_a_2074_, v_structName_2072_);
v___x_2078_ = l_Lean_getStructureInfo_x3f(v_env_2070_, v_structName_2072_);
if (lean_obj_tag(v___x_2078_) == 1)
{
lean_object* v_val_2079_; lean_object* v_fieldInfo_2080_; lean_object* v_parentInfo_2081_; lean_object* v___x_2082_; lean_object* v___x_2083_; lean_object* v_fst_2084_; 
v_val_2079_ = lean_ctor_get(v___x_2078_, 0);
lean_inc(v_val_2079_);
lean_dec_ref_known(v___x_2078_, 1);
v_fieldInfo_2080_ = lean_ctor_get(v_val_2079_, 2);
lean_inc_ref(v_fieldInfo_2080_);
v_parentInfo_2081_ = lean_ctor_get(v_val_2079_, 3);
lean_inc_ref(v_parentInfo_2081_);
lean_dec(v_val_2079_);
v___x_2082_ = lean_unsigned_to_nat(0u);
lean_inc(v_path_2073_);
v___x_2083_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00__private_Lean_Structure_0__Lean_getPathToBaseStructure_x3f_go_spec__0(v_path_2073_, v_env_2070_, v_baseStructName_2071_, v_fieldInfo_2080_, v___x_2082_, v___x_2077_);
lean_dec_ref(v_fieldInfo_2080_);
v_fst_2084_ = lean_ctor_get(v___x_2083_, 0);
if (!lean_is_scalar(v_fst_2084_))
{
lean_dec_ref(v_parentInfo_2081_);
lean_dec(v_path_2073_);
return v___x_2083_;
}
else
{
lean_object* v_snd_2085_; lean_object* v___x_2086_; 
v_snd_2085_ = lean_ctor_get(v___x_2083_, 1);
lean_inc(v_snd_2085_);
lean_dec_ref(v___x_2083_);
v___x_2086_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00__private_Lean_Structure_0__Lean_getPathToBaseStructure_x3f_go_spec__1(v_path_2073_, v_env_2070_, v_baseStructName_2071_, v_parentInfo_2081_, v___x_2082_, v_snd_2085_);
lean_dec_ref(v_parentInfo_2081_);
return v___x_2086_;
}
}
else
{
lean_object* v___x_2087_; lean_object* v___x_2088_; 
lean_dec(v___x_2078_);
lean_dec(v_path_2073_);
v___x_2087_ = lean_box(0);
v___x_2088_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2088_, 0, v___x_2087_);
lean_ctor_set(v___x_2088_, 1, v___x_2077_);
return v___x_2088_;
}
}
else
{
lean_object* v___x_2089_; lean_object* v___x_2090_; 
lean_dec(v_path_2073_);
lean_dec(v_structName_2072_);
v___x_2089_ = lean_box(0);
v___x_2090_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2090_, 0, v___x_2089_);
lean_ctor_set(v___x_2090_, 1, v_a_2074_);
return v___x_2090_;
}
}
else
{
lean_object* v___x_2091_; lean_object* v___x_2092_; lean_object* v___x_2093_; 
lean_dec(v_structName_2072_);
v___x_2091_ = l_List_reverse___redArg(v_path_2073_);
v___x_2092_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2092_, 0, v___x_2091_);
v___x_2093_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2093_, 0, v___x_2092_);
lean_ctor_set(v___x_2093_, 1, v_a_2074_);
return v___x_2093_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00__private_Lean_Structure_0__Lean_getPathToBaseStructure_x3f_go_spec__1(lean_object* v_path_2094_, lean_object* v_env_2095_, lean_object* v_baseStructName_2096_, lean_object* v_as_2097_, lean_object* v_i_2098_, lean_object* v___y_2099_){
_start:
{
lean_object* v___x_2100_; uint8_t v___x_2101_; 
v___x_2100_ = lean_array_get_size(v_as_2097_);
v___x_2101_ = lean_nat_dec_lt(v_i_2098_, v___x_2100_);
if (v___x_2101_ == 0)
{
lean_object* v___x_2102_; lean_object* v___x_2103_; 
lean_dec(v_i_2098_);
lean_dec(v_path_2094_);
v___x_2102_ = lean_box(0);
v___x_2103_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2103_, 0, v___x_2102_);
lean_ctor_set(v___x_2103_, 1, v___y_2099_);
return v___x_2103_;
}
else
{
lean_object* v___x_2104_; lean_object* v_structName_2105_; lean_object* v_projFn_2106_; lean_object* v___x_2107_; lean_object* v___x_2108_; lean_object* v_fst_2109_; 
v___x_2104_ = lean_array_fget_borrowed(v_as_2097_, v_i_2098_);
v_structName_2105_ = lean_ctor_get(v___x_2104_, 0);
v_projFn_2106_ = lean_ctor_get(v___x_2104_, 1);
lean_inc(v_path_2094_);
lean_inc(v_projFn_2106_);
v___x_2107_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2107_, 0, v_projFn_2106_);
lean_ctor_set(v___x_2107_, 1, v_path_2094_);
lean_inc(v_structName_2105_);
v___x_2108_ = l___private_Lean_Structure_0__Lean_getPathToBaseStructure_x3f_go(v_env_2095_, v_baseStructName_2096_, v_structName_2105_, v___x_2107_, v___y_2099_);
v_fst_2109_ = lean_ctor_get(v___x_2108_, 0);
if (!lean_is_scalar(v_fst_2109_))
{
lean_dec(v_i_2098_);
lean_dec(v_path_2094_);
return v___x_2108_;
}
else
{
lean_object* v_snd_2110_; lean_object* v___x_2111_; lean_object* v___x_2112_; 
v_snd_2110_ = lean_ctor_get(v___x_2108_, 1);
lean_inc(v_snd_2110_);
lean_dec_ref(v___x_2108_);
v___x_2111_ = lean_unsigned_to_nat(1u);
v___x_2112_ = lean_nat_add(v_i_2098_, v___x_2111_);
lean_dec(v_i_2098_);
v_i_2098_ = v___x_2112_;
v___y_2099_ = v_snd_2110_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00__private_Lean_Structure_0__Lean_getPathToBaseStructure_x3f_go_spec__1___boxed(lean_object* v_path_2114_, lean_object* v_env_2115_, lean_object* v_baseStructName_2116_, lean_object* v_as_2117_, lean_object* v_i_2118_, lean_object* v___y_2119_){
_start:
{
lean_object* v_res_2120_; 
v_res_2120_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00__private_Lean_Structure_0__Lean_getPathToBaseStructure_x3f_go_spec__1(v_path_2114_, v_env_2115_, v_baseStructName_2116_, v_as_2117_, v_i_2118_, v___y_2119_);
lean_dec_ref(v_as_2117_);
lean_dec(v_baseStructName_2116_);
lean_dec_ref(v_env_2115_);
return v_res_2120_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00__private_Lean_Structure_0__Lean_getPathToBaseStructure_x3f_go_spec__0___boxed(lean_object* v_path_2121_, lean_object* v_env_2122_, lean_object* v_baseStructName_2123_, lean_object* v_as_2124_, lean_object* v_i_2125_, lean_object* v___y_2126_){
_start:
{
lean_object* v_res_2127_; 
v_res_2127_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00__private_Lean_Structure_0__Lean_getPathToBaseStructure_x3f_go_spec__0(v_path_2121_, v_env_2122_, v_baseStructName_2123_, v_as_2124_, v_i_2125_, v___y_2126_);
lean_dec_ref(v_as_2124_);
lean_dec(v_baseStructName_2123_);
lean_dec_ref(v_env_2122_);
return v_res_2127_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_getPathToBaseStructure_x3f_go___boxed(lean_object* v_env_2128_, lean_object* v_baseStructName_2129_, lean_object* v_structName_2130_, lean_object* v_path_2131_, lean_object* v_a_2132_){
_start:
{
lean_object* v_res_2133_; 
v_res_2133_ = l___private_Lean_Structure_0__Lean_getPathToBaseStructure_x3f_go(v_env_2128_, v_baseStructName_2129_, v_structName_2130_, v_path_2131_, v_a_2132_);
lean_dec(v_baseStructName_2129_);
lean_dec_ref(v_env_2128_);
return v_res_2133_;
}
}
LEAN_EXPORT lean_object* l_Lean_getPathToBaseStructure_x3f(lean_object* v_env_2134_, lean_object* v_baseStructName_2135_, lean_object* v_structName_2136_){
_start:
{
lean_object* v___x_2137_; lean_object* v___x_2138_; lean_object* v___x_2139_; lean_object* v_fst_2140_; 
v___x_2137_ = lean_box(0);
v___x_2138_ = l_Lean_NameSet_empty;
v___x_2139_ = l___private_Lean_Structure_0__Lean_getPathToBaseStructure_x3f_go(v_env_2134_, v_baseStructName_2135_, v_structName_2136_, v___x_2137_, v___x_2138_);
v_fst_2140_ = lean_ctor_get(v___x_2139_, 0);
lean_inc(v_fst_2140_);
lean_dec_ref(v___x_2139_);
return v_fst_2140_;
}
}
LEAN_EXPORT lean_object* l_Lean_getPathToBaseStructure_x3f___boxed(lean_object* v_env_2141_, lean_object* v_baseStructName_2142_, lean_object* v_structName_2143_){
_start:
{
lean_object* v_res_2144_; 
v_res_2144_ = l_Lean_getPathToBaseStructure_x3f(v_env_2141_, v_baseStructName_2142_, v_structName_2143_);
lean_dec(v_baseStructName_2142_);
lean_dec_ref(v_env_2141_);
return v_res_2144_;
}
}
LEAN_EXPORT uint8_t l_Lean_hasEta(lean_object* v_env_2145_, lean_object* v_constName_2146_){
_start:
{
uint8_t v___x_2147_; lean_object* v___x_2148_; 
v___x_2147_ = 0;
v___x_2148_ = l_Lean_Environment_find_x3f(v_env_2145_, v_constName_2146_, v___x_2147_);
if (lean_obj_tag(v___x_2148_) == 1)
{
lean_object* v_val_2149_; 
v_val_2149_ = lean_ctor_get(v___x_2148_, 0);
lean_inc(v_val_2149_);
lean_dec_ref_known(v___x_2148_, 1);
if (lean_obj_tag(v_val_2149_) == 5)
{
lean_object* v_val_2150_; uint8_t v_hasEta_2151_; 
v_val_2150_ = lean_ctor_get(v_val_2149_, 0);
lean_inc_ref(v_val_2150_);
lean_dec_ref_known(v_val_2149_, 1);
v_hasEta_2151_ = lean_ctor_get_uint8(v_val_2150_, sizeof(void*)*6 + 5);
lean_dec_ref(v_val_2150_);
return v_hasEta_2151_;
}
else
{
lean_dec(v_val_2149_);
return v___x_2147_;
}
}
else
{
lean_dec(v___x_2148_);
return v___x_2147_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_hasEta___boxed(lean_object* v_env_2152_, lean_object* v_constName_2153_){
_start:
{
uint8_t v_res_2154_; lean_object* v_r_2155_; 
v_res_2154_ = l_Lean_hasEta(v_env_2152_, v_constName_2153_);
lean_dec(v_constName_2153_);
lean_dec_ref(v_env_2152_);
v_r_2155_ = lean_box(v_res_2154_);
return v_r_2155_;
}
}
LEAN_EXPORT uint8_t l_Lean_isNonRecStructure(lean_object* v_env_2156_, lean_object* v_constName_2157_){
_start:
{
uint8_t v___x_2158_; lean_object* v___x_2159_; 
v___x_2158_ = 0;
v___x_2159_ = l_Lean_Environment_find_x3f(v_env_2156_, v_constName_2157_, v___x_2158_);
if (lean_obj_tag(v___x_2159_) == 1)
{
lean_object* v_val_2160_; 
v_val_2160_ = lean_ctor_get(v___x_2159_, 0);
lean_inc(v_val_2160_);
lean_dec_ref_known(v___x_2159_, 1);
if (lean_obj_tag(v_val_2160_) == 5)
{
lean_object* v_val_2161_; lean_object* v_numIndices_2162_; lean_object* v_ctors_2163_; uint8_t v_isRec_2164_; lean_object* v___x_2165_; uint8_t v___x_2166_; 
v_val_2161_ = lean_ctor_get(v_val_2160_, 0);
lean_inc_ref(v_val_2161_);
lean_dec_ref_known(v_val_2160_, 1);
v_numIndices_2162_ = lean_ctor_get(v_val_2161_, 2);
lean_inc(v_numIndices_2162_);
v_ctors_2163_ = lean_ctor_get(v_val_2161_, 4);
lean_inc(v_ctors_2163_);
v_isRec_2164_ = lean_ctor_get_uint8(v_val_2161_, sizeof(void*)*6);
lean_dec_ref(v_val_2161_);
v___x_2165_ = lean_unsigned_to_nat(0u);
v___x_2166_ = lean_nat_dec_eq(v_numIndices_2162_, v___x_2165_);
lean_dec(v_numIndices_2162_);
if (v___x_2166_ == 0)
{
lean_dec(v_ctors_2163_);
return v___x_2166_;
}
else
{
if (lean_obj_tag(v_ctors_2163_) == 1)
{
lean_object* v_tail_2167_; 
v_tail_2167_ = lean_ctor_get(v_ctors_2163_, 1);
lean_inc(v_tail_2167_);
lean_dec_ref_known(v_ctors_2163_, 2);
if (lean_obj_tag(v_tail_2167_) == 0)
{
if (v_isRec_2164_ == 0)
{
return v___x_2166_;
}
else
{
return v___x_2158_;
}
}
else
{
lean_dec(v_tail_2167_);
return v___x_2158_;
}
}
else
{
lean_dec(v_ctors_2163_);
return v___x_2158_;
}
}
}
else
{
lean_dec(v_val_2160_);
return v___x_2158_;
}
}
else
{
lean_dec(v___x_2159_);
return v___x_2158_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isNonRecStructure___boxed(lean_object* v_env_2168_, lean_object* v_constName_2169_){
_start:
{
uint8_t v_res_2170_; lean_object* v_r_2171_; 
v_res_2170_ = l_Lean_isNonRecStructure(v_env_2168_, v_constName_2169_);
lean_dec(v_constName_2169_);
lean_dec_ref(v_env_2168_);
v_r_2171_ = lean_box(v_res_2170_);
return v_r_2171_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_getNonRecStructureCtor_x3f_spec__0(lean_object* v_msg_2172_){
_start:
{
lean_object* v___x_2173_; lean_object* v___x_2174_; 
v___x_2173_ = lean_box(0);
v___x_2174_ = lean_panic_fn_borrowed(v___x_2173_, v_msg_2172_);
return v___x_2174_;
}
}
static lean_object* _init_l_Lean_getNonRecStructureCtor_x3f___closed__1(void){
_start:
{
lean_object* v___x_2176_; lean_object* v___x_2177_; lean_object* v___x_2178_; lean_object* v___x_2179_; lean_object* v___x_2180_; lean_object* v___x_2181_; 
v___x_2176_ = ((lean_object*)(l_Lean_getStructureCtor___closed__2));
v___x_2177_ = lean_unsigned_to_nat(11u);
v___x_2178_ = lean_unsigned_to_nat(396u);
v___x_2179_ = ((lean_object*)(l_Lean_getNonRecStructureCtor_x3f___closed__0));
v___x_2180_ = ((lean_object*)(l_Lean_registerStructure___closed__3));
v___x_2181_ = l_mkPanicMessageWithDecl(v___x_2180_, v___x_2179_, v___x_2178_, v___x_2177_, v___x_2176_);
return v___x_2181_;
}
}
LEAN_EXPORT lean_object* l_Lean_getNonRecStructureCtor_x3f(lean_object* v_env_2182_, lean_object* v_constName_2183_){
_start:
{
uint8_t v___x_2187_; lean_object* v___x_2188_; 
v___x_2187_ = 0;
v___x_2188_ = l_Lean_Environment_find_x3f(v_env_2182_, v_constName_2183_, v___x_2187_);
if (lean_obj_tag(v___x_2188_) == 1)
{
lean_object* v_val_2189_; 
v_val_2189_ = lean_ctor_get(v___x_2188_, 0);
lean_inc(v_val_2189_);
lean_dec_ref_known(v___x_2188_, 1);
if (lean_obj_tag(v_val_2189_) == 5)
{
lean_object* v_val_2190_; lean_object* v_numIndices_2191_; lean_object* v_ctors_2192_; uint8_t v_isRec_2193_; lean_object* v___x_2194_; uint8_t v___x_2195_; 
v_val_2190_ = lean_ctor_get(v_val_2189_, 0);
lean_inc_ref(v_val_2190_);
lean_dec_ref_known(v_val_2189_, 1);
v_numIndices_2191_ = lean_ctor_get(v_val_2190_, 2);
lean_inc(v_numIndices_2191_);
v_ctors_2192_ = lean_ctor_get(v_val_2190_, 4);
lean_inc(v_ctors_2192_);
v_isRec_2193_ = lean_ctor_get_uint8(v_val_2190_, sizeof(void*)*6);
lean_dec_ref(v_val_2190_);
v___x_2194_ = lean_unsigned_to_nat(0u);
v___x_2195_ = lean_nat_dec_eq(v_numIndices_2191_, v___x_2194_);
lean_dec(v_numIndices_2191_);
if (v___x_2195_ == 0)
{
lean_object* v___x_2196_; 
lean_dec(v_ctors_2192_);
v___x_2196_ = lean_box(0);
return v___x_2196_;
}
else
{
if (lean_obj_tag(v_ctors_2192_) == 1)
{
lean_object* v_tail_2197_; 
v_tail_2197_ = lean_ctor_get(v_ctors_2192_, 1);
if (lean_obj_tag(v_tail_2197_) == 0)
{
if (v_isRec_2193_ == 0)
{
lean_object* v_head_2198_; lean_object* v___x_2199_; 
v_head_2198_ = lean_ctor_get(v_ctors_2192_, 0);
lean_inc(v_head_2198_);
lean_dec_ref_known(v_ctors_2192_, 2);
v___x_2199_ = l_Lean_Environment_find_x3f(v_env_2182_, v_head_2198_, v_isRec_2193_);
lean_dec(v_head_2198_);
if (lean_obj_tag(v___x_2199_) == 1)
{
lean_object* v_val_2200_; lean_object* v___x_2202_; uint8_t v_isShared_2203_; uint8_t v_isSharedCheck_2208_; 
v_val_2200_ = lean_ctor_get(v___x_2199_, 0);
v_isSharedCheck_2208_ = !lean_is_exclusive(v___x_2199_);
if (v_isSharedCheck_2208_ == 0)
{
v___x_2202_ = v___x_2199_;
v_isShared_2203_ = v_isSharedCheck_2208_;
goto v_resetjp_2201_;
}
else
{
lean_inc(v_val_2200_);
lean_dec(v___x_2199_);
v___x_2202_ = lean_box(0);
v_isShared_2203_ = v_isSharedCheck_2208_;
goto v_resetjp_2201_;
}
v_resetjp_2201_:
{
if (lean_obj_tag(v_val_2200_) == 6)
{
lean_object* v_val_2204_; lean_object* v___x_2206_; 
v_val_2204_ = lean_ctor_get(v_val_2200_, 0);
lean_inc_ref(v_val_2204_);
lean_dec_ref_known(v_val_2200_, 1);
if (v_isShared_2203_ == 0)
{
lean_ctor_set(v___x_2202_, 0, v_val_2204_);
v___x_2206_ = v___x_2202_;
goto v_reusejp_2205_;
}
else
{
lean_object* v_reuseFailAlloc_2207_; 
v_reuseFailAlloc_2207_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2207_, 0, v_val_2204_);
v___x_2206_ = v_reuseFailAlloc_2207_;
goto v_reusejp_2205_;
}
v_reusejp_2205_:
{
return v___x_2206_;
}
}
else
{
lean_del_object(v___x_2202_);
lean_dec(v_val_2200_);
goto v___jp_2184_;
}
}
}
else
{
lean_dec(v___x_2199_);
goto v___jp_2184_;
}
}
else
{
lean_object* v___x_2209_; 
lean_dec_ref_known(v_ctors_2192_, 2);
v___x_2209_ = lean_box(0);
return v___x_2209_;
}
}
else
{
lean_object* v___x_2210_; 
lean_dec_ref_known(v_ctors_2192_, 2);
v___x_2210_ = lean_box(0);
return v___x_2210_;
}
}
else
{
lean_object* v___x_2211_; 
lean_dec(v_ctors_2192_);
v___x_2211_ = lean_box(0);
return v___x_2211_;
}
}
}
else
{
lean_object* v___x_2212_; 
lean_dec(v_val_2189_);
v___x_2212_ = lean_box(0);
return v___x_2212_;
}
}
else
{
lean_object* v___x_2213_; 
lean_dec(v___x_2188_);
v___x_2213_ = lean_box(0);
return v___x_2213_;
}
v___jp_2184_:
{
lean_object* v___x_2185_; lean_object* v___x_2186_; 
v___x_2185_ = lean_obj_once(&l_Lean_getNonRecStructureCtor_x3f___closed__1, &l_Lean_getNonRecStructureCtor_x3f___closed__1_once, _init_l_Lean_getNonRecStructureCtor_x3f___closed__1);
v___x_2186_ = l_panic___at___00Lean_getNonRecStructureCtor_x3f_spec__0(v___x_2185_);
return v___x_2186_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getNonRecStructureCtor_x3f___boxed(lean_object* v_env_2214_, lean_object* v_constName_2215_){
_start:
{
lean_object* v_res_2216_; 
v_res_2216_ = l_Lean_getNonRecStructureCtor_x3f(v_env_2214_, v_constName_2215_);
lean_dec(v_constName_2215_);
lean_dec_ref(v_env_2214_);
return v_res_2216_;
}
}
LEAN_EXPORT lean_object* l_Lean_getNonRecStructureNumFields(lean_object* v_env_2217_, lean_object* v_constName_2218_){
_start:
{
uint8_t v___x_2219_; lean_object* v___x_2220_; 
v___x_2219_ = 0;
v___x_2220_ = l_Lean_Environment_find_x3f(v_env_2217_, v_constName_2218_, v___x_2219_);
if (lean_obj_tag(v___x_2220_) == 1)
{
lean_object* v_val_2221_; 
v_val_2221_ = lean_ctor_get(v___x_2220_, 0);
lean_inc(v_val_2221_);
lean_dec_ref_known(v___x_2220_, 1);
if (lean_obj_tag(v_val_2221_) == 5)
{
lean_object* v_val_2222_; lean_object* v_numIndices_2223_; lean_object* v_ctors_2224_; uint8_t v_isRec_2225_; lean_object* v___x_2226_; uint8_t v___x_2227_; 
v_val_2222_ = lean_ctor_get(v_val_2221_, 0);
lean_inc_ref(v_val_2222_);
lean_dec_ref_known(v_val_2221_, 1);
v_numIndices_2223_ = lean_ctor_get(v_val_2222_, 2);
lean_inc(v_numIndices_2223_);
v_ctors_2224_ = lean_ctor_get(v_val_2222_, 4);
lean_inc(v_ctors_2224_);
v_isRec_2225_ = lean_ctor_get_uint8(v_val_2222_, sizeof(void*)*6);
lean_dec_ref(v_val_2222_);
v___x_2226_ = lean_unsigned_to_nat(0u);
v___x_2227_ = lean_nat_dec_eq(v_numIndices_2223_, v___x_2226_);
lean_dec(v_numIndices_2223_);
if (v___x_2227_ == 0)
{
lean_dec(v_ctors_2224_);
return v___x_2226_;
}
else
{
if (lean_obj_tag(v_ctors_2224_) == 1)
{
lean_object* v_tail_2228_; 
v_tail_2228_ = lean_ctor_get(v_ctors_2224_, 1);
if (lean_obj_tag(v_tail_2228_) == 0)
{
if (v_isRec_2225_ == 0)
{
lean_object* v_head_2229_; lean_object* v___x_2230_; 
v_head_2229_ = lean_ctor_get(v_ctors_2224_, 0);
lean_inc(v_head_2229_);
lean_dec_ref_known(v_ctors_2224_, 2);
v___x_2230_ = l_Lean_Environment_find_x3f(v_env_2217_, v_head_2229_, v_isRec_2225_);
lean_dec(v_head_2229_);
if (lean_obj_tag(v___x_2230_) == 1)
{
lean_object* v_val_2231_; 
v_val_2231_ = lean_ctor_get(v___x_2230_, 0);
lean_inc(v_val_2231_);
lean_dec_ref_known(v___x_2230_, 1);
if (lean_obj_tag(v_val_2231_) == 6)
{
lean_object* v_val_2232_; lean_object* v_numFields_2233_; 
v_val_2232_ = lean_ctor_get(v_val_2231_, 0);
lean_inc_ref(v_val_2232_);
lean_dec_ref_known(v_val_2231_, 1);
v_numFields_2233_ = lean_ctor_get(v_val_2232_, 4);
lean_inc(v_numFields_2233_);
lean_dec_ref(v_val_2232_);
return v_numFields_2233_;
}
else
{
lean_dec(v_val_2231_);
return v___x_2226_;
}
}
else
{
lean_dec(v___x_2230_);
return v___x_2226_;
}
}
else
{
lean_dec_ref_known(v_ctors_2224_, 2);
return v___x_2226_;
}
}
else
{
lean_dec_ref_known(v_ctors_2224_, 2);
return v___x_2226_;
}
}
else
{
lean_dec(v_ctors_2224_);
return v___x_2226_;
}
}
}
else
{
lean_object* v___x_2234_; 
lean_dec(v_val_2221_);
v___x_2234_ = lean_unsigned_to_nat(0u);
return v___x_2234_;
}
}
else
{
lean_object* v___x_2235_; 
lean_dec(v___x_2220_);
v___x_2235_ = lean_unsigned_to_nat(0u);
return v___x_2235_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getNonRecStructureNumFields___boxed(lean_object* v_env_2236_, lean_object* v_constName_2237_){
_start:
{
lean_object* v_res_2238_; 
v_res_2238_ = l_Lean_getNonRecStructureNumFields(v_env_2236_, v_constName_2237_);
lean_dec(v_constName_2237_);
lean_dec_ref(v_env_2236_);
return v_res_2238_;
}
}
static lean_object* _init_l_Lean_instInhabitedStructureResolutionState_default___closed__0(void){
_start:
{
lean_object* v___x_2239_; lean_object* v___x_2240_; 
v___x_2239_ = lean_obj_once(&l_Lean_instInhabitedStructureState_default___closed__0, &l_Lean_instInhabitedStructureState_default___closed__0_once, _init_l_Lean_instInhabitedStructureState_default___closed__0);
v___x_2240_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2240_, 0, v___x_2239_);
return v___x_2240_;
}
}
static lean_object* _init_l_Lean_instInhabitedStructureResolutionState_default(void){
_start:
{
lean_object* v___x_2241_; 
v___x_2241_ = lean_obj_once(&l_Lean_instInhabitedStructureResolutionState_default___closed__0, &l_Lean_instInhabitedStructureResolutionState_default___closed__0_once, _init_l_Lean_instInhabitedStructureResolutionState_default___closed__0);
return v___x_2241_;
}
}
static lean_object* _init_l_Lean_instInhabitedStructureResolutionState(void){
_start:
{
lean_object* v___x_2242_; 
v___x_2242_ = l_Lean_instInhabitedStructureResolutionState_default;
return v___x_2242_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__0_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2_(lean_object* v___x_2243_){
_start:
{
lean_object* v___x_2245_; 
v___x_2245_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2245_, 0, v___x_2243_);
return v___x_2245_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__0_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2____boxed(lean_object* v___x_2246_, lean_object* v___y_2247_){
_start:
{
lean_object* v_res_2248_; 
v_res_2248_ = l___private_Lean_Structure_0__Lean_initFn___lam__0_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2_(v___x_2246_);
return v_res_2248_;
}
}
static lean_object* _init_l___private_Lean_Structure_0__Lean_initFn___closed__0_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2249_; lean_object* v___f_2250_; 
v___x_2249_ = lean_obj_once(&l_Lean_instInhabitedStructureResolutionState_default___closed__0, &l_Lean_instInhabitedStructureResolutionState_default___closed__0_once, _init_l_Lean_instInhabitedStructureResolutionState_default___closed__0);
v___f_2250_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_initFn___lam__0_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2____boxed), 2, 1);
lean_closure_set(v___f_2250_, 0, v___x_2249_);
return v___f_2250_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_2256_; lean_object* v___x_2257_; lean_object* v___x_2258_; lean_object* v___x_2259_; uint8_t v___x_2260_; uint8_t v___x_2261_; lean_object* v___x_2262_; 
v___f_2256_ = lean_obj_once(&l___private_Lean_Structure_0__Lean_initFn___closed__0_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2_, &l___private_Lean_Structure_0__Lean_initFn___closed__0_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2__once, _init_l___private_Lean_Structure_0__Lean_initFn___closed__0_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2_);
v___x_2257_ = lean_box(0);
v___x_2258_ = lean_box(1);
v___x_2259_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_initFn___closed__2_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2_));
v___x_2260_ = 0;
v___x_2261_ = 1;
v___x_2262_ = l_Lean_registerEnvExtension___redArg(v___f_2256_, v___x_2257_, v___x_2258_, v___x_2259_, v___x_2260_, v___x_2261_);
return v___x_2262_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2____boxed(lean_object* v_a_2263_){
_start:
{
lean_object* v_res_2264_; 
v_res_2264_ = l___private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2_();
return v_res_2264_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_getStructureResolutionOrder_x3f(lean_object* v_env_2265_, lean_object* v_structName_2266_){
_start:
{
lean_object* v___x_2267_; lean_object* v_asyncMode_2268_; lean_object* v___x_2269_; lean_object* v___x_2270_; uint8_t v___x_2271_; lean_object* v___x_2272_; lean_object* v___x_2273_; 
v___x_2267_ = l_Lean_structureResolutionExt;
v_asyncMode_2268_ = lean_ctor_get(v___x_2267_, 2);
v___x_2269_ = l_Lean_instInhabitedStructureResolutionState_default;
v___x_2270_ = lean_box(0);
v___x_2271_ = 0;
v___x_2272_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2269_, v___x_2267_, v_env_2265_, v_asyncMode_2268_, v___x_2270_, v___x_2271_);
v___x_2273_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0___redArg(v___x_2272_, v_structName_2266_);
lean_dec(v___x_2272_);
return v___x_2273_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_getStructureResolutionOrder_x3f___boxed(lean_object* v_env_2274_, lean_object* v_structName_2275_){
_start:
{
lean_object* v_res_2276_; 
v_res_2276_ = l___private_Lean_Structure_0__Lean_getStructureResolutionOrder_x3f(v_env_2274_, v_structName_2275_);
lean_dec(v_structName_2275_);
lean_dec_ref(v_env_2274_);
return v_res_2276_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_setStructureResolutionOrder___redArg___lam__0(lean_object* v___x_2277_, lean_object* v___x_2278_, lean_object* v_structName_2279_, lean_object* v_resolutionOrder_2280_, lean_object* v_s_2281_){
_start:
{
lean_object* v___x_2282_; 
v___x_2282_ = l_Lean_PersistentHashMap_insert___redArg(v___x_2277_, v___x_2278_, v_s_2281_, v_structName_2279_, v_resolutionOrder_2280_);
return v___x_2282_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_setStructureResolutionOrder___redArg___lam__1(lean_object* v___f_2283_, lean_object* v_env_2284_){
_start:
{
lean_object* v___x_2285_; lean_object* v_asyncMode_2286_; lean_object* v___x_2287_; uint8_t v___x_2288_; lean_object* v___x_2289_; 
v___x_2285_ = l_Lean_structureResolutionExt;
v_asyncMode_2286_ = lean_ctor_get(v___x_2285_, 2);
v___x_2287_ = lean_box(0);
v___x_2288_ = 1;
v___x_2289_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v___x_2285_, v_env_2284_, v___f_2283_, v_asyncMode_2286_, v___x_2287_, v___x_2288_);
return v___x_2289_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_setStructureResolutionOrder___redArg(lean_object* v_inst_2290_, lean_object* v_structName_2291_, lean_object* v_resolutionOrder_2292_){
_start:
{
lean_object* v_modifyEnv_2293_; lean_object* v___x_2294_; lean_object* v___x_2295_; lean_object* v___f_2296_; lean_object* v___f_2297_; lean_object* v___x_2298_; 
v_modifyEnv_2293_ = lean_ctor_get(v_inst_2290_, 1);
lean_inc(v_modifyEnv_2293_);
lean_dec_ref(v_inst_2290_);
v___x_2294_ = ((lean_object*)(l_Lean_setStructureParents___redArg___closed__0));
v___x_2295_ = ((lean_object*)(l_Lean_setStructureParents___redArg___closed__1));
v___f_2296_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_setStructureResolutionOrder___redArg___lam__0), 5, 4);
lean_closure_set(v___f_2296_, 0, v___x_2294_);
lean_closure_set(v___f_2296_, 1, v___x_2295_);
lean_closure_set(v___f_2296_, 2, v_structName_2291_);
lean_closure_set(v___f_2296_, 3, v_resolutionOrder_2292_);
v___f_2297_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_setStructureResolutionOrder___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2297_, 0, v___f_2296_);
v___x_2298_ = lean_apply_1(v_modifyEnv_2293_, v___f_2297_);
return v___x_2298_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_setStructureResolutionOrder(lean_object* v_m_2299_, lean_object* v_inst_2300_, lean_object* v_structName_2301_, lean_object* v_resolutionOrder_2302_){
_start:
{
lean_object* v___x_2303_; 
v___x_2303_ = l___private_Lean_Structure_0__Lean_setStructureResolutionOrder___redArg(v_inst_2300_, v_structName_2301_, v_resolutionOrder_2302_);
return v___x_2303_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__0(lean_object* v___x_2321_, lean_object* v_resOrders_2322_, lean_object* v___x_2323_, lean_object* v_toPure_2324_, lean_object* v_____s_2325_){
_start:
{
lean_object* v_fst_2326_; lean_object* v___x_2328_; uint8_t v_isShared_2329_; uint8_t v_isSharedCheck_2341_; 
v_fst_2326_ = lean_ctor_get(v_____s_2325_, 0);
v_isSharedCheck_2341_ = !lean_is_exclusive(v_____s_2325_);
if (v_isSharedCheck_2341_ == 0)
{
lean_object* v_unused_2342_; 
v_unused_2342_ = lean_ctor_get(v_____s_2325_, 1);
lean_dec(v_unused_2342_);
v___x_2328_ = v_____s_2325_;
v_isShared_2329_ = v_isSharedCheck_2341_;
goto v_resetjp_2327_;
}
else
{
lean_inc(v_fst_2326_);
lean_dec(v_____s_2325_);
v___x_2328_ = lean_box(0);
v_isShared_2329_ = v_isSharedCheck_2341_;
goto v_resetjp_2327_;
}
v_resetjp_2327_:
{
if (!lean_is_scalar(v_fst_2326_))
{
lean_object* v_val_2339_; lean_object* v___x_2340_; 
lean_del_object(v___x_2328_);
v_val_2339_ = lean_ctor_get(v_fst_2326_, 0);
lean_inc(v_val_2339_);
lean_dec_ref_known(v_fst_2326_, 1);
v___x_2340_ = lean_apply_2(v_toPure_2324_, lean_box(0), v_val_2339_);
return v___x_2340_;
}
else
{
uint8_t v___x_2330_; lean_object* v___x_2331_; lean_object* v___x_2332_; lean_object* v___x_2333_; lean_object* v___x_2334_; lean_object* v___x_2336_; 
v___x_2330_ = 0;
v___x_2331_ = lean_unsigned_to_nat(0u);
v___x_2332_ = lean_array_get_borrowed(v___x_2321_, v_resOrders_2322_, v___x_2331_);
v___x_2333_ = lean_array_get_borrowed(v___x_2323_, v___x_2332_, v___x_2331_);
v___x_2334_ = lean_box(v___x_2330_);
lean_inc(v___x_2333_);
if (v_isShared_2329_ == 0)
{
lean_ctor_set(v___x_2328_, 1, v___x_2333_);
lean_ctor_set(v___x_2328_, 0, v___x_2334_);
v___x_2336_ = v___x_2328_;
goto v_reusejp_2335_;
}
else
{
lean_object* v_reuseFailAlloc_2338_; 
v_reuseFailAlloc_2338_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2338_, 0, v___x_2334_);
lean_ctor_set(v_reuseFailAlloc_2338_, 1, v___x_2333_);
v___x_2336_ = v_reuseFailAlloc_2338_;
goto v_reusejp_2335_;
}
v_reusejp_2335_:
{
lean_object* v___x_2337_; 
v___x_2337_ = lean_apply_2(v_toPure_2324_, lean_box(0), v___x_2336_);
return v___x_2337_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__0___boxed(lean_object* v___x_2343_, lean_object* v_resOrders_2344_, lean_object* v___x_2345_, lean_object* v_toPure_2346_, lean_object* v_____s_2347_){
_start:
{
lean_object* v_res_2348_; 
v_res_2348_ = l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__0(v___x_2343_, v_resOrders_2344_, v___x_2345_, v_toPure_2346_, v_____s_2347_);
lean_dec(v___x_2345_);
lean_dec_ref(v_resOrders_2344_);
lean_dec_ref(v___x_2343_);
return v_res_2348_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__1(lean_object* v_toPure_2349_, lean_object* v_____do__lift_2350_){
_start:
{
lean_object* v___x_2351_; 
v___x_2351_ = lean_apply_2(v_toPure_2349_, lean_box(0), v_____do__lift_2350_);
return v___x_2351_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__3(lean_object* v___x_2352_, lean_object* v_toPure_2353_, lean_object* v___x_2354_, lean_object* v_____s_2355_){
_start:
{
lean_object* v_fst_2356_; lean_object* v___x_2358_; uint8_t v_isShared_2359_; uint8_t v_isSharedCheck_2374_; 
v_fst_2356_ = lean_ctor_get(v_____s_2355_, 0);
v_isSharedCheck_2374_ = !lean_is_exclusive(v_____s_2355_);
if (v_isSharedCheck_2374_ == 0)
{
lean_object* v_unused_2375_; 
v_unused_2375_ = lean_ctor_get(v_____s_2355_, 1);
lean_dec(v_unused_2375_);
v___x_2358_ = v_____s_2355_;
v_isShared_2359_ = v_isSharedCheck_2374_;
goto v_resetjp_2357_;
}
else
{
lean_inc(v_fst_2356_);
lean_dec(v_____s_2355_);
v___x_2358_ = lean_box(0);
v_isShared_2359_ = v_isSharedCheck_2374_;
goto v_resetjp_2357_;
}
v_resetjp_2357_:
{
if (!lean_is_scalar(v_fst_2356_))
{
lean_object* v___x_2363_; 
lean_dec_ref(v___x_2352_);
lean_inc_ref(v_fst_2356_);
if (v_isShared_2359_ == 0)
{
lean_ctor_set(v___x_2358_, 1, v___x_2354_);
v___x_2363_ = v___x_2358_;
goto v_reusejp_2362_;
}
else
{
lean_object* v_reuseFailAlloc_2373_; 
v_reuseFailAlloc_2373_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2373_, 0, v_fst_2356_);
lean_ctor_set(v_reuseFailAlloc_2373_, 1, v___x_2354_);
v___x_2363_ = v_reuseFailAlloc_2373_;
goto v_reusejp_2362_;
}
v_reusejp_2362_:
{
lean_object* v___x_2365_; uint8_t v_isShared_2366_; uint8_t v_isSharedCheck_2371_; 
v_isSharedCheck_2371_ = !lean_is_exclusive(v_fst_2356_);
if (v_isSharedCheck_2371_ == 0)
{
lean_object* v_unused_2372_; 
v_unused_2372_ = lean_ctor_get(v_fst_2356_, 0);
lean_dec(v_unused_2372_);
v___x_2365_ = v_fst_2356_;
v_isShared_2366_ = v_isSharedCheck_2371_;
goto v_resetjp_2364_;
}
else
{
lean_dec(v_fst_2356_);
v___x_2365_ = lean_box(0);
v_isShared_2366_ = v_isSharedCheck_2371_;
goto v_resetjp_2364_;
}
v_resetjp_2364_:
{
lean_object* v___x_2368_; 
if (v_isShared_2366_ == 0)
{
lean_ctor_set_tag(v___x_2365_, 0);
lean_ctor_set(v___x_2365_, 0, v___x_2363_);
v___x_2368_ = v___x_2365_;
goto v_reusejp_2367_;
}
else
{
lean_object* v_reuseFailAlloc_2370_; 
v_reuseFailAlloc_2370_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2370_, 0, v___x_2363_);
v___x_2368_ = v_reuseFailAlloc_2370_;
goto v_reusejp_2367_;
}
v_reusejp_2367_:
{
lean_object* v___x_2369_; 
v___x_2369_ = lean_apply_2(v_toPure_2353_, lean_box(0), v___x_2368_);
return v___x_2369_;
}
}
}
}
else
{
lean_object* v___x_2360_; lean_object* v___x_2361_; 
lean_del_object(v___x_2358_);
v___x_2360_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2360_, 0, v___x_2352_);
v___x_2361_ = lean_apply_2(v_toPure_2353_, lean_box(0), v___x_2360_);
return v___x_2361_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__2(lean_object* v_toPure_2376_, lean_object* v_next_2377_, lean_object* v_G_2378_, lean_object* v_____do__lift_2379_){
_start:
{
if (lean_ptr_tag(v_____do__lift_2379_) == 0)
{
lean_object* v_a_2380_; lean_object* v___x_2381_; 
lean_dec(v_G_2378_);
v_a_2380_ = lean_ctor_get(v_____do__lift_2379_, 0);
lean_inc(v_a_2380_);
lean_dec_ref_known(v_____do__lift_2379_, 1);
v___x_2381_ = lean_apply_2(v_toPure_2376_, lean_box(0), v_a_2380_);
return v___x_2381_;
}
else
{
lean_object* v_a_2382_; lean_object* v___x_2383_; lean_object* v___x_2384_; lean_object* v___x_2385_; 
lean_dec(v_toPure_2376_);
v_a_2382_ = lean_ctor_get(v_____do__lift_2379_, 0);
lean_inc(v_a_2382_);
lean_dec_ref_known(v_____do__lift_2379_, 1);
v___x_2383_ = lean_unsigned_to_nat(1u);
v___x_2384_ = lean_nat_add(v_next_2377_, v___x_2383_);
v___x_2385_ = lean_apply_4(v_G_2378_, v___x_2384_, v_a_2382_, lean_box(0), lean_box(0));
return v___x_2385_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__2___boxed(lean_object* v_toPure_2386_, lean_object* v_next_2387_, lean_object* v_G_2388_, lean_object* v_____do__lift_2389_){
_start:
{
lean_object* v_res_2390_; 
v_res_2390_ = l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__2(v_toPure_2386_, v_next_2387_, v_G_2388_, v_____do__lift_2389_);
lean_dec(v_next_2387_);
return v_res_2390_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__5(lean_object* v___x_2391_, uint8_t v___x_2392_, lean_object* v_v_2393_){
_start:
{
uint8_t v___x_2394_; 
v___x_2394_ = lean_name_eq(v_v_2393_, v___x_2391_);
if (v___x_2394_ == 0)
{
return v___x_2394_;
}
else
{
return v___x_2392_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__5___boxed(lean_object* v___x_2395_, lean_object* v___x_2396_, lean_object* v_v_2397_){
_start:
{
uint8_t v___x_1536__boxed_2398_; uint8_t v_res_2399_; lean_object* v_r_2400_; 
v___x_1536__boxed_2398_ = lean_unbox(v___x_2396_);
v_res_2399_ = l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__5(v___x_2395_, v___x_1536__boxed_2398_, v_v_2397_);
lean_dec(v_v_2397_);
lean_dec(v___x_2395_);
v_r_2400_ = lean_box(v_res_2399_);
return v_r_2400_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4(uint8_t v___x_2420_, lean_object* v___f_2421_, lean_object* v_resOrder_2422_){
_start:
{
lean_object* v___x_2423_; lean_object* v___x_2424_; lean_object* v___x_2425_; lean_object* v___x_2426_; lean_object* v_array_2427_; lean_object* v_start_2428_; lean_object* v_stop_2429_; uint8_t v___x_2430_; lean_object* v___y_2432_; 
v___x_2423_ = lean_unsigned_to_nat(1u);
v___x_2424_ = lean_array_get_size(v_resOrder_2422_);
v___x_2425_ = l_Array_toSubarray___redArg(v_resOrder_2422_, v___x_2423_, v___x_2424_);
v___x_2426_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__9));
v_array_2427_ = lean_ctor_get(v___x_2425_, 0);
lean_inc_ref(v_array_2427_);
v_start_2428_ = lean_ctor_get(v___x_2425_, 1);
lean_inc(v_start_2428_);
v_stop_2429_ = lean_ctor_get(v___x_2425_, 2);
lean_inc(v_stop_2429_);
lean_dec_ref(v___x_2425_);
v___x_2430_ = lean_nat_dec_lt(v_start_2428_, v_stop_2429_);
if (v___x_2430_ == 0)
{
lean_dec(v_stop_2429_);
lean_dec(v_start_2428_);
lean_dec_ref(v_array_2427_);
lean_dec_ref(v___f_2421_);
return v___x_2420_;
}
else
{
lean_object* v___x_2439_; uint8_t v___x_2440_; 
v___x_2439_ = lean_array_get_size(v_array_2427_);
v___x_2440_ = lean_nat_dec_le(v_stop_2429_, v___x_2439_);
if (v___x_2440_ == 0)
{
lean_dec(v_stop_2429_);
v___y_2432_ = v___x_2439_;
goto v___jp_2431_;
}
else
{
v___y_2432_ = v_stop_2429_;
goto v___jp_2431_;
}
}
v___jp_2431_:
{
uint8_t v___x_2433_; 
v___x_2433_ = lean_nat_dec_lt(v_start_2428_, v___y_2432_);
if (v___x_2433_ == 0)
{
lean_dec(v___y_2432_);
lean_dec(v_start_2428_);
lean_dec_ref(v_array_2427_);
lean_dec_ref(v___f_2421_);
return v___x_2430_;
}
else
{
size_t v___x_2434_; size_t v___x_2435_; lean_object* v___x_2436_; uint8_t v___x_2437_; 
v___x_2434_ = lean_usize_of_nat(v_start_2428_);
lean_dec(v_start_2428_);
v___x_2435_ = lean_usize_of_nat(v___y_2432_);
lean_dec(v___y_2432_);
v___x_2436_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v___x_2426_, v___f_2421_, v_array_2427_, v___x_2434_, v___x_2435_);
v___x_2437_ = lean_unbox(v___x_2436_);
lean_dec(v___x_2436_);
if (v___x_2437_ == 0)
{
return v___x_2433_;
}
else
{
uint8_t v___x_2438_; 
v___x_2438_ = 0;
return v___x_2438_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___boxed(lean_object* v___x_2441_, lean_object* v___f_2442_, lean_object* v_resOrder_2443_){
_start:
{
uint8_t v___x_1581__boxed_2444_; uint8_t v_res_2445_; lean_object* v_r_2446_; 
v___x_1581__boxed_2444_ = lean_unbox(v___x_2441_);
v_res_2445_ = l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4(v___x_1581__boxed_2444_, v___f_2442_, v_resOrder_2443_);
v_r_2446_ = lean_box(v_res_2445_);
return v_r_2446_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__6(lean_object* v___f_2447_, uint8_t v___y_2448_, lean_object* v_v_2449_){
_start:
{
lean_object* v___x_2450_; uint8_t v___x_2451_; 
v___x_2450_ = lean_apply_1(v___f_2447_, v_v_2449_);
v___x_2451_ = lean_unbox(v___x_2450_);
if (v___x_2451_ == 0)
{
return v___y_2448_;
}
else
{
uint8_t v___x_2452_; 
v___x_2452_ = 0;
return v___x_2452_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__6___boxed(lean_object* v___f_2453_, lean_object* v___y_2454_, lean_object* v_v_2455_){
_start:
{
uint8_t v___y_1637__boxed_2456_; uint8_t v_res_2457_; lean_object* v_r_2458_; 
v___y_1637__boxed_2456_ = lean_unbox(v___y_2454_);
v_res_2457_ = l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__6(v___f_2453_, v___y_1637__boxed_2456_, v_v_2455_);
v_r_2458_ = lean_box(v_res_2457_);
return v_r_2458_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__7(lean_object* v___f_2459_, uint8_t v___x_2460_, lean_object* v_v_2461_){
_start:
{
lean_object* v___x_2462_; uint8_t v___x_2463_; 
v___x_2462_ = lean_apply_1(v___f_2459_, v_v_2461_);
v___x_2463_ = lean_unbox(v___x_2462_);
if (v___x_2463_ == 0)
{
return v___x_2460_;
}
else
{
uint8_t v___x_2464_; 
v___x_2464_ = 0;
return v___x_2464_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__7___boxed(lean_object* v___f_2465_, lean_object* v___x_2466_, lean_object* v_v_2467_){
_start:
{
uint8_t v___x_1649__boxed_2468_; uint8_t v_res_2469_; lean_object* v_r_2470_; 
v___x_1649__boxed_2468_ = lean_unbox(v___x_2466_);
v_res_2469_ = l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__7(v___f_2465_, v___x_1649__boxed_2468_, v_v_2467_);
v_r_2470_ = lean_box(v_res_2469_);
return v_r_2470_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__8(lean_object* v___x_2471_, lean_object* v_toPure_2472_, lean_object* v___x_2473_, lean_object* v_resOrders_2474_, lean_object* v___x_2475_, lean_object* v___x_2476_, lean_object* v_toBind_2477_, lean_object* v___f_2478_, lean_object* v___x_2479_, lean_object* v_next_2480_, lean_object* v___x_2481_, lean_object* v_next_2482_, lean_object* v_acc_2483_, lean_object* v_h_2484_, lean_object* v_G_2485_){
_start:
{
uint8_t v___x_2486_; 
v___x_2486_ = lean_nat_dec_lt(v_next_2482_, v___x_2471_);
if (v___x_2486_ == 0)
{
lean_object* v___x_2487_; 
lean_dec(v_G_2485_);
lean_dec(v_next_2482_);
lean_dec_ref(v___x_2479_);
lean_dec(v___f_2478_);
lean_dec(v_toBind_2477_);
lean_dec(v___x_2476_);
lean_dec_ref(v_resOrders_2474_);
lean_dec(v___x_2471_);
v___x_2487_ = lean_apply_2(v_toPure_2472_, lean_box(0), v_acc_2483_);
return v___x_2487_;
}
else
{
lean_object* v___x_2488_; lean_object* v___x_2489_; lean_object* v___x_2490_; lean_object* v___x_2491_; lean_object* v_array_2492_; lean_object* v_start_2493_; lean_object* v_stop_2494_; lean_object* v___f_2495_; lean_object* v___y_2497_; lean_object* v___y_2512_; lean_object* v___y_2513_; lean_object* v___y_2514_; lean_object* v___y_2515_; lean_object* v___y_2516_; lean_object* v___x_2522_; lean_object* v___f_2523_; lean_object* v___x_2524_; lean_object* v___f_2525_; uint8_t v___y_2527_; uint8_t v___x_2539_; 
lean_dec_ref(v_acc_2483_);
v___x_2488_ = lean_array_get_borrowed(v___x_2473_, v_resOrders_2474_, v_next_2482_);
v___x_2489_ = lean_array_get(v___x_2475_, v___x_2488_, v___x_2476_);
lean_inc_n(v_next_2482_, 2);
lean_inc(v___x_2476_);
lean_inc_ref(v_resOrders_2474_);
v___x_2490_ = l_Array_toSubarray___redArg(v_resOrders_2474_, v___x_2476_, v_next_2482_);
v___x_2491_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__9));
v_array_2492_ = lean_ctor_get(v___x_2490_, 0);
lean_inc_ref(v_array_2492_);
v_start_2493_ = lean_ctor_get(v___x_2490_, 1);
lean_inc(v_start_2493_);
v_stop_2494_ = lean_ctor_get(v___x_2490_, 2);
lean_inc(v_stop_2494_);
lean_dec_ref(v___x_2490_);
lean_inc(v_toPure_2472_);
v___f_2495_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__2___boxed), 4, 3);
lean_closure_set(v___f_2495_, 0, v_toPure_2472_);
lean_closure_set(v___f_2495_, 1, v_next_2482_);
lean_closure_set(v___f_2495_, 2, v_G_2485_);
v___x_2522_ = lean_box(v___x_2486_);
lean_inc(v___x_2489_);
v___f_2523_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__5___boxed), 3, 2);
lean_closure_set(v___f_2523_, 0, v___x_2489_);
lean_closure_set(v___f_2523_, 1, v___x_2522_);
v___x_2524_ = lean_box(v___x_2486_);
v___f_2525_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___boxed), 3, 2);
lean_closure_set(v___f_2525_, 0, v___x_2524_);
lean_closure_set(v___f_2525_, 1, v___f_2523_);
v___x_2539_ = lean_nat_dec_lt(v_start_2493_, v_stop_2494_);
if (v___x_2539_ == 0)
{
lean_dec(v_stop_2494_);
lean_dec(v_start_2493_);
lean_dec_ref(v_array_2492_);
v___y_2527_ = v___x_2486_;
goto v___jp_2526_;
}
else
{
lean_object* v___x_2540_; lean_object* v___f_2541_; lean_object* v___y_2543_; lean_object* v___x_2549_; uint8_t v___x_2550_; 
v___x_2540_ = lean_box(v___x_2486_);
lean_inc_ref(v___f_2525_);
v___f_2541_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__7___boxed), 3, 2);
lean_closure_set(v___f_2541_, 0, v___f_2525_);
lean_closure_set(v___f_2541_, 1, v___x_2540_);
v___x_2549_ = lean_array_get_size(v_array_2492_);
v___x_2550_ = lean_nat_dec_le(v_stop_2494_, v___x_2549_);
if (v___x_2550_ == 0)
{
lean_dec(v_stop_2494_);
v___y_2543_ = v___x_2549_;
goto v___jp_2542_;
}
else
{
v___y_2543_ = v_stop_2494_;
goto v___jp_2542_;
}
v___jp_2542_:
{
uint8_t v___x_2544_; 
v___x_2544_ = lean_nat_dec_lt(v_start_2493_, v___y_2543_);
if (v___x_2544_ == 0)
{
lean_dec(v___y_2543_);
lean_dec_ref(v___f_2541_);
lean_dec(v_start_2493_);
lean_dec_ref(v_array_2492_);
v___y_2527_ = v___x_2539_;
goto v___jp_2526_;
}
else
{
size_t v___x_2545_; size_t v___x_2546_; lean_object* v___x_2547_; uint8_t v___x_2548_; 
v___x_2545_ = lean_usize_of_nat(v_start_2493_);
lean_dec(v_start_2493_);
v___x_2546_ = lean_usize_of_nat(v___y_2543_);
lean_dec(v___y_2543_);
v___x_2547_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v___x_2491_, v___f_2541_, v_array_2492_, v___x_2545_, v___x_2546_);
v___x_2548_ = lean_unbox(v___x_2547_);
lean_dec(v___x_2547_);
if (v___x_2548_ == 0)
{
v___y_2527_ = v___x_2544_;
goto v___jp_2526_;
}
else
{
lean_dec_ref(v___f_2525_);
lean_dec(v___x_2489_);
lean_dec(v_next_2482_);
lean_dec(v___x_2476_);
lean_dec_ref(v_resOrders_2474_);
lean_dec(v___x_2471_);
goto v___jp_2500_;
}
}
}
}
v___jp_2496_:
{
lean_object* v___x_2498_; lean_object* v___x_2499_; 
lean_inc(v_toBind_2477_);
v___x_2498_ = lean_apply_4(v_toBind_2477_, lean_box(0), lean_box(0), v___y_2497_, v___f_2478_);
v___x_2499_ = lean_apply_4(v_toBind_2477_, lean_box(0), lean_box(0), v___x_2498_, v___f_2495_);
return v___x_2499_;
}
v___jp_2500_:
{
lean_object* v___x_2501_; lean_object* v___x_2502_; 
v___x_2501_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2501_, 0, v___x_2479_);
v___x_2502_ = lean_apply_2(v_toPure_2472_, lean_box(0), v___x_2501_);
v___y_2497_ = v___x_2502_;
goto v___jp_2496_;
}
v___jp_2503_:
{
uint8_t v___x_2504_; lean_object* v___x_2505_; lean_object* v___x_2506_; lean_object* v___x_2507_; lean_object* v___x_2508_; lean_object* v___x_2509_; lean_object* v___x_2510_; 
v___x_2504_ = lean_nat_dec_eq(v_next_2480_, v___x_2476_);
lean_dec(v___x_2476_);
v___x_2505_ = lean_box(v___x_2504_);
v___x_2506_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2506_, 0, v___x_2505_);
lean_ctor_set(v___x_2506_, 1, v___x_2489_);
v___x_2507_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2507_, 0, v___x_2506_);
v___x_2508_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2508_, 0, v___x_2507_);
lean_ctor_set(v___x_2508_, 1, v___x_2481_);
v___x_2509_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2509_, 0, v___x_2508_);
v___x_2510_ = lean_apply_2(v_toPure_2472_, lean_box(0), v___x_2509_);
v___y_2497_ = v___x_2510_;
goto v___jp_2496_;
}
v___jp_2511_:
{
uint8_t v___x_2517_; 
v___x_2517_ = lean_nat_dec_lt(v___y_2515_, v___y_2516_);
if (v___x_2517_ == 0)
{
lean_dec(v___y_2516_);
lean_dec(v___y_2515_);
lean_dec_ref(v___y_2514_);
lean_dec_ref(v___y_2513_);
lean_dec_ref(v___y_2512_);
lean_dec_ref(v___x_2479_);
goto v___jp_2503_;
}
else
{
size_t v___x_2518_; size_t v___x_2519_; lean_object* v___x_2520_; uint8_t v___x_2521_; 
v___x_2518_ = lean_usize_of_nat(v___y_2515_);
lean_dec(v___y_2515_);
v___x_2519_ = lean_usize_of_nat(v___y_2516_);
lean_dec(v___y_2516_);
v___x_2520_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v___y_2513_, v___y_2514_, v___y_2512_, v___x_2518_, v___x_2519_);
v___x_2521_ = lean_unbox(v___x_2520_);
lean_dec(v___x_2520_);
if (v___x_2521_ == 0)
{
lean_dec_ref(v___x_2479_);
goto v___jp_2503_;
}
else
{
lean_dec(v___x_2489_);
lean_dec(v___x_2476_);
goto v___jp_2500_;
}
}
}
v___jp_2526_:
{
lean_object* v___x_2528_; lean_object* v___x_2529_; lean_object* v___x_2530_; lean_object* v_array_2531_; lean_object* v_start_2532_; lean_object* v_stop_2533_; uint8_t v___x_2534_; 
v___x_2528_ = lean_unsigned_to_nat(1u);
v___x_2529_ = lean_nat_add(v_next_2482_, v___x_2528_);
lean_dec(v_next_2482_);
v___x_2530_ = l_Array_toSubarray___redArg(v_resOrders_2474_, v___x_2529_, v___x_2471_);
v_array_2531_ = lean_ctor_get(v___x_2530_, 0);
lean_inc_ref(v_array_2531_);
v_start_2532_ = lean_ctor_get(v___x_2530_, 1);
lean_inc(v_start_2532_);
v_stop_2533_ = lean_ctor_get(v___x_2530_, 2);
lean_inc(v_stop_2533_);
lean_dec_ref(v___x_2530_);
v___x_2534_ = lean_nat_dec_lt(v_start_2532_, v_stop_2533_);
if (v___x_2534_ == 0)
{
lean_dec(v_stop_2533_);
lean_dec(v_start_2532_);
lean_dec_ref(v_array_2531_);
lean_dec_ref(v___f_2525_);
lean_dec_ref(v___x_2479_);
goto v___jp_2503_;
}
else
{
lean_object* v___x_2535_; lean_object* v___f_2536_; lean_object* v___x_2537_; uint8_t v___x_2538_; 
v___x_2535_ = lean_box(v___y_2527_);
v___f_2536_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__6___boxed), 3, 2);
lean_closure_set(v___f_2536_, 0, v___f_2525_);
lean_closure_set(v___f_2536_, 1, v___x_2535_);
v___x_2537_ = lean_array_get_size(v_array_2531_);
v___x_2538_ = lean_nat_dec_le(v_stop_2533_, v___x_2537_);
if (v___x_2538_ == 0)
{
lean_dec(v_stop_2533_);
v___y_2512_ = v_array_2531_;
v___y_2513_ = v___x_2491_;
v___y_2514_ = v___f_2536_;
v___y_2515_ = v_start_2532_;
v___y_2516_ = v___x_2537_;
goto v___jp_2511_;
}
else
{
v___y_2512_ = v_array_2531_;
v___y_2513_ = v___x_2491_;
v___y_2514_ = v___f_2536_;
v___y_2515_ = v_start_2532_;
v___y_2516_ = v_stop_2533_;
goto v___jp_2511_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__8___boxed(lean_object* v___x_2551_, lean_object* v_toPure_2552_, lean_object* v___x_2553_, lean_object* v_resOrders_2554_, lean_object* v___x_2555_, lean_object* v___x_2556_, lean_object* v_toBind_2557_, lean_object* v___f_2558_, lean_object* v___x_2559_, lean_object* v_next_2560_, lean_object* v___x_2561_, lean_object* v_next_2562_, lean_object* v_acc_2563_, lean_object* v_h_2564_, lean_object* v_G_2565_){
_start:
{
lean_object* v_res_2566_; 
v_res_2566_ = l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__8(v___x_2551_, v_toPure_2552_, v___x_2553_, v_resOrders_2554_, v___x_2555_, v___x_2556_, v_toBind_2557_, v___f_2558_, v___x_2559_, v_next_2560_, v___x_2561_, v_next_2562_, v_acc_2563_, v_h_2564_, v_G_2565_);
lean_dec(v_next_2560_);
lean_dec(v___x_2555_);
lean_dec_ref(v___x_2553_);
return v_res_2566_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__9(lean_object* v___x_2567_, lean_object* v_toPure_2568_, lean_object* v___x_2569_, lean_object* v_resOrders_2570_, lean_object* v___x_2571_, lean_object* v___x_2572_, lean_object* v_toBind_2573_, lean_object* v___f_2574_, lean_object* v___x_2575_, lean_object* v___x_2576_, lean_object* v___f_2577_, lean_object* v___f_2578_, lean_object* v_next_2579_, lean_object* v_acc_2580_, lean_object* v_h_2581_, lean_object* v_G_2582_){
_start:
{
uint8_t v___x_2583_; 
v___x_2583_ = lean_nat_dec_lt(v_next_2579_, v___x_2567_);
if (v___x_2583_ == 0)
{
lean_object* v___x_2584_; 
lean_dec(v_G_2582_);
lean_dec(v_next_2579_);
lean_dec(v___f_2578_);
lean_dec(v___f_2577_);
lean_dec_ref(v___x_2575_);
lean_dec(v___f_2574_);
lean_dec(v_toBind_2573_);
lean_dec(v___x_2572_);
lean_dec(v___x_2571_);
lean_dec_ref(v_resOrders_2570_);
lean_dec_ref(v___x_2569_);
v___x_2584_ = lean_apply_2(v_toPure_2568_, lean_box(0), v_acc_2580_);
return v___x_2584_;
}
else
{
lean_object* v___f_2585_; lean_object* v___x_2586_; lean_object* v___f_2587_; lean_object* v___x_2588_; lean_object* v___x_2589_; lean_object* v___x_2590_; lean_object* v___x_2591_; 
lean_dec_ref(v_acc_2580_);
lean_inc(v_next_2579_);
lean_inc(v_toPure_2568_);
v___f_2585_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__2___boxed), 4, 3);
lean_closure_set(v___f_2585_, 0, v_toPure_2568_);
lean_closure_set(v___f_2585_, 1, v_next_2579_);
lean_closure_set(v___f_2585_, 2, v_G_2582_);
v___x_2586_ = lean_nat_sub(v___x_2567_, v_next_2579_);
lean_inc_ref(v___x_2575_);
lean_inc_n(v_toBind_2573_, 3);
lean_inc(v___x_2572_);
v___f_2587_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__8___boxed), 15, 11);
lean_closure_set(v___f_2587_, 0, v___x_2586_);
lean_closure_set(v___f_2587_, 1, v_toPure_2568_);
lean_closure_set(v___f_2587_, 2, v___x_2569_);
lean_closure_set(v___f_2587_, 3, v_resOrders_2570_);
lean_closure_set(v___f_2587_, 4, v___x_2571_);
lean_closure_set(v___f_2587_, 5, v___x_2572_);
lean_closure_set(v___f_2587_, 6, v_toBind_2573_);
lean_closure_set(v___f_2587_, 7, v___f_2574_);
lean_closure_set(v___f_2587_, 8, v___x_2575_);
lean_closure_set(v___f_2587_, 9, v_next_2579_);
lean_closure_set(v___f_2587_, 10, v___x_2576_);
v___x_2588_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_2587_, v___x_2572_, v___x_2575_, lean_box(0));
v___x_2589_ = lean_apply_4(v_toBind_2573_, lean_box(0), lean_box(0), v___x_2588_, v___f_2577_);
v___x_2590_ = lean_apply_4(v_toBind_2573_, lean_box(0), lean_box(0), v___x_2589_, v___f_2578_);
v___x_2591_ = lean_apply_4(v_toBind_2573_, lean_box(0), lean_box(0), v___x_2590_, v___f_2585_);
return v___x_2591_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__9___boxed(lean_object* v___x_2592_, lean_object* v_toPure_2593_, lean_object* v___x_2594_, lean_object* v_resOrders_2595_, lean_object* v___x_2596_, lean_object* v___x_2597_, lean_object* v_toBind_2598_, lean_object* v___f_2599_, lean_object* v___x_2600_, lean_object* v___x_2601_, lean_object* v___f_2602_, lean_object* v___f_2603_, lean_object* v_next_2604_, lean_object* v_acc_2605_, lean_object* v_h_2606_, lean_object* v_G_2607_){
_start:
{
lean_object* v_res_2608_; 
v_res_2608_ = l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__9(v___x_2592_, v_toPure_2593_, v___x_2594_, v_resOrders_2595_, v___x_2596_, v___x_2597_, v_toBind_2598_, v___f_2599_, v___x_2600_, v___x_2601_, v___f_2602_, v___f_2603_, v_next_2604_, v_acc_2605_, v_h_2606_, v_G_2607_);
lean_dec(v___x_2592_);
return v_res_2608_;
}
}
static lean_object* _init_l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___closed__0(void){
_start:
{
lean_object* v___x_2609_; 
v___x_2609_ = l_Array_instInhabited___redArg();
return v___x_2609_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg(lean_object* v_inst_2613_, lean_object* v_resOrders_2614_){
_start:
{
lean_object* v_toApplicative_2615_; lean_object* v_toBind_2616_; lean_object* v_toPure_2617_; lean_object* v___x_2618_; lean_object* v___x_2619_; lean_object* v___x_2620_; lean_object* v___f_2621_; lean_object* v___f_2622_; lean_object* v___x_2623_; lean_object* v___x_2624_; lean_object* v___x_2625_; lean_object* v___f_2626_; lean_object* v___f_2627_; lean_object* v___x_2628_; lean_object* v___x_2629_; 
v_toApplicative_2615_ = lean_ctor_get(v_inst_2613_, 0);
lean_inc_ref(v_toApplicative_2615_);
v_toBind_2616_ = lean_ctor_get(v_inst_2613_, 1);
lean_inc_n(v_toBind_2616_, 2);
lean_dec_ref(v_inst_2613_);
v_toPure_2617_ = lean_ctor_get(v_toApplicative_2615_, 1);
lean_inc_n(v_toPure_2617_, 4);
lean_dec_ref(v_toApplicative_2615_);
v___x_2618_ = lean_box(0);
v___x_2619_ = lean_obj_once(&l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___closed__0, &l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___closed__0_once, _init_l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___closed__0);
v___x_2620_ = lean_array_get_size(v_resOrders_2614_);
lean_inc_ref(v_resOrders_2614_);
v___f_2621_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_2621_, 0, v___x_2619_);
lean_closure_set(v___f_2621_, 1, v_resOrders_2614_);
lean_closure_set(v___f_2621_, 2, v___x_2618_);
lean_closure_set(v___f_2621_, 3, v_toPure_2617_);
v___f_2622_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2622_, 0, v_toPure_2617_);
v___x_2623_ = lean_unsigned_to_nat(0u);
v___x_2624_ = lean_box(0);
v___x_2625_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___closed__1));
v___f_2626_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__3), 4, 3);
lean_closure_set(v___f_2626_, 0, v___x_2625_);
lean_closure_set(v___f_2626_, 1, v_toPure_2617_);
lean_closure_set(v___f_2626_, 2, v___x_2624_);
lean_inc_ref(v___f_2622_);
v___f_2627_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__9___boxed), 16, 12);
lean_closure_set(v___f_2627_, 0, v___x_2620_);
lean_closure_set(v___f_2627_, 1, v_toPure_2617_);
lean_closure_set(v___f_2627_, 2, v___x_2619_);
lean_closure_set(v___f_2627_, 3, v_resOrders_2614_);
lean_closure_set(v___f_2627_, 4, v___x_2618_);
lean_closure_set(v___f_2627_, 5, v___x_2623_);
lean_closure_set(v___f_2627_, 6, v_toBind_2616_);
lean_closure_set(v___f_2627_, 7, v___f_2622_);
lean_closure_set(v___f_2627_, 8, v___x_2625_);
lean_closure_set(v___f_2627_, 9, v___x_2624_);
lean_closure_set(v___f_2627_, 10, v___f_2626_);
lean_closure_set(v___f_2627_, 11, v___f_2622_);
v___x_2628_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_2627_, v___x_2623_, v___x_2625_, lean_box(0));
v___x_2629_ = lean_apply_4(v_toBind_2616_, lean_box(0), lean_box(0), v___x_2628_, v___f_2621_);
return v___x_2629_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent(lean_object* v_m_2630_, lean_object* v_inst_2631_, lean_object* v_resOrders_2632_){
_start:
{
lean_object* v___x_2633_; 
v___x_2633_ = l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg(v_inst_2631_, v_resOrders_2632_);
return v___x_2633_;
}
}
LEAN_EXPORT lean_object* l_Lean_computeStructureResolutionOrder___redArg___lam__0(lean_object* v_x_2634_){
_start:
{
lean_object* v_structName_2635_; 
v_structName_2635_ = lean_ctor_get(v_x_2634_, 0);
lean_inc(v_structName_2635_);
return v_structName_2635_;
}
}
LEAN_EXPORT lean_object* l_Lean_computeStructureResolutionOrder___redArg___lam__0___boxed(lean_object* v_x_2636_){
_start:
{
lean_object* v_res_2637_; 
v_res_2637_ = l_Lean_computeStructureResolutionOrder___redArg___lam__0(v_x_2636_);
lean_dec_ref(v_x_2636_);
return v_res_2637_;
}
}
LEAN_EXPORT lean_object* l_Lean_computeStructureResolutionOrder___redArg___lam__1(lean_object* v_toPure_2638_, lean_object* v_result_2639_, lean_object* v_____r_2640_){
_start:
{
lean_object* v___x_2641_; 
v___x_2641_ = lean_apply_2(v_toPure_2638_, lean_box(0), v_result_2639_);
return v___x_2641_;
}
}
LEAN_EXPORT lean_object* l_Lean_computeStructureResolutionOrder___redArg___lam__2(lean_object* v_toPure_2642_, lean_object* v_inst_2643_, lean_object* v_structName_2644_, lean_object* v_toBind_2645_, lean_object* v_result_2646_){
_start:
{
lean_object* v_resolutionOrder_2647_; lean_object* v___f_2648_; lean_object* v___x_2649_; lean_object* v___x_2650_; 
v_resolutionOrder_2647_ = lean_ctor_get(v_result_2646_, 0);
lean_inc_ref(v_resolutionOrder_2647_);
v___f_2648_ = lean_alloc_closure((void*)(l_Lean_computeStructureResolutionOrder___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2648_, 0, v_toPure_2642_);
lean_closure_set(v___f_2648_, 1, v_result_2646_);
v___x_2649_ = l___private_Lean_Structure_0__Lean_setStructureResolutionOrder___redArg(v_inst_2643_, v_structName_2644_, v_resolutionOrder_2647_);
v___x_2650_ = lean_apply_4(v_toBind_2645_, lean_box(0), lean_box(0), v___x_2649_, v___f_2648_);
return v___x_2650_;
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__6(lean_object* v_toPure_2651_, lean_object* v_____s_2652_){
_start:
{
lean_object* v_snd_2653_; lean_object* v_fst_2654_; lean_object* v_snd_2655_; lean_object* v___x_2657_; uint8_t v_isShared_2658_; uint8_t v_isSharedCheck_2663_; 
v_snd_2653_ = lean_ctor_get(v_____s_2652_, 1);
lean_inc(v_snd_2653_);
lean_dec_ref(v_____s_2652_);
v_fst_2654_ = lean_ctor_get(v_snd_2653_, 0);
v_snd_2655_ = lean_ctor_get(v_snd_2653_, 1);
v_isSharedCheck_2663_ = !lean_is_exclusive(v_snd_2653_);
if (v_isSharedCheck_2663_ == 0)
{
v___x_2657_ = v_snd_2653_;
v_isShared_2658_ = v_isSharedCheck_2663_;
goto v_resetjp_2656_;
}
else
{
lean_inc(v_snd_2655_);
lean_inc(v_fst_2654_);
lean_dec(v_snd_2653_);
v___x_2657_ = lean_box(0);
v_isShared_2658_ = v_isSharedCheck_2663_;
goto v_resetjp_2656_;
}
v_resetjp_2656_:
{
lean_object* v___x_2660_; 
if (v_isShared_2658_ == 0)
{
v___x_2660_ = v___x_2657_;
goto v_reusejp_2659_;
}
else
{
lean_object* v_reuseFailAlloc_2662_; 
v_reuseFailAlloc_2662_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2662_, 0, v_fst_2654_);
lean_ctor_set(v_reuseFailAlloc_2662_, 1, v_snd_2655_);
v___x_2660_ = v_reuseFailAlloc_2662_;
goto v_reusejp_2659_;
}
v_reusejp_2659_:
{
lean_object* v___x_2661_; 
v___x_2661_ = lean_apply_2(v_toPure_2651_, lean_box(0), v___x_2660_);
return v___x_2661_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__5(lean_object* v_toPure_2664_, lean_object* v_____do__lift_2665_){
_start:
{
if (lean_ptr_tag(v_____do__lift_2665_) == 0)
{
lean_object* v_a_2666_; lean_object* v___x_2668_; uint8_t v_isShared_2669_; uint8_t v_isSharedCheck_2674_; 
v_a_2666_ = lean_ctor_get(v_____do__lift_2665_, 0);
v_isSharedCheck_2674_ = !lean_is_exclusive(v_____do__lift_2665_);
if (v_isSharedCheck_2674_ == 0)
{
v___x_2668_ = v_____do__lift_2665_;
v_isShared_2669_ = v_isSharedCheck_2674_;
goto v_resetjp_2667_;
}
else
{
lean_inc(v_a_2666_);
lean_dec(v_____do__lift_2665_);
v___x_2668_ = lean_box(0);
v_isShared_2669_ = v_isSharedCheck_2674_;
goto v_resetjp_2667_;
}
v_resetjp_2667_:
{
lean_object* v___x_2671_; 
if (v_isShared_2669_ == 0)
{
lean_ctor_set_tag(v___x_2668_, 1);
v___x_2671_ = v___x_2668_;
goto v_reusejp_2670_;
}
else
{
lean_object* v_reuseFailAlloc_2673_; 
v_reuseFailAlloc_2673_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2673_, 0, v_a_2666_);
v___x_2671_ = v_reuseFailAlloc_2673_;
goto v_reusejp_2670_;
}
v_reusejp_2670_:
{
lean_object* v___x_2672_; 
v___x_2672_ = lean_apply_2(v_toPure_2664_, lean_box(0), v___x_2671_);
return v___x_2672_;
}
}
}
else
{
lean_object* v_a_2675_; lean_object* v___x_2677_; uint8_t v_isShared_2678_; uint8_t v_isSharedCheck_2683_; 
v_a_2675_ = lean_ctor_get(v_____do__lift_2665_, 0);
v_isSharedCheck_2683_ = !lean_is_exclusive(v_____do__lift_2665_);
if (v_isSharedCheck_2683_ == 0)
{
v___x_2677_ = v_____do__lift_2665_;
v_isShared_2678_ = v_isSharedCheck_2683_;
goto v_resetjp_2676_;
}
else
{
lean_inc(v_a_2675_);
lean_dec(v_____do__lift_2665_);
v___x_2677_ = lean_box(0);
v_isShared_2678_ = v_isSharedCheck_2683_;
goto v_resetjp_2676_;
}
v_resetjp_2676_:
{
lean_object* v___x_2680_; 
if (v_isShared_2678_ == 0)
{
lean_ctor_set_tag(v___x_2677_, 0);
v___x_2680_ = v___x_2677_;
goto v_reusejp_2679_;
}
else
{
lean_object* v_reuseFailAlloc_2682_; 
v_reuseFailAlloc_2682_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2682_, 0, v_a_2675_);
v___x_2680_ = v_reuseFailAlloc_2682_;
goto v_reusejp_2679_;
}
v_reusejp_2679_:
{
lean_object* v___x_2681_; 
v___x_2681_ = lean_apply_2(v_toPure_2664_, lean_box(0), v___x_2680_);
return v___x_2681_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__9(lean_object* v___x_2684_, lean_object* v___f_2685_, lean_object* v_x_2686_){
_start:
{
lean_object* v___x_2687_; lean_object* v___x_2688_; lean_object* v___x_2689_; uint8_t v___x_2690_; 
v___x_2687_ = lean_array_get_size(v_x_2686_);
v___x_2688_ = lean_mk_empty_array_with_capacity(v___x_2684_);
v___x_2689_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__9));
v___x_2690_ = lean_nat_dec_lt(v___x_2684_, v___x_2687_);
if (v___x_2690_ == 0)
{
lean_dec_ref(v_x_2686_);
lean_dec_ref(v___f_2685_);
return v___x_2688_;
}
else
{
size_t v___x_2691_; size_t v___x_2692_; lean_object* v___x_2693_; 
v___x_2691_ = ((size_t)0ULL);
v___x_2692_ = lean_usize_of_nat(v___x_2687_);
v___x_2693_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2689_, v___f_2685_, v_x_2686_, v___x_2691_, v___x_2692_, v___x_2688_);
return v___x_2693_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__9___boxed(lean_object* v___x_2694_, lean_object* v___f_2695_, lean_object* v_x_2696_){
_start:
{
lean_object* v_res_2697_; 
v_res_2697_ = l_Lean_mergeStructureResolutionOrders___redArg___lam__9(v___x_2694_, v___f_2695_, v_x_2696_);
lean_dec(v___x_2694_);
return v_res_2697_;
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__8(lean_object* v_snd_2698_, lean_object* v_x1_2699_, lean_object* v_x2_2700_){
_start:
{
uint8_t v___x_2701_; 
v___x_2701_ = lean_name_eq(v_x2_2700_, v_snd_2698_);
if (v___x_2701_ == 0)
{
lean_object* v___x_2702_; 
v___x_2702_ = lean_array_push(v_x1_2699_, v_x2_2700_);
return v___x_2702_;
}
else
{
lean_dec(v_x2_2700_);
return v_x1_2699_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__8___boxed(lean_object* v_snd_2703_, lean_object* v_x1_2704_, lean_object* v_x2_2705_){
_start:
{
lean_object* v_res_2706_; 
v_res_2706_ = l_Lean_mergeStructureResolutionOrders___redArg___lam__8(v_snd_2703_, v_x1_2704_, v_x2_2705_);
lean_dec(v_snd_2703_);
return v_res_2706_;
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__11(lean_object* v___x_2707_, lean_object* v___f_2708_, lean_object* v_x1_2709_, lean_object* v_x2_2710_){
_start:
{
lean_object* v___x_2711_; lean_object* v___x_2712_; lean_object* v___x_2713_; lean_object* v_array_2714_; lean_object* v_start_2715_; lean_object* v_stop_2716_; lean_object* v___y_2718_; uint8_t v___x_2725_; 
v___x_2711_ = lean_array_get_size(v_x2_2710_);
lean_inc_ref(v_x2_2710_);
v___x_2712_ = l_Array_toSubarray___redArg(v_x2_2710_, v___x_2707_, v___x_2711_);
v___x_2713_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__9));
v_array_2714_ = lean_ctor_get(v___x_2712_, 0);
lean_inc_ref(v_array_2714_);
v_start_2715_ = lean_ctor_get(v___x_2712_, 1);
lean_inc(v_start_2715_);
v_stop_2716_ = lean_ctor_get(v___x_2712_, 2);
lean_inc(v_stop_2716_);
lean_dec_ref(v___x_2712_);
v___x_2725_ = lean_nat_dec_lt(v_start_2715_, v_stop_2716_);
if (v___x_2725_ == 0)
{
lean_dec(v_stop_2716_);
lean_dec(v_start_2715_);
lean_dec_ref(v_array_2714_);
lean_dec_ref(v_x2_2710_);
lean_dec_ref(v___f_2708_);
return v_x1_2709_;
}
else
{
lean_object* v___x_2726_; uint8_t v___x_2727_; 
v___x_2726_ = lean_array_get_size(v_array_2714_);
v___x_2727_ = lean_nat_dec_le(v_stop_2716_, v___x_2726_);
if (v___x_2727_ == 0)
{
lean_dec(v_stop_2716_);
v___y_2718_ = v___x_2726_;
goto v___jp_2717_;
}
else
{
v___y_2718_ = v_stop_2716_;
goto v___jp_2717_;
}
}
v___jp_2717_:
{
uint8_t v___x_2719_; 
v___x_2719_ = lean_nat_dec_lt(v_start_2715_, v___y_2718_);
if (v___x_2719_ == 0)
{
lean_dec(v___y_2718_);
lean_dec(v_start_2715_);
lean_dec_ref(v_array_2714_);
lean_dec_ref(v_x2_2710_);
lean_dec_ref(v___f_2708_);
return v_x1_2709_;
}
else
{
size_t v___x_2720_; size_t v___x_2721_; lean_object* v___x_2722_; uint8_t v___x_2723_; 
v___x_2720_ = lean_usize_of_nat(v_start_2715_);
lean_dec(v_start_2715_);
v___x_2721_ = lean_usize_of_nat(v___y_2718_);
lean_dec(v___y_2718_);
v___x_2722_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v___x_2713_, v___f_2708_, v_array_2714_, v___x_2720_, v___x_2721_);
v___x_2723_ = lean_unbox(v___x_2722_);
lean_dec(v___x_2722_);
if (v___x_2723_ == 0)
{
lean_dec_ref(v_x2_2710_);
return v_x1_2709_;
}
else
{
lean_object* v___x_2724_; 
v___x_2724_ = lean_array_push(v_x1_2709_, v_x2_2710_);
return v___x_2724_;
}
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_mergeStructureResolutionOrders___redArg___lam__10(lean_object* v_snd_2728_, lean_object* v_x_2729_){
_start:
{
uint8_t v___x_2730_; 
v___x_2730_ = lean_name_eq(v_x_2729_, v_snd_2728_);
return v___x_2730_;
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__10___boxed(lean_object* v_snd_2731_, lean_object* v_x_2732_){
_start:
{
uint8_t v_res_2733_; lean_object* v_r_2734_; 
v_res_2733_ = l_Lean_mergeStructureResolutionOrders___redArg___lam__10(v_snd_2731_, v_x_2732_);
lean_dec(v_x_2732_);
lean_dec(v_snd_2731_);
v_r_2734_ = lean_box(v_res_2733_);
return v_r_2734_;
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__12(lean_object* v_toPure_2736_, lean_object* v___x_2737_, lean_object* v_fst_2738_, lean_object* v_fst_2739_, lean_object* v___f_2740_, uint8_t v_relaxed_2741_, lean_object* v___x_2742_, lean_object* v_parentNames_2743_, lean_object* v___f_2744_, lean_object* v_snd_2745_, lean_object* v___f_2746_, lean_object* v___x_2747_, lean_object* v_____x_2748_){
_start:
{
lean_object* v___y_2750_; lean_object* v___y_2751_; lean_object* v___y_2752_; lean_object* v_fst_2757_; lean_object* v_snd_2758_; lean_object* v___f_2759_; lean_object* v___f_2760_; lean_object* v_defects_2762_; lean_object* v___y_2774_; lean_object* v___y_2784_; lean_object* v___y_2785_; lean_object* v___y_2786_; lean_object* v___y_2787_; lean_object* v___y_2788_; lean_object* v___y_2791_; lean_object* v___y_2792_; lean_object* v___y_2793_; lean_object* v___y_2794_; lean_object* v___y_2795_; lean_object* v___y_2798_; uint8_t v___x_2808_; 
v_fst_2757_ = lean_ctor_get(v_____x_2748_, 0);
lean_inc(v_fst_2757_);
v_snd_2758_ = lean_ctor_get(v_____x_2748_, 1);
lean_inc_n(v_snd_2758_, 2);
lean_dec_ref(v_____x_2748_);
v___f_2759_ = lean_alloc_closure((void*)(l_Lean_mergeStructureResolutionOrders___redArg___lam__8___boxed), 3, 1);
lean_closure_set(v___f_2759_, 0, v_snd_2758_);
lean_inc(v___x_2737_);
v___f_2760_ = lean_alloc_closure((void*)(l_Lean_mergeStructureResolutionOrders___redArg___lam__9___boxed), 3, 2);
lean_closure_set(v___f_2760_, 0, v___x_2737_);
lean_closure_set(v___f_2760_, 1, v___f_2759_);
v___x_2808_ = lean_unbox(v_fst_2757_);
lean_dec(v_fst_2757_);
if (v___x_2808_ == 0)
{
if (v_relaxed_2741_ == 0)
{
lean_object* v___x_2809_; lean_object* v___x_2810_; lean_object* v___x_2811_; uint8_t v___x_2812_; 
v___x_2809_ = lean_array_get_size(v_fst_2739_);
v___x_2810_ = lean_mk_empty_array_with_capacity(v___x_2737_);
v___x_2811_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__9));
v___x_2812_ = lean_nat_dec_lt(v___x_2737_, v___x_2809_);
if (v___x_2812_ == 0)
{
v___y_2798_ = v___x_2810_;
goto v___jp_2797_;
}
else
{
lean_object* v___f_2813_; lean_object* v___f_2814_; size_t v___x_2815_; size_t v___x_2816_; lean_object* v___x_2817_; 
lean_inc(v_snd_2758_);
v___f_2813_ = lean_alloc_closure((void*)(l_Lean_mergeStructureResolutionOrders___redArg___lam__10___boxed), 2, 1);
lean_closure_set(v___f_2813_, 0, v_snd_2758_);
lean_inc(v___x_2747_);
v___f_2814_ = lean_alloc_closure((void*)(l_Lean_mergeStructureResolutionOrders___redArg___lam__11), 4, 2);
lean_closure_set(v___f_2814_, 0, v___x_2747_);
lean_closure_set(v___f_2814_, 1, v___f_2813_);
v___x_2815_ = ((size_t)0ULL);
v___x_2816_ = lean_usize_of_nat(v___x_2809_);
lean_inc(v_fst_2739_);
v___x_2817_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2811_, v___f_2814_, v_fst_2739_, v___x_2815_, v___x_2816_, v___x_2810_);
v___y_2798_ = v___x_2817_;
goto v___jp_2797_;
}
}
else
{
lean_dec(v___x_2747_);
lean_dec_ref(v___f_2746_);
lean_dec_ref(v___f_2744_);
lean_dec_ref(v_parentNames_2743_);
lean_dec_ref(v___x_2742_);
v_defects_2762_ = v_snd_2745_;
goto v___jp_2761_;
}
}
else
{
lean_dec(v___x_2747_);
lean_dec_ref(v___f_2746_);
lean_dec_ref(v___f_2744_);
lean_dec_ref(v_parentNames_2743_);
lean_dec_ref(v___x_2742_);
v_defects_2762_ = v_snd_2745_;
goto v___jp_2761_;
}
v___jp_2749_:
{
lean_object* v___x_2753_; lean_object* v___x_2754_; lean_object* v___x_2755_; lean_object* v___x_2756_; 
v___x_2753_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2753_, 0, v___y_2751_);
lean_ctor_set(v___x_2753_, 1, v___y_2750_);
v___x_2754_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2754_, 0, v___y_2752_);
lean_ctor_set(v___x_2754_, 1, v___x_2753_);
v___x_2755_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2755_, 0, v___x_2754_);
v___x_2756_ = lean_apply_2(v_toPure_2736_, lean_box(0), v___x_2755_);
return v___x_2756_;
}
v___jp_2761_:
{
lean_object* v___x_2763_; lean_object* v___x_2764_; size_t v_sz_2765_; size_t v___x_2766_; lean_object* v___x_2767_; lean_object* v___x_2768_; lean_object* v___x_2769_; uint8_t v___x_2770_; 
v___x_2763_ = lean_array_push(v_fst_2738_, v_snd_2758_);
v___x_2764_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__9));
v_sz_2765_ = lean_array_size(v_fst_2739_);
v___x_2766_ = ((size_t)0ULL);
v___x_2767_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2764_, v___f_2760_, v_sz_2765_, v___x_2766_, v_fst_2739_);
v___x_2768_ = lean_array_get_size(v___x_2767_);
v___x_2769_ = lean_mk_empty_array_with_capacity(v___x_2737_);
v___x_2770_ = lean_nat_dec_lt(v___x_2737_, v___x_2768_);
lean_dec(v___x_2737_);
if (v___x_2770_ == 0)
{
lean_dec(v___x_2767_);
lean_dec_ref(v___f_2740_);
v___y_2750_ = v_defects_2762_;
v___y_2751_ = v___x_2763_;
v___y_2752_ = v___x_2769_;
goto v___jp_2749_;
}
else
{
size_t v___x_2771_; lean_object* v___x_2772_; 
v___x_2771_ = lean_usize_of_nat(v___x_2768_);
v___x_2772_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2764_, v___f_2740_, v___x_2767_, v___x_2766_, v___x_2771_, v___x_2769_);
v___y_2750_ = v_defects_2762_;
v___y_2751_ = v___x_2763_;
v___y_2752_ = v___x_2772_;
goto v___jp_2749_;
}
}
v___jp_2773_:
{
lean_object* v___x_2775_; uint8_t v___x_2776_; lean_object* v___x_2777_; size_t v_sz_2778_; size_t v___x_2779_; lean_object* v___x_2780_; lean_object* v___x_2781_; lean_object* v___x_2782_; 
lean_inc_ref(v___x_2742_);
v___x_2775_ = l_Array_eraseReps___redArg(v___x_2742_, v___y_2774_);
lean_inc_n(v_snd_2758_, 2);
v___x_2776_ = l_Array_contains___redArg(v___x_2742_, v_parentNames_2743_, v_snd_2758_);
v___x_2777_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__9));
v_sz_2778_ = lean_array_size(v___x_2775_);
v___x_2779_ = ((size_t)0ULL);
v___x_2780_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2777_, v___f_2744_, v_sz_2778_, v___x_2779_, v___x_2775_);
v___x_2781_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_2781_, 0, v_snd_2758_);
lean_ctor_set(v___x_2781_, 1, v___x_2780_);
lean_ctor_set_uint8(v___x_2781_, sizeof(void*)*2, v___x_2776_);
v___x_2782_ = lean_array_push(v_snd_2745_, v___x_2781_);
v_defects_2762_ = v___x_2782_;
goto v___jp_2761_;
}
v___jp_2783_:
{
lean_object* v___x_2789_; 
lean_inc_ref(v___y_2786_);
v___x_2789_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___y_2786_, v___y_2785_, v___y_2787_, v___y_2784_, v___y_2788_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_2788_);
lean_dec(v___y_2785_);
v___y_2774_ = v___x_2789_;
goto v___jp_2773_;
}
v___jp_2790_:
{
uint8_t v___x_2796_; 
v___x_2796_ = lean_nat_dec_le(v___y_2795_, v___y_2793_);
if (v___x_2796_ == 0)
{
lean_dec(v___y_2793_);
lean_inc(v___y_2795_);
v___y_2784_ = v___y_2795_;
v___y_2785_ = v___y_2791_;
v___y_2786_ = v___y_2792_;
v___y_2787_ = v___y_2794_;
v___y_2788_ = v___y_2795_;
goto v___jp_2783_;
}
else
{
v___y_2784_ = v___y_2795_;
v___y_2785_ = v___y_2791_;
v___y_2786_ = v___y_2792_;
v___y_2787_ = v___y_2794_;
v___y_2788_ = v___y_2793_;
goto v___jp_2783_;
}
}
v___jp_2797_:
{
lean_object* v___x_2799_; size_t v_sz_2800_; size_t v___x_2801_; lean_object* v___x_2802_; lean_object* v___x_2803_; uint8_t v___x_2804_; 
v___x_2799_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__9));
v_sz_2800_ = lean_array_size(v___y_2798_);
v___x_2801_ = ((size_t)0ULL);
v___x_2802_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2799_, v___f_2746_, v_sz_2800_, v___x_2801_, v___y_2798_);
v___x_2803_ = lean_array_get_size(v___x_2802_);
v___x_2804_ = lean_nat_dec_eq(v___x_2803_, v___x_2737_);
if (v___x_2804_ == 0)
{
lean_object* v___x_2805_; lean_object* v___x_2806_; uint8_t v___x_2807_; 
v___x_2805_ = ((lean_object*)(l_Lean_mergeStructureResolutionOrders___redArg___lam__12___closed__0));
v___x_2806_ = lean_nat_sub(v___x_2803_, v___x_2747_);
lean_dec(v___x_2747_);
v___x_2807_ = lean_nat_dec_le(v___x_2737_, v___x_2806_);
if (v___x_2807_ == 0)
{
lean_inc(v___x_2806_);
v___y_2791_ = v___x_2803_;
v___y_2792_ = v___x_2805_;
v___y_2793_ = v___x_2806_;
v___y_2794_ = v___x_2802_;
v___y_2795_ = v___x_2806_;
goto v___jp_2790_;
}
else
{
lean_inc(v___x_2737_);
v___y_2791_ = v___x_2803_;
v___y_2792_ = v___x_2805_;
v___y_2793_ = v___x_2806_;
v___y_2794_ = v___x_2802_;
v___y_2795_ = v___x_2737_;
goto v___jp_2790_;
}
}
else
{
lean_dec(v___x_2747_);
v___y_2774_ = v___x_2802_;
goto v___jp_2773_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__12___boxed(lean_object* v_toPure_2818_, lean_object* v___x_2819_, lean_object* v_fst_2820_, lean_object* v_fst_2821_, lean_object* v___f_2822_, lean_object* v_relaxed_2823_, lean_object* v___x_2824_, lean_object* v_parentNames_2825_, lean_object* v___f_2826_, lean_object* v_snd_2827_, lean_object* v___f_2828_, lean_object* v___x_2829_, lean_object* v_____x_2830_){
_start:
{
uint8_t v_relaxed_boxed_2831_; lean_object* v_res_2832_; 
v_relaxed_boxed_2831_ = lean_unbox(v_relaxed_2823_);
v_res_2832_ = l_Lean_mergeStructureResolutionOrders___redArg___lam__12(v_toPure_2818_, v___x_2819_, v_fst_2820_, v_fst_2821_, v___f_2822_, v_relaxed_boxed_2831_, v___x_2824_, v_parentNames_2825_, v___f_2826_, v_snd_2827_, v___f_2828_, v___x_2829_, v_____x_2830_);
return v_res_2832_;
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__13(lean_object* v___x_2833_, lean_object* v_toPure_2834_, lean_object* v___f_2835_, uint8_t v_relaxed_2836_, lean_object* v___x_2837_, lean_object* v_parentNames_2838_, lean_object* v___f_2839_, lean_object* v___f_2840_, lean_object* v___x_2841_, lean_object* v_inst_2842_, lean_object* v_toBind_2843_, lean_object* v___f_2844_, lean_object* v_b_2845_){
_start:
{
lean_object* v_snd_2846_; lean_object* v_fst_2847_; lean_object* v___x_2849_; uint8_t v_isShared_2850_; uint8_t v_isSharedCheck_2873_; 
v_snd_2846_ = lean_ctor_get(v_b_2845_, 1);
v_fst_2847_ = lean_ctor_get(v_b_2845_, 0);
v_isSharedCheck_2873_ = !lean_is_exclusive(v_b_2845_);
if (v_isSharedCheck_2873_ == 0)
{
v___x_2849_ = v_b_2845_;
v_isShared_2850_ = v_isSharedCheck_2873_;
goto v_resetjp_2848_;
}
else
{
lean_inc(v_snd_2846_);
lean_inc(v_fst_2847_);
lean_dec(v_b_2845_);
v___x_2849_ = lean_box(0);
v_isShared_2850_ = v_isSharedCheck_2873_;
goto v_resetjp_2848_;
}
v_resetjp_2848_:
{
lean_object* v_fst_2851_; lean_object* v_snd_2852_; lean_object* v___x_2854_; uint8_t v_isShared_2855_; uint8_t v_isSharedCheck_2872_; 
v_fst_2851_ = lean_ctor_get(v_snd_2846_, 0);
v_snd_2852_ = lean_ctor_get(v_snd_2846_, 1);
v_isSharedCheck_2872_ = !lean_is_exclusive(v_snd_2846_);
if (v_isSharedCheck_2872_ == 0)
{
v___x_2854_ = v_snd_2846_;
v_isShared_2855_ = v_isSharedCheck_2872_;
goto v_resetjp_2853_;
}
else
{
lean_inc(v_snd_2852_);
lean_inc(v_fst_2851_);
lean_dec(v_snd_2846_);
v___x_2854_ = lean_box(0);
v_isShared_2855_ = v_isSharedCheck_2872_;
goto v_resetjp_2853_;
}
v_resetjp_2853_:
{
lean_object* v___x_2856_; uint8_t v___x_2857_; 
v___x_2856_ = lean_array_get_size(v_fst_2847_);
v___x_2857_ = lean_nat_dec_eq(v___x_2856_, v___x_2833_);
if (v___x_2857_ == 0)
{
lean_object* v___x_2858_; lean_object* v___f_2859_; lean_object* v___x_2860_; lean_object* v___x_2861_; lean_object* v___x_2862_; 
lean_del_object(v___x_2854_);
lean_del_object(v___x_2849_);
v___x_2858_ = lean_box(v_relaxed_2836_);
lean_inc(v_fst_2847_);
v___f_2859_ = lean_alloc_closure((void*)(l_Lean_mergeStructureResolutionOrders___redArg___lam__12___boxed), 13, 12);
lean_closure_set(v___f_2859_, 0, v_toPure_2834_);
lean_closure_set(v___f_2859_, 1, v___x_2833_);
lean_closure_set(v___f_2859_, 2, v_fst_2851_);
lean_closure_set(v___f_2859_, 3, v_fst_2847_);
lean_closure_set(v___f_2859_, 4, v___f_2835_);
lean_closure_set(v___f_2859_, 5, v___x_2858_);
lean_closure_set(v___f_2859_, 6, v___x_2837_);
lean_closure_set(v___f_2859_, 7, v_parentNames_2838_);
lean_closure_set(v___f_2859_, 8, v___f_2839_);
lean_closure_set(v___f_2859_, 9, v_snd_2852_);
lean_closure_set(v___f_2859_, 10, v___f_2840_);
lean_closure_set(v___f_2859_, 11, v___x_2841_);
v___x_2860_ = l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg(v_inst_2842_, v_fst_2847_);
lean_inc(v_toBind_2843_);
v___x_2861_ = lean_apply_4(v_toBind_2843_, lean_box(0), lean_box(0), v___x_2860_, v___f_2859_);
v___x_2862_ = lean_apply_4(v_toBind_2843_, lean_box(0), lean_box(0), v___x_2861_, v___f_2844_);
return v___x_2862_;
}
else
{
lean_object* v___x_2864_; 
lean_dec_ref(v_inst_2842_);
lean_dec(v___x_2841_);
lean_dec_ref(v___f_2840_);
lean_dec_ref(v___f_2839_);
lean_dec_ref(v_parentNames_2838_);
lean_dec_ref(v___x_2837_);
lean_dec_ref(v___f_2835_);
lean_dec(v___x_2833_);
if (v_isShared_2855_ == 0)
{
v___x_2864_ = v___x_2854_;
goto v_reusejp_2863_;
}
else
{
lean_object* v_reuseFailAlloc_2871_; 
v_reuseFailAlloc_2871_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2871_, 0, v_fst_2851_);
lean_ctor_set(v_reuseFailAlloc_2871_, 1, v_snd_2852_);
v___x_2864_ = v_reuseFailAlloc_2871_;
goto v_reusejp_2863_;
}
v_reusejp_2863_:
{
lean_object* v___x_2866_; 
if (v_isShared_2850_ == 0)
{
lean_ctor_set(v___x_2849_, 1, v___x_2864_);
v___x_2866_ = v___x_2849_;
goto v_reusejp_2865_;
}
else
{
lean_object* v_reuseFailAlloc_2870_; 
v_reuseFailAlloc_2870_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2870_, 0, v_fst_2847_);
lean_ctor_set(v_reuseFailAlloc_2870_, 1, v___x_2864_);
v___x_2866_ = v_reuseFailAlloc_2870_;
goto v_reusejp_2865_;
}
v_reusejp_2865_:
{
lean_object* v___x_2867_; lean_object* v___x_2868_; lean_object* v___x_2869_; 
v___x_2867_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2867_, 0, v___x_2866_);
v___x_2868_ = lean_apply_2(v_toPure_2834_, lean_box(0), v___x_2867_);
v___x_2869_ = lean_apply_4(v_toBind_2843_, lean_box(0), lean_box(0), v___x_2868_, v___f_2844_);
return v___x_2869_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__13___boxed(lean_object* v___x_2874_, lean_object* v_toPure_2875_, lean_object* v___f_2876_, lean_object* v_relaxed_2877_, lean_object* v___x_2878_, lean_object* v_parentNames_2879_, lean_object* v___f_2880_, lean_object* v___f_2881_, lean_object* v___x_2882_, lean_object* v_inst_2883_, lean_object* v_toBind_2884_, lean_object* v___f_2885_, lean_object* v_b_2886_){
_start:
{
uint8_t v_relaxed_boxed_2887_; lean_object* v_res_2888_; 
v_relaxed_boxed_2887_ = lean_unbox(v_relaxed_2877_);
v_res_2888_ = l_Lean_mergeStructureResolutionOrders___redArg___lam__13(v___x_2874_, v_toPure_2875_, v___f_2876_, v_relaxed_boxed_2887_, v___x_2878_, v_parentNames_2879_, v___f_2880_, v___f_2881_, v___x_2882_, v_inst_2883_, v_toBind_2884_, v___f_2885_, v_b_2886_);
return v_res_2888_;
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__7(lean_object* v___x_2889_, lean_object* v___x_2890_, lean_object* v_x_2891_){
_start:
{
lean_object* v___x_2892_; 
v___x_2892_ = lean_array_get_borrowed(v___x_2889_, v_x_2891_, v___x_2890_);
lean_inc(v___x_2892_);
return v___x_2892_;
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__7___boxed(lean_object* v___x_2893_, lean_object* v___x_2894_, lean_object* v_x_2895_){
_start:
{
lean_object* v_res_2896_; 
v_res_2896_ = l_Lean_mergeStructureResolutionOrders___redArg___lam__7(v___x_2893_, v___x_2894_, v_x_2895_);
lean_dec_ref(v_x_2895_);
lean_dec(v___x_2894_);
lean_dec(v___x_2893_);
return v_res_2896_;
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__14(lean_object* v___x_2899_, lean_object* v_toPure_2900_, lean_object* v___f_2901_, uint8_t v_relaxed_2902_, lean_object* v___x_2903_, lean_object* v_parentNames_2904_, lean_object* v___f_2905_, lean_object* v_inst_2906_, lean_object* v_toBind_2907_, lean_object* v___f_2908_, lean_object* v_structName_2909_, lean_object* v___f_2910_, lean_object* v___f_2911_, lean_object* v_parentResOrders_2912_){
_start:
{
lean_object* v___x_2913_; lean_object* v___f_2914_; lean_object* v___y_2916_; lean_object* v_j_2927_; lean_object* v_as_2928_; lean_object* v___x_2929_; lean_object* v___x_2930_; lean_object* v___x_2931_; lean_object* v___x_2932_; uint8_t v___x_2933_; 
v___x_2913_ = lean_unsigned_to_nat(0u);
v___f_2914_ = lean_alloc_closure((void*)(l_Lean_mergeStructureResolutionOrders___redArg___lam__7___boxed), 3, 2);
lean_closure_set(v___f_2914_, 0, v___x_2899_);
lean_closure_set(v___f_2914_, 1, v___x_2913_);
v_j_2927_ = lean_array_get_size(v_parentResOrders_2912_);
lean_inc_ref(v_parentNames_2904_);
v_as_2928_ = lean_array_push(v_parentResOrders_2912_, v_parentNames_2904_);
v___x_2929_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop(lean_box(0), v___x_2913_, v_as_2928_, v_j_2927_);
v___x_2930_ = lean_array_get_size(v___x_2929_);
v___x_2931_ = ((lean_object*)(l_Lean_mergeStructureResolutionOrders___redArg___lam__14___closed__0));
v___x_2932_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__9));
v___x_2933_ = lean_nat_dec_lt(v___x_2913_, v___x_2930_);
if (v___x_2933_ == 0)
{
lean_dec_ref(v___x_2929_);
lean_dec_ref(v___f_2911_);
v___y_2916_ = v___x_2931_;
goto v___jp_2915_;
}
else
{
size_t v___x_2934_; size_t v___x_2935_; lean_object* v___x_2936_; 
v___x_2934_ = ((size_t)0ULL);
v___x_2935_ = lean_usize_of_nat(v___x_2930_);
v___x_2936_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2932_, v___f_2911_, v___x_2929_, v___x_2934_, v___x_2935_, v___x_2931_);
v___y_2916_ = v___x_2936_;
goto v___jp_2915_;
}
v___jp_2915_:
{
lean_object* v___x_2917_; lean_object* v___x_2918_; lean_object* v___f_2919_; lean_object* v___x_2920_; lean_object* v_resOrder_2921_; lean_object* v_defects_2922_; lean_object* v___x_2923_; lean_object* v___x_2924_; lean_object* v___x_2925_; lean_object* v___x_2926_; 
v___x_2917_ = lean_unsigned_to_nat(1u);
v___x_2918_ = lean_box(v_relaxed_2902_);
lean_inc(v_toBind_2907_);
lean_inc_ref(v_inst_2906_);
v___f_2919_ = lean_alloc_closure((void*)(l_Lean_mergeStructureResolutionOrders___redArg___lam__13___boxed), 13, 12);
lean_closure_set(v___f_2919_, 0, v___x_2913_);
lean_closure_set(v___f_2919_, 1, v_toPure_2900_);
lean_closure_set(v___f_2919_, 2, v___f_2901_);
lean_closure_set(v___f_2919_, 3, v___x_2918_);
lean_closure_set(v___f_2919_, 4, v___x_2903_);
lean_closure_set(v___f_2919_, 5, v_parentNames_2904_);
lean_closure_set(v___f_2919_, 6, v___f_2905_);
lean_closure_set(v___f_2919_, 7, v___f_2914_);
lean_closure_set(v___f_2919_, 8, v___x_2917_);
lean_closure_set(v___f_2919_, 9, v_inst_2906_);
lean_closure_set(v___f_2919_, 10, v_toBind_2907_);
lean_closure_set(v___f_2919_, 11, v___f_2908_);
v___x_2920_ = lean_mk_empty_array_with_capacity(v___x_2917_);
v_resOrder_2921_ = lean_array_push(v___x_2920_, v_structName_2909_);
v_defects_2922_ = ((lean_object*)(l_Lean_instInhabitedStructureResolutionOrderResult_default___closed__1));
v___x_2923_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2923_, 0, v_resOrder_2921_);
lean_ctor_set(v___x_2923_, 1, v_defects_2922_);
v___x_2924_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2924_, 0, v___y_2916_);
lean_ctor_set(v___x_2924_, 1, v___x_2923_);
v___x_2925_ = l___private_Init_While_0__repeatM_erased___redArg(v_inst_2906_, v___f_2919_, v___x_2924_);
v___x_2926_ = lean_apply_4(v_toBind_2907_, lean_box(0), lean_box(0), v___x_2925_, v___f_2910_);
return v___x_2926_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__14___boxed(lean_object* v___x_2937_, lean_object* v_toPure_2938_, lean_object* v___f_2939_, lean_object* v_relaxed_2940_, lean_object* v___x_2941_, lean_object* v_parentNames_2942_, lean_object* v___f_2943_, lean_object* v_inst_2944_, lean_object* v_toBind_2945_, lean_object* v___f_2946_, lean_object* v_structName_2947_, lean_object* v___f_2948_, lean_object* v___f_2949_, lean_object* v_parentResOrders_2950_){
_start:
{
uint8_t v_relaxed_boxed_2951_; lean_object* v_res_2952_; 
v_relaxed_boxed_2951_ = lean_unbox(v_relaxed_2940_);
v_res_2952_ = l_Lean_mergeStructureResolutionOrders___redArg___lam__14(v___x_2937_, v_toPure_2938_, v___f_2939_, v_relaxed_boxed_2951_, v___x_2941_, v_parentNames_2942_, v___f_2943_, v_inst_2944_, v_toBind_2945_, v___f_2946_, v_structName_2947_, v___f_2948_, v___f_2949_, v_parentResOrders_2950_);
return v_res_2952_;
}
}
LEAN_EXPORT uint8_t l_Lean_mergeStructureResolutionOrders___redArg___lam__0(lean_object* v_x_2953_){
_start:
{
lean_object* v___x_2954_; lean_object* v___x_2955_; uint8_t v___x_2956_; 
v___x_2954_ = lean_array_get_size(v_x_2953_);
v___x_2955_ = lean_unsigned_to_nat(0u);
v___x_2956_ = lean_nat_dec_eq(v___x_2954_, v___x_2955_);
if (v___x_2956_ == 0)
{
uint8_t v___x_2957_; 
v___x_2957_ = 1;
return v___x_2957_;
}
else
{
uint8_t v___x_2958_; 
v___x_2958_ = 0;
return v___x_2958_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__0___boxed(lean_object* v_x_2959_){
_start:
{
uint8_t v_res_2960_; lean_object* v_r_2961_; 
v_res_2960_ = l_Lean_mergeStructureResolutionOrders___redArg___lam__0(v_x_2959_);
lean_dec_ref(v_x_2959_);
v_r_2961_ = lean_box(v_res_2960_);
return v_r_2961_;
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__1(lean_object* v___f_2962_, lean_object* v_x1_2963_, lean_object* v_x2_2964_){
_start:
{
lean_object* v___x_2965_; uint8_t v___x_2966_; 
lean_inc_ref(v_x2_2964_);
v___x_2965_ = lean_apply_1(v___f_2962_, v_x2_2964_);
v___x_2966_ = lean_unbox(v___x_2965_);
if (v___x_2966_ == 0)
{
lean_dec_ref(v_x2_2964_);
return v_x1_2963_;
}
else
{
lean_object* v___x_2967_; 
v___x_2967_ = lean_array_push(v_x1_2963_, v_x2_2964_);
return v___x_2967_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__2(lean_object* v_toPure_2968_, lean_object* v_____do__lift_2969_){
_start:
{
lean_object* v_resolutionOrder_2970_; lean_object* v___x_2971_; 
v_resolutionOrder_2970_ = lean_ctor_get(v_____do__lift_2969_, 0);
lean_inc_ref(v_resolutionOrder_2970_);
lean_dec_ref(v_____do__lift_2969_);
v___x_2971_ = lean_apply_2(v_toPure_2968_, lean_box(0), v_resolutionOrder_2970_);
return v___x_2971_;
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__3(lean_object* v___x_2972_, lean_object* v_parentNames_2973_, lean_object* v_x_2974_){
_start:
{
uint8_t v___x_2975_; lean_object* v___x_2976_; lean_object* v___x_2977_; 
lean_inc(v_x_2974_);
v___x_2975_ = l_Array_contains___redArg(v___x_2972_, v_parentNames_2973_, v_x_2974_);
v___x_2976_ = lean_box(v___x_2975_);
v___x_2977_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2977_, 0, v___x_2976_);
lean_ctor_set(v___x_2977_, 1, v_x_2974_);
return v___x_2977_;
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg(lean_object* v_inst_2982_, lean_object* v_inst_2983_, lean_object* v_structName_2984_, lean_object* v_parentNames_2985_, uint8_t v_relaxed_2986_){
_start:
{
lean_object* v_toApplicative_2987_; lean_object* v_toBind_2988_; lean_object* v_toPure_2989_; lean_object* v___f_2990_; lean_object* v___x_2991_; lean_object* v___f_2992_; lean_object* v___x_2993_; lean_object* v___f_2994_; lean_object* v___f_2995_; lean_object* v___f_2996_; lean_object* v___f_2997_; lean_object* v___x_2998_; lean_object* v___f_2999_; size_t v_sz_3000_; size_t v___x_3001_; lean_object* v___x_3002_; lean_object* v___x_3003_; 
v_toApplicative_2987_ = lean_ctor_get(v_inst_2982_, 0);
v_toBind_2988_ = lean_ctor_get(v_inst_2982_, 1);
lean_inc_n(v_toBind_2988_, 3);
v_toPure_2989_ = lean_ctor_get(v_toApplicative_2987_, 1);
v___f_2990_ = ((lean_object*)(l_Lean_mergeStructureResolutionOrders___redArg___closed__1));
v___x_2991_ = ((lean_object*)(l_Lean_setStructureParents___redArg___closed__0));
lean_inc_ref_n(v_parentNames_2985_, 2);
v___f_2992_ = lean_alloc_closure((void*)(l_Lean_mergeStructureResolutionOrders___redArg___lam__3), 3, 2);
lean_closure_set(v___f_2992_, 0, v___x_2991_);
lean_closure_set(v___f_2992_, 1, v_parentNames_2985_);
v___x_2993_ = lean_box(0);
lean_inc_n(v_toPure_2989_, 4);
v___f_2994_ = lean_alloc_closure((void*)(l_Lean_mergeStructureResolutionOrders___redArg___lam__2), 2, 1);
lean_closure_set(v___f_2994_, 0, v_toPure_2989_);
lean_inc_ref_n(v_inst_2982_, 2);
v___f_2995_ = lean_alloc_closure((void*)(l_Lean_mergeStructureResolutionOrders___redArg___lam__4), 5, 4);
lean_closure_set(v___f_2995_, 0, v_inst_2982_);
lean_closure_set(v___f_2995_, 1, v_inst_2983_);
lean_closure_set(v___f_2995_, 2, v_toBind_2988_);
lean_closure_set(v___f_2995_, 3, v___f_2994_);
v___f_2996_ = lean_alloc_closure((void*)(l_Lean_mergeStructureResolutionOrders___redArg___lam__5), 2, 1);
lean_closure_set(v___f_2996_, 0, v_toPure_2989_);
v___f_2997_ = lean_alloc_closure((void*)(l_Lean_mergeStructureResolutionOrders___redArg___lam__6), 2, 1);
lean_closure_set(v___f_2997_, 0, v_toPure_2989_);
v___x_2998_ = lean_box(v_relaxed_2986_);
v___f_2999_ = lean_alloc_closure((void*)(l_Lean_mergeStructureResolutionOrders___redArg___lam__14___boxed), 14, 13);
lean_closure_set(v___f_2999_, 0, v___x_2993_);
lean_closure_set(v___f_2999_, 1, v_toPure_2989_);
lean_closure_set(v___f_2999_, 2, v___f_2990_);
lean_closure_set(v___f_2999_, 3, v___x_2998_);
lean_closure_set(v___f_2999_, 4, v___x_2991_);
lean_closure_set(v___f_2999_, 5, v_parentNames_2985_);
lean_closure_set(v___f_2999_, 6, v___f_2992_);
lean_closure_set(v___f_2999_, 7, v_inst_2982_);
lean_closure_set(v___f_2999_, 8, v_toBind_2988_);
lean_closure_set(v___f_2999_, 9, v___f_2996_);
lean_closure_set(v___f_2999_, 10, v_structName_2984_);
lean_closure_set(v___f_2999_, 11, v___f_2997_);
lean_closure_set(v___f_2999_, 12, v___f_2990_);
v_sz_3000_ = lean_array_size(v_parentNames_2985_);
v___x_3001_ = ((size_t)0ULL);
v___x_3002_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_2982_, v___f_2995_, v_sz_3000_, v___x_3001_, v_parentNames_2985_);
v___x_3003_ = lean_apply_4(v_toBind_2988_, lean_box(0), lean_box(0), v___x_3002_, v___f_2999_);
return v___x_3003_;
}
}
LEAN_EXPORT lean_object* l_Lean_computeStructureResolutionOrder___redArg___lam__3(lean_object* v_structName_3004_, lean_object* v_toPure_3005_, lean_object* v___f_3006_, lean_object* v_inst_3007_, lean_object* v_inst_3008_, uint8_t v_relaxed_3009_, lean_object* v_toBind_3010_, lean_object* v___f_3011_, lean_object* v_env_3012_){
_start:
{
lean_object* v___x_3013_; 
v___x_3013_ = l___private_Lean_Structure_0__Lean_getStructureResolutionOrder_x3f(v_env_3012_, v_structName_3004_);
if (lean_obj_tag(v___x_3013_) == 1)
{
lean_object* v_val_3014_; lean_object* v___x_3015_; lean_object* v___x_3016_; lean_object* v___x_3017_; 
lean_dec(v___f_3011_);
lean_dec(v_toBind_3010_);
lean_dec_ref(v_inst_3008_);
lean_dec_ref(v_inst_3007_);
lean_dec_ref(v___f_3006_);
lean_dec(v_structName_3004_);
v_val_3014_ = lean_ctor_get(v___x_3013_, 0);
lean_inc(v_val_3014_);
lean_dec_ref_known(v___x_3013_, 1);
v___x_3015_ = ((lean_object*)(l_Lean_instInhabitedStructureResolutionOrderResult_default___closed__1));
v___x_3016_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3016_, 0, v_val_3014_);
lean_ctor_set(v___x_3016_, 1, v___x_3015_);
v___x_3017_ = lean_apply_2(v_toPure_3005_, lean_box(0), v___x_3016_);
return v___x_3017_;
}
else
{
lean_object* v___x_3018_; lean_object* v___x_3019_; size_t v_sz_3020_; size_t v___x_3021_; lean_object* v_parentNames_3022_; lean_object* v___x_3023_; lean_object* v___x_3024_; 
lean_dec(v___x_3013_);
lean_dec(v_toPure_3005_);
lean_inc(v_structName_3004_);
v___x_3018_ = l_Lean_getStructureParentInfo(v_env_3012_, v_structName_3004_);
v___x_3019_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__9));
v_sz_3020_ = lean_array_size(v___x_3018_);
v___x_3021_ = ((size_t)0ULL);
v_parentNames_3022_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_3019_, v___f_3006_, v_sz_3020_, v___x_3021_, v___x_3018_);
v___x_3023_ = l_Lean_mergeStructureResolutionOrders___redArg(v_inst_3007_, v_inst_3008_, v_structName_3004_, v_parentNames_3022_, v_relaxed_3009_);
v___x_3024_ = lean_apply_4(v_toBind_3010_, lean_box(0), lean_box(0), v___x_3023_, v___f_3011_);
return v___x_3024_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_computeStructureResolutionOrder___redArg___lam__3___boxed(lean_object* v_structName_3025_, lean_object* v_toPure_3026_, lean_object* v___f_3027_, lean_object* v_inst_3028_, lean_object* v_inst_3029_, lean_object* v_relaxed_3030_, lean_object* v_toBind_3031_, lean_object* v___f_3032_, lean_object* v_env_3033_){
_start:
{
uint8_t v_relaxed_boxed_3034_; lean_object* v_res_3035_; 
v_relaxed_boxed_3034_ = lean_unbox(v_relaxed_3030_);
v_res_3035_ = l_Lean_computeStructureResolutionOrder___redArg___lam__3(v_structName_3025_, v_toPure_3026_, v___f_3027_, v_inst_3028_, v_inst_3029_, v_relaxed_boxed_3034_, v_toBind_3031_, v___f_3032_, v_env_3033_);
lean_dec_ref(v_env_3033_);
return v_res_3035_;
}
}
LEAN_EXPORT lean_object* l_Lean_computeStructureResolutionOrder___redArg(lean_object* v_inst_3036_, lean_object* v_inst_3037_, lean_object* v_structName_3038_, uint8_t v_relaxed_3039_){
_start:
{
lean_object* v_toApplicative_3040_; lean_object* v_toBind_3041_; lean_object* v_getEnv_3042_; lean_object* v_toPure_3043_; lean_object* v___f_3044_; lean_object* v___f_3045_; lean_object* v___x_3046_; lean_object* v___f_3047_; lean_object* v___x_3048_; 
v_toApplicative_3040_ = lean_ctor_get(v_inst_3036_, 0);
v_toBind_3041_ = lean_ctor_get(v_inst_3036_, 1);
lean_inc_n(v_toBind_3041_, 3);
v_getEnv_3042_ = lean_ctor_get(v_inst_3037_, 0);
lean_inc(v_getEnv_3042_);
v_toPure_3043_ = lean_ctor_get(v_toApplicative_3040_, 1);
lean_inc_n(v_toPure_3043_, 2);
v___f_3044_ = ((lean_object*)(l_Lean_computeStructureResolutionOrder___redArg___closed__0));
lean_inc(v_structName_3038_);
lean_inc_ref(v_inst_3037_);
v___f_3045_ = lean_alloc_closure((void*)(l_Lean_computeStructureResolutionOrder___redArg___lam__2), 5, 4);
lean_closure_set(v___f_3045_, 0, v_toPure_3043_);
lean_closure_set(v___f_3045_, 1, v_inst_3037_);
lean_closure_set(v___f_3045_, 2, v_structName_3038_);
lean_closure_set(v___f_3045_, 3, v_toBind_3041_);
v___x_3046_ = lean_box(v_relaxed_3039_);
v___f_3047_ = lean_alloc_closure((void*)(l_Lean_computeStructureResolutionOrder___redArg___lam__3___boxed), 9, 8);
lean_closure_set(v___f_3047_, 0, v_structName_3038_);
lean_closure_set(v___f_3047_, 1, v_toPure_3043_);
lean_closure_set(v___f_3047_, 2, v___f_3044_);
lean_closure_set(v___f_3047_, 3, v_inst_3036_);
lean_closure_set(v___f_3047_, 4, v_inst_3037_);
lean_closure_set(v___f_3047_, 5, v___x_3046_);
lean_closure_set(v___f_3047_, 6, v_toBind_3041_);
lean_closure_set(v___f_3047_, 7, v___f_3045_);
v___x_3048_ = lean_apply_4(v_toBind_3041_, lean_box(0), lean_box(0), v_getEnv_3042_, v___f_3047_);
return v___x_3048_;
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__4(lean_object* v_inst_3049_, lean_object* v_inst_3050_, lean_object* v_toBind_3051_, lean_object* v___f_3052_, lean_object* v_parentName_3053_){
_start:
{
uint8_t v___x_3054_; lean_object* v___x_3055_; lean_object* v___x_3056_; 
v___x_3054_ = 1;
v___x_3055_ = l_Lean_computeStructureResolutionOrder___redArg(v_inst_3049_, v_inst_3050_, v_parentName_3053_, v___x_3054_);
v___x_3056_ = lean_apply_4(v_toBind_3051_, lean_box(0), lean_box(0), v___x_3055_, v___f_3052_);
return v___x_3056_;
}
}
LEAN_EXPORT lean_object* l_Lean_computeStructureResolutionOrder___redArg___boxed(lean_object* v_inst_3057_, lean_object* v_inst_3058_, lean_object* v_structName_3059_, lean_object* v_relaxed_3060_){
_start:
{
uint8_t v_relaxed_boxed_3061_; lean_object* v_res_3062_; 
v_relaxed_boxed_3061_ = lean_unbox(v_relaxed_3060_);
v_res_3062_ = l_Lean_computeStructureResolutionOrder___redArg(v_inst_3057_, v_inst_3058_, v_structName_3059_, v_relaxed_boxed_3061_);
return v_res_3062_;
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___boxed(lean_object* v_inst_3063_, lean_object* v_inst_3064_, lean_object* v_structName_3065_, lean_object* v_parentNames_3066_, lean_object* v_relaxed_3067_){
_start:
{
uint8_t v_relaxed_boxed_3068_; lean_object* v_res_3069_; 
v_relaxed_boxed_3068_ = lean_unbox(v_relaxed_3067_);
v_res_3069_ = l_Lean_mergeStructureResolutionOrders___redArg(v_inst_3063_, v_inst_3064_, v_structName_3065_, v_parentNames_3066_, v_relaxed_boxed_3068_);
return v_res_3069_;
}
}
LEAN_EXPORT lean_object* l_Lean_computeStructureResolutionOrder(lean_object* v_m_3070_, lean_object* v_inst_3071_, lean_object* v_inst_3072_, lean_object* v_structName_3073_, uint8_t v_relaxed_3074_){
_start:
{
lean_object* v___x_3075_; 
v___x_3075_ = l_Lean_computeStructureResolutionOrder___redArg(v_inst_3071_, v_inst_3072_, v_structName_3073_, v_relaxed_3074_);
return v___x_3075_;
}
}
LEAN_EXPORT lean_object* l_Lean_computeStructureResolutionOrder___boxed(lean_object* v_m_3076_, lean_object* v_inst_3077_, lean_object* v_inst_3078_, lean_object* v_structName_3079_, lean_object* v_relaxed_3080_){
_start:
{
uint8_t v_relaxed_boxed_3081_; lean_object* v_res_3082_; 
v_relaxed_boxed_3081_ = lean_unbox(v_relaxed_3080_);
v_res_3082_ = l_Lean_computeStructureResolutionOrder(v_m_3076_, v_inst_3077_, v_inst_3078_, v_structName_3079_, v_relaxed_boxed_3081_);
return v_res_3082_;
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders(lean_object* v_m_3083_, lean_object* v_inst_3084_, lean_object* v_inst_3085_, lean_object* v_structName_3086_, lean_object* v_parentNames_3087_, uint8_t v_relaxed_3088_){
_start:
{
lean_object* v___x_3089_; 
v___x_3089_ = l_Lean_mergeStructureResolutionOrders___redArg(v_inst_3084_, v_inst_3085_, v_structName_3086_, v_parentNames_3087_, v_relaxed_3088_);
return v___x_3089_;
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___boxed(lean_object* v_m_3090_, lean_object* v_inst_3091_, lean_object* v_inst_3092_, lean_object* v_structName_3093_, lean_object* v_parentNames_3094_, lean_object* v_relaxed_3095_){
_start:
{
uint8_t v_relaxed_boxed_3096_; lean_object* v_res_3097_; 
v_relaxed_boxed_3096_ = lean_unbox(v_relaxed_3095_);
v_res_3097_ = l_Lean_mergeStructureResolutionOrders(v_m_3090_, v_inst_3091_, v_inst_3092_, v_structName_3093_, v_parentNames_3094_, v_relaxed_boxed_3096_);
return v_res_3097_;
}
}
LEAN_EXPORT lean_object* l_Lean_getStructureResolutionOrder___redArg___lam__0(lean_object* v_x_3098_){
_start:
{
lean_object* v_resolutionOrder_3099_; 
v_resolutionOrder_3099_ = lean_ctor_get(v_x_3098_, 0);
lean_inc_ref(v_resolutionOrder_3099_);
return v_resolutionOrder_3099_;
}
}
LEAN_EXPORT lean_object* l_Lean_getStructureResolutionOrder___redArg___lam__0___boxed(lean_object* v_x_3100_){
_start:
{
lean_object* v_res_3101_; 
v_res_3101_ = l_Lean_getStructureResolutionOrder___redArg___lam__0(v_x_3100_);
lean_dec_ref(v_x_3100_);
return v_res_3101_;
}
}
LEAN_EXPORT lean_object* l_Lean_getStructureResolutionOrder___redArg(lean_object* v_inst_3103_, lean_object* v_inst_3104_, lean_object* v_structName_3105_){
_start:
{
lean_object* v_toApplicative_3106_; lean_object* v_toFunctor_3107_; lean_object* v_map_3108_; lean_object* v___f_3109_; uint8_t v___x_3110_; lean_object* v___x_3111_; lean_object* v___x_3112_; 
v_toApplicative_3106_ = lean_ctor_get(v_inst_3103_, 0);
v_toFunctor_3107_ = lean_ctor_get(v_toApplicative_3106_, 0);
v_map_3108_ = lean_ctor_get(v_toFunctor_3107_, 0);
lean_inc(v_map_3108_);
v___f_3109_ = ((lean_object*)(l_Lean_getStructureResolutionOrder___redArg___closed__0));
v___x_3110_ = 1;
v___x_3111_ = l_Lean_computeStructureResolutionOrder___redArg(v_inst_3103_, v_inst_3104_, v_structName_3105_, v___x_3110_);
v___x_3112_ = lean_apply_4(v_map_3108_, lean_box(0), lean_box(0), v___f_3109_, v___x_3111_);
return v___x_3112_;
}
}
LEAN_EXPORT lean_object* l_Lean_getStructureResolutionOrder(lean_object* v_m_3113_, lean_object* v_inst_3114_, lean_object* v_inst_3115_, lean_object* v_structName_3116_){
_start:
{
lean_object* v___x_3117_; 
v___x_3117_ = l_Lean_getStructureResolutionOrder___redArg(v_inst_3114_, v_inst_3115_, v_structName_3116_);
return v___x_3117_;
}
}
LEAN_EXPORT lean_object* l_Lean_getAllParentStructures___redArg___lam__0(lean_object* v___x_3118_, lean_object* v_structName_3119_, lean_object* v_x_3120_){
_start:
{
lean_object* v___x_3121_; 
v___x_3121_ = l_Array_erase___redArg(v___x_3118_, v_x_3120_, v_structName_3119_);
return v___x_3121_;
}
}
LEAN_EXPORT lean_object* l_Lean_getAllParentStructures___redArg(lean_object* v_inst_3122_, lean_object* v_inst_3123_, lean_object* v_structName_3124_){
_start:
{
lean_object* v_toApplicative_3125_; lean_object* v_toFunctor_3126_; lean_object* v_map_3127_; lean_object* v___x_3128_; lean_object* v___f_3129_; lean_object* v___x_3130_; lean_object* v___x_3131_; 
v_toApplicative_3125_ = lean_ctor_get(v_inst_3122_, 0);
v_toFunctor_3126_ = lean_ctor_get(v_toApplicative_3125_, 0);
v_map_3127_ = lean_ctor_get(v_toFunctor_3126_, 0);
lean_inc(v_map_3127_);
v___x_3128_ = ((lean_object*)(l_Lean_setStructureParents___redArg___closed__0));
lean_inc(v_structName_3124_);
v___f_3129_ = lean_alloc_closure((void*)(l_Lean_getAllParentStructures___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3129_, 0, v___x_3128_);
lean_closure_set(v___f_3129_, 1, v_structName_3124_);
v___x_3130_ = l_Lean_getStructureResolutionOrder___redArg(v_inst_3122_, v_inst_3123_, v_structName_3124_);
v___x_3131_ = lean_apply_4(v_map_3127_, lean_box(0), lean_box(0), v___f_3129_, v___x_3130_);
return v___x_3131_;
}
}
LEAN_EXPORT lean_object* l_Lean_getAllParentStructures(lean_object* v_m_3132_, lean_object* v_inst_3133_, lean_object* v_inst_3134_, lean_object* v_structName_3135_){
_start:
{
lean_object* v___x_3136_; 
v___x_3136_ = l_Lean_getAllParentStructures___redArg(v_inst_3133_, v_inst_3134_, v_structName_3135_);
return v___x_3136_;
}
}
lean_object* runtime_initialize_Lean_ProjFns(uint8_t builtin);
lean_object* runtime_initialize_Lean_Exception(uint8_t builtin);
lean_object* runtime_initialize_Init_While(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range_Polymorphic_RangeIterator(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Structure(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_ProjFns(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Exception(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range_Polymorphic_RangeIterator(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_instInhabitedStructureState_default = _init_l_Lean_instInhabitedStructureState_default();
lean_mark_persistent(l_Lean_instInhabitedStructureState_default);
l___private_Lean_Structure_0__Lean_instInhabitedStructureState = _init_l___private_Lean_Structure_0__Lean_instInhabitedStructureState();
lean_mark_persistent(l___private_Lean_Structure_0__Lean_instInhabitedStructureState);
res = l___private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
l___private_Lean_Structure_0__Lean_structureExt = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_Structure_0__Lean_structureExt);
lean_dec_ref(res);
l_Lean_instInhabitedStructureResolutionState_default = _init_l_Lean_instInhabitedStructureResolutionState_default();
lean_mark_persistent(l_Lean_instInhabitedStructureResolutionState_default);
l_Lean_instInhabitedStructureResolutionState = _init_l_Lean_instInhabitedStructureResolutionState();
lean_mark_persistent(l_Lean_instInhabitedStructureResolutionState);
res = l___private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
l_Lean_structureResolutionExt = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_structureResolutionExt);
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Structure(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_ProjFns(uint8_t builtin);
lean_object* initialize_Lean_Exception(uint8_t builtin);
lean_object* initialize_Init_While(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Polymorphic_RangeIterator(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Structure(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_ProjFns(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Exception(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Polymorphic_RangeIterator(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Structure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Structure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Structure(builtin);
}
#ifdef __cplusplus
}
#endif
