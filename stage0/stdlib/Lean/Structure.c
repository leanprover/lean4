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
if (lean_obj_tag(v_x_13_) == 0)
{
lean_object* v___x_15_; 
v___x_15_ = ((lean_object*)(l_Option_repr___at___00Lean_instReprStructureFieldInfo_repr_spec__0___closed__1));
return v___x_15_;
}
else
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
if (lean_obj_tag(v_x_25_) == 0)
{
lean_object* v___x_27_; 
v___x_27_ = ((lean_object*)(l_Option_repr___at___00Lean_instReprStructureFieldInfo_repr_spec__0___closed__1));
return v___x_27_;
}
else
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
lean_object* v___x_200_; uint8_t v___x_201_; 
lean_dec(v_x_184_);
v___x_200_ = lean_nat_add(v_m_188_, v___x_187_);
lean_dec(v_m_188_);
v___x_201_ = lean_nat_dec_le(v___x_200_, v_x_185_);
if (v___x_201_ == 0)
{
lean_object* v___x_202_; 
lean_dec(v___x_200_);
lean_dec(v_x_185_);
v___x_202_ = lean_box(0);
return v___x_202_;
}
else
{
v_x_184_ = v___x_200_;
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
if (lean_obj_tag(v___x_228_) == 0)
{
return v___x_220_;
}
else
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
if (lean_obj_tag(v_x_322_) == 0)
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
if (lean_obj_tag(v_x_516_) == 0)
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
lean_object* v___x_528_; uint8_t v_isShared_529_; uint8_t v_isSharedCheck_565_; 
lean_inc_ref(v_es_521_);
v_isSharedCheck_565_ = !lean_is_exclusive(v_x_516_);
if (v_isSharedCheck_565_ == 0)
{
lean_object* v_unused_566_; 
v_unused_566_ = lean_ctor_get(v_x_516_, 0);
lean_dec(v_unused_566_);
v___x_528_ = v_x_516_;
v_isShared_529_ = v_isSharedCheck_565_;
goto v_resetjp_527_;
}
else
{
lean_dec(v_x_516_);
v___x_528_ = lean_box(0);
v_isShared_529_ = v_isSharedCheck_565_;
goto v_resetjp_527_;
}
v_resetjp_527_:
{
lean_object* v_v_530_; lean_object* v___x_531_; lean_object* v_xs_x27_532_; lean_object* v___y_534_; 
v_v_530_ = lean_array_fget(v_es_521_, v_j_524_);
v___x_531_ = lean_box(0);
v_xs_x27_532_ = lean_array_fset(v_es_521_, v_j_524_, v___x_531_);
switch(lean_obj_tag(v_v_530_))
{
case 0:
{
lean_object* v_key_539_; lean_object* v_val_540_; lean_object* v___x_542_; uint8_t v_isShared_543_; uint8_t v_isSharedCheck_550_; 
v_key_539_ = lean_ctor_get(v_v_530_, 0);
v_val_540_ = lean_ctor_get(v_v_530_, 1);
v_isSharedCheck_550_ = !lean_is_exclusive(v_v_530_);
if (v_isSharedCheck_550_ == 0)
{
v___x_542_ = v_v_530_;
v_isShared_543_ = v_isSharedCheck_550_;
goto v_resetjp_541_;
}
else
{
lean_inc(v_val_540_);
lean_inc(v_key_539_);
lean_dec(v_v_530_);
v___x_542_ = lean_box(0);
v_isShared_543_ = v_isSharedCheck_550_;
goto v_resetjp_541_;
}
v_resetjp_541_:
{
uint8_t v___x_544_; 
v___x_544_ = lean_name_eq(v_x_519_, v_key_539_);
if (v___x_544_ == 0)
{
lean_object* v___x_545_; lean_object* v___x_546_; 
lean_del_object(v___x_542_);
v___x_545_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_539_, v_val_540_, v_x_519_, v_x_520_);
v___x_546_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_546_, 0, v___x_545_);
v___y_534_ = v___x_546_;
goto v___jp_533_;
}
else
{
lean_object* v___x_548_; 
lean_dec(v_val_540_);
lean_dec(v_key_539_);
if (v_isShared_543_ == 0)
{
lean_ctor_set(v___x_542_, 1, v_x_520_);
lean_ctor_set(v___x_542_, 0, v_x_519_);
v___x_548_ = v___x_542_;
goto v_reusejp_547_;
}
else
{
lean_object* v_reuseFailAlloc_549_; 
v_reuseFailAlloc_549_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_549_, 0, v_x_519_);
lean_ctor_set(v_reuseFailAlloc_549_, 1, v_x_520_);
v___x_548_ = v_reuseFailAlloc_549_;
goto v_reusejp_547_;
}
v_reusejp_547_:
{
v___y_534_ = v___x_548_;
goto v___jp_533_;
}
}
}
}
case 1:
{
lean_object* v_node_551_; lean_object* v___x_553_; uint8_t v_isShared_554_; uint8_t v_isSharedCheck_563_; 
v_node_551_ = lean_ctor_get(v_v_530_, 0);
v_isSharedCheck_563_ = !lean_is_exclusive(v_v_530_);
if (v_isSharedCheck_563_ == 0)
{
v___x_553_ = v_v_530_;
v_isShared_554_ = v_isSharedCheck_563_;
goto v_resetjp_552_;
}
else
{
lean_inc(v_node_551_);
lean_dec(v_v_530_);
v___x_553_ = lean_box(0);
v_isShared_554_ = v_isSharedCheck_563_;
goto v_resetjp_552_;
}
v_resetjp_552_:
{
size_t v___x_555_; size_t v___x_556_; size_t v___x_557_; size_t v___x_558_; lean_object* v___x_559_; lean_object* v___x_561_; 
v___x_555_ = ((size_t)5ULL);
v___x_556_ = lean_usize_shift_right(v_x_517_, v___x_555_);
v___x_557_ = ((size_t)1ULL);
v___x_558_ = lean_usize_add(v_x_518_, v___x_557_);
v___x_559_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5___redArg(v_node_551_, v___x_556_, v___x_558_, v_x_519_, v_x_520_);
if (v_isShared_554_ == 0)
{
lean_ctor_set(v___x_553_, 0, v___x_559_);
v___x_561_ = v___x_553_;
goto v_reusejp_560_;
}
else
{
lean_object* v_reuseFailAlloc_562_; 
v_reuseFailAlloc_562_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_562_, 0, v___x_559_);
v___x_561_ = v_reuseFailAlloc_562_;
goto v_reusejp_560_;
}
v_reusejp_560_:
{
v___y_534_ = v___x_561_;
goto v___jp_533_;
}
}
}
default: 
{
lean_object* v___x_564_; 
v___x_564_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_564_, 0, v_x_519_);
lean_ctor_set(v___x_564_, 1, v_x_520_);
v___y_534_ = v___x_564_;
goto v___jp_533_;
}
}
v___jp_533_:
{
lean_object* v___x_535_; lean_object* v___x_537_; 
v___x_535_ = lean_array_fset(v_xs_x27_532_, v_j_524_, v___y_534_);
lean_dec(v_j_524_);
if (v_isShared_529_ == 0)
{
lean_ctor_set(v___x_528_, 0, v___x_535_);
v___x_537_ = v___x_528_;
goto v_reusejp_536_;
}
else
{
lean_object* v_reuseFailAlloc_538_; 
v_reuseFailAlloc_538_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_538_, 0, v___x_535_);
v___x_537_ = v_reuseFailAlloc_538_;
goto v_reusejp_536_;
}
v_reusejp_536_:
{
return v___x_537_;
}
}
}
}
}
else
{
lean_object* v_ks_567_; lean_object* v_vs_568_; lean_object* v___x_570_; uint8_t v_isShared_571_; uint8_t v_isSharedCheck_586_; 
v_ks_567_ = lean_ctor_get(v_x_516_, 0);
v_vs_568_ = lean_ctor_get(v_x_516_, 1);
v_isSharedCheck_586_ = !lean_is_exclusive(v_x_516_);
if (v_isSharedCheck_586_ == 0)
{
v___x_570_ = v_x_516_;
v_isShared_571_ = v_isSharedCheck_586_;
goto v_resetjp_569_;
}
else
{
lean_inc(v_vs_568_);
lean_inc(v_ks_567_);
lean_dec(v_x_516_);
v___x_570_ = lean_box(0);
v_isShared_571_ = v_isSharedCheck_586_;
goto v_resetjp_569_;
}
v_resetjp_569_:
{
lean_object* v___x_573_; 
if (v_isShared_571_ == 0)
{
v___x_573_ = v___x_570_;
goto v_reusejp_572_;
}
else
{
lean_object* v_reuseFailAlloc_585_; 
v_reuseFailAlloc_585_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_585_, 0, v_ks_567_);
lean_ctor_set(v_reuseFailAlloc_585_, 1, v_vs_568_);
v___x_573_ = v_reuseFailAlloc_585_;
goto v_reusejp_572_;
}
v_reusejp_572_:
{
lean_object* v_newNode_574_; size_t v___x_575_; uint8_t v___x_576_; 
v_newNode_574_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5_spec__7___redArg(v___x_573_, v_x_519_, v_x_520_);
v___x_575_ = ((size_t)7ULL);
v___x_576_ = lean_usize_dec_le(v___x_575_, v_x_518_);
if (v___x_576_ == 0)
{
lean_object* v___x_577_; lean_object* v___x_578_; uint8_t v___x_579_; 
v___x_577_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_574_);
v___x_578_ = lean_unsigned_to_nat(4u);
v___x_579_ = lean_nat_dec_lt(v___x_577_, v___x_578_);
lean_dec(v___x_577_);
if (v___x_579_ == 0)
{
lean_object* v_ks_580_; lean_object* v_vs_581_; lean_object* v___x_582_; lean_object* v___x_583_; lean_object* v___x_584_; 
v_ks_580_ = lean_ctor_get(v_newNode_574_, 0);
lean_inc_ref(v_ks_580_);
v_vs_581_ = lean_ctor_get(v_newNode_574_, 1);
lean_inc_ref(v_vs_581_);
lean_dec_ref(v_newNode_574_);
v___x_582_ = lean_unsigned_to_nat(0u);
v___x_583_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5___redArg___closed__0);
v___x_584_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5_spec__8___redArg(v_x_518_, v_ks_580_, v_vs_581_, v___x_582_, v___x_583_);
lean_dec_ref(v_vs_581_);
lean_dec_ref(v_ks_580_);
return v___x_584_;
}
else
{
return v_newNode_574_;
}
}
else
{
return v_newNode_574_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5_spec__8___redArg(size_t v_depth_587_, lean_object* v_keys_588_, lean_object* v_vals_589_, lean_object* v_i_590_, lean_object* v_entries_591_){
_start:
{
lean_object* v___x_592_; uint8_t v___x_593_; 
v___x_592_ = lean_array_get_size(v_keys_588_);
v___x_593_ = lean_nat_dec_lt(v_i_590_, v___x_592_);
if (v___x_593_ == 0)
{
lean_dec(v_i_590_);
return v_entries_591_;
}
else
{
lean_object* v_k_594_; lean_object* v_v_595_; uint64_t v___y_597_; 
v_k_594_ = lean_array_fget_borrowed(v_keys_588_, v_i_590_);
v_v_595_ = lean_array_fget_borrowed(v_vals_589_, v_i_590_);
if (lean_obj_tag(v_k_594_) == 0)
{
uint64_t v___x_608_; 
v___x_608_ = 1723ULL;
v___y_597_ = v___x_608_;
goto v___jp_596_;
}
else
{
uint64_t v_hash_609_; 
v_hash_609_ = lean_ctor_get_uint64(v_k_594_, sizeof(void*)*2);
v___y_597_ = v_hash_609_;
goto v___jp_596_;
}
v___jp_596_:
{
size_t v_h_598_; size_t v___x_599_; lean_object* v___x_600_; size_t v___x_601_; size_t v___x_602_; size_t v___x_603_; size_t v_h_604_; lean_object* v___x_605_; lean_object* v___x_606_; 
v_h_598_ = lean_uint64_to_usize(v___y_597_);
v___x_599_ = ((size_t)5ULL);
v___x_600_ = lean_unsigned_to_nat(1u);
v___x_601_ = ((size_t)1ULL);
v___x_602_ = lean_usize_sub(v_depth_587_, v___x_601_);
v___x_603_ = lean_usize_mul(v___x_599_, v___x_602_);
v_h_604_ = lean_usize_shift_right(v_h_598_, v___x_603_);
v___x_605_ = lean_nat_add(v_i_590_, v___x_600_);
lean_dec(v_i_590_);
lean_inc(v_v_595_);
lean_inc(v_k_594_);
v___x_606_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5___redArg(v_entries_591_, v_h_604_, v_depth_587_, v_k_594_, v_v_595_);
v_i_590_ = v___x_605_;
v_entries_591_ = v___x_606_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5_spec__8___redArg___boxed(lean_object* v_depth_610_, lean_object* v_keys_611_, lean_object* v_vals_612_, lean_object* v_i_613_, lean_object* v_entries_614_){
_start:
{
size_t v_depth_boxed_615_; lean_object* v_res_616_; 
v_depth_boxed_615_ = lean_unbox_usize(v_depth_610_);
lean_dec(v_depth_610_);
v_res_616_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5_spec__8___redArg(v_depth_boxed_615_, v_keys_611_, v_vals_612_, v_i_613_, v_entries_614_);
lean_dec_ref(v_vals_612_);
lean_dec_ref(v_keys_611_);
return v_res_616_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5___redArg___boxed(lean_object* v_x_617_, lean_object* v_x_618_, lean_object* v_x_619_, lean_object* v_x_620_, lean_object* v_x_621_){
_start:
{
size_t v_x_1801__boxed_622_; size_t v_x_1802__boxed_623_; lean_object* v_res_624_; 
v_x_1801__boxed_622_ = lean_unbox_usize(v_x_618_);
lean_dec(v_x_618_);
v_x_1802__boxed_623_ = lean_unbox_usize(v_x_619_);
lean_dec(v_x_619_);
v_res_624_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5___redArg(v_x_617_, v_x_1801__boxed_622_, v_x_1802__boxed_623_, v_x_620_, v_x_621_);
return v_res_624_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3___redArg(lean_object* v_x_625_, lean_object* v_x_626_, lean_object* v_x_627_){
_start:
{
uint64_t v___y_629_; 
if (lean_obj_tag(v_x_626_) == 0)
{
uint64_t v___x_633_; 
v___x_633_ = 1723ULL;
v___y_629_ = v___x_633_;
goto v___jp_628_;
}
else
{
uint64_t v_hash_634_; 
v_hash_634_ = lean_ctor_get_uint64(v_x_626_, sizeof(void*)*2);
v___y_629_ = v_hash_634_;
goto v___jp_628_;
}
v___jp_628_:
{
size_t v___x_630_; size_t v___x_631_; lean_object* v___x_632_; 
v___x_630_ = lean_uint64_to_usize(v___y_629_);
v___x_631_ = ((size_t)1ULL);
v___x_632_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5___redArg(v_x_625_, v___x_630_, v___x_631_, v_x_626_, v_x_627_);
return v___x_632_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__3_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(lean_object* v___x_635_, lean_object* v_x_636_, lean_object* v_e_637_){
_start:
{
lean_object* v_snd_638_; lean_object* v___x_640_; uint8_t v_isShared_641_; uint8_t v_isSharedCheck_647_; 
v_snd_638_ = lean_ctor_get(v_x_636_, 1);
v_isSharedCheck_647_ = !lean_is_exclusive(v_x_636_);
if (v_isSharedCheck_647_ == 0)
{
lean_object* v_unused_648_; 
v_unused_648_ = lean_ctor_get(v_x_636_, 0);
lean_dec(v_unused_648_);
v___x_640_ = v_x_636_;
v_isShared_641_ = v_isSharedCheck_647_;
goto v_resetjp_639_;
}
else
{
lean_inc(v_snd_638_);
lean_dec(v_x_636_);
v___x_640_ = lean_box(0);
v_isShared_641_ = v_isSharedCheck_647_;
goto v_resetjp_639_;
}
v_resetjp_639_:
{
lean_object* v_structName_642_; lean_object* v___x_643_; lean_object* v___x_645_; 
v_structName_642_ = lean_ctor_get(v_e_637_, 0);
lean_inc(v_structName_642_);
v___x_643_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3___redArg(v_snd_638_, v_structName_642_, v_e_637_);
if (v_isShared_641_ == 0)
{
lean_ctor_set(v___x_640_, 1, v___x_643_);
lean_ctor_set(v___x_640_, 0, v___x_635_);
v___x_645_ = v___x_640_;
goto v_reusejp_644_;
}
else
{
lean_object* v_reuseFailAlloc_646_; 
v_reuseFailAlloc_646_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_646_, 0, v___x_635_);
lean_ctor_set(v_reuseFailAlloc_646_, 1, v___x_643_);
v___x_645_ = v_reuseFailAlloc_646_;
goto v_reusejp_644_;
}
v_reusejp_644_:
{
return v___x_645_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__4_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(lean_object* v___x_649_){
_start:
{
lean_object* v___x_651_; 
v___x_651_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_651_, 0, v___x_649_);
return v___x_651_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__4_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2____boxed(lean_object* v___x_652_, lean_object* v___y_653_){
_start:
{
lean_object* v_res_654_; 
v_res_654_ = l___private_Lean_Structure_0__Lean_initFn___lam__4_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(v___x_652_);
return v_res_654_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__5_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(lean_object* v___x_655_, lean_object* v_x_656_, lean_object* v___y_657_){
_start:
{
lean_object* v___x_659_; 
v___x_659_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_659_, 0, v___x_655_);
return v___x_659_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__5_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2____boxed(lean_object* v___x_660_, lean_object* v_x_661_, lean_object* v___y_662_, lean_object* v___y_663_){
_start:
{
lean_object* v_res_664_; 
v_res_664_ = l___private_Lean_Structure_0__Lean_initFn___lam__5_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(v___x_660_, v_x_661_, v___y_662_);
lean_dec_ref(v___y_662_);
lean_dec_ref(v_x_661_);
return v_res_664_;
}
}
static lean_object* _init_l___private_Lean_Structure_0__Lean_initFn___closed__14_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_694_; lean_object* v___x_695_; lean_object* v___x_696_; 
v___x_694_ = lean_obj_once(&l_Lean_instInhabitedStructureState_default___closed__1, &l_Lean_instInhabitedStructureState_default___closed__1_once, _init_l_Lean_instInhabitedStructureState_default___closed__1);
v___x_695_ = lean_box(0);
v___x_696_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_696_, 0, v___x_695_);
lean_ctor_set(v___x_696_, 1, v___x_694_);
return v___x_696_;
}
}
static lean_object* _init_l___private_Lean_Structure_0__Lean_initFn___closed__15_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_697_; lean_object* v___f_698_; 
v___x_697_ = lean_obj_once(&l___private_Lean_Structure_0__Lean_initFn___closed__14_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_, &l___private_Lean_Structure_0__Lean_initFn___closed__14_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__once, _init_l___private_Lean_Structure_0__Lean_initFn___closed__14_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_);
v___f_698_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_initFn___lam__4_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2____boxed), 2, 1);
lean_closure_set(v___f_698_, 0, v___x_697_);
return v___f_698_;
}
}
static lean_object* _init_l___private_Lean_Structure_0__Lean_initFn___closed__16_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_699_; lean_object* v___f_700_; 
v___x_699_ = lean_obj_once(&l___private_Lean_Structure_0__Lean_initFn___closed__14_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_, &l___private_Lean_Structure_0__Lean_initFn___closed__14_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__once, _init_l___private_Lean_Structure_0__Lean_initFn___closed__14_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_);
v___f_700_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_initFn___lam__5_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2____boxed), 4, 1);
lean_closure_set(v___f_700_, 0, v___x_699_);
return v___f_700_;
}
}
static lean_object* _init_l___private_Lean_Structure_0__Lean_initFn___closed__17_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(void){
_start:
{
uint8_t v___x_701_; uint8_t v___x_702_; lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___f_705_; lean_object* v___f_706_; lean_object* v___f_707_; lean_object* v___f_708_; lean_object* v___f_709_; lean_object* v___x_710_; lean_object* v___x_711_; 
v___x_701_ = 1;
v___x_702_ = 0;
v___x_703_ = lean_box(0);
v___x_704_ = lean_box(2);
v___f_705_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_initFn___closed__0_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_));
v___f_706_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_initFn___closed__7_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_));
v___f_707_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_initFn___closed__13_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_));
v___f_708_ = lean_obj_once(&l___private_Lean_Structure_0__Lean_initFn___closed__16_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_, &l___private_Lean_Structure_0__Lean_initFn___closed__16_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__once, _init_l___private_Lean_Structure_0__Lean_initFn___closed__16_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_);
v___f_709_ = lean_obj_once(&l___private_Lean_Structure_0__Lean_initFn___closed__15_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_, &l___private_Lean_Structure_0__Lean_initFn___closed__15_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__once, _init_l___private_Lean_Structure_0__Lean_initFn___closed__15_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_);
v___x_710_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_initFn___closed__12_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_));
v___x_711_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_711_, 0, v___x_710_);
lean_ctor_set(v___x_711_, 1, v___f_709_);
lean_ctor_set(v___x_711_, 2, v___f_708_);
lean_ctor_set(v___x_711_, 3, v___f_707_);
lean_ctor_set(v___x_711_, 4, v___f_706_);
lean_ctor_set(v___x_711_, 5, v___f_705_);
lean_ctor_set(v___x_711_, 6, v___x_704_);
lean_ctor_set(v___x_711_, 7, v___x_703_);
lean_ctor_set_uint8(v___x_711_, sizeof(void*)*8, v___x_702_);
lean_ctor_set_uint8(v___x_711_, sizeof(void*)*8 + 1, v___x_701_);
return v___x_711_;
}
}
static lean_object* _init_l___private_Lean_Structure_0__Lean_initFn___closed__18_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___f_712_; lean_object* v___x_713_; lean_object* v___x_714_; 
v___f_712_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_initFn___closed__8_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_));
v___x_713_ = lean_obj_once(&l___private_Lean_Structure_0__Lean_initFn___closed__17_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_, &l___private_Lean_Structure_0__Lean_initFn___closed__17_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__once, _init_l___private_Lean_Structure_0__Lean_initFn___closed__17_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_);
v___x_714_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_714_, 0, v___x_713_);
lean_ctor_set(v___x_714_, 1, v___f_712_);
return v___x_714_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_716_; lean_object* v___x_717_; 
v___x_716_ = lean_obj_once(&l___private_Lean_Structure_0__Lean_initFn___closed__18_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_, &l___private_Lean_Structure_0__Lean_initFn___closed__18_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__once, _init_l___private_Lean_Structure_0__Lean_initFn___closed__18_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_);
v___x_717_ = l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_716_);
return v___x_717_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2____boxed(lean_object* v_a_718_){
_start:
{
lean_object* v_res_719_; 
v_res_719_ = l___private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_();
return v_res_719_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0(lean_object* v_00_u03b2_720_, lean_object* v_m_721_){
_start:
{
lean_object* v___x_722_; 
v___x_722_ = l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0___redArg(v_m_721_);
return v___x_722_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0___boxed(lean_object* v_00_u03b2_723_, lean_object* v_m_724_){
_start:
{
lean_object* v_res_725_; 
v_res_725_ = l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0(v_00_u03b2_723_, v_m_724_);
lean_dec_ref(v_m_724_);
return v_res_725_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2(lean_object* v_n_726_, lean_object* v_as_727_, lean_object* v_lo_728_, lean_object* v_hi_729_, lean_object* v_w_730_, lean_object* v_hlo_731_, lean_object* v_hhi_732_){
_start:
{
lean_object* v___x_733_; 
v___x_733_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2___redArg(v_n_726_, v_as_727_, v_lo_728_, v_hi_729_);
return v___x_733_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2___boxed(lean_object* v_n_734_, lean_object* v_as_735_, lean_object* v_lo_736_, lean_object* v_hi_737_, lean_object* v_w_738_, lean_object* v_hlo_739_, lean_object* v_hhi_740_){
_start:
{
lean_object* v_res_741_; 
v_res_741_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2(v_n_734_, v_as_735_, v_lo_736_, v_hi_737_, v_w_738_, v_hlo_739_, v_hhi_740_);
lean_dec(v_hi_737_);
lean_dec(v_n_734_);
return v_res_741_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3(lean_object* v_00_u03b2_742_, lean_object* v_x_743_, lean_object* v_x_744_, lean_object* v_x_745_){
_start:
{
lean_object* v___x_746_; 
v___x_746_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3___redArg(v_x_743_, v_x_744_, v_x_745_);
return v___x_746_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_00_u03c3_747_, lean_object* v_00_u03b2_748_, lean_object* v_map_749_, lean_object* v_f_750_, lean_object* v_init_751_){
_start:
{
lean_object* v___x_752_; 
v___x_752_ = l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0___redArg(v_map_749_, v_f_750_, v_init_751_);
return v___x_752_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_00_u03c3_753_, lean_object* v_00_u03b2_754_, lean_object* v_map_755_, lean_object* v_f_756_, lean_object* v_init_757_){
_start:
{
lean_object* v_res_758_; 
v_res_758_ = l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0(v_00_u03c3_753_, v_00_u03b2_754_, v_map_755_, v_f_756_, v_init_757_);
lean_dec_ref(v_map_755_);
return v_res_758_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2_spec__3(lean_object* v_n_759_, lean_object* v_lo_760_, lean_object* v_hi_761_, lean_object* v_hhi_762_, lean_object* v_pivot_763_, lean_object* v_as_764_, lean_object* v_i_765_, lean_object* v_k_766_, lean_object* v_ilo_767_, lean_object* v_ik_768_, lean_object* v_w_769_){
_start:
{
lean_object* v___x_770_; 
v___x_770_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2_spec__3___redArg(v_hi_761_, v_pivot_763_, v_as_764_, v_i_765_, v_k_766_);
return v___x_770_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2_spec__3___boxed(lean_object* v_n_771_, lean_object* v_lo_772_, lean_object* v_hi_773_, lean_object* v_hhi_774_, lean_object* v_pivot_775_, lean_object* v_as_776_, lean_object* v_i_777_, lean_object* v_k_778_, lean_object* v_ilo_779_, lean_object* v_ik_780_, lean_object* v_w_781_){
_start:
{
lean_object* v_res_782_; 
v_res_782_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2_spec__3(v_n_771_, v_lo_772_, v_hi_773_, v_hhi_774_, v_pivot_775_, v_as_776_, v_i_777_, v_k_778_, v_ilo_779_, v_ik_780_, v_w_781_);
lean_dec_ref(v_pivot_775_);
lean_dec(v_hi_773_);
lean_dec(v_lo_772_);
lean_dec(v_n_771_);
return v_res_782_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5(lean_object* v_00_u03b2_783_, lean_object* v_x_784_, size_t v_x_785_, size_t v_x_786_, lean_object* v_x_787_, lean_object* v_x_788_){
_start:
{
lean_object* v___x_789_; 
v___x_789_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5___redArg(v_x_784_, v_x_785_, v_x_786_, v_x_787_, v_x_788_);
return v___x_789_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5___boxed(lean_object* v_00_u03b2_790_, lean_object* v_x_791_, lean_object* v_x_792_, lean_object* v_x_793_, lean_object* v_x_794_, lean_object* v_x_795_){
_start:
{
size_t v_x_2195__boxed_796_; size_t v_x_2196__boxed_797_; lean_object* v_res_798_; 
v_x_2195__boxed_796_ = lean_unbox_usize(v_x_792_);
lean_dec(v_x_792_);
v_x_2196__boxed_797_ = lean_unbox_usize(v_x_793_);
lean_dec(v_x_793_);
v_res_798_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5(v_00_u03b2_790_, v_x_791_, v_x_2195__boxed_796_, v_x_2196__boxed_797_, v_x_794_, v_x_795_);
return v_res_798_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg(lean_object* v_map_799_, lean_object* v_f_800_, lean_object* v_init_801_){
_start:
{
lean_object* v___x_802_; 
v___x_802_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5___redArg(v_f_800_, v_map_799_, v_init_801_);
return v___x_802_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_map_803_, lean_object* v_f_804_, lean_object* v_init_805_){
_start:
{
lean_object* v_res_806_; 
v_res_806_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg(v_map_803_, v_f_804_, v_init_805_);
lean_dec_ref(v_map_803_);
return v_res_806_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1(lean_object* v_00_u03c3_807_, lean_object* v_00_u03b2_808_, lean_object* v_map_809_, lean_object* v_f_810_, lean_object* v_init_811_){
_start:
{
lean_object* v___x_812_; 
v___x_812_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5___redArg(v_f_810_, v_map_809_, v_init_811_);
return v___x_812_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03c3_813_, lean_object* v_00_u03b2_814_, lean_object* v_map_815_, lean_object* v_f_816_, lean_object* v_init_817_){
_start:
{
lean_object* v_res_818_; 
v_res_818_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1(v_00_u03c3_813_, v_00_u03b2_814_, v_map_815_, v_f_816_, v_init_817_);
lean_dec_ref(v_map_815_);
return v_res_818_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5_spec__7(lean_object* v_00_u03b2_819_, lean_object* v_n_820_, lean_object* v_k_821_, lean_object* v_v_822_){
_start:
{
lean_object* v___x_823_; 
v___x_823_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5_spec__7___redArg(v_n_820_, v_k_821_, v_v_822_);
return v___x_823_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5_spec__8(lean_object* v_00_u03b2_824_, size_t v_depth_825_, lean_object* v_keys_826_, lean_object* v_vals_827_, lean_object* v_heq_828_, lean_object* v_i_829_, lean_object* v_entries_830_){
_start:
{
lean_object* v___x_831_; 
v___x_831_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5_spec__8___redArg(v_depth_825_, v_keys_826_, v_vals_827_, v_i_829_, v_entries_830_);
return v___x_831_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5_spec__8___boxed(lean_object* v_00_u03b2_832_, lean_object* v_depth_833_, lean_object* v_keys_834_, lean_object* v_vals_835_, lean_object* v_heq_836_, lean_object* v_i_837_, lean_object* v_entries_838_){
_start:
{
size_t v_depth_boxed_839_; lean_object* v_res_840_; 
v_depth_boxed_839_ = lean_unbox_usize(v_depth_833_);
lean_dec(v_depth_833_);
v_res_840_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5_spec__8(v_00_u03b2_832_, v_depth_boxed_839_, v_keys_834_, v_vals_835_, v_heq_836_, v_i_837_, v_entries_838_);
lean_dec_ref(v_vals_835_);
lean_dec_ref(v_keys_834_);
return v_res_840_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5(lean_object* v_00_u03c3_841_, lean_object* v_00_u03b1_842_, lean_object* v_00_u03b2_843_, lean_object* v_f_844_, lean_object* v_x_845_, lean_object* v_x_846_){
_start:
{
lean_object* v___x_847_; 
v___x_847_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5___redArg(v_f_844_, v_x_845_, v_x_846_);
return v___x_847_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5___boxed(lean_object* v_00_u03c3_848_, lean_object* v_00_u03b1_849_, lean_object* v_00_u03b2_850_, lean_object* v_f_851_, lean_object* v_x_852_, lean_object* v_x_853_){
_start:
{
lean_object* v_res_854_; 
v_res_854_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5(v_00_u03c3_848_, v_00_u03b1_849_, v_00_u03b2_850_, v_f_851_, v_x_852_, v_x_853_);
lean_dec_ref(v_x_852_);
return v_res_854_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5_spec__7_spec__9(lean_object* v_00_u03b2_855_, lean_object* v_x_856_, lean_object* v_x_857_, lean_object* v_x_858_, lean_object* v_x_859_){
_start:
{
lean_object* v___x_860_; 
v___x_860_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__5_spec__7_spec__9___redArg(v_x_856_, v_x_857_, v_x_858_, v_x_859_);
return v___x_860_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__8(lean_object* v_00_u03b1_861_, lean_object* v_00_u03b2_862_, lean_object* v_00_u03c3_863_, lean_object* v_f_864_, lean_object* v_as_865_, size_t v_i_866_, size_t v_stop_867_, lean_object* v_b_868_){
_start:
{
lean_object* v___x_869_; 
v___x_869_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__8___redArg(v_f_864_, v_as_865_, v_i_866_, v_stop_867_, v_b_868_);
return v___x_869_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__8___boxed(lean_object* v_00_u03b1_870_, lean_object* v_00_u03b2_871_, lean_object* v_00_u03c3_872_, lean_object* v_f_873_, lean_object* v_as_874_, lean_object* v_i_875_, lean_object* v_stop_876_, lean_object* v_b_877_){
_start:
{
size_t v_i_boxed_878_; size_t v_stop_boxed_879_; lean_object* v_res_880_; 
v_i_boxed_878_ = lean_unbox_usize(v_i_875_);
lean_dec(v_i_875_);
v_stop_boxed_879_ = lean_unbox_usize(v_stop_876_);
lean_dec(v_stop_876_);
v_res_880_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__8(v_00_u03b1_870_, v_00_u03b2_871_, v_00_u03c3_872_, v_f_873_, v_as_874_, v_i_boxed_878_, v_stop_boxed_879_, v_b_877_);
lean_dec_ref(v_as_874_);
return v_res_880_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__9(lean_object* v_00_u03c3_881_, lean_object* v_00_u03b1_882_, lean_object* v_00_u03b2_883_, lean_object* v_f_884_, lean_object* v_keys_885_, lean_object* v_vals_886_, lean_object* v_heq_887_, lean_object* v_i_888_, lean_object* v_acc_889_){
_start:
{
lean_object* v___x_890_; 
v___x_890_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__9___redArg(v_f_884_, v_keys_885_, v_vals_886_, v_i_888_, v_acc_889_);
return v___x_890_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__9___boxed(lean_object* v_00_u03c3_891_, lean_object* v_00_u03b1_892_, lean_object* v_00_u03b2_893_, lean_object* v_f_894_, lean_object* v_keys_895_, lean_object* v_vals_896_, lean_object* v_heq_897_, lean_object* v_i_898_, lean_object* v_acc_899_){
_start:
{
lean_object* v_res_900_; 
v_res_900_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__9(v_00_u03c3_891_, v_00_u03b1_892_, v_00_u03b2_893_, v_f_894_, v_keys_895_, v_vals_896_, v_heq_897_, v_i_898_, v_acc_899_);
lean_dec_ref(v_vals_896_);
lean_dec_ref(v_keys_895_);
return v_res_900_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_registerStructure_spec__3(lean_object* v_env_908_, lean_object* v_msg_909_){
_start:
{
lean_object* v___x_910_; 
v___x_910_ = lean_panic_fn_borrowed(v_env_908_, v_msg_909_);
return v___x_910_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_registerStructure_spec__3___boxed(lean_object* v_env_911_, lean_object* v_msg_912_){
_start:
{
lean_object* v_res_913_; 
v_res_913_ = l_panic___at___00Lean_registerStructure_spec__3(v_env_911_, v_msg_912_);
lean_dec_ref(v_env_911_);
return v_res_913_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerStructure___lam__0(lean_object* v_addEntryFn_914_, lean_object* v___x_915_, lean_object* v_s_916_){
_start:
{
lean_object* v_importedEntries_917_; lean_object* v_state_918_; lean_object* v___x_920_; uint8_t v_isShared_921_; uint8_t v_isSharedCheck_926_; 
v_importedEntries_917_ = lean_ctor_get(v_s_916_, 0);
v_state_918_ = lean_ctor_get(v_s_916_, 1);
v_isSharedCheck_926_ = !lean_is_exclusive(v_s_916_);
if (v_isSharedCheck_926_ == 0)
{
v___x_920_ = v_s_916_;
v_isShared_921_ = v_isSharedCheck_926_;
goto v_resetjp_919_;
}
else
{
lean_inc(v_state_918_);
lean_inc(v_importedEntries_917_);
lean_dec(v_s_916_);
v___x_920_ = lean_box(0);
v_isShared_921_ = v_isSharedCheck_926_;
goto v_resetjp_919_;
}
v_resetjp_919_:
{
lean_object* v_state_922_; lean_object* v___x_924_; 
v_state_922_ = lean_apply_2(v_addEntryFn_914_, v_state_918_, v___x_915_);
if (v_isShared_921_ == 0)
{
lean_ctor_set(v___x_920_, 1, v_state_922_);
v___x_924_ = v___x_920_;
goto v_reusejp_923_;
}
else
{
lean_object* v_reuseFailAlloc_925_; 
v_reuseFailAlloc_925_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_925_, 0, v_importedEntries_917_);
lean_ctor_set(v_reuseFailAlloc_925_, 1, v_state_922_);
v___x_924_ = v_reuseFailAlloc_925_;
goto v_reusejp_923_;
}
v_reusejp_923_:
{
return v___x_924_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_registerStructure_spec__1(size_t v_sz_927_, size_t v_i_928_, lean_object* v_bs_929_){
_start:
{
uint8_t v___x_930_; 
v___x_930_ = lean_usize_dec_lt(v_i_928_, v_sz_927_);
if (v___x_930_ == 0)
{
return v_bs_929_;
}
else
{
lean_object* v_v_931_; lean_object* v_fieldName_932_; lean_object* v___x_933_; lean_object* v_bs_x27_934_; size_t v___x_935_; size_t v___x_936_; lean_object* v___x_937_; 
v_v_931_ = lean_array_uget_borrowed(v_bs_929_, v_i_928_);
v_fieldName_932_ = lean_ctor_get(v_v_931_, 0);
lean_inc(v_fieldName_932_);
v___x_933_ = lean_unsigned_to_nat(0u);
v_bs_x27_934_ = lean_array_uset(v_bs_929_, v_i_928_, v___x_933_);
v___x_935_ = ((size_t)1ULL);
v___x_936_ = lean_usize_add(v_i_928_, v___x_935_);
v___x_937_ = lean_array_uset(v_bs_x27_934_, v_i_928_, v_fieldName_932_);
v_i_928_ = v___x_936_;
v_bs_929_ = v___x_937_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_registerStructure_spec__1___boxed(lean_object* v_sz_939_, lean_object* v_i_940_, lean_object* v_bs_941_){
_start:
{
size_t v_sz_boxed_942_; size_t v_i_boxed_943_; lean_object* v_res_944_; 
v_sz_boxed_942_ = lean_unbox_usize(v_sz_939_);
lean_dec(v_sz_939_);
v_i_boxed_943_ = lean_unbox_usize(v_i_940_);
lean_dec(v_i_940_);
v_res_944_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_registerStructure_spec__1(v_sz_boxed_942_, v_i_boxed_943_, v_bs_941_);
return v_res_944_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerStructure_spec__2_spec__3___redArg(lean_object* v_hi_945_, lean_object* v_pivot_946_, lean_object* v_as_947_, lean_object* v_i_948_, lean_object* v_k_949_){
_start:
{
uint8_t v___x_950_; 
v___x_950_ = lean_nat_dec_lt(v_k_949_, v_hi_945_);
if (v___x_950_ == 0)
{
lean_object* v___x_951_; lean_object* v___x_952_; 
lean_dec(v_k_949_);
v___x_951_ = lean_array_fswap(v_as_947_, v_i_948_, v_hi_945_);
v___x_952_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_952_, 0, v_i_948_);
lean_ctor_set(v___x_952_, 1, v___x_951_);
return v___x_952_;
}
else
{
lean_object* v___x_953_; uint8_t v___x_954_; 
v___x_953_ = lean_array_fget_borrowed(v_as_947_, v_k_949_);
v___x_954_ = l_Lean_StructureFieldInfo_lt(v___x_953_, v_pivot_946_);
if (v___x_954_ == 0)
{
lean_object* v___x_955_; lean_object* v___x_956_; 
v___x_955_ = lean_unsigned_to_nat(1u);
v___x_956_ = lean_nat_add(v_k_949_, v___x_955_);
lean_dec(v_k_949_);
v_k_949_ = v___x_956_;
goto _start;
}
else
{
lean_object* v___x_958_; lean_object* v___x_959_; lean_object* v___x_960_; lean_object* v___x_961_; 
v___x_958_ = lean_array_fswap(v_as_947_, v_i_948_, v_k_949_);
v___x_959_ = lean_unsigned_to_nat(1u);
v___x_960_ = lean_nat_add(v_i_948_, v___x_959_);
lean_dec(v_i_948_);
v___x_961_ = lean_nat_add(v_k_949_, v___x_959_);
lean_dec(v_k_949_);
v_as_947_ = v___x_958_;
v_i_948_ = v___x_960_;
v_k_949_ = v___x_961_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerStructure_spec__2_spec__3___redArg___boxed(lean_object* v_hi_963_, lean_object* v_pivot_964_, lean_object* v_as_965_, lean_object* v_i_966_, lean_object* v_k_967_){
_start:
{
lean_object* v_res_968_; 
v_res_968_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerStructure_spec__2_spec__3___redArg(v_hi_963_, v_pivot_964_, v_as_965_, v_i_966_, v_k_967_);
lean_dec_ref(v_pivot_964_);
lean_dec(v_hi_963_);
return v_res_968_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerStructure_spec__2___redArg(lean_object* v_n_969_, lean_object* v_as_970_, lean_object* v_lo_971_, lean_object* v_hi_972_){
_start:
{
lean_object* v___y_974_; uint8_t v___x_984_; 
v___x_984_ = lean_nat_dec_lt(v_lo_971_, v_hi_972_);
if (v___x_984_ == 0)
{
lean_dec(v_lo_971_);
return v_as_970_;
}
else
{
lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v_mid_987_; lean_object* v___y_989_; lean_object* v___y_995_; lean_object* v___x_1000_; lean_object* v___x_1001_; uint8_t v___x_1002_; 
v___x_985_ = lean_nat_add(v_lo_971_, v_hi_972_);
v___x_986_ = lean_unsigned_to_nat(1u);
v_mid_987_ = lean_nat_shiftr(v___x_985_, v___x_986_);
lean_dec(v___x_985_);
v___x_1000_ = lean_array_fget_borrowed(v_as_970_, v_mid_987_);
v___x_1001_ = lean_array_fget_borrowed(v_as_970_, v_lo_971_);
v___x_1002_ = l_Lean_StructureFieldInfo_lt(v___x_1000_, v___x_1001_);
if (v___x_1002_ == 0)
{
v___y_995_ = v_as_970_;
goto v___jp_994_;
}
else
{
lean_object* v___x_1003_; 
v___x_1003_ = lean_array_fswap(v_as_970_, v_lo_971_, v_mid_987_);
v___y_995_ = v___x_1003_;
goto v___jp_994_;
}
v___jp_988_:
{
lean_object* v___x_990_; lean_object* v___x_991_; uint8_t v___x_992_; 
v___x_990_ = lean_array_fget_borrowed(v___y_989_, v_mid_987_);
v___x_991_ = lean_array_fget_borrowed(v___y_989_, v_hi_972_);
v___x_992_ = l_Lean_StructureFieldInfo_lt(v___x_990_, v___x_991_);
if (v___x_992_ == 0)
{
lean_dec(v_mid_987_);
v___y_974_ = v___y_989_;
goto v___jp_973_;
}
else
{
lean_object* v___x_993_; 
v___x_993_ = lean_array_fswap(v___y_989_, v_mid_987_, v_hi_972_);
lean_dec(v_mid_987_);
v___y_974_ = v___x_993_;
goto v___jp_973_;
}
}
v___jp_994_:
{
lean_object* v___x_996_; lean_object* v___x_997_; uint8_t v___x_998_; 
v___x_996_ = lean_array_fget_borrowed(v___y_995_, v_hi_972_);
v___x_997_ = lean_array_fget_borrowed(v___y_995_, v_lo_971_);
v___x_998_ = l_Lean_StructureFieldInfo_lt(v___x_996_, v___x_997_);
if (v___x_998_ == 0)
{
v___y_989_ = v___y_995_;
goto v___jp_988_;
}
else
{
lean_object* v___x_999_; 
v___x_999_ = lean_array_fswap(v___y_995_, v_lo_971_, v_hi_972_);
v___y_989_ = v___x_999_;
goto v___jp_988_;
}
}
}
v___jp_973_:
{
lean_object* v_pivot_975_; lean_object* v___x_976_; lean_object* v_fst_977_; lean_object* v_snd_978_; uint8_t v___x_979_; 
v_pivot_975_ = lean_array_fget(v___y_974_, v_hi_972_);
lean_inc_n(v_lo_971_, 2);
v___x_976_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerStructure_spec__2_spec__3___redArg(v_hi_972_, v_pivot_975_, v___y_974_, v_lo_971_, v_lo_971_);
lean_dec(v_pivot_975_);
v_fst_977_ = lean_ctor_get(v___x_976_, 0);
lean_inc(v_fst_977_);
v_snd_978_ = lean_ctor_get(v___x_976_, 1);
lean_inc(v_snd_978_);
lean_dec_ref(v___x_976_);
v___x_979_ = lean_nat_dec_le(v_hi_972_, v_fst_977_);
if (v___x_979_ == 0)
{
lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_982_; 
v___x_980_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerStructure_spec__2___redArg(v_n_969_, v_snd_978_, v_lo_971_, v_fst_977_);
v___x_981_ = lean_unsigned_to_nat(1u);
v___x_982_ = lean_nat_add(v_fst_977_, v___x_981_);
lean_dec(v_fst_977_);
v_as_970_ = v___x_980_;
v_lo_971_ = v___x_982_;
goto _start;
}
else
{
lean_dec(v_fst_977_);
lean_dec(v_lo_971_);
return v_snd_978_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerStructure_spec__2___redArg___boxed(lean_object* v_n_1004_, lean_object* v_as_1005_, lean_object* v_lo_1006_, lean_object* v_hi_1007_){
_start:
{
lean_object* v_res_1008_; 
v_res_1008_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerStructure_spec__2___redArg(v_n_1004_, v_as_1005_, v_lo_1006_, v_hi_1007_);
lean_dec(v_hi_1007_);
lean_dec(v_n_1004_);
return v_res_1008_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0_spec__2___redArg(lean_object* v_keys_1009_, lean_object* v_i_1010_, lean_object* v_k_1011_){
_start:
{
lean_object* v___x_1012_; uint8_t v___x_1013_; 
v___x_1012_ = lean_array_get_size(v_keys_1009_);
v___x_1013_ = lean_nat_dec_lt(v_i_1010_, v___x_1012_);
if (v___x_1013_ == 0)
{
lean_dec(v_i_1010_);
return v___x_1013_;
}
else
{
lean_object* v_k_x27_1014_; uint8_t v___x_1015_; 
v_k_x27_1014_ = lean_array_fget_borrowed(v_keys_1009_, v_i_1010_);
v___x_1015_ = lean_name_eq(v_k_1011_, v_k_x27_1014_);
if (v___x_1015_ == 0)
{
lean_object* v___x_1016_; lean_object* v___x_1017_; 
v___x_1016_ = lean_unsigned_to_nat(1u);
v___x_1017_ = lean_nat_add(v_i_1010_, v___x_1016_);
lean_dec(v_i_1010_);
v_i_1010_ = v___x_1017_;
goto _start;
}
else
{
lean_dec(v_i_1010_);
return v___x_1013_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_keys_1019_, lean_object* v_i_1020_, lean_object* v_k_1021_){
_start:
{
uint8_t v_res_1022_; lean_object* v_r_1023_; 
v_res_1022_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0_spec__2___redArg(v_keys_1019_, v_i_1020_, v_k_1021_);
lean_dec(v_k_1021_);
lean_dec_ref(v_keys_1019_);
v_r_1023_ = lean_box(v_res_1022_);
return v_r_1023_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0___redArg(lean_object* v_x_1024_, size_t v_x_1025_, lean_object* v_x_1026_){
_start:
{
if (lean_obj_tag(v_x_1024_) == 0)
{
lean_object* v_es_1027_; lean_object* v___x_1028_; size_t v___x_1029_; size_t v___x_1030_; lean_object* v_j_1031_; lean_object* v___x_1032_; 
v_es_1027_ = lean_ctor_get(v_x_1024_, 0);
v___x_1028_ = lean_box(2);
v___x_1029_ = ((size_t)31ULL);
v___x_1030_ = lean_usize_land(v_x_1025_, v___x_1029_);
v_j_1031_ = lean_usize_to_nat(v___x_1030_);
v___x_1032_ = lean_array_get_borrowed(v___x_1028_, v_es_1027_, v_j_1031_);
lean_dec(v_j_1031_);
switch(lean_obj_tag(v___x_1032_))
{
case 0:
{
lean_object* v_key_1033_; uint8_t v___x_1034_; 
v_key_1033_ = lean_ctor_get(v___x_1032_, 0);
v___x_1034_ = lean_name_eq(v_x_1026_, v_key_1033_);
return v___x_1034_;
}
case 1:
{
lean_object* v_node_1035_; size_t v___x_1036_; size_t v___x_1037_; 
v_node_1035_ = lean_ctor_get(v___x_1032_, 0);
v___x_1036_ = ((size_t)5ULL);
v___x_1037_ = lean_usize_shift_right(v_x_1025_, v___x_1036_);
v_x_1024_ = v_node_1035_;
v_x_1025_ = v___x_1037_;
goto _start;
}
default: 
{
uint8_t v___x_1039_; 
v___x_1039_ = 0;
return v___x_1039_;
}
}
}
else
{
lean_object* v_ks_1040_; lean_object* v___x_1041_; uint8_t v___x_1042_; 
v_ks_1040_ = lean_ctor_get(v_x_1024_, 0);
v___x_1041_ = lean_unsigned_to_nat(0u);
v___x_1042_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0_spec__2___redArg(v_ks_1040_, v___x_1041_, v_x_1026_);
return v___x_1042_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0___redArg___boxed(lean_object* v_x_1043_, lean_object* v_x_1044_, lean_object* v_x_1045_){
_start:
{
size_t v_x_656__boxed_1046_; uint8_t v_res_1047_; lean_object* v_r_1048_; 
v_x_656__boxed_1046_ = lean_unbox_usize(v_x_1044_);
lean_dec(v_x_1044_);
v_res_1047_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0___redArg(v_x_1043_, v_x_656__boxed_1046_, v_x_1045_);
lean_dec(v_x_1045_);
lean_dec_ref(v_x_1043_);
v_r_1048_ = lean_box(v_res_1047_);
return v_r_1048_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0___redArg(lean_object* v_x_1049_, lean_object* v_x_1050_){
_start:
{
uint64_t v___y_1052_; 
if (lean_obj_tag(v_x_1050_) == 0)
{
uint64_t v___x_1055_; 
v___x_1055_ = 1723ULL;
v___y_1052_ = v___x_1055_;
goto v___jp_1051_;
}
else
{
uint64_t v_hash_1056_; 
v_hash_1056_ = lean_ctor_get_uint64(v_x_1050_, sizeof(void*)*2);
v___y_1052_ = v_hash_1056_;
goto v___jp_1051_;
}
v___jp_1051_:
{
size_t v___x_1053_; uint8_t v___x_1054_; 
v___x_1053_ = lean_uint64_to_usize(v___y_1052_);
v___x_1054_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0___redArg(v_x_1049_, v___x_1053_, v_x_1050_);
return v___x_1054_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0___redArg___boxed(lean_object* v_x_1057_, lean_object* v_x_1058_){
_start:
{
uint8_t v_res_1059_; lean_object* v_r_1060_; 
v_res_1059_ = l_Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0___redArg(v_x_1057_, v_x_1058_);
lean_dec(v_x_1058_);
lean_dec_ref(v_x_1057_);
v_r_1060_ = lean_box(v_res_1059_);
return v_r_1060_;
}
}
static lean_object* _init_l_Lean_registerStructure___closed__0(void){
_start:
{
lean_object* v___x_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; 
v___x_1061_ = l_Lean_instInhabitedStructureState_default;
v___x_1062_ = lean_box(0);
v___x_1063_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1063_, 0, v___x_1062_);
lean_ctor_set(v___x_1063_, 1, v___x_1061_);
return v___x_1063_;
}
}
static lean_object* _init_l_Lean_registerStructure___closed__1(void){
_start:
{
lean_object* v___x_1064_; lean_object* v___x_1065_; 
v___x_1064_ = lean_obj_once(&l_Lean_registerStructure___closed__0, &l_Lean_registerStructure___closed__0_once, _init_l_Lean_registerStructure___closed__0);
v___x_1065_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1064_);
return v___x_1065_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerStructure(lean_object* v_env_1072_, lean_object* v_e_1073_){
_start:
{
lean_object* v___x_1074_; lean_object* v_toEnvExtension_1075_; lean_object* v_addEntryFn_1076_; lean_object* v_asyncMode_1077_; uint8_t v_logWrites_1078_; lean_object* v___x_1079_; uint8_t v___x_1080_; lean_object* v___x_1081_; lean_object* v___x_1082_; lean_object* v_state_1083_; lean_object* v_snd_1084_; lean_object* v_structName_1085_; lean_object* v_fields_1086_; uint8_t v___x_1087_; 
v___x_1074_ = l___private_Lean_Structure_0__Lean_structureExt;
v_toEnvExtension_1075_ = lean_ctor_get(v___x_1074_, 0);
v_addEntryFn_1076_ = lean_ctor_get(v___x_1074_, 3);
v_asyncMode_1077_ = lean_ctor_get(v_toEnvExtension_1075_, 2);
v_logWrites_1078_ = lean_ctor_get_uint8(v_toEnvExtension_1075_, sizeof(void*)*6);
v___x_1079_ = lean_box(0);
v___x_1080_ = 0;
v___x_1081_ = lean_obj_once(&l_Lean_registerStructure___closed__1, &l_Lean_registerStructure___closed__1_once, _init_l_Lean_registerStructure___closed__1);
v___x_1082_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1081_, v_toEnvExtension_1075_, v_env_1072_, v_asyncMode_1077_, v___x_1079_, v___x_1080_);
v_state_1083_ = lean_ctor_get(v___x_1082_, 1);
lean_inc(v_state_1083_);
lean_dec(v___x_1082_);
v_snd_1084_ = lean_ctor_get(v_state_1083_, 1);
lean_inc(v_snd_1084_);
lean_dec(v_state_1083_);
v_structName_1085_ = lean_ctor_get(v_e_1073_, 0);
lean_inc(v_structName_1085_);
v_fields_1086_ = lean_ctor_get(v_e_1073_, 1);
lean_inc_ref(v_fields_1086_);
lean_dec_ref(v_e_1073_);
v___x_1087_ = l_Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0___redArg(v_snd_1084_, v_structName_1085_);
lean_dec(v_snd_1084_);
if (v___x_1087_ == 0)
{
size_t v_sz_1088_; size_t v___x_1089_; lean_object* v___x_1090_; lean_object* v___y_1092_; lean_object* v___x_1100_; lean_object* v___y_1102_; lean_object* v___y_1103_; lean_object* v___x_1105_; uint8_t v___x_1106_; 
v_sz_1088_ = lean_array_size(v_fields_1086_);
v___x_1089_ = ((size_t)0ULL);
lean_inc_ref(v_fields_1086_);
v___x_1090_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_registerStructure_spec__1(v_sz_1088_, v___x_1089_, v_fields_1086_);
v___x_1100_ = lean_array_get_size(v_fields_1086_);
v___x_1105_ = lean_unsigned_to_nat(0u);
v___x_1106_ = lean_nat_dec_eq(v___x_1100_, v___x_1105_);
if (v___x_1106_ == 0)
{
lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___y_1110_; uint8_t v___x_1112_; 
v___x_1107_ = lean_unsigned_to_nat(1u);
v___x_1108_ = lean_nat_sub(v___x_1100_, v___x_1107_);
v___x_1112_ = lean_nat_dec_le(v___x_1105_, v___x_1108_);
if (v___x_1112_ == 0)
{
lean_inc(v___x_1108_);
v___y_1110_ = v___x_1108_;
goto v___jp_1109_;
}
else
{
v___y_1110_ = v___x_1105_;
goto v___jp_1109_;
}
v___jp_1109_:
{
uint8_t v___x_1111_; 
v___x_1111_ = lean_nat_dec_le(v___y_1110_, v___x_1108_);
if (v___x_1111_ == 0)
{
lean_dec(v___x_1108_);
lean_inc(v___y_1110_);
v___y_1102_ = v___y_1110_;
v___y_1103_ = v___y_1110_;
goto v___jp_1101_;
}
else
{
v___y_1102_ = v___y_1110_;
v___y_1103_ = v___x_1108_;
goto v___jp_1101_;
}
}
}
else
{
v___y_1092_ = v_fields_1086_;
goto v___jp_1091_;
}
v___jp_1091_:
{
lean_object* v___x_1093_; lean_object* v___x_1094_; lean_object* v___f_1095_; uint8_t v___x_1096_; 
v___x_1093_ = ((lean_object*)(l_Lean_registerStructure___closed__2));
lean_inc(v_structName_1085_);
v___x_1094_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1094_, 0, v_structName_1085_);
lean_ctor_set(v___x_1094_, 1, v___x_1090_);
lean_ctor_set(v___x_1094_, 2, v___y_1092_);
lean_ctor_set(v___x_1094_, 3, v___x_1093_);
lean_inc(v_addEntryFn_1076_);
v___f_1095_ = lean_alloc_closure((void*)(l_Lean_registerStructure___lam__0), 3, 2);
lean_closure_set(v___f_1095_, 0, v_addEntryFn_1076_);
lean_closure_set(v___f_1095_, 1, v___x_1094_);
v___x_1096_ = 1;
if (v_logWrites_1078_ == 0)
{
lean_object* v___x_1097_; 
lean_dec(v_structName_1085_);
lean_inc_ref(v_toEnvExtension_1075_);
v___x_1097_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1075_, v_env_1072_, v___f_1095_, v_asyncMode_1077_, v___x_1079_, v___x_1096_);
return v___x_1097_;
}
else
{
lean_object* v___x_1098_; lean_object* v___x_1099_; 
v___x_1098_ = l_Lean_Environment_logDeclChange(v_env_1072_, v_structName_1085_);
lean_inc_ref(v_toEnvExtension_1075_);
v___x_1099_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1075_, v___x_1098_, v___f_1095_, v_asyncMode_1077_, v___x_1079_, v___x_1096_);
return v___x_1099_;
}
}
v___jp_1101_:
{
lean_object* v___x_1104_; 
v___x_1104_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerStructure_spec__2___redArg(v___x_1100_, v_fields_1086_, v___y_1102_, v___y_1103_);
lean_dec(v___y_1103_);
v___y_1092_ = v___x_1104_;
goto v___jp_1091_;
}
}
else
{
lean_object* v___x_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; lean_object* v___x_1116_; lean_object* v___x_1117_; lean_object* v___x_1118_; lean_object* v___x_1119_; lean_object* v___x_1120_; lean_object* v___x_1121_; lean_object* v___x_1122_; lean_object* v___x_1123_; 
lean_dec_ref(v_fields_1086_);
v___x_1113_ = ((lean_object*)(l_Lean_registerStructure___closed__3));
v___x_1114_ = ((lean_object*)(l_Lean_registerStructure___closed__4));
v___x_1115_ = lean_unsigned_to_nat(116u);
v___x_1116_ = lean_unsigned_to_nat(4u);
v___x_1117_ = ((lean_object*)(l_Lean_registerStructure___closed__5));
v___x_1118_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_structName_1085_, v___x_1087_);
v___x_1119_ = lean_string_append(v___x_1117_, v___x_1118_);
lean_dec_ref(v___x_1118_);
v___x_1120_ = ((lean_object*)(l_Lean_registerStructure___closed__6));
v___x_1121_ = lean_string_append(v___x_1119_, v___x_1120_);
v___x_1122_ = l_mkPanicMessageWithDecl(v___x_1113_, v___x_1114_, v___x_1115_, v___x_1116_, v___x_1121_);
lean_dec_ref(v___x_1121_);
v___x_1123_ = lean_panic_fn_borrowed(v_env_1072_, v___x_1122_);
lean_dec_ref(v_env_1072_);
return v___x_1123_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0(lean_object* v_00_u03b2_1124_, lean_object* v_x_1125_, lean_object* v_x_1126_){
_start:
{
uint8_t v___x_1127_; 
v___x_1127_ = l_Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0___redArg(v_x_1125_, v_x_1126_);
return v___x_1127_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0___boxed(lean_object* v_00_u03b2_1128_, lean_object* v_x_1129_, lean_object* v_x_1130_){
_start:
{
uint8_t v_res_1131_; lean_object* v_r_1132_; 
v_res_1131_ = l_Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0(v_00_u03b2_1128_, v_x_1129_, v_x_1130_);
lean_dec(v_x_1130_);
lean_dec_ref(v_x_1129_);
v_r_1132_ = lean_box(v_res_1131_);
return v_r_1132_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerStructure_spec__2(lean_object* v_n_1133_, lean_object* v_as_1134_, lean_object* v_lo_1135_, lean_object* v_hi_1136_, lean_object* v_w_1137_, lean_object* v_hlo_1138_, lean_object* v_hhi_1139_){
_start:
{
lean_object* v___x_1140_; 
v___x_1140_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerStructure_spec__2___redArg(v_n_1133_, v_as_1134_, v_lo_1135_, v_hi_1136_);
return v___x_1140_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerStructure_spec__2___boxed(lean_object* v_n_1141_, lean_object* v_as_1142_, lean_object* v_lo_1143_, lean_object* v_hi_1144_, lean_object* v_w_1145_, lean_object* v_hlo_1146_, lean_object* v_hhi_1147_){
_start:
{
lean_object* v_res_1148_; 
v_res_1148_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerStructure_spec__2(v_n_1141_, v_as_1142_, v_lo_1143_, v_hi_1144_, v_w_1145_, v_hlo_1146_, v_hhi_1147_);
lean_dec(v_hi_1144_);
lean_dec(v_n_1141_);
return v_res_1148_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0(lean_object* v_00_u03b2_1149_, lean_object* v_x_1150_, size_t v_x_1151_, lean_object* v_x_1152_){
_start:
{
uint8_t v___x_1153_; 
v___x_1153_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0___redArg(v_x_1150_, v_x_1151_, v_x_1152_);
return v___x_1153_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1154_, lean_object* v_x_1155_, lean_object* v_x_1156_, lean_object* v_x_1157_){
_start:
{
size_t v_x_839__boxed_1158_; uint8_t v_res_1159_; lean_object* v_r_1160_; 
v_x_839__boxed_1158_ = lean_unbox_usize(v_x_1156_);
lean_dec(v_x_1156_);
v_res_1159_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0(v_00_u03b2_1154_, v_x_1155_, v_x_839__boxed_1158_, v_x_1157_);
lean_dec(v_x_1157_);
lean_dec_ref(v_x_1155_);
v_r_1160_ = lean_box(v_res_1159_);
return v_r_1160_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerStructure_spec__2_spec__3(lean_object* v_n_1161_, lean_object* v_lo_1162_, lean_object* v_hi_1163_, lean_object* v_hhi_1164_, lean_object* v_pivot_1165_, lean_object* v_as_1166_, lean_object* v_i_1167_, lean_object* v_k_1168_, lean_object* v_ilo_1169_, lean_object* v_ik_1170_, lean_object* v_w_1171_){
_start:
{
lean_object* v___x_1172_; 
v___x_1172_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerStructure_spec__2_spec__3___redArg(v_hi_1163_, v_pivot_1165_, v_as_1166_, v_i_1167_, v_k_1168_);
return v___x_1172_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerStructure_spec__2_spec__3___boxed(lean_object* v_n_1173_, lean_object* v_lo_1174_, lean_object* v_hi_1175_, lean_object* v_hhi_1176_, lean_object* v_pivot_1177_, lean_object* v_as_1178_, lean_object* v_i_1179_, lean_object* v_k_1180_, lean_object* v_ilo_1181_, lean_object* v_ik_1182_, lean_object* v_w_1183_){
_start:
{
lean_object* v_res_1184_; 
v_res_1184_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerStructure_spec__2_spec__3(v_n_1173_, v_lo_1174_, v_hi_1175_, v_hhi_1176_, v_pivot_1177_, v_as_1178_, v_i_1179_, v_k_1180_, v_ilo_1181_, v_ik_1182_, v_w_1183_);
lean_dec_ref(v_pivot_1177_);
lean_dec(v_hi_1175_);
lean_dec(v_lo_1174_);
lean_dec(v_n_1173_);
return v_res_1184_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_1185_, lean_object* v_keys_1186_, lean_object* v_vals_1187_, lean_object* v_heq_1188_, lean_object* v_i_1189_, lean_object* v_k_1190_){
_start:
{
uint8_t v___x_1191_; 
v___x_1191_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0_spec__2___redArg(v_keys_1186_, v_i_1189_, v_k_1190_);
return v___x_1191_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_1192_, lean_object* v_keys_1193_, lean_object* v_vals_1194_, lean_object* v_heq_1195_, lean_object* v_i_1196_, lean_object* v_k_1197_){
_start:
{
uint8_t v_res_1198_; lean_object* v_r_1199_; 
v_res_1198_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0_spec__2(v_00_u03b2_1192_, v_keys_1193_, v_vals_1194_, v_heq_1195_, v_i_1196_, v_k_1197_);
lean_dec(v_k_1197_);
lean_dec_ref(v_vals_1194_);
lean_dec_ref(v_keys_1193_);
v_r_1199_ = lean_box(v_res_1198_);
return v_r_1199_;
}
}
LEAN_EXPORT lean_object* l_Lean_setStructureParents___redArg___lam__1(lean_object* v_val_1200_, lean_object* v_parentInfo_1201_, lean_object* v_addEntryFn_1202_, uint8_t v_logWrites_1203_, lean_object* v_toEnvExtension_1204_, lean_object* v_asyncMode_1205_, lean_object* v___x_1206_, lean_object* v_structName_1207_, lean_object* v_x_1208_){
_start:
{
lean_object* v_structName_1209_; lean_object* v_fieldNames_1210_; lean_object* v_fieldInfo_1211_; lean_object* v___x_1213_; uint8_t v_isShared_1214_; uint8_t v_isSharedCheck_1223_; 
v_structName_1209_ = lean_ctor_get(v_val_1200_, 0);
v_fieldNames_1210_ = lean_ctor_get(v_val_1200_, 1);
v_fieldInfo_1211_ = lean_ctor_get(v_val_1200_, 2);
v_isSharedCheck_1223_ = !lean_is_exclusive(v_val_1200_);
if (v_isSharedCheck_1223_ == 0)
{
lean_object* v_unused_1224_; 
v_unused_1224_ = lean_ctor_get(v_val_1200_, 3);
lean_dec(v_unused_1224_);
v___x_1213_ = v_val_1200_;
v_isShared_1214_ = v_isSharedCheck_1223_;
goto v_resetjp_1212_;
}
else
{
lean_inc(v_fieldInfo_1211_);
lean_inc(v_fieldNames_1210_);
lean_inc(v_structName_1209_);
lean_dec(v_val_1200_);
v___x_1213_ = lean_box(0);
v_isShared_1214_ = v_isSharedCheck_1223_;
goto v_resetjp_1212_;
}
v_resetjp_1212_:
{
lean_object* v___x_1216_; 
if (v_isShared_1214_ == 0)
{
lean_ctor_set(v___x_1213_, 3, v_parentInfo_1201_);
v___x_1216_ = v___x_1213_;
goto v_reusejp_1215_;
}
else
{
lean_object* v_reuseFailAlloc_1222_; 
v_reuseFailAlloc_1222_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1222_, 0, v_structName_1209_);
lean_ctor_set(v_reuseFailAlloc_1222_, 1, v_fieldNames_1210_);
lean_ctor_set(v_reuseFailAlloc_1222_, 2, v_fieldInfo_1211_);
lean_ctor_set(v_reuseFailAlloc_1222_, 3, v_parentInfo_1201_);
v___x_1216_ = v_reuseFailAlloc_1222_;
goto v_reusejp_1215_;
}
v_reusejp_1215_:
{
lean_object* v___f_1217_; uint8_t v___x_1218_; 
v___f_1217_ = lean_alloc_closure((void*)(l_Lean_registerStructure___lam__0), 3, 2);
lean_closure_set(v___f_1217_, 0, v_addEntryFn_1202_);
lean_closure_set(v___f_1217_, 1, v___x_1216_);
v___x_1218_ = 1;
if (v_logWrites_1203_ == 0)
{
lean_object* v___x_1219_; 
lean_dec(v_structName_1207_);
v___x_1219_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1204_, v_x_1208_, v___f_1217_, v_asyncMode_1205_, v___x_1206_, v___x_1218_);
return v___x_1219_;
}
else
{
lean_object* v___x_1220_; lean_object* v___x_1221_; 
v___x_1220_ = l_Lean_Environment_logDeclChange(v_x_1208_, v_structName_1207_);
v___x_1221_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1204_, v___x_1220_, v___f_1217_, v_asyncMode_1205_, v___x_1206_, v___x_1218_);
return v___x_1221_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setStructureParents___redArg___lam__1___boxed(lean_object* v_val_1225_, lean_object* v_parentInfo_1226_, lean_object* v_addEntryFn_1227_, lean_object* v_logWrites_1228_, lean_object* v_toEnvExtension_1229_, lean_object* v_asyncMode_1230_, lean_object* v___x_1231_, lean_object* v_structName_1232_, lean_object* v_x_1233_){
_start:
{
uint8_t v_logWrites_boxed_1234_; lean_object* v_res_1235_; 
v_logWrites_boxed_1234_ = lean_unbox(v_logWrites_1228_);
v_res_1235_ = l_Lean_setStructureParents___redArg___lam__1(v_val_1225_, v_parentInfo_1226_, v_addEntryFn_1227_, v_logWrites_boxed_1234_, v_toEnvExtension_1229_, v_asyncMode_1230_, v___x_1231_, v_structName_1232_, v_x_1233_);
lean_dec(v_asyncMode_1230_);
return v_res_1235_;
}
}
static lean_object* _init_l_Lean_setStructureParents___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1237_; lean_object* v___x_1238_; 
v___x_1237_ = ((lean_object*)(l_Lean_setStructureParents___redArg___lam__0___closed__0));
v___x_1238_ = l_Lean_stringToMessageData(v___x_1237_);
return v___x_1238_;
}
}
static lean_object* _init_l_Lean_setStructureParents___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_1240_; lean_object* v___x_1241_; 
v___x_1240_ = ((lean_object*)(l_Lean_setStructureParents___redArg___lam__0___closed__2));
v___x_1241_ = l_Lean_stringToMessageData(v___x_1240_);
return v___x_1241_;
}
}
LEAN_EXPORT lean_object* l_Lean_setStructureParents___redArg___lam__0(lean_object* v___x_1242_, lean_object* v___x_1243_, lean_object* v___x_1244_, lean_object* v_structName_1245_, lean_object* v_parentInfo_1246_, lean_object* v_modifyEnv_1247_, lean_object* v_inst_1248_, lean_object* v_inst_1249_, lean_object* v_____do__lift_1250_){
_start:
{
lean_object* v___x_1251_; lean_object* v_toEnvExtension_1252_; lean_object* v_addEntryFn_1253_; lean_object* v_asyncMode_1254_; uint8_t v_logWrites_1255_; lean_object* v___x_1256_; uint8_t v___x_1257_; lean_object* v___x_1258_; lean_object* v___x_1259_; lean_object* v_state_1260_; lean_object* v___x_1262_; uint8_t v_isShared_1263_; uint8_t v_isSharedCheck_1285_; 
v___x_1251_ = l___private_Lean_Structure_0__Lean_structureExt;
v_toEnvExtension_1252_ = lean_ctor_get(v___x_1251_, 0);
v_addEntryFn_1253_ = lean_ctor_get(v___x_1251_, 3);
v_asyncMode_1254_ = lean_ctor_get(v_toEnvExtension_1252_, 2);
v_logWrites_1255_ = lean_ctor_get_uint8(v_toEnvExtension_1252_, sizeof(void*)*6);
v___x_1256_ = lean_box(0);
v___x_1257_ = 0;
v___x_1258_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1242_);
v___x_1259_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1258_, v_toEnvExtension_1252_, v_____do__lift_1250_, v_asyncMode_1254_, v___x_1256_, v___x_1257_);
lean_dec_ref(v___x_1258_);
v_state_1260_ = lean_ctor_get(v___x_1259_, 1);
v_isSharedCheck_1285_ = !lean_is_exclusive(v___x_1259_);
if (v_isSharedCheck_1285_ == 0)
{
lean_object* v_unused_1286_; 
v_unused_1286_ = lean_ctor_get(v___x_1259_, 0);
lean_dec(v_unused_1286_);
v___x_1262_ = v___x_1259_;
v_isShared_1263_ = v_isSharedCheck_1285_;
goto v_resetjp_1261_;
}
else
{
lean_inc(v_state_1260_);
lean_dec(v___x_1259_);
v___x_1262_ = lean_box(0);
v_isShared_1263_ = v_isSharedCheck_1285_;
goto v_resetjp_1261_;
}
v_resetjp_1261_:
{
lean_object* v_snd_1264_; lean_object* v___x_1266_; uint8_t v_isShared_1267_; uint8_t v_isSharedCheck_1283_; 
v_snd_1264_ = lean_ctor_get(v_state_1260_, 1);
v_isSharedCheck_1283_ = !lean_is_exclusive(v_state_1260_);
if (v_isSharedCheck_1283_ == 0)
{
lean_object* v_unused_1284_; 
v_unused_1284_ = lean_ctor_get(v_state_1260_, 0);
lean_dec(v_unused_1284_);
v___x_1266_ = v_state_1260_;
v_isShared_1267_ = v_isSharedCheck_1283_;
goto v_resetjp_1265_;
}
else
{
lean_inc(v_snd_1264_);
lean_dec(v_state_1260_);
v___x_1266_ = lean_box(0);
v_isShared_1267_ = v_isSharedCheck_1283_;
goto v_resetjp_1265_;
}
v_resetjp_1265_:
{
lean_object* v___x_1268_; 
lean_inc(v_structName_1245_);
v___x_1268_ = l_Lean_PersistentHashMap_find_x3f___redArg(v___x_1243_, v___x_1244_, v_snd_1264_, v_structName_1245_);
lean_dec(v_snd_1264_);
if (lean_obj_tag(v___x_1268_) == 1)
{
lean_object* v_val_1269_; lean_object* v___x_1270_; lean_object* v___f_1271_; lean_object* v___x_1272_; 
lean_del_object(v___x_1266_);
lean_del_object(v___x_1262_);
lean_dec_ref(v_inst_1249_);
lean_dec_ref(v_inst_1248_);
v_val_1269_ = lean_ctor_get(v___x_1268_, 0);
lean_inc(v_val_1269_);
lean_dec_ref_known(v___x_1268_, 1);
v___x_1270_ = lean_box(v_logWrites_1255_);
lean_inc(v_asyncMode_1254_);
lean_inc_ref(v_toEnvExtension_1252_);
lean_inc(v_addEntryFn_1253_);
v___f_1271_ = lean_alloc_closure((void*)(l_Lean_setStructureParents___redArg___lam__1___boxed), 9, 8);
lean_closure_set(v___f_1271_, 0, v_val_1269_);
lean_closure_set(v___f_1271_, 1, v_parentInfo_1246_);
lean_closure_set(v___f_1271_, 2, v_addEntryFn_1253_);
lean_closure_set(v___f_1271_, 3, v___x_1270_);
lean_closure_set(v___f_1271_, 4, v_toEnvExtension_1252_);
lean_closure_set(v___f_1271_, 5, v_asyncMode_1254_);
lean_closure_set(v___f_1271_, 6, v___x_1256_);
lean_closure_set(v___f_1271_, 7, v_structName_1245_);
v___x_1272_ = lean_apply_1(v_modifyEnv_1247_, v___f_1271_);
return v___x_1272_;
}
else
{
lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1276_; 
lean_dec(v___x_1268_);
lean_dec(v_modifyEnv_1247_);
lean_dec_ref(v_parentInfo_1246_);
v___x_1273_ = lean_obj_once(&l_Lean_setStructureParents___redArg___lam__0___closed__1, &l_Lean_setStructureParents___redArg___lam__0___closed__1_once, _init_l_Lean_setStructureParents___redArg___lam__0___closed__1);
v___x_1274_ = l_Lean_MessageData_ofName(v_structName_1245_);
if (v_isShared_1267_ == 0)
{
lean_ctor_set_tag(v___x_1266_, 7);
lean_ctor_set(v___x_1266_, 1, v___x_1274_);
lean_ctor_set(v___x_1266_, 0, v___x_1273_);
v___x_1276_ = v___x_1266_;
goto v_reusejp_1275_;
}
else
{
lean_object* v_reuseFailAlloc_1282_; 
v_reuseFailAlloc_1282_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1282_, 0, v___x_1273_);
lean_ctor_set(v_reuseFailAlloc_1282_, 1, v___x_1274_);
v___x_1276_ = v_reuseFailAlloc_1282_;
goto v_reusejp_1275_;
}
v_reusejp_1275_:
{
lean_object* v___x_1277_; lean_object* v___x_1279_; 
v___x_1277_ = lean_obj_once(&l_Lean_setStructureParents___redArg___lam__0___closed__3, &l_Lean_setStructureParents___redArg___lam__0___closed__3_once, _init_l_Lean_setStructureParents___redArg___lam__0___closed__3);
if (v_isShared_1263_ == 0)
{
lean_ctor_set_tag(v___x_1262_, 7);
lean_ctor_set(v___x_1262_, 1, v___x_1277_);
lean_ctor_set(v___x_1262_, 0, v___x_1276_);
v___x_1279_ = v___x_1262_;
goto v_reusejp_1278_;
}
else
{
lean_object* v_reuseFailAlloc_1281_; 
v_reuseFailAlloc_1281_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1281_, 0, v___x_1276_);
lean_ctor_set(v_reuseFailAlloc_1281_, 1, v___x_1277_);
v___x_1279_ = v_reuseFailAlloc_1281_;
goto v_reusejp_1278_;
}
v_reusejp_1278_:
{
lean_object* v___x_1280_; 
v___x_1280_ = l_Lean_throwError___redArg(v_inst_1248_, v_inst_1249_, v___x_1279_);
return v___x_1280_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setStructureParents___redArg___lam__0___boxed(lean_object* v___x_1287_, lean_object* v___x_1288_, lean_object* v___x_1289_, lean_object* v_structName_1290_, lean_object* v_parentInfo_1291_, lean_object* v_modifyEnv_1292_, lean_object* v_inst_1293_, lean_object* v_inst_1294_, lean_object* v_____do__lift_1295_){
_start:
{
lean_object* v_res_1296_; 
v_res_1296_ = l_Lean_setStructureParents___redArg___lam__0(v___x_1287_, v___x_1288_, v___x_1289_, v_structName_1290_, v_parentInfo_1291_, v_modifyEnv_1292_, v_inst_1293_, v_inst_1294_, v_____do__lift_1295_);
lean_dec_ref(v_____do__lift_1295_);
return v_res_1296_;
}
}
LEAN_EXPORT lean_object* l_Lean_setStructureParents___redArg(lean_object* v_inst_1299_, lean_object* v_inst_1300_, lean_object* v_inst_1301_, lean_object* v_structName_1302_, lean_object* v_parentInfo_1303_){
_start:
{
lean_object* v_toBind_1304_; lean_object* v_getEnv_1305_; lean_object* v_modifyEnv_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___f_1310_; lean_object* v___x_1311_; 
v_toBind_1304_ = lean_ctor_get(v_inst_1299_, 1);
lean_inc(v_toBind_1304_);
v_getEnv_1305_ = lean_ctor_get(v_inst_1300_, 0);
lean_inc(v_getEnv_1305_);
v_modifyEnv_1306_ = lean_ctor_get(v_inst_1300_, 1);
lean_inc(v_modifyEnv_1306_);
lean_dec_ref(v_inst_1300_);
v___x_1307_ = ((lean_object*)(l_Lean_setStructureParents___redArg___closed__0));
v___x_1308_ = ((lean_object*)(l_Lean_setStructureParents___redArg___closed__1));
v___x_1309_ = lean_obj_once(&l_Lean_registerStructure___closed__0, &l_Lean_registerStructure___closed__0_once, _init_l_Lean_registerStructure___closed__0);
v___f_1310_ = lean_alloc_closure((void*)(l_Lean_setStructureParents___redArg___lam__0___boxed), 9, 8);
lean_closure_set(v___f_1310_, 0, v___x_1309_);
lean_closure_set(v___f_1310_, 1, v___x_1307_);
lean_closure_set(v___f_1310_, 2, v___x_1308_);
lean_closure_set(v___f_1310_, 3, v_structName_1302_);
lean_closure_set(v___f_1310_, 4, v_parentInfo_1303_);
lean_closure_set(v___f_1310_, 5, v_modifyEnv_1306_);
lean_closure_set(v___f_1310_, 6, v_inst_1299_);
lean_closure_set(v___f_1310_, 7, v_inst_1301_);
v___x_1311_ = lean_apply_4(v_toBind_1304_, lean_box(0), lean_box(0), v_getEnv_1305_, v___f_1310_);
return v___x_1311_;
}
}
LEAN_EXPORT lean_object* l_Lean_setStructureParents(lean_object* v_m_1312_, lean_object* v_inst_1313_, lean_object* v_inst_1314_, lean_object* v_inst_1315_, lean_object* v_structName_1316_, lean_object* v_parentInfo_1317_){
_start:
{
lean_object* v___x_1318_; 
v___x_1318_ = l_Lean_setStructureParents___redArg(v_inst_1313_, v_inst_1314_, v_inst_1315_, v_structName_1316_, v_parentInfo_1317_);
return v___x_1318_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_getStructureInfo_x3f_spec__1___redArg(lean_object* v_as_1319_, lean_object* v_k_1320_, lean_object* v_x_1321_, lean_object* v_x_1322_){
_start:
{
lean_object* v___x_1323_; lean_object* v___x_1324_; lean_object* v_m_1325_; lean_object* v_a_1326_; uint8_t v___x_1327_; 
v___x_1323_ = lean_nat_add(v_x_1321_, v_x_1322_);
v___x_1324_ = lean_unsigned_to_nat(1u);
v_m_1325_ = lean_nat_shiftr(v___x_1323_, v___x_1324_);
lean_dec(v___x_1323_);
v_a_1326_ = lean_array_fget_borrowed(v_as_1319_, v_m_1325_);
v___x_1327_ = l_Lean_StructureInfo_lt(v_a_1326_, v_k_1320_);
if (v___x_1327_ == 0)
{
uint8_t v___x_1328_; 
lean_dec(v_x_1322_);
v___x_1328_ = l_Lean_StructureInfo_lt(v_k_1320_, v_a_1326_);
if (v___x_1328_ == 0)
{
lean_object* v___x_1329_; 
lean_dec(v_m_1325_);
lean_dec(v_x_1321_);
lean_inc(v_a_1326_);
v___x_1329_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1329_, 0, v_a_1326_);
return v___x_1329_;
}
else
{
lean_object* v___x_1330_; uint8_t v___x_1331_; 
v___x_1330_ = lean_unsigned_to_nat(0u);
v___x_1331_ = lean_nat_dec_eq(v_m_1325_, v___x_1330_);
if (v___x_1331_ == 0)
{
lean_object* v___x_1332_; uint8_t v___x_1333_; 
v___x_1332_ = lean_nat_sub(v_m_1325_, v___x_1324_);
lean_dec(v_m_1325_);
v___x_1333_ = lean_nat_dec_lt(v___x_1332_, v_x_1321_);
if (v___x_1333_ == 0)
{
v_x_1322_ = v___x_1332_;
goto _start;
}
else
{
lean_object* v___x_1335_; 
lean_dec(v___x_1332_);
lean_dec(v_x_1321_);
v___x_1335_ = lean_box(0);
return v___x_1335_;
}
}
else
{
lean_object* v___x_1336_; 
lean_dec(v_m_1325_);
lean_dec(v_x_1321_);
v___x_1336_ = lean_box(0);
return v___x_1336_;
}
}
}
else
{
lean_object* v___x_1337_; uint8_t v___x_1338_; 
lean_dec(v_x_1321_);
v___x_1337_ = lean_nat_add(v_m_1325_, v___x_1324_);
lean_dec(v_m_1325_);
v___x_1338_ = lean_nat_dec_le(v___x_1337_, v_x_1322_);
if (v___x_1338_ == 0)
{
lean_object* v___x_1339_; 
lean_dec(v___x_1337_);
lean_dec(v_x_1322_);
v___x_1339_ = lean_box(0);
return v___x_1339_;
}
else
{
v_x_1321_ = v___x_1337_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_getStructureInfo_x3f_spec__1___redArg___boxed(lean_object* v_as_1341_, lean_object* v_k_1342_, lean_object* v_x_1343_, lean_object* v_x_1344_){
_start:
{
lean_object* v_res_1345_; 
v_res_1345_ = l_Array_binSearchAux___at___00Lean_getStructureInfo_x3f_spec__1___redArg(v_as_1341_, v_k_1342_, v_x_1343_, v_x_1344_);
lean_dec_ref(v_k_1342_);
lean_dec_ref(v_as_1341_);
return v_res_1345_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_1346_, lean_object* v_vals_1347_, lean_object* v_i_1348_, lean_object* v_k_1349_){
_start:
{
lean_object* v___x_1350_; uint8_t v___x_1351_; 
v___x_1350_ = lean_array_get_size(v_keys_1346_);
v___x_1351_ = lean_nat_dec_lt(v_i_1348_, v___x_1350_);
if (v___x_1351_ == 0)
{
lean_object* v___x_1352_; 
lean_dec(v_i_1348_);
v___x_1352_ = lean_box(0);
return v___x_1352_;
}
else
{
lean_object* v_k_x27_1353_; uint8_t v___x_1354_; 
v_k_x27_1353_ = lean_array_fget_borrowed(v_keys_1346_, v_i_1348_);
v___x_1354_ = lean_name_eq(v_k_1349_, v_k_x27_1353_);
if (v___x_1354_ == 0)
{
lean_object* v___x_1355_; lean_object* v___x_1356_; 
v___x_1355_ = lean_unsigned_to_nat(1u);
v___x_1356_ = lean_nat_add(v_i_1348_, v___x_1355_);
lean_dec(v_i_1348_);
v_i_1348_ = v___x_1356_;
goto _start;
}
else
{
lean_object* v___x_1358_; lean_object* v___x_1359_; 
v___x_1358_ = lean_array_fget_borrowed(v_vals_1347_, v_i_1348_);
lean_dec(v_i_1348_);
lean_inc(v___x_1358_);
v___x_1359_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1359_, 0, v___x_1358_);
return v___x_1359_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_1360_, lean_object* v_vals_1361_, lean_object* v_i_1362_, lean_object* v_k_1363_){
_start:
{
lean_object* v_res_1364_; 
v_res_1364_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0_spec__1___redArg(v_keys_1360_, v_vals_1361_, v_i_1362_, v_k_1363_);
lean_dec(v_k_1363_);
lean_dec_ref(v_vals_1361_);
lean_dec_ref(v_keys_1360_);
return v_res_1364_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0___redArg(lean_object* v_x_1365_, size_t v_x_1366_, lean_object* v_x_1367_){
_start:
{
if (lean_obj_tag(v_x_1365_) == 0)
{
lean_object* v_es_1368_; lean_object* v___x_1369_; size_t v___x_1370_; size_t v___x_1371_; lean_object* v_j_1372_; lean_object* v___x_1373_; 
v_es_1368_ = lean_ctor_get(v_x_1365_, 0);
v___x_1369_ = lean_box(2);
v___x_1370_ = ((size_t)31ULL);
v___x_1371_ = lean_usize_land(v_x_1366_, v___x_1370_);
v_j_1372_ = lean_usize_to_nat(v___x_1371_);
v___x_1373_ = lean_array_get_borrowed(v___x_1369_, v_es_1368_, v_j_1372_);
lean_dec(v_j_1372_);
switch(lean_obj_tag(v___x_1373_))
{
case 0:
{
lean_object* v_key_1374_; lean_object* v_val_1375_; uint8_t v___x_1376_; 
v_key_1374_ = lean_ctor_get(v___x_1373_, 0);
v_val_1375_ = lean_ctor_get(v___x_1373_, 1);
v___x_1376_ = lean_name_eq(v_x_1367_, v_key_1374_);
if (v___x_1376_ == 0)
{
lean_object* v___x_1377_; 
v___x_1377_ = lean_box(0);
return v___x_1377_;
}
else
{
lean_object* v___x_1378_; 
lean_inc(v_val_1375_);
v___x_1378_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1378_, 0, v_val_1375_);
return v___x_1378_;
}
}
case 1:
{
lean_object* v_node_1379_; size_t v___x_1380_; size_t v___x_1381_; 
v_node_1379_ = lean_ctor_get(v___x_1373_, 0);
v___x_1380_ = ((size_t)5ULL);
v___x_1381_ = lean_usize_shift_right(v_x_1366_, v___x_1380_);
v_x_1365_ = v_node_1379_;
v_x_1366_ = v___x_1381_;
goto _start;
}
default: 
{
lean_object* v___x_1383_; 
v___x_1383_ = lean_box(0);
return v___x_1383_;
}
}
}
else
{
lean_object* v_ks_1384_; lean_object* v_vs_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; 
v_ks_1384_ = lean_ctor_get(v_x_1365_, 0);
v_vs_1385_ = lean_ctor_get(v_x_1365_, 1);
v___x_1386_ = lean_unsigned_to_nat(0u);
v___x_1387_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0_spec__1___redArg(v_ks_1384_, v_vs_1385_, v___x_1386_, v_x_1367_);
return v___x_1387_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_1388_, lean_object* v_x_1389_, lean_object* v_x_1390_){
_start:
{
size_t v_x_404__boxed_1391_; lean_object* v_res_1392_; 
v_x_404__boxed_1391_ = lean_unbox_usize(v_x_1389_);
lean_dec(v_x_1389_);
v_res_1392_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0___redArg(v_x_1388_, v_x_404__boxed_1391_, v_x_1390_);
lean_dec(v_x_1390_);
lean_dec_ref(v_x_1388_);
return v_res_1392_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0___redArg(lean_object* v_x_1393_, lean_object* v_x_1394_){
_start:
{
uint64_t v___y_1396_; 
if (lean_obj_tag(v_x_1394_) == 0)
{
uint64_t v___x_1399_; 
v___x_1399_ = 1723ULL;
v___y_1396_ = v___x_1399_;
goto v___jp_1395_;
}
else
{
uint64_t v_hash_1400_; 
v_hash_1400_ = lean_ctor_get_uint64(v_x_1394_, sizeof(void*)*2);
v___y_1396_ = v_hash_1400_;
goto v___jp_1395_;
}
v___jp_1395_:
{
size_t v___x_1397_; lean_object* v___x_1398_; 
v___x_1397_ = lean_uint64_to_usize(v___y_1396_);
v___x_1398_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0___redArg(v_x_1393_, v___x_1397_, v_x_1394_);
return v___x_1398_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0___redArg___boxed(lean_object* v_x_1401_, lean_object* v_x_1402_){
_start:
{
lean_object* v_res_1403_; 
v_res_1403_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0___redArg(v_x_1401_, v_x_1402_);
lean_dec(v_x_1402_);
lean_dec_ref(v_x_1401_);
return v_res_1403_;
}
}
LEAN_EXPORT lean_object* l_Lean_getStructureInfo_x3f(lean_object* v_env_1404_, lean_object* v_structName_1405_){
_start:
{
lean_object* v___x_1406_; lean_object* v___x_1407_; 
v___x_1406_ = lean_obj_once(&l_Lean_registerStructure___closed__0, &l_Lean_registerStructure___closed__0_once, _init_l_Lean_registerStructure___closed__0);
v___x_1407_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1404_, v_structName_1405_);
if (lean_obj_tag(v___x_1407_) == 0)
{
lean_object* v___x_1408_; lean_object* v_toEnvExtension_1409_; lean_object* v_asyncMode_1410_; lean_object* v___x_1411_; uint8_t v___x_1412_; lean_object* v___x_1413_; lean_object* v___x_1414_; lean_object* v_state_1415_; lean_object* v_snd_1416_; lean_object* v___x_1417_; 
v___x_1408_ = l___private_Lean_Structure_0__Lean_structureExt;
v_toEnvExtension_1409_ = lean_ctor_get(v___x_1408_, 0);
v_asyncMode_1410_ = lean_ctor_get(v_toEnvExtension_1409_, 2);
v___x_1411_ = lean_box(0);
v___x_1412_ = 0;
v___x_1413_ = lean_obj_once(&l_Lean_registerStructure___closed__1, &l_Lean_registerStructure___closed__1_once, _init_l_Lean_registerStructure___closed__1);
v___x_1414_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1413_, v_toEnvExtension_1409_, v_env_1404_, v_asyncMode_1410_, v___x_1411_, v___x_1412_);
v_state_1415_ = lean_ctor_get(v___x_1414_, 1);
lean_inc(v_state_1415_);
lean_dec(v___x_1414_);
v_snd_1416_ = lean_ctor_get(v_state_1415_, 1);
lean_inc(v_snd_1416_);
lean_dec(v_state_1415_);
v___x_1417_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0___redArg(v_snd_1416_, v_structName_1405_);
lean_dec(v_structName_1405_);
lean_dec(v_snd_1416_);
return v___x_1417_;
}
else
{
lean_object* v_val_1418_; lean_object* v___x_1419_; uint8_t v___x_1420_; lean_object* v___x_1421_; lean_object* v___x_1422_; lean_object* v___x_1423_; uint8_t v___x_1424_; 
v_val_1418_ = lean_ctor_get(v___x_1407_, 0);
lean_inc(v_val_1418_);
lean_dec_ref_known(v___x_1407_, 1);
v___x_1419_ = l___private_Lean_Structure_0__Lean_structureExt;
v___x_1420_ = 0;
v___x_1421_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_1406_, v___x_1419_, v_env_1404_, v_val_1418_, v___x_1420_);
lean_dec(v_val_1418_);
v___x_1422_ = lean_unsigned_to_nat(0u);
v___x_1423_ = lean_array_get_size(v___x_1421_);
v___x_1424_ = lean_nat_dec_lt(v___x_1422_, v___x_1423_);
if (v___x_1424_ == 0)
{
lean_object* v___x_1425_; 
lean_dec_ref(v___x_1421_);
lean_dec(v_structName_1405_);
v___x_1425_ = lean_box(0);
return v___x_1425_;
}
else
{
lean_object* v___x_1426_; lean_object* v___x_1427_; uint8_t v___x_1428_; 
v___x_1426_ = lean_unsigned_to_nat(1u);
v___x_1427_ = lean_nat_sub(v___x_1423_, v___x_1426_);
v___x_1428_ = lean_nat_dec_le(v___x_1422_, v___x_1427_);
if (v___x_1428_ == 0)
{
lean_object* v___x_1429_; 
lean_dec(v___x_1427_);
lean_dec_ref(v___x_1421_);
lean_dec(v_structName_1405_);
v___x_1429_ = lean_box(0);
return v___x_1429_;
}
else
{
lean_object* v___x_1430_; lean_object* v___x_1431_; lean_object* v___x_1432_; 
v___x_1430_ = ((lean_object*)(l_Lean_instInhabitedStructureInfo_default___closed__0));
v___x_1431_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1431_, 0, v_structName_1405_);
lean_ctor_set(v___x_1431_, 1, v___x_1430_);
lean_ctor_set(v___x_1431_, 2, v___x_1430_);
lean_ctor_set(v___x_1431_, 3, v___x_1430_);
v___x_1432_ = l_Array_binSearchAux___at___00Lean_getStructureInfo_x3f_spec__1___redArg(v___x_1421_, v___x_1431_, v___x_1422_, v___x_1427_);
lean_dec_ref_known(v___x_1431_, 4);
lean_dec_ref(v___x_1421_);
return v___x_1432_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_getStructureInfo_x3f___boxed(lean_object* v_env_1433_, lean_object* v_structName_1434_){
_start:
{
lean_object* v_res_1435_; 
v_res_1435_ = l_Lean_getStructureInfo_x3f(v_env_1433_, v_structName_1434_);
lean_dec_ref(v_env_1433_);
return v_res_1435_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0(lean_object* v_00_u03b2_1436_, lean_object* v_x_1437_, lean_object* v_x_1438_){
_start:
{
lean_object* v___x_1439_; 
v___x_1439_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0___redArg(v_x_1437_, v_x_1438_);
return v___x_1439_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0___boxed(lean_object* v_00_u03b2_1440_, lean_object* v_x_1441_, lean_object* v_x_1442_){
_start:
{
lean_object* v_res_1443_; 
v_res_1443_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0(v_00_u03b2_1440_, v_x_1441_, v_x_1442_);
lean_dec(v_x_1442_);
lean_dec_ref(v_x_1441_);
return v_res_1443_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_getStructureInfo_x3f_spec__1(lean_object* v_as_1444_, lean_object* v_k_1445_, lean_object* v_x_1446_, lean_object* v_x_1447_, lean_object* v_x_1448_){
_start:
{
lean_object* v___x_1449_; 
v___x_1449_ = l_Array_binSearchAux___at___00Lean_getStructureInfo_x3f_spec__1___redArg(v_as_1444_, v_k_1445_, v_x_1446_, v_x_1447_);
return v___x_1449_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_getStructureInfo_x3f_spec__1___boxed(lean_object* v_as_1450_, lean_object* v_k_1451_, lean_object* v_x_1452_, lean_object* v_x_1453_, lean_object* v_x_1454_){
_start:
{
lean_object* v_res_1455_; 
v_res_1455_ = l_Array_binSearchAux___at___00Lean_getStructureInfo_x3f_spec__1(v_as_1450_, v_k_1451_, v_x_1452_, v_x_1453_, v_x_1454_);
lean_dec_ref(v_k_1451_);
lean_dec_ref(v_as_1450_);
return v_res_1455_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0(lean_object* v_00_u03b2_1456_, lean_object* v_x_1457_, size_t v_x_1458_, lean_object* v_x_1459_){
_start:
{
lean_object* v___x_1460_; 
v___x_1460_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0___redArg(v_x_1457_, v_x_1458_, v_x_1459_);
return v___x_1460_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1461_, lean_object* v_x_1462_, lean_object* v_x_1463_, lean_object* v_x_1464_){
_start:
{
size_t v_x_541__boxed_1465_; lean_object* v_res_1466_; 
v_x_541__boxed_1465_ = lean_unbox_usize(v_x_1463_);
lean_dec(v_x_1463_);
v_res_1466_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0(v_00_u03b2_1461_, v_x_1462_, v_x_541__boxed_1465_, v_x_1464_);
lean_dec(v_x_1464_);
lean_dec_ref(v_x_1462_);
return v_res_1466_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1467_, lean_object* v_keys_1468_, lean_object* v_vals_1469_, lean_object* v_heq_1470_, lean_object* v_i_1471_, lean_object* v_k_1472_){
_start:
{
lean_object* v___x_1473_; 
v___x_1473_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0_spec__1___redArg(v_keys_1468_, v_vals_1469_, v_i_1471_, v_k_1472_);
return v___x_1473_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1474_, lean_object* v_keys_1475_, lean_object* v_vals_1476_, lean_object* v_heq_1477_, lean_object* v_i_1478_, lean_object* v_k_1479_){
_start:
{
lean_object* v_res_1480_; 
v_res_1480_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0_spec__1(v_00_u03b2_1474_, v_keys_1475_, v_vals_1476_, v_heq_1477_, v_i_1478_, v_k_1479_);
lean_dec(v_k_1479_);
lean_dec_ref(v_vals_1476_);
lean_dec_ref(v_keys_1475_);
return v_res_1480_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_getStructureInfo_spec__0(lean_object* v_msg_1481_){
_start:
{
lean_object* v___x_1482_; lean_object* v___x_1483_; 
v___x_1482_ = ((lean_object*)(l_Lean_instInhabitedStructureInfo_default));
v___x_1483_ = lean_panic_fn_borrowed(v___x_1482_, v_msg_1481_);
return v___x_1483_;
}
}
static lean_object* _init_l_Lean_getStructureInfo___closed__2(void){
_start:
{
lean_object* v___x_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; lean_object* v___x_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; 
v___x_1486_ = ((lean_object*)(l_Lean_getStructureInfo___closed__1));
v___x_1487_ = lean_unsigned_to_nat(4u);
v___x_1488_ = lean_unsigned_to_nat(147u);
v___x_1489_ = ((lean_object*)(l_Lean_getStructureInfo___closed__0));
v___x_1490_ = ((lean_object*)(l_Lean_registerStructure___closed__3));
v___x_1491_ = l_mkPanicMessageWithDecl(v___x_1490_, v___x_1489_, v___x_1488_, v___x_1487_, v___x_1486_);
return v___x_1491_;
}
}
LEAN_EXPORT lean_object* l_Lean_getStructureInfo(lean_object* v_env_1492_, lean_object* v_structName_1493_){
_start:
{
lean_object* v___x_1494_; 
v___x_1494_ = l_Lean_getStructureInfo_x3f(v_env_1492_, v_structName_1493_);
if (lean_obj_tag(v___x_1494_) == 1)
{
lean_object* v_val_1495_; 
v_val_1495_ = lean_ctor_get(v___x_1494_, 0);
lean_inc(v_val_1495_);
lean_dec_ref_known(v___x_1494_, 1);
return v_val_1495_;
}
else
{
lean_object* v___x_1496_; lean_object* v___x_1497_; 
lean_dec(v___x_1494_);
v___x_1496_ = lean_obj_once(&l_Lean_getStructureInfo___closed__2, &l_Lean_getStructureInfo___closed__2_once, _init_l_Lean_getStructureInfo___closed__2);
v___x_1497_ = l_panic___at___00Lean_getStructureInfo_spec__0(v___x_1496_);
return v___x_1497_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getStructureInfo___boxed(lean_object* v_env_1498_, lean_object* v_structName_1499_){
_start:
{
lean_object* v_res_1500_; 
v_res_1500_ = l_Lean_getStructureInfo(v_env_1498_, v_structName_1499_);
lean_dec_ref(v_env_1498_);
return v_res_1500_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_getStructureCtor_spec__0(lean_object* v_msg_1501_){
_start:
{
lean_object* v___x_1502_; lean_object* v___x_1503_; 
v___x_1502_ = l_Lean_instInhabitedConstructorVal_default;
v___x_1503_ = lean_panic_fn_borrowed(v___x_1502_, v_msg_1501_);
return v___x_1503_;
}
}
static lean_object* _init_l_Lean_getStructureCtor___closed__1(void){
_start:
{
lean_object* v___x_1505_; lean_object* v___x_1506_; lean_object* v___x_1507_; lean_object* v___x_1508_; lean_object* v___x_1509_; lean_object* v___x_1510_; 
v___x_1505_ = ((lean_object*)(l_Lean_getStructureInfo___closed__1));
v___x_1506_ = lean_unsigned_to_nat(9u);
v___x_1507_ = lean_unsigned_to_nat(162u);
v___x_1508_ = ((lean_object*)(l_Lean_getStructureCtor___closed__0));
v___x_1509_ = ((lean_object*)(l_Lean_registerStructure___closed__3));
v___x_1510_ = l_mkPanicMessageWithDecl(v___x_1509_, v___x_1508_, v___x_1507_, v___x_1506_, v___x_1505_);
return v___x_1510_;
}
}
static lean_object* _init_l_Lean_getStructureCtor___closed__3(void){
_start:
{
lean_object* v___x_1512_; lean_object* v___x_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; lean_object* v___x_1517_; 
v___x_1512_ = ((lean_object*)(l_Lean_getStructureCtor___closed__2));
v___x_1513_ = lean_unsigned_to_nat(11u);
v___x_1514_ = lean_unsigned_to_nat(161u);
v___x_1515_ = ((lean_object*)(l_Lean_getStructureCtor___closed__0));
v___x_1516_ = ((lean_object*)(l_Lean_registerStructure___closed__3));
v___x_1517_ = l_mkPanicMessageWithDecl(v___x_1516_, v___x_1515_, v___x_1514_, v___x_1513_, v___x_1512_);
return v___x_1517_;
}
}
LEAN_EXPORT lean_object* l_Lean_getStructureCtor(lean_object* v_env_1518_, lean_object* v_constName_1519_){
_start:
{
uint8_t v___x_1526_; lean_object* v___x_1527_; 
v___x_1526_ = 0;
v___x_1527_ = l_Lean_Environment_find_x3f(v_env_1518_, v_constName_1519_, v___x_1526_);
if (lean_obj_tag(v___x_1527_) == 1)
{
lean_object* v_val_1528_; 
v_val_1528_ = lean_ctor_get(v___x_1527_, 0);
lean_inc(v_val_1528_);
lean_dec_ref_known(v___x_1527_, 1);
if (lean_obj_tag(v_val_1528_) == 5)
{
lean_object* v_val_1529_; lean_object* v_ctors_1530_; 
v_val_1529_ = lean_ctor_get(v_val_1528_, 0);
lean_inc_ref(v_val_1529_);
lean_dec_ref_known(v_val_1528_, 1);
v_ctors_1530_ = lean_ctor_get(v_val_1529_, 4);
lean_inc(v_ctors_1530_);
lean_dec_ref(v_val_1529_);
if (lean_obj_tag(v_ctors_1530_) == 1)
{
lean_object* v_tail_1531_; 
v_tail_1531_ = lean_ctor_get(v_ctors_1530_, 1);
if (lean_obj_tag(v_tail_1531_) == 0)
{
lean_object* v_head_1532_; lean_object* v___x_1533_; 
v_head_1532_ = lean_ctor_get(v_ctors_1530_, 0);
lean_inc(v_head_1532_);
lean_dec_ref_known(v_ctors_1530_, 2);
v___x_1533_ = l_Lean_Environment_find_x3f(v_env_1518_, v_head_1532_, v___x_1526_);
lean_dec(v_head_1532_);
if (lean_obj_tag(v___x_1533_) == 1)
{
lean_object* v_val_1534_; 
v_val_1534_ = lean_ctor_get(v___x_1533_, 0);
lean_inc(v_val_1534_);
lean_dec_ref_known(v___x_1533_, 1);
if (lean_obj_tag(v_val_1534_) == 6)
{
lean_object* v_val_1535_; 
v_val_1535_ = lean_ctor_get(v_val_1534_, 0);
lean_inc_ref(v_val_1535_);
lean_dec_ref_known(v_val_1534_, 1);
return v_val_1535_;
}
else
{
lean_dec(v_val_1534_);
goto v___jp_1523_;
}
}
else
{
lean_dec(v___x_1533_);
goto v___jp_1523_;
}
}
else
{
lean_dec_ref_known(v_ctors_1530_, 2);
goto v___jp_1520_;
}
}
else
{
lean_dec(v_ctors_1530_);
goto v___jp_1520_;
}
}
else
{
lean_dec(v_val_1528_);
goto v___jp_1520_;
}
}
else
{
lean_dec(v___x_1527_);
goto v___jp_1520_;
}
v___jp_1520_:
{
lean_object* v___x_1521_; lean_object* v___x_1522_; 
v___x_1521_ = lean_obj_once(&l_Lean_getStructureCtor___closed__1, &l_Lean_getStructureCtor___closed__1_once, _init_l_Lean_getStructureCtor___closed__1);
v___x_1522_ = l_panic___at___00Lean_getStructureCtor_spec__0(v___x_1521_);
return v___x_1522_;
}
v___jp_1523_:
{
lean_object* v___x_1524_; lean_object* v___x_1525_; 
v___x_1524_ = lean_obj_once(&l_Lean_getStructureCtor___closed__3, &l_Lean_getStructureCtor___closed__3_once, _init_l_Lean_getStructureCtor___closed__3);
v___x_1525_ = l_panic___at___00Lean_getStructureCtor_spec__0(v___x_1524_);
return v___x_1525_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getStructureCtor___boxed(lean_object* v_env_1536_, lean_object* v_constName_1537_){
_start:
{
lean_object* v_res_1538_; 
v_res_1538_ = l_Lean_getStructureCtor(v_env_1536_, v_constName_1537_);
lean_dec(v_constName_1537_);
lean_dec_ref(v_env_1536_);
return v_res_1538_;
}
}
LEAN_EXPORT lean_object* l_Lean_getStructureFields(lean_object* v_env_1539_, lean_object* v_structName_1540_){
_start:
{
lean_object* v___x_1541_; lean_object* v_fieldNames_1542_; 
v___x_1541_ = l_Lean_getStructureInfo(v_env_1539_, v_structName_1540_);
v_fieldNames_1542_ = lean_ctor_get(v___x_1541_, 1);
lean_inc_ref(v_fieldNames_1542_);
lean_dec_ref(v___x_1541_);
return v_fieldNames_1542_;
}
}
LEAN_EXPORT lean_object* l_Lean_getStructureFields___boxed(lean_object* v_env_1543_, lean_object* v_structName_1544_){
_start:
{
lean_object* v_res_1545_; 
v_res_1545_ = l_Lean_getStructureFields(v_env_1543_, v_structName_1544_);
lean_dec_ref(v_env_1543_);
return v_res_1545_;
}
}
LEAN_EXPORT lean_object* l_Lean_getFieldInfo_x3f(lean_object* v_env_1546_, lean_object* v_structName_1547_, lean_object* v_fieldName_1548_){
_start:
{
lean_object* v___x_1549_; 
v___x_1549_ = l_Lean_getStructureInfo_x3f(v_env_1546_, v_structName_1547_);
if (lean_obj_tag(v___x_1549_) == 1)
{
lean_object* v_val_1550_; lean_object* v_fieldInfo_1551_; lean_object* v___x_1552_; lean_object* v___x_1553_; uint8_t v___x_1554_; 
v_val_1550_ = lean_ctor_get(v___x_1549_, 0);
lean_inc(v_val_1550_);
lean_dec_ref_known(v___x_1549_, 1);
v_fieldInfo_1551_ = lean_ctor_get(v_val_1550_, 2);
lean_inc_ref(v_fieldInfo_1551_);
lean_dec(v_val_1550_);
v___x_1552_ = lean_unsigned_to_nat(0u);
v___x_1553_ = lean_array_get_size(v_fieldInfo_1551_);
v___x_1554_ = lean_nat_dec_lt(v___x_1552_, v___x_1553_);
if (v___x_1554_ == 0)
{
lean_object* v___x_1555_; 
lean_dec_ref(v_fieldInfo_1551_);
lean_dec(v_fieldName_1548_);
v___x_1555_ = lean_box(0);
return v___x_1555_;
}
else
{
lean_object* v___x_1556_; lean_object* v___x_1557_; uint8_t v___x_1558_; 
v___x_1556_ = lean_unsigned_to_nat(1u);
v___x_1557_ = lean_nat_sub(v___x_1553_, v___x_1556_);
v___x_1558_ = lean_nat_dec_le(v___x_1552_, v___x_1557_);
if (v___x_1558_ == 0)
{
lean_object* v___x_1559_; 
lean_dec(v___x_1557_);
lean_dec_ref(v_fieldInfo_1551_);
lean_dec(v_fieldName_1548_);
v___x_1559_ = lean_box(0);
return v___x_1559_;
}
else
{
lean_object* v___x_1560_; lean_object* v___x_1561_; uint8_t v___x_1562_; lean_object* v___x_1563_; lean_object* v___x_1564_; 
v___x_1560_ = lean_box(0);
v___x_1561_ = lean_box(0);
v___x_1562_ = 0;
v___x_1563_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_1563_, 0, v_fieldName_1548_);
lean_ctor_set(v___x_1563_, 1, v___x_1560_);
lean_ctor_set(v___x_1563_, 2, v___x_1561_);
lean_ctor_set(v___x_1563_, 3, v___x_1561_);
lean_ctor_set_uint8(v___x_1563_, sizeof(void*)*4, v___x_1562_);
v___x_1564_ = l_Array_binSearchAux___at___00Lean_StructureInfo_getProjFn_x3f_spec__0___redArg(v_fieldInfo_1551_, v___x_1563_, v___x_1552_, v___x_1557_);
lean_dec_ref_known(v___x_1563_, 4);
lean_dec_ref(v_fieldInfo_1551_);
return v___x_1564_;
}
}
}
else
{
lean_object* v___x_1565_; 
lean_dec(v___x_1549_);
lean_dec(v_fieldName_1548_);
v___x_1565_ = lean_box(0);
return v___x_1565_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getFieldInfo_x3f___boxed(lean_object* v_env_1566_, lean_object* v_structName_1567_, lean_object* v_fieldName_1568_){
_start:
{
lean_object* v_res_1569_; 
v_res_1569_ = l_Lean_getFieldInfo_x3f(v_env_1566_, v_structName_1567_, v_fieldName_1568_);
lean_dec_ref(v_env_1566_);
return v_res_1569_;
}
}
LEAN_EXPORT lean_object* l_Lean_isSubobjectField_x3f(lean_object* v_env_1570_, lean_object* v_structName_1571_, lean_object* v_fieldName_1572_){
_start:
{
lean_object* v___x_1573_; 
v___x_1573_ = l_Lean_getFieldInfo_x3f(v_env_1570_, v_structName_1571_, v_fieldName_1572_);
if (lean_obj_tag(v___x_1573_) == 1)
{
lean_object* v_val_1574_; lean_object* v_subobject_x3f_1575_; 
v_val_1574_ = lean_ctor_get(v___x_1573_, 0);
lean_inc(v_val_1574_);
lean_dec_ref_known(v___x_1573_, 1);
v_subobject_x3f_1575_ = lean_ctor_get(v_val_1574_, 2);
lean_inc(v_subobject_x3f_1575_);
lean_dec(v_val_1574_);
return v_subobject_x3f_1575_;
}
else
{
lean_object* v___x_1576_; 
lean_dec(v___x_1573_);
v___x_1576_ = lean_box(0);
return v___x_1576_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isSubobjectField_x3f___boxed(lean_object* v_env_1577_, lean_object* v_structName_1578_, lean_object* v_fieldName_1579_){
_start:
{
lean_object* v_res_1580_; 
v_res_1580_ = l_Lean_isSubobjectField_x3f(v_env_1577_, v_structName_1578_, v_fieldName_1579_);
lean_dec_ref(v_env_1577_);
return v_res_1580_;
}
}
LEAN_EXPORT lean_object* l_Lean_getStructureParentInfo(lean_object* v_env_1581_, lean_object* v_structName_1582_){
_start:
{
lean_object* v___x_1583_; lean_object* v_parentInfo_1584_; 
v___x_1583_ = l_Lean_getStructureInfo(v_env_1581_, v_structName_1582_);
v_parentInfo_1584_ = lean_ctor_get(v___x_1583_, 3);
lean_inc_ref(v_parentInfo_1584_);
lean_dec_ref(v___x_1583_);
return v_parentInfo_1584_;
}
}
LEAN_EXPORT lean_object* l_Lean_getStructureParentInfo___boxed(lean_object* v_env_1585_, lean_object* v_structName_1586_){
_start:
{
lean_object* v_res_1587_; 
v_res_1587_ = l_Lean_getStructureParentInfo(v_env_1585_, v_structName_1586_);
lean_dec_ref(v_env_1585_);
return v_res_1587_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_getStructureSubobjects_spec__0_spec__0(lean_object* v_env_1588_, lean_object* v_structName_1589_, lean_object* v_as_1590_, size_t v_i_1591_, size_t v_stop_1592_, lean_object* v_b_1593_){
_start:
{
lean_object* v___y_1595_; uint8_t v___x_1599_; 
v___x_1599_ = lean_usize_dec_eq(v_i_1591_, v_stop_1592_);
if (v___x_1599_ == 0)
{
lean_object* v___x_1600_; lean_object* v___x_1601_; 
v___x_1600_ = lean_array_uget_borrowed(v_as_1590_, v_i_1591_);
lean_inc(v___x_1600_);
lean_inc(v_structName_1589_);
v___x_1601_ = l_Lean_isSubobjectField_x3f(v_env_1588_, v_structName_1589_, v___x_1600_);
if (lean_obj_tag(v___x_1601_) == 0)
{
v___y_1595_ = v_b_1593_;
goto v___jp_1594_;
}
else
{
lean_object* v_val_1602_; lean_object* v___x_1603_; 
v_val_1602_ = lean_ctor_get(v___x_1601_, 0);
lean_inc(v_val_1602_);
lean_dec_ref_known(v___x_1601_, 1);
v___x_1603_ = lean_array_push(v_b_1593_, v_val_1602_);
v___y_1595_ = v___x_1603_;
goto v___jp_1594_;
}
}
else
{
lean_dec(v_structName_1589_);
return v_b_1593_;
}
v___jp_1594_:
{
size_t v___x_1596_; size_t v___x_1597_; 
v___x_1596_ = ((size_t)1ULL);
v___x_1597_ = lean_usize_add(v_i_1591_, v___x_1596_);
v_i_1591_ = v___x_1597_;
v_b_1593_ = v___y_1595_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_getStructureSubobjects_spec__0_spec__0___boxed(lean_object* v_env_1604_, lean_object* v_structName_1605_, lean_object* v_as_1606_, lean_object* v_i_1607_, lean_object* v_stop_1608_, lean_object* v_b_1609_){
_start:
{
size_t v_i_boxed_1610_; size_t v_stop_boxed_1611_; lean_object* v_res_1612_; 
v_i_boxed_1610_ = lean_unbox_usize(v_i_1607_);
lean_dec(v_i_1607_);
v_stop_boxed_1611_ = lean_unbox_usize(v_stop_1608_);
lean_dec(v_stop_1608_);
v_res_1612_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_getStructureSubobjects_spec__0_spec__0(v_env_1604_, v_structName_1605_, v_as_1606_, v_i_boxed_1610_, v_stop_boxed_1611_, v_b_1609_);
lean_dec_ref(v_as_1606_);
lean_dec_ref(v_env_1604_);
return v_res_1612_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_getStructureSubobjects_spec__0(lean_object* v_env_1613_, lean_object* v_structName_1614_, lean_object* v_as_1615_, lean_object* v_start_1616_, lean_object* v_stop_1617_){
_start:
{
lean_object* v___x_1618_; uint8_t v___x_1619_; 
v___x_1618_ = ((lean_object*)(l_Lean_instInhabitedStructureInfo_default___closed__0));
v___x_1619_ = lean_nat_dec_lt(v_start_1616_, v_stop_1617_);
if (v___x_1619_ == 0)
{
lean_dec(v_structName_1614_);
return v___x_1618_;
}
else
{
lean_object* v___x_1620_; uint8_t v___x_1621_; 
v___x_1620_ = lean_array_get_size(v_as_1615_);
v___x_1621_ = lean_nat_dec_le(v_stop_1617_, v___x_1620_);
if (v___x_1621_ == 0)
{
uint8_t v___x_1622_; 
v___x_1622_ = lean_nat_dec_lt(v_start_1616_, v___x_1620_);
if (v___x_1622_ == 0)
{
lean_dec(v_structName_1614_);
return v___x_1618_;
}
else
{
size_t v___x_1623_; size_t v___x_1624_; lean_object* v___x_1625_; 
v___x_1623_ = lean_usize_of_nat(v_start_1616_);
v___x_1624_ = lean_usize_of_nat(v___x_1620_);
v___x_1625_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_getStructureSubobjects_spec__0_spec__0(v_env_1613_, v_structName_1614_, v_as_1615_, v___x_1623_, v___x_1624_, v___x_1618_);
return v___x_1625_;
}
}
else
{
size_t v___x_1626_; size_t v___x_1627_; lean_object* v___x_1628_; 
v___x_1626_ = lean_usize_of_nat(v_start_1616_);
v___x_1627_ = lean_usize_of_nat(v_stop_1617_);
v___x_1628_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_getStructureSubobjects_spec__0_spec__0(v_env_1613_, v_structName_1614_, v_as_1615_, v___x_1626_, v___x_1627_, v___x_1618_);
return v___x_1628_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_getStructureSubobjects_spec__0___boxed(lean_object* v_env_1629_, lean_object* v_structName_1630_, lean_object* v_as_1631_, lean_object* v_start_1632_, lean_object* v_stop_1633_){
_start:
{
lean_object* v_res_1634_; 
v_res_1634_ = l_Array_filterMapM___at___00Lean_getStructureSubobjects_spec__0(v_env_1629_, v_structName_1630_, v_as_1631_, v_start_1632_, v_stop_1633_);
lean_dec(v_stop_1633_);
lean_dec(v_start_1632_);
lean_dec_ref(v_as_1631_);
lean_dec_ref(v_env_1629_);
return v_res_1634_;
}
}
LEAN_EXPORT lean_object* l_Lean_getStructureSubobjects(lean_object* v_env_1635_, lean_object* v_structName_1636_){
_start:
{
lean_object* v___x_1637_; lean_object* v___x_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; 
lean_inc(v_structName_1636_);
v___x_1637_ = l_Lean_getStructureFields(v_env_1635_, v_structName_1636_);
v___x_1638_ = lean_unsigned_to_nat(0u);
v___x_1639_ = lean_array_get_size(v___x_1637_);
v___x_1640_ = l_Array_filterMapM___at___00Lean_getStructureSubobjects_spec__0(v_env_1635_, v_structName_1636_, v___x_1637_, v___x_1638_, v___x_1639_);
lean_dec_ref(v___x_1637_);
return v___x_1640_;
}
}
LEAN_EXPORT lean_object* l_Lean_getStructureSubobjects___boxed(lean_object* v_env_1641_, lean_object* v_structName_1642_){
_start:
{
lean_object* v_res_1643_; 
v_res_1643_ = l_Lean_getStructureSubobjects(v_env_1641_, v_structName_1642_);
lean_dec_ref(v_env_1641_);
return v_res_1643_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_findField_x3f_spec__0_spec__0(lean_object* v_a_1644_, lean_object* v_as_1645_, size_t v_i_1646_, size_t v_stop_1647_){
_start:
{
uint8_t v___x_1648_; 
v___x_1648_ = lean_usize_dec_eq(v_i_1646_, v_stop_1647_);
if (v___x_1648_ == 0)
{
lean_object* v___x_1649_; uint8_t v___x_1650_; 
v___x_1649_ = lean_array_uget_borrowed(v_as_1645_, v_i_1646_);
v___x_1650_ = lean_name_eq(v_a_1644_, v___x_1649_);
if (v___x_1650_ == 0)
{
size_t v___x_1651_; size_t v___x_1652_; 
v___x_1651_ = ((size_t)1ULL);
v___x_1652_ = lean_usize_add(v_i_1646_, v___x_1651_);
v_i_1646_ = v___x_1652_;
goto _start;
}
else
{
return v___x_1650_;
}
}
else
{
uint8_t v___x_1654_; 
v___x_1654_ = 0;
return v___x_1654_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_findField_x3f_spec__0_spec__0___boxed(lean_object* v_a_1655_, lean_object* v_as_1656_, lean_object* v_i_1657_, lean_object* v_stop_1658_){
_start:
{
size_t v_i_boxed_1659_; size_t v_stop_boxed_1660_; uint8_t v_res_1661_; lean_object* v_r_1662_; 
v_i_boxed_1659_ = lean_unbox_usize(v_i_1657_);
lean_dec(v_i_1657_);
v_stop_boxed_1660_ = lean_unbox_usize(v_stop_1658_);
lean_dec(v_stop_1658_);
v_res_1661_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_findField_x3f_spec__0_spec__0(v_a_1655_, v_as_1656_, v_i_boxed_1659_, v_stop_boxed_1660_);
lean_dec_ref(v_as_1656_);
lean_dec(v_a_1655_);
v_r_1662_ = lean_box(v_res_1661_);
return v_r_1662_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_findField_x3f_spec__0(lean_object* v_as_1663_, lean_object* v_a_1664_){
_start:
{
lean_object* v___x_1665_; lean_object* v___x_1666_; uint8_t v___x_1667_; 
v___x_1665_ = lean_unsigned_to_nat(0u);
v___x_1666_ = lean_array_get_size(v_as_1663_);
v___x_1667_ = lean_nat_dec_lt(v___x_1665_, v___x_1666_);
if (v___x_1667_ == 0)
{
return v___x_1667_;
}
else
{
size_t v___x_1668_; size_t v___x_1669_; uint8_t v___x_1670_; 
v___x_1668_ = ((size_t)0ULL);
v___x_1669_ = lean_usize_of_nat(v___x_1666_);
v___x_1670_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_findField_x3f_spec__0_spec__0(v_a_1664_, v_as_1663_, v___x_1668_, v___x_1669_);
return v___x_1670_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_findField_x3f_spec__0___boxed(lean_object* v_as_1671_, lean_object* v_a_1672_){
_start:
{
uint8_t v_res_1673_; lean_object* v_r_1674_; 
v_res_1673_ = l_Array_contains___at___00Lean_findField_x3f_spec__0(v_as_1671_, v_a_1672_);
lean_dec(v_a_1672_);
lean_dec_ref(v_as_1671_);
v_r_1674_ = lean_box(v_res_1673_);
return v_r_1674_;
}
}
LEAN_EXPORT lean_object* l_Lean_findField_x3f(lean_object* v_env_1678_, lean_object* v_structName_1679_, lean_object* v_fieldName_1680_){
_start:
{
lean_object* v___x_1681_; uint8_t v___x_1682_; 
lean_inc(v_structName_1679_);
v___x_1681_ = l_Lean_getStructureFields(v_env_1678_, v_structName_1679_);
v___x_1682_ = l_Array_contains___at___00Lean_findField_x3f_spec__0(v___x_1681_, v_fieldName_1680_);
lean_dec_ref(v___x_1681_);
if (v___x_1682_ == 0)
{
lean_object* v___x_1683_; lean_object* v___x_1684_; lean_object* v___x_1685_; size_t v_sz_1686_; size_t v___x_1687_; lean_object* v___x_1688_; lean_object* v_fst_1689_; 
v___x_1683_ = l_Lean_getStructureSubobjects(v_env_1678_, v_structName_1679_);
v___x_1684_ = lean_box(0);
v___x_1685_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_findField_x3f_spec__1___closed__0));
v_sz_1686_ = lean_array_size(v___x_1683_);
v___x_1687_ = ((size_t)0ULL);
v___x_1688_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_findField_x3f_spec__1(v_env_1678_, v_fieldName_1680_, v___x_1683_, v_sz_1686_, v___x_1687_, v___x_1685_);
lean_dec_ref(v___x_1683_);
v_fst_1689_ = lean_ctor_get(v___x_1688_, 0);
lean_inc(v_fst_1689_);
lean_dec_ref(v___x_1688_);
if (lean_obj_tag(v_fst_1689_) == 0)
{
return v___x_1684_;
}
else
{
lean_object* v_val_1690_; 
v_val_1690_ = lean_ctor_get(v_fst_1689_, 0);
lean_inc(v_val_1690_);
lean_dec_ref_known(v_fst_1689_, 1);
return v_val_1690_;
}
}
else
{
lean_object* v___x_1691_; 
v___x_1691_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1691_, 0, v_structName_1679_);
return v___x_1691_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_findField_x3f_spec__1(lean_object* v_env_1692_, lean_object* v_fieldName_1693_, lean_object* v_as_1694_, size_t v_sz_1695_, size_t v_i_1696_, lean_object* v_b_1697_){
_start:
{
uint8_t v___x_1698_; 
v___x_1698_ = lean_usize_dec_lt(v_i_1696_, v_sz_1695_);
if (v___x_1698_ == 0)
{
lean_inc_ref(v_b_1697_);
return v_b_1697_;
}
else
{
lean_object* v___x_1699_; lean_object* v_a_1700_; lean_object* v___x_1701_; 
v___x_1699_ = lean_box(0);
v_a_1700_ = lean_array_uget_borrowed(v_as_1694_, v_i_1696_);
lean_inc(v_a_1700_);
v___x_1701_ = l_Lean_findField_x3f(v_env_1692_, v_a_1700_, v_fieldName_1693_);
if (lean_obj_tag(v___x_1701_) == 0)
{
lean_object* v___x_1702_; size_t v___x_1703_; size_t v___x_1704_; 
v___x_1702_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_findField_x3f_spec__1___closed__0));
v___x_1703_ = ((size_t)1ULL);
v___x_1704_ = lean_usize_add(v_i_1696_, v___x_1703_);
v_i_1696_ = v___x_1704_;
v_b_1697_ = v___x_1702_;
goto _start;
}
else
{
lean_object* v___x_1706_; lean_object* v___x_1707_; 
v___x_1706_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1706_, 0, v___x_1701_);
v___x_1707_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1707_, 0, v___x_1706_);
lean_ctor_set(v___x_1707_, 1, v___x_1699_);
return v___x_1707_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_findField_x3f_spec__1___boxed(lean_object* v_env_1708_, lean_object* v_fieldName_1709_, lean_object* v_as_1710_, lean_object* v_sz_1711_, lean_object* v_i_1712_, lean_object* v_b_1713_){
_start:
{
size_t v_sz_boxed_1714_; size_t v_i_boxed_1715_; lean_object* v_res_1716_; 
v_sz_boxed_1714_ = lean_unbox_usize(v_sz_1711_);
lean_dec(v_sz_1711_);
v_i_boxed_1715_ = lean_unbox_usize(v_i_1712_);
lean_dec(v_i_1712_);
v_res_1716_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_findField_x3f_spec__1(v_env_1708_, v_fieldName_1709_, v_as_1710_, v_sz_boxed_1714_, v_i_boxed_1715_, v_b_1713_);
lean_dec_ref(v_b_1713_);
lean_dec_ref(v_as_1710_);
lean_dec(v_fieldName_1709_);
lean_dec_ref(v_env_1708_);
return v_res_1716_;
}
}
LEAN_EXPORT lean_object* l_Lean_findField_x3f___boxed(lean_object* v_env_1717_, lean_object* v_structName_1718_, lean_object* v_fieldName_1719_){
_start:
{
lean_object* v_res_1720_; 
v_res_1720_ = l_Lean_findField_x3f(v_env_1717_, v_structName_1718_, v_fieldName_1719_);
lean_dec(v_fieldName_1719_);
lean_dec_ref(v_env_1717_);
return v_res_1720_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Structure_0__Lean_findParentProjStruct_x3f_go_spec__1(lean_object* v_projName_1724_, lean_object* v_as_1725_, size_t v_sz_1726_, size_t v_i_1727_, lean_object* v_b_1728_){
_start:
{
uint8_t v___x_1729_; 
v___x_1729_ = lean_usize_dec_lt(v_i_1727_, v_sz_1726_);
if (v___x_1729_ == 0)
{
lean_inc_ref(v_b_1728_);
return v_b_1728_;
}
else
{
lean_object* v_a_1730_; lean_object* v_projFn_1731_; lean_object* v___x_1732_; uint8_t v___x_1733_; 
v_a_1730_ = lean_array_uget_borrowed(v_as_1725_, v_i_1727_);
v_projFn_1731_ = lean_ctor_get(v_a_1730_, 1);
v___x_1732_ = lean_box(0);
v___x_1733_ = l_Lean_Name_isSuffixOf(v_projName_1724_, v_projFn_1731_);
if (v___x_1733_ == 0)
{
lean_object* v___x_1734_; size_t v___x_1735_; size_t v___x_1736_; 
v___x_1734_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Structure_0__Lean_findParentProjStruct_x3f_go_spec__1___closed__0));
v___x_1735_ = ((size_t)1ULL);
v___x_1736_ = lean_usize_add(v_i_1727_, v___x_1735_);
v_i_1727_ = v___x_1736_;
v_b_1728_ = v___x_1734_;
goto _start;
}
else
{
lean_object* v___x_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; 
lean_inc(v_a_1730_);
v___x_1738_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1738_, 0, v_a_1730_);
v___x_1739_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1739_, 0, v___x_1738_);
v___x_1740_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1740_, 0, v___x_1739_);
lean_ctor_set(v___x_1740_, 1, v___x_1732_);
return v___x_1740_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Structure_0__Lean_findParentProjStruct_x3f_go_spec__1___boxed(lean_object* v_projName_1741_, lean_object* v_as_1742_, lean_object* v_sz_1743_, lean_object* v_i_1744_, lean_object* v_b_1745_){
_start:
{
size_t v_sz_boxed_1746_; size_t v_i_boxed_1747_; lean_object* v_res_1748_; 
v_sz_boxed_1746_ = lean_unbox_usize(v_sz_1743_);
lean_dec(v_sz_1743_);
v_i_boxed_1747_ = lean_unbox_usize(v_i_1744_);
lean_dec(v_i_1744_);
v_res_1748_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Structure_0__Lean_findParentProjStruct_x3f_go_spec__1(v_projName_1741_, v_as_1742_, v_sz_boxed_1746_, v_i_boxed_1747_, v_b_1745_);
lean_dec_ref(v_b_1745_);
lean_dec_ref(v_as_1742_);
lean_dec(v_projName_1741_);
return v_res_1748_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_findParentProjStruct_x3f_go(lean_object* v_env_1749_, lean_object* v_projName_1750_, lean_object* v_structName_1751_, lean_object* v_a_1752_){
_start:
{
uint8_t v___x_1753_; 
v___x_1753_ = l_Lean_NameSet_contains(v_a_1752_, v_structName_1751_);
if (v___x_1753_ == 0)
{
lean_object* v___x_1754_; lean_object* v___x_1778_; size_t v_sz_1779_; size_t v___x_1780_; lean_object* v___x_1781_; lean_object* v_fst_1782_; lean_object* v___x_1784_; uint8_t v_isShared_1785_; uint8_t v_isSharedCheck_1799_; 
lean_inc(v_structName_1751_);
v___x_1754_ = l_Lean_getStructureParentInfo(v_env_1749_, v_structName_1751_);
v___x_1778_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Structure_0__Lean_findParentProjStruct_x3f_go_spec__1___closed__0));
v_sz_1779_ = lean_array_size(v___x_1754_);
v___x_1780_ = ((size_t)0ULL);
v___x_1781_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Structure_0__Lean_findParentProjStruct_x3f_go_spec__1(v_projName_1750_, v___x_1754_, v_sz_1779_, v___x_1780_, v___x_1778_);
v_fst_1782_ = lean_ctor_get(v___x_1781_, 0);
v_isSharedCheck_1799_ = !lean_is_exclusive(v___x_1781_);
if (v_isSharedCheck_1799_ == 0)
{
lean_object* v_unused_1800_; 
v_unused_1800_ = lean_ctor_get(v___x_1781_, 1);
lean_dec(v_unused_1800_);
v___x_1784_ = v___x_1781_;
v_isShared_1785_ = v_isSharedCheck_1799_;
goto v_resetjp_1783_;
}
else
{
lean_inc(v_fst_1782_);
lean_dec(v___x_1781_);
v___x_1784_ = lean_box(0);
v_isShared_1785_ = v_isSharedCheck_1799_;
goto v_resetjp_1783_;
}
v___jp_1755_:
{
lean_object* v___x_1756_; lean_object* v___x_1757_; lean_object* v___x_1758_; size_t v_sz_1759_; size_t v___x_1760_; lean_object* v___x_1761_; lean_object* v_fst_1762_; lean_object* v_fst_1763_; lean_object* v___x_1765_; uint8_t v_isShared_1766_; uint8_t v_isSharedCheck_1776_; 
v___x_1756_ = l_Lean_NameSet_insert(v_a_1752_, v_structName_1751_);
v___x_1757_ = lean_box(0);
v___x_1758_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_findField_x3f_spec__1___closed__0));
v_sz_1759_ = lean_array_size(v___x_1754_);
v___x_1760_ = ((size_t)0ULL);
v___x_1761_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Structure_0__Lean_findParentProjStruct_x3f_go_spec__0(v_env_1749_, v_projName_1750_, v___x_1754_, v_sz_1759_, v___x_1760_, v___x_1758_, v___x_1756_);
lean_dec_ref(v___x_1754_);
v_fst_1762_ = lean_ctor_get(v___x_1761_, 0);
lean_inc(v_fst_1762_);
v_fst_1763_ = lean_ctor_get(v_fst_1762_, 0);
v_isSharedCheck_1776_ = !lean_is_exclusive(v_fst_1762_);
if (v_isSharedCheck_1776_ == 0)
{
lean_object* v_unused_1777_; 
v_unused_1777_ = lean_ctor_get(v_fst_1762_, 1);
lean_dec(v_unused_1777_);
v___x_1765_ = v_fst_1762_;
v_isShared_1766_ = v_isSharedCheck_1776_;
goto v_resetjp_1764_;
}
else
{
lean_inc(v_fst_1763_);
lean_dec(v_fst_1762_);
v___x_1765_ = lean_box(0);
v_isShared_1766_ = v_isSharedCheck_1776_;
goto v_resetjp_1764_;
}
v_resetjp_1764_:
{
if (lean_obj_tag(v_fst_1763_) == 0)
{
lean_object* v_snd_1767_; lean_object* v___x_1769_; 
v_snd_1767_ = lean_ctor_get(v___x_1761_, 1);
lean_inc(v_snd_1767_);
lean_dec_ref(v___x_1761_);
if (v_isShared_1766_ == 0)
{
lean_ctor_set(v___x_1765_, 1, v_snd_1767_);
lean_ctor_set(v___x_1765_, 0, v___x_1757_);
v___x_1769_ = v___x_1765_;
goto v_reusejp_1768_;
}
else
{
lean_object* v_reuseFailAlloc_1770_; 
v_reuseFailAlloc_1770_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1770_, 0, v___x_1757_);
lean_ctor_set(v_reuseFailAlloc_1770_, 1, v_snd_1767_);
v___x_1769_ = v_reuseFailAlloc_1770_;
goto v_reusejp_1768_;
}
v_reusejp_1768_:
{
return v___x_1769_;
}
}
else
{
lean_object* v_snd_1771_; lean_object* v_val_1772_; lean_object* v___x_1774_; 
v_snd_1771_ = lean_ctor_get(v___x_1761_, 1);
lean_inc(v_snd_1771_);
lean_dec_ref(v___x_1761_);
v_val_1772_ = lean_ctor_get(v_fst_1763_, 0);
lean_inc(v_val_1772_);
lean_dec_ref_known(v_fst_1763_, 1);
if (v_isShared_1766_ == 0)
{
lean_ctor_set(v___x_1765_, 1, v_snd_1771_);
lean_ctor_set(v___x_1765_, 0, v_val_1772_);
v___x_1774_ = v___x_1765_;
goto v_reusejp_1773_;
}
else
{
lean_object* v_reuseFailAlloc_1775_; 
v_reuseFailAlloc_1775_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1775_, 0, v_val_1772_);
lean_ctor_set(v_reuseFailAlloc_1775_, 1, v_snd_1771_);
v___x_1774_ = v_reuseFailAlloc_1775_;
goto v_reusejp_1773_;
}
v_reusejp_1773_:
{
return v___x_1774_;
}
}
}
}
v_resetjp_1783_:
{
if (lean_obj_tag(v_fst_1782_) == 0)
{
lean_del_object(v___x_1784_);
goto v___jp_1755_;
}
else
{
lean_object* v_val_1786_; 
v_val_1786_ = lean_ctor_get(v_fst_1782_, 0);
lean_inc(v_val_1786_);
lean_dec_ref_known(v_fst_1782_, 1);
if (lean_obj_tag(v_val_1786_) == 1)
{
lean_object* v_val_1787_; lean_object* v___x_1789_; uint8_t v_isShared_1790_; uint8_t v_isSharedCheck_1798_; 
lean_dec_ref(v___x_1754_);
lean_dec(v_structName_1751_);
v_val_1787_ = lean_ctor_get(v_val_1786_, 0);
v_isSharedCheck_1798_ = !lean_is_exclusive(v_val_1786_);
if (v_isSharedCheck_1798_ == 0)
{
v___x_1789_ = v_val_1786_;
v_isShared_1790_ = v_isSharedCheck_1798_;
goto v_resetjp_1788_;
}
else
{
lean_inc(v_val_1787_);
lean_dec(v_val_1786_);
v___x_1789_ = lean_box(0);
v_isShared_1790_ = v_isSharedCheck_1798_;
goto v_resetjp_1788_;
}
v_resetjp_1788_:
{
lean_object* v_structName_1791_; lean_object* v___x_1793_; 
v_structName_1791_ = lean_ctor_get(v_val_1787_, 0);
lean_inc(v_structName_1791_);
lean_dec(v_val_1787_);
if (v_isShared_1790_ == 0)
{
lean_ctor_set(v___x_1789_, 0, v_structName_1791_);
v___x_1793_ = v___x_1789_;
goto v_reusejp_1792_;
}
else
{
lean_object* v_reuseFailAlloc_1797_; 
v_reuseFailAlloc_1797_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1797_, 0, v_structName_1791_);
v___x_1793_ = v_reuseFailAlloc_1797_;
goto v_reusejp_1792_;
}
v_reusejp_1792_:
{
lean_object* v___x_1795_; 
if (v_isShared_1785_ == 0)
{
lean_ctor_set(v___x_1784_, 1, v_a_1752_);
lean_ctor_set(v___x_1784_, 0, v___x_1793_);
v___x_1795_ = v___x_1784_;
goto v_reusejp_1794_;
}
else
{
lean_object* v_reuseFailAlloc_1796_; 
v_reuseFailAlloc_1796_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1796_, 0, v___x_1793_);
lean_ctor_set(v_reuseFailAlloc_1796_, 1, v_a_1752_);
v___x_1795_ = v_reuseFailAlloc_1796_;
goto v_reusejp_1794_;
}
v_reusejp_1794_:
{
return v___x_1795_;
}
}
}
}
else
{
lean_dec(v_val_1786_);
lean_del_object(v___x_1784_);
goto v___jp_1755_;
}
}
}
}
else
{
lean_object* v___x_1801_; lean_object* v___x_1802_; 
lean_dec(v_structName_1751_);
v___x_1801_ = lean_box(0);
v___x_1802_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1802_, 0, v___x_1801_);
lean_ctor_set(v___x_1802_, 1, v_a_1752_);
return v___x_1802_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Structure_0__Lean_findParentProjStruct_x3f_go_spec__0(lean_object* v_env_1803_, lean_object* v_projName_1804_, lean_object* v_as_1805_, size_t v_sz_1806_, size_t v_i_1807_, lean_object* v_b_1808_, lean_object* v___y_1809_){
_start:
{
uint8_t v___x_1810_; 
v___x_1810_ = lean_usize_dec_lt(v_i_1807_, v_sz_1806_);
if (v___x_1810_ == 0)
{
lean_object* v___x_1811_; 
v___x_1811_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1811_, 0, v_b_1808_);
lean_ctor_set(v___x_1811_, 1, v___y_1809_);
return v___x_1811_;
}
else
{
lean_object* v_a_1812_; lean_object* v_structName_1813_; lean_object* v___x_1814_; lean_object* v_fst_1815_; lean_object* v_snd_1816_; lean_object* v___x_1818_; uint8_t v_isShared_1819_; uint8_t v_isSharedCheck_1830_; 
lean_dec_ref(v_b_1808_);
v_a_1812_ = lean_array_uget_borrowed(v_as_1805_, v_i_1807_);
v_structName_1813_ = lean_ctor_get(v_a_1812_, 0);
lean_inc(v_structName_1813_);
v___x_1814_ = l___private_Lean_Structure_0__Lean_findParentProjStruct_x3f_go(v_env_1803_, v_projName_1804_, v_structName_1813_, v___y_1809_);
v_fst_1815_ = lean_ctor_get(v___x_1814_, 0);
v_snd_1816_ = lean_ctor_get(v___x_1814_, 1);
v_isSharedCheck_1830_ = !lean_is_exclusive(v___x_1814_);
if (v_isSharedCheck_1830_ == 0)
{
v___x_1818_ = v___x_1814_;
v_isShared_1819_ = v_isSharedCheck_1830_;
goto v_resetjp_1817_;
}
else
{
lean_inc(v_snd_1816_);
lean_inc(v_fst_1815_);
lean_dec(v___x_1814_);
v___x_1818_ = lean_box(0);
v_isShared_1819_ = v_isSharedCheck_1830_;
goto v_resetjp_1817_;
}
v_resetjp_1817_:
{
lean_object* v___x_1820_; 
v___x_1820_ = lean_box(0);
if (lean_obj_tag(v_fst_1815_) == 0)
{
lean_object* v___x_1821_; size_t v___x_1822_; size_t v___x_1823_; 
lean_del_object(v___x_1818_);
v___x_1821_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_findField_x3f_spec__1___closed__0));
v___x_1822_ = ((size_t)1ULL);
v___x_1823_ = lean_usize_add(v_i_1807_, v___x_1822_);
v_i_1807_ = v___x_1823_;
v_b_1808_ = v___x_1821_;
v___y_1809_ = v_snd_1816_;
goto _start;
}
else
{
lean_object* v___x_1825_; lean_object* v___x_1827_; 
v___x_1825_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1825_, 0, v_fst_1815_);
if (v_isShared_1819_ == 0)
{
lean_ctor_set(v___x_1818_, 1, v___x_1820_);
lean_ctor_set(v___x_1818_, 0, v___x_1825_);
v___x_1827_ = v___x_1818_;
goto v_reusejp_1826_;
}
else
{
lean_object* v_reuseFailAlloc_1829_; 
v_reuseFailAlloc_1829_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1829_, 0, v___x_1825_);
lean_ctor_set(v_reuseFailAlloc_1829_, 1, v___x_1820_);
v___x_1827_ = v_reuseFailAlloc_1829_;
goto v_reusejp_1826_;
}
v_reusejp_1826_:
{
lean_object* v___x_1828_; 
v___x_1828_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1828_, 0, v___x_1827_);
lean_ctor_set(v___x_1828_, 1, v_snd_1816_);
return v___x_1828_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Structure_0__Lean_findParentProjStruct_x3f_go_spec__0___boxed(lean_object* v_env_1831_, lean_object* v_projName_1832_, lean_object* v_as_1833_, lean_object* v_sz_1834_, lean_object* v_i_1835_, lean_object* v_b_1836_, lean_object* v___y_1837_){
_start:
{
size_t v_sz_boxed_1838_; size_t v_i_boxed_1839_; lean_object* v_res_1840_; 
v_sz_boxed_1838_ = lean_unbox_usize(v_sz_1834_);
lean_dec(v_sz_1834_);
v_i_boxed_1839_ = lean_unbox_usize(v_i_1835_);
lean_dec(v_i_1835_);
v_res_1840_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Structure_0__Lean_findParentProjStruct_x3f_go_spec__0(v_env_1831_, v_projName_1832_, v_as_1833_, v_sz_boxed_1838_, v_i_boxed_1839_, v_b_1836_, v___y_1837_);
lean_dec_ref(v_as_1833_);
lean_dec(v_projName_1832_);
lean_dec_ref(v_env_1831_);
return v_res_1840_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_findParentProjStruct_x3f_go___boxed(lean_object* v_env_1841_, lean_object* v_projName_1842_, lean_object* v_structName_1843_, lean_object* v_a_1844_){
_start:
{
lean_object* v_res_1845_; 
v_res_1845_ = l___private_Lean_Structure_0__Lean_findParentProjStruct_x3f_go(v_env_1841_, v_projName_1842_, v_structName_1843_, v_a_1844_);
lean_dec(v_projName_1842_);
lean_dec_ref(v_env_1841_);
return v_res_1845_;
}
}
LEAN_EXPORT lean_object* l_Lean_findParentProjStruct_x3f(lean_object* v_env_1846_, lean_object* v_structName_1847_, lean_object* v_projName_1848_){
_start:
{
lean_object* v___x_1849_; lean_object* v___x_1850_; lean_object* v_fst_1851_; 
v___x_1849_ = l_Lean_NameSet_empty;
v___x_1850_ = l___private_Lean_Structure_0__Lean_findParentProjStruct_x3f_go(v_env_1846_, v_projName_1848_, v_structName_1847_, v___x_1849_);
v_fst_1851_ = lean_ctor_get(v___x_1850_, 0);
lean_inc(v_fst_1851_);
lean_dec_ref(v___x_1850_);
return v_fst_1851_;
}
}
LEAN_EXPORT lean_object* l_Lean_findParentProjStruct_x3f___boxed(lean_object* v_env_1852_, lean_object* v_structName_1853_, lean_object* v_projName_1854_){
_start:
{
lean_object* v_res_1855_; 
v_res_1855_ = l_Lean_findParentProjStruct_x3f(v_env_1852_, v_structName_1853_, v_projName_1854_);
lean_dec(v_projName_1854_);
lean_dec_ref(v_env_1852_);
return v_res_1855_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFlatCtorOfStructCtorName(lean_object* v_structCtorName_1859_){
_start:
{
lean_object* v___x_1860_; lean_object* v___x_1861_; 
v___x_1860_ = ((lean_object*)(l_Lean_mkFlatCtorOfStructCtorName___closed__1));
v___x_1861_ = l_Lean_Name_append(v_structCtorName_1859_, v___x_1860_);
return v___x_1861_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Structure_0__Lean_getStructureFieldsFlattenedAux_spec__0(lean_object* v_env_1862_, lean_object* v_structName_1863_, uint8_t v_includeSubobjectFields_1864_, lean_object* v_as_1865_, size_t v_i_1866_, size_t v_stop_1867_, lean_object* v_b_1868_){
_start:
{
lean_object* v___y_1870_; uint8_t v___x_1874_; 
v___x_1874_ = lean_usize_dec_eq(v_i_1866_, v_stop_1867_);
if (v___x_1874_ == 0)
{
lean_object* v___x_1875_; lean_object* v___x_1876_; 
v___x_1875_ = lean_array_uget_borrowed(v_as_1865_, v_i_1866_);
lean_inc(v___x_1875_);
lean_inc(v_structName_1863_);
v___x_1876_ = l_Lean_isSubobjectField_x3f(v_env_1862_, v_structName_1863_, v___x_1875_);
if (lean_obj_tag(v___x_1876_) == 0)
{
lean_object* v___x_1877_; 
lean_inc(v___x_1875_);
v___x_1877_ = lean_array_push(v_b_1868_, v___x_1875_);
v___y_1870_ = v___x_1877_;
goto v___jp_1869_;
}
else
{
if (v_includeSubobjectFields_1864_ == 0)
{
lean_object* v_val_1878_; lean_object* v___x_1879_; 
v_val_1878_ = lean_ctor_get(v___x_1876_, 0);
lean_inc(v_val_1878_);
lean_dec_ref_known(v___x_1876_, 1);
v___x_1879_ = l___private_Lean_Structure_0__Lean_getStructureFieldsFlattenedAux(v_env_1862_, v_val_1878_, v_b_1868_, v_includeSubobjectFields_1864_);
v___y_1870_ = v___x_1879_;
goto v___jp_1869_;
}
else
{
lean_object* v_val_1880_; lean_object* v___x_1881_; lean_object* v___x_1882_; 
v_val_1880_ = lean_ctor_get(v___x_1876_, 0);
lean_inc(v_val_1880_);
lean_dec_ref_known(v___x_1876_, 1);
lean_inc(v___x_1875_);
v___x_1881_ = lean_array_push(v_b_1868_, v___x_1875_);
v___x_1882_ = l___private_Lean_Structure_0__Lean_getStructureFieldsFlattenedAux(v_env_1862_, v_val_1880_, v___x_1881_, v_includeSubobjectFields_1864_);
v___y_1870_ = v___x_1882_;
goto v___jp_1869_;
}
}
}
else
{
lean_dec(v_structName_1863_);
return v_b_1868_;
}
v___jp_1869_:
{
size_t v___x_1871_; size_t v___x_1872_; 
v___x_1871_ = ((size_t)1ULL);
v___x_1872_ = lean_usize_add(v_i_1866_, v___x_1871_);
v_i_1866_ = v___x_1872_;
v_b_1868_ = v___y_1870_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_getStructureFieldsFlattenedAux(lean_object* v_env_1883_, lean_object* v_structName_1884_, lean_object* v_fullNames_1885_, uint8_t v_includeSubobjectFields_1886_){
_start:
{
lean_object* v___x_1887_; lean_object* v___x_1888_; lean_object* v___x_1889_; uint8_t v___x_1890_; 
lean_inc(v_structName_1884_);
v___x_1887_ = l_Lean_getStructureFields(v_env_1883_, v_structName_1884_);
v___x_1888_ = lean_unsigned_to_nat(0u);
v___x_1889_ = lean_array_get_size(v___x_1887_);
v___x_1890_ = lean_nat_dec_lt(v___x_1888_, v___x_1889_);
if (v___x_1890_ == 0)
{
lean_dec_ref(v___x_1887_);
lean_dec(v_structName_1884_);
return v_fullNames_1885_;
}
else
{
size_t v___x_1891_; size_t v___x_1892_; lean_object* v___x_1893_; 
v___x_1891_ = ((size_t)0ULL);
v___x_1892_ = lean_usize_of_nat(v___x_1889_);
v___x_1893_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Structure_0__Lean_getStructureFieldsFlattenedAux_spec__0(v_env_1883_, v_structName_1884_, v_includeSubobjectFields_1886_, v___x_1887_, v___x_1891_, v___x_1892_, v_fullNames_1885_);
lean_dec_ref(v___x_1887_);
return v___x_1893_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_getStructureFieldsFlattenedAux___boxed(lean_object* v_env_1894_, lean_object* v_structName_1895_, lean_object* v_fullNames_1896_, lean_object* v_includeSubobjectFields_1897_){
_start:
{
uint8_t v_includeSubobjectFields_boxed_1898_; lean_object* v_res_1899_; 
v_includeSubobjectFields_boxed_1898_ = lean_unbox(v_includeSubobjectFields_1897_);
v_res_1899_ = l___private_Lean_Structure_0__Lean_getStructureFieldsFlattenedAux(v_env_1894_, v_structName_1895_, v_fullNames_1896_, v_includeSubobjectFields_boxed_1898_);
lean_dec_ref(v_env_1894_);
return v_res_1899_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Structure_0__Lean_getStructureFieldsFlattenedAux_spec__0___boxed(lean_object* v_env_1900_, lean_object* v_structName_1901_, lean_object* v_includeSubobjectFields_1902_, lean_object* v_as_1903_, lean_object* v_i_1904_, lean_object* v_stop_1905_, lean_object* v_b_1906_){
_start:
{
uint8_t v_includeSubobjectFields_boxed_1907_; size_t v_i_boxed_1908_; size_t v_stop_boxed_1909_; lean_object* v_res_1910_; 
v_includeSubobjectFields_boxed_1907_ = lean_unbox(v_includeSubobjectFields_1902_);
v_i_boxed_1908_ = lean_unbox_usize(v_i_1904_);
lean_dec(v_i_1904_);
v_stop_boxed_1909_ = lean_unbox_usize(v_stop_1905_);
lean_dec(v_stop_1905_);
v_res_1910_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Structure_0__Lean_getStructureFieldsFlattenedAux_spec__0(v_env_1900_, v_structName_1901_, v_includeSubobjectFields_boxed_1907_, v_as_1903_, v_i_boxed_1908_, v_stop_boxed_1909_, v_b_1906_);
lean_dec_ref(v_as_1903_);
lean_dec_ref(v_env_1900_);
return v_res_1910_;
}
}
LEAN_EXPORT lean_object* l_Lean_getStructureFieldsFlattened(lean_object* v_env_1911_, lean_object* v_structName_1912_, uint8_t v_includeSubobjectFields_1913_){
_start:
{
lean_object* v___x_1914_; lean_object* v___x_1915_; 
v___x_1914_ = ((lean_object*)(l_Lean_instInhabitedStructureInfo_default___closed__0));
v___x_1915_ = l___private_Lean_Structure_0__Lean_getStructureFieldsFlattenedAux(v_env_1911_, v_structName_1912_, v___x_1914_, v_includeSubobjectFields_1913_);
return v___x_1915_;
}
}
LEAN_EXPORT lean_object* l_Lean_getStructureFieldsFlattened___boxed(lean_object* v_env_1916_, lean_object* v_structName_1917_, lean_object* v_includeSubobjectFields_1918_){
_start:
{
uint8_t v_includeSubobjectFields_boxed_1919_; lean_object* v_res_1920_; 
v_includeSubobjectFields_boxed_1919_ = lean_unbox(v_includeSubobjectFields_1918_);
v_res_1920_ = l_Lean_getStructureFieldsFlattened(v_env_1916_, v_structName_1917_, v_includeSubobjectFields_boxed_1919_);
lean_dec_ref(v_env_1916_);
return v_res_1920_;
}
}
LEAN_EXPORT uint8_t l_Lean_isStructure(lean_object* v_env_1921_, lean_object* v_constName_1922_){
_start:
{
lean_object* v___x_1923_; 
v___x_1923_ = l_Lean_getStructureInfo_x3f(v_env_1921_, v_constName_1922_);
if (lean_obj_tag(v___x_1923_) == 0)
{
uint8_t v___x_1924_; 
v___x_1924_ = 0;
return v___x_1924_;
}
else
{
uint8_t v___x_1925_; 
lean_dec_ref_known(v___x_1923_, 1);
v___x_1925_ = 1;
return v___x_1925_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isStructure___boxed(lean_object* v_env_1926_, lean_object* v_constName_1927_){
_start:
{
uint8_t v_res_1928_; lean_object* v_r_1929_; 
v_res_1928_ = l_Lean_isStructure(v_env_1926_, v_constName_1927_);
lean_dec_ref(v_env_1926_);
v_r_1929_ = lean_box(v_res_1928_);
return v_r_1929_;
}
}
LEAN_EXPORT lean_object* l_Lean_getProjFnForField_x3f(lean_object* v_env_1930_, lean_object* v_structName_1931_, lean_object* v_fieldName_1932_){
_start:
{
lean_object* v___x_1933_; 
v___x_1933_ = l_Lean_getFieldInfo_x3f(v_env_1930_, v_structName_1931_, v_fieldName_1932_);
if (lean_obj_tag(v___x_1933_) == 1)
{
lean_object* v_val_1934_; lean_object* v___x_1936_; uint8_t v_isShared_1937_; uint8_t v_isSharedCheck_1942_; 
v_val_1934_ = lean_ctor_get(v___x_1933_, 0);
v_isSharedCheck_1942_ = !lean_is_exclusive(v___x_1933_);
if (v_isSharedCheck_1942_ == 0)
{
v___x_1936_ = v___x_1933_;
v_isShared_1937_ = v_isSharedCheck_1942_;
goto v_resetjp_1935_;
}
else
{
lean_inc(v_val_1934_);
lean_dec(v___x_1933_);
v___x_1936_ = lean_box(0);
v_isShared_1937_ = v_isSharedCheck_1942_;
goto v_resetjp_1935_;
}
v_resetjp_1935_:
{
lean_object* v_projFn_1938_; lean_object* v___x_1940_; 
v_projFn_1938_ = lean_ctor_get(v_val_1934_, 1);
lean_inc(v_projFn_1938_);
lean_dec(v_val_1934_);
if (v_isShared_1937_ == 0)
{
lean_ctor_set(v___x_1936_, 0, v_projFn_1938_);
v___x_1940_ = v___x_1936_;
goto v_reusejp_1939_;
}
else
{
lean_object* v_reuseFailAlloc_1941_; 
v_reuseFailAlloc_1941_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1941_, 0, v_projFn_1938_);
v___x_1940_ = v_reuseFailAlloc_1941_;
goto v_reusejp_1939_;
}
v_reusejp_1939_:
{
return v___x_1940_;
}
}
}
else
{
lean_object* v___x_1943_; 
lean_dec(v___x_1933_);
v___x_1943_ = lean_box(0);
return v___x_1943_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getProjFnForField_x3f___boxed(lean_object* v_env_1944_, lean_object* v_structName_1945_, lean_object* v_fieldName_1946_){
_start:
{
lean_object* v_res_1947_; 
v_res_1947_ = l_Lean_getProjFnForField_x3f(v_env_1944_, v_structName_1945_, v_fieldName_1946_);
lean_dec_ref(v_env_1944_);
return v_res_1947_;
}
}
LEAN_EXPORT lean_object* l_Lean_getProjFnInfoForField_x3f(lean_object* v_env_1948_, lean_object* v_structName_1949_, lean_object* v_fieldName_1950_){
_start:
{
lean_object* v___x_1951_; 
v___x_1951_ = l_Lean_getProjFnForField_x3f(v_env_1948_, v_structName_1949_, v_fieldName_1950_);
if (lean_obj_tag(v___x_1951_) == 1)
{
lean_object* v_val_1952_; lean_object* v___x_1953_; 
v_val_1952_ = lean_ctor_get(v___x_1951_, 0);
lean_inc_n(v_val_1952_, 2);
lean_dec_ref_known(v___x_1951_, 1);
v___x_1953_ = l_Lean_Environment_getProjectionFnInfo_x3f(v_env_1948_, v_val_1952_);
if (lean_obj_tag(v___x_1953_) == 0)
{
lean_object* v___x_1954_; 
lean_dec(v_val_1952_);
v___x_1954_ = lean_box(0);
return v___x_1954_;
}
else
{
lean_object* v_val_1955_; lean_object* v___x_1957_; uint8_t v_isShared_1958_; uint8_t v_isSharedCheck_1963_; 
v_val_1955_ = lean_ctor_get(v___x_1953_, 0);
v_isSharedCheck_1963_ = !lean_is_exclusive(v___x_1953_);
if (v_isSharedCheck_1963_ == 0)
{
v___x_1957_ = v___x_1953_;
v_isShared_1958_ = v_isSharedCheck_1963_;
goto v_resetjp_1956_;
}
else
{
lean_inc(v_val_1955_);
lean_dec(v___x_1953_);
v___x_1957_ = lean_box(0);
v_isShared_1958_ = v_isSharedCheck_1963_;
goto v_resetjp_1956_;
}
v_resetjp_1956_:
{
lean_object* v___x_1959_; lean_object* v___x_1961_; 
v___x_1959_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1959_, 0, v_val_1952_);
lean_ctor_set(v___x_1959_, 1, v_val_1955_);
if (v_isShared_1958_ == 0)
{
lean_ctor_set(v___x_1957_, 0, v___x_1959_);
v___x_1961_ = v___x_1957_;
goto v_reusejp_1960_;
}
else
{
lean_object* v_reuseFailAlloc_1962_; 
v_reuseFailAlloc_1962_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1962_, 0, v___x_1959_);
v___x_1961_ = v_reuseFailAlloc_1962_;
goto v_reusejp_1960_;
}
v_reusejp_1960_:
{
return v___x_1961_;
}
}
}
}
else
{
lean_object* v___x_1964_; 
lean_dec(v___x_1951_);
v___x_1964_ = lean_box(0);
return v___x_1964_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getProjFnInfoForField_x3f___boxed(lean_object* v_env_1965_, lean_object* v_structName_1966_, lean_object* v_fieldName_1967_){
_start:
{
lean_object* v_res_1968_; 
v_res_1968_ = l_Lean_getProjFnInfoForField_x3f(v_env_1965_, v_structName_1966_, v_fieldName_1967_);
lean_dec_ref(v_env_1965_);
return v_res_1968_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefaultFnOfProjFn(lean_object* v_projFn_1972_){
_start:
{
lean_object* v___x_1973_; lean_object* v___x_1974_; 
v___x_1973_ = ((lean_object*)(l_Lean_mkDefaultFnOfProjFn___closed__1));
v___x_1974_ = l_Lean_Name_append(v_projFn_1972_, v___x_1973_);
return v___x_1974_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkInheritedDefaultFnOfProjFn(lean_object* v_projFn_1978_){
_start:
{
lean_object* v___x_1979_; lean_object* v___x_1980_; 
v___x_1979_ = ((lean_object*)(l_Lean_mkInheritedDefaultFnOfProjFn___closed__1));
v___x_1980_ = l_Lean_Name_append(v_projFn_1978_, v___x_1979_);
return v___x_1980_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_getFnForFieldUsing_x3f(lean_object* v_mkName_1981_, lean_object* v_env_1982_, lean_object* v_structName_1983_, lean_object* v_fieldName_1984_){
_start:
{
lean_object* v___x_1985_; 
lean_inc(v_fieldName_1984_);
lean_inc(v_structName_1983_);
v___x_1985_ = l_Lean_getProjFnForField_x3f(v_env_1982_, v_structName_1983_, v_fieldName_1984_);
if (lean_obj_tag(v___x_1985_) == 1)
{
lean_object* v_val_1986_; lean_object* v___x_1988_; uint8_t v_isShared_1989_; uint8_t v_isSharedCheck_1997_; 
lean_dec(v_fieldName_1984_);
lean_dec(v_structName_1983_);
v_val_1986_ = lean_ctor_get(v___x_1985_, 0);
v_isSharedCheck_1997_ = !lean_is_exclusive(v___x_1985_);
if (v_isSharedCheck_1997_ == 0)
{
v___x_1988_ = v___x_1985_;
v_isShared_1989_ = v_isSharedCheck_1997_;
goto v_resetjp_1987_;
}
else
{
lean_inc(v_val_1986_);
lean_dec(v___x_1985_);
v___x_1988_ = lean_box(0);
v_isShared_1989_ = v_isSharedCheck_1997_;
goto v_resetjp_1987_;
}
v_resetjp_1987_:
{
lean_object* v_defFn_1990_; uint8_t v___x_1991_; uint8_t v___x_1992_; 
v_defFn_1990_ = lean_apply_1(v_mkName_1981_, v_val_1986_);
v___x_1991_ = 1;
v___x_1992_ = l_Lean_Environment_contains(v_env_1982_, v_defFn_1990_, v___x_1991_);
if (v___x_1992_ == 0)
{
lean_object* v___x_1993_; 
lean_dec(v_defFn_1990_);
lean_del_object(v___x_1988_);
v___x_1993_ = lean_box(0);
return v___x_1993_;
}
else
{
lean_object* v___x_1995_; 
if (v_isShared_1989_ == 0)
{
lean_ctor_set(v___x_1988_, 0, v_defFn_1990_);
v___x_1995_ = v___x_1988_;
goto v_reusejp_1994_;
}
else
{
lean_object* v_reuseFailAlloc_1996_; 
v_reuseFailAlloc_1996_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1996_, 0, v_defFn_1990_);
v___x_1995_ = v_reuseFailAlloc_1996_;
goto v_reusejp_1994_;
}
v_reusejp_1994_:
{
return v___x_1995_;
}
}
}
}
else
{
lean_object* v___x_1998_; lean_object* v_defFn_1999_; uint8_t v___x_2000_; uint8_t v___x_2001_; 
lean_dec(v___x_1985_);
v___x_1998_ = l_Lean_Name_append(v_structName_1983_, v_fieldName_1984_);
v_defFn_1999_ = lean_apply_1(v_mkName_1981_, v___x_1998_);
v___x_2000_ = 1;
v___x_2001_ = l_Lean_Environment_contains(v_env_1982_, v_defFn_1999_, v___x_2000_);
if (v___x_2001_ == 0)
{
lean_object* v___x_2002_; 
lean_dec(v_defFn_1999_);
v___x_2002_ = lean_box(0);
return v___x_2002_;
}
else
{
lean_object* v___x_2003_; 
v___x_2003_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2003_, 0, v_defFn_1999_);
return v___x_2003_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_getFnForFieldUsing_x3f___boxed(lean_object* v_mkName_2004_, lean_object* v_env_2005_, lean_object* v_structName_2006_, lean_object* v_fieldName_2007_){
_start:
{
lean_object* v_res_2008_; 
v_res_2008_ = l___private_Lean_Structure_0__Lean_getFnForFieldUsing_x3f(v_mkName_2004_, v_env_2005_, v_structName_2006_, v_fieldName_2007_);
lean_dec_ref(v_env_2005_);
return v_res_2008_;
}
}
LEAN_EXPORT lean_object* l_Lean_getDefaultFnForField_x3f(lean_object* v_env_2010_, lean_object* v_structName_2011_, lean_object* v_fieldName_2012_){
_start:
{
lean_object* v___x_2013_; lean_object* v___x_2014_; 
v___x_2013_ = ((lean_object*)(l_Lean_getDefaultFnForField_x3f___closed__0));
v___x_2014_ = l___private_Lean_Structure_0__Lean_getFnForFieldUsing_x3f(v___x_2013_, v_env_2010_, v_structName_2011_, v_fieldName_2012_);
return v___x_2014_;
}
}
LEAN_EXPORT lean_object* l_Lean_getDefaultFnForField_x3f___boxed(lean_object* v_env_2015_, lean_object* v_structName_2016_, lean_object* v_fieldName_2017_){
_start:
{
lean_object* v_res_2018_; 
v_res_2018_ = l_Lean_getDefaultFnForField_x3f(v_env_2015_, v_structName_2016_, v_fieldName_2017_);
lean_dec_ref(v_env_2015_);
return v_res_2018_;
}
}
LEAN_EXPORT lean_object* l_Lean_getEffectiveDefaultFnForField_x3f(lean_object* v_env_2020_, lean_object* v_structName_2021_, lean_object* v_fieldName_2022_){
_start:
{
lean_object* v___x_2023_; 
lean_inc(v_fieldName_2022_);
lean_inc(v_structName_2021_);
v___x_2023_ = l_Lean_getDefaultFnForField_x3f(v_env_2020_, v_structName_2021_, v_fieldName_2022_);
if (lean_obj_tag(v___x_2023_) == 0)
{
lean_object* v___x_2024_; lean_object* v___x_2025_; 
v___x_2024_ = ((lean_object*)(l_Lean_getEffectiveDefaultFnForField_x3f___closed__0));
v___x_2025_ = l___private_Lean_Structure_0__Lean_getFnForFieldUsing_x3f(v___x_2024_, v_env_2020_, v_structName_2021_, v_fieldName_2022_);
return v___x_2025_;
}
else
{
lean_dec(v_fieldName_2022_);
lean_dec(v_structName_2021_);
return v___x_2023_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getEffectiveDefaultFnForField_x3f___boxed(lean_object* v_env_2026_, lean_object* v_structName_2027_, lean_object* v_fieldName_2028_){
_start:
{
lean_object* v_res_2029_; 
v_res_2029_ = l_Lean_getEffectiveDefaultFnForField_x3f(v_env_2026_, v_structName_2027_, v_fieldName_2028_);
lean_dec_ref(v_env_2026_);
return v_res_2029_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAutoParamFnOfProjFn(lean_object* v_projFn_2033_){
_start:
{
lean_object* v___x_2034_; lean_object* v___x_2035_; 
v___x_2034_ = ((lean_object*)(l_Lean_mkAutoParamFnOfProjFn___closed__1));
v___x_2035_ = l_Lean_Name_append(v_projFn_2033_, v___x_2034_);
return v___x_2035_;
}
}
LEAN_EXPORT lean_object* l_Lean_getAutoParamFnForField_x3f(lean_object* v_env_2037_, lean_object* v_structName_2038_, lean_object* v_fieldName_2039_){
_start:
{
lean_object* v___x_2040_; lean_object* v___x_2041_; 
v___x_2040_ = ((lean_object*)(l_Lean_getAutoParamFnForField_x3f___closed__0));
v___x_2041_ = l___private_Lean_Structure_0__Lean_getFnForFieldUsing_x3f(v___x_2040_, v_env_2037_, v_structName_2038_, v_fieldName_2039_);
return v___x_2041_;
}
}
LEAN_EXPORT lean_object* l_Lean_getAutoParamFnForField_x3f___boxed(lean_object* v_env_2042_, lean_object* v_structName_2043_, lean_object* v_fieldName_2044_){
_start:
{
lean_object* v_res_2045_; 
v_res_2045_ = l_Lean_getAutoParamFnForField_x3f(v_env_2042_, v_structName_2043_, v_fieldName_2044_);
lean_dec_ref(v_env_2042_);
return v_res_2045_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00__private_Lean_Structure_0__Lean_getPathToBaseStructure_x3f_go_spec__0(lean_object* v_path_2046_, lean_object* v_env_2047_, lean_object* v_baseStructName_2048_, lean_object* v_as_2049_, lean_object* v_i_2050_, lean_object* v___y_2051_){
_start:
{
lean_object* v_snd_2053_; lean_object* v___x_2057_; uint8_t v___x_2058_; 
v___x_2057_ = lean_array_get_size(v_as_2049_);
v___x_2058_ = lean_nat_dec_lt(v_i_2050_, v___x_2057_);
if (v___x_2058_ == 0)
{
lean_object* v___x_2059_; lean_object* v___x_2060_; 
lean_dec(v_i_2050_);
lean_dec(v_path_2046_);
v___x_2059_ = lean_box(0);
v___x_2060_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2060_, 0, v___x_2059_);
lean_ctor_set(v___x_2060_, 1, v___y_2051_);
return v___x_2060_;
}
else
{
lean_object* v___x_2061_; lean_object* v_subobject_x3f_2062_; 
v___x_2061_ = lean_array_fget_borrowed(v_as_2049_, v_i_2050_);
v_subobject_x3f_2062_ = lean_ctor_get(v___x_2061_, 2);
if (lean_obj_tag(v_subobject_x3f_2062_) == 1)
{
lean_object* v_projFn_2063_; lean_object* v_val_2064_; lean_object* v___x_2065_; lean_object* v___x_2066_; lean_object* v_fst_2067_; 
v_projFn_2063_ = lean_ctor_get(v___x_2061_, 1);
v_val_2064_ = lean_ctor_get(v_subobject_x3f_2062_, 0);
lean_inc(v_path_2046_);
lean_inc(v_projFn_2063_);
v___x_2065_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2065_, 0, v_projFn_2063_);
lean_ctor_set(v___x_2065_, 1, v_path_2046_);
lean_inc(v_val_2064_);
v___x_2066_ = l___private_Lean_Structure_0__Lean_getPathToBaseStructure_x3f_go(v_env_2047_, v_baseStructName_2048_, v_val_2064_, v___x_2065_, v___y_2051_);
v_fst_2067_ = lean_ctor_get(v___x_2066_, 0);
if (lean_obj_tag(v_fst_2067_) == 0)
{
lean_object* v_snd_2068_; 
v_snd_2068_ = lean_ctor_get(v___x_2066_, 1);
lean_inc(v_snd_2068_);
lean_dec_ref(v___x_2066_);
v_snd_2053_ = v_snd_2068_;
goto v___jp_2052_;
}
else
{
lean_dec(v_i_2050_);
lean_dec(v_path_2046_);
return v___x_2066_;
}
}
else
{
v_snd_2053_ = v___y_2051_;
goto v___jp_2052_;
}
}
v___jp_2052_:
{
lean_object* v___x_2054_; lean_object* v___x_2055_; 
v___x_2054_ = lean_unsigned_to_nat(1u);
v___x_2055_ = lean_nat_add(v_i_2050_, v___x_2054_);
lean_dec(v_i_2050_);
v_i_2050_ = v___x_2055_;
v___y_2051_ = v_snd_2053_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_getPathToBaseStructure_x3f_go(lean_object* v_env_2069_, lean_object* v_baseStructName_2070_, lean_object* v_structName_2071_, lean_object* v_path_2072_, lean_object* v_a_2073_){
_start:
{
uint8_t v___x_2074_; 
v___x_2074_ = lean_name_eq(v_baseStructName_2070_, v_structName_2071_);
if (v___x_2074_ == 0)
{
uint8_t v___x_2075_; 
v___x_2075_ = l_Lean_NameSet_contains(v_a_2073_, v_structName_2071_);
if (v___x_2075_ == 0)
{
lean_object* v___x_2076_; lean_object* v___x_2077_; 
lean_inc(v_structName_2071_);
v___x_2076_ = l_Lean_NameSet_insert(v_a_2073_, v_structName_2071_);
v___x_2077_ = l_Lean_getStructureInfo_x3f(v_env_2069_, v_structName_2071_);
if (lean_obj_tag(v___x_2077_) == 1)
{
lean_object* v_val_2078_; lean_object* v_fieldInfo_2079_; lean_object* v_parentInfo_2080_; lean_object* v___x_2081_; lean_object* v___x_2082_; lean_object* v_fst_2083_; 
v_val_2078_ = lean_ctor_get(v___x_2077_, 0);
lean_inc(v_val_2078_);
lean_dec_ref_known(v___x_2077_, 1);
v_fieldInfo_2079_ = lean_ctor_get(v_val_2078_, 2);
lean_inc_ref(v_fieldInfo_2079_);
v_parentInfo_2080_ = lean_ctor_get(v_val_2078_, 3);
lean_inc_ref(v_parentInfo_2080_);
lean_dec(v_val_2078_);
v___x_2081_ = lean_unsigned_to_nat(0u);
lean_inc(v_path_2072_);
v___x_2082_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00__private_Lean_Structure_0__Lean_getPathToBaseStructure_x3f_go_spec__0(v_path_2072_, v_env_2069_, v_baseStructName_2070_, v_fieldInfo_2079_, v___x_2081_, v___x_2076_);
lean_dec_ref(v_fieldInfo_2079_);
v_fst_2083_ = lean_ctor_get(v___x_2082_, 0);
if (lean_obj_tag(v_fst_2083_) == 0)
{
lean_object* v_snd_2084_; lean_object* v___x_2085_; 
v_snd_2084_ = lean_ctor_get(v___x_2082_, 1);
lean_inc(v_snd_2084_);
lean_dec_ref(v___x_2082_);
v___x_2085_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00__private_Lean_Structure_0__Lean_getPathToBaseStructure_x3f_go_spec__1(v_path_2072_, v_env_2069_, v_baseStructName_2070_, v_parentInfo_2080_, v___x_2081_, v_snd_2084_);
lean_dec_ref(v_parentInfo_2080_);
return v___x_2085_;
}
else
{
lean_dec_ref(v_parentInfo_2080_);
lean_dec(v_path_2072_);
return v___x_2082_;
}
}
else
{
lean_object* v___x_2086_; lean_object* v___x_2087_; 
lean_dec(v___x_2077_);
lean_dec(v_path_2072_);
v___x_2086_ = lean_box(0);
v___x_2087_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2087_, 0, v___x_2086_);
lean_ctor_set(v___x_2087_, 1, v___x_2076_);
return v___x_2087_;
}
}
else
{
lean_object* v___x_2088_; lean_object* v___x_2089_; 
lean_dec(v_path_2072_);
lean_dec(v_structName_2071_);
v___x_2088_ = lean_box(0);
v___x_2089_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2089_, 0, v___x_2088_);
lean_ctor_set(v___x_2089_, 1, v_a_2073_);
return v___x_2089_;
}
}
else
{
lean_object* v___x_2090_; lean_object* v___x_2091_; lean_object* v___x_2092_; 
lean_dec(v_structName_2071_);
v___x_2090_ = l_List_reverse___redArg(v_path_2072_);
v___x_2091_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2091_, 0, v___x_2090_);
v___x_2092_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2092_, 0, v___x_2091_);
lean_ctor_set(v___x_2092_, 1, v_a_2073_);
return v___x_2092_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00__private_Lean_Structure_0__Lean_getPathToBaseStructure_x3f_go_spec__1(lean_object* v_path_2093_, lean_object* v_env_2094_, lean_object* v_baseStructName_2095_, lean_object* v_as_2096_, lean_object* v_i_2097_, lean_object* v___y_2098_){
_start:
{
lean_object* v___x_2099_; uint8_t v___x_2100_; 
v___x_2099_ = lean_array_get_size(v_as_2096_);
v___x_2100_ = lean_nat_dec_lt(v_i_2097_, v___x_2099_);
if (v___x_2100_ == 0)
{
lean_object* v___x_2101_; lean_object* v___x_2102_; 
lean_dec(v_i_2097_);
lean_dec(v_path_2093_);
v___x_2101_ = lean_box(0);
v___x_2102_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2102_, 0, v___x_2101_);
lean_ctor_set(v___x_2102_, 1, v___y_2098_);
return v___x_2102_;
}
else
{
lean_object* v___x_2103_; lean_object* v_structName_2104_; lean_object* v_projFn_2105_; lean_object* v___x_2106_; lean_object* v___x_2107_; lean_object* v_fst_2108_; 
v___x_2103_ = lean_array_fget_borrowed(v_as_2096_, v_i_2097_);
v_structName_2104_ = lean_ctor_get(v___x_2103_, 0);
v_projFn_2105_ = lean_ctor_get(v___x_2103_, 1);
lean_inc(v_path_2093_);
lean_inc(v_projFn_2105_);
v___x_2106_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2106_, 0, v_projFn_2105_);
lean_ctor_set(v___x_2106_, 1, v_path_2093_);
lean_inc(v_structName_2104_);
v___x_2107_ = l___private_Lean_Structure_0__Lean_getPathToBaseStructure_x3f_go(v_env_2094_, v_baseStructName_2095_, v_structName_2104_, v___x_2106_, v___y_2098_);
v_fst_2108_ = lean_ctor_get(v___x_2107_, 0);
if (lean_obj_tag(v_fst_2108_) == 0)
{
lean_object* v_snd_2109_; lean_object* v___x_2110_; lean_object* v___x_2111_; 
v_snd_2109_ = lean_ctor_get(v___x_2107_, 1);
lean_inc(v_snd_2109_);
lean_dec_ref(v___x_2107_);
v___x_2110_ = lean_unsigned_to_nat(1u);
v___x_2111_ = lean_nat_add(v_i_2097_, v___x_2110_);
lean_dec(v_i_2097_);
v_i_2097_ = v___x_2111_;
v___y_2098_ = v_snd_2109_;
goto _start;
}
else
{
lean_dec(v_i_2097_);
lean_dec(v_path_2093_);
return v___x_2107_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00__private_Lean_Structure_0__Lean_getPathToBaseStructure_x3f_go_spec__1___boxed(lean_object* v_path_2113_, lean_object* v_env_2114_, lean_object* v_baseStructName_2115_, lean_object* v_as_2116_, lean_object* v_i_2117_, lean_object* v___y_2118_){
_start:
{
lean_object* v_res_2119_; 
v_res_2119_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00__private_Lean_Structure_0__Lean_getPathToBaseStructure_x3f_go_spec__1(v_path_2113_, v_env_2114_, v_baseStructName_2115_, v_as_2116_, v_i_2117_, v___y_2118_);
lean_dec_ref(v_as_2116_);
lean_dec(v_baseStructName_2115_);
lean_dec_ref(v_env_2114_);
return v_res_2119_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00__private_Lean_Structure_0__Lean_getPathToBaseStructure_x3f_go_spec__0___boxed(lean_object* v_path_2120_, lean_object* v_env_2121_, lean_object* v_baseStructName_2122_, lean_object* v_as_2123_, lean_object* v_i_2124_, lean_object* v___y_2125_){
_start:
{
lean_object* v_res_2126_; 
v_res_2126_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00__private_Lean_Structure_0__Lean_getPathToBaseStructure_x3f_go_spec__0(v_path_2120_, v_env_2121_, v_baseStructName_2122_, v_as_2123_, v_i_2124_, v___y_2125_);
lean_dec_ref(v_as_2123_);
lean_dec(v_baseStructName_2122_);
lean_dec_ref(v_env_2121_);
return v_res_2126_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_getPathToBaseStructure_x3f_go___boxed(lean_object* v_env_2127_, lean_object* v_baseStructName_2128_, lean_object* v_structName_2129_, lean_object* v_path_2130_, lean_object* v_a_2131_){
_start:
{
lean_object* v_res_2132_; 
v_res_2132_ = l___private_Lean_Structure_0__Lean_getPathToBaseStructure_x3f_go(v_env_2127_, v_baseStructName_2128_, v_structName_2129_, v_path_2130_, v_a_2131_);
lean_dec(v_baseStructName_2128_);
lean_dec_ref(v_env_2127_);
return v_res_2132_;
}
}
LEAN_EXPORT lean_object* l_Lean_getPathToBaseStructure_x3f(lean_object* v_env_2133_, lean_object* v_baseStructName_2134_, lean_object* v_structName_2135_){
_start:
{
lean_object* v___x_2136_; lean_object* v___x_2137_; lean_object* v___x_2138_; lean_object* v_fst_2139_; 
v___x_2136_ = lean_box(0);
v___x_2137_ = l_Lean_NameSet_empty;
v___x_2138_ = l___private_Lean_Structure_0__Lean_getPathToBaseStructure_x3f_go(v_env_2133_, v_baseStructName_2134_, v_structName_2135_, v___x_2136_, v___x_2137_);
v_fst_2139_ = lean_ctor_get(v___x_2138_, 0);
lean_inc(v_fst_2139_);
lean_dec_ref(v___x_2138_);
return v_fst_2139_;
}
}
LEAN_EXPORT lean_object* l_Lean_getPathToBaseStructure_x3f___boxed(lean_object* v_env_2140_, lean_object* v_baseStructName_2141_, lean_object* v_structName_2142_){
_start:
{
lean_object* v_res_2143_; 
v_res_2143_ = l_Lean_getPathToBaseStructure_x3f(v_env_2140_, v_baseStructName_2141_, v_structName_2142_);
lean_dec(v_baseStructName_2141_);
lean_dec_ref(v_env_2140_);
return v_res_2143_;
}
}
LEAN_EXPORT uint8_t l_Lean_hasEta(lean_object* v_env_2144_, lean_object* v_constName_2145_){
_start:
{
uint8_t v___x_2146_; lean_object* v___x_2147_; 
v___x_2146_ = 0;
v___x_2147_ = l_Lean_Environment_find_x3f(v_env_2144_, v_constName_2145_, v___x_2146_);
if (lean_obj_tag(v___x_2147_) == 1)
{
lean_object* v_val_2148_; 
v_val_2148_ = lean_ctor_get(v___x_2147_, 0);
lean_inc(v_val_2148_);
lean_dec_ref_known(v___x_2147_, 1);
if (lean_obj_tag(v_val_2148_) == 5)
{
lean_object* v_val_2149_; uint8_t v_hasEta_2150_; 
v_val_2149_ = lean_ctor_get(v_val_2148_, 0);
lean_inc_ref(v_val_2149_);
lean_dec_ref_known(v_val_2148_, 1);
v_hasEta_2150_ = lean_ctor_get_uint8(v_val_2149_, sizeof(void*)*6 + 5);
lean_dec_ref(v_val_2149_);
return v_hasEta_2150_;
}
else
{
lean_dec(v_val_2148_);
return v___x_2146_;
}
}
else
{
lean_dec(v___x_2147_);
return v___x_2146_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_hasEta___boxed(lean_object* v_env_2151_, lean_object* v_constName_2152_){
_start:
{
uint8_t v_res_2153_; lean_object* v_r_2154_; 
v_res_2153_ = l_Lean_hasEta(v_env_2151_, v_constName_2152_);
lean_dec(v_constName_2152_);
lean_dec_ref(v_env_2151_);
v_r_2154_ = lean_box(v_res_2153_);
return v_r_2154_;
}
}
LEAN_EXPORT uint8_t l_Lean_isNonRecStructure(lean_object* v_env_2155_, lean_object* v_constName_2156_){
_start:
{
uint8_t v___x_2157_; lean_object* v___x_2158_; 
v___x_2157_ = 0;
v___x_2158_ = l_Lean_Environment_find_x3f(v_env_2155_, v_constName_2156_, v___x_2157_);
if (lean_obj_tag(v___x_2158_) == 1)
{
lean_object* v_val_2159_; 
v_val_2159_ = lean_ctor_get(v___x_2158_, 0);
lean_inc(v_val_2159_);
lean_dec_ref_known(v___x_2158_, 1);
if (lean_obj_tag(v_val_2159_) == 5)
{
lean_object* v_val_2160_; lean_object* v_numIndices_2161_; lean_object* v_ctors_2162_; uint8_t v_isRec_2163_; lean_object* v___x_2164_; uint8_t v___x_2165_; 
v_val_2160_ = lean_ctor_get(v_val_2159_, 0);
lean_inc_ref(v_val_2160_);
lean_dec_ref_known(v_val_2159_, 1);
v_numIndices_2161_ = lean_ctor_get(v_val_2160_, 2);
lean_inc(v_numIndices_2161_);
v_ctors_2162_ = lean_ctor_get(v_val_2160_, 4);
lean_inc(v_ctors_2162_);
v_isRec_2163_ = lean_ctor_get_uint8(v_val_2160_, sizeof(void*)*6);
lean_dec_ref(v_val_2160_);
v___x_2164_ = lean_unsigned_to_nat(0u);
v___x_2165_ = lean_nat_dec_eq(v_numIndices_2161_, v___x_2164_);
lean_dec(v_numIndices_2161_);
if (v___x_2165_ == 0)
{
lean_dec(v_ctors_2162_);
return v___x_2165_;
}
else
{
if (lean_obj_tag(v_ctors_2162_) == 1)
{
lean_object* v_tail_2166_; 
v_tail_2166_ = lean_ctor_get(v_ctors_2162_, 1);
lean_inc(v_tail_2166_);
lean_dec_ref_known(v_ctors_2162_, 2);
if (lean_obj_tag(v_tail_2166_) == 0)
{
if (v_isRec_2163_ == 0)
{
return v___x_2165_;
}
else
{
return v___x_2157_;
}
}
else
{
lean_dec(v_tail_2166_);
return v___x_2157_;
}
}
else
{
lean_dec(v_ctors_2162_);
return v___x_2157_;
}
}
}
else
{
lean_dec(v_val_2159_);
return v___x_2157_;
}
}
else
{
lean_dec(v___x_2158_);
return v___x_2157_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isNonRecStructure___boxed(lean_object* v_env_2167_, lean_object* v_constName_2168_){
_start:
{
uint8_t v_res_2169_; lean_object* v_r_2170_; 
v_res_2169_ = l_Lean_isNonRecStructure(v_env_2167_, v_constName_2168_);
lean_dec(v_constName_2168_);
lean_dec_ref(v_env_2167_);
v_r_2170_ = lean_box(v_res_2169_);
return v_r_2170_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_getNonRecStructureCtor_x3f_spec__0(lean_object* v_msg_2171_){
_start:
{
lean_object* v___x_2172_; lean_object* v___x_2173_; 
v___x_2172_ = lean_box(0);
v___x_2173_ = lean_panic_fn_borrowed(v___x_2172_, v_msg_2171_);
return v___x_2173_;
}
}
static lean_object* _init_l_Lean_getNonRecStructureCtor_x3f___closed__1(void){
_start:
{
lean_object* v___x_2175_; lean_object* v___x_2176_; lean_object* v___x_2177_; lean_object* v___x_2178_; lean_object* v___x_2179_; lean_object* v___x_2180_; 
v___x_2175_ = ((lean_object*)(l_Lean_getStructureCtor___closed__2));
v___x_2176_ = lean_unsigned_to_nat(11u);
v___x_2177_ = lean_unsigned_to_nat(396u);
v___x_2178_ = ((lean_object*)(l_Lean_getNonRecStructureCtor_x3f___closed__0));
v___x_2179_ = ((lean_object*)(l_Lean_registerStructure___closed__3));
v___x_2180_ = l_mkPanicMessageWithDecl(v___x_2179_, v___x_2178_, v___x_2177_, v___x_2176_, v___x_2175_);
return v___x_2180_;
}
}
LEAN_EXPORT lean_object* l_Lean_getNonRecStructureCtor_x3f(lean_object* v_env_2181_, lean_object* v_constName_2182_){
_start:
{
uint8_t v___x_2186_; lean_object* v___x_2187_; 
v___x_2186_ = 0;
v___x_2187_ = l_Lean_Environment_find_x3f(v_env_2181_, v_constName_2182_, v___x_2186_);
if (lean_obj_tag(v___x_2187_) == 1)
{
lean_object* v_val_2188_; 
v_val_2188_ = lean_ctor_get(v___x_2187_, 0);
lean_inc(v_val_2188_);
lean_dec_ref_known(v___x_2187_, 1);
if (lean_obj_tag(v_val_2188_) == 5)
{
lean_object* v_val_2189_; lean_object* v_numIndices_2190_; lean_object* v_ctors_2191_; uint8_t v_isRec_2192_; lean_object* v___x_2193_; uint8_t v___x_2194_; 
v_val_2189_ = lean_ctor_get(v_val_2188_, 0);
lean_inc_ref(v_val_2189_);
lean_dec_ref_known(v_val_2188_, 1);
v_numIndices_2190_ = lean_ctor_get(v_val_2189_, 2);
lean_inc(v_numIndices_2190_);
v_ctors_2191_ = lean_ctor_get(v_val_2189_, 4);
lean_inc(v_ctors_2191_);
v_isRec_2192_ = lean_ctor_get_uint8(v_val_2189_, sizeof(void*)*6);
lean_dec_ref(v_val_2189_);
v___x_2193_ = lean_unsigned_to_nat(0u);
v___x_2194_ = lean_nat_dec_eq(v_numIndices_2190_, v___x_2193_);
lean_dec(v_numIndices_2190_);
if (v___x_2194_ == 0)
{
lean_object* v___x_2195_; 
lean_dec(v_ctors_2191_);
v___x_2195_ = lean_box(0);
return v___x_2195_;
}
else
{
if (lean_obj_tag(v_ctors_2191_) == 1)
{
lean_object* v_tail_2196_; 
v_tail_2196_ = lean_ctor_get(v_ctors_2191_, 1);
if (lean_obj_tag(v_tail_2196_) == 0)
{
if (v_isRec_2192_ == 0)
{
lean_object* v_head_2197_; lean_object* v___x_2198_; 
v_head_2197_ = lean_ctor_get(v_ctors_2191_, 0);
lean_inc(v_head_2197_);
lean_dec_ref_known(v_ctors_2191_, 2);
v___x_2198_ = l_Lean_Environment_find_x3f(v_env_2181_, v_head_2197_, v_isRec_2192_);
lean_dec(v_head_2197_);
if (lean_obj_tag(v___x_2198_) == 1)
{
lean_object* v_val_2199_; lean_object* v___x_2201_; uint8_t v_isShared_2202_; uint8_t v_isSharedCheck_2207_; 
v_val_2199_ = lean_ctor_get(v___x_2198_, 0);
v_isSharedCheck_2207_ = !lean_is_exclusive(v___x_2198_);
if (v_isSharedCheck_2207_ == 0)
{
v___x_2201_ = v___x_2198_;
v_isShared_2202_ = v_isSharedCheck_2207_;
goto v_resetjp_2200_;
}
else
{
lean_inc(v_val_2199_);
lean_dec(v___x_2198_);
v___x_2201_ = lean_box(0);
v_isShared_2202_ = v_isSharedCheck_2207_;
goto v_resetjp_2200_;
}
v_resetjp_2200_:
{
if (lean_obj_tag(v_val_2199_) == 6)
{
lean_object* v_val_2203_; lean_object* v___x_2205_; 
v_val_2203_ = lean_ctor_get(v_val_2199_, 0);
lean_inc_ref(v_val_2203_);
lean_dec_ref_known(v_val_2199_, 1);
if (v_isShared_2202_ == 0)
{
lean_ctor_set(v___x_2201_, 0, v_val_2203_);
v___x_2205_ = v___x_2201_;
goto v_reusejp_2204_;
}
else
{
lean_object* v_reuseFailAlloc_2206_; 
v_reuseFailAlloc_2206_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2206_, 0, v_val_2203_);
v___x_2205_ = v_reuseFailAlloc_2206_;
goto v_reusejp_2204_;
}
v_reusejp_2204_:
{
return v___x_2205_;
}
}
else
{
lean_del_object(v___x_2201_);
lean_dec(v_val_2199_);
goto v___jp_2183_;
}
}
}
else
{
lean_dec(v___x_2198_);
goto v___jp_2183_;
}
}
else
{
lean_object* v___x_2208_; 
lean_dec_ref_known(v_ctors_2191_, 2);
v___x_2208_ = lean_box(0);
return v___x_2208_;
}
}
else
{
lean_object* v___x_2209_; 
lean_dec_ref_known(v_ctors_2191_, 2);
v___x_2209_ = lean_box(0);
return v___x_2209_;
}
}
else
{
lean_object* v___x_2210_; 
lean_dec(v_ctors_2191_);
v___x_2210_ = lean_box(0);
return v___x_2210_;
}
}
}
else
{
lean_object* v___x_2211_; 
lean_dec(v_val_2188_);
v___x_2211_ = lean_box(0);
return v___x_2211_;
}
}
else
{
lean_object* v___x_2212_; 
lean_dec(v___x_2187_);
v___x_2212_ = lean_box(0);
return v___x_2212_;
}
v___jp_2183_:
{
lean_object* v___x_2184_; lean_object* v___x_2185_; 
v___x_2184_ = lean_obj_once(&l_Lean_getNonRecStructureCtor_x3f___closed__1, &l_Lean_getNonRecStructureCtor_x3f___closed__1_once, _init_l_Lean_getNonRecStructureCtor_x3f___closed__1);
v___x_2185_ = l_panic___at___00Lean_getNonRecStructureCtor_x3f_spec__0(v___x_2184_);
return v___x_2185_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getNonRecStructureCtor_x3f___boxed(lean_object* v_env_2213_, lean_object* v_constName_2214_){
_start:
{
lean_object* v_res_2215_; 
v_res_2215_ = l_Lean_getNonRecStructureCtor_x3f(v_env_2213_, v_constName_2214_);
lean_dec(v_constName_2214_);
lean_dec_ref(v_env_2213_);
return v_res_2215_;
}
}
LEAN_EXPORT lean_object* l_Lean_getNonRecStructureNumFields(lean_object* v_env_2216_, lean_object* v_constName_2217_){
_start:
{
uint8_t v___x_2218_; lean_object* v___x_2219_; 
v___x_2218_ = 0;
v___x_2219_ = l_Lean_Environment_find_x3f(v_env_2216_, v_constName_2217_, v___x_2218_);
if (lean_obj_tag(v___x_2219_) == 1)
{
lean_object* v_val_2220_; 
v_val_2220_ = lean_ctor_get(v___x_2219_, 0);
lean_inc(v_val_2220_);
lean_dec_ref_known(v___x_2219_, 1);
if (lean_obj_tag(v_val_2220_) == 5)
{
lean_object* v_val_2221_; lean_object* v_numIndices_2222_; lean_object* v_ctors_2223_; uint8_t v_isRec_2224_; lean_object* v___x_2225_; uint8_t v___x_2226_; 
v_val_2221_ = lean_ctor_get(v_val_2220_, 0);
lean_inc_ref(v_val_2221_);
lean_dec_ref_known(v_val_2220_, 1);
v_numIndices_2222_ = lean_ctor_get(v_val_2221_, 2);
lean_inc(v_numIndices_2222_);
v_ctors_2223_ = lean_ctor_get(v_val_2221_, 4);
lean_inc(v_ctors_2223_);
v_isRec_2224_ = lean_ctor_get_uint8(v_val_2221_, sizeof(void*)*6);
lean_dec_ref(v_val_2221_);
v___x_2225_ = lean_unsigned_to_nat(0u);
v___x_2226_ = lean_nat_dec_eq(v_numIndices_2222_, v___x_2225_);
lean_dec(v_numIndices_2222_);
if (v___x_2226_ == 0)
{
lean_dec(v_ctors_2223_);
return v___x_2225_;
}
else
{
if (lean_obj_tag(v_ctors_2223_) == 1)
{
lean_object* v_tail_2227_; 
v_tail_2227_ = lean_ctor_get(v_ctors_2223_, 1);
if (lean_obj_tag(v_tail_2227_) == 0)
{
if (v_isRec_2224_ == 0)
{
lean_object* v_head_2228_; lean_object* v___x_2229_; 
v_head_2228_ = lean_ctor_get(v_ctors_2223_, 0);
lean_inc(v_head_2228_);
lean_dec_ref_known(v_ctors_2223_, 2);
v___x_2229_ = l_Lean_Environment_find_x3f(v_env_2216_, v_head_2228_, v_isRec_2224_);
lean_dec(v_head_2228_);
if (lean_obj_tag(v___x_2229_) == 1)
{
lean_object* v_val_2230_; 
v_val_2230_ = lean_ctor_get(v___x_2229_, 0);
lean_inc(v_val_2230_);
lean_dec_ref_known(v___x_2229_, 1);
if (lean_obj_tag(v_val_2230_) == 6)
{
lean_object* v_val_2231_; lean_object* v_numFields_2232_; 
v_val_2231_ = lean_ctor_get(v_val_2230_, 0);
lean_inc_ref(v_val_2231_);
lean_dec_ref_known(v_val_2230_, 1);
v_numFields_2232_ = lean_ctor_get(v_val_2231_, 4);
lean_inc(v_numFields_2232_);
lean_dec_ref(v_val_2231_);
return v_numFields_2232_;
}
else
{
lean_dec(v_val_2230_);
return v___x_2225_;
}
}
else
{
lean_dec(v___x_2229_);
return v___x_2225_;
}
}
else
{
lean_dec_ref_known(v_ctors_2223_, 2);
return v___x_2225_;
}
}
else
{
lean_dec_ref_known(v_ctors_2223_, 2);
return v___x_2225_;
}
}
else
{
lean_dec(v_ctors_2223_);
return v___x_2225_;
}
}
}
else
{
lean_object* v___x_2233_; 
lean_dec(v_val_2220_);
v___x_2233_ = lean_unsigned_to_nat(0u);
return v___x_2233_;
}
}
else
{
lean_object* v___x_2234_; 
lean_dec(v___x_2219_);
v___x_2234_ = lean_unsigned_to_nat(0u);
return v___x_2234_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getNonRecStructureNumFields___boxed(lean_object* v_env_2235_, lean_object* v_constName_2236_){
_start:
{
lean_object* v_res_2237_; 
v_res_2237_ = l_Lean_getNonRecStructureNumFields(v_env_2235_, v_constName_2236_);
lean_dec(v_constName_2236_);
lean_dec_ref(v_env_2235_);
return v_res_2237_;
}
}
static lean_object* _init_l_Lean_instInhabitedStructureResolutionState_default___closed__0(void){
_start:
{
lean_object* v___x_2238_; lean_object* v___x_2239_; 
v___x_2238_ = lean_obj_once(&l_Lean_instInhabitedStructureState_default___closed__0, &l_Lean_instInhabitedStructureState_default___closed__0_once, _init_l_Lean_instInhabitedStructureState_default___closed__0);
v___x_2239_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2239_, 0, v___x_2238_);
return v___x_2239_;
}
}
static lean_object* _init_l_Lean_instInhabitedStructureResolutionState_default(void){
_start:
{
lean_object* v___x_2240_; 
v___x_2240_ = lean_obj_once(&l_Lean_instInhabitedStructureResolutionState_default___closed__0, &l_Lean_instInhabitedStructureResolutionState_default___closed__0_once, _init_l_Lean_instInhabitedStructureResolutionState_default___closed__0);
return v___x_2240_;
}
}
static lean_object* _init_l_Lean_instInhabitedStructureResolutionState(void){
_start:
{
lean_object* v___x_2241_; 
v___x_2241_ = l_Lean_instInhabitedStructureResolutionState_default;
return v___x_2241_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__0_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2_(lean_object* v___x_2242_){
_start:
{
lean_object* v___x_2244_; 
v___x_2244_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2244_, 0, v___x_2242_);
return v___x_2244_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__0_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2____boxed(lean_object* v___x_2245_, lean_object* v___y_2246_){
_start:
{
lean_object* v_res_2247_; 
v_res_2247_ = l___private_Lean_Structure_0__Lean_initFn___lam__0_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2_(v___x_2245_);
return v_res_2247_;
}
}
static lean_object* _init_l___private_Lean_Structure_0__Lean_initFn___closed__0_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2248_; lean_object* v___f_2249_; 
v___x_2248_ = lean_obj_once(&l_Lean_instInhabitedStructureResolutionState_default___closed__0, &l_Lean_instInhabitedStructureResolutionState_default___closed__0_once, _init_l_Lean_instInhabitedStructureResolutionState_default___closed__0);
v___f_2249_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_initFn___lam__0_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2____boxed), 2, 1);
lean_closure_set(v___f_2249_, 0, v___x_2248_);
return v___f_2249_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_2255_; lean_object* v___x_2256_; lean_object* v___x_2257_; lean_object* v___x_2258_; uint8_t v___x_2259_; uint8_t v___x_2260_; lean_object* v___x_2261_; 
v___f_2255_ = lean_obj_once(&l___private_Lean_Structure_0__Lean_initFn___closed__0_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2_, &l___private_Lean_Structure_0__Lean_initFn___closed__0_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2__once, _init_l___private_Lean_Structure_0__Lean_initFn___closed__0_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2_);
v___x_2256_ = lean_box(0);
v___x_2257_ = lean_box(1);
v___x_2258_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_initFn___closed__2_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2_));
v___x_2259_ = 0;
v___x_2260_ = 1;
v___x_2261_ = l_Lean_registerEnvExtension___redArg(v___f_2255_, v___x_2256_, v___x_2257_, v___x_2258_, v___x_2259_, v___x_2260_);
return v___x_2261_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2____boxed(lean_object* v_a_2262_){
_start:
{
lean_object* v_res_2263_; 
v_res_2263_ = l___private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2_();
return v_res_2263_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_getStructureResolutionOrder_x3f(lean_object* v_env_2264_, lean_object* v_structName_2265_){
_start:
{
lean_object* v___x_2266_; lean_object* v_asyncMode_2267_; lean_object* v___x_2268_; lean_object* v___x_2269_; uint8_t v___x_2270_; lean_object* v___x_2271_; lean_object* v___x_2272_; 
v___x_2266_ = l_Lean_structureResolutionExt;
v_asyncMode_2267_ = lean_ctor_get(v___x_2266_, 2);
v___x_2268_ = l_Lean_instInhabitedStructureResolutionState_default;
v___x_2269_ = lean_box(0);
v___x_2270_ = 0;
v___x_2271_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2268_, v___x_2266_, v_env_2264_, v_asyncMode_2267_, v___x_2269_, v___x_2270_);
v___x_2272_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0___redArg(v___x_2271_, v_structName_2265_);
lean_dec(v___x_2271_);
return v___x_2272_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_getStructureResolutionOrder_x3f___boxed(lean_object* v_env_2273_, lean_object* v_structName_2274_){
_start:
{
lean_object* v_res_2275_; 
v_res_2275_ = l___private_Lean_Structure_0__Lean_getStructureResolutionOrder_x3f(v_env_2273_, v_structName_2274_);
lean_dec(v_structName_2274_);
lean_dec_ref(v_env_2273_);
return v_res_2275_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_setStructureResolutionOrder___redArg___lam__0(lean_object* v___x_2276_, lean_object* v___x_2277_, lean_object* v_structName_2278_, lean_object* v_resolutionOrder_2279_, lean_object* v_s_2280_){
_start:
{
lean_object* v___x_2281_; 
v___x_2281_ = l_Lean_PersistentHashMap_insert___redArg(v___x_2276_, v___x_2277_, v_s_2280_, v_structName_2278_, v_resolutionOrder_2279_);
return v___x_2281_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_setStructureResolutionOrder___redArg___lam__1(lean_object* v___f_2282_, lean_object* v_env_2283_){
_start:
{
lean_object* v___x_2284_; lean_object* v_asyncMode_2285_; lean_object* v___x_2286_; uint8_t v___x_2287_; lean_object* v___x_2288_; 
v___x_2284_ = l_Lean_structureResolutionExt;
v_asyncMode_2285_ = lean_ctor_get(v___x_2284_, 2);
v___x_2286_ = lean_box(0);
v___x_2287_ = 1;
v___x_2288_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v___x_2284_, v_env_2283_, v___f_2282_, v_asyncMode_2285_, v___x_2286_, v___x_2287_);
return v___x_2288_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_setStructureResolutionOrder___redArg(lean_object* v_inst_2289_, lean_object* v_structName_2290_, lean_object* v_resolutionOrder_2291_){
_start:
{
lean_object* v_modifyEnv_2292_; lean_object* v___x_2293_; lean_object* v___x_2294_; lean_object* v___f_2295_; lean_object* v___f_2296_; lean_object* v___x_2297_; 
v_modifyEnv_2292_ = lean_ctor_get(v_inst_2289_, 1);
lean_inc(v_modifyEnv_2292_);
lean_dec_ref(v_inst_2289_);
v___x_2293_ = ((lean_object*)(l_Lean_setStructureParents___redArg___closed__0));
v___x_2294_ = ((lean_object*)(l_Lean_setStructureParents___redArg___closed__1));
v___f_2295_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_setStructureResolutionOrder___redArg___lam__0), 5, 4);
lean_closure_set(v___f_2295_, 0, v___x_2293_);
lean_closure_set(v___f_2295_, 1, v___x_2294_);
lean_closure_set(v___f_2295_, 2, v_structName_2290_);
lean_closure_set(v___f_2295_, 3, v_resolutionOrder_2291_);
v___f_2296_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_setStructureResolutionOrder___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2296_, 0, v___f_2295_);
v___x_2297_ = lean_apply_1(v_modifyEnv_2292_, v___f_2296_);
return v___x_2297_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_setStructureResolutionOrder(lean_object* v_m_2298_, lean_object* v_inst_2299_, lean_object* v_structName_2300_, lean_object* v_resolutionOrder_2301_){
_start:
{
lean_object* v___x_2302_; 
v___x_2302_ = l___private_Lean_Structure_0__Lean_setStructureResolutionOrder___redArg(v_inst_2299_, v_structName_2300_, v_resolutionOrder_2301_);
return v___x_2302_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__0(lean_object* v___x_2320_, lean_object* v_resOrders_2321_, lean_object* v___x_2322_, lean_object* v_toPure_2323_, lean_object* v_____s_2324_){
_start:
{
lean_object* v_fst_2325_; lean_object* v___x_2327_; uint8_t v_isShared_2328_; uint8_t v_isSharedCheck_2340_; 
v_fst_2325_ = lean_ctor_get(v_____s_2324_, 0);
v_isSharedCheck_2340_ = !lean_is_exclusive(v_____s_2324_);
if (v_isSharedCheck_2340_ == 0)
{
lean_object* v_unused_2341_; 
v_unused_2341_ = lean_ctor_get(v_____s_2324_, 1);
lean_dec(v_unused_2341_);
v___x_2327_ = v_____s_2324_;
v_isShared_2328_ = v_isSharedCheck_2340_;
goto v_resetjp_2326_;
}
else
{
lean_inc(v_fst_2325_);
lean_dec(v_____s_2324_);
v___x_2327_ = lean_box(0);
v_isShared_2328_ = v_isSharedCheck_2340_;
goto v_resetjp_2326_;
}
v_resetjp_2326_:
{
if (lean_obj_tag(v_fst_2325_) == 0)
{
uint8_t v___x_2329_; lean_object* v___x_2330_; lean_object* v___x_2331_; lean_object* v___x_2332_; lean_object* v___x_2333_; lean_object* v___x_2335_; 
v___x_2329_ = 0;
v___x_2330_ = lean_unsigned_to_nat(0u);
v___x_2331_ = lean_array_get_borrowed(v___x_2320_, v_resOrders_2321_, v___x_2330_);
v___x_2332_ = lean_array_get_borrowed(v___x_2322_, v___x_2331_, v___x_2330_);
v___x_2333_ = lean_box(v___x_2329_);
lean_inc(v___x_2332_);
if (v_isShared_2328_ == 0)
{
lean_ctor_set(v___x_2327_, 1, v___x_2332_);
lean_ctor_set(v___x_2327_, 0, v___x_2333_);
v___x_2335_ = v___x_2327_;
goto v_reusejp_2334_;
}
else
{
lean_object* v_reuseFailAlloc_2337_; 
v_reuseFailAlloc_2337_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2337_, 0, v___x_2333_);
lean_ctor_set(v_reuseFailAlloc_2337_, 1, v___x_2332_);
v___x_2335_ = v_reuseFailAlloc_2337_;
goto v_reusejp_2334_;
}
v_reusejp_2334_:
{
lean_object* v___x_2336_; 
v___x_2336_ = lean_apply_2(v_toPure_2323_, lean_box(0), v___x_2335_);
return v___x_2336_;
}
}
else
{
lean_object* v_val_2338_; lean_object* v___x_2339_; 
lean_del_object(v___x_2327_);
v_val_2338_ = lean_ctor_get(v_fst_2325_, 0);
lean_inc(v_val_2338_);
lean_dec_ref_known(v_fst_2325_, 1);
v___x_2339_ = lean_apply_2(v_toPure_2323_, lean_box(0), v_val_2338_);
return v___x_2339_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__0___boxed(lean_object* v___x_2342_, lean_object* v_resOrders_2343_, lean_object* v___x_2344_, lean_object* v_toPure_2345_, lean_object* v_____s_2346_){
_start:
{
lean_object* v_res_2347_; 
v_res_2347_ = l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__0(v___x_2342_, v_resOrders_2343_, v___x_2344_, v_toPure_2345_, v_____s_2346_);
lean_dec(v___x_2344_);
lean_dec_ref(v_resOrders_2343_);
lean_dec_ref(v___x_2342_);
return v_res_2347_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__1(lean_object* v_toPure_2348_, lean_object* v_____do__lift_2349_){
_start:
{
lean_object* v___x_2350_; 
v___x_2350_ = lean_apply_2(v_toPure_2348_, lean_box(0), v_____do__lift_2349_);
return v___x_2350_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__3(lean_object* v___x_2351_, lean_object* v_toPure_2352_, lean_object* v___x_2353_, lean_object* v_____s_2354_){
_start:
{
lean_object* v_fst_2355_; lean_object* v___x_2357_; uint8_t v_isShared_2358_; uint8_t v_isSharedCheck_2373_; 
v_fst_2355_ = lean_ctor_get(v_____s_2354_, 0);
v_isSharedCheck_2373_ = !lean_is_exclusive(v_____s_2354_);
if (v_isSharedCheck_2373_ == 0)
{
lean_object* v_unused_2374_; 
v_unused_2374_ = lean_ctor_get(v_____s_2354_, 1);
lean_dec(v_unused_2374_);
v___x_2357_ = v_____s_2354_;
v_isShared_2358_ = v_isSharedCheck_2373_;
goto v_resetjp_2356_;
}
else
{
lean_inc(v_fst_2355_);
lean_dec(v_____s_2354_);
v___x_2357_ = lean_box(0);
v_isShared_2358_ = v_isSharedCheck_2373_;
goto v_resetjp_2356_;
}
v_resetjp_2356_:
{
if (lean_obj_tag(v_fst_2355_) == 0)
{
lean_object* v___x_2359_; lean_object* v___x_2360_; 
lean_del_object(v___x_2357_);
v___x_2359_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2359_, 0, v___x_2351_);
v___x_2360_ = lean_apply_2(v_toPure_2352_, lean_box(0), v___x_2359_);
return v___x_2360_;
}
else
{
lean_object* v___x_2362_; 
lean_dec_ref(v___x_2351_);
lean_inc_ref(v_fst_2355_);
if (v_isShared_2358_ == 0)
{
lean_ctor_set(v___x_2357_, 1, v___x_2353_);
v___x_2362_ = v___x_2357_;
goto v_reusejp_2361_;
}
else
{
lean_object* v_reuseFailAlloc_2372_; 
v_reuseFailAlloc_2372_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2372_, 0, v_fst_2355_);
lean_ctor_set(v_reuseFailAlloc_2372_, 1, v___x_2353_);
v___x_2362_ = v_reuseFailAlloc_2372_;
goto v_reusejp_2361_;
}
v_reusejp_2361_:
{
lean_object* v___x_2364_; uint8_t v_isShared_2365_; uint8_t v_isSharedCheck_2370_; 
v_isSharedCheck_2370_ = !lean_is_exclusive(v_fst_2355_);
if (v_isSharedCheck_2370_ == 0)
{
lean_object* v_unused_2371_; 
v_unused_2371_ = lean_ctor_get(v_fst_2355_, 0);
lean_dec(v_unused_2371_);
v___x_2364_ = v_fst_2355_;
v_isShared_2365_ = v_isSharedCheck_2370_;
goto v_resetjp_2363_;
}
else
{
lean_dec(v_fst_2355_);
v___x_2364_ = lean_box(0);
v_isShared_2365_ = v_isSharedCheck_2370_;
goto v_resetjp_2363_;
}
v_resetjp_2363_:
{
lean_object* v___x_2367_; 
if (v_isShared_2365_ == 0)
{
lean_ctor_set_tag(v___x_2364_, 0);
lean_ctor_set(v___x_2364_, 0, v___x_2362_);
v___x_2367_ = v___x_2364_;
goto v_reusejp_2366_;
}
else
{
lean_object* v_reuseFailAlloc_2369_; 
v_reuseFailAlloc_2369_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2369_, 0, v___x_2362_);
v___x_2367_ = v_reuseFailAlloc_2369_;
goto v_reusejp_2366_;
}
v_reusejp_2366_:
{
lean_object* v___x_2368_; 
v___x_2368_ = lean_apply_2(v_toPure_2352_, lean_box(0), v___x_2367_);
return v___x_2368_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__2(lean_object* v_toPure_2375_, lean_object* v_next_2376_, lean_object* v_G_2377_, lean_object* v_____do__lift_2378_){
_start:
{
if (lean_obj_tag(v_____do__lift_2378_) == 0)
{
lean_object* v_a_2379_; lean_object* v___x_2380_; 
lean_dec(v_G_2377_);
v_a_2379_ = lean_ctor_get(v_____do__lift_2378_, 0);
lean_inc(v_a_2379_);
lean_dec_ref_known(v_____do__lift_2378_, 1);
v___x_2380_ = lean_apply_2(v_toPure_2375_, lean_box(0), v_a_2379_);
return v___x_2380_;
}
else
{
lean_object* v_a_2381_; lean_object* v___x_2382_; lean_object* v___x_2383_; lean_object* v___x_2384_; 
lean_dec(v_toPure_2375_);
v_a_2381_ = lean_ctor_get(v_____do__lift_2378_, 0);
lean_inc(v_a_2381_);
lean_dec_ref_known(v_____do__lift_2378_, 1);
v___x_2382_ = lean_unsigned_to_nat(1u);
v___x_2383_ = lean_nat_add(v_next_2376_, v___x_2382_);
v___x_2384_ = lean_apply_4(v_G_2377_, v___x_2383_, v_a_2381_, lean_box(0), lean_box(0));
return v___x_2384_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__2___boxed(lean_object* v_toPure_2385_, lean_object* v_next_2386_, lean_object* v_G_2387_, lean_object* v_____do__lift_2388_){
_start:
{
lean_object* v_res_2389_; 
v_res_2389_ = l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__2(v_toPure_2385_, v_next_2386_, v_G_2387_, v_____do__lift_2388_);
lean_dec(v_next_2386_);
return v_res_2389_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__5(lean_object* v___x_2390_, uint8_t v___x_2391_, lean_object* v_v_2392_){
_start:
{
uint8_t v___x_2393_; 
v___x_2393_ = lean_name_eq(v_v_2392_, v___x_2390_);
if (v___x_2393_ == 0)
{
return v___x_2393_;
}
else
{
return v___x_2391_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__5___boxed(lean_object* v___x_2394_, lean_object* v___x_2395_, lean_object* v_v_2396_){
_start:
{
uint8_t v___x_1576__boxed_2397_; uint8_t v_res_2398_; lean_object* v_r_2399_; 
v___x_1576__boxed_2397_ = lean_unbox(v___x_2395_);
v_res_2398_ = l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__5(v___x_2394_, v___x_1576__boxed_2397_, v_v_2396_);
lean_dec(v_v_2396_);
lean_dec(v___x_2394_);
v_r_2399_ = lean_box(v_res_2398_);
return v_r_2399_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4(uint8_t v___x_2419_, lean_object* v___f_2420_, lean_object* v_resOrder_2421_){
_start:
{
lean_object* v___x_2422_; lean_object* v___x_2423_; lean_object* v___x_2424_; lean_object* v___x_2425_; lean_object* v_array_2426_; lean_object* v_start_2427_; lean_object* v_stop_2428_; uint8_t v___x_2429_; lean_object* v___y_2431_; 
v___x_2422_ = lean_unsigned_to_nat(1u);
v___x_2423_ = lean_array_get_size(v_resOrder_2421_);
v___x_2424_ = l_Array_toSubarray___redArg(v_resOrder_2421_, v___x_2422_, v___x_2423_);
v___x_2425_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__9));
v_array_2426_ = lean_ctor_get(v___x_2424_, 0);
lean_inc_ref(v_array_2426_);
v_start_2427_ = lean_ctor_get(v___x_2424_, 1);
lean_inc(v_start_2427_);
v_stop_2428_ = lean_ctor_get(v___x_2424_, 2);
lean_inc(v_stop_2428_);
lean_dec_ref(v___x_2424_);
v___x_2429_ = lean_nat_dec_lt(v_start_2427_, v_stop_2428_);
if (v___x_2429_ == 0)
{
lean_dec(v_stop_2428_);
lean_dec(v_start_2427_);
lean_dec_ref(v_array_2426_);
lean_dec_ref(v___f_2420_);
return v___x_2419_;
}
else
{
lean_object* v___x_2438_; uint8_t v___x_2439_; 
v___x_2438_ = lean_array_get_size(v_array_2426_);
v___x_2439_ = lean_nat_dec_le(v_stop_2428_, v___x_2438_);
if (v___x_2439_ == 0)
{
lean_dec(v_stop_2428_);
v___y_2431_ = v___x_2438_;
goto v___jp_2430_;
}
else
{
v___y_2431_ = v_stop_2428_;
goto v___jp_2430_;
}
}
v___jp_2430_:
{
uint8_t v___x_2432_; 
v___x_2432_ = lean_nat_dec_lt(v_start_2427_, v___y_2431_);
if (v___x_2432_ == 0)
{
lean_dec(v___y_2431_);
lean_dec(v_start_2427_);
lean_dec_ref(v_array_2426_);
lean_dec_ref(v___f_2420_);
return v___x_2429_;
}
else
{
size_t v___x_2433_; size_t v___x_2434_; lean_object* v___x_2435_; uint8_t v___x_2436_; 
v___x_2433_ = lean_usize_of_nat(v_start_2427_);
lean_dec(v_start_2427_);
v___x_2434_ = lean_usize_of_nat(v___y_2431_);
lean_dec(v___y_2431_);
v___x_2435_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v___x_2425_, v___f_2420_, v_array_2426_, v___x_2433_, v___x_2434_);
v___x_2436_ = lean_unbox(v___x_2435_);
lean_dec(v___x_2435_);
if (v___x_2436_ == 0)
{
return v___x_2432_;
}
else
{
uint8_t v___x_2437_; 
v___x_2437_ = 0;
return v___x_2437_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___boxed(lean_object* v___x_2440_, lean_object* v___f_2441_, lean_object* v_resOrder_2442_){
_start:
{
uint8_t v___x_1621__boxed_2443_; uint8_t v_res_2444_; lean_object* v_r_2445_; 
v___x_1621__boxed_2443_ = lean_unbox(v___x_2440_);
v_res_2444_ = l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4(v___x_1621__boxed_2443_, v___f_2441_, v_resOrder_2442_);
v_r_2445_ = lean_box(v_res_2444_);
return v_r_2445_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__6(lean_object* v___f_2446_, uint8_t v___y_2447_, lean_object* v_v_2448_){
_start:
{
lean_object* v___x_2449_; uint8_t v___x_2450_; 
v___x_2449_ = lean_apply_1(v___f_2446_, v_v_2448_);
v___x_2450_ = lean_unbox(v___x_2449_);
if (v___x_2450_ == 0)
{
return v___y_2447_;
}
else
{
uint8_t v___x_2451_; 
v___x_2451_ = 0;
return v___x_2451_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__6___boxed(lean_object* v___f_2452_, lean_object* v___y_2453_, lean_object* v_v_2454_){
_start:
{
uint8_t v___y_1677__boxed_2455_; uint8_t v_res_2456_; lean_object* v_r_2457_; 
v___y_1677__boxed_2455_ = lean_unbox(v___y_2453_);
v_res_2456_ = l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__6(v___f_2452_, v___y_1677__boxed_2455_, v_v_2454_);
v_r_2457_ = lean_box(v_res_2456_);
return v_r_2457_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__7(lean_object* v___f_2458_, uint8_t v___x_2459_, lean_object* v_v_2460_){
_start:
{
lean_object* v___x_2461_; uint8_t v___x_2462_; 
v___x_2461_ = lean_apply_1(v___f_2458_, v_v_2460_);
v___x_2462_ = lean_unbox(v___x_2461_);
if (v___x_2462_ == 0)
{
return v___x_2459_;
}
else
{
uint8_t v___x_2463_; 
v___x_2463_ = 0;
return v___x_2463_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__7___boxed(lean_object* v___f_2464_, lean_object* v___x_2465_, lean_object* v_v_2466_){
_start:
{
uint8_t v___x_1689__boxed_2467_; uint8_t v_res_2468_; lean_object* v_r_2469_; 
v___x_1689__boxed_2467_ = lean_unbox(v___x_2465_);
v_res_2468_ = l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__7(v___f_2464_, v___x_1689__boxed_2467_, v_v_2466_);
v_r_2469_ = lean_box(v_res_2468_);
return v_r_2469_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__8(lean_object* v___x_2470_, lean_object* v_toPure_2471_, lean_object* v___x_2472_, lean_object* v_resOrders_2473_, lean_object* v___x_2474_, lean_object* v___x_2475_, lean_object* v_toBind_2476_, lean_object* v___f_2477_, lean_object* v___x_2478_, lean_object* v_next_2479_, lean_object* v___x_2480_, lean_object* v_next_2481_, lean_object* v_acc_2482_, lean_object* v_h_2483_, lean_object* v_G_2484_){
_start:
{
uint8_t v___x_2485_; 
v___x_2485_ = lean_nat_dec_lt(v_next_2481_, v___x_2470_);
if (v___x_2485_ == 0)
{
lean_object* v___x_2486_; 
lean_dec(v_G_2484_);
lean_dec(v_next_2481_);
lean_dec_ref(v___x_2478_);
lean_dec(v___f_2477_);
lean_dec(v_toBind_2476_);
lean_dec(v___x_2475_);
lean_dec_ref(v_resOrders_2473_);
lean_dec(v___x_2470_);
v___x_2486_ = lean_apply_2(v_toPure_2471_, lean_box(0), v_acc_2482_);
return v___x_2486_;
}
else
{
lean_object* v___x_2487_; lean_object* v___x_2488_; lean_object* v___x_2489_; lean_object* v___x_2490_; lean_object* v_array_2491_; lean_object* v_start_2492_; lean_object* v_stop_2493_; lean_object* v___f_2494_; lean_object* v___y_2496_; lean_object* v___y_2511_; lean_object* v___y_2512_; lean_object* v___y_2513_; lean_object* v___y_2514_; lean_object* v___y_2515_; lean_object* v___x_2521_; lean_object* v___f_2522_; lean_object* v___x_2523_; lean_object* v___f_2524_; uint8_t v___y_2526_; uint8_t v___x_2538_; 
lean_dec_ref(v_acc_2482_);
v___x_2487_ = lean_array_get_borrowed(v___x_2472_, v_resOrders_2473_, v_next_2481_);
v___x_2488_ = lean_array_get(v___x_2474_, v___x_2487_, v___x_2475_);
lean_inc_n(v_next_2481_, 2);
lean_inc(v___x_2475_);
lean_inc_ref(v_resOrders_2473_);
v___x_2489_ = l_Array_toSubarray___redArg(v_resOrders_2473_, v___x_2475_, v_next_2481_);
v___x_2490_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__9));
v_array_2491_ = lean_ctor_get(v___x_2489_, 0);
lean_inc_ref(v_array_2491_);
v_start_2492_ = lean_ctor_get(v___x_2489_, 1);
lean_inc(v_start_2492_);
v_stop_2493_ = lean_ctor_get(v___x_2489_, 2);
lean_inc(v_stop_2493_);
lean_dec_ref(v___x_2489_);
lean_inc(v_toPure_2471_);
v___f_2494_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__2___boxed), 4, 3);
lean_closure_set(v___f_2494_, 0, v_toPure_2471_);
lean_closure_set(v___f_2494_, 1, v_next_2481_);
lean_closure_set(v___f_2494_, 2, v_G_2484_);
v___x_2521_ = lean_box(v___x_2485_);
lean_inc(v___x_2488_);
v___f_2522_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__5___boxed), 3, 2);
lean_closure_set(v___f_2522_, 0, v___x_2488_);
lean_closure_set(v___f_2522_, 1, v___x_2521_);
v___x_2523_ = lean_box(v___x_2485_);
v___f_2524_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___boxed), 3, 2);
lean_closure_set(v___f_2524_, 0, v___x_2523_);
lean_closure_set(v___f_2524_, 1, v___f_2522_);
v___x_2538_ = lean_nat_dec_lt(v_start_2492_, v_stop_2493_);
if (v___x_2538_ == 0)
{
lean_dec(v_stop_2493_);
lean_dec(v_start_2492_);
lean_dec_ref(v_array_2491_);
v___y_2526_ = v___x_2485_;
goto v___jp_2525_;
}
else
{
lean_object* v___x_2539_; lean_object* v___f_2540_; lean_object* v___y_2542_; lean_object* v___x_2548_; uint8_t v___x_2549_; 
v___x_2539_ = lean_box(v___x_2485_);
lean_inc_ref(v___f_2524_);
v___f_2540_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__7___boxed), 3, 2);
lean_closure_set(v___f_2540_, 0, v___f_2524_);
lean_closure_set(v___f_2540_, 1, v___x_2539_);
v___x_2548_ = lean_array_get_size(v_array_2491_);
v___x_2549_ = lean_nat_dec_le(v_stop_2493_, v___x_2548_);
if (v___x_2549_ == 0)
{
lean_dec(v_stop_2493_);
v___y_2542_ = v___x_2548_;
goto v___jp_2541_;
}
else
{
v___y_2542_ = v_stop_2493_;
goto v___jp_2541_;
}
v___jp_2541_:
{
uint8_t v___x_2543_; 
v___x_2543_ = lean_nat_dec_lt(v_start_2492_, v___y_2542_);
if (v___x_2543_ == 0)
{
lean_dec(v___y_2542_);
lean_dec_ref(v___f_2540_);
lean_dec(v_start_2492_);
lean_dec_ref(v_array_2491_);
v___y_2526_ = v___x_2538_;
goto v___jp_2525_;
}
else
{
size_t v___x_2544_; size_t v___x_2545_; lean_object* v___x_2546_; uint8_t v___x_2547_; 
v___x_2544_ = lean_usize_of_nat(v_start_2492_);
lean_dec(v_start_2492_);
v___x_2545_ = lean_usize_of_nat(v___y_2542_);
lean_dec(v___y_2542_);
v___x_2546_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v___x_2490_, v___f_2540_, v_array_2491_, v___x_2544_, v___x_2545_);
v___x_2547_ = lean_unbox(v___x_2546_);
lean_dec(v___x_2546_);
if (v___x_2547_ == 0)
{
v___y_2526_ = v___x_2543_;
goto v___jp_2525_;
}
else
{
lean_dec_ref(v___f_2524_);
lean_dec(v___x_2488_);
lean_dec(v_next_2481_);
lean_dec(v___x_2475_);
lean_dec_ref(v_resOrders_2473_);
lean_dec(v___x_2470_);
goto v___jp_2499_;
}
}
}
}
v___jp_2495_:
{
lean_object* v___x_2497_; lean_object* v___x_2498_; 
lean_inc(v_toBind_2476_);
v___x_2497_ = lean_apply_4(v_toBind_2476_, lean_box(0), lean_box(0), v___y_2496_, v___f_2477_);
v___x_2498_ = lean_apply_4(v_toBind_2476_, lean_box(0), lean_box(0), v___x_2497_, v___f_2494_);
return v___x_2498_;
}
v___jp_2499_:
{
lean_object* v___x_2500_; lean_object* v___x_2501_; 
v___x_2500_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2500_, 0, v___x_2478_);
v___x_2501_ = lean_apply_2(v_toPure_2471_, lean_box(0), v___x_2500_);
v___y_2496_ = v___x_2501_;
goto v___jp_2495_;
}
v___jp_2502_:
{
uint8_t v___x_2503_; lean_object* v___x_2504_; lean_object* v___x_2505_; lean_object* v___x_2506_; lean_object* v___x_2507_; lean_object* v___x_2508_; lean_object* v___x_2509_; 
v___x_2503_ = lean_nat_dec_eq(v_next_2479_, v___x_2475_);
lean_dec(v___x_2475_);
v___x_2504_ = lean_box(v___x_2503_);
v___x_2505_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2505_, 0, v___x_2504_);
lean_ctor_set(v___x_2505_, 1, v___x_2488_);
v___x_2506_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2506_, 0, v___x_2505_);
v___x_2507_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2507_, 0, v___x_2506_);
lean_ctor_set(v___x_2507_, 1, v___x_2480_);
v___x_2508_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2508_, 0, v___x_2507_);
v___x_2509_ = lean_apply_2(v_toPure_2471_, lean_box(0), v___x_2508_);
v___y_2496_ = v___x_2509_;
goto v___jp_2495_;
}
v___jp_2510_:
{
uint8_t v___x_2516_; 
v___x_2516_ = lean_nat_dec_lt(v___y_2511_, v___y_2515_);
if (v___x_2516_ == 0)
{
lean_dec(v___y_2515_);
lean_dec_ref(v___y_2514_);
lean_dec_ref(v___y_2513_);
lean_dec_ref(v___y_2512_);
lean_dec(v___y_2511_);
lean_dec_ref(v___x_2478_);
goto v___jp_2502_;
}
else
{
size_t v___x_2517_; size_t v___x_2518_; lean_object* v___x_2519_; uint8_t v___x_2520_; 
v___x_2517_ = lean_usize_of_nat(v___y_2511_);
lean_dec(v___y_2511_);
v___x_2518_ = lean_usize_of_nat(v___y_2515_);
lean_dec(v___y_2515_);
v___x_2519_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v___y_2513_, v___y_2514_, v___y_2512_, v___x_2517_, v___x_2518_);
v___x_2520_ = lean_unbox(v___x_2519_);
lean_dec(v___x_2519_);
if (v___x_2520_ == 0)
{
lean_dec_ref(v___x_2478_);
goto v___jp_2502_;
}
else
{
lean_dec(v___x_2488_);
lean_dec(v___x_2475_);
goto v___jp_2499_;
}
}
}
v___jp_2525_:
{
lean_object* v___x_2527_; lean_object* v___x_2528_; lean_object* v___x_2529_; lean_object* v_array_2530_; lean_object* v_start_2531_; lean_object* v_stop_2532_; uint8_t v___x_2533_; 
v___x_2527_ = lean_unsigned_to_nat(1u);
v___x_2528_ = lean_nat_add(v_next_2481_, v___x_2527_);
lean_dec(v_next_2481_);
v___x_2529_ = l_Array_toSubarray___redArg(v_resOrders_2473_, v___x_2528_, v___x_2470_);
v_array_2530_ = lean_ctor_get(v___x_2529_, 0);
lean_inc_ref(v_array_2530_);
v_start_2531_ = lean_ctor_get(v___x_2529_, 1);
lean_inc(v_start_2531_);
v_stop_2532_ = lean_ctor_get(v___x_2529_, 2);
lean_inc(v_stop_2532_);
lean_dec_ref(v___x_2529_);
v___x_2533_ = lean_nat_dec_lt(v_start_2531_, v_stop_2532_);
if (v___x_2533_ == 0)
{
lean_dec(v_stop_2532_);
lean_dec(v_start_2531_);
lean_dec_ref(v_array_2530_);
lean_dec_ref(v___f_2524_);
lean_dec_ref(v___x_2478_);
goto v___jp_2502_;
}
else
{
lean_object* v___x_2534_; lean_object* v___f_2535_; lean_object* v___x_2536_; uint8_t v___x_2537_; 
v___x_2534_ = lean_box(v___y_2526_);
v___f_2535_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__6___boxed), 3, 2);
lean_closure_set(v___f_2535_, 0, v___f_2524_);
lean_closure_set(v___f_2535_, 1, v___x_2534_);
v___x_2536_ = lean_array_get_size(v_array_2530_);
v___x_2537_ = lean_nat_dec_le(v_stop_2532_, v___x_2536_);
if (v___x_2537_ == 0)
{
lean_dec(v_stop_2532_);
v___y_2511_ = v_start_2531_;
v___y_2512_ = v_array_2530_;
v___y_2513_ = v___x_2490_;
v___y_2514_ = v___f_2535_;
v___y_2515_ = v___x_2536_;
goto v___jp_2510_;
}
else
{
v___y_2511_ = v_start_2531_;
v___y_2512_ = v_array_2530_;
v___y_2513_ = v___x_2490_;
v___y_2514_ = v___f_2535_;
v___y_2515_ = v_stop_2532_;
goto v___jp_2510_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__8___boxed(lean_object* v___x_2550_, lean_object* v_toPure_2551_, lean_object* v___x_2552_, lean_object* v_resOrders_2553_, lean_object* v___x_2554_, lean_object* v___x_2555_, lean_object* v_toBind_2556_, lean_object* v___f_2557_, lean_object* v___x_2558_, lean_object* v_next_2559_, lean_object* v___x_2560_, lean_object* v_next_2561_, lean_object* v_acc_2562_, lean_object* v_h_2563_, lean_object* v_G_2564_){
_start:
{
lean_object* v_res_2565_; 
v_res_2565_ = l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__8(v___x_2550_, v_toPure_2551_, v___x_2552_, v_resOrders_2553_, v___x_2554_, v___x_2555_, v_toBind_2556_, v___f_2557_, v___x_2558_, v_next_2559_, v___x_2560_, v_next_2561_, v_acc_2562_, v_h_2563_, v_G_2564_);
lean_dec(v_next_2559_);
lean_dec(v___x_2554_);
lean_dec_ref(v___x_2552_);
return v_res_2565_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__9(lean_object* v___x_2566_, lean_object* v_toPure_2567_, lean_object* v___x_2568_, lean_object* v_resOrders_2569_, lean_object* v___x_2570_, lean_object* v___x_2571_, lean_object* v_toBind_2572_, lean_object* v___f_2573_, lean_object* v___x_2574_, lean_object* v___x_2575_, lean_object* v___f_2576_, lean_object* v___f_2577_, lean_object* v_next_2578_, lean_object* v_acc_2579_, lean_object* v_h_2580_, lean_object* v_G_2581_){
_start:
{
uint8_t v___x_2582_; 
v___x_2582_ = lean_nat_dec_lt(v_next_2578_, v___x_2566_);
if (v___x_2582_ == 0)
{
lean_object* v___x_2583_; 
lean_dec(v_G_2581_);
lean_dec(v_next_2578_);
lean_dec(v___f_2577_);
lean_dec(v___f_2576_);
lean_dec_ref(v___x_2574_);
lean_dec(v___f_2573_);
lean_dec(v_toBind_2572_);
lean_dec(v___x_2571_);
lean_dec(v___x_2570_);
lean_dec_ref(v_resOrders_2569_);
lean_dec_ref(v___x_2568_);
v___x_2583_ = lean_apply_2(v_toPure_2567_, lean_box(0), v_acc_2579_);
return v___x_2583_;
}
else
{
lean_object* v___f_2584_; lean_object* v___x_2585_; lean_object* v___f_2586_; lean_object* v___x_2587_; lean_object* v___x_2588_; lean_object* v___x_2589_; lean_object* v___x_2590_; 
lean_dec_ref(v_acc_2579_);
lean_inc(v_next_2578_);
lean_inc(v_toPure_2567_);
v___f_2584_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__2___boxed), 4, 3);
lean_closure_set(v___f_2584_, 0, v_toPure_2567_);
lean_closure_set(v___f_2584_, 1, v_next_2578_);
lean_closure_set(v___f_2584_, 2, v_G_2581_);
v___x_2585_ = lean_nat_sub(v___x_2566_, v_next_2578_);
lean_inc_ref(v___x_2574_);
lean_inc_n(v_toBind_2572_, 3);
lean_inc(v___x_2571_);
v___f_2586_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__8___boxed), 15, 11);
lean_closure_set(v___f_2586_, 0, v___x_2585_);
lean_closure_set(v___f_2586_, 1, v_toPure_2567_);
lean_closure_set(v___f_2586_, 2, v___x_2568_);
lean_closure_set(v___f_2586_, 3, v_resOrders_2569_);
lean_closure_set(v___f_2586_, 4, v___x_2570_);
lean_closure_set(v___f_2586_, 5, v___x_2571_);
lean_closure_set(v___f_2586_, 6, v_toBind_2572_);
lean_closure_set(v___f_2586_, 7, v___f_2573_);
lean_closure_set(v___f_2586_, 8, v___x_2574_);
lean_closure_set(v___f_2586_, 9, v_next_2578_);
lean_closure_set(v___f_2586_, 10, v___x_2575_);
v___x_2587_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_2586_, v___x_2571_, v___x_2574_, lean_box(0));
v___x_2588_ = lean_apply_4(v_toBind_2572_, lean_box(0), lean_box(0), v___x_2587_, v___f_2576_);
v___x_2589_ = lean_apply_4(v_toBind_2572_, lean_box(0), lean_box(0), v___x_2588_, v___f_2577_);
v___x_2590_ = lean_apply_4(v_toBind_2572_, lean_box(0), lean_box(0), v___x_2589_, v___f_2584_);
return v___x_2590_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__9___boxed(lean_object* v___x_2591_, lean_object* v_toPure_2592_, lean_object* v___x_2593_, lean_object* v_resOrders_2594_, lean_object* v___x_2595_, lean_object* v___x_2596_, lean_object* v_toBind_2597_, lean_object* v___f_2598_, lean_object* v___x_2599_, lean_object* v___x_2600_, lean_object* v___f_2601_, lean_object* v___f_2602_, lean_object* v_next_2603_, lean_object* v_acc_2604_, lean_object* v_h_2605_, lean_object* v_G_2606_){
_start:
{
lean_object* v_res_2607_; 
v_res_2607_ = l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__9(v___x_2591_, v_toPure_2592_, v___x_2593_, v_resOrders_2594_, v___x_2595_, v___x_2596_, v_toBind_2597_, v___f_2598_, v___x_2599_, v___x_2600_, v___f_2601_, v___f_2602_, v_next_2603_, v_acc_2604_, v_h_2605_, v_G_2606_);
lean_dec(v___x_2591_);
return v_res_2607_;
}
}
static lean_object* _init_l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___closed__0(void){
_start:
{
lean_object* v___x_2608_; 
v___x_2608_ = l_Array_instInhabited___redArg();
return v___x_2608_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg(lean_object* v_inst_2612_, lean_object* v_resOrders_2613_){
_start:
{
lean_object* v_toApplicative_2614_; lean_object* v_toBind_2615_; lean_object* v_toPure_2616_; lean_object* v___x_2617_; lean_object* v___x_2618_; lean_object* v___x_2619_; lean_object* v___f_2620_; lean_object* v___f_2621_; lean_object* v___x_2622_; lean_object* v___x_2623_; lean_object* v___x_2624_; lean_object* v___f_2625_; lean_object* v___f_2626_; lean_object* v___x_2627_; lean_object* v___x_2628_; 
v_toApplicative_2614_ = lean_ctor_get(v_inst_2612_, 0);
lean_inc_ref(v_toApplicative_2614_);
v_toBind_2615_ = lean_ctor_get(v_inst_2612_, 1);
lean_inc_n(v_toBind_2615_, 2);
lean_dec_ref(v_inst_2612_);
v_toPure_2616_ = lean_ctor_get(v_toApplicative_2614_, 1);
lean_inc_n(v_toPure_2616_, 4);
lean_dec_ref(v_toApplicative_2614_);
v___x_2617_ = lean_box(0);
v___x_2618_ = lean_obj_once(&l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___closed__0, &l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___closed__0_once, _init_l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___closed__0);
v___x_2619_ = lean_array_get_size(v_resOrders_2613_);
lean_inc_ref(v_resOrders_2613_);
v___f_2620_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_2620_, 0, v___x_2618_);
lean_closure_set(v___f_2620_, 1, v_resOrders_2613_);
lean_closure_set(v___f_2620_, 2, v___x_2617_);
lean_closure_set(v___f_2620_, 3, v_toPure_2616_);
v___f_2621_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2621_, 0, v_toPure_2616_);
v___x_2622_ = lean_unsigned_to_nat(0u);
v___x_2623_ = lean_box(0);
v___x_2624_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___closed__1));
v___f_2625_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__3), 4, 3);
lean_closure_set(v___f_2625_, 0, v___x_2624_);
lean_closure_set(v___f_2625_, 1, v_toPure_2616_);
lean_closure_set(v___f_2625_, 2, v___x_2623_);
lean_inc_ref(v___f_2621_);
v___f_2626_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__9___boxed), 16, 12);
lean_closure_set(v___f_2626_, 0, v___x_2619_);
lean_closure_set(v___f_2626_, 1, v_toPure_2616_);
lean_closure_set(v___f_2626_, 2, v___x_2618_);
lean_closure_set(v___f_2626_, 3, v_resOrders_2613_);
lean_closure_set(v___f_2626_, 4, v___x_2617_);
lean_closure_set(v___f_2626_, 5, v___x_2622_);
lean_closure_set(v___f_2626_, 6, v_toBind_2615_);
lean_closure_set(v___f_2626_, 7, v___f_2621_);
lean_closure_set(v___f_2626_, 8, v___x_2624_);
lean_closure_set(v___f_2626_, 9, v___x_2623_);
lean_closure_set(v___f_2626_, 10, v___f_2625_);
lean_closure_set(v___f_2626_, 11, v___f_2621_);
v___x_2627_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_2626_, v___x_2622_, v___x_2624_, lean_box(0));
v___x_2628_ = lean_apply_4(v_toBind_2615_, lean_box(0), lean_box(0), v___x_2627_, v___f_2620_);
return v___x_2628_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent(lean_object* v_m_2629_, lean_object* v_inst_2630_, lean_object* v_resOrders_2631_){
_start:
{
lean_object* v___x_2632_; 
v___x_2632_ = l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg(v_inst_2630_, v_resOrders_2631_);
return v___x_2632_;
}
}
LEAN_EXPORT lean_object* l_Lean_computeStructureResolutionOrder___redArg___lam__0(lean_object* v_x_2633_){
_start:
{
lean_object* v_structName_2634_; 
v_structName_2634_ = lean_ctor_get(v_x_2633_, 0);
lean_inc(v_structName_2634_);
return v_structName_2634_;
}
}
LEAN_EXPORT lean_object* l_Lean_computeStructureResolutionOrder___redArg___lam__0___boxed(lean_object* v_x_2635_){
_start:
{
lean_object* v_res_2636_; 
v_res_2636_ = l_Lean_computeStructureResolutionOrder___redArg___lam__0(v_x_2635_);
lean_dec_ref(v_x_2635_);
return v_res_2636_;
}
}
LEAN_EXPORT lean_object* l_Lean_computeStructureResolutionOrder___redArg___lam__1(lean_object* v_toPure_2637_, lean_object* v_result_2638_, lean_object* v_____r_2639_){
_start:
{
lean_object* v___x_2640_; 
v___x_2640_ = lean_apply_2(v_toPure_2637_, lean_box(0), v_result_2638_);
return v___x_2640_;
}
}
LEAN_EXPORT lean_object* l_Lean_computeStructureResolutionOrder___redArg___lam__2(lean_object* v_toPure_2641_, lean_object* v_inst_2642_, lean_object* v_structName_2643_, lean_object* v_toBind_2644_, lean_object* v_result_2645_){
_start:
{
lean_object* v_resolutionOrder_2646_; lean_object* v___f_2647_; lean_object* v___x_2648_; lean_object* v___x_2649_; 
v_resolutionOrder_2646_ = lean_ctor_get(v_result_2645_, 0);
lean_inc_ref(v_resolutionOrder_2646_);
v___f_2647_ = lean_alloc_closure((void*)(l_Lean_computeStructureResolutionOrder___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2647_, 0, v_toPure_2641_);
lean_closure_set(v___f_2647_, 1, v_result_2645_);
v___x_2648_ = l___private_Lean_Structure_0__Lean_setStructureResolutionOrder___redArg(v_inst_2642_, v_structName_2643_, v_resolutionOrder_2646_);
v___x_2649_ = lean_apply_4(v_toBind_2644_, lean_box(0), lean_box(0), v___x_2648_, v___f_2647_);
return v___x_2649_;
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__6(lean_object* v_toPure_2650_, lean_object* v_____s_2651_){
_start:
{
lean_object* v_snd_2652_; lean_object* v_fst_2653_; lean_object* v_snd_2654_; lean_object* v___x_2656_; uint8_t v_isShared_2657_; uint8_t v_isSharedCheck_2662_; 
v_snd_2652_ = lean_ctor_get(v_____s_2651_, 1);
lean_inc(v_snd_2652_);
lean_dec_ref(v_____s_2651_);
v_fst_2653_ = lean_ctor_get(v_snd_2652_, 0);
v_snd_2654_ = lean_ctor_get(v_snd_2652_, 1);
v_isSharedCheck_2662_ = !lean_is_exclusive(v_snd_2652_);
if (v_isSharedCheck_2662_ == 0)
{
v___x_2656_ = v_snd_2652_;
v_isShared_2657_ = v_isSharedCheck_2662_;
goto v_resetjp_2655_;
}
else
{
lean_inc(v_snd_2654_);
lean_inc(v_fst_2653_);
lean_dec(v_snd_2652_);
v___x_2656_ = lean_box(0);
v_isShared_2657_ = v_isSharedCheck_2662_;
goto v_resetjp_2655_;
}
v_resetjp_2655_:
{
lean_object* v___x_2659_; 
if (v_isShared_2657_ == 0)
{
v___x_2659_ = v___x_2656_;
goto v_reusejp_2658_;
}
else
{
lean_object* v_reuseFailAlloc_2661_; 
v_reuseFailAlloc_2661_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2661_, 0, v_fst_2653_);
lean_ctor_set(v_reuseFailAlloc_2661_, 1, v_snd_2654_);
v___x_2659_ = v_reuseFailAlloc_2661_;
goto v_reusejp_2658_;
}
v_reusejp_2658_:
{
lean_object* v___x_2660_; 
v___x_2660_ = lean_apply_2(v_toPure_2650_, lean_box(0), v___x_2659_);
return v___x_2660_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__5(lean_object* v_toPure_2663_, lean_object* v_____do__lift_2664_){
_start:
{
if (lean_obj_tag(v_____do__lift_2664_) == 0)
{
lean_object* v_a_2665_; lean_object* v___x_2667_; uint8_t v_isShared_2668_; uint8_t v_isSharedCheck_2673_; 
v_a_2665_ = lean_ctor_get(v_____do__lift_2664_, 0);
v_isSharedCheck_2673_ = !lean_is_exclusive(v_____do__lift_2664_);
if (v_isSharedCheck_2673_ == 0)
{
v___x_2667_ = v_____do__lift_2664_;
v_isShared_2668_ = v_isSharedCheck_2673_;
goto v_resetjp_2666_;
}
else
{
lean_inc(v_a_2665_);
lean_dec(v_____do__lift_2664_);
v___x_2667_ = lean_box(0);
v_isShared_2668_ = v_isSharedCheck_2673_;
goto v_resetjp_2666_;
}
v_resetjp_2666_:
{
lean_object* v___x_2670_; 
if (v_isShared_2668_ == 0)
{
lean_ctor_set_tag(v___x_2667_, 1);
v___x_2670_ = v___x_2667_;
goto v_reusejp_2669_;
}
else
{
lean_object* v_reuseFailAlloc_2672_; 
v_reuseFailAlloc_2672_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2672_, 0, v_a_2665_);
v___x_2670_ = v_reuseFailAlloc_2672_;
goto v_reusejp_2669_;
}
v_reusejp_2669_:
{
lean_object* v___x_2671_; 
v___x_2671_ = lean_apply_2(v_toPure_2663_, lean_box(0), v___x_2670_);
return v___x_2671_;
}
}
}
else
{
lean_object* v_a_2674_; lean_object* v___x_2676_; uint8_t v_isShared_2677_; uint8_t v_isSharedCheck_2682_; 
v_a_2674_ = lean_ctor_get(v_____do__lift_2664_, 0);
v_isSharedCheck_2682_ = !lean_is_exclusive(v_____do__lift_2664_);
if (v_isSharedCheck_2682_ == 0)
{
v___x_2676_ = v_____do__lift_2664_;
v_isShared_2677_ = v_isSharedCheck_2682_;
goto v_resetjp_2675_;
}
else
{
lean_inc(v_a_2674_);
lean_dec(v_____do__lift_2664_);
v___x_2676_ = lean_box(0);
v_isShared_2677_ = v_isSharedCheck_2682_;
goto v_resetjp_2675_;
}
v_resetjp_2675_:
{
lean_object* v___x_2679_; 
if (v_isShared_2677_ == 0)
{
lean_ctor_set_tag(v___x_2676_, 0);
v___x_2679_ = v___x_2676_;
goto v_reusejp_2678_;
}
else
{
lean_object* v_reuseFailAlloc_2681_; 
v_reuseFailAlloc_2681_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2681_, 0, v_a_2674_);
v___x_2679_ = v_reuseFailAlloc_2681_;
goto v_reusejp_2678_;
}
v_reusejp_2678_:
{
lean_object* v___x_2680_; 
v___x_2680_ = lean_apply_2(v_toPure_2663_, lean_box(0), v___x_2679_);
return v___x_2680_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__9(lean_object* v___x_2683_, lean_object* v___f_2684_, lean_object* v_x_2685_){
_start:
{
lean_object* v___x_2686_; lean_object* v___x_2687_; lean_object* v___x_2688_; uint8_t v___x_2689_; 
v___x_2686_ = lean_array_get_size(v_x_2685_);
v___x_2687_ = lean_mk_empty_array_with_capacity(v___x_2683_);
v___x_2688_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__9));
v___x_2689_ = lean_nat_dec_lt(v___x_2683_, v___x_2686_);
if (v___x_2689_ == 0)
{
lean_dec_ref(v_x_2685_);
lean_dec_ref(v___f_2684_);
return v___x_2687_;
}
else
{
size_t v___x_2690_; size_t v___x_2691_; lean_object* v___x_2692_; 
v___x_2690_ = ((size_t)0ULL);
v___x_2691_ = lean_usize_of_nat(v___x_2686_);
v___x_2692_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2688_, v___f_2684_, v_x_2685_, v___x_2690_, v___x_2691_, v___x_2687_);
return v___x_2692_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__9___boxed(lean_object* v___x_2693_, lean_object* v___f_2694_, lean_object* v_x_2695_){
_start:
{
lean_object* v_res_2696_; 
v_res_2696_ = l_Lean_mergeStructureResolutionOrders___redArg___lam__9(v___x_2693_, v___f_2694_, v_x_2695_);
lean_dec(v___x_2693_);
return v_res_2696_;
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__8(lean_object* v_snd_2697_, lean_object* v_x1_2698_, lean_object* v_x2_2699_){
_start:
{
uint8_t v___x_2700_; 
v___x_2700_ = lean_name_eq(v_x2_2699_, v_snd_2697_);
if (v___x_2700_ == 0)
{
lean_object* v___x_2701_; 
v___x_2701_ = lean_array_push(v_x1_2698_, v_x2_2699_);
return v___x_2701_;
}
else
{
lean_dec(v_x2_2699_);
return v_x1_2698_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__8___boxed(lean_object* v_snd_2702_, lean_object* v_x1_2703_, lean_object* v_x2_2704_){
_start:
{
lean_object* v_res_2705_; 
v_res_2705_ = l_Lean_mergeStructureResolutionOrders___redArg___lam__8(v_snd_2702_, v_x1_2703_, v_x2_2704_);
lean_dec(v_snd_2702_);
return v_res_2705_;
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__11(lean_object* v___x_2706_, lean_object* v___f_2707_, lean_object* v_x1_2708_, lean_object* v_x2_2709_){
_start:
{
lean_object* v___x_2710_; lean_object* v___x_2711_; lean_object* v___x_2712_; lean_object* v_array_2713_; lean_object* v_start_2714_; lean_object* v_stop_2715_; lean_object* v___y_2717_; uint8_t v___x_2724_; 
v___x_2710_ = lean_array_get_size(v_x2_2709_);
lean_inc_ref(v_x2_2709_);
v___x_2711_ = l_Array_toSubarray___redArg(v_x2_2709_, v___x_2706_, v___x_2710_);
v___x_2712_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__9));
v_array_2713_ = lean_ctor_get(v___x_2711_, 0);
lean_inc_ref(v_array_2713_);
v_start_2714_ = lean_ctor_get(v___x_2711_, 1);
lean_inc(v_start_2714_);
v_stop_2715_ = lean_ctor_get(v___x_2711_, 2);
lean_inc(v_stop_2715_);
lean_dec_ref(v___x_2711_);
v___x_2724_ = lean_nat_dec_lt(v_start_2714_, v_stop_2715_);
if (v___x_2724_ == 0)
{
lean_dec(v_stop_2715_);
lean_dec(v_start_2714_);
lean_dec_ref(v_array_2713_);
lean_dec_ref(v_x2_2709_);
lean_dec_ref(v___f_2707_);
return v_x1_2708_;
}
else
{
lean_object* v___x_2725_; uint8_t v___x_2726_; 
v___x_2725_ = lean_array_get_size(v_array_2713_);
v___x_2726_ = lean_nat_dec_le(v_stop_2715_, v___x_2725_);
if (v___x_2726_ == 0)
{
lean_dec(v_stop_2715_);
v___y_2717_ = v___x_2725_;
goto v___jp_2716_;
}
else
{
v___y_2717_ = v_stop_2715_;
goto v___jp_2716_;
}
}
v___jp_2716_:
{
uint8_t v___x_2718_; 
v___x_2718_ = lean_nat_dec_lt(v_start_2714_, v___y_2717_);
if (v___x_2718_ == 0)
{
lean_dec(v___y_2717_);
lean_dec(v_start_2714_);
lean_dec_ref(v_array_2713_);
lean_dec_ref(v_x2_2709_);
lean_dec_ref(v___f_2707_);
return v_x1_2708_;
}
else
{
size_t v___x_2719_; size_t v___x_2720_; lean_object* v___x_2721_; uint8_t v___x_2722_; 
v___x_2719_ = lean_usize_of_nat(v_start_2714_);
lean_dec(v_start_2714_);
v___x_2720_ = lean_usize_of_nat(v___y_2717_);
lean_dec(v___y_2717_);
v___x_2721_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v___x_2712_, v___f_2707_, v_array_2713_, v___x_2719_, v___x_2720_);
v___x_2722_ = lean_unbox(v___x_2721_);
lean_dec(v___x_2721_);
if (v___x_2722_ == 0)
{
lean_dec_ref(v_x2_2709_);
return v_x1_2708_;
}
else
{
lean_object* v___x_2723_; 
v___x_2723_ = lean_array_push(v_x1_2708_, v_x2_2709_);
return v___x_2723_;
}
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_mergeStructureResolutionOrders___redArg___lam__10(lean_object* v_snd_2727_, lean_object* v_x_2728_){
_start:
{
uint8_t v___x_2729_; 
v___x_2729_ = lean_name_eq(v_x_2728_, v_snd_2727_);
return v___x_2729_;
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__10___boxed(lean_object* v_snd_2730_, lean_object* v_x_2731_){
_start:
{
uint8_t v_res_2732_; lean_object* v_r_2733_; 
v_res_2732_ = l_Lean_mergeStructureResolutionOrders___redArg___lam__10(v_snd_2730_, v_x_2731_);
lean_dec(v_x_2731_);
lean_dec(v_snd_2730_);
v_r_2733_ = lean_box(v_res_2732_);
return v_r_2733_;
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__12(lean_object* v_toPure_2735_, lean_object* v___x_2736_, lean_object* v_fst_2737_, lean_object* v_fst_2738_, lean_object* v___f_2739_, uint8_t v_relaxed_2740_, lean_object* v___x_2741_, lean_object* v_parentNames_2742_, lean_object* v___f_2743_, lean_object* v_snd_2744_, lean_object* v___f_2745_, lean_object* v___x_2746_, lean_object* v_____x_2747_){
_start:
{
lean_object* v___y_2749_; lean_object* v___y_2750_; lean_object* v___y_2751_; lean_object* v_fst_2756_; lean_object* v_snd_2757_; lean_object* v___f_2758_; lean_object* v___f_2759_; lean_object* v_defects_2761_; lean_object* v___y_2773_; lean_object* v___y_2783_; lean_object* v___y_2784_; lean_object* v___y_2785_; lean_object* v___y_2786_; lean_object* v___y_2787_; lean_object* v___y_2790_; lean_object* v___y_2791_; lean_object* v___y_2792_; lean_object* v___y_2793_; lean_object* v___y_2794_; lean_object* v___y_2797_; uint8_t v___x_2807_; 
v_fst_2756_ = lean_ctor_get(v_____x_2747_, 0);
lean_inc(v_fst_2756_);
v_snd_2757_ = lean_ctor_get(v_____x_2747_, 1);
lean_inc_n(v_snd_2757_, 2);
lean_dec_ref(v_____x_2747_);
v___f_2758_ = lean_alloc_closure((void*)(l_Lean_mergeStructureResolutionOrders___redArg___lam__8___boxed), 3, 1);
lean_closure_set(v___f_2758_, 0, v_snd_2757_);
lean_inc(v___x_2736_);
v___f_2759_ = lean_alloc_closure((void*)(l_Lean_mergeStructureResolutionOrders___redArg___lam__9___boxed), 3, 2);
lean_closure_set(v___f_2759_, 0, v___x_2736_);
lean_closure_set(v___f_2759_, 1, v___f_2758_);
v___x_2807_ = lean_unbox(v_fst_2756_);
lean_dec(v_fst_2756_);
if (v___x_2807_ == 0)
{
if (v_relaxed_2740_ == 0)
{
lean_object* v___x_2808_; lean_object* v___x_2809_; lean_object* v___x_2810_; uint8_t v___x_2811_; 
v___x_2808_ = lean_array_get_size(v_fst_2738_);
v___x_2809_ = lean_mk_empty_array_with_capacity(v___x_2736_);
v___x_2810_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__9));
v___x_2811_ = lean_nat_dec_lt(v___x_2736_, v___x_2808_);
if (v___x_2811_ == 0)
{
v___y_2797_ = v___x_2809_;
goto v___jp_2796_;
}
else
{
lean_object* v___f_2812_; lean_object* v___f_2813_; size_t v___x_2814_; size_t v___x_2815_; lean_object* v___x_2816_; 
lean_inc(v_snd_2757_);
v___f_2812_ = lean_alloc_closure((void*)(l_Lean_mergeStructureResolutionOrders___redArg___lam__10___boxed), 2, 1);
lean_closure_set(v___f_2812_, 0, v_snd_2757_);
lean_inc(v___x_2746_);
v___f_2813_ = lean_alloc_closure((void*)(l_Lean_mergeStructureResolutionOrders___redArg___lam__11), 4, 2);
lean_closure_set(v___f_2813_, 0, v___x_2746_);
lean_closure_set(v___f_2813_, 1, v___f_2812_);
v___x_2814_ = ((size_t)0ULL);
v___x_2815_ = lean_usize_of_nat(v___x_2808_);
lean_inc(v_fst_2738_);
v___x_2816_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2810_, v___f_2813_, v_fst_2738_, v___x_2814_, v___x_2815_, v___x_2809_);
v___y_2797_ = v___x_2816_;
goto v___jp_2796_;
}
}
else
{
lean_dec(v___x_2746_);
lean_dec_ref(v___f_2745_);
lean_dec_ref(v___f_2743_);
lean_dec_ref(v_parentNames_2742_);
lean_dec_ref(v___x_2741_);
v_defects_2761_ = v_snd_2744_;
goto v___jp_2760_;
}
}
else
{
lean_dec(v___x_2746_);
lean_dec_ref(v___f_2745_);
lean_dec_ref(v___f_2743_);
lean_dec_ref(v_parentNames_2742_);
lean_dec_ref(v___x_2741_);
v_defects_2761_ = v_snd_2744_;
goto v___jp_2760_;
}
v___jp_2748_:
{
lean_object* v___x_2752_; lean_object* v___x_2753_; lean_object* v___x_2754_; lean_object* v___x_2755_; 
v___x_2752_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2752_, 0, v___y_2750_);
lean_ctor_set(v___x_2752_, 1, v___y_2749_);
v___x_2753_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2753_, 0, v___y_2751_);
lean_ctor_set(v___x_2753_, 1, v___x_2752_);
v___x_2754_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2754_, 0, v___x_2753_);
v___x_2755_ = lean_apply_2(v_toPure_2735_, lean_box(0), v___x_2754_);
return v___x_2755_;
}
v___jp_2760_:
{
lean_object* v___x_2762_; lean_object* v___x_2763_; size_t v_sz_2764_; size_t v___x_2765_; lean_object* v___x_2766_; lean_object* v___x_2767_; lean_object* v___x_2768_; uint8_t v___x_2769_; 
v___x_2762_ = lean_array_push(v_fst_2737_, v_snd_2757_);
v___x_2763_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__9));
v_sz_2764_ = lean_array_size(v_fst_2738_);
v___x_2765_ = ((size_t)0ULL);
v___x_2766_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2763_, v___f_2759_, v_sz_2764_, v___x_2765_, v_fst_2738_);
v___x_2767_ = lean_array_get_size(v___x_2766_);
v___x_2768_ = lean_mk_empty_array_with_capacity(v___x_2736_);
v___x_2769_ = lean_nat_dec_lt(v___x_2736_, v___x_2767_);
lean_dec(v___x_2736_);
if (v___x_2769_ == 0)
{
lean_dec(v___x_2766_);
lean_dec_ref(v___f_2739_);
v___y_2749_ = v_defects_2761_;
v___y_2750_ = v___x_2762_;
v___y_2751_ = v___x_2768_;
goto v___jp_2748_;
}
else
{
size_t v___x_2770_; lean_object* v___x_2771_; 
v___x_2770_ = lean_usize_of_nat(v___x_2767_);
v___x_2771_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2763_, v___f_2739_, v___x_2766_, v___x_2765_, v___x_2770_, v___x_2768_);
v___y_2749_ = v_defects_2761_;
v___y_2750_ = v___x_2762_;
v___y_2751_ = v___x_2771_;
goto v___jp_2748_;
}
}
v___jp_2772_:
{
lean_object* v___x_2774_; uint8_t v___x_2775_; lean_object* v___x_2776_; size_t v_sz_2777_; size_t v___x_2778_; lean_object* v___x_2779_; lean_object* v___x_2780_; lean_object* v___x_2781_; 
lean_inc_ref(v___x_2741_);
v___x_2774_ = l_Array_eraseReps___redArg(v___x_2741_, v___y_2773_);
lean_inc_n(v_snd_2757_, 2);
v___x_2775_ = l_Array_contains___redArg(v___x_2741_, v_parentNames_2742_, v_snd_2757_);
v___x_2776_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__9));
v_sz_2777_ = lean_array_size(v___x_2774_);
v___x_2778_ = ((size_t)0ULL);
v___x_2779_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2776_, v___f_2743_, v_sz_2777_, v___x_2778_, v___x_2774_);
v___x_2780_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_2780_, 0, v_snd_2757_);
lean_ctor_set(v___x_2780_, 1, v___x_2779_);
lean_ctor_set_uint8(v___x_2780_, sizeof(void*)*2, v___x_2775_);
v___x_2781_ = lean_array_push(v_snd_2744_, v___x_2780_);
v_defects_2761_ = v___x_2781_;
goto v___jp_2760_;
}
v___jp_2782_:
{
lean_object* v___x_2788_; 
lean_inc_ref(v___y_2783_);
v___x_2788_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___y_2783_, v___y_2784_, v___y_2786_, v___y_2785_, v___y_2787_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_2787_);
lean_dec(v___y_2784_);
v___y_2773_ = v___x_2788_;
goto v___jp_2772_;
}
v___jp_2789_:
{
uint8_t v___x_2795_; 
v___x_2795_ = lean_nat_dec_le(v___y_2794_, v___y_2792_);
if (v___x_2795_ == 0)
{
lean_dec(v___y_2792_);
lean_inc(v___y_2794_);
v___y_2783_ = v___y_2790_;
v___y_2784_ = v___y_2791_;
v___y_2785_ = v___y_2794_;
v___y_2786_ = v___y_2793_;
v___y_2787_ = v___y_2794_;
goto v___jp_2782_;
}
else
{
v___y_2783_ = v___y_2790_;
v___y_2784_ = v___y_2791_;
v___y_2785_ = v___y_2794_;
v___y_2786_ = v___y_2793_;
v___y_2787_ = v___y_2792_;
goto v___jp_2782_;
}
}
v___jp_2796_:
{
lean_object* v___x_2798_; size_t v_sz_2799_; size_t v___x_2800_; lean_object* v___x_2801_; lean_object* v___x_2802_; uint8_t v___x_2803_; 
v___x_2798_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__9));
v_sz_2799_ = lean_array_size(v___y_2797_);
v___x_2800_ = ((size_t)0ULL);
v___x_2801_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2798_, v___f_2745_, v_sz_2799_, v___x_2800_, v___y_2797_);
v___x_2802_ = lean_array_get_size(v___x_2801_);
v___x_2803_ = lean_nat_dec_eq(v___x_2802_, v___x_2736_);
if (v___x_2803_ == 0)
{
lean_object* v___x_2804_; lean_object* v___x_2805_; uint8_t v___x_2806_; 
v___x_2804_ = ((lean_object*)(l_Lean_mergeStructureResolutionOrders___redArg___lam__12___closed__0));
v___x_2805_ = lean_nat_sub(v___x_2802_, v___x_2746_);
lean_dec(v___x_2746_);
v___x_2806_ = lean_nat_dec_le(v___x_2736_, v___x_2805_);
if (v___x_2806_ == 0)
{
lean_inc(v___x_2805_);
v___y_2790_ = v___x_2804_;
v___y_2791_ = v___x_2802_;
v___y_2792_ = v___x_2805_;
v___y_2793_ = v___x_2801_;
v___y_2794_ = v___x_2805_;
goto v___jp_2789_;
}
else
{
lean_inc(v___x_2736_);
v___y_2790_ = v___x_2804_;
v___y_2791_ = v___x_2802_;
v___y_2792_ = v___x_2805_;
v___y_2793_ = v___x_2801_;
v___y_2794_ = v___x_2736_;
goto v___jp_2789_;
}
}
else
{
lean_dec(v___x_2746_);
v___y_2773_ = v___x_2801_;
goto v___jp_2772_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__12___boxed(lean_object* v_toPure_2817_, lean_object* v___x_2818_, lean_object* v_fst_2819_, lean_object* v_fst_2820_, lean_object* v___f_2821_, lean_object* v_relaxed_2822_, lean_object* v___x_2823_, lean_object* v_parentNames_2824_, lean_object* v___f_2825_, lean_object* v_snd_2826_, lean_object* v___f_2827_, lean_object* v___x_2828_, lean_object* v_____x_2829_){
_start:
{
uint8_t v_relaxed_boxed_2830_; lean_object* v_res_2831_; 
v_relaxed_boxed_2830_ = lean_unbox(v_relaxed_2822_);
v_res_2831_ = l_Lean_mergeStructureResolutionOrders___redArg___lam__12(v_toPure_2817_, v___x_2818_, v_fst_2819_, v_fst_2820_, v___f_2821_, v_relaxed_boxed_2830_, v___x_2823_, v_parentNames_2824_, v___f_2825_, v_snd_2826_, v___f_2827_, v___x_2828_, v_____x_2829_);
return v_res_2831_;
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__13(lean_object* v___x_2832_, lean_object* v_toPure_2833_, lean_object* v___f_2834_, uint8_t v_relaxed_2835_, lean_object* v___x_2836_, lean_object* v_parentNames_2837_, lean_object* v___f_2838_, lean_object* v___f_2839_, lean_object* v___x_2840_, lean_object* v_inst_2841_, lean_object* v_toBind_2842_, lean_object* v___f_2843_, lean_object* v_b_2844_){
_start:
{
lean_object* v_snd_2845_; lean_object* v_fst_2846_; lean_object* v___x_2848_; uint8_t v_isShared_2849_; uint8_t v_isSharedCheck_2872_; 
v_snd_2845_ = lean_ctor_get(v_b_2844_, 1);
v_fst_2846_ = lean_ctor_get(v_b_2844_, 0);
v_isSharedCheck_2872_ = !lean_is_exclusive(v_b_2844_);
if (v_isSharedCheck_2872_ == 0)
{
v___x_2848_ = v_b_2844_;
v_isShared_2849_ = v_isSharedCheck_2872_;
goto v_resetjp_2847_;
}
else
{
lean_inc(v_snd_2845_);
lean_inc(v_fst_2846_);
lean_dec(v_b_2844_);
v___x_2848_ = lean_box(0);
v_isShared_2849_ = v_isSharedCheck_2872_;
goto v_resetjp_2847_;
}
v_resetjp_2847_:
{
lean_object* v_fst_2850_; lean_object* v_snd_2851_; lean_object* v___x_2853_; uint8_t v_isShared_2854_; uint8_t v_isSharedCheck_2871_; 
v_fst_2850_ = lean_ctor_get(v_snd_2845_, 0);
v_snd_2851_ = lean_ctor_get(v_snd_2845_, 1);
v_isSharedCheck_2871_ = !lean_is_exclusive(v_snd_2845_);
if (v_isSharedCheck_2871_ == 0)
{
v___x_2853_ = v_snd_2845_;
v_isShared_2854_ = v_isSharedCheck_2871_;
goto v_resetjp_2852_;
}
else
{
lean_inc(v_snd_2851_);
lean_inc(v_fst_2850_);
lean_dec(v_snd_2845_);
v___x_2853_ = lean_box(0);
v_isShared_2854_ = v_isSharedCheck_2871_;
goto v_resetjp_2852_;
}
v_resetjp_2852_:
{
lean_object* v___x_2855_; uint8_t v___x_2856_; 
v___x_2855_ = lean_array_get_size(v_fst_2846_);
v___x_2856_ = lean_nat_dec_eq(v___x_2855_, v___x_2832_);
if (v___x_2856_ == 0)
{
lean_object* v___x_2857_; lean_object* v___f_2858_; lean_object* v___x_2859_; lean_object* v___x_2860_; lean_object* v___x_2861_; 
lean_del_object(v___x_2853_);
lean_del_object(v___x_2848_);
v___x_2857_ = lean_box(v_relaxed_2835_);
lean_inc(v_fst_2846_);
v___f_2858_ = lean_alloc_closure((void*)(l_Lean_mergeStructureResolutionOrders___redArg___lam__12___boxed), 13, 12);
lean_closure_set(v___f_2858_, 0, v_toPure_2833_);
lean_closure_set(v___f_2858_, 1, v___x_2832_);
lean_closure_set(v___f_2858_, 2, v_fst_2850_);
lean_closure_set(v___f_2858_, 3, v_fst_2846_);
lean_closure_set(v___f_2858_, 4, v___f_2834_);
lean_closure_set(v___f_2858_, 5, v___x_2857_);
lean_closure_set(v___f_2858_, 6, v___x_2836_);
lean_closure_set(v___f_2858_, 7, v_parentNames_2837_);
lean_closure_set(v___f_2858_, 8, v___f_2838_);
lean_closure_set(v___f_2858_, 9, v_snd_2851_);
lean_closure_set(v___f_2858_, 10, v___f_2839_);
lean_closure_set(v___f_2858_, 11, v___x_2840_);
v___x_2859_ = l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg(v_inst_2841_, v_fst_2846_);
lean_inc(v_toBind_2842_);
v___x_2860_ = lean_apply_4(v_toBind_2842_, lean_box(0), lean_box(0), v___x_2859_, v___f_2858_);
v___x_2861_ = lean_apply_4(v_toBind_2842_, lean_box(0), lean_box(0), v___x_2860_, v___f_2843_);
return v___x_2861_;
}
else
{
lean_object* v___x_2863_; 
lean_dec_ref(v_inst_2841_);
lean_dec(v___x_2840_);
lean_dec_ref(v___f_2839_);
lean_dec_ref(v___f_2838_);
lean_dec_ref(v_parentNames_2837_);
lean_dec_ref(v___x_2836_);
lean_dec_ref(v___f_2834_);
lean_dec(v___x_2832_);
if (v_isShared_2854_ == 0)
{
v___x_2863_ = v___x_2853_;
goto v_reusejp_2862_;
}
else
{
lean_object* v_reuseFailAlloc_2870_; 
v_reuseFailAlloc_2870_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2870_, 0, v_fst_2850_);
lean_ctor_set(v_reuseFailAlloc_2870_, 1, v_snd_2851_);
v___x_2863_ = v_reuseFailAlloc_2870_;
goto v_reusejp_2862_;
}
v_reusejp_2862_:
{
lean_object* v___x_2865_; 
if (v_isShared_2849_ == 0)
{
lean_ctor_set(v___x_2848_, 1, v___x_2863_);
v___x_2865_ = v___x_2848_;
goto v_reusejp_2864_;
}
else
{
lean_object* v_reuseFailAlloc_2869_; 
v_reuseFailAlloc_2869_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2869_, 0, v_fst_2846_);
lean_ctor_set(v_reuseFailAlloc_2869_, 1, v___x_2863_);
v___x_2865_ = v_reuseFailAlloc_2869_;
goto v_reusejp_2864_;
}
v_reusejp_2864_:
{
lean_object* v___x_2866_; lean_object* v___x_2867_; lean_object* v___x_2868_; 
v___x_2866_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2866_, 0, v___x_2865_);
v___x_2867_ = lean_apply_2(v_toPure_2833_, lean_box(0), v___x_2866_);
v___x_2868_ = lean_apply_4(v_toBind_2842_, lean_box(0), lean_box(0), v___x_2867_, v___f_2843_);
return v___x_2868_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__13___boxed(lean_object* v___x_2873_, lean_object* v_toPure_2874_, lean_object* v___f_2875_, lean_object* v_relaxed_2876_, lean_object* v___x_2877_, lean_object* v_parentNames_2878_, lean_object* v___f_2879_, lean_object* v___f_2880_, lean_object* v___x_2881_, lean_object* v_inst_2882_, lean_object* v_toBind_2883_, lean_object* v___f_2884_, lean_object* v_b_2885_){
_start:
{
uint8_t v_relaxed_boxed_2886_; lean_object* v_res_2887_; 
v_relaxed_boxed_2886_ = lean_unbox(v_relaxed_2876_);
v_res_2887_ = l_Lean_mergeStructureResolutionOrders___redArg___lam__13(v___x_2873_, v_toPure_2874_, v___f_2875_, v_relaxed_boxed_2886_, v___x_2877_, v_parentNames_2878_, v___f_2879_, v___f_2880_, v___x_2881_, v_inst_2882_, v_toBind_2883_, v___f_2884_, v_b_2885_);
return v_res_2887_;
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__7(lean_object* v___x_2888_, lean_object* v___x_2889_, lean_object* v_x_2890_){
_start:
{
lean_object* v___x_2891_; 
v___x_2891_ = lean_array_get_borrowed(v___x_2888_, v_x_2890_, v___x_2889_);
lean_inc(v___x_2891_);
return v___x_2891_;
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__7___boxed(lean_object* v___x_2892_, lean_object* v___x_2893_, lean_object* v_x_2894_){
_start:
{
lean_object* v_res_2895_; 
v_res_2895_ = l_Lean_mergeStructureResolutionOrders___redArg___lam__7(v___x_2892_, v___x_2893_, v_x_2894_);
lean_dec_ref(v_x_2894_);
lean_dec(v___x_2893_);
lean_dec(v___x_2892_);
return v_res_2895_;
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__14(lean_object* v___x_2898_, lean_object* v_toPure_2899_, lean_object* v___f_2900_, uint8_t v_relaxed_2901_, lean_object* v___x_2902_, lean_object* v_parentNames_2903_, lean_object* v___f_2904_, lean_object* v_inst_2905_, lean_object* v_toBind_2906_, lean_object* v___f_2907_, lean_object* v_structName_2908_, lean_object* v___f_2909_, lean_object* v___f_2910_, lean_object* v_parentResOrders_2911_){
_start:
{
lean_object* v___x_2912_; lean_object* v___f_2913_; lean_object* v___y_2915_; lean_object* v_j_2926_; lean_object* v_as_2927_; lean_object* v___x_2928_; lean_object* v___x_2929_; lean_object* v___x_2930_; lean_object* v___x_2931_; uint8_t v___x_2932_; 
v___x_2912_ = lean_unsigned_to_nat(0u);
v___f_2913_ = lean_alloc_closure((void*)(l_Lean_mergeStructureResolutionOrders___redArg___lam__7___boxed), 3, 2);
lean_closure_set(v___f_2913_, 0, v___x_2898_);
lean_closure_set(v___f_2913_, 1, v___x_2912_);
v_j_2926_ = lean_array_get_size(v_parentResOrders_2911_);
lean_inc_ref(v_parentNames_2903_);
v_as_2927_ = lean_array_push(v_parentResOrders_2911_, v_parentNames_2903_);
v___x_2928_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop(lean_box(0), v___x_2912_, v_as_2927_, v_j_2926_);
v___x_2929_ = lean_array_get_size(v___x_2928_);
v___x_2930_ = ((lean_object*)(l_Lean_mergeStructureResolutionOrders___redArg___lam__14___closed__0));
v___x_2931_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__9));
v___x_2932_ = lean_nat_dec_lt(v___x_2912_, v___x_2929_);
if (v___x_2932_ == 0)
{
lean_dec_ref(v___x_2928_);
lean_dec_ref(v___f_2910_);
v___y_2915_ = v___x_2930_;
goto v___jp_2914_;
}
else
{
size_t v___x_2933_; size_t v___x_2934_; lean_object* v___x_2935_; 
v___x_2933_ = ((size_t)0ULL);
v___x_2934_ = lean_usize_of_nat(v___x_2929_);
v___x_2935_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2931_, v___f_2910_, v___x_2928_, v___x_2933_, v___x_2934_, v___x_2930_);
v___y_2915_ = v___x_2935_;
goto v___jp_2914_;
}
v___jp_2914_:
{
lean_object* v___x_2916_; lean_object* v___x_2917_; lean_object* v___f_2918_; lean_object* v___x_2919_; lean_object* v_resOrder_2920_; lean_object* v_defects_2921_; lean_object* v___x_2922_; lean_object* v___x_2923_; lean_object* v___x_2924_; lean_object* v___x_2925_; 
v___x_2916_ = lean_unsigned_to_nat(1u);
v___x_2917_ = lean_box(v_relaxed_2901_);
lean_inc(v_toBind_2906_);
lean_inc_ref(v_inst_2905_);
v___f_2918_ = lean_alloc_closure((void*)(l_Lean_mergeStructureResolutionOrders___redArg___lam__13___boxed), 13, 12);
lean_closure_set(v___f_2918_, 0, v___x_2912_);
lean_closure_set(v___f_2918_, 1, v_toPure_2899_);
lean_closure_set(v___f_2918_, 2, v___f_2900_);
lean_closure_set(v___f_2918_, 3, v___x_2917_);
lean_closure_set(v___f_2918_, 4, v___x_2902_);
lean_closure_set(v___f_2918_, 5, v_parentNames_2903_);
lean_closure_set(v___f_2918_, 6, v___f_2904_);
lean_closure_set(v___f_2918_, 7, v___f_2913_);
lean_closure_set(v___f_2918_, 8, v___x_2916_);
lean_closure_set(v___f_2918_, 9, v_inst_2905_);
lean_closure_set(v___f_2918_, 10, v_toBind_2906_);
lean_closure_set(v___f_2918_, 11, v___f_2907_);
v___x_2919_ = lean_mk_empty_array_with_capacity(v___x_2916_);
v_resOrder_2920_ = lean_array_push(v___x_2919_, v_structName_2908_);
v_defects_2921_ = ((lean_object*)(l_Lean_instInhabitedStructureResolutionOrderResult_default___closed__1));
v___x_2922_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2922_, 0, v_resOrder_2920_);
lean_ctor_set(v___x_2922_, 1, v_defects_2921_);
v___x_2923_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2923_, 0, v___y_2915_);
lean_ctor_set(v___x_2923_, 1, v___x_2922_);
v___x_2924_ = l___private_Init_While_0__repeatM_erased___redArg(v_inst_2905_, v___f_2918_, v___x_2923_);
v___x_2925_ = lean_apply_4(v_toBind_2906_, lean_box(0), lean_box(0), v___x_2924_, v___f_2909_);
return v___x_2925_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__14___boxed(lean_object* v___x_2936_, lean_object* v_toPure_2937_, lean_object* v___f_2938_, lean_object* v_relaxed_2939_, lean_object* v___x_2940_, lean_object* v_parentNames_2941_, lean_object* v___f_2942_, lean_object* v_inst_2943_, lean_object* v_toBind_2944_, lean_object* v___f_2945_, lean_object* v_structName_2946_, lean_object* v___f_2947_, lean_object* v___f_2948_, lean_object* v_parentResOrders_2949_){
_start:
{
uint8_t v_relaxed_boxed_2950_; lean_object* v_res_2951_; 
v_relaxed_boxed_2950_ = lean_unbox(v_relaxed_2939_);
v_res_2951_ = l_Lean_mergeStructureResolutionOrders___redArg___lam__14(v___x_2936_, v_toPure_2937_, v___f_2938_, v_relaxed_boxed_2950_, v___x_2940_, v_parentNames_2941_, v___f_2942_, v_inst_2943_, v_toBind_2944_, v___f_2945_, v_structName_2946_, v___f_2947_, v___f_2948_, v_parentResOrders_2949_);
return v_res_2951_;
}
}
LEAN_EXPORT uint8_t l_Lean_mergeStructureResolutionOrders___redArg___lam__0(lean_object* v_x_2952_){
_start:
{
lean_object* v___x_2953_; lean_object* v___x_2954_; uint8_t v___x_2955_; 
v___x_2953_ = lean_array_get_size(v_x_2952_);
v___x_2954_ = lean_unsigned_to_nat(0u);
v___x_2955_ = lean_nat_dec_eq(v___x_2953_, v___x_2954_);
if (v___x_2955_ == 0)
{
uint8_t v___x_2956_; 
v___x_2956_ = 1;
return v___x_2956_;
}
else
{
uint8_t v___x_2957_; 
v___x_2957_ = 0;
return v___x_2957_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__0___boxed(lean_object* v_x_2958_){
_start:
{
uint8_t v_res_2959_; lean_object* v_r_2960_; 
v_res_2959_ = l_Lean_mergeStructureResolutionOrders___redArg___lam__0(v_x_2958_);
lean_dec_ref(v_x_2958_);
v_r_2960_ = lean_box(v_res_2959_);
return v_r_2960_;
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__1(lean_object* v___f_2961_, lean_object* v_x1_2962_, lean_object* v_x2_2963_){
_start:
{
lean_object* v___x_2964_; uint8_t v___x_2965_; 
lean_inc_ref(v_x2_2963_);
v___x_2964_ = lean_apply_1(v___f_2961_, v_x2_2963_);
v___x_2965_ = lean_unbox(v___x_2964_);
if (v___x_2965_ == 0)
{
lean_dec_ref(v_x2_2963_);
return v_x1_2962_;
}
else
{
lean_object* v___x_2966_; 
v___x_2966_ = lean_array_push(v_x1_2962_, v_x2_2963_);
return v___x_2966_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__2(lean_object* v_toPure_2967_, lean_object* v_____do__lift_2968_){
_start:
{
lean_object* v_resolutionOrder_2969_; lean_object* v___x_2970_; 
v_resolutionOrder_2969_ = lean_ctor_get(v_____do__lift_2968_, 0);
lean_inc_ref(v_resolutionOrder_2969_);
lean_dec_ref(v_____do__lift_2968_);
v___x_2970_ = lean_apply_2(v_toPure_2967_, lean_box(0), v_resolutionOrder_2969_);
return v___x_2970_;
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__3(lean_object* v___x_2971_, lean_object* v_parentNames_2972_, lean_object* v_x_2973_){
_start:
{
uint8_t v___x_2974_; lean_object* v___x_2975_; lean_object* v___x_2976_; 
lean_inc(v_x_2973_);
v___x_2974_ = l_Array_contains___redArg(v___x_2971_, v_parentNames_2972_, v_x_2973_);
v___x_2975_ = lean_box(v___x_2974_);
v___x_2976_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2976_, 0, v___x_2975_);
lean_ctor_set(v___x_2976_, 1, v_x_2973_);
return v___x_2976_;
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg(lean_object* v_inst_2981_, lean_object* v_inst_2982_, lean_object* v_structName_2983_, lean_object* v_parentNames_2984_, uint8_t v_relaxed_2985_){
_start:
{
lean_object* v_toApplicative_2986_; lean_object* v_toBind_2987_; lean_object* v_toPure_2988_; lean_object* v___f_2989_; lean_object* v___x_2990_; lean_object* v___f_2991_; lean_object* v___x_2992_; lean_object* v___f_2993_; lean_object* v___f_2994_; lean_object* v___f_2995_; lean_object* v___f_2996_; lean_object* v___x_2997_; lean_object* v___f_2998_; size_t v_sz_2999_; size_t v___x_3000_; lean_object* v___x_3001_; lean_object* v___x_3002_; 
v_toApplicative_2986_ = lean_ctor_get(v_inst_2981_, 0);
v_toBind_2987_ = lean_ctor_get(v_inst_2981_, 1);
lean_inc_n(v_toBind_2987_, 3);
v_toPure_2988_ = lean_ctor_get(v_toApplicative_2986_, 1);
v___f_2989_ = ((lean_object*)(l_Lean_mergeStructureResolutionOrders___redArg___closed__1));
v___x_2990_ = ((lean_object*)(l_Lean_setStructureParents___redArg___closed__0));
lean_inc_ref_n(v_parentNames_2984_, 2);
v___f_2991_ = lean_alloc_closure((void*)(l_Lean_mergeStructureResolutionOrders___redArg___lam__3), 3, 2);
lean_closure_set(v___f_2991_, 0, v___x_2990_);
lean_closure_set(v___f_2991_, 1, v_parentNames_2984_);
v___x_2992_ = lean_box(0);
lean_inc_n(v_toPure_2988_, 4);
v___f_2993_ = lean_alloc_closure((void*)(l_Lean_mergeStructureResolutionOrders___redArg___lam__2), 2, 1);
lean_closure_set(v___f_2993_, 0, v_toPure_2988_);
lean_inc_ref_n(v_inst_2981_, 2);
v___f_2994_ = lean_alloc_closure((void*)(l_Lean_mergeStructureResolutionOrders___redArg___lam__4), 5, 4);
lean_closure_set(v___f_2994_, 0, v_inst_2981_);
lean_closure_set(v___f_2994_, 1, v_inst_2982_);
lean_closure_set(v___f_2994_, 2, v_toBind_2987_);
lean_closure_set(v___f_2994_, 3, v___f_2993_);
v___f_2995_ = lean_alloc_closure((void*)(l_Lean_mergeStructureResolutionOrders___redArg___lam__5), 2, 1);
lean_closure_set(v___f_2995_, 0, v_toPure_2988_);
v___f_2996_ = lean_alloc_closure((void*)(l_Lean_mergeStructureResolutionOrders___redArg___lam__6), 2, 1);
lean_closure_set(v___f_2996_, 0, v_toPure_2988_);
v___x_2997_ = lean_box(v_relaxed_2985_);
v___f_2998_ = lean_alloc_closure((void*)(l_Lean_mergeStructureResolutionOrders___redArg___lam__14___boxed), 14, 13);
lean_closure_set(v___f_2998_, 0, v___x_2992_);
lean_closure_set(v___f_2998_, 1, v_toPure_2988_);
lean_closure_set(v___f_2998_, 2, v___f_2989_);
lean_closure_set(v___f_2998_, 3, v___x_2997_);
lean_closure_set(v___f_2998_, 4, v___x_2990_);
lean_closure_set(v___f_2998_, 5, v_parentNames_2984_);
lean_closure_set(v___f_2998_, 6, v___f_2991_);
lean_closure_set(v___f_2998_, 7, v_inst_2981_);
lean_closure_set(v___f_2998_, 8, v_toBind_2987_);
lean_closure_set(v___f_2998_, 9, v___f_2995_);
lean_closure_set(v___f_2998_, 10, v_structName_2983_);
lean_closure_set(v___f_2998_, 11, v___f_2996_);
lean_closure_set(v___f_2998_, 12, v___f_2989_);
v_sz_2999_ = lean_array_size(v_parentNames_2984_);
v___x_3000_ = ((size_t)0ULL);
v___x_3001_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_2981_, v___f_2994_, v_sz_2999_, v___x_3000_, v_parentNames_2984_);
v___x_3002_ = lean_apply_4(v_toBind_2987_, lean_box(0), lean_box(0), v___x_3001_, v___f_2998_);
return v___x_3002_;
}
}
LEAN_EXPORT lean_object* l_Lean_computeStructureResolutionOrder___redArg___lam__3(lean_object* v_structName_3003_, lean_object* v_toPure_3004_, lean_object* v___f_3005_, lean_object* v_inst_3006_, lean_object* v_inst_3007_, uint8_t v_relaxed_3008_, lean_object* v_toBind_3009_, lean_object* v___f_3010_, lean_object* v_env_3011_){
_start:
{
lean_object* v___x_3012_; 
v___x_3012_ = l___private_Lean_Structure_0__Lean_getStructureResolutionOrder_x3f(v_env_3011_, v_structName_3003_);
if (lean_obj_tag(v___x_3012_) == 1)
{
lean_object* v_val_3013_; lean_object* v___x_3014_; lean_object* v___x_3015_; lean_object* v___x_3016_; 
lean_dec(v___f_3010_);
lean_dec(v_toBind_3009_);
lean_dec_ref(v_inst_3007_);
lean_dec_ref(v_inst_3006_);
lean_dec_ref(v___f_3005_);
lean_dec(v_structName_3003_);
v_val_3013_ = lean_ctor_get(v___x_3012_, 0);
lean_inc(v_val_3013_);
lean_dec_ref_known(v___x_3012_, 1);
v___x_3014_ = ((lean_object*)(l_Lean_instInhabitedStructureResolutionOrderResult_default___closed__1));
v___x_3015_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3015_, 0, v_val_3013_);
lean_ctor_set(v___x_3015_, 1, v___x_3014_);
v___x_3016_ = lean_apply_2(v_toPure_3004_, lean_box(0), v___x_3015_);
return v___x_3016_;
}
else
{
lean_object* v___x_3017_; lean_object* v___x_3018_; size_t v_sz_3019_; size_t v___x_3020_; lean_object* v_parentNames_3021_; lean_object* v___x_3022_; lean_object* v___x_3023_; 
lean_dec(v___x_3012_);
lean_dec(v_toPure_3004_);
lean_inc(v_structName_3003_);
v___x_3017_ = l_Lean_getStructureParentInfo(v_env_3011_, v_structName_3003_);
v___x_3018_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__9));
v_sz_3019_ = lean_array_size(v___x_3017_);
v___x_3020_ = ((size_t)0ULL);
v_parentNames_3021_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_3018_, v___f_3005_, v_sz_3019_, v___x_3020_, v___x_3017_);
v___x_3022_ = l_Lean_mergeStructureResolutionOrders___redArg(v_inst_3006_, v_inst_3007_, v_structName_3003_, v_parentNames_3021_, v_relaxed_3008_);
v___x_3023_ = lean_apply_4(v_toBind_3009_, lean_box(0), lean_box(0), v___x_3022_, v___f_3010_);
return v___x_3023_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_computeStructureResolutionOrder___redArg___lam__3___boxed(lean_object* v_structName_3024_, lean_object* v_toPure_3025_, lean_object* v___f_3026_, lean_object* v_inst_3027_, lean_object* v_inst_3028_, lean_object* v_relaxed_3029_, lean_object* v_toBind_3030_, lean_object* v___f_3031_, lean_object* v_env_3032_){
_start:
{
uint8_t v_relaxed_boxed_3033_; lean_object* v_res_3034_; 
v_relaxed_boxed_3033_ = lean_unbox(v_relaxed_3029_);
v_res_3034_ = l_Lean_computeStructureResolutionOrder___redArg___lam__3(v_structName_3024_, v_toPure_3025_, v___f_3026_, v_inst_3027_, v_inst_3028_, v_relaxed_boxed_3033_, v_toBind_3030_, v___f_3031_, v_env_3032_);
lean_dec_ref(v_env_3032_);
return v_res_3034_;
}
}
LEAN_EXPORT lean_object* l_Lean_computeStructureResolutionOrder___redArg(lean_object* v_inst_3035_, lean_object* v_inst_3036_, lean_object* v_structName_3037_, uint8_t v_relaxed_3038_){
_start:
{
lean_object* v_toApplicative_3039_; lean_object* v_toBind_3040_; lean_object* v_getEnv_3041_; lean_object* v_toPure_3042_; lean_object* v___f_3043_; lean_object* v___f_3044_; lean_object* v___x_3045_; lean_object* v___f_3046_; lean_object* v___x_3047_; 
v_toApplicative_3039_ = lean_ctor_get(v_inst_3035_, 0);
v_toBind_3040_ = lean_ctor_get(v_inst_3035_, 1);
lean_inc_n(v_toBind_3040_, 3);
v_getEnv_3041_ = lean_ctor_get(v_inst_3036_, 0);
lean_inc(v_getEnv_3041_);
v_toPure_3042_ = lean_ctor_get(v_toApplicative_3039_, 1);
lean_inc_n(v_toPure_3042_, 2);
v___f_3043_ = ((lean_object*)(l_Lean_computeStructureResolutionOrder___redArg___closed__0));
lean_inc(v_structName_3037_);
lean_inc_ref(v_inst_3036_);
v___f_3044_ = lean_alloc_closure((void*)(l_Lean_computeStructureResolutionOrder___redArg___lam__2), 5, 4);
lean_closure_set(v___f_3044_, 0, v_toPure_3042_);
lean_closure_set(v___f_3044_, 1, v_inst_3036_);
lean_closure_set(v___f_3044_, 2, v_structName_3037_);
lean_closure_set(v___f_3044_, 3, v_toBind_3040_);
v___x_3045_ = lean_box(v_relaxed_3038_);
v___f_3046_ = lean_alloc_closure((void*)(l_Lean_computeStructureResolutionOrder___redArg___lam__3___boxed), 9, 8);
lean_closure_set(v___f_3046_, 0, v_structName_3037_);
lean_closure_set(v___f_3046_, 1, v_toPure_3042_);
lean_closure_set(v___f_3046_, 2, v___f_3043_);
lean_closure_set(v___f_3046_, 3, v_inst_3035_);
lean_closure_set(v___f_3046_, 4, v_inst_3036_);
lean_closure_set(v___f_3046_, 5, v___x_3045_);
lean_closure_set(v___f_3046_, 6, v_toBind_3040_);
lean_closure_set(v___f_3046_, 7, v___f_3044_);
v___x_3047_ = lean_apply_4(v_toBind_3040_, lean_box(0), lean_box(0), v_getEnv_3041_, v___f_3046_);
return v___x_3047_;
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__4(lean_object* v_inst_3048_, lean_object* v_inst_3049_, lean_object* v_toBind_3050_, lean_object* v___f_3051_, lean_object* v_parentName_3052_){
_start:
{
uint8_t v___x_3053_; lean_object* v___x_3054_; lean_object* v___x_3055_; 
v___x_3053_ = 1;
v___x_3054_ = l_Lean_computeStructureResolutionOrder___redArg(v_inst_3048_, v_inst_3049_, v_parentName_3052_, v___x_3053_);
v___x_3055_ = lean_apply_4(v_toBind_3050_, lean_box(0), lean_box(0), v___x_3054_, v___f_3051_);
return v___x_3055_;
}
}
LEAN_EXPORT lean_object* l_Lean_computeStructureResolutionOrder___redArg___boxed(lean_object* v_inst_3056_, lean_object* v_inst_3057_, lean_object* v_structName_3058_, lean_object* v_relaxed_3059_){
_start:
{
uint8_t v_relaxed_boxed_3060_; lean_object* v_res_3061_; 
v_relaxed_boxed_3060_ = lean_unbox(v_relaxed_3059_);
v_res_3061_ = l_Lean_computeStructureResolutionOrder___redArg(v_inst_3056_, v_inst_3057_, v_structName_3058_, v_relaxed_boxed_3060_);
return v_res_3061_;
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___boxed(lean_object* v_inst_3062_, lean_object* v_inst_3063_, lean_object* v_structName_3064_, lean_object* v_parentNames_3065_, lean_object* v_relaxed_3066_){
_start:
{
uint8_t v_relaxed_boxed_3067_; lean_object* v_res_3068_; 
v_relaxed_boxed_3067_ = lean_unbox(v_relaxed_3066_);
v_res_3068_ = l_Lean_mergeStructureResolutionOrders___redArg(v_inst_3062_, v_inst_3063_, v_structName_3064_, v_parentNames_3065_, v_relaxed_boxed_3067_);
return v_res_3068_;
}
}
LEAN_EXPORT lean_object* l_Lean_computeStructureResolutionOrder(lean_object* v_m_3069_, lean_object* v_inst_3070_, lean_object* v_inst_3071_, lean_object* v_structName_3072_, uint8_t v_relaxed_3073_){
_start:
{
lean_object* v___x_3074_; 
v___x_3074_ = l_Lean_computeStructureResolutionOrder___redArg(v_inst_3070_, v_inst_3071_, v_structName_3072_, v_relaxed_3073_);
return v___x_3074_;
}
}
LEAN_EXPORT lean_object* l_Lean_computeStructureResolutionOrder___boxed(lean_object* v_m_3075_, lean_object* v_inst_3076_, lean_object* v_inst_3077_, lean_object* v_structName_3078_, lean_object* v_relaxed_3079_){
_start:
{
uint8_t v_relaxed_boxed_3080_; lean_object* v_res_3081_; 
v_relaxed_boxed_3080_ = lean_unbox(v_relaxed_3079_);
v_res_3081_ = l_Lean_computeStructureResolutionOrder(v_m_3075_, v_inst_3076_, v_inst_3077_, v_structName_3078_, v_relaxed_boxed_3080_);
return v_res_3081_;
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders(lean_object* v_m_3082_, lean_object* v_inst_3083_, lean_object* v_inst_3084_, lean_object* v_structName_3085_, lean_object* v_parentNames_3086_, uint8_t v_relaxed_3087_){
_start:
{
lean_object* v___x_3088_; 
v___x_3088_ = l_Lean_mergeStructureResolutionOrders___redArg(v_inst_3083_, v_inst_3084_, v_structName_3085_, v_parentNames_3086_, v_relaxed_3087_);
return v___x_3088_;
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___boxed(lean_object* v_m_3089_, lean_object* v_inst_3090_, lean_object* v_inst_3091_, lean_object* v_structName_3092_, lean_object* v_parentNames_3093_, lean_object* v_relaxed_3094_){
_start:
{
uint8_t v_relaxed_boxed_3095_; lean_object* v_res_3096_; 
v_relaxed_boxed_3095_ = lean_unbox(v_relaxed_3094_);
v_res_3096_ = l_Lean_mergeStructureResolutionOrders(v_m_3089_, v_inst_3090_, v_inst_3091_, v_structName_3092_, v_parentNames_3093_, v_relaxed_boxed_3095_);
return v_res_3096_;
}
}
LEAN_EXPORT lean_object* l_Lean_getStructureResolutionOrder___redArg___lam__0(lean_object* v_x_3097_){
_start:
{
lean_object* v_resolutionOrder_3098_; 
v_resolutionOrder_3098_ = lean_ctor_get(v_x_3097_, 0);
lean_inc_ref(v_resolutionOrder_3098_);
return v_resolutionOrder_3098_;
}
}
LEAN_EXPORT lean_object* l_Lean_getStructureResolutionOrder___redArg___lam__0___boxed(lean_object* v_x_3099_){
_start:
{
lean_object* v_res_3100_; 
v_res_3100_ = l_Lean_getStructureResolutionOrder___redArg___lam__0(v_x_3099_);
lean_dec_ref(v_x_3099_);
return v_res_3100_;
}
}
LEAN_EXPORT lean_object* l_Lean_getStructureResolutionOrder___redArg(lean_object* v_inst_3102_, lean_object* v_inst_3103_, lean_object* v_structName_3104_){
_start:
{
lean_object* v_toApplicative_3105_; lean_object* v_toFunctor_3106_; lean_object* v_map_3107_; lean_object* v___f_3108_; uint8_t v___x_3109_; lean_object* v___x_3110_; lean_object* v___x_3111_; 
v_toApplicative_3105_ = lean_ctor_get(v_inst_3102_, 0);
v_toFunctor_3106_ = lean_ctor_get(v_toApplicative_3105_, 0);
v_map_3107_ = lean_ctor_get(v_toFunctor_3106_, 0);
lean_inc(v_map_3107_);
v___f_3108_ = ((lean_object*)(l_Lean_getStructureResolutionOrder___redArg___closed__0));
v___x_3109_ = 1;
v___x_3110_ = l_Lean_computeStructureResolutionOrder___redArg(v_inst_3102_, v_inst_3103_, v_structName_3104_, v___x_3109_);
v___x_3111_ = lean_apply_4(v_map_3107_, lean_box(0), lean_box(0), v___f_3108_, v___x_3110_);
return v___x_3111_;
}
}
LEAN_EXPORT lean_object* l_Lean_getStructureResolutionOrder(lean_object* v_m_3112_, lean_object* v_inst_3113_, lean_object* v_inst_3114_, lean_object* v_structName_3115_){
_start:
{
lean_object* v___x_3116_; 
v___x_3116_ = l_Lean_getStructureResolutionOrder___redArg(v_inst_3113_, v_inst_3114_, v_structName_3115_);
return v___x_3116_;
}
}
LEAN_EXPORT lean_object* l_Lean_getAllParentStructures___redArg___lam__0(lean_object* v___x_3117_, lean_object* v_structName_3118_, lean_object* v_x_3119_){
_start:
{
lean_object* v___x_3120_; 
v___x_3120_ = l_Array_erase___redArg(v___x_3117_, v_x_3119_, v_structName_3118_);
return v___x_3120_;
}
}
LEAN_EXPORT lean_object* l_Lean_getAllParentStructures___redArg(lean_object* v_inst_3121_, lean_object* v_inst_3122_, lean_object* v_structName_3123_){
_start:
{
lean_object* v_toApplicative_3124_; lean_object* v_toFunctor_3125_; lean_object* v_map_3126_; lean_object* v___x_3127_; lean_object* v___f_3128_; lean_object* v___x_3129_; lean_object* v___x_3130_; 
v_toApplicative_3124_ = lean_ctor_get(v_inst_3121_, 0);
v_toFunctor_3125_ = lean_ctor_get(v_toApplicative_3124_, 0);
v_map_3126_ = lean_ctor_get(v_toFunctor_3125_, 0);
lean_inc(v_map_3126_);
v___x_3127_ = ((lean_object*)(l_Lean_setStructureParents___redArg___closed__0));
lean_inc(v_structName_3123_);
v___f_3128_ = lean_alloc_closure((void*)(l_Lean_getAllParentStructures___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3128_, 0, v___x_3127_);
lean_closure_set(v___f_3128_, 1, v_structName_3123_);
v___x_3129_ = l_Lean_getStructureResolutionOrder___redArg(v_inst_3121_, v_inst_3122_, v_structName_3123_);
v___x_3130_ = lean_apply_4(v_map_3126_, lean_box(0), lean_box(0), v___f_3128_, v___x_3129_);
return v___x_3130_;
}
}
LEAN_EXPORT lean_object* l_Lean_getAllParentStructures(lean_object* v_m_3131_, lean_object* v_inst_3132_, lean_object* v_inst_3133_, lean_object* v_structName_3134_){
_start:
{
lean_object* v___x_3135_; 
v___x_3135_ = l_Lean_getAllParentStructures___redArg(v_inst_3132_, v_inst_3133_, v_structName_3134_);
return v___x_3135_;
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
