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
lean_object* lean_usize_to_nat(size_t);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
uint8_t l_Lean_Name_quickLt(lean_object*, lean_object*);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_mul(size_t, size_t);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_registerPersistentEnvExtensionUnsafe___redArg(lean_object*);
lean_object* l_Lean_instInhabitedPersistentEnvExtensionState___redArg(lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_PersistentEnvExtension_getModuleEntries___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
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
struct lean_results_1 l_Lean_registerEnvExtension___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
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
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__7___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0___redArg___lam__0, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0___redArg___closed__0_value;
static const lean_array_object l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0___redArg___closed__1 = (const lean_object*)&l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Structure_0__Lean_initFn___lam__1___closed__0_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_StructureInfo_lt___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__1___closed__0_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Structure_0__Lean_initFn___lam__1___closed__0_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__1_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__1_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__2_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__2_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__4_spec__6_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__4_spec__6___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__4___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__4___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__4___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__4_spec__7___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__4_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__3_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Structure_0__Lean_initFn___lam__4_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__4_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Structure_0__Lean_initFn___lam__5_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__4_spec__7(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__4_spec__6_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerStructure_spec__2___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerStructure_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_registerStructure_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_registerStructure_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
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
static const lean_closure_object l_Lean_registerStructure___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_StructureFieldInfo_lt___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_registerStructure___closed__3 = (const lean_object*)&l_Lean_registerStructure___closed__3_value;
static const lean_string_object l_Lean_registerStructure___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Lean.Structure"};
static const lean_object* l_Lean_registerStructure___closed__4 = (const lean_object*)&l_Lean_registerStructure___closed__4_value;
static const lean_string_object l_Lean_registerStructure___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Lean.registerStructure"};
static const lean_object* l_Lean_registerStructure___closed__5 = (const lean_object*)&l_Lean_registerStructure___closed__5_value;
static const lean_string_object l_Lean_registerStructure___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "structure `"};
static const lean_object* l_Lean_registerStructure___closed__6 = (const lean_object*)&l_Lean_registerStructure___closed__6_value;
static const lean_string_object l_Lean_registerStructure___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "` is already registered"};
static const lean_object* l_Lean_registerStructure___closed__7 = (const lean_object*)&l_Lean_registerStructure___closed__7_value;
LEAN_EXPORT lean_object* l_Lean_registerStructure(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerStructure_spec__2(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerStructure_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Structure_0__Lean_initFn___lam__0_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__0_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Structure_0__Lean_initFn___closed__0_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Structure_0__Lean_initFn___closed__0_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Structure_0__Lean_initFn___closed__1_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "structureResolutionExt"};
static const lean_object* l___private_Lean_Structure_0__Lean_initFn___closed__1_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Structure_0__Lean_initFn___closed__1_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Structure_0__Lean_initFn___closed__2_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Structure_0__Lean_initFn___closed__3_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Structure_0__Lean_initFn___closed__2_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Structure_0__Lean_initFn___closed__2_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Structure_0__Lean_initFn___closed__1_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(237, 224, 121, 249, 250, 207, 252, 156)}};
static const lean_object* l___private_Lean_Structure_0__Lean_initFn___closed__2_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Structure_0__Lean_initFn___closed__2_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2_();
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
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__8___redArg(lean_object* v_f_285_, lean_object* v_keys_286_, lean_object* v_vals_287_, lean_object* v_i_288_, lean_object* v_acc_289_){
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
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__8___redArg___boxed(lean_object* v_f_298_, lean_object* v_keys_299_, lean_object* v_vals_300_, lean_object* v_i_301_, lean_object* v_acc_302_){
_start:
{
lean_object* v_res_303_; 
v_res_303_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__8___redArg(v_f_298_, v_keys_299_, v_vals_300_, v_i_301_, v_acc_302_);
lean_dec_ref(v_vals_300_);
lean_dec_ref(v_keys_299_);
return v_res_303_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__7___redArg(lean_object* v_f_304_, lean_object* v_as_305_, size_t v_i_306_, size_t v_stop_307_, lean_object* v_b_308_){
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
case 2:
{
v___y_310_ = v_b_308_;
goto v___jp_309_;
}
default: LEAN_UNREACHABLE();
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
v___x_330_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__7___redArg(v_f_321_, v_es_324_, v___x_328_, v___x_329_, v_x_323_);
return v___x_330_;
}
}
else
{
lean_object* v_ks_331_; lean_object* v_vs_332_; lean_object* v___x_333_; lean_object* v___x_334_; 
v_ks_331_ = lean_ctor_get(v_x_322_, 0);
v_vs_332_ = lean_ctor_get(v_x_322_, 1);
v___x_333_ = lean_unsigned_to_nat(0u);
v___x_334_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__8___redArg(v_f_321_, v_ks_331_, v_vs_332_, v___x_333_, v_x_323_);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__7___redArg___boxed(lean_object* v_f_339_, lean_object* v_as_340_, lean_object* v_i_341_, lean_object* v_stop_342_, lean_object* v_b_343_){
_start:
{
size_t v_i_boxed_344_; size_t v_stop_boxed_345_; lean_object* v_res_346_; 
v_i_boxed_344_ = lean_unbox_usize(v_i_341_);
lean_dec(v_i_341_);
v_stop_boxed_345_ = lean_unbox_usize(v_stop_342_);
lean_dec(v_stop_342_);
v_res_346_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__7___redArg(v_f_339_, v_as_340_, v_i_boxed_344_, v_stop_boxed_345_, v_b_343_);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2___redArg(lean_object* v_as_370_, size_t v_lo_371_, size_t v_hi_372_, size_t v_i_373_, size_t v_k_374_){
_start:
{
lean_object* v___y_376_; uint8_t v___x_388_; 
v___x_388_ = lean_usize_dec_lt(v_k_374_, v_hi_372_);
if (v___x_388_ == 0)
{
uint8_t v___x_389_; 
v___x_389_ = lean_usize_dec_eq(v_lo_371_, v_hi_372_);
if (v___x_389_ == 0)
{
lean_object* v_as_390_; uint8_t v___x_391_; 
v_as_390_ = lean_array_uswap(v_as_370_, v_i_373_, v_hi_372_);
v___x_391_ = lean_usize_dec_le(v_hi_372_, v_i_373_);
if (v___x_391_ == 0)
{
lean_object* v___x_392_; size_t v___x_393_; size_t v___x_394_; 
v___x_392_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2___redArg(v_as_390_, v_lo_371_, v_i_373_, v_lo_371_, v_lo_371_);
v___x_393_ = ((size_t)1ULL);
v___x_394_ = lean_usize_add(v_i_373_, v___x_393_);
v_as_370_ = v___x_392_;
v_lo_371_ = v___x_394_;
v_i_373_ = v___x_394_;
v_k_374_ = v___x_394_;
goto _start;
}
else
{
return v_as_390_;
}
}
else
{
return v_as_370_;
}
}
else
{
uint8_t v___x_396_; 
v___x_396_ = lean_usize_dec_eq(v_k_374_, v_lo_371_);
if (v___x_396_ == 0)
{
v___y_376_ = v_as_370_;
goto v___jp_375_;
}
else
{
size_t v___x_397_; size_t v___x_398_; size_t v___x_399_; size_t v_mid_400_; lean_object* v___y_402_; lean_object* v___y_408_; lean_object* v___x_413_; lean_object* v___x_414_; uint8_t v___x_415_; 
v___x_397_ = lean_usize_sub(v_hi_372_, v_lo_371_);
v___x_398_ = ((size_t)1ULL);
v___x_399_ = lean_usize_shift_right(v___x_397_, v___x_398_);
v_mid_400_ = lean_usize_add(v_lo_371_, v___x_399_);
v___x_413_ = lean_array_uget_borrowed(v_as_370_, v_mid_400_);
v___x_414_ = lean_array_uget_borrowed(v_as_370_, v_lo_371_);
v___x_415_ = l_Lean_StructureInfo_lt(v___x_413_, v___x_414_);
if (v___x_415_ == 0)
{
v___y_408_ = v_as_370_;
goto v___jp_407_;
}
else
{
lean_object* v___x_416_; 
v___x_416_ = lean_array_uswap(v_as_370_, v_lo_371_, v_mid_400_);
v___y_408_ = v___x_416_;
goto v___jp_407_;
}
v___jp_401_:
{
lean_object* v___x_403_; lean_object* v___x_404_; uint8_t v___x_405_; 
v___x_403_ = lean_array_uget_borrowed(v___y_402_, v_mid_400_);
v___x_404_ = lean_array_uget_borrowed(v___y_402_, v_hi_372_);
v___x_405_ = l_Lean_StructureInfo_lt(v___x_403_, v___x_404_);
if (v___x_405_ == 0)
{
v___y_376_ = v___y_402_;
goto v___jp_375_;
}
else
{
lean_object* v___x_406_; 
v___x_406_ = lean_array_uswap(v___y_402_, v_mid_400_, v_hi_372_);
v___y_376_ = v___x_406_;
goto v___jp_375_;
}
}
v___jp_407_:
{
lean_object* v___x_409_; lean_object* v___x_410_; uint8_t v___x_411_; 
v___x_409_ = lean_array_uget_borrowed(v___y_408_, v_hi_372_);
v___x_410_ = lean_array_uget_borrowed(v___y_408_, v_lo_371_);
v___x_411_ = l_Lean_StructureInfo_lt(v___x_409_, v___x_410_);
if (v___x_411_ == 0)
{
v___y_402_ = v___y_408_;
goto v___jp_401_;
}
else
{
lean_object* v___x_412_; 
v___x_412_ = lean_array_uswap(v___y_408_, v_lo_371_, v_hi_372_);
v___y_402_ = v___x_412_;
goto v___jp_401_;
}
}
}
}
v___jp_375_:
{
lean_object* v___x_377_; lean_object* v___x_378_; uint8_t v___x_379_; 
v___x_377_ = lean_array_uget_borrowed(v___y_376_, v_k_374_);
v___x_378_ = lean_array_uget_borrowed(v___y_376_, v_hi_372_);
v___x_379_ = l_Lean_StructureInfo_lt(v___x_377_, v___x_378_);
if (v___x_379_ == 0)
{
size_t v___x_380_; size_t v___x_381_; 
v___x_380_ = ((size_t)1ULL);
v___x_381_ = lean_usize_add(v_k_374_, v___x_380_);
v_as_370_ = v___y_376_;
v_k_374_ = v___x_381_;
goto _start;
}
else
{
lean_object* v___x_383_; size_t v___x_384_; size_t v___x_385_; size_t v___x_386_; 
v___x_383_ = lean_array_uswap(v___y_376_, v_i_373_, v_k_374_);
v___x_384_ = ((size_t)1ULL);
v___x_385_ = lean_usize_add(v_i_373_, v___x_384_);
v___x_386_ = lean_usize_add(v_k_374_, v___x_384_);
v_as_370_ = v___x_383_;
v_i_373_ = v___x_385_;
v_k_374_ = v___x_386_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2___redArg___boxed(lean_object* v_as_417_, lean_object* v_lo_418_, lean_object* v_hi_419_, lean_object* v_i_420_, lean_object* v_k_421_){
_start:
{
size_t v_lo_boxed_422_; size_t v_hi_boxed_423_; size_t v_i_boxed_424_; size_t v_k_boxed_425_; lean_object* v_res_426_; 
v_lo_boxed_422_ = lean_unbox_usize(v_lo_418_);
lean_dec(v_lo_418_);
v_hi_boxed_423_ = lean_unbox_usize(v_hi_419_);
lean_dec(v_hi_419_);
v_i_boxed_424_ = lean_unbox_usize(v_i_420_);
lean_dec(v_i_420_);
v_k_boxed_425_ = lean_unbox_usize(v_k_421_);
lean_dec(v_k_421_);
v_res_426_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2___redArg(v_as_417_, v_lo_boxed_422_, v_hi_boxed_423_, v_i_boxed_424_, v_k_boxed_425_);
return v_res_426_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__1_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(lean_object* v___x_428_, lean_object* v_x_429_, lean_object* v_s_430_){
_start:
{
lean_object* v_snd_431_; lean_object* v___x_432_; size_t v_sz_433_; size_t v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; uint8_t v___x_437_; 
v_snd_431_ = lean_ctor_get(v_s_430_, 1);
v___x_432_ = l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0___redArg(v_snd_431_);
v_sz_433_ = lean_array_size(v___x_432_);
v___x_434_ = ((size_t)0ULL);
v___x_435_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__1(v_sz_433_, v___x_434_, v___x_432_);
v___x_436_ = lean_array_get_size(v___x_435_);
v___x_437_ = lean_nat_dec_eq(v___x_436_, v___x_428_);
if (v___x_437_ == 0)
{
lean_object* v___x_438_; lean_object* v___y_440_; lean_object* v___y_441_; lean_object* v___x_451_; lean_object* v___x_452_; lean_object* v___y_454_; uint8_t v___x_456_; 
v___x_438_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_initFn___lam__1___closed__0_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_));
v___x_451_ = lean_unsigned_to_nat(1u);
v___x_452_ = lean_nat_sub(v___x_436_, v___x_451_);
v___x_456_ = lean_nat_dec_le(v___x_428_, v___x_452_);
if (v___x_456_ == 0)
{
lean_dec(v___x_428_);
lean_inc(v___x_452_);
v___y_454_ = v___x_452_;
goto v___jp_453_;
}
else
{
v___y_454_ = v___x_428_;
goto v___jp_453_;
}
v___jp_439_:
{
size_t v___x_442_; lean_object* v___x_443_; uint8_t v___x_444_; 
v___x_442_ = lean_usize_of_nat(v___x_436_);
v___x_443_ = lean_usize_to_nat(v___x_442_);
v___x_444_ = lean_nat_dec_eq(v___x_443_, v___x_436_);
lean_dec(v___x_443_);
if (v___x_444_ == 0)
{
lean_object* v___x_445_; lean_object* v___x_446_; 
v___x_445_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___x_438_, v___x_436_, v___x_435_, v___y_440_, v___y_441_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_441_);
lean_inc_ref_n(v___x_445_, 2);
v___x_446_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_446_, 0, v___x_445_);
lean_ctor_set(v___x_446_, 1, v___x_445_);
lean_ctor_set(v___x_446_, 2, v___x_445_);
return v___x_446_;
}
else
{
size_t v_lo_447_; size_t v_hi_448_; lean_object* v___x_449_; lean_object* v___x_450_; 
v_lo_447_ = lean_usize_of_nat(v___y_440_);
lean_dec(v___y_440_);
v_hi_448_ = lean_usize_of_nat(v___y_441_);
lean_dec(v___y_441_);
v___x_449_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2___redArg(v___x_435_, v_lo_447_, v_hi_448_, v_lo_447_, v_lo_447_);
lean_inc_ref_n(v___x_449_, 2);
v___x_450_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_450_, 0, v___x_449_);
lean_ctor_set(v___x_450_, 1, v___x_449_);
lean_ctor_set(v___x_450_, 2, v___x_449_);
return v___x_450_;
}
}
v___jp_453_:
{
uint8_t v___x_455_; 
v___x_455_ = lean_nat_dec_le(v___y_454_, v___x_452_);
if (v___x_455_ == 0)
{
lean_dec(v___x_452_);
lean_inc(v___y_454_);
v___y_440_ = v___y_454_;
v___y_441_ = v___y_454_;
goto v___jp_439_;
}
else
{
v___y_440_ = v___y_454_;
v___y_441_ = v___x_452_;
goto v___jp_439_;
}
}
}
else
{
lean_object* v___x_457_; 
lean_dec(v___x_428_);
lean_inc_ref_n(v___x_435_, 2);
v___x_457_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_457_, 0, v___x_435_);
lean_ctor_set(v___x_457_, 1, v___x_435_);
lean_ctor_set(v___x_457_, 2, v___x_435_);
return v___x_457_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__1_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2____boxed(lean_object* v___x_458_, lean_object* v_x_459_, lean_object* v_s_460_){
_start:
{
lean_object* v_res_461_; 
v_res_461_ = l___private_Lean_Structure_0__Lean_initFn___lam__1_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(v___x_458_, v_x_459_, v_s_460_);
lean_dec_ref(v_s_460_);
lean_dec_ref(v_x_459_);
return v_res_461_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__2_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(lean_object* v___x_462_, lean_object* v_x_463_){
_start:
{
lean_object* v_snd_464_; lean_object* v___x_465_; size_t v_sz_466_; size_t v___x_467_; lean_object* v___x_468_; lean_object* v___x_469_; uint8_t v___x_470_; 
v_snd_464_ = lean_ctor_get(v_x_463_, 1);
v___x_465_ = l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0___redArg(v_snd_464_);
v_sz_466_ = lean_array_size(v___x_465_);
v___x_467_ = ((size_t)0ULL);
v___x_468_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__1(v_sz_466_, v___x_467_, v___x_465_);
v___x_469_ = lean_array_get_size(v___x_468_);
v___x_470_ = lean_nat_dec_eq(v___x_469_, v___x_462_);
if (v___x_470_ == 0)
{
lean_object* v___x_471_; lean_object* v___y_473_; lean_object* v___y_474_; lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___y_485_; uint8_t v___x_487_; 
v___x_471_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_initFn___lam__1___closed__0_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_));
v___x_482_ = lean_unsigned_to_nat(1u);
v___x_483_ = lean_nat_sub(v___x_469_, v___x_482_);
v___x_487_ = lean_nat_dec_le(v___x_462_, v___x_483_);
if (v___x_487_ == 0)
{
lean_dec(v___x_462_);
lean_inc(v___x_483_);
v___y_485_ = v___x_483_;
goto v___jp_484_;
}
else
{
v___y_485_ = v___x_462_;
goto v___jp_484_;
}
v___jp_472_:
{
size_t v___x_475_; lean_object* v___x_476_; uint8_t v___x_477_; 
v___x_475_ = lean_usize_of_nat(v___x_469_);
v___x_476_ = lean_usize_to_nat(v___x_475_);
v___x_477_ = lean_nat_dec_eq(v___x_476_, v___x_469_);
lean_dec(v___x_476_);
if (v___x_477_ == 0)
{
lean_object* v___x_478_; 
v___x_478_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___x_471_, v___x_469_, v___x_468_, v___y_473_, v___y_474_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_474_);
return v___x_478_;
}
else
{
size_t v_lo_479_; size_t v_hi_480_; lean_object* v___x_481_; 
v_lo_479_ = lean_usize_of_nat(v___y_473_);
lean_dec(v___y_473_);
v_hi_480_ = lean_usize_of_nat(v___y_474_);
lean_dec(v___y_474_);
v___x_481_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2___redArg(v___x_468_, v_lo_479_, v_hi_480_, v_lo_479_, v_lo_479_);
return v___x_481_;
}
}
v___jp_484_:
{
uint8_t v___x_486_; 
v___x_486_ = lean_nat_dec_le(v___y_485_, v___x_483_);
if (v___x_486_ == 0)
{
lean_dec(v___x_483_);
lean_inc(v___y_485_);
v___y_473_ = v___y_485_;
v___y_474_ = v___y_485_;
goto v___jp_472_;
}
else
{
v___y_473_ = v___y_485_;
v___y_474_ = v___x_483_;
goto v___jp_472_;
}
}
}
else
{
lean_dec(v___x_462_);
return v___x_468_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__2_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2____boxed(lean_object* v___x_488_, lean_object* v_x_489_){
_start:
{
lean_object* v_res_490_; 
v_res_490_ = l___private_Lean_Structure_0__Lean_initFn___lam__2_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(v___x_488_, v_x_489_);
lean_dec_ref(v_x_489_);
return v_res_490_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__4_spec__6_spec__8___redArg(lean_object* v_x_491_, lean_object* v_x_492_, lean_object* v_x_493_, lean_object* v_x_494_){
_start:
{
lean_object* v_ks_495_; lean_object* v_vs_496_; lean_object* v___x_498_; uint8_t v_isShared_499_; uint8_t v_isSharedCheck_520_; 
v_ks_495_ = lean_ctor_get(v_x_491_, 0);
v_vs_496_ = lean_ctor_get(v_x_491_, 1);
v_isSharedCheck_520_ = !lean_is_exclusive(v_x_491_);
if (v_isSharedCheck_520_ == 0)
{
v___x_498_ = v_x_491_;
v_isShared_499_ = v_isSharedCheck_520_;
goto v_resetjp_497_;
}
else
{
lean_inc(v_vs_496_);
lean_inc(v_ks_495_);
lean_dec(v_x_491_);
v___x_498_ = lean_box(0);
v_isShared_499_ = v_isSharedCheck_520_;
goto v_resetjp_497_;
}
v_resetjp_497_:
{
lean_object* v___x_500_; uint8_t v___x_501_; 
v___x_500_ = lean_array_get_size(v_ks_495_);
v___x_501_ = lean_nat_dec_lt(v_x_492_, v___x_500_);
if (v___x_501_ == 0)
{
lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___x_505_; 
lean_dec(v_x_492_);
v___x_502_ = lean_array_push(v_ks_495_, v_x_493_);
v___x_503_ = lean_array_push(v_vs_496_, v_x_494_);
if (v_isShared_499_ == 0)
{
lean_ctor_set(v___x_498_, 1, v___x_503_);
lean_ctor_set(v___x_498_, 0, v___x_502_);
v___x_505_ = v___x_498_;
goto v_reusejp_504_;
}
else
{
lean_object* v_reuseFailAlloc_506_; 
v_reuseFailAlloc_506_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_506_, 0, v___x_502_);
lean_ctor_set(v_reuseFailAlloc_506_, 1, v___x_503_);
v___x_505_ = v_reuseFailAlloc_506_;
goto v_reusejp_504_;
}
v_reusejp_504_:
{
return v___x_505_;
}
}
else
{
lean_object* v_k_x27_507_; uint8_t v___x_508_; 
v_k_x27_507_ = lean_array_fget_borrowed(v_ks_495_, v_x_492_);
v___x_508_ = lean_name_eq(v_x_493_, v_k_x27_507_);
if (v___x_508_ == 0)
{
lean_object* v___x_510_; 
if (v_isShared_499_ == 0)
{
v___x_510_ = v___x_498_;
goto v_reusejp_509_;
}
else
{
lean_object* v_reuseFailAlloc_514_; 
v_reuseFailAlloc_514_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_514_, 0, v_ks_495_);
lean_ctor_set(v_reuseFailAlloc_514_, 1, v_vs_496_);
v___x_510_ = v_reuseFailAlloc_514_;
goto v_reusejp_509_;
}
v_reusejp_509_:
{
lean_object* v___x_511_; lean_object* v___x_512_; 
v___x_511_ = lean_unsigned_to_nat(1u);
v___x_512_ = lean_nat_add(v_x_492_, v___x_511_);
lean_dec(v_x_492_);
v_x_491_ = v___x_510_;
v_x_492_ = v___x_512_;
goto _start;
}
}
else
{
lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___x_518_; 
v___x_515_ = lean_array_fset(v_ks_495_, v_x_492_, v_x_493_);
v___x_516_ = lean_array_fset(v_vs_496_, v_x_492_, v_x_494_);
lean_dec(v_x_492_);
if (v_isShared_499_ == 0)
{
lean_ctor_set(v___x_498_, 1, v___x_516_);
lean_ctor_set(v___x_498_, 0, v___x_515_);
v___x_518_ = v___x_498_;
goto v_reusejp_517_;
}
else
{
lean_object* v_reuseFailAlloc_519_; 
v_reuseFailAlloc_519_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_519_, 0, v___x_515_);
lean_ctor_set(v_reuseFailAlloc_519_, 1, v___x_516_);
v___x_518_ = v_reuseFailAlloc_519_;
goto v_reusejp_517_;
}
v_reusejp_517_:
{
return v___x_518_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__4_spec__6___redArg(lean_object* v_n_521_, lean_object* v_k_522_, lean_object* v_v_523_){
_start:
{
lean_object* v___x_524_; lean_object* v___x_525_; 
v___x_524_ = lean_unsigned_to_nat(0u);
v___x_525_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__4_spec__6_spec__8___redArg(v_n_521_, v___x_524_, v_k_522_, v_v_523_);
return v___x_525_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_526_; 
v___x_526_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_526_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__4___redArg(lean_object* v_x_527_, size_t v_x_528_, size_t v_x_529_, lean_object* v_x_530_, lean_object* v_x_531_){
_start:
{
if (lean_ptr_tag(v_x_527_) == 0)
{
lean_object* v_es_532_; size_t v___x_533_; size_t v___x_534_; lean_object* v_j_535_; lean_object* v___x_536_; uint8_t v___x_537_; 
v_es_532_ = lean_ctor_get(v_x_527_, 0);
v___x_533_ = ((size_t)31ULL);
v___x_534_ = lean_usize_land(v_x_528_, v___x_533_);
v_j_535_ = lean_usize_to_nat(v___x_534_);
v___x_536_ = lean_array_get_size(v_es_532_);
v___x_537_ = lean_nat_dec_lt(v_j_535_, v___x_536_);
if (v___x_537_ == 0)
{
lean_dec(v_j_535_);
lean_dec(v_x_531_);
lean_dec(v_x_530_);
return v_x_527_;
}
else
{
lean_object* v___x_539_; uint8_t v_isShared_540_; uint8_t v_isSharedCheck_577_; 
lean_inc_ref(v_es_532_);
v_isSharedCheck_577_ = !lean_is_exclusive(v_x_527_);
if (v_isSharedCheck_577_ == 0)
{
lean_object* v_unused_578_; 
v_unused_578_ = lean_ctor_get(v_x_527_, 0);
lean_dec(v_unused_578_);
v___x_539_ = v_x_527_;
v_isShared_540_ = v_isSharedCheck_577_;
goto v_resetjp_538_;
}
else
{
lean_dec(v_x_527_);
v___x_539_ = lean_box(0);
v_isShared_540_ = v_isSharedCheck_577_;
goto v_resetjp_538_;
}
v_resetjp_538_:
{
lean_object* v_xs_541_; lean_object* v_v_542_; lean_object* v___x_543_; lean_object* v_xs_x27_544_; lean_object* v___y_546_; 
v_xs_541_ = lean_ensure_exclusive_array(v_es_532_);
v_v_542_ = lean_array_fget_borrowed(v_xs_541_, v_j_535_);
v___x_543_ = lean_box(0);
v_xs_x27_544_ = lean_array_fset_exclusive_no_dec(v_xs_541_, v_j_535_, v___x_543_);
switch(lean_obj_tag(v_v_542_))
{
case 0:
{
lean_object* v_key_551_; lean_object* v_val_552_; lean_object* v___x_554_; uint8_t v_isShared_555_; uint8_t v_isSharedCheck_562_; 
v_key_551_ = lean_ctor_get(v_v_542_, 0);
v_val_552_ = lean_ctor_get(v_v_542_, 1);
v_isSharedCheck_562_ = !lean_is_exclusive(v_v_542_);
if (v_isSharedCheck_562_ == 0)
{
v___x_554_ = v_v_542_;
v_isShared_555_ = v_isSharedCheck_562_;
goto v_resetjp_553_;
}
else
{
lean_inc(v_val_552_);
lean_inc(v_key_551_);
lean_dec(v_v_542_);
v___x_554_ = lean_box(0);
v_isShared_555_ = v_isSharedCheck_562_;
goto v_resetjp_553_;
}
v_resetjp_553_:
{
uint8_t v___x_556_; 
v___x_556_ = lean_name_eq(v_x_530_, v_key_551_);
if (v___x_556_ == 0)
{
lean_object* v___x_557_; lean_object* v___x_558_; 
lean_del_object(v___x_554_);
v___x_557_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_551_, v_val_552_, v_x_530_, v_x_531_);
v___x_558_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_558_, 0, v___x_557_);
v___y_546_ = v___x_558_;
goto v___jp_545_;
}
else
{
lean_object* v___x_560_; 
lean_dec(v_val_552_);
lean_dec(v_key_551_);
if (v_isShared_555_ == 0)
{
lean_ctor_set(v___x_554_, 1, v_x_531_);
lean_ctor_set(v___x_554_, 0, v_x_530_);
v___x_560_ = v___x_554_;
goto v_reusejp_559_;
}
else
{
lean_object* v_reuseFailAlloc_561_; 
v_reuseFailAlloc_561_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_561_, 0, v_x_530_);
lean_ctor_set(v_reuseFailAlloc_561_, 1, v_x_531_);
v___x_560_ = v_reuseFailAlloc_561_;
goto v_reusejp_559_;
}
v_reusejp_559_:
{
v___y_546_ = v___x_560_;
goto v___jp_545_;
}
}
}
}
case 1:
{
lean_object* v_node_563_; lean_object* v___x_565_; uint8_t v_isShared_566_; uint8_t v_isSharedCheck_575_; 
v_node_563_ = lean_ctor_get(v_v_542_, 0);
v_isSharedCheck_575_ = !lean_is_exclusive(v_v_542_);
if (v_isSharedCheck_575_ == 0)
{
v___x_565_ = v_v_542_;
v_isShared_566_ = v_isSharedCheck_575_;
goto v_resetjp_564_;
}
else
{
lean_inc(v_node_563_);
lean_dec(v_v_542_);
v___x_565_ = lean_box(0);
v_isShared_566_ = v_isSharedCheck_575_;
goto v_resetjp_564_;
}
v_resetjp_564_:
{
size_t v___x_567_; size_t v___x_568_; size_t v___x_569_; size_t v___x_570_; lean_object* v___x_571_; lean_object* v___x_573_; 
v___x_567_ = ((size_t)5ULL);
v___x_568_ = lean_usize_shift_right(v_x_528_, v___x_567_);
v___x_569_ = ((size_t)1ULL);
v___x_570_ = lean_usize_add(v_x_529_, v___x_569_);
v___x_571_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__4___redArg(v_node_563_, v___x_568_, v___x_570_, v_x_530_, v_x_531_);
if (v_isShared_566_ == 0)
{
lean_ctor_set(v___x_565_, 0, v___x_571_);
v___x_573_ = v___x_565_;
goto v_reusejp_572_;
}
else
{
lean_object* v_reuseFailAlloc_574_; 
v_reuseFailAlloc_574_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_574_, 0, v___x_571_);
v___x_573_ = v_reuseFailAlloc_574_;
goto v_reusejp_572_;
}
v_reusejp_572_:
{
v___y_546_ = v___x_573_;
goto v___jp_545_;
}
}
}
case 2:
{
lean_object* v___x_576_; 
v___x_576_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_576_, 0, v_x_530_);
lean_ctor_set(v___x_576_, 1, v_x_531_);
v___y_546_ = v___x_576_;
goto v___jp_545_;
}
default: LEAN_UNREACHABLE();
}
v___jp_545_:
{
lean_object* v___x_547_; lean_object* v___x_549_; 
v___x_547_ = lean_array_fset(v_xs_x27_544_, v_j_535_, v___y_546_);
lean_dec(v_j_535_);
if (v_isShared_540_ == 0)
{
lean_ctor_set(v___x_539_, 0, v___x_547_);
v___x_549_ = v___x_539_;
goto v_reusejp_548_;
}
else
{
lean_object* v_reuseFailAlloc_550_; 
v_reuseFailAlloc_550_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_550_, 0, v___x_547_);
v___x_549_ = v_reuseFailAlloc_550_;
goto v_reusejp_548_;
}
v_reusejp_548_:
{
return v___x_549_;
}
}
}
}
}
else
{
lean_object* v_ks_579_; lean_object* v_vs_580_; lean_object* v___x_582_; uint8_t v_isShared_583_; uint8_t v_isSharedCheck_598_; 
v_ks_579_ = lean_ctor_get(v_x_527_, 0);
v_vs_580_ = lean_ctor_get(v_x_527_, 1);
v_isSharedCheck_598_ = !lean_is_exclusive(v_x_527_);
if (v_isSharedCheck_598_ == 0)
{
v___x_582_ = v_x_527_;
v_isShared_583_ = v_isSharedCheck_598_;
goto v_resetjp_581_;
}
else
{
lean_inc(v_vs_580_);
lean_inc(v_ks_579_);
lean_dec(v_x_527_);
v___x_582_ = lean_box(0);
v_isShared_583_ = v_isSharedCheck_598_;
goto v_resetjp_581_;
}
v_resetjp_581_:
{
lean_object* v___x_585_; 
if (v_isShared_583_ == 0)
{
v___x_585_ = v___x_582_;
goto v_reusejp_584_;
}
else
{
lean_object* v_reuseFailAlloc_597_; 
v_reuseFailAlloc_597_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_597_, 0, v_ks_579_);
lean_ctor_set(v_reuseFailAlloc_597_, 1, v_vs_580_);
v___x_585_ = v_reuseFailAlloc_597_;
goto v_reusejp_584_;
}
v_reusejp_584_:
{
lean_object* v_newNode_586_; size_t v___x_587_; uint8_t v___x_588_; 
v_newNode_586_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__4_spec__6___redArg(v___x_585_, v_x_530_, v_x_531_);
v___x_587_ = ((size_t)7ULL);
v___x_588_ = lean_usize_dec_le(v___x_587_, v_x_529_);
if (v___x_588_ == 0)
{
lean_object* v___x_589_; lean_object* v___x_590_; uint8_t v___x_591_; 
v___x_589_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_586_);
v___x_590_ = lean_unsigned_to_nat(4u);
v___x_591_ = lean_nat_dec_lt(v___x_589_, v___x_590_);
lean_dec(v___x_589_);
if (v___x_591_ == 0)
{
lean_object* v_ks_592_; lean_object* v_vs_593_; lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v___x_596_; 
v_ks_592_ = lean_ctor_get(v_newNode_586_, 0);
lean_inc_ref(v_ks_592_);
v_vs_593_ = lean_ctor_get(v_newNode_586_, 1);
lean_inc_ref(v_vs_593_);
lean_dec_ref(v_newNode_586_);
v___x_594_ = lean_unsigned_to_nat(0u);
v___x_595_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__4___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__4___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__4___redArg___closed__0);
v___x_596_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__4_spec__7___redArg(v_x_529_, v_ks_592_, v_vs_593_, v___x_594_, v___x_595_);
lean_dec_ref(v_vs_593_);
lean_dec_ref(v_ks_592_);
return v___x_596_;
}
else
{
return v_newNode_586_;
}
}
else
{
return v_newNode_586_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__4_spec__7___redArg(size_t v_depth_599_, lean_object* v_keys_600_, lean_object* v_vals_601_, lean_object* v_i_602_, lean_object* v_entries_603_){
_start:
{
lean_object* v___x_604_; uint8_t v___x_605_; 
v___x_604_ = lean_array_get_size(v_keys_600_);
v___x_605_ = lean_nat_dec_lt(v_i_602_, v___x_604_);
if (v___x_605_ == 0)
{
lean_dec(v_i_602_);
return v_entries_603_;
}
else
{
lean_object* v_k_606_; lean_object* v_v_607_; uint64_t v___y_609_; 
v_k_606_ = lean_array_fget_borrowed(v_keys_600_, v_i_602_);
v_v_607_ = lean_array_fget_borrowed(v_vals_601_, v_i_602_);
if (lean_obj_tag(v_k_606_) == 0)
{
uint64_t v___x_620_; 
v___x_620_ = 1723ULL;
v___y_609_ = v___x_620_;
goto v___jp_608_;
}
else
{
uint64_t v_hash_621_; 
v_hash_621_ = lean_ctor_get_uint64(v_k_606_, sizeof(void*)*2);
v___y_609_ = v_hash_621_;
goto v___jp_608_;
}
v___jp_608_:
{
size_t v_h_610_; size_t v___x_611_; lean_object* v___x_612_; size_t v___x_613_; size_t v___x_614_; size_t v___x_615_; size_t v_h_616_; lean_object* v___x_617_; lean_object* v___x_618_; 
v_h_610_ = lean_uint64_to_usize(v___y_609_);
v___x_611_ = ((size_t)5ULL);
v___x_612_ = lean_unsigned_to_nat(1u);
v___x_613_ = ((size_t)1ULL);
v___x_614_ = lean_usize_sub(v_depth_599_, v___x_613_);
v___x_615_ = lean_usize_mul(v___x_611_, v___x_614_);
v_h_616_ = lean_usize_shift_right(v_h_610_, v___x_615_);
v___x_617_ = lean_nat_add(v_i_602_, v___x_612_);
lean_dec(v_i_602_);
lean_inc(v_v_607_);
lean_inc(v_k_606_);
v___x_618_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__4___redArg(v_entries_603_, v_h_616_, v_depth_599_, v_k_606_, v_v_607_);
v_i_602_ = v___x_617_;
v_entries_603_ = v___x_618_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__4_spec__7___redArg___boxed(lean_object* v_depth_622_, lean_object* v_keys_623_, lean_object* v_vals_624_, lean_object* v_i_625_, lean_object* v_entries_626_){
_start:
{
size_t v_depth_boxed_627_; lean_object* v_res_628_; 
v_depth_boxed_627_ = lean_unbox_usize(v_depth_622_);
lean_dec(v_depth_622_);
v_res_628_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__4_spec__7___redArg(v_depth_boxed_627_, v_keys_623_, v_vals_624_, v_i_625_, v_entries_626_);
lean_dec_ref(v_vals_624_);
lean_dec_ref(v_keys_623_);
return v_res_628_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__4___redArg___boxed(lean_object* v_x_629_, lean_object* v_x_630_, lean_object* v_x_631_, lean_object* v_x_632_, lean_object* v_x_633_){
_start:
{
size_t v_x_1570__boxed_634_; size_t v_x_1571__boxed_635_; lean_object* v_res_636_; 
v_x_1570__boxed_634_ = lean_unbox_usize(v_x_630_);
lean_dec(v_x_630_);
v_x_1571__boxed_635_ = lean_unbox_usize(v_x_631_);
lean_dec(v_x_631_);
v_res_636_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__4___redArg(v_x_629_, v_x_1570__boxed_634_, v_x_1571__boxed_635_, v_x_632_, v_x_633_);
return v_res_636_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3___redArg(lean_object* v_x_637_, lean_object* v_x_638_, lean_object* v_x_639_){
_start:
{
uint64_t v___y_641_; 
if (lean_obj_tag(v_x_638_) == 0)
{
uint64_t v___x_645_; 
v___x_645_ = 1723ULL;
v___y_641_ = v___x_645_;
goto v___jp_640_;
}
else
{
uint64_t v_hash_646_; 
v_hash_646_ = lean_ctor_get_uint64(v_x_638_, sizeof(void*)*2);
v___y_641_ = v_hash_646_;
goto v___jp_640_;
}
v___jp_640_:
{
size_t v___x_642_; size_t v___x_643_; lean_object* v___x_644_; 
v___x_642_ = lean_uint64_to_usize(v___y_641_);
v___x_643_ = ((size_t)1ULL);
v___x_644_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__4___redArg(v_x_637_, v___x_642_, v___x_643_, v_x_638_, v_x_639_);
return v___x_644_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__3_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(lean_object* v___x_647_, lean_object* v_x_648_, lean_object* v_e_649_){
_start:
{
lean_object* v_snd_650_; lean_object* v___x_652_; uint8_t v_isShared_653_; uint8_t v_isSharedCheck_659_; 
v_snd_650_ = lean_ctor_get(v_x_648_, 1);
v_isSharedCheck_659_ = !lean_is_exclusive(v_x_648_);
if (v_isSharedCheck_659_ == 0)
{
lean_object* v_unused_660_; 
v_unused_660_ = lean_ctor_get(v_x_648_, 0);
lean_dec(v_unused_660_);
v___x_652_ = v_x_648_;
v_isShared_653_ = v_isSharedCheck_659_;
goto v_resetjp_651_;
}
else
{
lean_inc(v_snd_650_);
lean_dec(v_x_648_);
v___x_652_ = lean_box(0);
v_isShared_653_ = v_isSharedCheck_659_;
goto v_resetjp_651_;
}
v_resetjp_651_:
{
lean_object* v_structName_654_; lean_object* v___x_655_; lean_object* v___x_657_; 
v_structName_654_ = lean_ctor_get(v_e_649_, 0);
lean_inc(v_structName_654_);
v___x_655_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3___redArg(v_snd_650_, v_structName_654_, v_e_649_);
if (v_isShared_653_ == 0)
{
lean_ctor_set(v___x_652_, 1, v___x_655_);
lean_ctor_set(v___x_652_, 0, v___x_647_);
v___x_657_ = v___x_652_;
goto v_reusejp_656_;
}
else
{
lean_object* v_reuseFailAlloc_658_; 
v_reuseFailAlloc_658_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_658_, 0, v___x_647_);
lean_ctor_set(v_reuseFailAlloc_658_, 1, v___x_655_);
v___x_657_ = v_reuseFailAlloc_658_;
goto v_reusejp_656_;
}
v_reusejp_656_:
{
return v___x_657_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Structure_0__Lean_initFn___lam__4_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(lean_object* v___x_661_){
_start:
{
uint8_t v_tag_663_; 
v_tag_663_ = 0;
struct lean_results_1 _res = {v___x_661_, v_tag_663_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__4_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2____boxed(lean_object* v___x_664_, lean_object* v___y_665_){
_start:
{
lean_object* v_res_666_; 
{
struct lean_results_1 _res = l___private_Lean_Structure_0__Lean_initFn___lam__4_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(v___x_664_);
v_res_666_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_666_, 0, _res.v0);
}
return v_res_666_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Structure_0__Lean_initFn___lam__5_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(lean_object* v___x_667_, lean_object* v_x_668_, lean_object* v___y_669_){
_start:
{
uint8_t v_tag_671_; 
v_tag_671_ = 0;
struct lean_results_1 _res = {v___x_667_, v_tag_671_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__5_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2____boxed(lean_object* v___x_672_, lean_object* v_x_673_, lean_object* v___y_674_, lean_object* v___y_675_){
_start:
{
lean_object* v_res_676_; 
{
struct lean_results_1 _res = l___private_Lean_Structure_0__Lean_initFn___lam__5_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(v___x_672_, v_x_673_, v___y_674_);
v_res_676_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_676_, 0, _res.v0);
}
lean_dec_ref(v___y_674_);
lean_dec_ref(v_x_673_);
return v_res_676_;
}
}
static lean_object* _init_l___private_Lean_Structure_0__Lean_initFn___closed__14_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_706_; lean_object* v___x_707_; lean_object* v___x_708_; 
v___x_706_ = lean_obj_once(&l_Lean_instInhabitedStructureState_default___closed__1, &l_Lean_instInhabitedStructureState_default___closed__1_once, _init_l_Lean_instInhabitedStructureState_default___closed__1);
v___x_707_ = lean_box(0);
v___x_708_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_708_, 0, v___x_707_);
lean_ctor_set(v___x_708_, 1, v___x_706_);
return v___x_708_;
}
}
static lean_object* _init_l___private_Lean_Structure_0__Lean_initFn___closed__15_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_709_; lean_object* v___f_710_; 
v___x_709_ = lean_obj_once(&l___private_Lean_Structure_0__Lean_initFn___closed__14_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_, &l___private_Lean_Structure_0__Lean_initFn___closed__14_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__once, _init_l___private_Lean_Structure_0__Lean_initFn___closed__14_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_);
v___f_710_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_initFn___lam__4_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2____boxed), 2, 1);
lean_closure_set(v___f_710_, 0, v___x_709_);
return v___f_710_;
}
}
static lean_object* _init_l___private_Lean_Structure_0__Lean_initFn___closed__16_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_711_; lean_object* v___f_712_; 
v___x_711_ = lean_obj_once(&l___private_Lean_Structure_0__Lean_initFn___closed__14_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_, &l___private_Lean_Structure_0__Lean_initFn___closed__14_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__once, _init_l___private_Lean_Structure_0__Lean_initFn___closed__14_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_);
v___f_712_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_initFn___lam__5_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2____boxed), 4, 1);
lean_closure_set(v___f_712_, 0, v___x_711_);
return v___f_712_;
}
}
static lean_object* _init_l___private_Lean_Structure_0__Lean_initFn___closed__17_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(void){
_start:
{
uint8_t v___x_713_; uint8_t v___x_714_; lean_object* v___x_715_; lean_object* v___x_716_; lean_object* v___f_717_; lean_object* v___f_718_; lean_object* v___f_719_; lean_object* v___f_720_; lean_object* v___f_721_; lean_object* v___x_722_; lean_object* v___x_723_; 
v___x_713_ = 1;
v___x_714_ = 0;
v___x_715_ = lean_box(0);
v___x_716_ = lean_box(2);
v___f_717_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_initFn___closed__0_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_));
v___f_718_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_initFn___closed__7_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_));
v___f_719_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_initFn___closed__13_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_));
v___f_720_ = lean_obj_once(&l___private_Lean_Structure_0__Lean_initFn___closed__16_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_, &l___private_Lean_Structure_0__Lean_initFn___closed__16_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__once, _init_l___private_Lean_Structure_0__Lean_initFn___closed__16_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_);
v___f_721_ = lean_obj_once(&l___private_Lean_Structure_0__Lean_initFn___closed__15_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_, &l___private_Lean_Structure_0__Lean_initFn___closed__15_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__once, _init_l___private_Lean_Structure_0__Lean_initFn___closed__15_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_);
v___x_722_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_initFn___closed__12_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_));
v___x_723_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_723_, 0, v___x_722_);
lean_ctor_set(v___x_723_, 1, v___f_721_);
lean_ctor_set(v___x_723_, 2, v___f_720_);
lean_ctor_set(v___x_723_, 3, v___f_719_);
lean_ctor_set(v___x_723_, 4, v___f_718_);
lean_ctor_set(v___x_723_, 5, v___f_717_);
lean_ctor_set(v___x_723_, 6, v___x_716_);
lean_ctor_set(v___x_723_, 7, v___x_715_);
lean_ctor_set_uint8(v___x_723_, sizeof(void*)*8, v___x_714_);
lean_ctor_set_uint8(v___x_723_, sizeof(void*)*8 + 1, v___x_713_);
return v___x_723_;
}
}
static lean_object* _init_l___private_Lean_Structure_0__Lean_initFn___closed__18_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___f_724_; lean_object* v___x_725_; lean_object* v___x_726_; 
v___f_724_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_initFn___closed__8_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_));
v___x_725_ = lean_obj_once(&l___private_Lean_Structure_0__Lean_initFn___closed__17_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_, &l___private_Lean_Structure_0__Lean_initFn___closed__17_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__once, _init_l___private_Lean_Structure_0__Lean_initFn___closed__17_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_);
v___x_726_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_726_, 0, v___x_725_);
lean_ctor_set(v___x_726_, 1, v___f_724_);
return v___x_726_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_728_; 
v___x_728_ = lean_obj_once(&l___private_Lean_Structure_0__Lean_initFn___closed__18_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_, &l___private_Lean_Structure_0__Lean_initFn___closed__18_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__once, _init_l___private_Lean_Structure_0__Lean_initFn___closed__18_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_);
return l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_728_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2____boxed(lean_object* v_a_731_){
_start:
{
lean_object* v_res_732_; 
{
struct lean_results_1 _res = l___private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_();
v_res_732_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_732_, 0, _res.v0);
}
return v_res_732_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0(lean_object* v_00_u03b2_733_, lean_object* v_m_734_){
_start:
{
lean_object* v___x_735_; 
v___x_735_ = l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0___redArg(v_m_734_);
return v___x_735_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0___boxed(lean_object* v_00_u03b2_736_, lean_object* v_m_737_){
_start:
{
lean_object* v_res_738_; 
v_res_738_ = l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0(v_00_u03b2_736_, v_m_737_);
lean_dec_ref(v_m_737_);
return v_res_738_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2(lean_object* v_n_739_, lean_object* v_as_740_, size_t v_lo_741_, size_t v_hi_742_, size_t v_i_743_, size_t v_k_744_, lean_object* v_hli_745_, lean_object* v_hik_746_, lean_object* v_hkh_747_, lean_object* v_hhn_748_){
_start:
{
lean_object* v___x_749_; 
v___x_749_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2___redArg(v_as_740_, v_lo_741_, v_hi_742_, v_i_743_, v_k_744_);
return v___x_749_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2___boxed(lean_object* v_n_750_, lean_object* v_as_751_, lean_object* v_lo_752_, lean_object* v_hi_753_, lean_object* v_i_754_, lean_object* v_k_755_, lean_object* v_hli_756_, lean_object* v_hik_757_, lean_object* v_hkh_758_, lean_object* v_hhn_759_){
_start:
{
size_t v_lo_boxed_760_; size_t v_hi_boxed_761_; size_t v_i_boxed_762_; size_t v_k_boxed_763_; lean_object* v_res_764_; 
v_lo_boxed_760_ = lean_unbox_usize(v_lo_752_);
lean_dec(v_lo_752_);
v_hi_boxed_761_ = lean_unbox_usize(v_hi_753_);
lean_dec(v_hi_753_);
v_i_boxed_762_ = lean_unbox_usize(v_i_754_);
lean_dec(v_i_754_);
v_k_boxed_763_ = lean_unbox_usize(v_k_755_);
lean_dec(v_k_755_);
v_res_764_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__2(v_n_750_, v_as_751_, v_lo_boxed_760_, v_hi_boxed_761_, v_i_boxed_762_, v_k_boxed_763_, v_hli_756_, v_hik_757_, v_hkh_758_, v_hhn_759_);
lean_dec(v_n_750_);
return v_res_764_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3(lean_object* v_00_u03b2_765_, lean_object* v_x_766_, lean_object* v_x_767_, lean_object* v_x_768_){
_start:
{
lean_object* v___x_769_; 
v___x_769_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3___redArg(v_x_766_, v_x_767_, v_x_768_);
return v___x_769_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_00_u03c3_770_, lean_object* v_00_u03b2_771_, lean_object* v_map_772_, lean_object* v_f_773_, lean_object* v_init_774_){
_start:
{
lean_object* v___x_775_; 
v___x_775_ = l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0___redArg(v_map_772_, v_f_773_, v_init_774_);
return v___x_775_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_00_u03c3_776_, lean_object* v_00_u03b2_777_, lean_object* v_map_778_, lean_object* v_f_779_, lean_object* v_init_780_){
_start:
{
lean_object* v_res_781_; 
v_res_781_ = l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0(v_00_u03c3_776_, v_00_u03b2_777_, v_map_778_, v_f_779_, v_init_780_);
lean_dec_ref(v_map_778_);
return v_res_781_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__4(lean_object* v_00_u03b2_782_, lean_object* v_x_783_, size_t v_x_784_, size_t v_x_785_, lean_object* v_x_786_, lean_object* v_x_787_){
_start:
{
lean_object* v___x_788_; 
v___x_788_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__4___redArg(v_x_783_, v_x_784_, v_x_785_, v_x_786_, v_x_787_);
return v___x_788_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__4___boxed(lean_object* v_00_u03b2_789_, lean_object* v_x_790_, lean_object* v_x_791_, lean_object* v_x_792_, lean_object* v_x_793_, lean_object* v_x_794_){
_start:
{
size_t v_x_1970__boxed_795_; size_t v_x_1971__boxed_796_; lean_object* v_res_797_; 
v_x_1970__boxed_795_ = lean_unbox_usize(v_x_791_);
lean_dec(v_x_791_);
v_x_1971__boxed_796_ = lean_unbox_usize(v_x_792_);
lean_dec(v_x_792_);
v_res_797_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__4(v_00_u03b2_789_, v_x_790_, v_x_1970__boxed_795_, v_x_1971__boxed_796_, v_x_793_, v_x_794_);
return v_res_797_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg(lean_object* v_map_798_, lean_object* v_f_799_, lean_object* v_init_800_){
_start:
{
lean_object* v___x_801_; 
v___x_801_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5___redArg(v_f_799_, v_map_798_, v_init_800_);
return v___x_801_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_map_802_, lean_object* v_f_803_, lean_object* v_init_804_){
_start:
{
lean_object* v_res_805_; 
v_res_805_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg(v_map_802_, v_f_803_, v_init_804_);
lean_dec_ref(v_map_802_);
return v_res_805_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1(lean_object* v_00_u03c3_806_, lean_object* v_00_u03b2_807_, lean_object* v_map_808_, lean_object* v_f_809_, lean_object* v_init_810_){
_start:
{
lean_object* v___x_811_; 
v___x_811_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5___redArg(v_f_809_, v_map_808_, v_init_810_);
return v___x_811_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03c3_812_, lean_object* v_00_u03b2_813_, lean_object* v_map_814_, lean_object* v_f_815_, lean_object* v_init_816_){
_start:
{
lean_object* v_res_817_; 
v_res_817_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1(v_00_u03c3_812_, v_00_u03b2_813_, v_map_814_, v_f_815_, v_init_816_);
lean_dec_ref(v_map_814_);
return v_res_817_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__4_spec__6(lean_object* v_00_u03b2_818_, lean_object* v_n_819_, lean_object* v_k_820_, lean_object* v_v_821_){
_start:
{
lean_object* v___x_822_; 
v___x_822_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__4_spec__6___redArg(v_n_819_, v_k_820_, v_v_821_);
return v___x_822_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__4_spec__7(lean_object* v_00_u03b2_823_, size_t v_depth_824_, lean_object* v_keys_825_, lean_object* v_vals_826_, lean_object* v_heq_827_, lean_object* v_i_828_, lean_object* v_entries_829_){
_start:
{
lean_object* v___x_830_; 
v___x_830_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__4_spec__7___redArg(v_depth_824_, v_keys_825_, v_vals_826_, v_i_828_, v_entries_829_);
return v___x_830_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__4_spec__7___boxed(lean_object* v_00_u03b2_831_, lean_object* v_depth_832_, lean_object* v_keys_833_, lean_object* v_vals_834_, lean_object* v_heq_835_, lean_object* v_i_836_, lean_object* v_entries_837_){
_start:
{
size_t v_depth_boxed_838_; lean_object* v_res_839_; 
v_depth_boxed_838_ = lean_unbox_usize(v_depth_832_);
lean_dec(v_depth_832_);
v_res_839_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__4_spec__7(v_00_u03b2_831_, v_depth_boxed_838_, v_keys_833_, v_vals_834_, v_heq_835_, v_i_836_, v_entries_837_);
lean_dec_ref(v_vals_834_);
lean_dec_ref(v_keys_833_);
return v_res_839_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5(lean_object* v_00_u03c3_840_, lean_object* v_00_u03b1_841_, lean_object* v_00_u03b2_842_, lean_object* v_f_843_, lean_object* v_x_844_, lean_object* v_x_845_){
_start:
{
lean_object* v___x_846_; 
v___x_846_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5___redArg(v_f_843_, v_x_844_, v_x_845_);
return v___x_846_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5___boxed(lean_object* v_00_u03c3_847_, lean_object* v_00_u03b1_848_, lean_object* v_00_u03b2_849_, lean_object* v_f_850_, lean_object* v_x_851_, lean_object* v_x_852_){
_start:
{
lean_object* v_res_853_; 
v_res_853_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5(v_00_u03c3_847_, v_00_u03b1_848_, v_00_u03b2_849_, v_f_850_, v_x_851_, v_x_852_);
lean_dec_ref(v_x_851_);
return v_res_853_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__4_spec__6_spec__8(lean_object* v_00_u03b2_854_, lean_object* v_x_855_, lean_object* v_x_856_, lean_object* v_x_857_, lean_object* v_x_858_){
_start:
{
lean_object* v___x_859_; 
v___x_859_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__3_spec__4_spec__6_spec__8___redArg(v_x_855_, v_x_856_, v_x_857_, v_x_858_);
return v___x_859_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__7(lean_object* v_00_u03b1_860_, lean_object* v_00_u03b2_861_, lean_object* v_00_u03c3_862_, lean_object* v_f_863_, lean_object* v_as_864_, size_t v_i_865_, size_t v_stop_866_, lean_object* v_b_867_){
_start:
{
lean_object* v___x_868_; 
v___x_868_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__7___redArg(v_f_863_, v_as_864_, v_i_865_, v_stop_866_, v_b_867_);
return v___x_868_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__7___boxed(lean_object* v_00_u03b1_869_, lean_object* v_00_u03b2_870_, lean_object* v_00_u03c3_871_, lean_object* v_f_872_, lean_object* v_as_873_, lean_object* v_i_874_, lean_object* v_stop_875_, lean_object* v_b_876_){
_start:
{
size_t v_i_boxed_877_; size_t v_stop_boxed_878_; lean_object* v_res_879_; 
v_i_boxed_877_ = lean_unbox_usize(v_i_874_);
lean_dec(v_i_874_);
v_stop_boxed_878_ = lean_unbox_usize(v_stop_875_);
lean_dec(v_stop_875_);
v_res_879_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__7(v_00_u03b1_869_, v_00_u03b2_870_, v_00_u03c3_871_, v_f_872_, v_as_873_, v_i_boxed_877_, v_stop_boxed_878_, v_b_876_);
lean_dec_ref(v_as_873_);
return v_res_879_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__8(lean_object* v_00_u03c3_880_, lean_object* v_00_u03b1_881_, lean_object* v_00_u03b2_882_, lean_object* v_f_883_, lean_object* v_keys_884_, lean_object* v_vals_885_, lean_object* v_heq_886_, lean_object* v_i_887_, lean_object* v_acc_888_){
_start:
{
lean_object* v___x_889_; 
v___x_889_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__8___redArg(v_f_883_, v_keys_884_, v_vals_885_, v_i_887_, v_acc_888_);
return v___x_889_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__8___boxed(lean_object* v_00_u03c3_890_, lean_object* v_00_u03b1_891_, lean_object* v_00_u03b2_892_, lean_object* v_f_893_, lean_object* v_keys_894_, lean_object* v_vals_895_, lean_object* v_heq_896_, lean_object* v_i_897_, lean_object* v_acc_898_){
_start:
{
lean_object* v_res_899_; 
v_res_899_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__5_spec__8(v_00_u03c3_890_, v_00_u03b1_891_, v_00_u03b2_892_, v_f_893_, v_keys_894_, v_vals_895_, v_heq_896_, v_i_897_, v_acc_898_);
lean_dec_ref(v_vals_895_);
lean_dec_ref(v_keys_894_);
return v_res_899_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_registerStructure_spec__3(lean_object* v_env_907_, lean_object* v_msg_908_){
_start:
{
lean_object* v___x_909_; 
v___x_909_ = lean_panic_fn_borrowed(v_env_907_, v_msg_908_);
return v___x_909_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_registerStructure_spec__3___boxed(lean_object* v_env_910_, lean_object* v_msg_911_){
_start:
{
lean_object* v_res_912_; 
v_res_912_ = l_panic___at___00Lean_registerStructure_spec__3(v_env_910_, v_msg_911_);
lean_dec_ref(v_env_910_);
return v_res_912_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerStructure___lam__0(lean_object* v_addEntryFn_913_, lean_object* v___x_914_, lean_object* v_s_915_){
_start:
{
lean_object* v_importedEntries_916_; lean_object* v_state_917_; lean_object* v___x_919_; uint8_t v_isShared_920_; uint8_t v_isSharedCheck_925_; 
v_importedEntries_916_ = lean_ctor_get(v_s_915_, 0);
v_state_917_ = lean_ctor_get(v_s_915_, 1);
v_isSharedCheck_925_ = !lean_is_exclusive(v_s_915_);
if (v_isSharedCheck_925_ == 0)
{
v___x_919_ = v_s_915_;
v_isShared_920_ = v_isSharedCheck_925_;
goto v_resetjp_918_;
}
else
{
lean_inc(v_state_917_);
lean_inc(v_importedEntries_916_);
lean_dec(v_s_915_);
v___x_919_ = lean_box(0);
v_isShared_920_ = v_isSharedCheck_925_;
goto v_resetjp_918_;
}
v_resetjp_918_:
{
lean_object* v_state_921_; lean_object* v___x_923_; 
v_state_921_ = lean_apply_2(v_addEntryFn_913_, v_state_917_, v___x_914_);
if (v_isShared_920_ == 0)
{
lean_ctor_set(v___x_919_, 1, v_state_921_);
v___x_923_ = v___x_919_;
goto v_reusejp_922_;
}
else
{
lean_object* v_reuseFailAlloc_924_; 
v_reuseFailAlloc_924_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_924_, 0, v_importedEntries_916_);
lean_ctor_set(v_reuseFailAlloc_924_, 1, v_state_921_);
v___x_923_ = v_reuseFailAlloc_924_;
goto v_reusejp_922_;
}
v_reusejp_922_:
{
return v___x_923_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerStructure_spec__2___redArg(lean_object* v_as_926_, size_t v_lo_927_, size_t v_hi_928_, size_t v_i_929_, size_t v_k_930_){
_start:
{
lean_object* v___y_932_; uint8_t v___x_944_; 
v___x_944_ = lean_usize_dec_lt(v_k_930_, v_hi_928_);
if (v___x_944_ == 0)
{
uint8_t v___x_945_; 
v___x_945_ = lean_usize_dec_eq(v_lo_927_, v_hi_928_);
if (v___x_945_ == 0)
{
lean_object* v_as_946_; uint8_t v___x_947_; 
v_as_946_ = lean_array_uswap(v_as_926_, v_i_929_, v_hi_928_);
v___x_947_ = lean_usize_dec_le(v_hi_928_, v_i_929_);
if (v___x_947_ == 0)
{
lean_object* v___x_948_; size_t v___x_949_; size_t v___x_950_; 
v___x_948_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerStructure_spec__2___redArg(v_as_946_, v_lo_927_, v_i_929_, v_lo_927_, v_lo_927_);
v___x_949_ = ((size_t)1ULL);
v___x_950_ = lean_usize_add(v_i_929_, v___x_949_);
v_as_926_ = v___x_948_;
v_lo_927_ = v___x_950_;
v_i_929_ = v___x_950_;
v_k_930_ = v___x_950_;
goto _start;
}
else
{
return v_as_946_;
}
}
else
{
return v_as_926_;
}
}
else
{
uint8_t v___x_952_; 
v___x_952_ = lean_usize_dec_eq(v_k_930_, v_lo_927_);
if (v___x_952_ == 0)
{
v___y_932_ = v_as_926_;
goto v___jp_931_;
}
else
{
size_t v___x_953_; size_t v___x_954_; size_t v___x_955_; size_t v_mid_956_; lean_object* v___y_958_; lean_object* v___y_964_; lean_object* v___x_969_; lean_object* v___x_970_; uint8_t v___x_971_; 
v___x_953_ = lean_usize_sub(v_hi_928_, v_lo_927_);
v___x_954_ = ((size_t)1ULL);
v___x_955_ = lean_usize_shift_right(v___x_953_, v___x_954_);
v_mid_956_ = lean_usize_add(v_lo_927_, v___x_955_);
v___x_969_ = lean_array_uget_borrowed(v_as_926_, v_mid_956_);
v___x_970_ = lean_array_uget_borrowed(v_as_926_, v_lo_927_);
v___x_971_ = l_Lean_StructureFieldInfo_lt(v___x_969_, v___x_970_);
if (v___x_971_ == 0)
{
v___y_964_ = v_as_926_;
goto v___jp_963_;
}
else
{
lean_object* v___x_972_; 
v___x_972_ = lean_array_uswap(v_as_926_, v_lo_927_, v_mid_956_);
v___y_964_ = v___x_972_;
goto v___jp_963_;
}
v___jp_957_:
{
lean_object* v___x_959_; lean_object* v___x_960_; uint8_t v___x_961_; 
v___x_959_ = lean_array_uget_borrowed(v___y_958_, v_mid_956_);
v___x_960_ = lean_array_uget_borrowed(v___y_958_, v_hi_928_);
v___x_961_ = l_Lean_StructureFieldInfo_lt(v___x_959_, v___x_960_);
if (v___x_961_ == 0)
{
v___y_932_ = v___y_958_;
goto v___jp_931_;
}
else
{
lean_object* v___x_962_; 
v___x_962_ = lean_array_uswap(v___y_958_, v_mid_956_, v_hi_928_);
v___y_932_ = v___x_962_;
goto v___jp_931_;
}
}
v___jp_963_:
{
lean_object* v___x_965_; lean_object* v___x_966_; uint8_t v___x_967_; 
v___x_965_ = lean_array_uget_borrowed(v___y_964_, v_hi_928_);
v___x_966_ = lean_array_uget_borrowed(v___y_964_, v_lo_927_);
v___x_967_ = l_Lean_StructureFieldInfo_lt(v___x_965_, v___x_966_);
if (v___x_967_ == 0)
{
v___y_958_ = v___y_964_;
goto v___jp_957_;
}
else
{
lean_object* v___x_968_; 
v___x_968_ = lean_array_uswap(v___y_964_, v_lo_927_, v_hi_928_);
v___y_958_ = v___x_968_;
goto v___jp_957_;
}
}
}
}
v___jp_931_:
{
lean_object* v___x_933_; lean_object* v___x_934_; uint8_t v___x_935_; 
v___x_933_ = lean_array_uget_borrowed(v___y_932_, v_k_930_);
v___x_934_ = lean_array_uget_borrowed(v___y_932_, v_hi_928_);
v___x_935_ = l_Lean_StructureFieldInfo_lt(v___x_933_, v___x_934_);
if (v___x_935_ == 0)
{
size_t v___x_936_; size_t v___x_937_; 
v___x_936_ = ((size_t)1ULL);
v___x_937_ = lean_usize_add(v_k_930_, v___x_936_);
v_as_926_ = v___y_932_;
v_k_930_ = v___x_937_;
goto _start;
}
else
{
lean_object* v___x_939_; size_t v___x_940_; size_t v___x_941_; size_t v___x_942_; 
v___x_939_ = lean_array_uswap(v___y_932_, v_i_929_, v_k_930_);
v___x_940_ = ((size_t)1ULL);
v___x_941_ = lean_usize_add(v_i_929_, v___x_940_);
v___x_942_ = lean_usize_add(v_k_930_, v___x_940_);
v_as_926_ = v___x_939_;
v_i_929_ = v___x_941_;
v_k_930_ = v___x_942_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerStructure_spec__2___redArg___boxed(lean_object* v_as_973_, lean_object* v_lo_974_, lean_object* v_hi_975_, lean_object* v_i_976_, lean_object* v_k_977_){
_start:
{
size_t v_lo_boxed_978_; size_t v_hi_boxed_979_; size_t v_i_boxed_980_; size_t v_k_boxed_981_; lean_object* v_res_982_; 
v_lo_boxed_978_ = lean_unbox_usize(v_lo_974_);
lean_dec(v_lo_974_);
v_hi_boxed_979_ = lean_unbox_usize(v_hi_975_);
lean_dec(v_hi_975_);
v_i_boxed_980_ = lean_unbox_usize(v_i_976_);
lean_dec(v_i_976_);
v_k_boxed_981_ = lean_unbox_usize(v_k_977_);
lean_dec(v_k_977_);
v_res_982_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerStructure_spec__2___redArg(v_as_973_, v_lo_boxed_978_, v_hi_boxed_979_, v_i_boxed_980_, v_k_boxed_981_);
return v_res_982_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_registerStructure_spec__1(size_t v_sz_983_, size_t v_i_984_, lean_object* v_bs_985_){
_start:
{
uint8_t v___x_986_; 
v___x_986_ = lean_usize_dec_lt(v_i_984_, v_sz_983_);
if (v___x_986_ == 0)
{
return v_bs_985_;
}
else
{
lean_object* v_v_987_; lean_object* v_fieldName_988_; lean_object* v___x_989_; lean_object* v_bs_x27_990_; size_t v___x_991_; size_t v___x_992_; lean_object* v___x_993_; 
v_v_987_ = lean_array_uget_borrowed(v_bs_985_, v_i_984_);
v_fieldName_988_ = lean_ctor_get(v_v_987_, 0);
lean_inc(v_fieldName_988_);
v___x_989_ = lean_unsigned_to_nat(0u);
v_bs_x27_990_ = lean_array_uset(v_bs_985_, v_i_984_, v___x_989_);
v___x_991_ = ((size_t)1ULL);
v___x_992_ = lean_usize_add(v_i_984_, v___x_991_);
v___x_993_ = lean_array_uset(v_bs_x27_990_, v_i_984_, v_fieldName_988_);
v_i_984_ = v___x_992_;
v_bs_985_ = v___x_993_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_registerStructure_spec__1___boxed(lean_object* v_sz_995_, lean_object* v_i_996_, lean_object* v_bs_997_){
_start:
{
size_t v_sz_boxed_998_; size_t v_i_boxed_999_; lean_object* v_res_1000_; 
v_sz_boxed_998_ = lean_unbox_usize(v_sz_995_);
lean_dec(v_sz_995_);
v_i_boxed_999_ = lean_unbox_usize(v_i_996_);
lean_dec(v_i_996_);
v_res_1000_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_registerStructure_spec__1(v_sz_boxed_998_, v_i_boxed_999_, v_bs_997_);
return v_res_1000_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0_spec__2___redArg(lean_object* v_keys_1001_, lean_object* v_k_1002_, uint8_t v_miss_1003_, size_t v_i_1004_){
_start:
{
size_t v___x_1005_; uint8_t v___x_1006_; 
v___x_1005_ = lean_array_size(v_keys_1001_);
v___x_1006_ = lean_usize_dec_lt(v_i_1004_, v___x_1005_);
if (v___x_1006_ == 0)
{
return v_miss_1003_;
}
else
{
lean_object* v_key_1007_; uint8_t v___x_1008_; 
v_key_1007_ = lean_array_uget_borrowed(v_keys_1001_, v_i_1004_);
v___x_1008_ = lean_name_eq(v_k_1002_, v_key_1007_);
if (v___x_1008_ == 0)
{
size_t v___x_1009_; size_t v___x_1010_; 
v___x_1009_ = ((size_t)1ULL);
v___x_1010_ = lean_usize_add(v_i_1004_, v___x_1009_);
v_i_1004_ = v___x_1010_;
goto _start;
}
else
{
return v___x_1008_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_keys_1012_, lean_object* v_k_1013_, lean_object* v_miss_1014_, lean_object* v_i_1015_){
_start:
{
uint8_t v_miss_boxed_1016_; size_t v_i_boxed_1017_; uint8_t v_res_1018_; lean_object* v_r_1019_; 
v_miss_boxed_1016_ = lean_unbox(v_miss_1014_);
v_i_boxed_1017_ = lean_unbox_usize(v_i_1015_);
lean_dec(v_i_1015_);
v_res_1018_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0_spec__2___redArg(v_keys_1012_, v_k_1013_, v_miss_boxed_1016_, v_i_boxed_1017_);
lean_dec(v_k_1013_);
lean_dec_ref(v_keys_1012_);
v_r_1019_ = lean_box(v_res_1018_);
return v_r_1019_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0___redArg(lean_object* v_x_1020_, size_t v_x_1021_, lean_object* v_x_1022_){
_start:
{
if (lean_ptr_tag(v_x_1020_) == 0)
{
lean_object* v_es_1023_; lean_object* v___x_1024_; size_t v___x_1025_; size_t v___x_1026_; lean_object* v_j_1027_; lean_object* v___x_1028_; 
v_es_1023_ = lean_ctor_get(v_x_1020_, 0);
v___x_1024_ = lean_box(2);
v___x_1025_ = ((size_t)31ULL);
v___x_1026_ = lean_usize_land(v_x_1021_, v___x_1025_);
v_j_1027_ = lean_usize_to_nat(v___x_1026_);
v___x_1028_ = lean_array_get_borrowed(v___x_1024_, v_es_1023_, v_j_1027_);
lean_dec(v_j_1027_);
switch(lean_obj_tag(v___x_1028_))
{
case 0:
{
lean_object* v_key_1029_; uint8_t v___x_1030_; 
v_key_1029_ = lean_ctor_get(v___x_1028_, 0);
v___x_1030_ = lean_name_eq(v_x_1022_, v_key_1029_);
return v___x_1030_;
}
case 1:
{
lean_object* v_node_1031_; size_t v___x_1032_; size_t v___x_1033_; 
v_node_1031_ = lean_ctor_get(v___x_1028_, 0);
v___x_1032_ = ((size_t)5ULL);
v___x_1033_ = lean_usize_shift_right(v_x_1021_, v___x_1032_);
v_x_1020_ = v_node_1031_;
v_x_1021_ = v___x_1033_;
goto _start;
}
case 2:
{
uint8_t v___x_1035_; 
v___x_1035_ = 0;
return v___x_1035_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_1036_; uint8_t v___x_1037_; size_t v_i_1038_; uint8_t v___x_1039_; 
v_ks_1036_ = lean_ctor_get(v_x_1020_, 0);
v___x_1037_ = 0;
v_i_1038_ = ((size_t)0ULL);
v___x_1039_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0_spec__2___redArg(v_ks_1036_, v_x_1022_, v___x_1037_, v_i_1038_);
return v___x_1039_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0___redArg___boxed(lean_object* v_x_1040_, lean_object* v_x_1041_, lean_object* v_x_1042_){
_start:
{
size_t v_x_635__boxed_1043_; uint8_t v_res_1044_; lean_object* v_r_1045_; 
v_x_635__boxed_1043_ = lean_unbox_usize(v_x_1041_);
lean_dec(v_x_1041_);
v_res_1044_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0___redArg(v_x_1040_, v_x_635__boxed_1043_, v_x_1042_);
lean_dec(v_x_1042_);
lean_dec_ref(v_x_1040_);
v_r_1045_ = lean_box(v_res_1044_);
return v_r_1045_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0___redArg(lean_object* v_x_1046_, lean_object* v_x_1047_){
_start:
{
uint64_t v___y_1049_; 
if (lean_obj_tag(v_x_1047_) == 0)
{
uint64_t v___x_1052_; 
v___x_1052_ = 1723ULL;
v___y_1049_ = v___x_1052_;
goto v___jp_1048_;
}
else
{
uint64_t v_hash_1053_; 
v_hash_1053_ = lean_ctor_get_uint64(v_x_1047_, sizeof(void*)*2);
v___y_1049_ = v_hash_1053_;
goto v___jp_1048_;
}
v___jp_1048_:
{
size_t v___x_1050_; uint8_t v___x_1051_; 
v___x_1050_ = lean_uint64_to_usize(v___y_1049_);
v___x_1051_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0___redArg(v_x_1046_, v___x_1050_, v_x_1047_);
return v___x_1051_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0___redArg___boxed(lean_object* v_x_1054_, lean_object* v_x_1055_){
_start:
{
uint8_t v_res_1056_; lean_object* v_r_1057_; 
v_res_1056_ = l_Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0___redArg(v_x_1054_, v_x_1055_);
lean_dec(v_x_1055_);
lean_dec_ref(v_x_1054_);
v_r_1057_ = lean_box(v_res_1056_);
return v_r_1057_;
}
}
static lean_object* _init_l_Lean_registerStructure___closed__0(void){
_start:
{
lean_object* v___x_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; 
v___x_1058_ = l_Lean_instInhabitedStructureState_default;
v___x_1059_ = lean_box(0);
v___x_1060_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1060_, 0, v___x_1059_);
lean_ctor_set(v___x_1060_, 1, v___x_1058_);
return v___x_1060_;
}
}
static lean_object* _init_l_Lean_registerStructure___closed__1(void){
_start:
{
lean_object* v___x_1061_; lean_object* v___x_1062_; 
v___x_1061_ = lean_obj_once(&l_Lean_registerStructure___closed__0, &l_Lean_registerStructure___closed__0_once, _init_l_Lean_registerStructure___closed__0);
v___x_1062_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1061_);
return v___x_1062_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerStructure(lean_object* v_env_1070_, lean_object* v_e_1071_){
_start:
{
lean_object* v___x_1072_; lean_object* v_toEnvExtension_1073_; lean_object* v_addEntryFn_1074_; lean_object* v_asyncMode_1075_; uint8_t v_logWrites_1076_; lean_object* v___x_1077_; uint8_t v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; lean_object* v_state_1081_; lean_object* v_snd_1082_; lean_object* v_structName_1083_; lean_object* v_fields_1084_; uint8_t v___x_1085_; 
v___x_1072_ = l___private_Lean_Structure_0__Lean_structureExt;
v_toEnvExtension_1073_ = lean_ctor_get(v___x_1072_, 0);
v_addEntryFn_1074_ = lean_ctor_get(v___x_1072_, 3);
v_asyncMode_1075_ = lean_ctor_get(v_toEnvExtension_1073_, 2);
v_logWrites_1076_ = lean_ctor_get_uint8(v_toEnvExtension_1073_, sizeof(void*)*6);
v___x_1077_ = lean_box(0);
v___x_1078_ = 0;
v___x_1079_ = lean_obj_once(&l_Lean_registerStructure___closed__1, &l_Lean_registerStructure___closed__1_once, _init_l_Lean_registerStructure___closed__1);
v___x_1080_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1079_, v_toEnvExtension_1073_, v_env_1070_, v_asyncMode_1075_, v___x_1077_, v___x_1078_);
v_state_1081_ = lean_ctor_get(v___x_1080_, 1);
lean_inc(v_state_1081_);
lean_dec(v___x_1080_);
v_snd_1082_ = lean_ctor_get(v_state_1081_, 1);
lean_inc(v_snd_1082_);
lean_dec(v_state_1081_);
v_structName_1083_ = lean_ctor_get(v_e_1071_, 0);
lean_inc(v_structName_1083_);
v_fields_1084_ = lean_ctor_get(v_e_1071_, 1);
lean_inc_ref(v_fields_1084_);
lean_dec_ref(v_e_1071_);
v___x_1085_ = l_Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0___redArg(v_snd_1082_, v_structName_1083_);
lean_dec(v_snd_1082_);
if (v___x_1085_ == 0)
{
size_t v_sz_1086_; size_t v___x_1087_; lean_object* v___x_1088_; lean_object* v___y_1090_; lean_object* v___x_1098_; lean_object* v___x_1099_; uint8_t v___x_1100_; 
v_sz_1086_ = lean_array_size(v_fields_1084_);
v___x_1087_ = ((size_t)0ULL);
lean_inc_ref(v_fields_1084_);
v___x_1088_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_registerStructure_spec__1(v_sz_1086_, v___x_1087_, v_fields_1084_);
v___x_1098_ = lean_array_get_size(v_fields_1084_);
v___x_1099_ = lean_unsigned_to_nat(0u);
v___x_1100_ = lean_nat_dec_eq(v___x_1098_, v___x_1099_);
if (v___x_1100_ == 0)
{
lean_object* v___x_1101_; lean_object* v___y_1103_; lean_object* v___y_1104_; lean_object* v___x_1112_; lean_object* v___x_1113_; lean_object* v___y_1115_; uint8_t v___x_1117_; 
v___x_1101_ = ((lean_object*)(l_Lean_registerStructure___closed__3));
v___x_1112_ = lean_unsigned_to_nat(1u);
v___x_1113_ = lean_nat_sub(v___x_1098_, v___x_1112_);
v___x_1117_ = lean_nat_dec_le(v___x_1099_, v___x_1113_);
if (v___x_1117_ == 0)
{
lean_inc(v___x_1113_);
v___y_1115_ = v___x_1113_;
goto v___jp_1114_;
}
else
{
v___y_1115_ = v___x_1099_;
goto v___jp_1114_;
}
v___jp_1102_:
{
size_t v___x_1105_; lean_object* v___x_1106_; uint8_t v___x_1107_; 
v___x_1105_ = lean_usize_of_nat(v___x_1098_);
v___x_1106_ = lean_usize_to_nat(v___x_1105_);
v___x_1107_ = lean_nat_dec_eq(v___x_1106_, v___x_1098_);
lean_dec(v___x_1106_);
if (v___x_1107_ == 0)
{
lean_object* v___x_1108_; 
v___x_1108_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___x_1101_, v___x_1098_, v_fields_1084_, v___y_1103_, v___y_1104_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_1104_);
v___y_1090_ = v___x_1108_;
goto v___jp_1089_;
}
else
{
size_t v_lo_1109_; size_t v_hi_1110_; lean_object* v___x_1111_; 
v_lo_1109_ = lean_usize_of_nat(v___y_1103_);
lean_dec(v___y_1103_);
v_hi_1110_ = lean_usize_of_nat(v___y_1104_);
lean_dec(v___y_1104_);
v___x_1111_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerStructure_spec__2___redArg(v_fields_1084_, v_lo_1109_, v_hi_1110_, v_lo_1109_, v_lo_1109_);
v___y_1090_ = v___x_1111_;
goto v___jp_1089_;
}
}
v___jp_1114_:
{
uint8_t v___x_1116_; 
v___x_1116_ = lean_nat_dec_le(v___y_1115_, v___x_1113_);
if (v___x_1116_ == 0)
{
lean_dec(v___x_1113_);
lean_inc(v___y_1115_);
v___y_1103_ = v___y_1115_;
v___y_1104_ = v___y_1115_;
goto v___jp_1102_;
}
else
{
v___y_1103_ = v___y_1115_;
v___y_1104_ = v___x_1113_;
goto v___jp_1102_;
}
}
}
else
{
v___y_1090_ = v_fields_1084_;
goto v___jp_1089_;
}
v___jp_1089_:
{
lean_object* v___x_1091_; lean_object* v___x_1092_; lean_object* v___f_1093_; uint8_t v___x_1094_; 
v___x_1091_ = ((lean_object*)(l_Lean_registerStructure___closed__2));
lean_inc(v_structName_1083_);
v___x_1092_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1092_, 0, v_structName_1083_);
lean_ctor_set(v___x_1092_, 1, v___x_1088_);
lean_ctor_set(v___x_1092_, 2, v___y_1090_);
lean_ctor_set(v___x_1092_, 3, v___x_1091_);
lean_inc(v_addEntryFn_1074_);
v___f_1093_ = lean_alloc_closure((void*)(l_Lean_registerStructure___lam__0), 3, 2);
lean_closure_set(v___f_1093_, 0, v_addEntryFn_1074_);
lean_closure_set(v___f_1093_, 1, v___x_1092_);
v___x_1094_ = 1;
if (v_logWrites_1076_ == 0)
{
lean_object* v___x_1095_; 
lean_dec(v_structName_1083_);
lean_inc_ref(v_toEnvExtension_1073_);
v___x_1095_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1073_, v_env_1070_, v___f_1093_, v_asyncMode_1075_, v___x_1077_, v___x_1094_);
return v___x_1095_;
}
else
{
lean_object* v___x_1096_; lean_object* v___x_1097_; 
v___x_1096_ = l_Lean_Environment_logDeclChange(v_env_1070_, v_structName_1083_);
lean_inc_ref(v_toEnvExtension_1073_);
v___x_1097_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1073_, v___x_1096_, v___f_1093_, v_asyncMode_1075_, v___x_1077_, v___x_1094_);
return v___x_1097_;
}
}
}
else
{
lean_object* v___x_1118_; lean_object* v___x_1119_; lean_object* v___x_1120_; lean_object* v___x_1121_; lean_object* v___x_1122_; lean_object* v___x_1123_; lean_object* v___x_1124_; lean_object* v___x_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; lean_object* v___x_1128_; 
lean_dec_ref(v_fields_1084_);
v___x_1118_ = ((lean_object*)(l_Lean_registerStructure___closed__4));
v___x_1119_ = ((lean_object*)(l_Lean_registerStructure___closed__5));
v___x_1120_ = lean_unsigned_to_nat(116u);
v___x_1121_ = lean_unsigned_to_nat(4u);
v___x_1122_ = ((lean_object*)(l_Lean_registerStructure___closed__6));
v___x_1123_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_structName_1083_, v___x_1085_);
v___x_1124_ = lean_string_append(v___x_1122_, v___x_1123_);
lean_dec_ref(v___x_1123_);
v___x_1125_ = ((lean_object*)(l_Lean_registerStructure___closed__7));
v___x_1126_ = lean_string_append(v___x_1124_, v___x_1125_);
v___x_1127_ = l_mkPanicMessageWithDecl(v___x_1118_, v___x_1119_, v___x_1120_, v___x_1121_, v___x_1126_);
lean_dec_ref(v___x_1126_);
v___x_1128_ = lean_panic_fn_borrowed(v_env_1070_, v___x_1127_);
lean_dec_ref(v_env_1070_);
return v___x_1128_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0(lean_object* v_00_u03b2_1129_, lean_object* v_x_1130_, lean_object* v_x_1131_){
_start:
{
uint8_t v___x_1132_; 
v___x_1132_ = l_Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0___redArg(v_x_1130_, v_x_1131_);
return v___x_1132_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0___boxed(lean_object* v_00_u03b2_1133_, lean_object* v_x_1134_, lean_object* v_x_1135_){
_start:
{
uint8_t v_res_1136_; lean_object* v_r_1137_; 
v_res_1136_ = l_Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0(v_00_u03b2_1133_, v_x_1134_, v_x_1135_);
lean_dec(v_x_1135_);
lean_dec_ref(v_x_1134_);
v_r_1137_ = lean_box(v_res_1136_);
return v_r_1137_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerStructure_spec__2(lean_object* v_n_1138_, lean_object* v_as_1139_, size_t v_lo_1140_, size_t v_hi_1141_, size_t v_i_1142_, size_t v_k_1143_, lean_object* v_hli_1144_, lean_object* v_hik_1145_, lean_object* v_hkh_1146_, lean_object* v_hhn_1147_){
_start:
{
lean_object* v___x_1148_; 
v___x_1148_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerStructure_spec__2___redArg(v_as_1139_, v_lo_1140_, v_hi_1141_, v_i_1142_, v_k_1143_);
return v___x_1148_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerStructure_spec__2___boxed(lean_object* v_n_1149_, lean_object* v_as_1150_, lean_object* v_lo_1151_, lean_object* v_hi_1152_, lean_object* v_i_1153_, lean_object* v_k_1154_, lean_object* v_hli_1155_, lean_object* v_hik_1156_, lean_object* v_hkh_1157_, lean_object* v_hhn_1158_){
_start:
{
size_t v_lo_boxed_1159_; size_t v_hi_boxed_1160_; size_t v_i_boxed_1161_; size_t v_k_boxed_1162_; lean_object* v_res_1163_; 
v_lo_boxed_1159_ = lean_unbox_usize(v_lo_1151_);
lean_dec(v_lo_1151_);
v_hi_boxed_1160_ = lean_unbox_usize(v_hi_1152_);
lean_dec(v_hi_1152_);
v_i_boxed_1161_ = lean_unbox_usize(v_i_1153_);
lean_dec(v_i_1153_);
v_k_boxed_1162_ = lean_unbox_usize(v_k_1154_);
lean_dec(v_k_1154_);
v_res_1163_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerStructure_spec__2(v_n_1149_, v_as_1150_, v_lo_boxed_1159_, v_hi_boxed_1160_, v_i_boxed_1161_, v_k_boxed_1162_, v_hli_1155_, v_hik_1156_, v_hkh_1157_, v_hhn_1158_);
lean_dec(v_n_1149_);
return v_res_1163_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0(lean_object* v_00_u03b2_1164_, lean_object* v_x_1165_, size_t v_x_1166_, lean_object* v_x_1167_){
_start:
{
uint8_t v___x_1168_; 
v___x_1168_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0___redArg(v_x_1165_, v_x_1166_, v_x_1167_);
return v___x_1168_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1169_, lean_object* v_x_1170_, lean_object* v_x_1171_, lean_object* v_x_1172_){
_start:
{
size_t v_x_831__boxed_1173_; uint8_t v_res_1174_; lean_object* v_r_1175_; 
v_x_831__boxed_1173_ = lean_unbox_usize(v_x_1171_);
lean_dec(v_x_1171_);
v_res_1174_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0(v_00_u03b2_1169_, v_x_1170_, v_x_831__boxed_1173_, v_x_1172_);
lean_dec(v_x_1172_);
lean_dec_ref(v_x_1170_);
v_r_1175_ = lean_box(v_res_1174_);
return v_r_1175_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_1176_, lean_object* v_keys_1177_, lean_object* v_vals_1178_, lean_object* v_heq_1179_, lean_object* v_k_1180_, uint8_t v_miss_1181_, size_t v_i_1182_){
_start:
{
uint8_t v___x_1183_; 
v___x_1183_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0_spec__2___redArg(v_keys_1177_, v_k_1180_, v_miss_1181_, v_i_1182_);
return v___x_1183_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_1184_, lean_object* v_keys_1185_, lean_object* v_vals_1186_, lean_object* v_heq_1187_, lean_object* v_k_1188_, lean_object* v_miss_1189_, lean_object* v_i_1190_){
_start:
{
uint8_t v_miss_boxed_1191_; size_t v_i_boxed_1192_; uint8_t v_res_1193_; lean_object* v_r_1194_; 
v_miss_boxed_1191_ = lean_unbox(v_miss_1189_);
v_i_boxed_1192_ = lean_unbox_usize(v_i_1190_);
lean_dec(v_i_1190_);
v_res_1193_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_registerStructure_spec__0_spec__0_spec__2(v_00_u03b2_1184_, v_keys_1185_, v_vals_1186_, v_heq_1187_, v_k_1188_, v_miss_boxed_1191_, v_i_boxed_1192_);
lean_dec(v_k_1188_);
lean_dec_ref(v_vals_1186_);
lean_dec_ref(v_keys_1185_);
v_r_1194_ = lean_box(v_res_1193_);
return v_r_1194_;
}
}
LEAN_EXPORT lean_object* l_Lean_setStructureParents___redArg___lam__1(lean_object* v_val_1195_, lean_object* v_parentInfo_1196_, lean_object* v_addEntryFn_1197_, uint8_t v_logWrites_1198_, lean_object* v_toEnvExtension_1199_, lean_object* v_asyncMode_1200_, lean_object* v___x_1201_, lean_object* v_structName_1202_, lean_object* v_x_1203_){
_start:
{
lean_object* v_structName_1204_; lean_object* v_fieldNames_1205_; lean_object* v_fieldInfo_1206_; lean_object* v___x_1208_; uint8_t v_isShared_1209_; uint8_t v_isSharedCheck_1218_; 
v_structName_1204_ = lean_ctor_get(v_val_1195_, 0);
v_fieldNames_1205_ = lean_ctor_get(v_val_1195_, 1);
v_fieldInfo_1206_ = lean_ctor_get(v_val_1195_, 2);
v_isSharedCheck_1218_ = !lean_is_exclusive(v_val_1195_);
if (v_isSharedCheck_1218_ == 0)
{
lean_object* v_unused_1219_; 
v_unused_1219_ = lean_ctor_get(v_val_1195_, 3);
lean_dec(v_unused_1219_);
v___x_1208_ = v_val_1195_;
v_isShared_1209_ = v_isSharedCheck_1218_;
goto v_resetjp_1207_;
}
else
{
lean_inc(v_fieldInfo_1206_);
lean_inc(v_fieldNames_1205_);
lean_inc(v_structName_1204_);
lean_dec(v_val_1195_);
v___x_1208_ = lean_box(0);
v_isShared_1209_ = v_isSharedCheck_1218_;
goto v_resetjp_1207_;
}
v_resetjp_1207_:
{
lean_object* v___x_1211_; 
if (v_isShared_1209_ == 0)
{
lean_ctor_set(v___x_1208_, 3, v_parentInfo_1196_);
v___x_1211_ = v___x_1208_;
goto v_reusejp_1210_;
}
else
{
lean_object* v_reuseFailAlloc_1217_; 
v_reuseFailAlloc_1217_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1217_, 0, v_structName_1204_);
lean_ctor_set(v_reuseFailAlloc_1217_, 1, v_fieldNames_1205_);
lean_ctor_set(v_reuseFailAlloc_1217_, 2, v_fieldInfo_1206_);
lean_ctor_set(v_reuseFailAlloc_1217_, 3, v_parentInfo_1196_);
v___x_1211_ = v_reuseFailAlloc_1217_;
goto v_reusejp_1210_;
}
v_reusejp_1210_:
{
lean_object* v___f_1212_; uint8_t v___x_1213_; 
v___f_1212_ = lean_alloc_closure((void*)(l_Lean_registerStructure___lam__0), 3, 2);
lean_closure_set(v___f_1212_, 0, v_addEntryFn_1197_);
lean_closure_set(v___f_1212_, 1, v___x_1211_);
v___x_1213_ = 1;
if (v_logWrites_1198_ == 0)
{
lean_object* v___x_1214_; 
lean_dec(v_structName_1202_);
v___x_1214_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1199_, v_x_1203_, v___f_1212_, v_asyncMode_1200_, v___x_1201_, v___x_1213_);
return v___x_1214_;
}
else
{
lean_object* v___x_1215_; lean_object* v___x_1216_; 
v___x_1215_ = l_Lean_Environment_logDeclChange(v_x_1203_, v_structName_1202_);
v___x_1216_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1199_, v___x_1215_, v___f_1212_, v_asyncMode_1200_, v___x_1201_, v___x_1213_);
return v___x_1216_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setStructureParents___redArg___lam__1___boxed(lean_object* v_val_1220_, lean_object* v_parentInfo_1221_, lean_object* v_addEntryFn_1222_, lean_object* v_logWrites_1223_, lean_object* v_toEnvExtension_1224_, lean_object* v_asyncMode_1225_, lean_object* v___x_1226_, lean_object* v_structName_1227_, lean_object* v_x_1228_){
_start:
{
uint8_t v_logWrites_boxed_1229_; lean_object* v_res_1230_; 
v_logWrites_boxed_1229_ = lean_unbox(v_logWrites_1223_);
v_res_1230_ = l_Lean_setStructureParents___redArg___lam__1(v_val_1220_, v_parentInfo_1221_, v_addEntryFn_1222_, v_logWrites_boxed_1229_, v_toEnvExtension_1224_, v_asyncMode_1225_, v___x_1226_, v_structName_1227_, v_x_1228_);
lean_dec(v_asyncMode_1225_);
return v_res_1230_;
}
}
static lean_object* _init_l_Lean_setStructureParents___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1232_; lean_object* v___x_1233_; 
v___x_1232_ = ((lean_object*)(l_Lean_setStructureParents___redArg___lam__0___closed__0));
v___x_1233_ = l_Lean_stringToMessageData(v___x_1232_);
return v___x_1233_;
}
}
static lean_object* _init_l_Lean_setStructureParents___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_1235_; lean_object* v___x_1236_; 
v___x_1235_ = ((lean_object*)(l_Lean_setStructureParents___redArg___lam__0___closed__2));
v___x_1236_ = l_Lean_stringToMessageData(v___x_1235_);
return v___x_1236_;
}
}
LEAN_EXPORT lean_object* l_Lean_setStructureParents___redArg___lam__0(lean_object* v___x_1237_, lean_object* v___x_1238_, lean_object* v___x_1239_, lean_object* v_structName_1240_, lean_object* v_parentInfo_1241_, lean_object* v_modifyEnv_1242_, lean_object* v_inst_1243_, lean_object* v_inst_1244_, lean_object* v_____do__lift_1245_){
_start:
{
lean_object* v___x_1246_; lean_object* v_toEnvExtension_1247_; lean_object* v_addEntryFn_1248_; lean_object* v_asyncMode_1249_; uint8_t v_logWrites_1250_; lean_object* v___x_1251_; uint8_t v___x_1252_; lean_object* v___x_1253_; lean_object* v___x_1254_; lean_object* v_state_1255_; lean_object* v___x_1257_; uint8_t v_isShared_1258_; uint8_t v_isSharedCheck_1280_; 
v___x_1246_ = l___private_Lean_Structure_0__Lean_structureExt;
v_toEnvExtension_1247_ = lean_ctor_get(v___x_1246_, 0);
v_addEntryFn_1248_ = lean_ctor_get(v___x_1246_, 3);
v_asyncMode_1249_ = lean_ctor_get(v_toEnvExtension_1247_, 2);
v_logWrites_1250_ = lean_ctor_get_uint8(v_toEnvExtension_1247_, sizeof(void*)*6);
v___x_1251_ = lean_box(0);
v___x_1252_ = 0;
v___x_1253_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1237_);
v___x_1254_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1253_, v_toEnvExtension_1247_, v_____do__lift_1245_, v_asyncMode_1249_, v___x_1251_, v___x_1252_);
lean_dec_ref(v___x_1253_);
v_state_1255_ = lean_ctor_get(v___x_1254_, 1);
v_isSharedCheck_1280_ = !lean_is_exclusive(v___x_1254_);
if (v_isSharedCheck_1280_ == 0)
{
lean_object* v_unused_1281_; 
v_unused_1281_ = lean_ctor_get(v___x_1254_, 0);
lean_dec(v_unused_1281_);
v___x_1257_ = v___x_1254_;
v_isShared_1258_ = v_isSharedCheck_1280_;
goto v_resetjp_1256_;
}
else
{
lean_inc(v_state_1255_);
lean_dec(v___x_1254_);
v___x_1257_ = lean_box(0);
v_isShared_1258_ = v_isSharedCheck_1280_;
goto v_resetjp_1256_;
}
v_resetjp_1256_:
{
lean_object* v_snd_1259_; lean_object* v___x_1261_; uint8_t v_isShared_1262_; uint8_t v_isSharedCheck_1278_; 
v_snd_1259_ = lean_ctor_get(v_state_1255_, 1);
v_isSharedCheck_1278_ = !lean_is_exclusive(v_state_1255_);
if (v_isSharedCheck_1278_ == 0)
{
lean_object* v_unused_1279_; 
v_unused_1279_ = lean_ctor_get(v_state_1255_, 0);
lean_dec(v_unused_1279_);
v___x_1261_ = v_state_1255_;
v_isShared_1262_ = v_isSharedCheck_1278_;
goto v_resetjp_1260_;
}
else
{
lean_inc(v_snd_1259_);
lean_dec(v_state_1255_);
v___x_1261_ = lean_box(0);
v_isShared_1262_ = v_isSharedCheck_1278_;
goto v_resetjp_1260_;
}
v_resetjp_1260_:
{
lean_object* v___x_1263_; 
lean_inc(v_structName_1240_);
v___x_1263_ = l_Lean_PersistentHashMap_find_x3f___redArg(v___x_1238_, v___x_1239_, v_snd_1259_, v_structName_1240_);
lean_dec(v_snd_1259_);
if (lean_obj_tag(v___x_1263_) == 1)
{
lean_object* v_val_1264_; lean_object* v___x_1265_; lean_object* v___f_1266_; lean_object* v___x_1267_; 
lean_del_object(v___x_1261_);
lean_del_object(v___x_1257_);
lean_dec_ref(v_inst_1244_);
lean_dec_ref(v_inst_1243_);
v_val_1264_ = lean_ctor_get(v___x_1263_, 0);
lean_inc(v_val_1264_);
lean_dec_ref_known(v___x_1263_, 1);
v___x_1265_ = lean_box(v_logWrites_1250_);
lean_inc(v_asyncMode_1249_);
lean_inc_ref(v_toEnvExtension_1247_);
lean_inc(v_addEntryFn_1248_);
v___f_1266_ = lean_alloc_closure((void*)(l_Lean_setStructureParents___redArg___lam__1___boxed), 9, 8);
lean_closure_set(v___f_1266_, 0, v_val_1264_);
lean_closure_set(v___f_1266_, 1, v_parentInfo_1241_);
lean_closure_set(v___f_1266_, 2, v_addEntryFn_1248_);
lean_closure_set(v___f_1266_, 3, v___x_1265_);
lean_closure_set(v___f_1266_, 4, v_toEnvExtension_1247_);
lean_closure_set(v___f_1266_, 5, v_asyncMode_1249_);
lean_closure_set(v___f_1266_, 6, v___x_1251_);
lean_closure_set(v___f_1266_, 7, v_structName_1240_);
v___x_1267_ = lean_apply_1(v_modifyEnv_1242_, v___f_1266_);
return v___x_1267_;
}
else
{
lean_object* v___x_1268_; lean_object* v___x_1269_; lean_object* v___x_1271_; 
lean_dec(v___x_1263_);
lean_dec(v_modifyEnv_1242_);
lean_dec_ref(v_parentInfo_1241_);
v___x_1268_ = lean_obj_once(&l_Lean_setStructureParents___redArg___lam__0___closed__1, &l_Lean_setStructureParents___redArg___lam__0___closed__1_once, _init_l_Lean_setStructureParents___redArg___lam__0___closed__1);
v___x_1269_ = l_Lean_MessageData_ofName(v_structName_1240_);
if (v_isShared_1262_ == 0)
{
lean_ctor_set_tag(v___x_1261_, 8);
lean_ctor_set(v___x_1261_, 1, v___x_1269_);
lean_ctor_set(v___x_1261_, 0, v___x_1268_);
v___x_1271_ = v___x_1261_;
goto v_reusejp_1270_;
}
else
{
lean_object* v_reuseFailAlloc_1277_; 
v_reuseFailAlloc_1277_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1277_, 0, v___x_1268_);
lean_ctor_set(v_reuseFailAlloc_1277_, 1, v___x_1269_);
v___x_1271_ = v_reuseFailAlloc_1277_;
goto v_reusejp_1270_;
}
v_reusejp_1270_:
{
lean_object* v___x_1272_; lean_object* v___x_1274_; 
v___x_1272_ = lean_obj_once(&l_Lean_setStructureParents___redArg___lam__0___closed__3, &l_Lean_setStructureParents___redArg___lam__0___closed__3_once, _init_l_Lean_setStructureParents___redArg___lam__0___closed__3);
if (v_isShared_1258_ == 0)
{
lean_ctor_set_tag(v___x_1257_, 8);
lean_ctor_set(v___x_1257_, 1, v___x_1272_);
lean_ctor_set(v___x_1257_, 0, v___x_1271_);
v___x_1274_ = v___x_1257_;
goto v_reusejp_1273_;
}
else
{
lean_object* v_reuseFailAlloc_1276_; 
v_reuseFailAlloc_1276_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1276_, 0, v___x_1271_);
lean_ctor_set(v_reuseFailAlloc_1276_, 1, v___x_1272_);
v___x_1274_ = v_reuseFailAlloc_1276_;
goto v_reusejp_1273_;
}
v_reusejp_1273_:
{
lean_object* v___x_1275_; 
v___x_1275_ = l_Lean_throwError___redArg(v_inst_1243_, v_inst_1244_, v___x_1274_);
return v___x_1275_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setStructureParents___redArg___lam__0___boxed(lean_object* v___x_1282_, lean_object* v___x_1283_, lean_object* v___x_1284_, lean_object* v_structName_1285_, lean_object* v_parentInfo_1286_, lean_object* v_modifyEnv_1287_, lean_object* v_inst_1288_, lean_object* v_inst_1289_, lean_object* v_____do__lift_1290_){
_start:
{
lean_object* v_res_1291_; 
v_res_1291_ = l_Lean_setStructureParents___redArg___lam__0(v___x_1282_, v___x_1283_, v___x_1284_, v_structName_1285_, v_parentInfo_1286_, v_modifyEnv_1287_, v_inst_1288_, v_inst_1289_, v_____do__lift_1290_);
lean_dec_ref(v_____do__lift_1290_);
return v_res_1291_;
}
}
LEAN_EXPORT lean_object* l_Lean_setStructureParents___redArg(lean_object* v_inst_1294_, lean_object* v_inst_1295_, lean_object* v_inst_1296_, lean_object* v_structName_1297_, lean_object* v_parentInfo_1298_){
_start:
{
lean_object* v_toBind_1299_; lean_object* v_getEnv_1300_; lean_object* v_modifyEnv_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; lean_object* v___f_1305_; lean_object* v___x_1306_; 
v_toBind_1299_ = lean_ctor_get(v_inst_1294_, 1);
lean_inc(v_toBind_1299_);
v_getEnv_1300_ = lean_ctor_get(v_inst_1295_, 0);
lean_inc(v_getEnv_1300_);
v_modifyEnv_1301_ = lean_ctor_get(v_inst_1295_, 1);
lean_inc(v_modifyEnv_1301_);
lean_dec_ref(v_inst_1295_);
v___x_1302_ = ((lean_object*)(l_Lean_setStructureParents___redArg___closed__0));
v___x_1303_ = ((lean_object*)(l_Lean_setStructureParents___redArg___closed__1));
v___x_1304_ = lean_obj_once(&l_Lean_registerStructure___closed__0, &l_Lean_registerStructure___closed__0_once, _init_l_Lean_registerStructure___closed__0);
v___f_1305_ = lean_alloc_closure((void*)(l_Lean_setStructureParents___redArg___lam__0___boxed), 9, 8);
lean_closure_set(v___f_1305_, 0, v___x_1304_);
lean_closure_set(v___f_1305_, 1, v___x_1302_);
lean_closure_set(v___f_1305_, 2, v___x_1303_);
lean_closure_set(v___f_1305_, 3, v_structName_1297_);
lean_closure_set(v___f_1305_, 4, v_parentInfo_1298_);
lean_closure_set(v___f_1305_, 5, v_modifyEnv_1301_);
lean_closure_set(v___f_1305_, 6, v_inst_1294_);
lean_closure_set(v___f_1305_, 7, v_inst_1296_);
v___x_1306_ = lean_apply_4(v_toBind_1299_, lean_box(0), lean_box(0), v_getEnv_1300_, v___f_1305_);
return v___x_1306_;
}
}
LEAN_EXPORT lean_object* l_Lean_setStructureParents(lean_object* v_m_1307_, lean_object* v_inst_1308_, lean_object* v_inst_1309_, lean_object* v_inst_1310_, lean_object* v_structName_1311_, lean_object* v_parentInfo_1312_){
_start:
{
lean_object* v___x_1313_; 
v___x_1313_ = l_Lean_setStructureParents___redArg(v_inst_1308_, v_inst_1309_, v_inst_1310_, v_structName_1311_, v_parentInfo_1312_);
return v___x_1313_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_getStructureInfo_x3f_spec__1___redArg(lean_object* v_as_1314_, lean_object* v_k_1315_, lean_object* v_x_1316_, lean_object* v_x_1317_){
_start:
{
lean_object* v___x_1318_; lean_object* v___x_1319_; lean_object* v_m_1320_; lean_object* v_a_1321_; uint8_t v___x_1322_; 
v___x_1318_ = lean_nat_add(v_x_1316_, v_x_1317_);
v___x_1319_ = lean_unsigned_to_nat(1u);
v_m_1320_ = lean_nat_shiftr(v___x_1318_, v___x_1319_);
lean_dec(v___x_1318_);
v_a_1321_ = lean_array_fget_borrowed(v_as_1314_, v_m_1320_);
v___x_1322_ = l_Lean_StructureInfo_lt(v_a_1321_, v_k_1315_);
if (v___x_1322_ == 0)
{
uint8_t v___x_1323_; 
lean_dec(v_x_1317_);
v___x_1323_ = l_Lean_StructureInfo_lt(v_k_1315_, v_a_1321_);
if (v___x_1323_ == 0)
{
lean_object* v___x_1324_; 
lean_dec(v_m_1320_);
lean_dec(v_x_1316_);
lean_inc(v_a_1321_);
v___x_1324_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1324_, 0, v_a_1321_);
return v___x_1324_;
}
else
{
lean_object* v___x_1325_; uint8_t v___x_1326_; 
v___x_1325_ = lean_unsigned_to_nat(0u);
v___x_1326_ = lean_nat_dec_eq(v_m_1320_, v___x_1325_);
if (v___x_1326_ == 0)
{
lean_object* v___x_1327_; uint8_t v___x_1328_; 
v___x_1327_ = lean_nat_sub(v_m_1320_, v___x_1319_);
lean_dec(v_m_1320_);
v___x_1328_ = lean_nat_dec_lt(v___x_1327_, v_x_1316_);
if (v___x_1328_ == 0)
{
v_x_1317_ = v___x_1327_;
goto _start;
}
else
{
lean_object* v___x_1330_; 
lean_dec(v___x_1327_);
lean_dec(v_x_1316_);
v___x_1330_ = lean_box(0);
return v___x_1330_;
}
}
else
{
lean_object* v___x_1331_; 
lean_dec(v_m_1320_);
lean_dec(v_x_1316_);
v___x_1331_ = lean_box(0);
return v___x_1331_;
}
}
}
else
{
uint8_t v___x_1332_; 
lean_dec(v_x_1316_);
v___x_1332_ = lean_nat_dec_lt(v_m_1320_, v_x_1317_);
if (v___x_1332_ == 0)
{
lean_object* v___x_1333_; 
lean_dec(v_m_1320_);
lean_dec(v_x_1317_);
v___x_1333_ = lean_box(0);
return v___x_1333_;
}
else
{
lean_object* v___x_1334_; 
v___x_1334_ = lean_nat_add(v_m_1320_, v___x_1319_);
lean_dec(v_m_1320_);
v_x_1316_ = v___x_1334_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_getStructureInfo_x3f_spec__1___redArg___boxed(lean_object* v_as_1336_, lean_object* v_k_1337_, lean_object* v_x_1338_, lean_object* v_x_1339_){
_start:
{
lean_object* v_res_1340_; 
v_res_1340_ = l_Array_binSearchAux___at___00Lean_getStructureInfo_x3f_spec__1___redArg(v_as_1336_, v_k_1337_, v_x_1338_, v_x_1339_);
lean_dec_ref(v_k_1337_);
lean_dec_ref(v_as_1336_);
return v_res_1340_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_1341_, lean_object* v_vals_1342_, lean_object* v_k_1343_, lean_object* v_miss_1344_, size_t v_i_1345_){
_start:
{
size_t v___x_1346_; uint8_t v___x_1347_; 
v___x_1346_ = lean_array_size(v_keys_1341_);
v___x_1347_ = lean_usize_dec_lt(v_i_1345_, v___x_1346_);
if (v___x_1347_ == 0)
{
lean_inc(v_miss_1344_);
return v_miss_1344_;
}
else
{
lean_object* v_key_1348_; uint8_t v___x_1349_; 
v_key_1348_ = lean_array_uget_borrowed(v_keys_1341_, v_i_1345_);
v___x_1349_ = lean_name_eq(v_k_1343_, v_key_1348_);
if (v___x_1349_ == 0)
{
size_t v___x_1350_; size_t v___x_1351_; 
v___x_1350_ = ((size_t)1ULL);
v___x_1351_ = lean_usize_add(v_i_1345_, v___x_1350_);
v_i_1345_ = v___x_1351_;
goto _start;
}
else
{
lean_object* v___x_1353_; lean_object* v___x_1354_; 
v___x_1353_ = lean_array_uget_borrowed(v_vals_1342_, v_i_1345_);
lean_inc(v___x_1353_);
v___x_1354_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1354_, 0, v___x_1353_);
return v___x_1354_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_1355_, lean_object* v_vals_1356_, lean_object* v_k_1357_, lean_object* v_miss_1358_, lean_object* v_i_1359_){
_start:
{
size_t v_i_boxed_1360_; lean_object* v_res_1361_; 
v_i_boxed_1360_ = lean_unbox_usize(v_i_1359_);
lean_dec(v_i_1359_);
v_res_1361_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0_spec__1___redArg(v_keys_1355_, v_vals_1356_, v_k_1357_, v_miss_1358_, v_i_boxed_1360_);
lean_dec(v_miss_1358_);
lean_dec(v_k_1357_);
lean_dec_ref(v_vals_1356_);
lean_dec_ref(v_keys_1355_);
return v_res_1361_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0___redArg(lean_object* v_x_1362_, size_t v_x_1363_, lean_object* v_x_1364_){
_start:
{
if (lean_ptr_tag(v_x_1362_) == 0)
{
lean_object* v_es_1365_; lean_object* v___x_1366_; size_t v___x_1367_; size_t v___x_1368_; lean_object* v_j_1369_; lean_object* v___x_1370_; 
v_es_1365_ = lean_ctor_get(v_x_1362_, 0);
v___x_1366_ = lean_box(2);
v___x_1367_ = ((size_t)31ULL);
v___x_1368_ = lean_usize_land(v_x_1363_, v___x_1367_);
v_j_1369_ = lean_usize_to_nat(v___x_1368_);
v___x_1370_ = lean_array_get_borrowed(v___x_1366_, v_es_1365_, v_j_1369_);
lean_dec(v_j_1369_);
switch(lean_obj_tag(v___x_1370_))
{
case 0:
{
lean_object* v_key_1371_; lean_object* v_val_1372_; uint8_t v___x_1373_; 
v_key_1371_ = lean_ctor_get(v___x_1370_, 0);
v_val_1372_ = lean_ctor_get(v___x_1370_, 1);
v___x_1373_ = lean_name_eq(v_x_1364_, v_key_1371_);
if (v___x_1373_ == 0)
{
lean_object* v___x_1374_; 
v___x_1374_ = lean_box(0);
return v___x_1374_;
}
else
{
lean_object* v___x_1375_; 
lean_inc(v_val_1372_);
v___x_1375_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1375_, 0, v_val_1372_);
return v___x_1375_;
}
}
case 1:
{
lean_object* v_node_1376_; size_t v___x_1377_; size_t v___x_1378_; 
v_node_1376_ = lean_ctor_get(v___x_1370_, 0);
v___x_1377_ = ((size_t)5ULL);
v___x_1378_ = lean_usize_shift_right(v_x_1363_, v___x_1377_);
v_x_1362_ = v_node_1376_;
v_x_1363_ = v___x_1378_;
goto _start;
}
case 2:
{
lean_object* v___x_1380_; 
v___x_1380_ = lean_box(0);
return v___x_1380_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_1381_; lean_object* v_vs_1382_; lean_object* v___x_1383_; size_t v_i_1384_; lean_object* v___x_1385_; 
v_ks_1381_ = lean_ctor_get(v_x_1362_, 0);
v_vs_1382_ = lean_ctor_get(v_x_1362_, 1);
v___x_1383_ = lean_box(0);
v_i_1384_ = ((size_t)0ULL);
v___x_1385_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0_spec__1___redArg(v_ks_1381_, v_vs_1382_, v_x_1364_, v___x_1383_, v_i_1384_);
return v___x_1385_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_1386_, lean_object* v_x_1387_, lean_object* v_x_1388_){
_start:
{
size_t v_x_423__boxed_1389_; lean_object* v_res_1390_; 
v_x_423__boxed_1389_ = lean_unbox_usize(v_x_1387_);
lean_dec(v_x_1387_);
v_res_1390_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0___redArg(v_x_1386_, v_x_423__boxed_1389_, v_x_1388_);
lean_dec(v_x_1388_);
lean_dec_ref(v_x_1386_);
return v_res_1390_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0___redArg(lean_object* v_x_1391_, lean_object* v_x_1392_){
_start:
{
uint64_t v___y_1394_; 
if (lean_obj_tag(v_x_1392_) == 0)
{
uint64_t v___x_1397_; 
v___x_1397_ = 1723ULL;
v___y_1394_ = v___x_1397_;
goto v___jp_1393_;
}
else
{
uint64_t v_hash_1398_; 
v_hash_1398_ = lean_ctor_get_uint64(v_x_1392_, sizeof(void*)*2);
v___y_1394_ = v_hash_1398_;
goto v___jp_1393_;
}
v___jp_1393_:
{
size_t v___x_1395_; lean_object* v___x_1396_; 
v___x_1395_ = lean_uint64_to_usize(v___y_1394_);
v___x_1396_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0___redArg(v_x_1391_, v___x_1395_, v_x_1392_);
return v___x_1396_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0___redArg___boxed(lean_object* v_x_1399_, lean_object* v_x_1400_){
_start:
{
lean_object* v_res_1401_; 
v_res_1401_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0___redArg(v_x_1399_, v_x_1400_);
lean_dec(v_x_1400_);
lean_dec_ref(v_x_1399_);
return v_res_1401_;
}
}
LEAN_EXPORT lean_object* l_Lean_getStructureInfo_x3f(lean_object* v_env_1402_, lean_object* v_structName_1403_){
_start:
{
lean_object* v___x_1404_; lean_object* v___x_1405_; 
v___x_1404_ = lean_obj_once(&l_Lean_registerStructure___closed__0, &l_Lean_registerStructure___closed__0_once, _init_l_Lean_registerStructure___closed__0);
v___x_1405_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1402_, v_structName_1403_);
if (!lean_is_scalar(v___x_1405_))
{
lean_object* v_val_1416_; lean_object* v___x_1417_; uint8_t v___x_1418_; lean_object* v___x_1419_; lean_object* v___x_1420_; lean_object* v___x_1421_; uint8_t v___x_1422_; 
v_val_1416_ = lean_ctor_get(v___x_1405_, 0);
lean_inc(v_val_1416_);
lean_dec_ref_known(v___x_1405_, 1);
v___x_1417_ = l___private_Lean_Structure_0__Lean_structureExt;
v___x_1418_ = 0;
v___x_1419_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_1404_, v___x_1417_, v_env_1402_, v_val_1416_, v___x_1418_);
lean_dec(v_val_1416_);
v___x_1420_ = lean_unsigned_to_nat(0u);
v___x_1421_ = lean_array_get_size(v___x_1419_);
v___x_1422_ = lean_nat_dec_lt(v___x_1420_, v___x_1421_);
if (v___x_1422_ == 0)
{
lean_object* v___x_1423_; 
lean_dec_ref(v___x_1419_);
lean_dec(v_structName_1403_);
v___x_1423_ = lean_box(0);
return v___x_1423_;
}
else
{
lean_object* v___x_1424_; lean_object* v___x_1425_; uint8_t v___x_1426_; 
v___x_1424_ = lean_unsigned_to_nat(1u);
v___x_1425_ = lean_nat_sub(v___x_1421_, v___x_1424_);
v___x_1426_ = lean_nat_dec_le(v___x_1420_, v___x_1425_);
if (v___x_1426_ == 0)
{
lean_object* v___x_1427_; 
lean_dec(v___x_1425_);
lean_dec_ref(v___x_1419_);
lean_dec(v_structName_1403_);
v___x_1427_ = lean_box(0);
return v___x_1427_;
}
else
{
lean_object* v___x_1428_; lean_object* v___x_1429_; lean_object* v___x_1430_; 
v___x_1428_ = ((lean_object*)(l_Lean_instInhabitedStructureInfo_default___closed__0));
v___x_1429_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1429_, 0, v_structName_1403_);
lean_ctor_set(v___x_1429_, 1, v___x_1428_);
lean_ctor_set(v___x_1429_, 2, v___x_1428_);
lean_ctor_set(v___x_1429_, 3, v___x_1428_);
v___x_1430_ = l_Array_binSearchAux___at___00Lean_getStructureInfo_x3f_spec__1___redArg(v___x_1419_, v___x_1429_, v___x_1420_, v___x_1425_);
lean_dec_ref_known(v___x_1429_, 4);
lean_dec_ref(v___x_1419_);
return v___x_1430_;
}
}
}
else
{
lean_object* v___x_1406_; lean_object* v_toEnvExtension_1407_; lean_object* v_asyncMode_1408_; lean_object* v___x_1409_; uint8_t v___x_1410_; lean_object* v___x_1411_; lean_object* v___x_1412_; lean_object* v_state_1413_; lean_object* v_snd_1414_; lean_object* v___x_1415_; 
v___x_1406_ = l___private_Lean_Structure_0__Lean_structureExt;
v_toEnvExtension_1407_ = lean_ctor_get(v___x_1406_, 0);
v_asyncMode_1408_ = lean_ctor_get(v_toEnvExtension_1407_, 2);
v___x_1409_ = lean_box(0);
v___x_1410_ = 0;
v___x_1411_ = lean_obj_once(&l_Lean_registerStructure___closed__1, &l_Lean_registerStructure___closed__1_once, _init_l_Lean_registerStructure___closed__1);
v___x_1412_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1411_, v_toEnvExtension_1407_, v_env_1402_, v_asyncMode_1408_, v___x_1409_, v___x_1410_);
v_state_1413_ = lean_ctor_get(v___x_1412_, 1);
lean_inc(v_state_1413_);
lean_dec(v___x_1412_);
v_snd_1414_ = lean_ctor_get(v_state_1413_, 1);
lean_inc(v_snd_1414_);
lean_dec(v_state_1413_);
v___x_1415_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0___redArg(v_snd_1414_, v_structName_1403_);
lean_dec(v_structName_1403_);
lean_dec(v_snd_1414_);
return v___x_1415_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getStructureInfo_x3f___boxed(lean_object* v_env_1431_, lean_object* v_structName_1432_){
_start:
{
lean_object* v_res_1433_; 
v_res_1433_ = l_Lean_getStructureInfo_x3f(v_env_1431_, v_structName_1432_);
lean_dec_ref(v_env_1431_);
return v_res_1433_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0(lean_object* v_00_u03b2_1434_, lean_object* v_x_1435_, lean_object* v_x_1436_){
_start:
{
lean_object* v___x_1437_; 
v___x_1437_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0___redArg(v_x_1435_, v_x_1436_);
return v___x_1437_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0___boxed(lean_object* v_00_u03b2_1438_, lean_object* v_x_1439_, lean_object* v_x_1440_){
_start:
{
lean_object* v_res_1441_; 
v_res_1441_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0(v_00_u03b2_1438_, v_x_1439_, v_x_1440_);
lean_dec(v_x_1440_);
lean_dec_ref(v_x_1439_);
return v_res_1441_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_getStructureInfo_x3f_spec__1(lean_object* v_as_1442_, lean_object* v_k_1443_, lean_object* v_x_1444_, lean_object* v_x_1445_, lean_object* v_x_1446_){
_start:
{
lean_object* v___x_1447_; 
v___x_1447_ = l_Array_binSearchAux___at___00Lean_getStructureInfo_x3f_spec__1___redArg(v_as_1442_, v_k_1443_, v_x_1444_, v_x_1445_);
return v___x_1447_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_getStructureInfo_x3f_spec__1___boxed(lean_object* v_as_1448_, lean_object* v_k_1449_, lean_object* v_x_1450_, lean_object* v_x_1451_, lean_object* v_x_1452_){
_start:
{
lean_object* v_res_1453_; 
v_res_1453_ = l_Array_binSearchAux___at___00Lean_getStructureInfo_x3f_spec__1(v_as_1448_, v_k_1449_, v_x_1450_, v_x_1451_, v_x_1452_);
lean_dec_ref(v_k_1449_);
lean_dec_ref(v_as_1448_);
return v_res_1453_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0(lean_object* v_00_u03b2_1454_, lean_object* v_x_1455_, size_t v_x_1456_, lean_object* v_x_1457_){
_start:
{
lean_object* v___x_1458_; 
v___x_1458_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0___redArg(v_x_1455_, v_x_1456_, v_x_1457_);
return v___x_1458_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1459_, lean_object* v_x_1460_, lean_object* v_x_1461_, lean_object* v_x_1462_){
_start:
{
size_t v_x_560__boxed_1463_; lean_object* v_res_1464_; 
v_x_560__boxed_1463_ = lean_unbox_usize(v_x_1461_);
lean_dec(v_x_1461_);
v_res_1464_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0(v_00_u03b2_1459_, v_x_1460_, v_x_560__boxed_1463_, v_x_1462_);
lean_dec(v_x_1462_);
lean_dec_ref(v_x_1460_);
return v_res_1464_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1465_, lean_object* v_keys_1466_, lean_object* v_vals_1467_, lean_object* v_heq_1468_, lean_object* v_k_1469_, lean_object* v_miss_1470_, size_t v_i_1471_){
_start:
{
lean_object* v___x_1472_; 
v___x_1472_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0_spec__1___redArg(v_keys_1466_, v_vals_1467_, v_k_1469_, v_miss_1470_, v_i_1471_);
return v___x_1472_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1473_, lean_object* v_keys_1474_, lean_object* v_vals_1475_, lean_object* v_heq_1476_, lean_object* v_k_1477_, lean_object* v_miss_1478_, lean_object* v_i_1479_){
_start:
{
size_t v_i_boxed_1480_; lean_object* v_res_1481_; 
v_i_boxed_1480_ = lean_unbox_usize(v_i_1479_);
lean_dec(v_i_1479_);
v_res_1481_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0_spec__0_spec__1(v_00_u03b2_1473_, v_keys_1474_, v_vals_1475_, v_heq_1476_, v_k_1477_, v_miss_1478_, v_i_boxed_1480_);
lean_dec(v_miss_1478_);
lean_dec(v_k_1477_);
lean_dec_ref(v_vals_1475_);
lean_dec_ref(v_keys_1474_);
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
v___x_1491_ = ((lean_object*)(l_Lean_registerStructure___closed__4));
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
v___x_1510_ = ((lean_object*)(l_Lean_registerStructure___closed__4));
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
v___x_1517_ = ((lean_object*)(l_Lean_registerStructure___closed__4));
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
v___x_2180_ = ((lean_object*)(l_Lean_registerStructure___closed__4));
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Structure_0__Lean_initFn___lam__0_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2_(lean_object* v___x_2243_){
_start:
{
uint8_t v_tag_2245_; 
v_tag_2245_ = 0;
struct lean_results_1 _res = {v___x_2243_, v_tag_2245_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn___lam__0_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2____boxed(lean_object* v___x_2246_, lean_object* v___y_2247_){
_start:
{
lean_object* v_res_2248_; 
{
struct lean_results_1 _res = l___private_Lean_Structure_0__Lean_initFn___lam__0_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2_(v___x_2246_);
v_res_2248_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2248_, 0, _res.v0);
}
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_2256_; lean_object* v___x_2257_; lean_object* v___x_2258_; lean_object* v___x_2259_; uint8_t v___x_2260_; uint8_t v___x_2261_; 
v___f_2256_ = lean_obj_once(&l___private_Lean_Structure_0__Lean_initFn___closed__0_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2_, &l___private_Lean_Structure_0__Lean_initFn___closed__0_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2__once, _init_l___private_Lean_Structure_0__Lean_initFn___closed__0_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2_);
v___x_2257_ = lean_box(0);
v___x_2258_ = lean_box(1);
v___x_2259_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_initFn___closed__2_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2_));
v___x_2260_ = 0;
v___x_2261_ = 1;
return l_Lean_registerEnvExtension___redArg(v___f_2256_, v___x_2257_, v___x_2258_, v___x_2259_, v___x_2260_, v___x_2261_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2____boxed(lean_object* v_a_2264_){
_start:
{
lean_object* v_res_2265_; 
{
struct lean_results_1 _res = l___private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2_();
v_res_2265_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2265_, 0, _res.v0);
}
return v_res_2265_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_getStructureResolutionOrder_x3f(lean_object* v_env_2266_, lean_object* v_structName_2267_){
_start:
{
lean_object* v___x_2268_; lean_object* v_asyncMode_2269_; lean_object* v___x_2270_; lean_object* v___x_2271_; uint8_t v___x_2272_; lean_object* v___x_2273_; lean_object* v___x_2274_; 
v___x_2268_ = l_Lean_structureResolutionExt;
v_asyncMode_2269_ = lean_ctor_get(v___x_2268_, 2);
v___x_2270_ = l_Lean_instInhabitedStructureResolutionState_default;
v___x_2271_ = lean_box(0);
v___x_2272_ = 0;
v___x_2273_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2270_, v___x_2268_, v_env_2266_, v_asyncMode_2269_, v___x_2271_, v___x_2272_);
v___x_2274_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_getStructureInfo_x3f_spec__0___redArg(v___x_2273_, v_structName_2267_);
lean_dec(v___x_2273_);
return v___x_2274_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_getStructureResolutionOrder_x3f___boxed(lean_object* v_env_2275_, lean_object* v_structName_2276_){
_start:
{
lean_object* v_res_2277_; 
v_res_2277_ = l___private_Lean_Structure_0__Lean_getStructureResolutionOrder_x3f(v_env_2275_, v_structName_2276_);
lean_dec(v_structName_2276_);
lean_dec_ref(v_env_2275_);
return v_res_2277_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_setStructureResolutionOrder___redArg___lam__0(lean_object* v___x_2278_, lean_object* v___x_2279_, lean_object* v_structName_2280_, lean_object* v_resolutionOrder_2281_, lean_object* v_s_2282_){
_start:
{
lean_object* v___x_2283_; 
v___x_2283_ = l_Lean_PersistentHashMap_insert___redArg(v___x_2278_, v___x_2279_, v_s_2282_, v_structName_2280_, v_resolutionOrder_2281_);
return v___x_2283_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_setStructureResolutionOrder___redArg___lam__1(lean_object* v___f_2284_, lean_object* v_env_2285_){
_start:
{
lean_object* v___x_2286_; lean_object* v_asyncMode_2287_; lean_object* v___x_2288_; uint8_t v___x_2289_; lean_object* v___x_2290_; 
v___x_2286_ = l_Lean_structureResolutionExt;
v_asyncMode_2287_ = lean_ctor_get(v___x_2286_, 2);
v___x_2288_ = lean_box(0);
v___x_2289_ = 1;
v___x_2290_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v___x_2286_, v_env_2285_, v___f_2284_, v_asyncMode_2287_, v___x_2288_, v___x_2289_);
return v___x_2290_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_setStructureResolutionOrder___redArg(lean_object* v_inst_2291_, lean_object* v_structName_2292_, lean_object* v_resolutionOrder_2293_){
_start:
{
lean_object* v_modifyEnv_2294_; lean_object* v___x_2295_; lean_object* v___x_2296_; lean_object* v___f_2297_; lean_object* v___f_2298_; lean_object* v___x_2299_; 
v_modifyEnv_2294_ = lean_ctor_get(v_inst_2291_, 1);
lean_inc(v_modifyEnv_2294_);
lean_dec_ref(v_inst_2291_);
v___x_2295_ = ((lean_object*)(l_Lean_setStructureParents___redArg___closed__0));
v___x_2296_ = ((lean_object*)(l_Lean_setStructureParents___redArg___closed__1));
v___f_2297_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_setStructureResolutionOrder___redArg___lam__0), 5, 4);
lean_closure_set(v___f_2297_, 0, v___x_2295_);
lean_closure_set(v___f_2297_, 1, v___x_2296_);
lean_closure_set(v___f_2297_, 2, v_structName_2292_);
lean_closure_set(v___f_2297_, 3, v_resolutionOrder_2293_);
v___f_2298_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_setStructureResolutionOrder___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2298_, 0, v___f_2297_);
v___x_2299_ = lean_apply_1(v_modifyEnv_2294_, v___f_2298_);
return v___x_2299_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_setStructureResolutionOrder(lean_object* v_m_2300_, lean_object* v_inst_2301_, lean_object* v_structName_2302_, lean_object* v_resolutionOrder_2303_){
_start:
{
lean_object* v___x_2304_; 
v___x_2304_ = l___private_Lean_Structure_0__Lean_setStructureResolutionOrder___redArg(v_inst_2301_, v_structName_2302_, v_resolutionOrder_2303_);
return v___x_2304_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__0(lean_object* v___x_2322_, lean_object* v_resOrders_2323_, lean_object* v___x_2324_, lean_object* v_toPure_2325_, lean_object* v_____s_2326_){
_start:
{
lean_object* v_fst_2327_; lean_object* v___x_2329_; uint8_t v_isShared_2330_; uint8_t v_isSharedCheck_2342_; 
v_fst_2327_ = lean_ctor_get(v_____s_2326_, 0);
v_isSharedCheck_2342_ = !lean_is_exclusive(v_____s_2326_);
if (v_isSharedCheck_2342_ == 0)
{
lean_object* v_unused_2343_; 
v_unused_2343_ = lean_ctor_get(v_____s_2326_, 1);
lean_dec(v_unused_2343_);
v___x_2329_ = v_____s_2326_;
v_isShared_2330_ = v_isSharedCheck_2342_;
goto v_resetjp_2328_;
}
else
{
lean_inc(v_fst_2327_);
lean_dec(v_____s_2326_);
v___x_2329_ = lean_box(0);
v_isShared_2330_ = v_isSharedCheck_2342_;
goto v_resetjp_2328_;
}
v_resetjp_2328_:
{
if (!lean_is_scalar(v_fst_2327_))
{
lean_object* v_val_2340_; lean_object* v___x_2341_; 
lean_del_object(v___x_2329_);
v_val_2340_ = lean_ctor_get(v_fst_2327_, 0);
lean_inc(v_val_2340_);
lean_dec_ref_known(v_fst_2327_, 1);
v___x_2341_ = lean_apply_2(v_toPure_2325_, lean_box(0), v_val_2340_);
return v___x_2341_;
}
else
{
uint8_t v___x_2331_; lean_object* v___x_2332_; lean_object* v___x_2333_; lean_object* v___x_2334_; lean_object* v___x_2335_; lean_object* v___x_2337_; 
v___x_2331_ = 0;
v___x_2332_ = lean_unsigned_to_nat(0u);
v___x_2333_ = lean_array_get_borrowed(v___x_2322_, v_resOrders_2323_, v___x_2332_);
v___x_2334_ = lean_array_get_borrowed(v___x_2324_, v___x_2333_, v___x_2332_);
v___x_2335_ = lean_box(v___x_2331_);
lean_inc(v___x_2334_);
if (v_isShared_2330_ == 0)
{
lean_ctor_set(v___x_2329_, 1, v___x_2334_);
lean_ctor_set(v___x_2329_, 0, v___x_2335_);
v___x_2337_ = v___x_2329_;
goto v_reusejp_2336_;
}
else
{
lean_object* v_reuseFailAlloc_2339_; 
v_reuseFailAlloc_2339_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2339_, 0, v___x_2335_);
lean_ctor_set(v_reuseFailAlloc_2339_, 1, v___x_2334_);
v___x_2337_ = v_reuseFailAlloc_2339_;
goto v_reusejp_2336_;
}
v_reusejp_2336_:
{
lean_object* v___x_2338_; 
v___x_2338_ = lean_apply_2(v_toPure_2325_, lean_box(0), v___x_2337_);
return v___x_2338_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__0___boxed(lean_object* v___x_2344_, lean_object* v_resOrders_2345_, lean_object* v___x_2346_, lean_object* v_toPure_2347_, lean_object* v_____s_2348_){
_start:
{
lean_object* v_res_2349_; 
v_res_2349_ = l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__0(v___x_2344_, v_resOrders_2345_, v___x_2346_, v_toPure_2347_, v_____s_2348_);
lean_dec(v___x_2346_);
lean_dec_ref(v_resOrders_2345_);
lean_dec_ref(v___x_2344_);
return v_res_2349_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__1(lean_object* v_toPure_2350_, lean_object* v_____do__lift_2351_){
_start:
{
lean_object* v___x_2352_; 
v___x_2352_ = lean_apply_2(v_toPure_2350_, lean_box(0), v_____do__lift_2351_);
return v___x_2352_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__3(lean_object* v___x_2353_, lean_object* v_toPure_2354_, lean_object* v___x_2355_, lean_object* v_____s_2356_){
_start:
{
lean_object* v_fst_2357_; lean_object* v___x_2359_; uint8_t v_isShared_2360_; uint8_t v_isSharedCheck_2368_; 
v_fst_2357_ = lean_ctor_get(v_____s_2356_, 0);
v_isSharedCheck_2368_ = !lean_is_exclusive(v_____s_2356_);
if (v_isSharedCheck_2368_ == 0)
{
lean_object* v_unused_2369_; 
v_unused_2369_ = lean_ctor_get(v_____s_2356_, 1);
lean_dec(v_unused_2369_);
v___x_2359_ = v_____s_2356_;
v_isShared_2360_ = v_isSharedCheck_2368_;
goto v_resetjp_2358_;
}
else
{
lean_inc(v_fst_2357_);
lean_dec(v_____s_2356_);
v___x_2359_ = lean_box(0);
v_isShared_2360_ = v_isSharedCheck_2368_;
goto v_resetjp_2358_;
}
v_resetjp_2358_:
{
if (!lean_is_scalar(v_fst_2357_))
{
lean_object* v___x_2364_; 
lean_dec_ref(v___x_2353_);
if (v_isShared_2360_ == 0)
{
lean_ctor_set(v___x_2359_, 1, v___x_2355_);
v___x_2364_ = v___x_2359_;
goto v_reusejp_2363_;
}
else
{
lean_object* v_reuseFailAlloc_2367_; 
v_reuseFailAlloc_2367_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2367_, 0, v_fst_2357_);
lean_ctor_set(v_reuseFailAlloc_2367_, 1, v___x_2355_);
v___x_2364_ = v_reuseFailAlloc_2367_;
goto v_reusejp_2363_;
}
v_reusejp_2363_:
{
lean_object* v___x_2365_; lean_object* v___x_2366_; 
v___x_2365_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2365_, 0, v___x_2364_);
v___x_2366_ = lean_apply_2(v_toPure_2354_, lean_box(0), v___x_2365_);
return v___x_2366_;
}
}
else
{
lean_object* v___x_2361_; lean_object* v___x_2362_; 
lean_del_object(v___x_2359_);
v___x_2361_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2361_, 0, v___x_2353_);
v___x_2362_ = lean_apply_2(v_toPure_2354_, lean_box(0), v___x_2361_);
return v___x_2362_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__2(lean_object* v_toPure_2370_, lean_object* v_next_2371_, lean_object* v_G_2372_, lean_object* v_____do__lift_2373_){
_start:
{
if (lean_ptr_tag(v_____do__lift_2373_) == 0)
{
lean_object* v_a_2374_; lean_object* v___x_2375_; 
lean_dec(v_G_2372_);
v_a_2374_ = lean_ctor_get(v_____do__lift_2373_, 0);
lean_inc(v_a_2374_);
lean_dec_ref_known(v_____do__lift_2373_, 1);
v___x_2375_ = lean_apply_2(v_toPure_2370_, lean_box(0), v_a_2374_);
return v___x_2375_;
}
else
{
lean_object* v_a_2376_; lean_object* v___x_2377_; lean_object* v___x_2378_; lean_object* v___x_2379_; 
lean_dec(v_toPure_2370_);
v_a_2376_ = lean_ctor_get(v_____do__lift_2373_, 0);
lean_inc(v_a_2376_);
lean_dec_ref_known(v_____do__lift_2373_, 1);
v___x_2377_ = lean_unsigned_to_nat(1u);
v___x_2378_ = lean_nat_add(v_next_2371_, v___x_2377_);
v___x_2379_ = lean_apply_4(v_G_2372_, v___x_2378_, v_a_2376_, lean_box(0), lean_box(0));
return v___x_2379_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__2___boxed(lean_object* v_toPure_2380_, lean_object* v_next_2381_, lean_object* v_G_2382_, lean_object* v_____do__lift_2383_){
_start:
{
lean_object* v_res_2384_; 
v_res_2384_ = l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__2(v_toPure_2380_, v_next_2381_, v_G_2382_, v_____do__lift_2383_);
lean_dec(v_next_2381_);
return v_res_2384_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__5(lean_object* v___x_2385_, uint8_t v___x_2386_, lean_object* v_v_2387_){
_start:
{
uint8_t v___x_2388_; 
v___x_2388_ = lean_name_eq(v_v_2387_, v___x_2385_);
if (v___x_2388_ == 0)
{
return v___x_2388_;
}
else
{
return v___x_2386_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__5___boxed(lean_object* v___x_2389_, lean_object* v___x_2390_, lean_object* v_v_2391_){
_start:
{
uint8_t v___x_1522__boxed_2392_; uint8_t v_res_2393_; lean_object* v_r_2394_; 
v___x_1522__boxed_2392_ = lean_unbox(v___x_2390_);
v_res_2393_ = l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__5(v___x_2389_, v___x_1522__boxed_2392_, v_v_2391_);
lean_dec(v_v_2391_);
lean_dec(v___x_2389_);
v_r_2394_ = lean_box(v_res_2393_);
return v_r_2394_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4(uint8_t v___x_2414_, lean_object* v___f_2415_, lean_object* v_resOrder_2416_){
_start:
{
lean_object* v___x_2417_; lean_object* v___x_2418_; lean_object* v___x_2419_; lean_object* v___x_2420_; lean_object* v_array_2421_; lean_object* v_start_2422_; lean_object* v_stop_2423_; uint8_t v___x_2424_; lean_object* v___y_2426_; 
v___x_2417_ = lean_unsigned_to_nat(1u);
v___x_2418_ = lean_array_get_size(v_resOrder_2416_);
v___x_2419_ = l_Array_toSubarray___redArg(v_resOrder_2416_, v___x_2417_, v___x_2418_);
v___x_2420_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__9));
v_array_2421_ = lean_ctor_get(v___x_2419_, 0);
lean_inc_ref(v_array_2421_);
v_start_2422_ = lean_ctor_get(v___x_2419_, 1);
lean_inc(v_start_2422_);
v_stop_2423_ = lean_ctor_get(v___x_2419_, 2);
lean_inc(v_stop_2423_);
lean_dec_ref(v___x_2419_);
v___x_2424_ = lean_nat_dec_lt(v_start_2422_, v_stop_2423_);
if (v___x_2424_ == 0)
{
lean_dec(v_stop_2423_);
lean_dec(v_start_2422_);
lean_dec_ref(v_array_2421_);
lean_dec_ref(v___f_2415_);
return v___x_2414_;
}
else
{
lean_object* v___x_2433_; uint8_t v___x_2434_; 
v___x_2433_ = lean_array_get_size(v_array_2421_);
v___x_2434_ = lean_nat_dec_le(v_stop_2423_, v___x_2433_);
if (v___x_2434_ == 0)
{
lean_dec(v_stop_2423_);
v___y_2426_ = v___x_2433_;
goto v___jp_2425_;
}
else
{
v___y_2426_ = v_stop_2423_;
goto v___jp_2425_;
}
}
v___jp_2425_:
{
uint8_t v___x_2427_; 
v___x_2427_ = lean_nat_dec_lt(v_start_2422_, v___y_2426_);
if (v___x_2427_ == 0)
{
lean_dec(v___y_2426_);
lean_dec(v_start_2422_);
lean_dec_ref(v_array_2421_);
lean_dec_ref(v___f_2415_);
return v___x_2424_;
}
else
{
size_t v___x_2428_; size_t v___x_2429_; lean_object* v___x_2430_; uint8_t v___x_2431_; 
v___x_2428_ = lean_usize_of_nat(v_start_2422_);
lean_dec(v_start_2422_);
v___x_2429_ = lean_usize_of_nat(v___y_2426_);
lean_dec(v___y_2426_);
v___x_2430_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v___x_2420_, v___f_2415_, v_array_2421_, v___x_2428_, v___x_2429_);
v___x_2431_ = lean_unbox(v___x_2430_);
lean_dec(v___x_2430_);
if (v___x_2431_ == 0)
{
return v___x_2427_;
}
else
{
uint8_t v___x_2432_; 
v___x_2432_ = 0;
return v___x_2432_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___boxed(lean_object* v___x_2435_, lean_object* v___f_2436_, lean_object* v_resOrder_2437_){
_start:
{
uint8_t v___x_1567__boxed_2438_; uint8_t v_res_2439_; lean_object* v_r_2440_; 
v___x_1567__boxed_2438_ = lean_unbox(v___x_2435_);
v_res_2439_ = l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4(v___x_1567__boxed_2438_, v___f_2436_, v_resOrder_2437_);
v_r_2440_ = lean_box(v_res_2439_);
return v_r_2440_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__6(lean_object* v___f_2441_, uint8_t v___y_2442_, lean_object* v_v_2443_){
_start:
{
lean_object* v___x_2444_; uint8_t v___x_2445_; 
v___x_2444_ = lean_apply_1(v___f_2441_, v_v_2443_);
v___x_2445_ = lean_unbox(v___x_2444_);
if (v___x_2445_ == 0)
{
return v___y_2442_;
}
else
{
uint8_t v___x_2446_; 
v___x_2446_ = 0;
return v___x_2446_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__6___boxed(lean_object* v___f_2447_, lean_object* v___y_2448_, lean_object* v_v_2449_){
_start:
{
uint8_t v___y_1623__boxed_2450_; uint8_t v_res_2451_; lean_object* v_r_2452_; 
v___y_1623__boxed_2450_ = lean_unbox(v___y_2448_);
v_res_2451_ = l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__6(v___f_2447_, v___y_1623__boxed_2450_, v_v_2449_);
v_r_2452_ = lean_box(v_res_2451_);
return v_r_2452_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__7(lean_object* v___f_2453_, uint8_t v___x_2454_, lean_object* v_v_2455_){
_start:
{
lean_object* v___x_2456_; uint8_t v___x_2457_; 
v___x_2456_ = lean_apply_1(v___f_2453_, v_v_2455_);
v___x_2457_ = lean_unbox(v___x_2456_);
if (v___x_2457_ == 0)
{
return v___x_2454_;
}
else
{
uint8_t v___x_2458_; 
v___x_2458_ = 0;
return v___x_2458_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__7___boxed(lean_object* v___f_2459_, lean_object* v___x_2460_, lean_object* v_v_2461_){
_start:
{
uint8_t v___x_1635__boxed_2462_; uint8_t v_res_2463_; lean_object* v_r_2464_; 
v___x_1635__boxed_2462_ = lean_unbox(v___x_2460_);
v_res_2463_ = l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__7(v___f_2459_, v___x_1635__boxed_2462_, v_v_2461_);
v_r_2464_ = lean_box(v_res_2463_);
return v_r_2464_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__8(lean_object* v___x_2465_, lean_object* v_toPure_2466_, lean_object* v___x_2467_, lean_object* v_resOrders_2468_, lean_object* v___x_2469_, lean_object* v___x_2470_, lean_object* v_toBind_2471_, lean_object* v___f_2472_, lean_object* v___x_2473_, lean_object* v_next_2474_, lean_object* v___x_2475_, lean_object* v_next_2476_, lean_object* v_acc_2477_, lean_object* v_h_2478_, lean_object* v_G_2479_){
_start:
{
uint8_t v___x_2480_; 
v___x_2480_ = lean_nat_dec_lt(v_next_2476_, v___x_2465_);
if (v___x_2480_ == 0)
{
lean_object* v___x_2481_; 
lean_dec(v_G_2479_);
lean_dec(v_next_2476_);
lean_dec_ref(v___x_2473_);
lean_dec(v___f_2472_);
lean_dec(v_toBind_2471_);
lean_dec(v___x_2470_);
lean_dec_ref(v_resOrders_2468_);
lean_dec(v___x_2465_);
v___x_2481_ = lean_apply_2(v_toPure_2466_, lean_box(0), v_acc_2477_);
return v___x_2481_;
}
else
{
lean_object* v___x_2482_; lean_object* v___x_2483_; lean_object* v___x_2484_; lean_object* v___x_2485_; lean_object* v_array_2486_; lean_object* v_start_2487_; lean_object* v_stop_2488_; lean_object* v___f_2489_; lean_object* v___y_2491_; lean_object* v___y_2506_; lean_object* v___y_2507_; lean_object* v___y_2508_; lean_object* v___y_2509_; lean_object* v___y_2510_; lean_object* v___x_2516_; lean_object* v___f_2517_; lean_object* v___x_2518_; lean_object* v___f_2519_; uint8_t v___y_2521_; uint8_t v___x_2533_; 
lean_dec_ref(v_acc_2477_);
v___x_2482_ = lean_array_get_borrowed(v___x_2467_, v_resOrders_2468_, v_next_2476_);
v___x_2483_ = lean_array_get(v___x_2469_, v___x_2482_, v___x_2470_);
lean_inc_n(v_next_2476_, 2);
lean_inc(v___x_2470_);
lean_inc_ref(v_resOrders_2468_);
v___x_2484_ = l_Array_toSubarray___redArg(v_resOrders_2468_, v___x_2470_, v_next_2476_);
v___x_2485_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__9));
v_array_2486_ = lean_ctor_get(v___x_2484_, 0);
lean_inc_ref(v_array_2486_);
v_start_2487_ = lean_ctor_get(v___x_2484_, 1);
lean_inc(v_start_2487_);
v_stop_2488_ = lean_ctor_get(v___x_2484_, 2);
lean_inc(v_stop_2488_);
lean_dec_ref(v___x_2484_);
lean_inc(v_toPure_2466_);
v___f_2489_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__2___boxed), 4, 3);
lean_closure_set(v___f_2489_, 0, v_toPure_2466_);
lean_closure_set(v___f_2489_, 1, v_next_2476_);
lean_closure_set(v___f_2489_, 2, v_G_2479_);
v___x_2516_ = lean_box(v___x_2480_);
lean_inc(v___x_2483_);
v___f_2517_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__5___boxed), 3, 2);
lean_closure_set(v___f_2517_, 0, v___x_2483_);
lean_closure_set(v___f_2517_, 1, v___x_2516_);
v___x_2518_ = lean_box(v___x_2480_);
v___f_2519_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___boxed), 3, 2);
lean_closure_set(v___f_2519_, 0, v___x_2518_);
lean_closure_set(v___f_2519_, 1, v___f_2517_);
v___x_2533_ = lean_nat_dec_lt(v_start_2487_, v_stop_2488_);
if (v___x_2533_ == 0)
{
lean_dec(v_stop_2488_);
lean_dec(v_start_2487_);
lean_dec_ref(v_array_2486_);
v___y_2521_ = v___x_2480_;
goto v___jp_2520_;
}
else
{
lean_object* v___x_2534_; lean_object* v___f_2535_; lean_object* v___y_2537_; lean_object* v___x_2543_; uint8_t v___x_2544_; 
v___x_2534_ = lean_box(v___x_2480_);
lean_inc_ref(v___f_2519_);
v___f_2535_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__7___boxed), 3, 2);
lean_closure_set(v___f_2535_, 0, v___f_2519_);
lean_closure_set(v___f_2535_, 1, v___x_2534_);
v___x_2543_ = lean_array_get_size(v_array_2486_);
v___x_2544_ = lean_nat_dec_le(v_stop_2488_, v___x_2543_);
if (v___x_2544_ == 0)
{
lean_dec(v_stop_2488_);
v___y_2537_ = v___x_2543_;
goto v___jp_2536_;
}
else
{
v___y_2537_ = v_stop_2488_;
goto v___jp_2536_;
}
v___jp_2536_:
{
uint8_t v___x_2538_; 
v___x_2538_ = lean_nat_dec_lt(v_start_2487_, v___y_2537_);
if (v___x_2538_ == 0)
{
lean_dec(v___y_2537_);
lean_dec_ref(v___f_2535_);
lean_dec(v_start_2487_);
lean_dec_ref(v_array_2486_);
v___y_2521_ = v___x_2533_;
goto v___jp_2520_;
}
else
{
size_t v___x_2539_; size_t v___x_2540_; lean_object* v___x_2541_; uint8_t v___x_2542_; 
v___x_2539_ = lean_usize_of_nat(v_start_2487_);
lean_dec(v_start_2487_);
v___x_2540_ = lean_usize_of_nat(v___y_2537_);
lean_dec(v___y_2537_);
v___x_2541_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v___x_2485_, v___f_2535_, v_array_2486_, v___x_2539_, v___x_2540_);
v___x_2542_ = lean_unbox(v___x_2541_);
lean_dec(v___x_2541_);
if (v___x_2542_ == 0)
{
v___y_2521_ = v___x_2538_;
goto v___jp_2520_;
}
else
{
lean_dec_ref(v___f_2519_);
lean_dec(v___x_2483_);
lean_dec(v_next_2476_);
lean_dec(v___x_2470_);
lean_dec_ref(v_resOrders_2468_);
lean_dec(v___x_2465_);
goto v___jp_2494_;
}
}
}
}
v___jp_2490_:
{
lean_object* v___x_2492_; lean_object* v___x_2493_; 
lean_inc(v_toBind_2471_);
v___x_2492_ = lean_apply_4(v_toBind_2471_, lean_box(0), lean_box(0), v___y_2491_, v___f_2472_);
v___x_2493_ = lean_apply_4(v_toBind_2471_, lean_box(0), lean_box(0), v___x_2492_, v___f_2489_);
return v___x_2493_;
}
v___jp_2494_:
{
lean_object* v___x_2495_; lean_object* v___x_2496_; 
v___x_2495_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2495_, 0, v___x_2473_);
v___x_2496_ = lean_apply_2(v_toPure_2466_, lean_box(0), v___x_2495_);
v___y_2491_ = v___x_2496_;
goto v___jp_2490_;
}
v___jp_2497_:
{
uint8_t v___x_2498_; lean_object* v___x_2499_; lean_object* v___x_2500_; lean_object* v___x_2501_; lean_object* v___x_2502_; lean_object* v___x_2503_; lean_object* v___x_2504_; 
v___x_2498_ = lean_nat_dec_eq(v_next_2474_, v___x_2470_);
lean_dec(v___x_2470_);
v___x_2499_ = lean_box(v___x_2498_);
v___x_2500_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2500_, 0, v___x_2499_);
lean_ctor_set(v___x_2500_, 1, v___x_2483_);
v___x_2501_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2501_, 0, v___x_2500_);
v___x_2502_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2502_, 0, v___x_2501_);
lean_ctor_set(v___x_2502_, 1, v___x_2475_);
v___x_2503_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2503_, 0, v___x_2502_);
v___x_2504_ = lean_apply_2(v_toPure_2466_, lean_box(0), v___x_2503_);
v___y_2491_ = v___x_2504_;
goto v___jp_2490_;
}
v___jp_2505_:
{
uint8_t v___x_2511_; 
v___x_2511_ = lean_nat_dec_lt(v___y_2507_, v___y_2510_);
if (v___x_2511_ == 0)
{
lean_dec(v___y_2510_);
lean_dec_ref(v___y_2509_);
lean_dec_ref(v___y_2508_);
lean_dec(v___y_2507_);
lean_dec_ref(v___y_2506_);
lean_dec_ref(v___x_2473_);
goto v___jp_2497_;
}
else
{
size_t v___x_2512_; size_t v___x_2513_; lean_object* v___x_2514_; uint8_t v___x_2515_; 
v___x_2512_ = lean_usize_of_nat(v___y_2507_);
lean_dec(v___y_2507_);
v___x_2513_ = lean_usize_of_nat(v___y_2510_);
lean_dec(v___y_2510_);
v___x_2514_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v___y_2508_, v___y_2506_, v___y_2509_, v___x_2512_, v___x_2513_);
v___x_2515_ = lean_unbox(v___x_2514_);
lean_dec(v___x_2514_);
if (v___x_2515_ == 0)
{
lean_dec_ref(v___x_2473_);
goto v___jp_2497_;
}
else
{
lean_dec(v___x_2483_);
lean_dec(v___x_2470_);
goto v___jp_2494_;
}
}
}
v___jp_2520_:
{
lean_object* v___x_2522_; lean_object* v___x_2523_; lean_object* v___x_2524_; lean_object* v_array_2525_; lean_object* v_start_2526_; lean_object* v_stop_2527_; uint8_t v___x_2528_; 
v___x_2522_ = lean_unsigned_to_nat(1u);
v___x_2523_ = lean_nat_add(v_next_2476_, v___x_2522_);
lean_dec(v_next_2476_);
v___x_2524_ = l_Array_toSubarray___redArg(v_resOrders_2468_, v___x_2523_, v___x_2465_);
v_array_2525_ = lean_ctor_get(v___x_2524_, 0);
lean_inc_ref(v_array_2525_);
v_start_2526_ = lean_ctor_get(v___x_2524_, 1);
lean_inc(v_start_2526_);
v_stop_2527_ = lean_ctor_get(v___x_2524_, 2);
lean_inc(v_stop_2527_);
lean_dec_ref(v___x_2524_);
v___x_2528_ = lean_nat_dec_lt(v_start_2526_, v_stop_2527_);
if (v___x_2528_ == 0)
{
lean_dec(v_stop_2527_);
lean_dec(v_start_2526_);
lean_dec_ref(v_array_2525_);
lean_dec_ref(v___f_2519_);
lean_dec_ref(v___x_2473_);
goto v___jp_2497_;
}
else
{
lean_object* v___x_2529_; lean_object* v___f_2530_; lean_object* v___x_2531_; uint8_t v___x_2532_; 
v___x_2529_ = lean_box(v___y_2521_);
v___f_2530_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__6___boxed), 3, 2);
lean_closure_set(v___f_2530_, 0, v___f_2519_);
lean_closure_set(v___f_2530_, 1, v___x_2529_);
v___x_2531_ = lean_array_get_size(v_array_2525_);
v___x_2532_ = lean_nat_dec_le(v_stop_2527_, v___x_2531_);
if (v___x_2532_ == 0)
{
lean_dec(v_stop_2527_);
v___y_2506_ = v___f_2530_;
v___y_2507_ = v_start_2526_;
v___y_2508_ = v___x_2485_;
v___y_2509_ = v_array_2525_;
v___y_2510_ = v___x_2531_;
goto v___jp_2505_;
}
else
{
v___y_2506_ = v___f_2530_;
v___y_2507_ = v_start_2526_;
v___y_2508_ = v___x_2485_;
v___y_2509_ = v_array_2525_;
v___y_2510_ = v_stop_2527_;
goto v___jp_2505_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__8___boxed(lean_object* v___x_2545_, lean_object* v_toPure_2546_, lean_object* v___x_2547_, lean_object* v_resOrders_2548_, lean_object* v___x_2549_, lean_object* v___x_2550_, lean_object* v_toBind_2551_, lean_object* v___f_2552_, lean_object* v___x_2553_, lean_object* v_next_2554_, lean_object* v___x_2555_, lean_object* v_next_2556_, lean_object* v_acc_2557_, lean_object* v_h_2558_, lean_object* v_G_2559_){
_start:
{
lean_object* v_res_2560_; 
v_res_2560_ = l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__8(v___x_2545_, v_toPure_2546_, v___x_2547_, v_resOrders_2548_, v___x_2549_, v___x_2550_, v_toBind_2551_, v___f_2552_, v___x_2553_, v_next_2554_, v___x_2555_, v_next_2556_, v_acc_2557_, v_h_2558_, v_G_2559_);
lean_dec(v_next_2554_);
lean_dec(v___x_2549_);
lean_dec_ref(v___x_2547_);
return v_res_2560_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__9(lean_object* v___x_2561_, lean_object* v_toPure_2562_, lean_object* v___x_2563_, lean_object* v_resOrders_2564_, lean_object* v___x_2565_, lean_object* v___x_2566_, lean_object* v_toBind_2567_, lean_object* v___f_2568_, lean_object* v___x_2569_, lean_object* v___x_2570_, lean_object* v___f_2571_, lean_object* v___f_2572_, lean_object* v_next_2573_, lean_object* v_acc_2574_, lean_object* v_h_2575_, lean_object* v_G_2576_){
_start:
{
uint8_t v___x_2577_; 
v___x_2577_ = lean_nat_dec_lt(v_next_2573_, v___x_2561_);
if (v___x_2577_ == 0)
{
lean_object* v___x_2578_; 
lean_dec(v_G_2576_);
lean_dec(v_next_2573_);
lean_dec(v___f_2572_);
lean_dec(v___f_2571_);
lean_dec_ref(v___x_2569_);
lean_dec(v___f_2568_);
lean_dec(v_toBind_2567_);
lean_dec(v___x_2566_);
lean_dec(v___x_2565_);
lean_dec_ref(v_resOrders_2564_);
lean_dec_ref(v___x_2563_);
v___x_2578_ = lean_apply_2(v_toPure_2562_, lean_box(0), v_acc_2574_);
return v___x_2578_;
}
else
{
lean_object* v___f_2579_; lean_object* v___x_2580_; lean_object* v___f_2581_; lean_object* v___x_2582_; lean_object* v___x_2583_; lean_object* v___x_2584_; lean_object* v___x_2585_; 
lean_dec_ref(v_acc_2574_);
lean_inc(v_next_2573_);
lean_inc(v_toPure_2562_);
v___f_2579_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__2___boxed), 4, 3);
lean_closure_set(v___f_2579_, 0, v_toPure_2562_);
lean_closure_set(v___f_2579_, 1, v_next_2573_);
lean_closure_set(v___f_2579_, 2, v_G_2576_);
v___x_2580_ = lean_nat_sub(v___x_2561_, v_next_2573_);
lean_inc_ref(v___x_2569_);
lean_inc_n(v_toBind_2567_, 3);
lean_inc(v___x_2566_);
v___f_2581_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__8___boxed), 15, 11);
lean_closure_set(v___f_2581_, 0, v___x_2580_);
lean_closure_set(v___f_2581_, 1, v_toPure_2562_);
lean_closure_set(v___f_2581_, 2, v___x_2563_);
lean_closure_set(v___f_2581_, 3, v_resOrders_2564_);
lean_closure_set(v___f_2581_, 4, v___x_2565_);
lean_closure_set(v___f_2581_, 5, v___x_2566_);
lean_closure_set(v___f_2581_, 6, v_toBind_2567_);
lean_closure_set(v___f_2581_, 7, v___f_2568_);
lean_closure_set(v___f_2581_, 8, v___x_2569_);
lean_closure_set(v___f_2581_, 9, v_next_2573_);
lean_closure_set(v___f_2581_, 10, v___x_2570_);
v___x_2582_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_2581_, v___x_2566_, v___x_2569_, lean_box(0));
v___x_2583_ = lean_apply_4(v_toBind_2567_, lean_box(0), lean_box(0), v___x_2582_, v___f_2571_);
v___x_2584_ = lean_apply_4(v_toBind_2567_, lean_box(0), lean_box(0), v___x_2583_, v___f_2572_);
v___x_2585_ = lean_apply_4(v_toBind_2567_, lean_box(0), lean_box(0), v___x_2584_, v___f_2579_);
return v___x_2585_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__9___boxed(lean_object* v___x_2586_, lean_object* v_toPure_2587_, lean_object* v___x_2588_, lean_object* v_resOrders_2589_, lean_object* v___x_2590_, lean_object* v___x_2591_, lean_object* v_toBind_2592_, lean_object* v___f_2593_, lean_object* v___x_2594_, lean_object* v___x_2595_, lean_object* v___f_2596_, lean_object* v___f_2597_, lean_object* v_next_2598_, lean_object* v_acc_2599_, lean_object* v_h_2600_, lean_object* v_G_2601_){
_start:
{
lean_object* v_res_2602_; 
v_res_2602_ = l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__9(v___x_2586_, v_toPure_2587_, v___x_2588_, v_resOrders_2589_, v___x_2590_, v___x_2591_, v_toBind_2592_, v___f_2593_, v___x_2594_, v___x_2595_, v___f_2596_, v___f_2597_, v_next_2598_, v_acc_2599_, v_h_2600_, v_G_2601_);
lean_dec(v___x_2586_);
return v_res_2602_;
}
}
static lean_object* _init_l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___closed__0(void){
_start:
{
lean_object* v___x_2603_; 
v___x_2603_ = l_Array_instInhabited___redArg();
return v___x_2603_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg(lean_object* v_inst_2607_, lean_object* v_resOrders_2608_){
_start:
{
lean_object* v_toApplicative_2609_; lean_object* v_toBind_2610_; lean_object* v_toPure_2611_; lean_object* v___x_2612_; lean_object* v___x_2613_; lean_object* v___x_2614_; lean_object* v___f_2615_; lean_object* v___f_2616_; lean_object* v___x_2617_; lean_object* v___x_2618_; lean_object* v___x_2619_; lean_object* v___f_2620_; lean_object* v___f_2621_; lean_object* v___x_2622_; lean_object* v___x_2623_; 
v_toApplicative_2609_ = lean_ctor_get(v_inst_2607_, 0);
lean_inc_ref(v_toApplicative_2609_);
v_toBind_2610_ = lean_ctor_get(v_inst_2607_, 1);
lean_inc_n(v_toBind_2610_, 2);
lean_dec_ref(v_inst_2607_);
v_toPure_2611_ = lean_ctor_get(v_toApplicative_2609_, 1);
lean_inc_n(v_toPure_2611_, 4);
lean_dec_ref(v_toApplicative_2609_);
v___x_2612_ = lean_box(0);
v___x_2613_ = lean_obj_once(&l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___closed__0, &l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___closed__0_once, _init_l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___closed__0);
v___x_2614_ = lean_array_get_size(v_resOrders_2608_);
lean_inc_ref(v_resOrders_2608_);
v___f_2615_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_2615_, 0, v___x_2613_);
lean_closure_set(v___f_2615_, 1, v_resOrders_2608_);
lean_closure_set(v___f_2615_, 2, v___x_2612_);
lean_closure_set(v___f_2615_, 3, v_toPure_2611_);
v___f_2616_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2616_, 0, v_toPure_2611_);
v___x_2617_ = lean_unsigned_to_nat(0u);
v___x_2618_ = lean_box(0);
v___x_2619_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___closed__1));
v___f_2620_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__3), 4, 3);
lean_closure_set(v___f_2620_, 0, v___x_2619_);
lean_closure_set(v___f_2620_, 1, v_toPure_2611_);
lean_closure_set(v___f_2620_, 2, v___x_2618_);
lean_inc_ref(v___f_2616_);
v___f_2621_ = lean_alloc_closure((void*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__9___boxed), 16, 12);
lean_closure_set(v___f_2621_, 0, v___x_2614_);
lean_closure_set(v___f_2621_, 1, v_toPure_2611_);
lean_closure_set(v___f_2621_, 2, v___x_2613_);
lean_closure_set(v___f_2621_, 3, v_resOrders_2608_);
lean_closure_set(v___f_2621_, 4, v___x_2612_);
lean_closure_set(v___f_2621_, 5, v___x_2617_);
lean_closure_set(v___f_2621_, 6, v_toBind_2610_);
lean_closure_set(v___f_2621_, 7, v___f_2616_);
lean_closure_set(v___f_2621_, 8, v___x_2619_);
lean_closure_set(v___f_2621_, 9, v___x_2618_);
lean_closure_set(v___f_2621_, 10, v___f_2620_);
lean_closure_set(v___f_2621_, 11, v___f_2616_);
v___x_2622_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_2621_, v___x_2617_, v___x_2619_, lean_box(0));
v___x_2623_ = lean_apply_4(v_toBind_2610_, lean_box(0), lean_box(0), v___x_2622_, v___f_2615_);
return v___x_2623_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent(lean_object* v_m_2624_, lean_object* v_inst_2625_, lean_object* v_resOrders_2626_){
_start:
{
lean_object* v___x_2627_; 
v___x_2627_ = l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg(v_inst_2625_, v_resOrders_2626_);
return v___x_2627_;
}
}
LEAN_EXPORT lean_object* l_Lean_computeStructureResolutionOrder___redArg___lam__0(lean_object* v_x_2628_){
_start:
{
lean_object* v_structName_2629_; 
v_structName_2629_ = lean_ctor_get(v_x_2628_, 0);
lean_inc(v_structName_2629_);
return v_structName_2629_;
}
}
LEAN_EXPORT lean_object* l_Lean_computeStructureResolutionOrder___redArg___lam__0___boxed(lean_object* v_x_2630_){
_start:
{
lean_object* v_res_2631_; 
v_res_2631_ = l_Lean_computeStructureResolutionOrder___redArg___lam__0(v_x_2630_);
lean_dec_ref(v_x_2630_);
return v_res_2631_;
}
}
LEAN_EXPORT lean_object* l_Lean_computeStructureResolutionOrder___redArg___lam__1(lean_object* v_toPure_2632_, lean_object* v_result_2633_, lean_object* v_____r_2634_){
_start:
{
lean_object* v___x_2635_; 
v___x_2635_ = lean_apply_2(v_toPure_2632_, lean_box(0), v_result_2633_);
return v___x_2635_;
}
}
LEAN_EXPORT lean_object* l_Lean_computeStructureResolutionOrder___redArg___lam__2(lean_object* v_toPure_2636_, lean_object* v_inst_2637_, lean_object* v_structName_2638_, lean_object* v_toBind_2639_, lean_object* v_result_2640_){
_start:
{
lean_object* v_resolutionOrder_2641_; lean_object* v___f_2642_; lean_object* v___x_2643_; lean_object* v___x_2644_; 
v_resolutionOrder_2641_ = lean_ctor_get(v_result_2640_, 0);
lean_inc_ref(v_resolutionOrder_2641_);
v___f_2642_ = lean_alloc_closure((void*)(l_Lean_computeStructureResolutionOrder___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2642_, 0, v_toPure_2636_);
lean_closure_set(v___f_2642_, 1, v_result_2640_);
v___x_2643_ = l___private_Lean_Structure_0__Lean_setStructureResolutionOrder___redArg(v_inst_2637_, v_structName_2638_, v_resolutionOrder_2641_);
v___x_2644_ = lean_apply_4(v_toBind_2639_, lean_box(0), lean_box(0), v___x_2643_, v___f_2642_);
return v___x_2644_;
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__6(lean_object* v_toPure_2645_, lean_object* v_____s_2646_){
_start:
{
lean_object* v_snd_2647_; lean_object* v_fst_2648_; lean_object* v_snd_2649_; lean_object* v___x_2651_; uint8_t v_isShared_2652_; uint8_t v_isSharedCheck_2657_; 
v_snd_2647_ = lean_ctor_get(v_____s_2646_, 1);
lean_inc(v_snd_2647_);
lean_dec_ref(v_____s_2646_);
v_fst_2648_ = lean_ctor_get(v_snd_2647_, 0);
v_snd_2649_ = lean_ctor_get(v_snd_2647_, 1);
v_isSharedCheck_2657_ = !lean_is_exclusive(v_snd_2647_);
if (v_isSharedCheck_2657_ == 0)
{
v___x_2651_ = v_snd_2647_;
v_isShared_2652_ = v_isSharedCheck_2657_;
goto v_resetjp_2650_;
}
else
{
lean_inc(v_snd_2649_);
lean_inc(v_fst_2648_);
lean_dec(v_snd_2647_);
v___x_2651_ = lean_box(0);
v_isShared_2652_ = v_isSharedCheck_2657_;
goto v_resetjp_2650_;
}
v_resetjp_2650_:
{
lean_object* v___x_2654_; 
if (v_isShared_2652_ == 0)
{
v___x_2654_ = v___x_2651_;
goto v_reusejp_2653_;
}
else
{
lean_object* v_reuseFailAlloc_2656_; 
v_reuseFailAlloc_2656_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2656_, 0, v_fst_2648_);
lean_ctor_set(v_reuseFailAlloc_2656_, 1, v_snd_2649_);
v___x_2654_ = v_reuseFailAlloc_2656_;
goto v_reusejp_2653_;
}
v_reusejp_2653_:
{
lean_object* v___x_2655_; 
v___x_2655_ = lean_apply_2(v_toPure_2645_, lean_box(0), v___x_2654_);
return v___x_2655_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__5(lean_object* v_toPure_2658_, lean_object* v_____do__lift_2659_){
_start:
{
if (lean_ptr_tag(v_____do__lift_2659_) == 0)
{
lean_object* v_a_2660_; lean_object* v___x_2662_; uint8_t v_isShared_2663_; uint8_t v_isSharedCheck_2668_; 
v_a_2660_ = lean_ctor_get(v_____do__lift_2659_, 0);
v_isSharedCheck_2668_ = !lean_is_exclusive(v_____do__lift_2659_);
if (v_isSharedCheck_2668_ == 0)
{
v___x_2662_ = v_____do__lift_2659_;
v_isShared_2663_ = v_isSharedCheck_2668_;
goto v_resetjp_2661_;
}
else
{
lean_inc(v_a_2660_);
lean_dec(v_____do__lift_2659_);
v___x_2662_ = lean_box(0);
v_isShared_2663_ = v_isSharedCheck_2668_;
goto v_resetjp_2661_;
}
v_resetjp_2661_:
{
lean_object* v___x_2665_; 
if (v_isShared_2663_ == 0)
{
lean_ctor_set_tag(v___x_2662_, 1);
v___x_2665_ = v___x_2662_;
goto v_reusejp_2664_;
}
else
{
lean_object* v_reuseFailAlloc_2667_; 
v_reuseFailAlloc_2667_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2667_, 0, v_a_2660_);
v___x_2665_ = v_reuseFailAlloc_2667_;
goto v_reusejp_2664_;
}
v_reusejp_2664_:
{
lean_object* v___x_2666_; 
v___x_2666_ = lean_apply_2(v_toPure_2658_, lean_box(0), v___x_2665_);
return v___x_2666_;
}
}
}
else
{
lean_object* v_a_2669_; lean_object* v___x_2671_; uint8_t v_isShared_2672_; uint8_t v_isSharedCheck_2677_; 
v_a_2669_ = lean_ctor_get(v_____do__lift_2659_, 0);
v_isSharedCheck_2677_ = !lean_is_exclusive(v_____do__lift_2659_);
if (v_isSharedCheck_2677_ == 0)
{
v___x_2671_ = v_____do__lift_2659_;
v_isShared_2672_ = v_isSharedCheck_2677_;
goto v_resetjp_2670_;
}
else
{
lean_inc(v_a_2669_);
lean_dec(v_____do__lift_2659_);
v___x_2671_ = lean_box(0);
v_isShared_2672_ = v_isSharedCheck_2677_;
goto v_resetjp_2670_;
}
v_resetjp_2670_:
{
lean_object* v___x_2674_; 
if (v_isShared_2672_ == 0)
{
lean_ctor_set_tag(v___x_2671_, 0);
v___x_2674_ = v___x_2671_;
goto v_reusejp_2673_;
}
else
{
lean_object* v_reuseFailAlloc_2676_; 
v_reuseFailAlloc_2676_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2676_, 0, v_a_2669_);
v___x_2674_ = v_reuseFailAlloc_2676_;
goto v_reusejp_2673_;
}
v_reusejp_2673_:
{
lean_object* v___x_2675_; 
v___x_2675_ = lean_apply_2(v_toPure_2658_, lean_box(0), v___x_2674_);
return v___x_2675_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__9(lean_object* v___x_2678_, lean_object* v___f_2679_, lean_object* v_x_2680_){
_start:
{
lean_object* v___x_2681_; lean_object* v___x_2682_; lean_object* v___x_2683_; uint8_t v___x_2684_; 
v___x_2681_ = lean_array_get_size(v_x_2680_);
v___x_2682_ = lean_mk_empty_array_with_capacity(v___x_2678_);
v___x_2683_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__9));
v___x_2684_ = lean_nat_dec_lt(v___x_2678_, v___x_2681_);
if (v___x_2684_ == 0)
{
lean_dec_ref(v_x_2680_);
lean_dec_ref(v___f_2679_);
return v___x_2682_;
}
else
{
size_t v___x_2685_; size_t v___x_2686_; lean_object* v___x_2687_; 
v___x_2685_ = ((size_t)0ULL);
v___x_2686_ = lean_usize_of_nat(v___x_2681_);
v___x_2687_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2683_, v___f_2679_, v_x_2680_, v___x_2685_, v___x_2686_, v___x_2682_);
return v___x_2687_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__9___boxed(lean_object* v___x_2688_, lean_object* v___f_2689_, lean_object* v_x_2690_){
_start:
{
lean_object* v_res_2691_; 
v_res_2691_ = l_Lean_mergeStructureResolutionOrders___redArg___lam__9(v___x_2688_, v___f_2689_, v_x_2690_);
lean_dec(v___x_2688_);
return v_res_2691_;
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__8(lean_object* v_snd_2692_, lean_object* v_x1_2693_, lean_object* v_x2_2694_){
_start:
{
uint8_t v___x_2695_; 
v___x_2695_ = lean_name_eq(v_x2_2694_, v_snd_2692_);
if (v___x_2695_ == 0)
{
lean_object* v___x_2696_; 
v___x_2696_ = lean_array_push(v_x1_2693_, v_x2_2694_);
return v___x_2696_;
}
else
{
lean_dec(v_x2_2694_);
return v_x1_2693_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__8___boxed(lean_object* v_snd_2697_, lean_object* v_x1_2698_, lean_object* v_x2_2699_){
_start:
{
lean_object* v_res_2700_; 
v_res_2700_ = l_Lean_mergeStructureResolutionOrders___redArg___lam__8(v_snd_2697_, v_x1_2698_, v_x2_2699_);
lean_dec(v_snd_2697_);
return v_res_2700_;
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__11(lean_object* v___x_2701_, lean_object* v___f_2702_, lean_object* v_x1_2703_, lean_object* v_x2_2704_){
_start:
{
lean_object* v___x_2705_; lean_object* v___x_2706_; lean_object* v___x_2707_; lean_object* v_array_2708_; lean_object* v_start_2709_; lean_object* v_stop_2710_; lean_object* v___y_2712_; uint8_t v___x_2719_; 
v___x_2705_ = lean_array_get_size(v_x2_2704_);
lean_inc_ref(v_x2_2704_);
v___x_2706_ = l_Array_toSubarray___redArg(v_x2_2704_, v___x_2701_, v___x_2705_);
v___x_2707_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__9));
v_array_2708_ = lean_ctor_get(v___x_2706_, 0);
lean_inc_ref(v_array_2708_);
v_start_2709_ = lean_ctor_get(v___x_2706_, 1);
lean_inc(v_start_2709_);
v_stop_2710_ = lean_ctor_get(v___x_2706_, 2);
lean_inc(v_stop_2710_);
lean_dec_ref(v___x_2706_);
v___x_2719_ = lean_nat_dec_lt(v_start_2709_, v_stop_2710_);
if (v___x_2719_ == 0)
{
lean_dec(v_stop_2710_);
lean_dec(v_start_2709_);
lean_dec_ref(v_array_2708_);
lean_dec_ref(v_x2_2704_);
lean_dec_ref(v___f_2702_);
return v_x1_2703_;
}
else
{
lean_object* v___x_2720_; uint8_t v___x_2721_; 
v___x_2720_ = lean_array_get_size(v_array_2708_);
v___x_2721_ = lean_nat_dec_le(v_stop_2710_, v___x_2720_);
if (v___x_2721_ == 0)
{
lean_dec(v_stop_2710_);
v___y_2712_ = v___x_2720_;
goto v___jp_2711_;
}
else
{
v___y_2712_ = v_stop_2710_;
goto v___jp_2711_;
}
}
v___jp_2711_:
{
uint8_t v___x_2713_; 
v___x_2713_ = lean_nat_dec_lt(v_start_2709_, v___y_2712_);
if (v___x_2713_ == 0)
{
lean_dec(v___y_2712_);
lean_dec(v_start_2709_);
lean_dec_ref(v_array_2708_);
lean_dec_ref(v_x2_2704_);
lean_dec_ref(v___f_2702_);
return v_x1_2703_;
}
else
{
size_t v___x_2714_; size_t v___x_2715_; lean_object* v___x_2716_; uint8_t v___x_2717_; 
v___x_2714_ = lean_usize_of_nat(v_start_2709_);
lean_dec(v_start_2709_);
v___x_2715_ = lean_usize_of_nat(v___y_2712_);
lean_dec(v___y_2712_);
v___x_2716_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v___x_2707_, v___f_2702_, v_array_2708_, v___x_2714_, v___x_2715_);
v___x_2717_ = lean_unbox(v___x_2716_);
lean_dec(v___x_2716_);
if (v___x_2717_ == 0)
{
lean_dec_ref(v_x2_2704_);
return v_x1_2703_;
}
else
{
lean_object* v___x_2718_; 
v___x_2718_ = lean_array_push(v_x1_2703_, v_x2_2704_);
return v___x_2718_;
}
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_mergeStructureResolutionOrders___redArg___lam__10(lean_object* v_snd_2722_, lean_object* v_x_2723_){
_start:
{
uint8_t v___x_2724_; 
v___x_2724_ = lean_name_eq(v_x_2723_, v_snd_2722_);
return v___x_2724_;
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__10___boxed(lean_object* v_snd_2725_, lean_object* v_x_2726_){
_start:
{
uint8_t v_res_2727_; lean_object* v_r_2728_; 
v_res_2727_ = l_Lean_mergeStructureResolutionOrders___redArg___lam__10(v_snd_2725_, v_x_2726_);
lean_dec(v_x_2726_);
lean_dec(v_snd_2725_);
v_r_2728_ = lean_box(v_res_2727_);
return v_r_2728_;
}
}
LEAN_EXPORT lean_object* l_Lean_mergeStructureResolutionOrders___redArg___lam__12(lean_object* v_toPure_2730_, lean_object* v___x_2731_, lean_object* v_fst_2732_, lean_object* v_fst_2733_, lean_object* v___f_2734_, uint8_t v_relaxed_2735_, lean_object* v___x_2736_, lean_object* v_parentNames_2737_, lean_object* v___f_2738_, lean_object* v_snd_2739_, lean_object* v___f_2740_, lean_object* v___x_2741_, lean_object* v_____x_2742_){
_start:
{
lean_object* v___y_2744_; lean_object* v___y_2745_; lean_object* v___y_2746_; lean_object* v_fst_2751_; lean_object* v_snd_2752_; lean_object* v___f_2753_; lean_object* v___f_2754_; lean_object* v_defects_2756_; lean_object* v___y_2768_; lean_object* v___y_2778_; lean_object* v___y_2779_; lean_object* v___y_2780_; lean_object* v___y_2781_; lean_object* v___y_2782_; lean_object* v___y_2791_; lean_object* v___y_2792_; lean_object* v___y_2793_; lean_object* v___y_2794_; lean_object* v___y_2795_; lean_object* v___y_2798_; uint8_t v___x_2808_; 
v_fst_2751_ = lean_ctor_get(v_____x_2742_, 0);
lean_inc(v_fst_2751_);
v_snd_2752_ = lean_ctor_get(v_____x_2742_, 1);
lean_inc_n(v_snd_2752_, 2);
lean_dec_ref(v_____x_2742_);
v___f_2753_ = lean_alloc_closure((void*)(l_Lean_mergeStructureResolutionOrders___redArg___lam__8___boxed), 3, 1);
lean_closure_set(v___f_2753_, 0, v_snd_2752_);
lean_inc(v___x_2731_);
v___f_2754_ = lean_alloc_closure((void*)(l_Lean_mergeStructureResolutionOrders___redArg___lam__9___boxed), 3, 2);
lean_closure_set(v___f_2754_, 0, v___x_2731_);
lean_closure_set(v___f_2754_, 1, v___f_2753_);
v___x_2808_ = lean_unbox(v_fst_2751_);
lean_dec(v_fst_2751_);
if (v___x_2808_ == 0)
{
if (v_relaxed_2735_ == 0)
{
lean_object* v___x_2809_; lean_object* v___x_2810_; lean_object* v___x_2811_; uint8_t v___x_2812_; 
v___x_2809_ = lean_array_get_size(v_fst_2733_);
v___x_2810_ = lean_mk_empty_array_with_capacity(v___x_2731_);
v___x_2811_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__9));
v___x_2812_ = lean_nat_dec_lt(v___x_2731_, v___x_2809_);
if (v___x_2812_ == 0)
{
v___y_2798_ = v___x_2810_;
goto v___jp_2797_;
}
else
{
lean_object* v___f_2813_; lean_object* v___f_2814_; size_t v___x_2815_; size_t v___x_2816_; lean_object* v___x_2817_; 
lean_inc(v_snd_2752_);
v___f_2813_ = lean_alloc_closure((void*)(l_Lean_mergeStructureResolutionOrders___redArg___lam__10___boxed), 2, 1);
lean_closure_set(v___f_2813_, 0, v_snd_2752_);
lean_inc(v___x_2741_);
v___f_2814_ = lean_alloc_closure((void*)(l_Lean_mergeStructureResolutionOrders___redArg___lam__11), 4, 2);
lean_closure_set(v___f_2814_, 0, v___x_2741_);
lean_closure_set(v___f_2814_, 1, v___f_2813_);
v___x_2815_ = ((size_t)0ULL);
v___x_2816_ = lean_usize_of_nat(v___x_2809_);
lean_inc(v_fst_2733_);
v___x_2817_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2811_, v___f_2814_, v_fst_2733_, v___x_2815_, v___x_2816_, v___x_2810_);
v___y_2798_ = v___x_2817_;
goto v___jp_2797_;
}
}
else
{
lean_dec(v___x_2741_);
lean_dec_ref(v___f_2740_);
lean_dec_ref(v___f_2738_);
lean_dec_ref(v_parentNames_2737_);
lean_dec_ref(v___x_2736_);
v_defects_2756_ = v_snd_2739_;
goto v___jp_2755_;
}
}
else
{
lean_dec(v___x_2741_);
lean_dec_ref(v___f_2740_);
lean_dec_ref(v___f_2738_);
lean_dec_ref(v_parentNames_2737_);
lean_dec_ref(v___x_2736_);
v_defects_2756_ = v_snd_2739_;
goto v___jp_2755_;
}
v___jp_2743_:
{
lean_object* v___x_2747_; lean_object* v___x_2748_; lean_object* v___x_2749_; lean_object* v___x_2750_; 
v___x_2747_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2747_, 0, v___y_2745_);
lean_ctor_set(v___x_2747_, 1, v___y_2744_);
v___x_2748_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2748_, 0, v___y_2746_);
lean_ctor_set(v___x_2748_, 1, v___x_2747_);
v___x_2749_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2749_, 0, v___x_2748_);
v___x_2750_ = lean_apply_2(v_toPure_2730_, lean_box(0), v___x_2749_);
return v___x_2750_;
}
v___jp_2755_:
{
lean_object* v___x_2757_; lean_object* v___x_2758_; size_t v_sz_2759_; size_t v___x_2760_; lean_object* v___x_2761_; lean_object* v___x_2762_; lean_object* v___x_2763_; uint8_t v___x_2764_; 
v___x_2757_ = lean_array_push(v_fst_2732_, v_snd_2752_);
v___x_2758_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__9));
v_sz_2759_ = lean_array_size(v_fst_2733_);
v___x_2760_ = ((size_t)0ULL);
v___x_2761_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2758_, v___f_2754_, v_sz_2759_, v___x_2760_, v_fst_2733_);
v___x_2762_ = lean_array_get_size(v___x_2761_);
v___x_2763_ = lean_mk_empty_array_with_capacity(v___x_2731_);
v___x_2764_ = lean_nat_dec_lt(v___x_2731_, v___x_2762_);
lean_dec(v___x_2731_);
if (v___x_2764_ == 0)
{
lean_dec(v___x_2761_);
lean_dec_ref(v___f_2734_);
v___y_2744_ = v_defects_2756_;
v___y_2745_ = v___x_2757_;
v___y_2746_ = v___x_2763_;
goto v___jp_2743_;
}
else
{
size_t v___x_2765_; lean_object* v___x_2766_; 
v___x_2765_ = lean_usize_of_nat(v___x_2762_);
v___x_2766_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2758_, v___f_2734_, v___x_2761_, v___x_2760_, v___x_2765_, v___x_2763_);
v___y_2744_ = v_defects_2756_;
v___y_2745_ = v___x_2757_;
v___y_2746_ = v___x_2766_;
goto v___jp_2743_;
}
}
v___jp_2767_:
{
lean_object* v___x_2769_; uint8_t v___x_2770_; lean_object* v___x_2771_; size_t v_sz_2772_; size_t v___x_2773_; lean_object* v___x_2774_; lean_object* v___x_2775_; lean_object* v___x_2776_; 
lean_inc_ref(v___x_2736_);
v___x_2769_ = l_Array_eraseReps___redArg(v___x_2736_, v___y_2768_);
lean_inc_n(v_snd_2752_, 2);
v___x_2770_ = l_Array_contains___redArg(v___x_2736_, v_parentNames_2737_, v_snd_2752_);
v___x_2771_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__9));
v_sz_2772_ = lean_array_size(v___x_2769_);
v___x_2773_ = ((size_t)0ULL);
v___x_2774_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2771_, v___f_2738_, v_sz_2772_, v___x_2773_, v___x_2769_);
v___x_2775_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_2775_, 0, v_snd_2752_);
lean_ctor_set(v___x_2775_, 1, v___x_2774_);
lean_ctor_set_uint8(v___x_2775_, sizeof(void*)*2, v___x_2770_);
v___x_2776_ = lean_array_push(v_snd_2739_, v___x_2775_);
v_defects_2756_ = v___x_2776_;
goto v___jp_2755_;
}
v___jp_2777_:
{
size_t v___x_2783_; lean_object* v___x_2784_; uint8_t v___x_2785_; 
v___x_2783_ = lean_usize_of_nat(v___y_2778_);
v___x_2784_ = lean_usize_to_nat(v___x_2783_);
v___x_2785_ = lean_nat_dec_eq(v___x_2784_, v___y_2778_);
lean_dec(v___x_2784_);
if (v___x_2785_ == 0)
{
lean_object* v___x_2786_; 
lean_inc_ref(v___y_2779_);
v___x_2786_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___y_2779_, v___y_2778_, v___y_2780_, v___y_2781_, v___y_2782_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_2782_);
lean_dec(v___y_2778_);
v___y_2768_ = v___x_2786_;
goto v___jp_2767_;
}
else
{
size_t v_lo_2787_; size_t v_hi_2788_; lean_object* v___x_2789_; 
v_lo_2787_ = lean_usize_of_nat(v___y_2781_);
lean_dec(v___y_2781_);
v_hi_2788_ = lean_usize_of_nat(v___y_2782_);
lean_dec(v___y_2782_);
lean_inc_ref(v___y_2779_);
v___x_2789_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort(lean_box(0), v___y_2779_, v___y_2778_, v___y_2780_, v_lo_2787_, v_hi_2788_, v_lo_2787_, v_lo_2787_, lean_box(0), lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_2778_);
v___y_2768_ = v___x_2789_;
goto v___jp_2767_;
}
}
v___jp_2790_:
{
uint8_t v___x_2796_; 
v___x_2796_ = lean_nat_dec_le(v___y_2795_, v___y_2792_);
if (v___x_2796_ == 0)
{
lean_dec(v___y_2792_);
lean_inc(v___y_2795_);
v___y_2778_ = v___y_2791_;
v___y_2779_ = v___y_2793_;
v___y_2780_ = v___y_2794_;
v___y_2781_ = v___y_2795_;
v___y_2782_ = v___y_2795_;
goto v___jp_2777_;
}
else
{
v___y_2778_ = v___y_2791_;
v___y_2779_ = v___y_2793_;
v___y_2780_ = v___y_2794_;
v___y_2781_ = v___y_2795_;
v___y_2782_ = v___y_2792_;
goto v___jp_2777_;
}
}
v___jp_2797_:
{
lean_object* v___x_2799_; size_t v_sz_2800_; size_t v___x_2801_; lean_object* v___x_2802_; lean_object* v___x_2803_; uint8_t v___x_2804_; 
v___x_2799_ = ((lean_object*)(l___private_Lean_Structure_0__Lean_mergeStructureResolutionOrders_selectParent___redArg___lam__4___closed__9));
v_sz_2800_ = lean_array_size(v___y_2798_);
v___x_2801_ = ((size_t)0ULL);
v___x_2802_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2799_, v___f_2740_, v_sz_2800_, v___x_2801_, v___y_2798_);
v___x_2803_ = lean_array_get_size(v___x_2802_);
v___x_2804_ = lean_nat_dec_eq(v___x_2803_, v___x_2731_);
if (v___x_2804_ == 0)
{
lean_object* v___x_2805_; lean_object* v___x_2806_; uint8_t v___x_2807_; 
v___x_2805_ = ((lean_object*)(l_Lean_mergeStructureResolutionOrders___redArg___lam__12___closed__0));
v___x_2806_ = lean_nat_sub(v___x_2803_, v___x_2741_);
lean_dec(v___x_2741_);
v___x_2807_ = lean_nat_dec_le(v___x_2731_, v___x_2806_);
if (v___x_2807_ == 0)
{
lean_inc(v___x_2806_);
v___y_2791_ = v___x_2803_;
v___y_2792_ = v___x_2806_;
v___y_2793_ = v___x_2805_;
v___y_2794_ = v___x_2802_;
v___y_2795_ = v___x_2806_;
goto v___jp_2790_;
}
else
{
lean_inc(v___x_2731_);
v___y_2791_ = v___x_2803_;
v___y_2792_ = v___x_2806_;
v___y_2793_ = v___x_2805_;
v___y_2794_ = v___x_2802_;
v___y_2795_ = v___x_2731_;
goto v___jp_2790_;
}
}
else
{
lean_dec(v___x_2741_);
v___y_2768_ = v___x_2802_;
goto v___jp_2767_;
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
res = l___private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l___private_Lean_Structure_0__Lean_structureExt = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_Structure_0__Lean_structureExt);
lean_dec_ref(res);
l_Lean_instInhabitedStructureResolutionState_default = _init_l_Lean_instInhabitedStructureResolutionState_default();
lean_mark_persistent(l_Lean_instInhabitedStructureResolutionState_default);
l_Lean_instInhabitedStructureResolutionState = _init_l_Lean_instInhabitedStructureResolutionState();
lean_mark_persistent(l_Lean_instInhabitedStructureResolutionState);
res = l___private_Lean_Structure_0__Lean_initFn_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2____boxed(lean_box(0));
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
