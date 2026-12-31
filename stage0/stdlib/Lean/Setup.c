// Lean compiler output
// Module: Lean.Setup
// Imports: public import Lean.Data.Json.Parser public import Lean.Util.LeanOptions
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
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Lean_Name_reprPrec(lean_object*, lean_object*);
lean_object* l_Bool_repr___redArg(uint8_t);
lean_object* lean_string_length(lean_object*);
lean_object* l_String_quote(lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Json_mkObj(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Std_Format_fill(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Json_getStr_x3f(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* l_Lean_Json_getObjValD(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_String_toName(lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_abs(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_Json_pretty(lean_object*, lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
uint8_t lean_string_compare(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_JsonNumber_fromNat(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_instReprLeanOptions_repr___redArg(lean_object*);
struct lean_results_1 l_Lean_Name_fromJson_x3f(lean_object*);
struct lean_results_1 l_Lean_Json_getBool_x3f(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
lean_object* l_Lean_instFromJsonFilePath___lam__0___boxed(lean_object*);
lean_object* l_Lean_Array_fromJson_x3f___boxed(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Array_fromJson_x3f___redArg(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_instToJsonFilePath___lam__0(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Array_toJson(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Array_toJson___redArg(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
struct lean_results_1 l_IO_FS_readFile(lean_object*);
lean_object* lean_mk_io_user_error(lean_object*);
struct lean_results_1 l_Lean_Json_parse(lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_instReprImport_repr_spec__0(lean_object*);
static const lean_string_object l_Lean_instReprImport_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "{ "};
static const lean_object* l_Lean_instReprImport_repr___redArg___closed__0 = (const lean_object*)&l_Lean_instReprImport_repr___redArg___closed__0_value;
static const lean_string_object l_Lean_instReprImport_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "module"};
static const lean_object* l_Lean_instReprImport_repr___redArg___closed__1 = (const lean_object*)&l_Lean_instReprImport_repr___redArg___closed__1_value;
static const lean_ctor_object l_Lean_instReprImport_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprImport_repr___redArg___closed__1_value)}};
static const lean_object* l_Lean_instReprImport_repr___redArg___closed__2 = (const lean_object*)&l_Lean_instReprImport_repr___redArg___closed__2_value;
static const lean_ctor_object l_Lean_instReprImport_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instReprImport_repr___redArg___closed__2_value)}};
static const lean_object* l_Lean_instReprImport_repr___redArg___closed__3 = (const lean_object*)&l_Lean_instReprImport_repr___redArg___closed__3_value;
static const lean_string_object l_Lean_instReprImport_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l_Lean_instReprImport_repr___redArg___closed__4 = (const lean_object*)&l_Lean_instReprImport_repr___redArg___closed__4_value;
static const lean_ctor_object l_Lean_instReprImport_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprImport_repr___redArg___closed__4_value)}};
static const lean_object* l_Lean_instReprImport_repr___redArg___closed__5 = (const lean_object*)&l_Lean_instReprImport_repr___redArg___closed__5_value;
static const lean_ctor_object l_Lean_instReprImport_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprImport_repr___redArg___closed__3_value),((lean_object*)&l_Lean_instReprImport_repr___redArg___closed__5_value)}};
static const lean_object* l_Lean_instReprImport_repr___redArg___closed__6 = (const lean_object*)&l_Lean_instReprImport_repr___redArg___closed__6_value;
static lean_once_cell_t l_Lean_instReprImport_repr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instReprImport_repr___redArg___closed__7;
static const lean_string_object l_Lean_instReprImport_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Lean_instReprImport_repr___redArg___closed__8 = (const lean_object*)&l_Lean_instReprImport_repr___redArg___closed__8_value;
static const lean_ctor_object l_Lean_instReprImport_repr___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprImport_repr___redArg___closed__8_value)}};
static const lean_object* l_Lean_instReprImport_repr___redArg___closed__9 = (const lean_object*)&l_Lean_instReprImport_repr___redArg___closed__9_value;
static const lean_string_object l_Lean_instReprImport_repr___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "importAll"};
static const lean_object* l_Lean_instReprImport_repr___redArg___closed__10 = (const lean_object*)&l_Lean_instReprImport_repr___redArg___closed__10_value;
static const lean_ctor_object l_Lean_instReprImport_repr___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprImport_repr___redArg___closed__10_value)}};
static const lean_object* l_Lean_instReprImport_repr___redArg___closed__11 = (const lean_object*)&l_Lean_instReprImport_repr___redArg___closed__11_value;
static lean_once_cell_t l_Lean_instReprImport_repr___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instReprImport_repr___redArg___closed__12;
static const lean_string_object l_Lean_instReprImport_repr___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "isExported"};
static const lean_object* l_Lean_instReprImport_repr___redArg___closed__13 = (const lean_object*)&l_Lean_instReprImport_repr___redArg___closed__13_value;
static const lean_ctor_object l_Lean_instReprImport_repr___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprImport_repr___redArg___closed__13_value)}};
static const lean_object* l_Lean_instReprImport_repr___redArg___closed__14 = (const lean_object*)&l_Lean_instReprImport_repr___redArg___closed__14_value;
static lean_once_cell_t l_Lean_instReprImport_repr___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instReprImport_repr___redArg___closed__15;
static const lean_string_object l_Lean_instReprImport_repr___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "isMeta"};
static const lean_object* l_Lean_instReprImport_repr___redArg___closed__16 = (const lean_object*)&l_Lean_instReprImport_repr___redArg___closed__16_value;
static const lean_ctor_object l_Lean_instReprImport_repr___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprImport_repr___redArg___closed__16_value)}};
static const lean_object* l_Lean_instReprImport_repr___redArg___closed__17 = (const lean_object*)&l_Lean_instReprImport_repr___redArg___closed__17_value;
static const lean_string_object l_Lean_instReprImport_repr___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " }"};
static const lean_object* l_Lean_instReprImport_repr___redArg___closed__18 = (const lean_object*)&l_Lean_instReprImport_repr___redArg___closed__18_value;
static lean_once_cell_t l_Lean_instReprImport_repr___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instReprImport_repr___redArg___closed__19;
static lean_once_cell_t l_Lean_instReprImport_repr___redArg___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instReprImport_repr___redArg___closed__20;
static const lean_ctor_object l_Lean_instReprImport_repr___redArg___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprImport_repr___redArg___closed__0_value)}};
static const lean_object* l_Lean_instReprImport_repr___redArg___closed__21 = (const lean_object*)&l_Lean_instReprImport_repr___redArg___closed__21_value;
static const lean_ctor_object l_Lean_instReprImport_repr___redArg___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprImport_repr___redArg___closed__18_value)}};
static const lean_object* l_Lean_instReprImport_repr___redArg___closed__22 = (const lean_object*)&l_Lean_instReprImport_repr___redArg___closed__22_value;
LEAN_EXPORT lean_object* l_Lean_instReprImport_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instReprImport_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instReprImport_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instReprImport___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instReprImport_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instReprImport___closed__0 = (const lean_object*)&l_Lean_instReprImport___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instReprImport = (const lean_object*)&l_Lean_instReprImport___closed__0_value;
static const lean_ctor_object l_Lean_instInhabitedImport_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 1, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_instInhabitedImport_default___closed__0 = (const lean_object*)&l_Lean_instInhabitedImport_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedImport_default = (const lean_object*)&l_Lean_instInhabitedImport_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedImport = (const lean_object*)&l_Lean_instInhabitedImport_default___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_instToJsonImport_toJson_spec__0(lean_object*, lean_object*);
static const lean_array_object l_Lean_instToJsonImport_toJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_instToJsonImport_toJson___closed__0 = (const lean_object*)&l_Lean_instToJsonImport_toJson___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instToJsonImport_toJson(lean_object*);
static const lean_closure_object l_Lean_instToJsonImport___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instToJsonImport_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instToJsonImport___closed__0 = (const lean_object*)&l_Lean_instToJsonImport___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instToJsonImport = (const lean_object*)&l_Lean_instToJsonImport___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonImport_fromJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonImport_fromJson_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonImport_fromJson_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonImport_fromJson_spec__1___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_instFromJsonImport_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_instFromJsonImport_fromJson___closed__0 = (const lean_object*)&l_Lean_instFromJsonImport_fromJson___closed__0_value;
static const lean_string_object l_Lean_instFromJsonImport_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Import"};
static const lean_object* l_Lean_instFromJsonImport_fromJson___closed__1 = (const lean_object*)&l_Lean_instFromJsonImport_fromJson___closed__1_value;
static const lean_ctor_object l_Lean_instFromJsonImport_fromJson___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instFromJsonImport_fromJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_instFromJsonImport_fromJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_instFromJsonImport_fromJson___closed__2_value_aux_0),((lean_object*)&l_Lean_instFromJsonImport_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(29, 47, 116, 218, 39, 28, 172, 37)}};
static const lean_object* l_Lean_instFromJsonImport_fromJson___closed__2 = (const lean_object*)&l_Lean_instFromJsonImport_fromJson___closed__2_value;
static lean_once_cell_t l_Lean_instFromJsonImport_fromJson___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonImport_fromJson___closed__3;
static const lean_string_object l_Lean_instFromJsonImport_fromJson___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l_Lean_instFromJsonImport_fromJson___closed__4 = (const lean_object*)&l_Lean_instFromJsonImport_fromJson___closed__4_value;
static lean_once_cell_t l_Lean_instFromJsonImport_fromJson___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonImport_fromJson___closed__5;
static const lean_ctor_object l_Lean_instFromJsonImport_fromJson___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instReprImport_repr___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(119, 13, 181, 135, 119, 7, 66, 71)}};
static const lean_object* l_Lean_instFromJsonImport_fromJson___closed__6 = (const lean_object*)&l_Lean_instFromJsonImport_fromJson___closed__6_value;
static lean_once_cell_t l_Lean_instFromJsonImport_fromJson___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonImport_fromJson___closed__7;
static lean_once_cell_t l_Lean_instFromJsonImport_fromJson___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonImport_fromJson___closed__8;
static const lean_string_object l_Lean_instFromJsonImport_fromJson___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ": "};
static const lean_object* l_Lean_instFromJsonImport_fromJson___closed__9 = (const lean_object*)&l_Lean_instFromJsonImport_fromJson___closed__9_value;
static lean_once_cell_t l_Lean_instFromJsonImport_fromJson___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonImport_fromJson___closed__10;
static const lean_ctor_object l_Lean_instFromJsonImport_fromJson___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instReprImport_repr___redArg___closed__10_value),LEAN_SCALAR_PTR_LITERAL(55, 207, 23, 186, 33, 19, 88, 171)}};
static const lean_object* l_Lean_instFromJsonImport_fromJson___closed__11 = (const lean_object*)&l_Lean_instFromJsonImport_fromJson___closed__11_value;
static lean_once_cell_t l_Lean_instFromJsonImport_fromJson___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonImport_fromJson___closed__12;
static lean_once_cell_t l_Lean_instFromJsonImport_fromJson___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonImport_fromJson___closed__13;
static lean_once_cell_t l_Lean_instFromJsonImport_fromJson___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonImport_fromJson___closed__14;
static const lean_ctor_object l_Lean_instFromJsonImport_fromJson___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instReprImport_repr___redArg___closed__13_value),LEAN_SCALAR_PTR_LITERAL(18, 58, 236, 181, 205, 109, 15, 233)}};
static const lean_object* l_Lean_instFromJsonImport_fromJson___closed__15 = (const lean_object*)&l_Lean_instFromJsonImport_fromJson___closed__15_value;
static lean_once_cell_t l_Lean_instFromJsonImport_fromJson___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonImport_fromJson___closed__16;
static lean_once_cell_t l_Lean_instFromJsonImport_fromJson___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonImport_fromJson___closed__17;
static lean_once_cell_t l_Lean_instFromJsonImport_fromJson___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonImport_fromJson___closed__18;
static const lean_ctor_object l_Lean_instFromJsonImport_fromJson___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instReprImport_repr___redArg___closed__16_value),LEAN_SCALAR_PTR_LITERAL(249, 28, 190, 209, 3, 53, 190, 55)}};
static const lean_object* l_Lean_instFromJsonImport_fromJson___closed__19 = (const lean_object*)&l_Lean_instFromJsonImport_fromJson___closed__19_value;
static lean_once_cell_t l_Lean_instFromJsonImport_fromJson___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonImport_fromJson___closed__20;
static lean_once_cell_t l_Lean_instFromJsonImport_fromJson___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonImport_fromJson___closed__21;
static lean_once_cell_t l_Lean_instFromJsonImport_fromJson___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonImport_fromJson___closed__22;
LEAN_EXPORT struct lean_results_1 l_Lean_instFromJsonImport_fromJson(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instFromJsonImport_fromJson___boxed(lean_object*);
static const lean_closure_object l_Lean_instFromJsonImport___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instFromJsonImport_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instFromJsonImport___closed__0 = (const lean_object*)&l_Lean_instFromJsonImport___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instFromJsonImport = (const lean_object*)&l_Lean_instFromJsonImport___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_instBEqImport_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instBEqImport_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instBEqImport___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqImport_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instBEqImport___closed__0 = (const lean_object*)&l_Lean_instBEqImport___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instBEqImport = (const lean_object*)&l_Lean_instBEqImport___closed__0_value;
LEAN_EXPORT uint64_t l_Lean_instHashableImport_hash(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instHashableImport_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_instHashableImport___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instHashableImport_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instHashableImport___closed__0 = (const lean_object*)&l_Lean_instHashableImport___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instHashableImport = (const lean_object*)&l_Lean_instHashableImport___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instCoeNameImport___lam__0(lean_object*);
static const lean_closure_object l_Lean_instCoeNameImport___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instCoeNameImport___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instCoeNameImport___closed__0 = (const lean_object*)&l_Lean_instCoeNameImport___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instCoeNameImport = (const lean_object*)&l_Lean_instCoeNameImport___closed__0_value;
static const lean_string_object l_Lean_instToStringImport___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "import "};
static const lean_object* l_Lean_instToStringImport___lam__0___closed__0 = (const lean_object*)&l_Lean_instToStringImport___lam__0___closed__0_value;
static const lean_string_object l_Lean_instToStringImport___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_instToStringImport___lam__0___closed__1 = (const lean_object*)&l_Lean_instToStringImport___lam__0___closed__1_value;
static const lean_string_object l_Lean_instToStringImport___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "all "};
static const lean_object* l_Lean_instToStringImport___lam__0___closed__2 = (const lean_object*)&l_Lean_instToStringImport___lam__0___closed__2_value;
static const lean_string_object l_Lean_instToStringImport___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "meta "};
static const lean_object* l_Lean_instToStringImport___lam__0___closed__3 = (const lean_object*)&l_Lean_instToStringImport___lam__0___closed__3_value;
static const lean_string_object l_Lean_instToStringImport___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "public "};
static const lean_object* l_Lean_instToStringImport___lam__0___closed__4 = (const lean_object*)&l_Lean_instToStringImport___lam__0___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_instToStringImport___lam__0(lean_object*);
static const lean_closure_object l_Lean_instToStringImport___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instToStringImport___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instToStringImport___closed__0 = (const lean_object*)&l_Lean_instToStringImport___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instToStringImport = (const lean_object*)&l_Lean_instToStringImport___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_IRPhases_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_IRPhases_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IRPhases_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IRPhases_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IRPhases_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IRPhases_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IRPhases_runtime_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IRPhases_runtime_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IRPhases_runtime_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IRPhases_runtime_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IRPhases_comptime_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IRPhases_comptime_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IRPhases_comptime_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IRPhases_comptime_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IRPhases_all_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IRPhases_all_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IRPhases_all_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IRPhases_all_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_instInhabitedIRPhases_default;
LEAN_EXPORT uint8_t l_Lean_instInhabitedIRPhases;
LEAN_EXPORT uint8_t l_Lean_instBEqIRPhases_beq(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_instBEqIRPhases_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instBEqIRPhases___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqIRPhases_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instBEqIRPhases___closed__0 = (const lean_object*)&l_Lean_instBEqIRPhases___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instBEqIRPhases = (const lean_object*)&l_Lean_instBEqIRPhases___closed__0_value;
static const lean_string_object l_Lean_instReprIRPhases_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.IRPhases.runtime"};
static const lean_object* l_Lean_instReprIRPhases_repr___closed__0 = (const lean_object*)&l_Lean_instReprIRPhases_repr___closed__0_value;
static const lean_ctor_object l_Lean_instReprIRPhases_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprIRPhases_repr___closed__0_value)}};
static const lean_object* l_Lean_instReprIRPhases_repr___closed__1 = (const lean_object*)&l_Lean_instReprIRPhases_repr___closed__1_value;
static const lean_string_object l_Lean_instReprIRPhases_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Lean.IRPhases.comptime"};
static const lean_object* l_Lean_instReprIRPhases_repr___closed__2 = (const lean_object*)&l_Lean_instReprIRPhases_repr___closed__2_value;
static const lean_ctor_object l_Lean_instReprIRPhases_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprIRPhases_repr___closed__2_value)}};
static const lean_object* l_Lean_instReprIRPhases_repr___closed__3 = (const lean_object*)&l_Lean_instReprIRPhases_repr___closed__3_value;
static const lean_string_object l_Lean_instReprIRPhases_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Lean.IRPhases.all"};
static const lean_object* l_Lean_instReprIRPhases_repr___closed__4 = (const lean_object*)&l_Lean_instReprIRPhases_repr___closed__4_value;
static const lean_ctor_object l_Lean_instReprIRPhases_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprIRPhases_repr___closed__4_value)}};
static const lean_object* l_Lean_instReprIRPhases_repr___closed__5 = (const lean_object*)&l_Lean_instReprIRPhases_repr___closed__5_value;
static lean_once_cell_t l_Lean_instReprIRPhases_repr___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instReprIRPhases_repr___closed__6;
static lean_once_cell_t l_Lean_instReprIRPhases_repr___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instReprIRPhases_repr___closed__7;
LEAN_EXPORT lean_object* l_Lean_instReprIRPhases_repr(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instReprIRPhases_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instReprIRPhases___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instReprIRPhases_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instReprIRPhases___closed__0 = (const lean_object*)&l_Lean_instReprIRPhases___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instReprIRPhases = (const lean_object*)&l_Lean_instReprIRPhases___closed__0_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0_spec__0(lean_object*, lean_object*);
static const lean_string_object l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "#["};
static const lean_object* l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__0 = (const lean_object*)&l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__0_value;
static const lean_ctor_object l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprImport_repr___redArg___closed__9_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__1 = (const lean_object*)&l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__1_value;
static const lean_string_object l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__2 = (const lean_object*)&l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__2_value;
static lean_once_cell_t l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__3;
static lean_once_cell_t l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__4;
static const lean_ctor_object l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__0_value)}};
static const lean_object* l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__5 = (const lean_object*)&l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__5_value;
static const lean_ctor_object l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__2_value)}};
static const lean_object* l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__6 = (const lean_object*)&l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__6_value;
static const lean_string_object l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "#[]"};
static const lean_object* l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__7 = (const lean_object*)&l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__7_value;
static const lean_ctor_object l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__7_value)}};
static const lean_object* l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__8 = (const lean_object*)&l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__8_value;
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0(lean_object*);
static const lean_string_object l_Lean_instReprModuleHeader_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "imports"};
static const lean_object* l_Lean_instReprModuleHeader_repr___redArg___closed__0 = (const lean_object*)&l_Lean_instReprModuleHeader_repr___redArg___closed__0_value;
static const lean_ctor_object l_Lean_instReprModuleHeader_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprModuleHeader_repr___redArg___closed__0_value)}};
static const lean_object* l_Lean_instReprModuleHeader_repr___redArg___closed__1 = (const lean_object*)&l_Lean_instReprModuleHeader_repr___redArg___closed__1_value;
static const lean_ctor_object l_Lean_instReprModuleHeader_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instReprModuleHeader_repr___redArg___closed__1_value)}};
static const lean_object* l_Lean_instReprModuleHeader_repr___redArg___closed__2 = (const lean_object*)&l_Lean_instReprModuleHeader_repr___redArg___closed__2_value;
static const lean_ctor_object l_Lean_instReprModuleHeader_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprModuleHeader_repr___redArg___closed__2_value),((lean_object*)&l_Lean_instReprImport_repr___redArg___closed__5_value)}};
static const lean_object* l_Lean_instReprModuleHeader_repr___redArg___closed__3 = (const lean_object*)&l_Lean_instReprModuleHeader_repr___redArg___closed__3_value;
static lean_once_cell_t l_Lean_instReprModuleHeader_repr___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instReprModuleHeader_repr___redArg___closed__4;
static const lean_string_object l_Lean_instReprModuleHeader_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "isModule"};
static const lean_object* l_Lean_instReprModuleHeader_repr___redArg___closed__5 = (const lean_object*)&l_Lean_instReprModuleHeader_repr___redArg___closed__5_value;
static const lean_ctor_object l_Lean_instReprModuleHeader_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprModuleHeader_repr___redArg___closed__5_value)}};
static const lean_object* l_Lean_instReprModuleHeader_repr___redArg___closed__6 = (const lean_object*)&l_Lean_instReprModuleHeader_repr___redArg___closed__6_value;
static lean_once_cell_t l_Lean_instReprModuleHeader_repr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instReprModuleHeader_repr___redArg___closed__7;
LEAN_EXPORT lean_object* l_Lean_instReprModuleHeader_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instReprModuleHeader_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instReprModuleHeader_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instReprModuleHeader___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instReprModuleHeader_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instReprModuleHeader___closed__0 = (const lean_object*)&l_Lean_instReprModuleHeader___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instReprModuleHeader = (const lean_object*)&l_Lean_instReprModuleHeader___closed__0_value;
static const lean_array_object l_Lean_instInhabitedModuleHeader_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_instInhabitedModuleHeader_default___closed__0 = (const lean_object*)&l_Lean_instInhabitedModuleHeader_default___closed__0_value;
static const lean_ctor_object l_Lean_instInhabitedModuleHeader_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_instInhabitedModuleHeader_default___closed__0_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_instInhabitedModuleHeader_default___closed__1 = (const lean_object*)&l_Lean_instInhabitedModuleHeader_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedModuleHeader_default = (const lean_object*)&l_Lean_instInhabitedModuleHeader_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedModuleHeader = (const lean_object*)&l_Lean_instInhabitedModuleHeader_default___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_instToJsonModuleHeader_toJson_spec__0_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_instToJsonModuleHeader_toJson_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_instToJsonModuleHeader_toJson_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instToJsonModuleHeader_toJson(lean_object*);
static const lean_closure_object l_Lean_instToJsonModuleHeader___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instToJsonModuleHeader_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instToJsonModuleHeader___closed__0 = (const lean_object*)&l_Lean_instToJsonModuleHeader___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instToJsonModuleHeader = (const lean_object*)&l_Lean_instToJsonModuleHeader___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleHeader_fromJson_spec__0_spec__0_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleHeader_fromJson_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleHeader_fromJson_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "expected JSON array, got '"};
static const lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleHeader_fromJson_spec__0_spec__0___closed__0 = (const lean_object*)&l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleHeader_fromJson_spec__0_spec__0___closed__0_value;
static const lean_string_object l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleHeader_fromJson_spec__0_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleHeader_fromJson_spec__0_spec__0___closed__1 = (const lean_object*)&l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleHeader_fromJson_spec__0_spec__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleHeader_fromJson_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleHeader_fromJson_spec__0_spec__0___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleHeader_fromJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleHeader_fromJson_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_instFromJsonModuleHeader_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "ModuleHeader"};
static const lean_object* l_Lean_instFromJsonModuleHeader_fromJson___closed__0 = (const lean_object*)&l_Lean_instFromJsonModuleHeader_fromJson___closed__0_value;
static const lean_ctor_object l_Lean_instFromJsonModuleHeader_fromJson___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instFromJsonImport_fromJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_instFromJsonModuleHeader_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_instFromJsonModuleHeader_fromJson___closed__1_value_aux_0),((lean_object*)&l_Lean_instFromJsonModuleHeader_fromJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(188, 133, 47, 53, 204, 105, 198, 136)}};
static const lean_object* l_Lean_instFromJsonModuleHeader_fromJson___closed__1 = (const lean_object*)&l_Lean_instFromJsonModuleHeader_fromJson___closed__1_value;
static lean_once_cell_t l_Lean_instFromJsonModuleHeader_fromJson___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleHeader_fromJson___closed__2;
static lean_once_cell_t l_Lean_instFromJsonModuleHeader_fromJson___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleHeader_fromJson___closed__3;
static const lean_ctor_object l_Lean_instFromJsonModuleHeader_fromJson___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instReprModuleHeader_repr___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(91, 36, 215, 236, 248, 74, 62, 169)}};
static const lean_object* l_Lean_instFromJsonModuleHeader_fromJson___closed__4 = (const lean_object*)&l_Lean_instFromJsonModuleHeader_fromJson___closed__4_value;
static lean_once_cell_t l_Lean_instFromJsonModuleHeader_fromJson___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleHeader_fromJson___closed__5;
static lean_once_cell_t l_Lean_instFromJsonModuleHeader_fromJson___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleHeader_fromJson___closed__6;
static lean_once_cell_t l_Lean_instFromJsonModuleHeader_fromJson___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleHeader_fromJson___closed__7;
static const lean_ctor_object l_Lean_instFromJsonModuleHeader_fromJson___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instReprModuleHeader_repr___redArg___closed__5_value),LEAN_SCALAR_PTR_LITERAL(63, 113, 75, 226, 154, 4, 86, 101)}};
static const lean_object* l_Lean_instFromJsonModuleHeader_fromJson___closed__8 = (const lean_object*)&l_Lean_instFromJsonModuleHeader_fromJson___closed__8_value;
static lean_once_cell_t l_Lean_instFromJsonModuleHeader_fromJson___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleHeader_fromJson___closed__9;
static lean_once_cell_t l_Lean_instFromJsonModuleHeader_fromJson___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleHeader_fromJson___closed__10;
static lean_once_cell_t l_Lean_instFromJsonModuleHeader_fromJson___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleHeader_fromJson___closed__11;
LEAN_EXPORT struct lean_results_1 l_Lean_instFromJsonModuleHeader_fromJson(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instFromJsonModuleHeader_fromJson___boxed(lean_object*);
static const lean_closure_object l_Lean_instFromJsonModuleHeader___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instFromJsonModuleHeader_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instFromJsonModuleHeader___closed__0 = (const lean_object*)&l_Lean_instFromJsonModuleHeader___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instFromJsonModuleHeader = (const lean_object*)&l_Lean_instFromJsonModuleHeader___closed__0_value;
static const lean_string_object l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0_spec__0_spec__1___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "FilePath.mk "};
static const lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0_spec__0_spec__1___lam__0___closed__0 = (const lean_object*)&l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0_spec__0_spec__1___lam__0___closed__0_value;
static const lean_ctor_object l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0_spec__0_spec__1___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0_spec__0_spec__1___lam__0___closed__0_value)}};
static const lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0_spec__0_spec__1___lam__0___closed__1 = (const lean_object*)&l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0_spec__0_spec__1___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0_spec__0_spec__1___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0_spec__0_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_repr___at___00Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0(lean_object*);
static const lean_string_object l_Lean_instReprImportArtifacts_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "toArrays"};
static const lean_object* l_Lean_instReprImportArtifacts_repr___redArg___closed__0 = (const lean_object*)&l_Lean_instReprImportArtifacts_repr___redArg___closed__0_value;
static const lean_ctor_object l_Lean_instReprImportArtifacts_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprImportArtifacts_repr___redArg___closed__0_value)}};
static const lean_object* l_Lean_instReprImportArtifacts_repr___redArg___closed__1 = (const lean_object*)&l_Lean_instReprImportArtifacts_repr___redArg___closed__1_value;
static const lean_ctor_object l_Lean_instReprImportArtifacts_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instReprImportArtifacts_repr___redArg___closed__1_value)}};
static const lean_object* l_Lean_instReprImportArtifacts_repr___redArg___closed__2 = (const lean_object*)&l_Lean_instReprImportArtifacts_repr___redArg___closed__2_value;
static const lean_ctor_object l_Lean_instReprImportArtifacts_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprImportArtifacts_repr___redArg___closed__2_value),((lean_object*)&l_Lean_instReprImport_repr___redArg___closed__5_value)}};
static const lean_object* l_Lean_instReprImportArtifacts_repr___redArg___closed__3 = (const lean_object*)&l_Lean_instReprImportArtifacts_repr___redArg___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_instReprImportArtifacts_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instReprImportArtifacts_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instReprImportArtifacts_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instReprImportArtifacts___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instReprImportArtifacts_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instReprImportArtifacts___closed__0 = (const lean_object*)&l_Lean_instReprImportArtifacts___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instReprImportArtifacts = (const lean_object*)&l_Lean_instReprImportArtifacts___closed__0_value;
static const lean_array_object l_Lean_instInhabitedImportArtifacts_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_instInhabitedImportArtifacts_default___closed__0 = (const lean_object*)&l_Lean_instInhabitedImportArtifacts_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedImportArtifacts_default = (const lean_object*)&l_Lean_instInhabitedImportArtifacts_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedImportArtifacts = (const lean_object*)&l_Lean_instInhabitedImportArtifacts_default___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instToJsonImportArtifacts___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instToJsonImportArtifacts___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instToJsonFilePath___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instToJsonImportArtifacts___closed__0 = (const lean_object*)&l_Lean_instToJsonImportArtifacts___closed__0_value;
static const lean_closure_object l_Lean_instToJsonImportArtifacts___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Array_toJson, .m_arity = 3, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instToJsonImportArtifacts___closed__0_value)} };
static const lean_object* l_Lean_instToJsonImportArtifacts___closed__1 = (const lean_object*)&l_Lean_instToJsonImportArtifacts___closed__1_value;
static const lean_closure_object l_Lean_instToJsonImportArtifacts___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instToJsonImportArtifacts___lam__0, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_instToJsonImportArtifacts___closed__1_value)} };
static const lean_object* l_Lean_instToJsonImportArtifacts___closed__2 = (const lean_object*)&l_Lean_instToJsonImportArtifacts___closed__2_value;
LEAN_EXPORT const lean_object* l_Lean_instToJsonImportArtifacts = (const lean_object*)&l_Lean_instToJsonImportArtifacts___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_instFromJsonImportArtifacts___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instFromJsonImportArtifacts___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instFromJsonImportArtifacts___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instFromJsonFilePath___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instFromJsonImportArtifacts___closed__0 = (const lean_object*)&l_Lean_instFromJsonImportArtifacts___closed__0_value;
static const lean_closure_object l_Lean_instFromJsonImportArtifacts___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Array_fromJson_x3f___boxed, .m_arity = 3, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instFromJsonImportArtifacts___closed__0_value)} };
static const lean_object* l_Lean_instFromJsonImportArtifacts___closed__1 = (const lean_object*)&l_Lean_instFromJsonImportArtifacts___closed__1_value;
static const lean_closure_object l_Lean_instFromJsonImportArtifacts___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instFromJsonImportArtifacts___lam__0___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_instFromJsonImportArtifacts___closed__1_value)} };
static const lean_object* l_Lean_instFromJsonImportArtifacts___closed__2 = (const lean_object*)&l_Lean_instFromJsonImportArtifacts___closed__2_value;
LEAN_EXPORT const lean_object* l_Lean_instFromJsonImportArtifacts = (const lean_object*)&l_Lean_instFromJsonImportArtifacts___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_ImportArtifacts_olean_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportArtifacts_olean_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportArtifacts_oleanServer_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportArtifacts_oleanServer_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportArtifacts_oleanPrivate_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportArtifacts_oleanPrivate_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportArtifacts_irSig_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportArtifacts_irSig_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportArtifacts_ir_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportArtifacts_ir_x3f___boxed(lean_object*);
static const lean_array_object l_Lean_ImportArtifacts_oleanParts___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_ImportArtifacts_oleanParts___closed__0 = (const lean_object*)&l_Lean_ImportArtifacts_oleanParts___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_ImportArtifacts_oleanParts(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportArtifacts_oleanParts___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportArtifacts_irParts(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportArtifacts_irParts___boxed(lean_object*);
static const lean_string_object l_Option_repr___at___00Lean_instReprModuleArtifacts_repr_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "none"};
static const lean_object* l_Option_repr___at___00Lean_instReprModuleArtifacts_repr_spec__0___closed__0 = (const lean_object*)&l_Option_repr___at___00Lean_instReprModuleArtifacts_repr_spec__0___closed__0_value;
static const lean_ctor_object l_Option_repr___at___00Lean_instReprModuleArtifacts_repr_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Option_repr___at___00Lean_instReprModuleArtifacts_repr_spec__0___closed__0_value)}};
static const lean_object* l_Option_repr___at___00Lean_instReprModuleArtifacts_repr_spec__0___closed__1 = (const lean_object*)&l_Option_repr___at___00Lean_instReprModuleArtifacts_repr_spec__0___closed__1_value;
static const lean_string_object l_Option_repr___at___00Lean_instReprModuleArtifacts_repr_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "some "};
static const lean_object* l_Option_repr___at___00Lean_instReprModuleArtifacts_repr_spec__0___closed__2 = (const lean_object*)&l_Option_repr___at___00Lean_instReprModuleArtifacts_repr_spec__0___closed__2_value;
static const lean_ctor_object l_Option_repr___at___00Lean_instReprModuleArtifacts_repr_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Option_repr___at___00Lean_instReprModuleArtifacts_repr_spec__0___closed__2_value)}};
static const lean_object* l_Option_repr___at___00Lean_instReprModuleArtifacts_repr_spec__0___closed__3 = (const lean_object*)&l_Option_repr___at___00Lean_instReprModuleArtifacts_repr_spec__0___closed__3_value;
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_instReprModuleArtifacts_repr_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_instReprModuleArtifacts_repr_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_instReprModuleArtifacts_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "lean\?"};
static const lean_object* l_Lean_instReprModuleArtifacts_repr___redArg___closed__0 = (const lean_object*)&l_Lean_instReprModuleArtifacts_repr___redArg___closed__0_value;
static const lean_ctor_object l_Lean_instReprModuleArtifacts_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprModuleArtifacts_repr___redArg___closed__0_value)}};
static const lean_object* l_Lean_instReprModuleArtifacts_repr___redArg___closed__1 = (const lean_object*)&l_Lean_instReprModuleArtifacts_repr___redArg___closed__1_value;
static const lean_ctor_object l_Lean_instReprModuleArtifacts_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instReprModuleArtifacts_repr___redArg___closed__1_value)}};
static const lean_object* l_Lean_instReprModuleArtifacts_repr___redArg___closed__2 = (const lean_object*)&l_Lean_instReprModuleArtifacts_repr___redArg___closed__2_value;
static const lean_ctor_object l_Lean_instReprModuleArtifacts_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprModuleArtifacts_repr___redArg___closed__2_value),((lean_object*)&l_Lean_instReprImport_repr___redArg___closed__5_value)}};
static const lean_object* l_Lean_instReprModuleArtifacts_repr___redArg___closed__3 = (const lean_object*)&l_Lean_instReprModuleArtifacts_repr___redArg___closed__3_value;
static lean_once_cell_t l_Lean_instReprModuleArtifacts_repr___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instReprModuleArtifacts_repr___redArg___closed__4;
static const lean_string_object l_Lean_instReprModuleArtifacts_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "olean\?"};
static const lean_object* l_Lean_instReprModuleArtifacts_repr___redArg___closed__5 = (const lean_object*)&l_Lean_instReprModuleArtifacts_repr___redArg___closed__5_value;
static const lean_ctor_object l_Lean_instReprModuleArtifacts_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprModuleArtifacts_repr___redArg___closed__5_value)}};
static const lean_object* l_Lean_instReprModuleArtifacts_repr___redArg___closed__6 = (const lean_object*)&l_Lean_instReprModuleArtifacts_repr___redArg___closed__6_value;
static const lean_string_object l_Lean_instReprModuleArtifacts_repr___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "oleanServer\?"};
static const lean_object* l_Lean_instReprModuleArtifacts_repr___redArg___closed__7 = (const lean_object*)&l_Lean_instReprModuleArtifacts_repr___redArg___closed__7_value;
static const lean_ctor_object l_Lean_instReprModuleArtifacts_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprModuleArtifacts_repr___redArg___closed__7_value)}};
static const lean_object* l_Lean_instReprModuleArtifacts_repr___redArg___closed__8 = (const lean_object*)&l_Lean_instReprModuleArtifacts_repr___redArg___closed__8_value;
static lean_once_cell_t l_Lean_instReprModuleArtifacts_repr___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instReprModuleArtifacts_repr___redArg___closed__9;
static const lean_string_object l_Lean_instReprModuleArtifacts_repr___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "oleanPrivate\?"};
static const lean_object* l_Lean_instReprModuleArtifacts_repr___redArg___closed__10 = (const lean_object*)&l_Lean_instReprModuleArtifacts_repr___redArg___closed__10_value;
static const lean_ctor_object l_Lean_instReprModuleArtifacts_repr___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprModuleArtifacts_repr___redArg___closed__10_value)}};
static const lean_object* l_Lean_instReprModuleArtifacts_repr___redArg___closed__11 = (const lean_object*)&l_Lean_instReprModuleArtifacts_repr___redArg___closed__11_value;
static lean_once_cell_t l_Lean_instReprModuleArtifacts_repr___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instReprModuleArtifacts_repr___redArg___closed__12;
static const lean_string_object l_Lean_instReprModuleArtifacts_repr___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "ilean\?"};
static const lean_object* l_Lean_instReprModuleArtifacts_repr___redArg___closed__13 = (const lean_object*)&l_Lean_instReprModuleArtifacts_repr___redArg___closed__13_value;
static const lean_ctor_object l_Lean_instReprModuleArtifacts_repr___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprModuleArtifacts_repr___redArg___closed__13_value)}};
static const lean_object* l_Lean_instReprModuleArtifacts_repr___redArg___closed__14 = (const lean_object*)&l_Lean_instReprModuleArtifacts_repr___redArg___closed__14_value;
static const lean_string_object l_Lean_instReprModuleArtifacts_repr___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "irSig\?"};
static const lean_object* l_Lean_instReprModuleArtifacts_repr___redArg___closed__15 = (const lean_object*)&l_Lean_instReprModuleArtifacts_repr___redArg___closed__15_value;
static const lean_ctor_object l_Lean_instReprModuleArtifacts_repr___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprModuleArtifacts_repr___redArg___closed__15_value)}};
static const lean_object* l_Lean_instReprModuleArtifacts_repr___redArg___closed__16 = (const lean_object*)&l_Lean_instReprModuleArtifacts_repr___redArg___closed__16_value;
static const lean_string_object l_Lean_instReprModuleArtifacts_repr___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "ir\?"};
static const lean_object* l_Lean_instReprModuleArtifacts_repr___redArg___closed__17 = (const lean_object*)&l_Lean_instReprModuleArtifacts_repr___redArg___closed__17_value;
static const lean_ctor_object l_Lean_instReprModuleArtifacts_repr___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprModuleArtifacts_repr___redArg___closed__17_value)}};
static const lean_object* l_Lean_instReprModuleArtifacts_repr___redArg___closed__18 = (const lean_object*)&l_Lean_instReprModuleArtifacts_repr___redArg___closed__18_value;
static lean_once_cell_t l_Lean_instReprModuleArtifacts_repr___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instReprModuleArtifacts_repr___redArg___closed__19;
static const lean_string_object l_Lean_instReprModuleArtifacts_repr___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "c\?"};
static const lean_object* l_Lean_instReprModuleArtifacts_repr___redArg___closed__20 = (const lean_object*)&l_Lean_instReprModuleArtifacts_repr___redArg___closed__20_value;
static const lean_ctor_object l_Lean_instReprModuleArtifacts_repr___redArg___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprModuleArtifacts_repr___redArg___closed__20_value)}};
static const lean_object* l_Lean_instReprModuleArtifacts_repr___redArg___closed__21 = (const lean_object*)&l_Lean_instReprModuleArtifacts_repr___redArg___closed__21_value;
static lean_once_cell_t l_Lean_instReprModuleArtifacts_repr___redArg___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instReprModuleArtifacts_repr___redArg___closed__22;
static const lean_string_object l_Lean_instReprModuleArtifacts_repr___redArg___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "bc\?"};
static const lean_object* l_Lean_instReprModuleArtifacts_repr___redArg___closed__23 = (const lean_object*)&l_Lean_instReprModuleArtifacts_repr___redArg___closed__23_value;
static const lean_ctor_object l_Lean_instReprModuleArtifacts_repr___redArg___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprModuleArtifacts_repr___redArg___closed__23_value)}};
static const lean_object* l_Lean_instReprModuleArtifacts_repr___redArg___closed__24 = (const lean_object*)&l_Lean_instReprModuleArtifacts_repr___redArg___closed__24_value;
LEAN_EXPORT lean_object* l_Lean_instReprModuleArtifacts_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instReprModuleArtifacts_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instReprModuleArtifacts_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instReprModuleArtifacts___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instReprModuleArtifacts_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instReprModuleArtifacts___closed__0 = (const lean_object*)&l_Lean_instReprModuleArtifacts___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instReprModuleArtifacts = (const lean_object*)&l_Lean_instReprModuleArtifacts___closed__0_value;
static const lean_ctor_object l_Lean_instInhabitedModuleArtifacts_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*9 + 0, .m_other = 9, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_instInhabitedModuleArtifacts_default___closed__0 = (const lean_object*)&l_Lean_instInhabitedModuleArtifacts_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedModuleArtifacts_default = (const lean_object*)&l_Lean_instInhabitedModuleArtifacts_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedModuleArtifacts = (const lean_object*)&l_Lean_instInhabitedModuleArtifacts_default___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Json_opt___at___00Lean_instToJsonModuleArtifacts_toJson_spec__0(lean_object*, lean_object*);
static const lean_string_object l_Lean_instToJsonModuleArtifacts_toJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_instToJsonModuleArtifacts_toJson___closed__0 = (const lean_object*)&l_Lean_instToJsonModuleArtifacts_toJson___closed__0_value;
static const lean_string_object l_Lean_instToJsonModuleArtifacts_toJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "olean"};
static const lean_object* l_Lean_instToJsonModuleArtifacts_toJson___closed__1 = (const lean_object*)&l_Lean_instToJsonModuleArtifacts_toJson___closed__1_value;
static const lean_string_object l_Lean_instToJsonModuleArtifacts_toJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "oleanServer"};
static const lean_object* l_Lean_instToJsonModuleArtifacts_toJson___closed__2 = (const lean_object*)&l_Lean_instToJsonModuleArtifacts_toJson___closed__2_value;
static const lean_string_object l_Lean_instToJsonModuleArtifacts_toJson___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "oleanPrivate"};
static const lean_object* l_Lean_instToJsonModuleArtifacts_toJson___closed__3 = (const lean_object*)&l_Lean_instToJsonModuleArtifacts_toJson___closed__3_value;
static const lean_string_object l_Lean_instToJsonModuleArtifacts_toJson___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ilean"};
static const lean_object* l_Lean_instToJsonModuleArtifacts_toJson___closed__4 = (const lean_object*)&l_Lean_instToJsonModuleArtifacts_toJson___closed__4_value;
static const lean_string_object l_Lean_instToJsonModuleArtifacts_toJson___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "irSig"};
static const lean_object* l_Lean_instToJsonModuleArtifacts_toJson___closed__5 = (const lean_object*)&l_Lean_instToJsonModuleArtifacts_toJson___closed__5_value;
static const lean_string_object l_Lean_instToJsonModuleArtifacts_toJson___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "ir"};
static const lean_object* l_Lean_instToJsonModuleArtifacts_toJson___closed__6 = (const lean_object*)&l_Lean_instToJsonModuleArtifacts_toJson___closed__6_value;
static const lean_string_object l_Lean_instToJsonModuleArtifacts_toJson___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "c"};
static const lean_object* l_Lean_instToJsonModuleArtifacts_toJson___closed__7 = (const lean_object*)&l_Lean_instToJsonModuleArtifacts_toJson___closed__7_value;
static const lean_string_object l_Lean_instToJsonModuleArtifacts_toJson___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "bc"};
static const lean_object* l_Lean_instToJsonModuleArtifacts_toJson___closed__8 = (const lean_object*)&l_Lean_instToJsonModuleArtifacts_toJson___closed__8_value;
LEAN_EXPORT lean_object* l_Lean_instToJsonModuleArtifacts_toJson(lean_object*);
static const lean_closure_object l_Lean_instToJsonModuleArtifacts___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instToJsonModuleArtifacts_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instToJsonModuleArtifacts___closed__0 = (const lean_object*)&l_Lean_instToJsonModuleArtifacts___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instToJsonModuleArtifacts = (const lean_object*)&l_Lean_instToJsonModuleArtifacts___closed__0_value;
static const lean_ctor_object l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleArtifacts_fromJson_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleArtifacts_fromJson_spec__0_spec__0___closed__0 = (const lean_object*)&l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleArtifacts_fromJson_spec__0_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleArtifacts_fromJson_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleArtifacts_fromJson_spec__0_spec__0___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleArtifacts_fromJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleArtifacts_fromJson_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_instFromJsonModuleArtifacts_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "ModuleArtifacts"};
static const lean_object* l_Lean_instFromJsonModuleArtifacts_fromJson___closed__0 = (const lean_object*)&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__0_value;
static const lean_ctor_object l_Lean_instFromJsonModuleArtifacts_fromJson___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instFromJsonImport_fromJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_instFromJsonModuleArtifacts_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__1_value_aux_0),((lean_object*)&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(94, 81, 219, 106, 80, 78, 212, 83)}};
static const lean_object* l_Lean_instFromJsonModuleArtifacts_fromJson___closed__1 = (const lean_object*)&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__1_value;
static lean_once_cell_t l_Lean_instFromJsonModuleArtifacts_fromJson___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleArtifacts_fromJson___closed__2;
static lean_once_cell_t l_Lean_instFromJsonModuleArtifacts_fromJson___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleArtifacts_fromJson___closed__3;
static const lean_ctor_object l_Lean_instFromJsonModuleArtifacts_fromJson___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instReprModuleArtifacts_repr___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(113, 97, 121, 84, 79, 57, 27, 198)}};
static const lean_object* l_Lean_instFromJsonModuleArtifacts_fromJson___closed__4 = (const lean_object*)&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__4_value;
static lean_once_cell_t l_Lean_instFromJsonModuleArtifacts_fromJson___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleArtifacts_fromJson___closed__5;
static lean_once_cell_t l_Lean_instFromJsonModuleArtifacts_fromJson___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleArtifacts_fromJson___closed__6;
static lean_once_cell_t l_Lean_instFromJsonModuleArtifacts_fromJson___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleArtifacts_fromJson___closed__7;
static const lean_ctor_object l_Lean_instFromJsonModuleArtifacts_fromJson___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instReprModuleArtifacts_repr___redArg___closed__5_value),LEAN_SCALAR_PTR_LITERAL(92, 73, 25, 68, 136, 230, 12, 70)}};
static const lean_object* l_Lean_instFromJsonModuleArtifacts_fromJson___closed__8 = (const lean_object*)&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__8_value;
static lean_once_cell_t l_Lean_instFromJsonModuleArtifacts_fromJson___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleArtifacts_fromJson___closed__9;
static lean_once_cell_t l_Lean_instFromJsonModuleArtifacts_fromJson___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleArtifacts_fromJson___closed__10;
static lean_once_cell_t l_Lean_instFromJsonModuleArtifacts_fromJson___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleArtifacts_fromJson___closed__11;
static const lean_ctor_object l_Lean_instFromJsonModuleArtifacts_fromJson___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instReprModuleArtifacts_repr___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(73, 89, 207, 118, 14, 195, 79, 46)}};
static const lean_object* l_Lean_instFromJsonModuleArtifacts_fromJson___closed__12 = (const lean_object*)&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__12_value;
static lean_once_cell_t l_Lean_instFromJsonModuleArtifacts_fromJson___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleArtifacts_fromJson___closed__13;
static lean_once_cell_t l_Lean_instFromJsonModuleArtifacts_fromJson___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleArtifacts_fromJson___closed__14;
static lean_once_cell_t l_Lean_instFromJsonModuleArtifacts_fromJson___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleArtifacts_fromJson___closed__15;
static const lean_ctor_object l_Lean_instFromJsonModuleArtifacts_fromJson___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instReprModuleArtifacts_repr___redArg___closed__10_value),LEAN_SCALAR_PTR_LITERAL(208, 81, 131, 149, 87, 174, 61, 121)}};
static const lean_object* l_Lean_instFromJsonModuleArtifacts_fromJson___closed__16 = (const lean_object*)&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__16_value;
static lean_once_cell_t l_Lean_instFromJsonModuleArtifacts_fromJson___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleArtifacts_fromJson___closed__17;
static lean_once_cell_t l_Lean_instFromJsonModuleArtifacts_fromJson___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleArtifacts_fromJson___closed__18;
static lean_once_cell_t l_Lean_instFromJsonModuleArtifacts_fromJson___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleArtifacts_fromJson___closed__19;
static const lean_ctor_object l_Lean_instFromJsonModuleArtifacts_fromJson___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instReprModuleArtifacts_repr___redArg___closed__13_value),LEAN_SCALAR_PTR_LITERAL(71, 198, 131, 151, 180, 121, 147, 129)}};
static const lean_object* l_Lean_instFromJsonModuleArtifacts_fromJson___closed__20 = (const lean_object*)&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__20_value;
static lean_once_cell_t l_Lean_instFromJsonModuleArtifacts_fromJson___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleArtifacts_fromJson___closed__21;
static lean_once_cell_t l_Lean_instFromJsonModuleArtifacts_fromJson___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleArtifacts_fromJson___closed__22;
static lean_once_cell_t l_Lean_instFromJsonModuleArtifacts_fromJson___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleArtifacts_fromJson___closed__23;
static const lean_ctor_object l_Lean_instFromJsonModuleArtifacts_fromJson___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instReprModuleArtifacts_repr___redArg___closed__15_value),LEAN_SCALAR_PTR_LITERAL(115, 165, 122, 11, 39, 10, 7, 18)}};
static const lean_object* l_Lean_instFromJsonModuleArtifacts_fromJson___closed__24 = (const lean_object*)&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__24_value;
static lean_once_cell_t l_Lean_instFromJsonModuleArtifacts_fromJson___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleArtifacts_fromJson___closed__25;
static lean_once_cell_t l_Lean_instFromJsonModuleArtifacts_fromJson___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleArtifacts_fromJson___closed__26;
static lean_once_cell_t l_Lean_instFromJsonModuleArtifacts_fromJson___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleArtifacts_fromJson___closed__27;
static const lean_ctor_object l_Lean_instFromJsonModuleArtifacts_fromJson___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instReprModuleArtifacts_repr___redArg___closed__17_value),LEAN_SCALAR_PTR_LITERAL(107, 198, 234, 26, 172, 111, 119, 17)}};
static const lean_object* l_Lean_instFromJsonModuleArtifacts_fromJson___closed__28 = (const lean_object*)&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__28_value;
static lean_once_cell_t l_Lean_instFromJsonModuleArtifacts_fromJson___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleArtifacts_fromJson___closed__29;
static lean_once_cell_t l_Lean_instFromJsonModuleArtifacts_fromJson___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleArtifacts_fromJson___closed__30;
static lean_once_cell_t l_Lean_instFromJsonModuleArtifacts_fromJson___closed__31_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleArtifacts_fromJson___closed__31;
static const lean_ctor_object l_Lean_instFromJsonModuleArtifacts_fromJson___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instReprModuleArtifacts_repr___redArg___closed__20_value),LEAN_SCALAR_PTR_LITERAL(31, 145, 40, 88, 138, 45, 124, 142)}};
static const lean_object* l_Lean_instFromJsonModuleArtifacts_fromJson___closed__32 = (const lean_object*)&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__32_value;
static lean_once_cell_t l_Lean_instFromJsonModuleArtifacts_fromJson___closed__33_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleArtifacts_fromJson___closed__33;
static lean_once_cell_t l_Lean_instFromJsonModuleArtifacts_fromJson___closed__34_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleArtifacts_fromJson___closed__34;
static lean_once_cell_t l_Lean_instFromJsonModuleArtifacts_fromJson___closed__35_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleArtifacts_fromJson___closed__35;
static const lean_ctor_object l_Lean_instFromJsonModuleArtifacts_fromJson___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instReprModuleArtifacts_repr___redArg___closed__23_value),LEAN_SCALAR_PTR_LITERAL(38, 234, 246, 30, 222, 18, 116, 36)}};
static const lean_object* l_Lean_instFromJsonModuleArtifacts_fromJson___closed__36 = (const lean_object*)&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__36_value;
static lean_once_cell_t l_Lean_instFromJsonModuleArtifacts_fromJson___closed__37_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleArtifacts_fromJson___closed__37;
static lean_once_cell_t l_Lean_instFromJsonModuleArtifacts_fromJson___closed__38_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleArtifacts_fromJson___closed__38;
static lean_once_cell_t l_Lean_instFromJsonModuleArtifacts_fromJson___closed__39_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleArtifacts_fromJson___closed__39;
LEAN_EXPORT struct lean_results_1 l_Lean_instFromJsonModuleArtifacts_fromJson(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instFromJsonModuleArtifacts_fromJson___boxed(lean_object*);
static const lean_closure_object l_Lean_instFromJsonModuleArtifacts___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instFromJsonModuleArtifacts_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instFromJsonModuleArtifacts___closed__0 = (const lean_object*)&l_Lean_instFromJsonModuleArtifacts___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instFromJsonModuleArtifacts = (const lean_object*)&l_Lean_instFromJsonModuleArtifacts___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_ModuleArtifacts_oleanParts(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ModuleArtifacts_irParts(lean_object*);
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_instReprPlugin_repr_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_instReprPlugin_repr_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_instReprPlugin_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "path"};
static const lean_object* l_Lean_instReprPlugin_repr___redArg___closed__0 = (const lean_object*)&l_Lean_instReprPlugin_repr___redArg___closed__0_value;
static const lean_ctor_object l_Lean_instReprPlugin_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprPlugin_repr___redArg___closed__0_value)}};
static const lean_object* l_Lean_instReprPlugin_repr___redArg___closed__1 = (const lean_object*)&l_Lean_instReprPlugin_repr___redArg___closed__1_value;
static const lean_ctor_object l_Lean_instReprPlugin_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instReprPlugin_repr___redArg___closed__1_value)}};
static const lean_object* l_Lean_instReprPlugin_repr___redArg___closed__2 = (const lean_object*)&l_Lean_instReprPlugin_repr___redArg___closed__2_value;
static const lean_ctor_object l_Lean_instReprPlugin_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprPlugin_repr___redArg___closed__2_value),((lean_object*)&l_Lean_instReprImport_repr___redArg___closed__5_value)}};
static const lean_object* l_Lean_instReprPlugin_repr___redArg___closed__3 = (const lean_object*)&l_Lean_instReprPlugin_repr___redArg___closed__3_value;
static lean_once_cell_t l_Lean_instReprPlugin_repr___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instReprPlugin_repr___redArg___closed__4;
static const lean_string_object l_Lean_instReprPlugin_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "initFn\?"};
static const lean_object* l_Lean_instReprPlugin_repr___redArg___closed__5 = (const lean_object*)&l_Lean_instReprPlugin_repr___redArg___closed__5_value;
static const lean_ctor_object l_Lean_instReprPlugin_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprPlugin_repr___redArg___closed__5_value)}};
static const lean_object* l_Lean_instReprPlugin_repr___redArg___closed__6 = (const lean_object*)&l_Lean_instReprPlugin_repr___redArg___closed__6_value;
LEAN_EXPORT lean_object* l_Lean_instReprPlugin_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instReprPlugin_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instReprPlugin_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instReprPlugin___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instReprPlugin_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instReprPlugin___closed__0 = (const lean_object*)&l_Lean_instReprPlugin___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instReprPlugin = (const lean_object*)&l_Lean_instReprPlugin___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Json_opt___at___00Lean_instToJsonPlugin_toJson_spec__0(lean_object*, lean_object*);
static const lean_string_object l_Lean_instToJsonPlugin_toJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l_Lean_instToJsonPlugin_toJson___closed__0 = (const lean_object*)&l_Lean_instToJsonPlugin_toJson___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instToJsonPlugin_toJson(lean_object*);
static const lean_closure_object l_Lean_instToJsonPlugin___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instToJsonPlugin_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instToJsonPlugin___closed__0 = (const lean_object*)&l_Lean_instToJsonPlugin___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instToJsonPlugin = (const lean_object*)&l_Lean_instToJsonPlugin___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Plugin_ofFilePath(lean_object*);
static const lean_closure_object l_Lean_Plugin_instCoeFilePath___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Plugin_ofFilePath, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Plugin_instCoeFilePath___closed__0 = (const lean_object*)&l_Lean_Plugin_instCoeFilePath___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Plugin_instCoeFilePath = (const lean_object*)&l_Lean_Plugin_instCoeFilePath___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Plugin_fromJson_x3f_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Plugin_fromJson_x3f_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Plugin_fromJson_x3f_spec__1_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Plugin_fromJson_x3f_spec__1_spec__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Plugin_fromJson_x3f_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Plugin_fromJson_x3f_spec__1___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Plugin_fromJson_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "expected string or object"};
static const lean_object* l_Lean_Plugin_fromJson_x3f___closed__0 = (const lean_object*)&l_Lean_Plugin_fromJson_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Plugin_fromJson_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Plugin_fromJson_x3f___closed__0_value)}};
static const lean_object* l_Lean_Plugin_fromJson_x3f___closed__1 = (const lean_object*)&l_Lean_Plugin_fromJson_x3f___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Plugin_fromJson_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Plugin_fromJson_x3f___boxed(lean_object*);
static const lean_closure_object l_Lean_Plugin_instFromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Plugin_fromJson_x3f___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Plugin_instFromJson___closed__0 = (const lean_object*)&l_Lean_Plugin_instFromJson___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Plugin_instFromJson = (const lean_object*)&l_Lean_Plugin_instFromJson___closed__0_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2_spec__3_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2_spec__3(lean_object*, lean_object*);
static const lean_string_object l_Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l_Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2___redArg___closed__0 = (const lean_object*)&l_Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2___redArg___closed__0_value;
static const lean_string_object l_Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l_Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2___redArg___closed__1 = (const lean_object*)&l_Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2___redArg___closed__1_value;
static lean_once_cell_t l_Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2___redArg___closed__2;
static lean_once_cell_t l_Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2___redArg___closed__3;
static const lean_ctor_object l_Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2___redArg___closed__0_value)}};
static const lean_object* l_Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2___redArg___closed__4 = (const lean_object*)&l_Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2___redArg___closed__4_value;
static const lean_ctor_object l_Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2___redArg___closed__1_value)}};
static const lean_object* l_Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2___redArg___closed__5 = (const lean_object*)&l_Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2___redArg___closed__5_value;
LEAN_EXPORT lean_object* l_Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2___redArg(lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__3_spec__5_spec__8(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__3_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__3(lean_object*, lean_object*);
static const lean_string_object l_List_repr___at___00Lean_instReprModuleSetup_repr_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "[]"};
static const lean_object* l_List_repr___at___00Lean_instReprModuleSetup_repr_spec__2___redArg___closed__0 = (const lean_object*)&l_List_repr___at___00Lean_instReprModuleSetup_repr_spec__2___redArg___closed__0_value;
static const lean_ctor_object l_List_repr___at___00Lean_instReprModuleSetup_repr_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_repr___at___00Lean_instReprModuleSetup_repr_spec__2___redArg___closed__0_value)}};
static const lean_object* l_List_repr___at___00Lean_instReprModuleSetup_repr_spec__2___redArg___closed__1 = (const lean_object*)&l_List_repr___at___00Lean_instReprModuleSetup_repr_spec__2___redArg___closed__1_value;
static const lean_string_object l_List_repr___at___00Lean_instReprModuleSetup_repr_spec__2___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_List_repr___at___00Lean_instReprModuleSetup_repr_spec__2___redArg___closed__2 = (const lean_object*)&l_List_repr___at___00Lean_instReprModuleSetup_repr_spec__2___redArg___closed__2_value;
static lean_once_cell_t l_List_repr___at___00Lean_instReprModuleSetup_repr_spec__2___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_repr___at___00Lean_instReprModuleSetup_repr_spec__2___redArg___closed__3;
static lean_once_cell_t l_List_repr___at___00Lean_instReprModuleSetup_repr_spec__2___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_repr___at___00Lean_instReprModuleSetup_repr_spec__2___redArg___closed__4;
static const lean_ctor_object l_List_repr___at___00Lean_instReprModuleSetup_repr_spec__2___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_repr___at___00Lean_instReprModuleSetup_repr_spec__2___redArg___closed__2_value)}};
static const lean_object* l_List_repr___at___00Lean_instReprModuleSetup_repr_spec__2___redArg___closed__5 = (const lean_object*)&l_List_repr___at___00Lean_instReprModuleSetup_repr_spec__2___redArg___closed__5_value;
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_instReprModuleSetup_repr_spec__2___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_instReprModuleSetup_repr_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_instReprModuleSetup_repr_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_instReprModuleSetup_repr_spec__3_spec__5_spec__8_spec__11(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_instReprModuleSetup_repr_spec__3_spec__5_spec__8(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_instReprModuleSetup_repr_spec__3_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_instReprModuleSetup_repr_spec__3(lean_object*);
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_instReprModuleSetup_repr_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_instReprModuleSetup_repr_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_instReprModuleSetup_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "name"};
static const lean_object* l_Lean_instReprModuleSetup_repr___redArg___closed__0 = (const lean_object*)&l_Lean_instReprModuleSetup_repr___redArg___closed__0_value;
static const lean_ctor_object l_Lean_instReprModuleSetup_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprModuleSetup_repr___redArg___closed__0_value)}};
static const lean_object* l_Lean_instReprModuleSetup_repr___redArg___closed__1 = (const lean_object*)&l_Lean_instReprModuleSetup_repr___redArg___closed__1_value;
static const lean_ctor_object l_Lean_instReprModuleSetup_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instReprModuleSetup_repr___redArg___closed__1_value)}};
static const lean_object* l_Lean_instReprModuleSetup_repr___redArg___closed__2 = (const lean_object*)&l_Lean_instReprModuleSetup_repr___redArg___closed__2_value;
static const lean_ctor_object l_Lean_instReprModuleSetup_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprModuleSetup_repr___redArg___closed__2_value),((lean_object*)&l_Lean_instReprImport_repr___redArg___closed__5_value)}};
static const lean_object* l_Lean_instReprModuleSetup_repr___redArg___closed__3 = (const lean_object*)&l_Lean_instReprModuleSetup_repr___redArg___closed__3_value;
static const lean_string_object l_Lean_instReprModuleSetup_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "package\?"};
static const lean_object* l_Lean_instReprModuleSetup_repr___redArg___closed__4 = (const lean_object*)&l_Lean_instReprModuleSetup_repr___redArg___closed__4_value;
static const lean_ctor_object l_Lean_instReprModuleSetup_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprModuleSetup_repr___redArg___closed__4_value)}};
static const lean_object* l_Lean_instReprModuleSetup_repr___redArg___closed__5 = (const lean_object*)&l_Lean_instReprModuleSetup_repr___redArg___closed__5_value;
static const lean_string_object l_Lean_instReprModuleSetup_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "imports\?"};
static const lean_object* l_Lean_instReprModuleSetup_repr___redArg___closed__6 = (const lean_object*)&l_Lean_instReprModuleSetup_repr___redArg___closed__6_value;
static const lean_ctor_object l_Lean_instReprModuleSetup_repr___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprModuleSetup_repr___redArg___closed__6_value)}};
static const lean_object* l_Lean_instReprModuleSetup_repr___redArg___closed__7 = (const lean_object*)&l_Lean_instReprModuleSetup_repr___redArg___closed__7_value;
static const lean_string_object l_Lean_instReprModuleSetup_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "importArts"};
static const lean_object* l_Lean_instReprModuleSetup_repr___redArg___closed__8 = (const lean_object*)&l_Lean_instReprModuleSetup_repr___redArg___closed__8_value;
static const lean_ctor_object l_Lean_instReprModuleSetup_repr___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprModuleSetup_repr___redArg___closed__8_value)}};
static const lean_object* l_Lean_instReprModuleSetup_repr___redArg___closed__9 = (const lean_object*)&l_Lean_instReprModuleSetup_repr___redArg___closed__9_value;
static const lean_string_object l_Lean_instReprModuleSetup_repr___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Std.TreeMap.ofList "};
static const lean_object* l_Lean_instReprModuleSetup_repr___redArg___closed__10 = (const lean_object*)&l_Lean_instReprModuleSetup_repr___redArg___closed__10_value;
static const lean_ctor_object l_Lean_instReprModuleSetup_repr___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprModuleSetup_repr___redArg___closed__10_value)}};
static const lean_object* l_Lean_instReprModuleSetup_repr___redArg___closed__11 = (const lean_object*)&l_Lean_instReprModuleSetup_repr___redArg___closed__11_value;
static const lean_string_object l_Lean_instReprModuleSetup_repr___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "dynlibs"};
static const lean_object* l_Lean_instReprModuleSetup_repr___redArg___closed__12 = (const lean_object*)&l_Lean_instReprModuleSetup_repr___redArg___closed__12_value;
static const lean_ctor_object l_Lean_instReprModuleSetup_repr___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprModuleSetup_repr___redArg___closed__12_value)}};
static const lean_object* l_Lean_instReprModuleSetup_repr___redArg___closed__13 = (const lean_object*)&l_Lean_instReprModuleSetup_repr___redArg___closed__13_value;
static const lean_string_object l_Lean_instReprModuleSetup_repr___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "plugins"};
static const lean_object* l_Lean_instReprModuleSetup_repr___redArg___closed__14 = (const lean_object*)&l_Lean_instReprModuleSetup_repr___redArg___closed__14_value;
static const lean_ctor_object l_Lean_instReprModuleSetup_repr___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprModuleSetup_repr___redArg___closed__14_value)}};
static const lean_object* l_Lean_instReprModuleSetup_repr___redArg___closed__15 = (const lean_object*)&l_Lean_instReprModuleSetup_repr___redArg___closed__15_value;
static const lean_string_object l_Lean_instReprModuleSetup_repr___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "options"};
static const lean_object* l_Lean_instReprModuleSetup_repr___redArg___closed__16 = (const lean_object*)&l_Lean_instReprModuleSetup_repr___redArg___closed__16_value;
static const lean_ctor_object l_Lean_instReprModuleSetup_repr___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprModuleSetup_repr___redArg___closed__16_value)}};
static const lean_object* l_Lean_instReprModuleSetup_repr___redArg___closed__17 = (const lean_object*)&l_Lean_instReprModuleSetup_repr___redArg___closed__17_value;
LEAN_EXPORT lean_object* l_Lean_instReprModuleSetup_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instReprModuleSetup_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instReprModuleSetup_repr___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_instReprModuleSetup_repr_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_instReprModuleSetup_repr_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instReprModuleSetup___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instReprModuleSetup_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instReprModuleSetup___closed__0 = (const lean_object*)&l_Lean_instReprModuleSetup___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instReprModuleSetup = (const lean_object*)&l_Lean_instReprModuleSetup___closed__0_value;
static const lean_ctor_object l_Lean_instInhabitedModuleSetup_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*7 + 8, .m_other = 7, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l_Lean_ImportArtifacts_oleanParts___closed__0_value),((lean_object*)&l_Lean_ImportArtifacts_oleanParts___closed__0_value),((lean_object*)(((size_t)(1) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_instInhabitedModuleSetup_default___closed__0 = (const lean_object*)&l_Lean_instInhabitedModuleSetup_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedModuleSetup_default = (const lean_object*)&l_Lean_instInhabitedModuleSetup_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedModuleSetup = (const lean_object*)&l_Lean_instInhabitedModuleSetup_default___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__2_spec__5(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__2(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__1_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2_spec__4___redArg(lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.Data.DTreeMap.Internal.Balancing"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__0_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.DTreeMap.Internal.Impl.balanceL!"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__1_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "balanceL! input was not balanced"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__2_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__3;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__4;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.DTreeMap.Internal.Impl.balanceR!"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__5 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__5_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "balanceR! input was not balanced"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__6 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__6_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__7;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__8;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__3_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_opt___at___00Lean_instToJsonModuleSetup_toJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__4_spec__9_spec__13(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__4(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__3_spec__7(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__3_spec__7___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__3(lean_object*);
static const lean_string_object l_Lean_instToJsonModuleSetup_toJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "package"};
static const lean_object* l_Lean_instToJsonModuleSetup_toJson___closed__0 = (const lean_object*)&l_Lean_instToJsonModuleSetup_toJson___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instToJsonModuleSetup_toJson(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__4_spec__9(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instToJsonModuleSetup___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instToJsonModuleSetup_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instToJsonModuleSetup___closed__0 = (const lean_object*)&l_Lean_instToJsonModuleSetup___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instToJsonModuleSetup = (const lean_object*)&l_Lean_instToJsonModuleSetup___closed__0_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8_spec__13___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "invalid LeanOptionValue type"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8_spec__13___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8_spec__13___closed__0_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8_spec__13___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8_spec__13___closed__0_value)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8_spec__13___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8_spec__13___closed__1_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8_spec__13___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "[anonymous]"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8_spec__13___closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8_spec__13___closed__2_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8_spec__13___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8_spec__13___closed__3;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8_spec__13___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "expected a `Name`, got '"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8_spec__13___closed__4 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8_spec__13___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8_spec__13(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8_spec__13___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "expected a `NameMap`, got '"};
static const lean_object* l_Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8___closed__0 = (const lean_object*)&l_Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8(lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__3_spec__6_spec__10(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__3_spec__6_spec__10___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__3_spec__6(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__3_spec__6___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__3___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__0_spec__0___closed__0 = (const lean_object*)&l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__0_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__0_spec__0___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__2_spec__4_spec__7(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__2_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__2_spec__4(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__2_spec__4___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__1_spec__2_spec__3_spec__7(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__1_spec__2_spec__3_spec__7___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__1_spec__2_spec__3(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__1_spec__2_spec__3___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__1_spec__2_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__1_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__1_spec__2___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__2___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_instFromJsonModuleSetup_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "ModuleSetup"};
static const lean_object* l_Lean_instFromJsonModuleSetup_fromJson___closed__0 = (const lean_object*)&l_Lean_instFromJsonModuleSetup_fromJson___closed__0_value;
static const lean_ctor_object l_Lean_instFromJsonModuleSetup_fromJson___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instFromJsonImport_fromJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_instFromJsonModuleSetup_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_instFromJsonModuleSetup_fromJson___closed__1_value_aux_0),((lean_object*)&l_Lean_instFromJsonModuleSetup_fromJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(243, 64, 202, 162, 98, 178, 7, 223)}};
static const lean_object* l_Lean_instFromJsonModuleSetup_fromJson___closed__1 = (const lean_object*)&l_Lean_instFromJsonModuleSetup_fromJson___closed__1_value;
static lean_once_cell_t l_Lean_instFromJsonModuleSetup_fromJson___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleSetup_fromJson___closed__2;
static lean_once_cell_t l_Lean_instFromJsonModuleSetup_fromJson___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleSetup_fromJson___closed__3;
static const lean_ctor_object l_Lean_instFromJsonModuleSetup_fromJson___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instReprModuleSetup_repr___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(84, 246, 234, 130, 97, 205, 144, 82)}};
static const lean_object* l_Lean_instFromJsonModuleSetup_fromJson___closed__4 = (const lean_object*)&l_Lean_instFromJsonModuleSetup_fromJson___closed__4_value;
static lean_once_cell_t l_Lean_instFromJsonModuleSetup_fromJson___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleSetup_fromJson___closed__5;
static lean_once_cell_t l_Lean_instFromJsonModuleSetup_fromJson___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleSetup_fromJson___closed__6;
static lean_once_cell_t l_Lean_instFromJsonModuleSetup_fromJson___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleSetup_fromJson___closed__7;
static const lean_ctor_object l_Lean_instFromJsonModuleSetup_fromJson___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instReprModuleSetup_repr___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(239, 57, 171, 107, 197, 3, 150, 70)}};
static const lean_object* l_Lean_instFromJsonModuleSetup_fromJson___closed__8 = (const lean_object*)&l_Lean_instFromJsonModuleSetup_fromJson___closed__8_value;
static lean_once_cell_t l_Lean_instFromJsonModuleSetup_fromJson___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleSetup_fromJson___closed__9;
static lean_once_cell_t l_Lean_instFromJsonModuleSetup_fromJson___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleSetup_fromJson___closed__10;
static lean_once_cell_t l_Lean_instFromJsonModuleSetup_fromJson___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleSetup_fromJson___closed__11;
static lean_once_cell_t l_Lean_instFromJsonModuleSetup_fromJson___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleSetup_fromJson___closed__12;
static lean_once_cell_t l_Lean_instFromJsonModuleSetup_fromJson___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleSetup_fromJson___closed__13;
static const lean_ctor_object l_Lean_instFromJsonModuleSetup_fromJson___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instReprModuleSetup_repr___redArg___closed__6_value),LEAN_SCALAR_PTR_LITERAL(153, 81, 37, 165, 199, 31, 78, 23)}};
static const lean_object* l_Lean_instFromJsonModuleSetup_fromJson___closed__14 = (const lean_object*)&l_Lean_instFromJsonModuleSetup_fromJson___closed__14_value;
static lean_once_cell_t l_Lean_instFromJsonModuleSetup_fromJson___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleSetup_fromJson___closed__15;
static lean_once_cell_t l_Lean_instFromJsonModuleSetup_fromJson___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleSetup_fromJson___closed__16;
static lean_once_cell_t l_Lean_instFromJsonModuleSetup_fromJson___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleSetup_fromJson___closed__17;
static const lean_ctor_object l_Lean_instFromJsonModuleSetup_fromJson___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instReprModuleSetup_repr___redArg___closed__8_value),LEAN_SCALAR_PTR_LITERAL(18, 147, 162, 154, 39, 2, 76, 131)}};
static const lean_object* l_Lean_instFromJsonModuleSetup_fromJson___closed__18 = (const lean_object*)&l_Lean_instFromJsonModuleSetup_fromJson___closed__18_value;
static lean_once_cell_t l_Lean_instFromJsonModuleSetup_fromJson___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleSetup_fromJson___closed__19;
static lean_once_cell_t l_Lean_instFromJsonModuleSetup_fromJson___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleSetup_fromJson___closed__20;
static lean_once_cell_t l_Lean_instFromJsonModuleSetup_fromJson___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleSetup_fromJson___closed__21;
static const lean_ctor_object l_Lean_instFromJsonModuleSetup_fromJson___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instReprModuleSetup_repr___redArg___closed__12_value),LEAN_SCALAR_PTR_LITERAL(213, 126, 44, 113, 100, 173, 176, 199)}};
static const lean_object* l_Lean_instFromJsonModuleSetup_fromJson___closed__22 = (const lean_object*)&l_Lean_instFromJsonModuleSetup_fromJson___closed__22_value;
static lean_once_cell_t l_Lean_instFromJsonModuleSetup_fromJson___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleSetup_fromJson___closed__23;
static lean_once_cell_t l_Lean_instFromJsonModuleSetup_fromJson___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleSetup_fromJson___closed__24;
static lean_once_cell_t l_Lean_instFromJsonModuleSetup_fromJson___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleSetup_fromJson___closed__25;
static const lean_ctor_object l_Lean_instFromJsonModuleSetup_fromJson___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instReprModuleSetup_repr___redArg___closed__14_value),LEAN_SCALAR_PTR_LITERAL(43, 100, 103, 72, 156, 88, 10, 236)}};
static const lean_object* l_Lean_instFromJsonModuleSetup_fromJson___closed__26 = (const lean_object*)&l_Lean_instFromJsonModuleSetup_fromJson___closed__26_value;
static lean_once_cell_t l_Lean_instFromJsonModuleSetup_fromJson___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleSetup_fromJson___closed__27;
static lean_once_cell_t l_Lean_instFromJsonModuleSetup_fromJson___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleSetup_fromJson___closed__28;
static lean_once_cell_t l_Lean_instFromJsonModuleSetup_fromJson___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleSetup_fromJson___closed__29;
static const lean_ctor_object l_Lean_instFromJsonModuleSetup_fromJson___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instReprModuleSetup_repr___redArg___closed__16_value),LEAN_SCALAR_PTR_LITERAL(15, 45, 121, 141, 112, 165, 100, 9)}};
static const lean_object* l_Lean_instFromJsonModuleSetup_fromJson___closed__30 = (const lean_object*)&l_Lean_instFromJsonModuleSetup_fromJson___closed__30_value;
static lean_once_cell_t l_Lean_instFromJsonModuleSetup_fromJson___closed__31_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleSetup_fromJson___closed__31;
static lean_once_cell_t l_Lean_instFromJsonModuleSetup_fromJson___closed__32_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleSetup_fromJson___closed__32;
static lean_once_cell_t l_Lean_instFromJsonModuleSetup_fromJson___closed__33_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonModuleSetup_fromJson___closed__33;
LEAN_EXPORT struct lean_results_1 l_Lean_instFromJsonModuleSetup_fromJson(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instFromJsonModuleSetup_fromJson___boxed(lean_object*);
static const lean_closure_object l_Lean_instFromJsonModuleSetup___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instFromJsonModuleSetup_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instFromJsonModuleSetup___closed__0 = (const lean_object*)&l_Lean_instFromJsonModuleSetup___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instFromJsonModuleSetup = (const lean_object*)&l_Lean_instFromJsonModuleSetup___closed__0_value;
static const lean_string_object l_Lean_ModuleSetup_load___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "failed to load header from "};
static const lean_object* l_Lean_ModuleSetup_load___closed__0 = (const lean_object*)&l_Lean_ModuleSetup_load___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_ModuleSetup_load(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ModuleSetup_load___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_instReprImport_repr_spec__0(lean_object* v_a_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_nat_to_int(v_a_1_);
return v___x_2_;
}
}
static lean_object* _init_l_Lean_instReprImport_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_16_; lean_object* v___x_17_; 
v___x_16_ = lean_unsigned_to_nat(10u);
v___x_17_ = lean_nat_to_int(v___x_16_);
return v___x_17_;
}
}
static lean_object* _init_l_Lean_instReprImport_repr___redArg___closed__12(void){
_start:
{
lean_object* v___x_24_; lean_object* v___x_25_; 
v___x_24_ = lean_unsigned_to_nat(13u);
v___x_25_ = lean_nat_to_int(v___x_24_);
return v___x_25_;
}
}
static lean_object* _init_l_Lean_instReprImport_repr___redArg___closed__15(void){
_start:
{
lean_object* v___x_29_; lean_object* v___x_30_; 
v___x_29_ = lean_unsigned_to_nat(14u);
v___x_30_ = lean_nat_to_int(v___x_29_);
return v___x_30_;
}
}
static lean_object* _init_l_Lean_instReprImport_repr___redArg___closed__19(void){
_start:
{
lean_object* v___x_35_; lean_object* v___x_36_; 
v___x_35_ = ((lean_object*)(l_Lean_instReprImport_repr___redArg___closed__0));
v___x_36_ = lean_string_length(v___x_35_);
return v___x_36_;
}
}
static lean_object* _init_l_Lean_instReprImport_repr___redArg___closed__20(void){
_start:
{
lean_object* v___x_37_; lean_object* v___x_38_; 
v___x_37_ = lean_obj_once(&l_Lean_instReprImport_repr___redArg___closed__19, &l_Lean_instReprImport_repr___redArg___closed__19_once, _init_l_Lean_instReprImport_repr___redArg___closed__19);
v___x_38_ = lean_nat_to_int(v___x_37_);
return v___x_38_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprImport_repr___redArg(lean_object* v_x_43_){
_start:
{
lean_object* v_module_44_; uint8_t v_importAll_45_; uint8_t v_isExported_46_; uint8_t v_isMeta_47_; lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; uint8_t v___x_54_; lean_object* v___x_55_; lean_object* v___x_56_; lean_object* v___x_57_; lean_object* v___x_58_; lean_object* v___x_59_; lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; 
v_module_44_ = lean_ctor_get(v_x_43_, 0);
lean_inc(v_module_44_);
v_importAll_45_ = lean_ctor_get_uint8(v_x_43_, sizeof(void*)*1);
v_isExported_46_ = lean_ctor_get_uint8(v_x_43_, sizeof(void*)*1 + 1);
v_isMeta_47_ = lean_ctor_get_uint8(v_x_43_, sizeof(void*)*1 + 2);
lean_dec_ref(v_x_43_);
v___x_48_ = ((lean_object*)(l_Lean_instReprImport_repr___redArg___closed__5));
v___x_49_ = ((lean_object*)(l_Lean_instReprImport_repr___redArg___closed__6));
v___x_50_ = lean_obj_once(&l_Lean_instReprImport_repr___redArg___closed__7, &l_Lean_instReprImport_repr___redArg___closed__7_once, _init_l_Lean_instReprImport_repr___redArg___closed__7);
v___x_51_ = lean_unsigned_to_nat(0u);
v___x_52_ = l_Lean_Name_reprPrec(v_module_44_, v___x_51_);
v___x_53_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_53_, 0, v___x_50_);
lean_ctor_set(v___x_53_, 1, v___x_52_);
v___x_54_ = 0;
v___x_55_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_55_, 0, v___x_53_);
lean_ctor_set_uint8(v___x_55_, sizeof(void*)*1, v___x_54_);
v___x_56_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_56_, 0, v___x_49_);
lean_ctor_set(v___x_56_, 1, v___x_55_);
v___x_57_ = ((lean_object*)(l_Lean_instReprImport_repr___redArg___closed__9));
v___x_58_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_58_, 0, v___x_56_);
lean_ctor_set(v___x_58_, 1, v___x_57_);
v___x_59_ = lean_box(1);
v___x_60_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_60_, 0, v___x_58_);
lean_ctor_set(v___x_60_, 1, v___x_59_);
v___x_61_ = ((lean_object*)(l_Lean_instReprImport_repr___redArg___closed__11));
v___x_62_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_62_, 0, v___x_60_);
lean_ctor_set(v___x_62_, 1, v___x_61_);
v___x_63_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_63_, 0, v___x_62_);
lean_ctor_set(v___x_63_, 1, v___x_48_);
v___x_64_ = lean_obj_once(&l_Lean_instReprImport_repr___redArg___closed__12, &l_Lean_instReprImport_repr___redArg___closed__12_once, _init_l_Lean_instReprImport_repr___redArg___closed__12);
v___x_65_ = l_Bool_repr___redArg(v_importAll_45_);
v___x_66_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_66_, 0, v___x_64_);
lean_ctor_set(v___x_66_, 1, v___x_65_);
v___x_67_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_67_, 0, v___x_66_);
lean_ctor_set_uint8(v___x_67_, sizeof(void*)*1, v___x_54_);
v___x_68_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_68_, 0, v___x_63_);
lean_ctor_set(v___x_68_, 1, v___x_67_);
v___x_69_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_69_, 0, v___x_68_);
lean_ctor_set(v___x_69_, 1, v___x_57_);
v___x_70_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_70_, 0, v___x_69_);
lean_ctor_set(v___x_70_, 1, v___x_59_);
v___x_71_ = ((lean_object*)(l_Lean_instReprImport_repr___redArg___closed__14));
v___x_72_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_72_, 0, v___x_70_);
lean_ctor_set(v___x_72_, 1, v___x_71_);
v___x_73_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_73_, 0, v___x_72_);
lean_ctor_set(v___x_73_, 1, v___x_48_);
v___x_74_ = lean_obj_once(&l_Lean_instReprImport_repr___redArg___closed__15, &l_Lean_instReprImport_repr___redArg___closed__15_once, _init_l_Lean_instReprImport_repr___redArg___closed__15);
v___x_75_ = l_Bool_repr___redArg(v_isExported_46_);
v___x_76_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_76_, 0, v___x_74_);
lean_ctor_set(v___x_76_, 1, v___x_75_);
v___x_77_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_77_, 0, v___x_76_);
lean_ctor_set_uint8(v___x_77_, sizeof(void*)*1, v___x_54_);
v___x_78_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_78_, 0, v___x_73_);
lean_ctor_set(v___x_78_, 1, v___x_77_);
v___x_79_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_79_, 0, v___x_78_);
lean_ctor_set(v___x_79_, 1, v___x_57_);
v___x_80_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_80_, 0, v___x_79_);
lean_ctor_set(v___x_80_, 1, v___x_59_);
v___x_81_ = ((lean_object*)(l_Lean_instReprImport_repr___redArg___closed__17));
v___x_82_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_82_, 0, v___x_80_);
lean_ctor_set(v___x_82_, 1, v___x_81_);
v___x_83_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_83_, 0, v___x_82_);
lean_ctor_set(v___x_83_, 1, v___x_48_);
v___x_84_ = l_Bool_repr___redArg(v_isMeta_47_);
v___x_85_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_85_, 0, v___x_50_);
lean_ctor_set(v___x_85_, 1, v___x_84_);
v___x_86_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_86_, 0, v___x_85_);
lean_ctor_set_uint8(v___x_86_, sizeof(void*)*1, v___x_54_);
v___x_87_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_87_, 0, v___x_83_);
lean_ctor_set(v___x_87_, 1, v___x_86_);
v___x_88_ = lean_obj_once(&l_Lean_instReprImport_repr___redArg___closed__20, &l_Lean_instReprImport_repr___redArg___closed__20_once, _init_l_Lean_instReprImport_repr___redArg___closed__20);
v___x_89_ = ((lean_object*)(l_Lean_instReprImport_repr___redArg___closed__21));
v___x_90_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_90_, 0, v___x_89_);
lean_ctor_set(v___x_90_, 1, v___x_87_);
v___x_91_ = ((lean_object*)(l_Lean_instReprImport_repr___redArg___closed__22));
v___x_92_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_92_, 0, v___x_90_);
lean_ctor_set(v___x_92_, 1, v___x_91_);
v___x_93_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_93_, 0, v___x_88_);
lean_ctor_set(v___x_93_, 1, v___x_92_);
v___x_94_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_94_, 0, v___x_93_);
lean_ctor_set_uint8(v___x_94_, sizeof(void*)*1, v___x_54_);
return v___x_94_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprImport_repr(lean_object* v_x_95_, lean_object* v_prec_96_){
_start:
{
lean_object* v___x_97_; 
v___x_97_ = l_Lean_instReprImport_repr___redArg(v_x_95_);
return v___x_97_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprImport_repr___boxed(lean_object* v_x_98_, lean_object* v_prec_99_){
_start:
{
lean_object* v_res_100_; 
v_res_100_ = l_Lean_instReprImport_repr(v_x_98_, v_prec_99_);
lean_dec(v_prec_99_);
return v_res_100_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_instToJsonImport_toJson_spec__0(lean_object* v_a_109_, lean_object* v_a_110_){
_start:
{
if (!lean_is_scalar(v_a_109_))
{
lean_object* v_head_112_; lean_object* v_tail_113_; lean_object* v___x_114_; 
v_head_112_ = lean_ctor_get(v_a_109_, 0);
lean_inc(v_head_112_);
v_tail_113_ = lean_ctor_get(v_a_109_, 1);
lean_inc(v_tail_113_);
lean_dec_ref_known(v_a_109_, 2);
v___x_114_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_110_, v_head_112_);
v_a_109_ = v_tail_113_;
v_a_110_ = v___x_114_;
goto _start;
}
else
{
lean_object* v___x_111_; 
v___x_111_ = lean_array_to_list(v_a_110_);
return v___x_111_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonImport_toJson(lean_object* v_x_118_){
_start:
{
lean_object* v_module_119_; uint8_t v_importAll_120_; uint8_t v_isExported_121_; uint8_t v_isMeta_122_; lean_object* v___x_123_; uint8_t v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; lean_object* v___x_131_; lean_object* v___x_132_; lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; 
v_module_119_ = lean_ctor_get(v_x_118_, 0);
lean_inc(v_module_119_);
v_importAll_120_ = lean_ctor_get_uint8(v_x_118_, sizeof(void*)*1);
v_isExported_121_ = lean_ctor_get_uint8(v_x_118_, sizeof(void*)*1 + 1);
v_isMeta_122_ = lean_ctor_get_uint8(v_x_118_, sizeof(void*)*1 + 2);
lean_dec_ref(v_x_118_);
v___x_123_ = ((lean_object*)(l_Lean_instReprImport_repr___redArg___closed__1));
v___x_124_ = 1;
v___x_125_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_module_119_, v___x_124_);
v___x_126_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_126_, 0, v___x_125_);
v___x_127_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_127_, 0, v___x_123_);
lean_ctor_set(v___x_127_, 1, v___x_126_);
v___x_128_ = lean_box(0);
v___x_129_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_129_, 0, v___x_127_);
lean_ctor_set(v___x_129_, 1, v___x_128_);
v___x_130_ = ((lean_object*)(l_Lean_instReprImport_repr___redArg___closed__10));
v___x_131_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_131_, 0, v_importAll_120_);
v___x_132_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_132_, 0, v___x_130_);
lean_ctor_set(v___x_132_, 1, v___x_131_);
v___x_133_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_133_, 0, v___x_132_);
lean_ctor_set(v___x_133_, 1, v___x_128_);
v___x_134_ = ((lean_object*)(l_Lean_instReprImport_repr___redArg___closed__13));
v___x_135_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_135_, 0, v_isExported_121_);
v___x_136_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_136_, 0, v___x_134_);
lean_ctor_set(v___x_136_, 1, v___x_135_);
v___x_137_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_137_, 0, v___x_136_);
lean_ctor_set(v___x_137_, 1, v___x_128_);
v___x_138_ = ((lean_object*)(l_Lean_instReprImport_repr___redArg___closed__16));
v___x_139_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_139_, 0, v_isMeta_122_);
v___x_140_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_140_, 0, v___x_138_);
lean_ctor_set(v___x_140_, 1, v___x_139_);
v___x_141_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_141_, 0, v___x_140_);
lean_ctor_set(v___x_141_, 1, v___x_128_);
v___x_142_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_142_, 0, v___x_141_);
lean_ctor_set(v___x_142_, 1, v___x_128_);
v___x_143_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_143_, 0, v___x_137_);
lean_ctor_set(v___x_143_, 1, v___x_142_);
v___x_144_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_144_, 0, v___x_133_);
lean_ctor_set(v___x_144_, 1, v___x_143_);
v___x_145_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_145_, 0, v___x_129_);
lean_ctor_set(v___x_145_, 1, v___x_144_);
v___x_146_ = ((lean_object*)(l_Lean_instToJsonImport_toJson___closed__0));
v___x_147_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_instToJsonImport_toJson_spec__0(v___x_145_, v___x_146_);
v___x_148_ = l_Lean_Json_mkObj(v___x_147_);
lean_dec(v___x_147_);
return v___x_148_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonImport_fromJson_spec__0(lean_object* v_j_151_, lean_object* v_k_152_){
_start:
{
lean_object* v___x_153_; 
v___x_153_ = l_Lean_Json_getObjValD(v_j_151_, v_k_152_);
return l_Lean_Name_fromJson_x3f(v___x_153_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonImport_fromJson_spec__0___boxed(lean_object* v_j_156_, lean_object* v_k_157_){
_start:
{
lean_object* v_res_158_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonImport_fromJson_spec__0(v_j_156_, v_k_157_);
v_res_158_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_158_, 0, _res.v0);
}
lean_dec_ref(v_k_157_);
lean_dec(v_j_156_);
return v_res_158_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonImport_fromJson_spec__1(lean_object* v_j_159_, lean_object* v_k_160_){
_start:
{
lean_object* v___x_161_; lean_object* v___y_162_; uint8_t v___y_163_; 
v___x_161_ = l_Lean_Json_getObjValD(v_j_159_, v_k_160_);
{
struct lean_results_1 _res = l_Lean_Json_getBool_x3f(v___x_161_);
v___y_162_ = _res.v0;
v___y_163_ = _res.v1;
}
lean_dec(v___x_161_);
struct lean_results_1 _res = {v___y_162_, v___y_163_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonImport_fromJson_spec__1___boxed(lean_object* v_j_164_, lean_object* v_k_165_){
_start:
{
lean_object* v_res_166_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonImport_fromJson_spec__1(v_j_164_, v_k_165_);
v_res_166_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_166_, 0, _res.v0);
}
lean_dec_ref(v_k_165_);
lean_dec(v_j_164_);
return v_res_166_;
}
}
static lean_object* _init_l_Lean_instFromJsonImport_fromJson___closed__3(void){
_start:
{
uint8_t v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; 
v___x_172_ = 1;
v___x_173_ = ((lean_object*)(l_Lean_instFromJsonImport_fromJson___closed__2));
v___x_174_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_173_, v___x_172_);
return v___x_174_;
}
}
static lean_object* _init_l_Lean_instFromJsonImport_fromJson___closed__5(void){
_start:
{
lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; 
v___x_176_ = ((lean_object*)(l_Lean_instFromJsonImport_fromJson___closed__4));
v___x_177_ = lean_obj_once(&l_Lean_instFromJsonImport_fromJson___closed__3, &l_Lean_instFromJsonImport_fromJson___closed__3_once, _init_l_Lean_instFromJsonImport_fromJson___closed__3);
v___x_178_ = lean_string_append(v___x_177_, v___x_176_);
return v___x_178_;
}
}
static lean_object* _init_l_Lean_instFromJsonImport_fromJson___closed__7(void){
_start:
{
uint8_t v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; 
v___x_181_ = 1;
v___x_182_ = ((lean_object*)(l_Lean_instFromJsonImport_fromJson___closed__6));
v___x_183_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_182_, v___x_181_);
return v___x_183_;
}
}
static lean_object* _init_l_Lean_instFromJsonImport_fromJson___closed__8(void){
_start:
{
lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; 
v___x_184_ = lean_obj_once(&l_Lean_instFromJsonImport_fromJson___closed__7, &l_Lean_instFromJsonImport_fromJson___closed__7_once, _init_l_Lean_instFromJsonImport_fromJson___closed__7);
v___x_185_ = lean_obj_once(&l_Lean_instFromJsonImport_fromJson___closed__5, &l_Lean_instFromJsonImport_fromJson___closed__5_once, _init_l_Lean_instFromJsonImport_fromJson___closed__5);
v___x_186_ = lean_string_append(v___x_185_, v___x_184_);
return v___x_186_;
}
}
static lean_object* _init_l_Lean_instFromJsonImport_fromJson___closed__10(void){
_start:
{
lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; 
v___x_188_ = ((lean_object*)(l_Lean_instFromJsonImport_fromJson___closed__9));
v___x_189_ = lean_obj_once(&l_Lean_instFromJsonImport_fromJson___closed__8, &l_Lean_instFromJsonImport_fromJson___closed__8_once, _init_l_Lean_instFromJsonImport_fromJson___closed__8);
v___x_190_ = lean_string_append(v___x_189_, v___x_188_);
return v___x_190_;
}
}
static lean_object* _init_l_Lean_instFromJsonImport_fromJson___closed__12(void){
_start:
{
uint8_t v___x_193_; lean_object* v___x_194_; lean_object* v___x_195_; 
v___x_193_ = 1;
v___x_194_ = ((lean_object*)(l_Lean_instFromJsonImport_fromJson___closed__11));
v___x_195_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_194_, v___x_193_);
return v___x_195_;
}
}
static lean_object* _init_l_Lean_instFromJsonImport_fromJson___closed__13(void){
_start:
{
lean_object* v___x_196_; lean_object* v___x_197_; lean_object* v___x_198_; 
v___x_196_ = lean_obj_once(&l_Lean_instFromJsonImport_fromJson___closed__12, &l_Lean_instFromJsonImport_fromJson___closed__12_once, _init_l_Lean_instFromJsonImport_fromJson___closed__12);
v___x_197_ = lean_obj_once(&l_Lean_instFromJsonImport_fromJson___closed__5, &l_Lean_instFromJsonImport_fromJson___closed__5_once, _init_l_Lean_instFromJsonImport_fromJson___closed__5);
v___x_198_ = lean_string_append(v___x_197_, v___x_196_);
return v___x_198_;
}
}
static lean_object* _init_l_Lean_instFromJsonImport_fromJson___closed__14(void){
_start:
{
lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; 
v___x_199_ = ((lean_object*)(l_Lean_instFromJsonImport_fromJson___closed__9));
v___x_200_ = lean_obj_once(&l_Lean_instFromJsonImport_fromJson___closed__13, &l_Lean_instFromJsonImport_fromJson___closed__13_once, _init_l_Lean_instFromJsonImport_fromJson___closed__13);
v___x_201_ = lean_string_append(v___x_200_, v___x_199_);
return v___x_201_;
}
}
static lean_object* _init_l_Lean_instFromJsonImport_fromJson___closed__16(void){
_start:
{
uint8_t v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; 
v___x_204_ = 1;
v___x_205_ = ((lean_object*)(l_Lean_instFromJsonImport_fromJson___closed__15));
v___x_206_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_205_, v___x_204_);
return v___x_206_;
}
}
static lean_object* _init_l_Lean_instFromJsonImport_fromJson___closed__17(void){
_start:
{
lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; 
v___x_207_ = lean_obj_once(&l_Lean_instFromJsonImport_fromJson___closed__16, &l_Lean_instFromJsonImport_fromJson___closed__16_once, _init_l_Lean_instFromJsonImport_fromJson___closed__16);
v___x_208_ = lean_obj_once(&l_Lean_instFromJsonImport_fromJson___closed__5, &l_Lean_instFromJsonImport_fromJson___closed__5_once, _init_l_Lean_instFromJsonImport_fromJson___closed__5);
v___x_209_ = lean_string_append(v___x_208_, v___x_207_);
return v___x_209_;
}
}
static lean_object* _init_l_Lean_instFromJsonImport_fromJson___closed__18(void){
_start:
{
lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; 
v___x_210_ = ((lean_object*)(l_Lean_instFromJsonImport_fromJson___closed__9));
v___x_211_ = lean_obj_once(&l_Lean_instFromJsonImport_fromJson___closed__17, &l_Lean_instFromJsonImport_fromJson___closed__17_once, _init_l_Lean_instFromJsonImport_fromJson___closed__17);
v___x_212_ = lean_string_append(v___x_211_, v___x_210_);
return v___x_212_;
}
}
static lean_object* _init_l_Lean_instFromJsonImport_fromJson___closed__20(void){
_start:
{
uint8_t v___x_215_; lean_object* v___x_216_; lean_object* v___x_217_; 
v___x_215_ = 1;
v___x_216_ = ((lean_object*)(l_Lean_instFromJsonImport_fromJson___closed__19));
v___x_217_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_216_, v___x_215_);
return v___x_217_;
}
}
static lean_object* _init_l_Lean_instFromJsonImport_fromJson___closed__21(void){
_start:
{
lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; 
v___x_218_ = lean_obj_once(&l_Lean_instFromJsonImport_fromJson___closed__20, &l_Lean_instFromJsonImport_fromJson___closed__20_once, _init_l_Lean_instFromJsonImport_fromJson___closed__20);
v___x_219_ = lean_obj_once(&l_Lean_instFromJsonImport_fromJson___closed__5, &l_Lean_instFromJsonImport_fromJson___closed__5_once, _init_l_Lean_instFromJsonImport_fromJson___closed__5);
v___x_220_ = lean_string_append(v___x_219_, v___x_218_);
return v___x_220_;
}
}
static lean_object* _init_l_Lean_instFromJsonImport_fromJson___closed__22(void){
_start:
{
lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; 
v___x_221_ = ((lean_object*)(l_Lean_instFromJsonImport_fromJson___closed__9));
v___x_222_ = lean_obj_once(&l_Lean_instFromJsonImport_fromJson___closed__21, &l_Lean_instFromJsonImport_fromJson___closed__21_once, _init_l_Lean_instFromJsonImport_fromJson___closed__21);
v___x_223_ = lean_string_append(v___x_222_, v___x_221_);
return v___x_223_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instFromJsonImport_fromJson(lean_object* v_json_224_){
_start:
{
lean_object* v___x_225_; lean_object* v___y_226_; uint8_t v___y_227_; 
v___x_225_ = ((lean_object*)(l_Lean_instReprImport_repr___redArg___closed__1));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonImport_fromJson_spec__0(v_json_224_, v___x_225_);
v___y_226_ = _res.v0;
v___y_227_ = _res.v1;
}
if (v___y_227_ == 0)
{
lean_object* v___x_228_; lean_object* v___x_229_; uint8_t v_tag_230_; 
v___x_228_ = lean_obj_once(&l_Lean_instFromJsonImport_fromJson___closed__10, &l_Lean_instFromJsonImport_fromJson___closed__10_once, _init_l_Lean_instFromJsonImport_fromJson___closed__10);
v___x_229_ = lean_string_append(v___x_228_, v___y_226_);
lean_dec(v___y_226_);
v_tag_230_ = 0;
struct lean_results_1 _res = {v___x_229_, v_tag_230_};
return _res;
}
else
{
lean_object* v___x_231_; lean_object* v___y_232_; uint8_t v___y_233_; 
v___x_231_ = ((lean_object*)(l_Lean_instReprImport_repr___redArg___closed__10));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonImport_fromJson_spec__1(v_json_224_, v___x_231_);
v___y_232_ = _res.v0;
v___y_233_ = _res.v1;
}
if (v___y_233_ == 0)
{
lean_object* v___x_234_; lean_object* v___x_235_; uint8_t v_tag_236_; 
lean_dec(v___y_226_);
v___x_234_ = lean_obj_once(&l_Lean_instFromJsonImport_fromJson___closed__14, &l_Lean_instFromJsonImport_fromJson___closed__14_once, _init_l_Lean_instFromJsonImport_fromJson___closed__14);
v___x_235_ = lean_string_append(v___x_234_, v___y_232_);
lean_dec(v___y_232_);
v_tag_236_ = 0;
struct lean_results_1 _res = {v___x_235_, v_tag_236_};
return _res;
}
else
{
lean_object* v___x_237_; lean_object* v___y_238_; uint8_t v___y_239_; 
v___x_237_ = ((lean_object*)(l_Lean_instReprImport_repr___redArg___closed__13));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonImport_fromJson_spec__1(v_json_224_, v___x_237_);
v___y_238_ = _res.v0;
v___y_239_ = _res.v1;
}
if (v___y_239_ == 0)
{
lean_object* v___x_240_; lean_object* v___x_241_; uint8_t v_tag_242_; 
lean_dec(v___y_232_);
lean_dec(v___y_226_);
v___x_240_ = lean_obj_once(&l_Lean_instFromJsonImport_fromJson___closed__18, &l_Lean_instFromJsonImport_fromJson___closed__18_once, _init_l_Lean_instFromJsonImport_fromJson___closed__18);
v___x_241_ = lean_string_append(v___x_240_, v___y_238_);
lean_dec(v___y_238_);
v_tag_242_ = 0;
struct lean_results_1 _res = {v___x_241_, v_tag_242_};
return _res;
}
else
{
lean_object* v___x_243_; lean_object* v___y_244_; uint8_t v___y_245_; 
v___x_243_ = ((lean_object*)(l_Lean_instReprImport_repr___redArg___closed__16));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonImport_fromJson_spec__1(v_json_224_, v___x_243_);
v___y_244_ = _res.v0;
v___y_245_ = _res.v1;
}
if (v___y_245_ == 0)
{
lean_object* v___x_246_; lean_object* v___x_247_; uint8_t v_tag_248_; 
lean_dec(v___y_238_);
lean_dec(v___y_232_);
lean_dec(v___y_226_);
v___x_246_ = lean_obj_once(&l_Lean_instFromJsonImport_fromJson___closed__22, &l_Lean_instFromJsonImport_fromJson___closed__22_once, _init_l_Lean_instFromJsonImport_fromJson___closed__22);
v___x_247_ = lean_string_append(v___x_246_, v___y_244_);
lean_dec(v___y_244_);
v_tag_248_ = 0;
struct lean_results_1 _res = {v___x_247_, v_tag_248_};
return _res;
}
else
{
lean_object* v___x_249_; uint8_t v___x_250_; uint8_t v___x_251_; uint8_t v___x_252_; uint8_t v_tag_253_; 
v___x_249_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v___x_249_, 0, v___y_226_);
v___x_250_ = lean_unbox(v___y_232_);
lean_dec(v___y_232_);
lean_ctor_set_uint8(v___x_249_, sizeof(void*)*1, v___x_250_);
v___x_251_ = lean_unbox(v___y_238_);
lean_dec(v___y_238_);
lean_ctor_set_uint8(v___x_249_, sizeof(void*)*1 + 1, v___x_251_);
v___x_252_ = lean_unbox(v___y_244_);
lean_dec(v___y_244_);
lean_ctor_set_uint8(v___x_249_, sizeof(void*)*1 + 2, v___x_252_);
v_tag_253_ = 1;
struct lean_results_1 _res = {v___x_249_, v_tag_253_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instFromJsonImport_fromJson___boxed(lean_object* v_json_254_){
_start:
{
lean_object* v_res_255_; 
{
struct lean_results_1 _res = l_Lean_instFromJsonImport_fromJson(v_json_254_);
v_res_255_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_255_, 0, _res.v0);
}
lean_dec(v_json_254_);
return v_res_255_;
}
}
LEAN_EXPORT uint8_t l_Lean_instBEqImport_beq(lean_object* v_x_258_, lean_object* v_x_259_){
_start:
{
lean_object* v_module_260_; uint8_t v_importAll_261_; uint8_t v_isExported_262_; uint8_t v_isMeta_263_; lean_object* v_module_264_; uint8_t v_importAll_265_; uint8_t v_isExported_266_; uint8_t v_isMeta_267_; uint8_t v___y_269_; uint8_t v___y_271_; uint8_t v___x_272_; 
v_module_260_ = lean_ctor_get(v_x_258_, 0);
v_importAll_261_ = lean_ctor_get_uint8(v_x_258_, sizeof(void*)*1);
v_isExported_262_ = lean_ctor_get_uint8(v_x_258_, sizeof(void*)*1 + 1);
v_isMeta_263_ = lean_ctor_get_uint8(v_x_258_, sizeof(void*)*1 + 2);
v_module_264_ = lean_ctor_get(v_x_259_, 0);
v_importAll_265_ = lean_ctor_get_uint8(v_x_259_, sizeof(void*)*1);
v_isExported_266_ = lean_ctor_get_uint8(v_x_259_, sizeof(void*)*1 + 1);
v_isMeta_267_ = lean_ctor_get_uint8(v_x_259_, sizeof(void*)*1 + 2);
v___x_272_ = lean_name_eq(v_module_260_, v_module_264_);
if (v___x_272_ == 0)
{
return v___x_272_;
}
else
{
if (v_importAll_265_ == 0)
{
if (v_importAll_261_ == 0)
{
v___y_271_ = v___x_272_;
goto v___jp_270_;
}
else
{
return v_importAll_265_;
}
}
else
{
if (v_importAll_261_ == 0)
{
return v_importAll_261_;
}
else
{
v___y_271_ = v_importAll_261_;
goto v___jp_270_;
}
}
}
v___jp_268_:
{
if (v_isMeta_267_ == 0)
{
if (v_isMeta_263_ == 0)
{
return v___y_269_;
}
else
{
return v_isMeta_267_;
}
}
else
{
return v_isMeta_263_;
}
}
v___jp_270_:
{
if (v_isExported_266_ == 0)
{
if (v_isExported_262_ == 0)
{
v___y_269_ = v___y_271_;
goto v___jp_268_;
}
else
{
return v_isExported_266_;
}
}
else
{
if (v_isExported_262_ == 0)
{
return v_isExported_262_;
}
else
{
v___y_269_ = v_isExported_262_;
goto v___jp_268_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqImport_beq___boxed(lean_object* v_x_273_, lean_object* v_x_274_){
_start:
{
uint8_t v_res_275_; lean_object* v_r_276_; 
v_res_275_ = l_Lean_instBEqImport_beq(v_x_273_, v_x_274_);
lean_dec_ref(v_x_274_);
lean_dec_ref(v_x_273_);
v_r_276_ = lean_box(v_res_275_);
return v_r_276_;
}
}
LEAN_EXPORT uint64_t l_Lean_instHashableImport_hash(lean_object* v_t_279_){
_start:
{
lean_object* v_module_280_; uint8_t v_importAll_281_; uint8_t v_isExported_282_; uint8_t v_isMeta_283_; uint64_t v___y_285_; uint64_t v___y_286_; uint64_t v___y_293_; uint64_t v___y_294_; uint64_t v___y_299_; 
v_module_280_ = lean_ctor_get(v_t_279_, 0);
v_importAll_281_ = lean_ctor_get_uint8(v_t_279_, sizeof(void*)*1);
v_isExported_282_ = lean_ctor_get_uint8(v_t_279_, sizeof(void*)*1 + 1);
v_isMeta_283_ = lean_ctor_get_uint8(v_t_279_, sizeof(void*)*1 + 2);
if (lean_obj_tag(v_module_280_) == 0)
{
uint64_t v___x_302_; 
v___x_302_ = 1723ULL;
v___y_299_ = v___x_302_;
goto v___jp_298_;
}
else
{
uint64_t v_hash_303_; 
v_hash_303_ = lean_ctor_get_uint64(v_module_280_, sizeof(void*)*2);
v___y_299_ = v_hash_303_;
goto v___jp_298_;
}
v___jp_284_:
{
uint64_t v___x_287_; 
v___x_287_ = lean_uint64_mix_hash(v___y_285_, v___y_286_);
if (v_isMeta_283_ == 0)
{
uint64_t v___x_288_; uint64_t v___x_289_; 
v___x_288_ = 13ULL;
v___x_289_ = lean_uint64_mix_hash(v___x_287_, v___x_288_);
return v___x_289_;
}
else
{
uint64_t v___x_290_; uint64_t v___x_291_; 
v___x_290_ = 11ULL;
v___x_291_ = lean_uint64_mix_hash(v___x_287_, v___x_290_);
return v___x_291_;
}
}
v___jp_292_:
{
uint64_t v___x_295_; 
v___x_295_ = lean_uint64_mix_hash(v___y_293_, v___y_294_);
if (v_isExported_282_ == 0)
{
uint64_t v___x_296_; 
v___x_296_ = 13ULL;
v___y_285_ = v___x_295_;
v___y_286_ = v___x_296_;
goto v___jp_284_;
}
else
{
uint64_t v___x_297_; 
v___x_297_ = 11ULL;
v___y_285_ = v___x_295_;
v___y_286_ = v___x_297_;
goto v___jp_284_;
}
}
v___jp_298_:
{
if (v_importAll_281_ == 0)
{
uint64_t v___x_300_; 
v___x_300_ = 13ULL;
v___y_293_ = v___y_299_;
v___y_294_ = v___x_300_;
goto v___jp_292_;
}
else
{
uint64_t v___x_301_; 
v___x_301_ = 11ULL;
v___y_293_ = v___y_299_;
v___y_294_ = v___x_301_;
goto v___jp_292_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instHashableImport_hash___boxed(lean_object* v_t_304_){
_start:
{
uint64_t v_res_305_; lean_object* v_r_306_; 
v_res_305_ = l_Lean_instHashableImport_hash(v_t_304_);
lean_dec_ref(v_t_304_);
v_r_306_ = lean_box_uint64(v_res_305_);
return v_r_306_;
}
}
LEAN_EXPORT lean_object* l_Lean_instCoeNameImport___lam__0(lean_object* v_x_309_){
_start:
{
uint8_t v___x_310_; uint8_t v___x_311_; lean_object* v___x_312_; 
v___x_310_ = 0;
v___x_311_ = 1;
v___x_312_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v___x_312_, 0, v_x_309_);
lean_ctor_set_uint8(v___x_312_, sizeof(void*)*1, v___x_310_);
lean_ctor_set_uint8(v___x_312_, sizeof(void*)*1 + 1, v___x_311_);
lean_ctor_set_uint8(v___x_312_, sizeof(void*)*1 + 2, v___x_310_);
return v___x_312_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToStringImport___lam__0(lean_object* v_imp_320_){
_start:
{
lean_object* v_module_321_; uint8_t v_importAll_322_; uint8_t v_isExported_323_; uint8_t v_isMeta_324_; lean_object* v___y_326_; lean_object* v___y_327_; lean_object* v___y_333_; lean_object* v___y_334_; lean_object* v___y_341_; 
v_module_321_ = lean_ctor_get(v_imp_320_, 0);
lean_inc(v_module_321_);
v_importAll_322_ = lean_ctor_get_uint8(v_imp_320_, sizeof(void*)*1);
v_isExported_323_ = lean_ctor_get_uint8(v_imp_320_, sizeof(void*)*1 + 1);
v_isMeta_324_ = lean_ctor_get_uint8(v_imp_320_, sizeof(void*)*1 + 2);
lean_dec_ref(v_imp_320_);
if (v_isExported_323_ == 0)
{
lean_object* v___x_344_; 
v___x_344_ = ((lean_object*)(l_Lean_instToStringImport___lam__0___closed__1));
v___y_341_ = v___x_344_;
goto v___jp_340_;
}
else
{
lean_object* v___x_345_; 
v___x_345_ = ((lean_object*)(l_Lean_instToStringImport___lam__0___closed__4));
v___y_341_ = v___x_345_;
goto v___jp_340_;
}
v___jp_325_:
{
lean_object* v___x_328_; uint8_t v___x_329_; lean_object* v___x_330_; lean_object* v___x_331_; 
v___x_328_ = lean_string_append(v___y_326_, v___y_327_);
v___x_329_ = 1;
v___x_330_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_module_321_, v___x_329_);
v___x_331_ = lean_string_append(v___x_328_, v___x_330_);
lean_dec_ref(v___x_330_);
return v___x_331_;
}
v___jp_332_:
{
lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; 
lean_inc_ref(v___y_333_);
v___x_335_ = lean_string_append(v___y_333_, v___y_334_);
v___x_336_ = ((lean_object*)(l_Lean_instToStringImport___lam__0___closed__0));
v___x_337_ = lean_string_append(v___x_335_, v___x_336_);
if (v_importAll_322_ == 0)
{
lean_object* v___x_338_; 
v___x_338_ = ((lean_object*)(l_Lean_instToStringImport___lam__0___closed__1));
v___y_326_ = v___x_337_;
v___y_327_ = v___x_338_;
goto v___jp_325_;
}
else
{
lean_object* v___x_339_; 
v___x_339_ = ((lean_object*)(l_Lean_instToStringImport___lam__0___closed__2));
v___y_326_ = v___x_337_;
v___y_327_ = v___x_339_;
goto v___jp_325_;
}
}
v___jp_340_:
{
if (v_isMeta_324_ == 0)
{
lean_object* v___x_342_; 
v___x_342_ = ((lean_object*)(l_Lean_instToStringImport___lam__0___closed__1));
v___y_333_ = v___y_341_;
v___y_334_ = v___x_342_;
goto v___jp_332_;
}
else
{
lean_object* v___x_343_; 
v___x_343_ = ((lean_object*)(l_Lean_instToStringImport___lam__0___closed__3));
v___y_333_ = v___y_341_;
v___y_334_ = v___x_343_;
goto v___jp_332_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IRPhases_ctorIdx___impl(uint8_t v_x_348_){
_start:
{
lean_object* v___x_349_; lean_object* v___x_350_; 
v___x_349_ = lean_box(v_x_348_);
v___x_350_ = lean_obj_tag_nat(v___x_349_);
lean_dec(v___x_349_);
return v___x_350_;
}
}
LEAN_EXPORT lean_object* l_Lean_IRPhases_ctorIdx___impl___boxed(lean_object* v_x_351_){
_start:
{
uint8_t v_x_4__boxed_352_; lean_object* v_res_353_; 
v_x_4__boxed_352_ = lean_unbox(v_x_351_);
v_res_353_ = l_Lean_IRPhases_ctorIdx___impl(v_x_4__boxed_352_);
return v_res_353_;
}
}
LEAN_EXPORT lean_object* l_Lean_IRPhases_ctorElim___redArg(lean_object* v_k_354_){
_start:
{
lean_inc(v_k_354_);
return v_k_354_;
}
}
LEAN_EXPORT lean_object* l_Lean_IRPhases_ctorElim___redArg___boxed(lean_object* v_k_355_){
_start:
{
lean_object* v_res_356_; 
v_res_356_ = l_Lean_IRPhases_ctorElim___redArg(v_k_355_);
lean_dec(v_k_355_);
return v_res_356_;
}
}
LEAN_EXPORT lean_object* l_Lean_IRPhases_ctorElim(lean_object* v_motive_357_, lean_object* v_ctorIdx_358_, uint8_t v_t_359_, lean_object* v_h_360_, lean_object* v_k_361_){
_start:
{
lean_inc(v_k_361_);
return v_k_361_;
}
}
LEAN_EXPORT lean_object* l_Lean_IRPhases_ctorElim___boxed(lean_object* v_motive_362_, lean_object* v_ctorIdx_363_, lean_object* v_t_364_, lean_object* v_h_365_, lean_object* v_k_366_){
_start:
{
uint8_t v_t_boxed_367_; lean_object* v_res_368_; 
v_t_boxed_367_ = lean_unbox(v_t_364_);
v_res_368_ = l_Lean_IRPhases_ctorElim(v_motive_362_, v_ctorIdx_363_, v_t_boxed_367_, v_h_365_, v_k_366_);
lean_dec(v_k_366_);
lean_dec(v_ctorIdx_363_);
return v_res_368_;
}
}
LEAN_EXPORT lean_object* l_Lean_IRPhases_runtime_elim___redArg(lean_object* v_runtime_369_){
_start:
{
lean_inc(v_runtime_369_);
return v_runtime_369_;
}
}
LEAN_EXPORT lean_object* l_Lean_IRPhases_runtime_elim___redArg___boxed(lean_object* v_runtime_370_){
_start:
{
lean_object* v_res_371_; 
v_res_371_ = l_Lean_IRPhases_runtime_elim___redArg(v_runtime_370_);
lean_dec(v_runtime_370_);
return v_res_371_;
}
}
LEAN_EXPORT lean_object* l_Lean_IRPhases_runtime_elim(lean_object* v_motive_372_, uint8_t v_t_373_, lean_object* v_h_374_, lean_object* v_runtime_375_){
_start:
{
lean_inc(v_runtime_375_);
return v_runtime_375_;
}
}
LEAN_EXPORT lean_object* l_Lean_IRPhases_runtime_elim___boxed(lean_object* v_motive_376_, lean_object* v_t_377_, lean_object* v_h_378_, lean_object* v_runtime_379_){
_start:
{
uint8_t v_t_boxed_380_; lean_object* v_res_381_; 
v_t_boxed_380_ = lean_unbox(v_t_377_);
v_res_381_ = l_Lean_IRPhases_runtime_elim(v_motive_376_, v_t_boxed_380_, v_h_378_, v_runtime_379_);
lean_dec(v_runtime_379_);
return v_res_381_;
}
}
LEAN_EXPORT lean_object* l_Lean_IRPhases_comptime_elim___redArg(lean_object* v_comptime_382_){
_start:
{
lean_inc(v_comptime_382_);
return v_comptime_382_;
}
}
LEAN_EXPORT lean_object* l_Lean_IRPhases_comptime_elim___redArg___boxed(lean_object* v_comptime_383_){
_start:
{
lean_object* v_res_384_; 
v_res_384_ = l_Lean_IRPhases_comptime_elim___redArg(v_comptime_383_);
lean_dec(v_comptime_383_);
return v_res_384_;
}
}
LEAN_EXPORT lean_object* l_Lean_IRPhases_comptime_elim(lean_object* v_motive_385_, uint8_t v_t_386_, lean_object* v_h_387_, lean_object* v_comptime_388_){
_start:
{
lean_inc(v_comptime_388_);
return v_comptime_388_;
}
}
LEAN_EXPORT lean_object* l_Lean_IRPhases_comptime_elim___boxed(lean_object* v_motive_389_, lean_object* v_t_390_, lean_object* v_h_391_, lean_object* v_comptime_392_){
_start:
{
uint8_t v_t_boxed_393_; lean_object* v_res_394_; 
v_t_boxed_393_ = lean_unbox(v_t_390_);
v_res_394_ = l_Lean_IRPhases_comptime_elim(v_motive_389_, v_t_boxed_393_, v_h_391_, v_comptime_392_);
lean_dec(v_comptime_392_);
return v_res_394_;
}
}
LEAN_EXPORT lean_object* l_Lean_IRPhases_all_elim___redArg(lean_object* v_all_395_){
_start:
{
lean_inc(v_all_395_);
return v_all_395_;
}
}
LEAN_EXPORT lean_object* l_Lean_IRPhases_all_elim___redArg___boxed(lean_object* v_all_396_){
_start:
{
lean_object* v_res_397_; 
v_res_397_ = l_Lean_IRPhases_all_elim___redArg(v_all_396_);
lean_dec(v_all_396_);
return v_res_397_;
}
}
LEAN_EXPORT lean_object* l_Lean_IRPhases_all_elim(lean_object* v_motive_398_, uint8_t v_t_399_, lean_object* v_h_400_, lean_object* v_all_401_){
_start:
{
lean_inc(v_all_401_);
return v_all_401_;
}
}
LEAN_EXPORT lean_object* l_Lean_IRPhases_all_elim___boxed(lean_object* v_motive_402_, lean_object* v_t_403_, lean_object* v_h_404_, lean_object* v_all_405_){
_start:
{
uint8_t v_t_boxed_406_; lean_object* v_res_407_; 
v_t_boxed_406_ = lean_unbox(v_t_403_);
v_res_407_ = l_Lean_IRPhases_all_elim(v_motive_402_, v_t_boxed_406_, v_h_404_, v_all_405_);
lean_dec(v_all_405_);
return v_res_407_;
}
}
static uint8_t _init_l_Lean_instInhabitedIRPhases_default(void){
_start:
{
uint8_t v___x_408_; 
v___x_408_ = 0;
return v___x_408_;
}
}
static uint8_t _init_l_Lean_instInhabitedIRPhases(void){
_start:
{
uint8_t v___x_409_; 
v___x_409_ = 0;
return v___x_409_;
}
}
LEAN_EXPORT uint8_t l_Lean_instBEqIRPhases_beq(uint8_t v_x_410_, uint8_t v_y_411_){
_start:
{
lean_object* v___x_412_; lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v___x_415_; uint8_t v___x_416_; 
v___x_412_ = lean_box(v_x_410_);
v___x_413_ = lean_obj_tag_nat(v___x_412_);
lean_dec(v___x_412_);
v___x_414_ = lean_box(v_y_411_);
v___x_415_ = lean_obj_tag_nat(v___x_414_);
lean_dec(v___x_414_);
v___x_416_ = lean_nat_dec_eq(v___x_413_, v___x_415_);
return v___x_416_;
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqIRPhases_beq___boxed(lean_object* v_x_417_, lean_object* v_y_418_){
_start:
{
uint8_t v_x_24__boxed_419_; uint8_t v_y_25__boxed_420_; uint8_t v_res_421_; lean_object* v_r_422_; 
v_x_24__boxed_419_ = lean_unbox(v_x_417_);
v_y_25__boxed_420_ = lean_unbox(v_y_418_);
v_res_421_ = l_Lean_instBEqIRPhases_beq(v_x_24__boxed_419_, v_y_25__boxed_420_);
v_r_422_ = lean_box(v_res_421_);
return v_r_422_;
}
}
static lean_object* _init_l_Lean_instReprIRPhases_repr___closed__6(void){
_start:
{
lean_object* v___x_434_; lean_object* v___x_435_; 
v___x_434_ = lean_unsigned_to_nat(2u);
v___x_435_ = lean_nat_to_int(v___x_434_);
return v___x_435_;
}
}
static lean_object* _init_l_Lean_instReprIRPhases_repr___closed__7(void){
_start:
{
lean_object* v___x_436_; lean_object* v___x_437_; 
v___x_436_ = lean_unsigned_to_nat(1u);
v___x_437_ = lean_nat_to_int(v___x_436_);
return v___x_437_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprIRPhases_repr(uint8_t v_x_438_, lean_object* v_prec_439_){
_start:
{
lean_object* v___y_441_; lean_object* v___y_448_; lean_object* v___y_455_; 
switch(v_x_438_)
{
case 0:
{
lean_object* v___x_461_; uint8_t v___x_462_; 
v___x_461_ = lean_unsigned_to_nat(1024u);
v___x_462_ = lean_nat_dec_le(v___x_461_, v_prec_439_);
if (v___x_462_ == 0)
{
lean_object* v___x_463_; 
v___x_463_ = lean_obj_once(&l_Lean_instReprIRPhases_repr___closed__6, &l_Lean_instReprIRPhases_repr___closed__6_once, _init_l_Lean_instReprIRPhases_repr___closed__6);
v___y_441_ = v___x_463_;
goto v___jp_440_;
}
else
{
lean_object* v___x_464_; 
v___x_464_ = lean_obj_once(&l_Lean_instReprIRPhases_repr___closed__7, &l_Lean_instReprIRPhases_repr___closed__7_once, _init_l_Lean_instReprIRPhases_repr___closed__7);
v___y_441_ = v___x_464_;
goto v___jp_440_;
}
}
case 1:
{
lean_object* v___x_465_; uint8_t v___x_466_; 
v___x_465_ = lean_unsigned_to_nat(1024u);
v___x_466_ = lean_nat_dec_le(v___x_465_, v_prec_439_);
if (v___x_466_ == 0)
{
lean_object* v___x_467_; 
v___x_467_ = lean_obj_once(&l_Lean_instReprIRPhases_repr___closed__6, &l_Lean_instReprIRPhases_repr___closed__6_once, _init_l_Lean_instReprIRPhases_repr___closed__6);
v___y_448_ = v___x_467_;
goto v___jp_447_;
}
else
{
lean_object* v___x_468_; 
v___x_468_ = lean_obj_once(&l_Lean_instReprIRPhases_repr___closed__7, &l_Lean_instReprIRPhases_repr___closed__7_once, _init_l_Lean_instReprIRPhases_repr___closed__7);
v___y_448_ = v___x_468_;
goto v___jp_447_;
}
}
case 2:
{
lean_object* v___x_469_; uint8_t v___x_470_; 
v___x_469_ = lean_unsigned_to_nat(1024u);
v___x_470_ = lean_nat_dec_le(v___x_469_, v_prec_439_);
if (v___x_470_ == 0)
{
lean_object* v___x_471_; 
v___x_471_ = lean_obj_once(&l_Lean_instReprIRPhases_repr___closed__6, &l_Lean_instReprIRPhases_repr___closed__6_once, _init_l_Lean_instReprIRPhases_repr___closed__6);
v___y_455_ = v___x_471_;
goto v___jp_454_;
}
else
{
lean_object* v___x_472_; 
v___x_472_ = lean_obj_once(&l_Lean_instReprIRPhases_repr___closed__7, &l_Lean_instReprIRPhases_repr___closed__7_once, _init_l_Lean_instReprIRPhases_repr___closed__7);
v___y_455_ = v___x_472_;
goto v___jp_454_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_440_:
{
lean_object* v___x_442_; lean_object* v___x_443_; uint8_t v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; 
v___x_442_ = ((lean_object*)(l_Lean_instReprIRPhases_repr___closed__1));
lean_inc(v___y_441_);
v___x_443_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_443_, 0, v___y_441_);
lean_ctor_set(v___x_443_, 1, v___x_442_);
v___x_444_ = 0;
v___x_445_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_445_, 0, v___x_443_);
lean_ctor_set_uint8(v___x_445_, sizeof(void*)*1, v___x_444_);
v___x_446_ = l_Repr_addAppParen(v___x_445_, v_prec_439_);
return v___x_446_;
}
v___jp_447_:
{
lean_object* v___x_449_; lean_object* v___x_450_; uint8_t v___x_451_; lean_object* v___x_452_; lean_object* v___x_453_; 
v___x_449_ = ((lean_object*)(l_Lean_instReprIRPhases_repr___closed__3));
lean_inc(v___y_448_);
v___x_450_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_450_, 0, v___y_448_);
lean_ctor_set(v___x_450_, 1, v___x_449_);
v___x_451_ = 0;
v___x_452_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_452_, 0, v___x_450_);
lean_ctor_set_uint8(v___x_452_, sizeof(void*)*1, v___x_451_);
v___x_453_ = l_Repr_addAppParen(v___x_452_, v_prec_439_);
return v___x_453_;
}
v___jp_454_:
{
lean_object* v___x_456_; lean_object* v___x_457_; uint8_t v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; 
v___x_456_ = ((lean_object*)(l_Lean_instReprIRPhases_repr___closed__5));
lean_inc(v___y_455_);
v___x_457_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_457_, 0, v___y_455_);
lean_ctor_set(v___x_457_, 1, v___x_456_);
v___x_458_ = 0;
v___x_459_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_459_, 0, v___x_457_);
lean_ctor_set_uint8(v___x_459_, sizeof(void*)*1, v___x_458_);
v___x_460_ = l_Repr_addAppParen(v___x_459_, v_prec_439_);
return v___x_460_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instReprIRPhases_repr___boxed(lean_object* v_x_473_, lean_object* v_prec_474_){
_start:
{
uint8_t v_x_171__boxed_475_; lean_object* v_res_476_; 
v_x_171__boxed_475_ = lean_unbox(v_x_473_);
v_res_476_ = l_Lean_instReprIRPhases_repr(v_x_171__boxed_475_, v_prec_474_);
lean_dec(v_prec_474_);
return v_res_476_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0_spec__0_spec__1_spec__2(lean_object* v_x_479_, lean_object* v_x_480_, lean_object* v_x_481_){
_start:
{
if (!lean_is_scalar(v_x_481_))
{
lean_object* v_head_482_; lean_object* v_tail_483_; lean_object* v___x_485_; uint8_t v_isShared_486_; uint8_t v_isSharedCheck_493_; 
v_head_482_ = lean_ctor_get(v_x_481_, 0);
v_tail_483_ = lean_ctor_get(v_x_481_, 1);
v_isSharedCheck_493_ = !lean_is_exclusive(v_x_481_);
if (v_isSharedCheck_493_ == 0)
{
v___x_485_ = v_x_481_;
v_isShared_486_ = v_isSharedCheck_493_;
goto v_resetjp_484_;
}
else
{
lean_inc(v_tail_483_);
lean_inc(v_head_482_);
lean_dec(v_x_481_);
v___x_485_ = lean_box(0);
v_isShared_486_ = v_isSharedCheck_493_;
goto v_resetjp_484_;
}
v_resetjp_484_:
{
lean_object* v___x_488_; 
lean_inc(v_x_479_);
if (v_isShared_486_ == 0)
{
lean_ctor_set_tag(v___x_485_, 5);
lean_ctor_set(v___x_485_, 1, v_x_479_);
lean_ctor_set(v___x_485_, 0, v_x_480_);
v___x_488_ = v___x_485_;
goto v_reusejp_487_;
}
else
{
lean_object* v_reuseFailAlloc_492_; 
v_reuseFailAlloc_492_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_492_, 0, v_x_480_);
lean_ctor_set(v_reuseFailAlloc_492_, 1, v_x_479_);
v___x_488_ = v_reuseFailAlloc_492_;
goto v_reusejp_487_;
}
v_reusejp_487_:
{
lean_object* v___x_489_; lean_object* v___x_490_; 
v___x_489_ = l_Lean_instReprImport_repr___redArg(v_head_482_);
v___x_490_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_490_, 0, v___x_488_);
lean_ctor_set(v___x_490_, 1, v___x_489_);
v_x_480_ = v___x_490_;
v_x_481_ = v_tail_483_;
goto _start;
}
}
}
else
{
lean_dec(v_x_479_);
return v_x_480_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0_spec__0_spec__1(lean_object* v_x_494_, lean_object* v_x_495_, lean_object* v_x_496_){
_start:
{
if (!lean_is_scalar(v_x_496_))
{
lean_object* v_head_497_; lean_object* v_tail_498_; lean_object* v___x_500_; uint8_t v_isShared_501_; uint8_t v_isSharedCheck_508_; 
v_head_497_ = lean_ctor_get(v_x_496_, 0);
v_tail_498_ = lean_ctor_get(v_x_496_, 1);
v_isSharedCheck_508_ = !lean_is_exclusive(v_x_496_);
if (v_isSharedCheck_508_ == 0)
{
v___x_500_ = v_x_496_;
v_isShared_501_ = v_isSharedCheck_508_;
goto v_resetjp_499_;
}
else
{
lean_inc(v_tail_498_);
lean_inc(v_head_497_);
lean_dec(v_x_496_);
v___x_500_ = lean_box(0);
v_isShared_501_ = v_isSharedCheck_508_;
goto v_resetjp_499_;
}
v_resetjp_499_:
{
lean_object* v___x_503_; 
lean_inc(v_x_494_);
if (v_isShared_501_ == 0)
{
lean_ctor_set_tag(v___x_500_, 5);
lean_ctor_set(v___x_500_, 1, v_x_494_);
lean_ctor_set(v___x_500_, 0, v_x_495_);
v___x_503_ = v___x_500_;
goto v_reusejp_502_;
}
else
{
lean_object* v_reuseFailAlloc_507_; 
v_reuseFailAlloc_507_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_507_, 0, v_x_495_);
lean_ctor_set(v_reuseFailAlloc_507_, 1, v_x_494_);
v___x_503_ = v_reuseFailAlloc_507_;
goto v_reusejp_502_;
}
v_reusejp_502_:
{
lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; 
v___x_504_ = l_Lean_instReprImport_repr___redArg(v_head_497_);
v___x_505_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_505_, 0, v___x_503_);
lean_ctor_set(v___x_505_, 1, v___x_504_);
v___x_506_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0_spec__0_spec__1_spec__2(v_x_494_, v___x_505_, v_tail_498_);
return v___x_506_;
}
}
}
else
{
lean_dec(v_x_494_);
return v_x_495_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0_spec__0(lean_object* v_x_509_, lean_object* v_x_510_){
_start:
{
if (!lean_is_scalar(v_x_509_))
{
lean_object* v_tail_512_; 
v_tail_512_ = lean_ctor_get(v_x_509_, 1);
if (!lean_is_scalar(v_tail_512_))
{
lean_object* v_head_515_; lean_object* v___x_516_; lean_object* v___x_517_; 
lean_inc_ref(v_tail_512_);
v_head_515_ = lean_ctor_get(v_x_509_, 0);
lean_inc(v_head_515_);
lean_dec_ref_known(v_x_509_, 2);
v___x_516_ = l_Lean_instReprImport_repr___redArg(v_head_515_);
v___x_517_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0_spec__0_spec__1(v_x_510_, v___x_516_, v_tail_512_);
return v___x_517_;
}
else
{
lean_object* v_head_513_; lean_object* v___x_514_; 
lean_dec(v_x_510_);
v_head_513_ = lean_ctor_get(v_x_509_, 0);
lean_inc(v_head_513_);
lean_dec_ref_known(v_x_509_, 2);
v___x_514_ = l_Lean_instReprImport_repr___redArg(v_head_513_);
return v___x_514_;
}
}
else
{
lean_object* v___x_511_; 
lean_dec(v_x_510_);
v___x_511_ = lean_box(0);
return v___x_511_;
}
}
}
static lean_object* _init_l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__3(void){
_start:
{
lean_object* v___x_523_; lean_object* v___x_524_; 
v___x_523_ = ((lean_object*)(l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__0));
v___x_524_ = lean_string_length(v___x_523_);
return v___x_524_;
}
}
static lean_object* _init_l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__4(void){
_start:
{
lean_object* v___x_525_; lean_object* v___x_526_; 
v___x_525_ = lean_obj_once(&l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__3, &l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__3_once, _init_l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__3);
v___x_526_ = lean_nat_to_int(v___x_525_);
return v___x_526_;
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0(lean_object* v_xs_534_){
_start:
{
lean_object* v___x_535_; lean_object* v___x_536_; uint8_t v___x_537_; 
v___x_535_ = lean_array_get_size(v_xs_534_);
v___x_536_ = lean_unsigned_to_nat(0u);
v___x_537_ = lean_nat_dec_eq(v___x_535_, v___x_536_);
if (v___x_537_ == 0)
{
lean_object* v___x_538_; lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; lean_object* v___x_546_; lean_object* v___x_547_; 
v___x_538_ = lean_array_to_list(v_xs_534_);
v___x_539_ = ((lean_object*)(l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__1));
v___x_540_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0_spec__0(v___x_538_, v___x_539_);
v___x_541_ = lean_obj_once(&l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__4, &l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__4_once, _init_l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__4);
v___x_542_ = ((lean_object*)(l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__5));
v___x_543_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_543_, 0, v___x_542_);
lean_ctor_set(v___x_543_, 1, v___x_540_);
v___x_544_ = ((lean_object*)(l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__6));
v___x_545_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_545_, 0, v___x_543_);
lean_ctor_set(v___x_545_, 1, v___x_544_);
v___x_546_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_546_, 0, v___x_541_);
lean_ctor_set(v___x_546_, 1, v___x_545_);
v___x_547_ = l_Std_Format_fill(v___x_546_);
return v___x_547_;
}
else
{
lean_object* v___x_548_; 
lean_dec_ref(v_xs_534_);
v___x_548_ = ((lean_object*)(l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__8));
return v___x_548_;
}
}
}
static lean_object* _init_l_Lean_instReprModuleHeader_repr___redArg___closed__4(void){
_start:
{
lean_object* v___x_558_; lean_object* v___x_559_; 
v___x_558_ = lean_unsigned_to_nat(11u);
v___x_559_ = lean_nat_to_int(v___x_558_);
return v___x_559_;
}
}
static lean_object* _init_l_Lean_instReprModuleHeader_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_563_; lean_object* v___x_564_; 
v___x_563_ = lean_unsigned_to_nat(12u);
v___x_564_ = lean_nat_to_int(v___x_563_);
return v___x_564_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprModuleHeader_repr___redArg(lean_object* v_x_565_){
_start:
{
lean_object* v_imports_566_; uint8_t v_isModule_567_; lean_object* v___x_569_; uint8_t v_isShared_570_; uint8_t v_isSharedCheck_600_; 
v_imports_566_ = lean_ctor_get(v_x_565_, 0);
v_isModule_567_ = lean_ctor_get_uint8(v_x_565_, sizeof(void*)*1);
v_isSharedCheck_600_ = !lean_is_exclusive(v_x_565_);
if (v_isSharedCheck_600_ == 0)
{
v___x_569_ = v_x_565_;
v_isShared_570_ = v_isSharedCheck_600_;
goto v_resetjp_568_;
}
else
{
lean_inc(v_imports_566_);
lean_dec(v_x_565_);
v___x_569_ = lean_box(0);
v_isShared_570_ = v_isSharedCheck_600_;
goto v_resetjp_568_;
}
v_resetjp_568_:
{
lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v___x_573_; lean_object* v___x_574_; lean_object* v___x_575_; uint8_t v___x_576_; lean_object* v___x_578_; 
v___x_571_ = ((lean_object*)(l_Lean_instReprImport_repr___redArg___closed__5));
v___x_572_ = ((lean_object*)(l_Lean_instReprModuleHeader_repr___redArg___closed__3));
v___x_573_ = lean_obj_once(&l_Lean_instReprModuleHeader_repr___redArg___closed__4, &l_Lean_instReprModuleHeader_repr___redArg___closed__4_once, _init_l_Lean_instReprModuleHeader_repr___redArg___closed__4);
v___x_574_ = l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0(v_imports_566_);
v___x_575_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_575_, 0, v___x_573_);
lean_ctor_set(v___x_575_, 1, v___x_574_);
v___x_576_ = 0;
if (v_isShared_570_ == 0)
{
lean_ctor_set_tag(v___x_569_, 6);
lean_ctor_set(v___x_569_, 0, v___x_575_);
v___x_578_ = v___x_569_;
goto v_reusejp_577_;
}
else
{
lean_object* v_reuseFailAlloc_599_; 
v_reuseFailAlloc_599_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v_reuseFailAlloc_599_, 0, v___x_575_);
v___x_578_ = v_reuseFailAlloc_599_;
goto v_reusejp_577_;
}
v_reusejp_577_:
{
lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; lean_object* v___x_583_; lean_object* v___x_584_; lean_object* v___x_585_; lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_588_; lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; lean_object* v___x_593_; lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; lean_object* v___x_598_; 
lean_ctor_set_uint8(v___x_578_, sizeof(void*)*1, v___x_576_);
v___x_579_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_579_, 0, v___x_572_);
lean_ctor_set(v___x_579_, 1, v___x_578_);
v___x_580_ = ((lean_object*)(l_Lean_instReprImport_repr___redArg___closed__9));
v___x_581_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_581_, 0, v___x_579_);
lean_ctor_set(v___x_581_, 1, v___x_580_);
v___x_582_ = lean_box(1);
v___x_583_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_583_, 0, v___x_581_);
lean_ctor_set(v___x_583_, 1, v___x_582_);
v___x_584_ = ((lean_object*)(l_Lean_instReprModuleHeader_repr___redArg___closed__6));
v___x_585_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_585_, 0, v___x_583_);
lean_ctor_set(v___x_585_, 1, v___x_584_);
v___x_586_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_586_, 0, v___x_585_);
lean_ctor_set(v___x_586_, 1, v___x_571_);
v___x_587_ = lean_obj_once(&l_Lean_instReprModuleHeader_repr___redArg___closed__7, &l_Lean_instReprModuleHeader_repr___redArg___closed__7_once, _init_l_Lean_instReprModuleHeader_repr___redArg___closed__7);
v___x_588_ = l_Bool_repr___redArg(v_isModule_567_);
v___x_589_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_589_, 0, v___x_587_);
lean_ctor_set(v___x_589_, 1, v___x_588_);
v___x_590_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_590_, 0, v___x_589_);
lean_ctor_set_uint8(v___x_590_, sizeof(void*)*1, v___x_576_);
v___x_591_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_591_, 0, v___x_586_);
lean_ctor_set(v___x_591_, 1, v___x_590_);
v___x_592_ = lean_obj_once(&l_Lean_instReprImport_repr___redArg___closed__20, &l_Lean_instReprImport_repr___redArg___closed__20_once, _init_l_Lean_instReprImport_repr___redArg___closed__20);
v___x_593_ = ((lean_object*)(l_Lean_instReprImport_repr___redArg___closed__21));
v___x_594_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_594_, 0, v___x_593_);
lean_ctor_set(v___x_594_, 1, v___x_591_);
v___x_595_ = ((lean_object*)(l_Lean_instReprImport_repr___redArg___closed__22));
v___x_596_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_596_, 0, v___x_594_);
lean_ctor_set(v___x_596_, 1, v___x_595_);
v___x_597_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_597_, 0, v___x_592_);
lean_ctor_set(v___x_597_, 1, v___x_596_);
v___x_598_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_598_, 0, v___x_597_);
lean_ctor_set_uint8(v___x_598_, sizeof(void*)*1, v___x_576_);
return v___x_598_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instReprModuleHeader_repr(lean_object* v_x_601_, lean_object* v_prec_602_){
_start:
{
lean_object* v___x_603_; 
v___x_603_ = l_Lean_instReprModuleHeader_repr___redArg(v_x_601_);
return v___x_603_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprModuleHeader_repr___boxed(lean_object* v_x_604_, lean_object* v_prec_605_){
_start:
{
lean_object* v_res_606_; 
v_res_606_ = l_Lean_instReprModuleHeader_repr(v_x_604_, v_prec_605_);
lean_dec(v_prec_605_);
return v_res_606_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_instToJsonModuleHeader_toJson_spec__0_spec__0(size_t v_sz_616_, size_t v_i_617_, lean_object* v_bs_618_){
_start:
{
uint8_t v___x_619_; 
v___x_619_ = lean_usize_dec_lt(v_i_617_, v_sz_616_);
if (v___x_619_ == 0)
{
return v_bs_618_;
}
else
{
lean_object* v_v_620_; lean_object* v___x_621_; lean_object* v_bs_x27_622_; lean_object* v___x_623_; size_t v___x_624_; size_t v___x_625_; lean_object* v___x_626_; 
v_v_620_ = lean_array_uget(v_bs_618_, v_i_617_);
v___x_621_ = lean_unsigned_to_nat(0u);
v_bs_x27_622_ = lean_array_uset(v_bs_618_, v_i_617_, v___x_621_);
v___x_623_ = l_Lean_instToJsonImport_toJson(v_v_620_);
v___x_624_ = ((size_t)1ULL);
v___x_625_ = lean_usize_add(v_i_617_, v___x_624_);
v___x_626_ = lean_array_uset(v_bs_x27_622_, v_i_617_, v___x_623_);
v_i_617_ = v___x_625_;
v_bs_618_ = v___x_626_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_instToJsonModuleHeader_toJson_spec__0_spec__0___boxed(lean_object* v_sz_628_, lean_object* v_i_629_, lean_object* v_bs_630_){
_start:
{
size_t v_sz_boxed_631_; size_t v_i_boxed_632_; lean_object* v_res_633_; 
v_sz_boxed_631_ = lean_unbox_usize(v_sz_628_);
lean_dec(v_sz_628_);
v_i_boxed_632_ = lean_unbox_usize(v_i_629_);
lean_dec(v_i_629_);
v_res_633_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_instToJsonModuleHeader_toJson_spec__0_spec__0(v_sz_boxed_631_, v_i_boxed_632_, v_bs_630_);
return v_res_633_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_instToJsonModuleHeader_toJson_spec__0(lean_object* v_a_634_){
_start:
{
size_t v_sz_635_; size_t v___x_636_; lean_object* v___x_637_; lean_object* v___x_638_; 
v_sz_635_ = lean_array_size(v_a_634_);
v___x_636_ = ((size_t)0ULL);
v___x_637_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_instToJsonModuleHeader_toJson_spec__0_spec__0(v_sz_635_, v___x_636_, v_a_634_);
v___x_638_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_638_, 0, v___x_637_);
return v___x_638_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonModuleHeader_toJson(lean_object* v_x_639_){
_start:
{
lean_object* v_imports_640_; uint8_t v_isModule_641_; lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_644_; lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___x_652_; lean_object* v___x_653_; lean_object* v___x_654_; lean_object* v___x_655_; 
v_imports_640_ = lean_ctor_get(v_x_639_, 0);
lean_inc_ref(v_imports_640_);
v_isModule_641_ = lean_ctor_get_uint8(v_x_639_, sizeof(void*)*1);
lean_dec_ref(v_x_639_);
v___x_642_ = ((lean_object*)(l_Lean_instReprModuleHeader_repr___redArg___closed__0));
v___x_643_ = l_Lean_Array_toJson___at___00Lean_instToJsonModuleHeader_toJson_spec__0(v_imports_640_);
v___x_644_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_644_, 0, v___x_642_);
lean_ctor_set(v___x_644_, 1, v___x_643_);
v___x_645_ = lean_box(0);
v___x_646_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_646_, 0, v___x_644_);
lean_ctor_set(v___x_646_, 1, v___x_645_);
v___x_647_ = ((lean_object*)(l_Lean_instReprModuleHeader_repr___redArg___closed__5));
v___x_648_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_648_, 0, v_isModule_641_);
v___x_649_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_649_, 0, v___x_647_);
lean_ctor_set(v___x_649_, 1, v___x_648_);
v___x_650_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_650_, 0, v___x_649_);
lean_ctor_set(v___x_650_, 1, v___x_645_);
v___x_651_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_651_, 0, v___x_650_);
lean_ctor_set(v___x_651_, 1, v___x_645_);
v___x_652_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_652_, 0, v___x_646_);
lean_ctor_set(v___x_652_, 1, v___x_651_);
v___x_653_ = ((lean_object*)(l_Lean_instToJsonImport_toJson___closed__0));
v___x_654_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_instToJsonImport_toJson_spec__0(v___x_652_, v___x_653_);
v___x_655_ = l_Lean_Json_mkObj(v___x_654_);
lean_dec(v___x_654_);
return v___x_655_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleHeader_fromJson_spec__0_spec__0_spec__1(size_t v_sz_658_, size_t v_i_659_, lean_object* v_bs_660_){
_start:
{
uint8_t v___x_661_; 
v___x_661_ = lean_usize_dec_lt(v_i_659_, v_sz_658_);
if (v___x_661_ == 0)
{
uint8_t v_tag_662_; 
v_tag_662_ = 1;
struct lean_results_1 _res = {v_bs_660_, v_tag_662_};
return _res;
}
else
{
lean_object* v_v_663_; lean_object* v___y_664_; uint8_t v___y_665_; 
v_v_663_ = lean_array_uget_borrowed(v_bs_660_, v_i_659_);
{
struct lean_results_1 _res = l_Lean_instFromJsonImport_fromJson(v_v_663_);
v___y_664_ = _res.v0;
v___y_665_ = _res.v1;
}
if (v___y_665_ == 0)
{
uint8_t v_tag_666_; 
lean_dec_ref(v_bs_660_);
v_tag_666_ = 0;
struct lean_results_1 _res = {v___y_664_, v_tag_666_};
return _res;
}
else
{
lean_object* v___x_667_; lean_object* v_bs_x27_668_; size_t v___x_669_; size_t v___x_670_; lean_object* v___x_671_; 
v___x_667_ = lean_unsigned_to_nat(0u);
v_bs_x27_668_ = lean_array_uset(v_bs_660_, v_i_659_, v___x_667_);
v___x_669_ = ((size_t)1ULL);
v___x_670_ = lean_usize_add(v_i_659_, v___x_669_);
v___x_671_ = lean_array_uset(v_bs_x27_668_, v_i_659_, v___y_664_);
v_i_659_ = v___x_670_;
v_bs_660_ = v___x_671_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleHeader_fromJson_spec__0_spec__0_spec__1___boxed(lean_object* v_sz_674_, lean_object* v_i_675_, lean_object* v_bs_676_){
_start:
{
size_t v_sz_boxed_677_; size_t v_i_boxed_678_; lean_object* v_res_679_; 
v_sz_boxed_677_ = lean_unbox_usize(v_sz_674_);
lean_dec(v_sz_674_);
v_i_boxed_678_ = lean_unbox_usize(v_i_675_);
lean_dec(v_i_675_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleHeader_fromJson_spec__0_spec__0_spec__1(v_sz_boxed_677_, v_i_boxed_678_, v_bs_676_);
v_res_679_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_679_, 0, _res.v0);
}
return v_res_679_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleHeader_fromJson_spec__0_spec__0(lean_object* v_x_682_){
_start:
{
if (lean_obj_tag(v_x_682_) == 4)
{
lean_object* v_elems_683_; size_t v_sz_684_; size_t v___x_685_; 
v_elems_683_ = lean_ctor_get(v_x_682_, 0);
lean_inc_ref(v_elems_683_);
lean_dec_ref_known(v_x_682_, 1);
v_sz_684_ = lean_array_size(v_elems_683_);
v___x_685_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleHeader_fromJson_spec__0_spec__0_spec__1(v_sz_684_, v___x_685_, v_elems_683_);
}
else
{
lean_object* v___x_688_; lean_object* v___x_689_; lean_object* v___x_690_; lean_object* v___x_691_; lean_object* v___x_692_; lean_object* v___x_693_; uint8_t v_tag_694_; 
v___x_688_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleHeader_fromJson_spec__0_spec__0___closed__0));
v___x_689_ = lean_unsigned_to_nat(80u);
v___x_690_ = l_Lean_Json_pretty(v_x_682_, v___x_689_);
v___x_691_ = lean_string_append(v___x_688_, v___x_690_);
lean_dec_ref(v___x_690_);
v___x_692_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleHeader_fromJson_spec__0_spec__0___closed__1));
v___x_693_ = lean_string_append(v___x_691_, v___x_692_);
v_tag_694_ = 0;
struct lean_results_1 _res = {v___x_693_, v_tag_694_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleHeader_fromJson_spec__0_spec__0___boxed(lean_object* v_x_695_){
_start:
{
lean_object* v_res_696_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleHeader_fromJson_spec__0_spec__0(v_x_695_);
v_res_696_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_696_, 0, _res.v0);
}
return v_res_696_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleHeader_fromJson_spec__0(lean_object* v_j_697_, lean_object* v_k_698_){
_start:
{
lean_object* v___x_699_; 
v___x_699_ = l_Lean_Json_getObjValD(v_j_697_, v_k_698_);
return l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleHeader_fromJson_spec__0_spec__0(v___x_699_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleHeader_fromJson_spec__0___boxed(lean_object* v_j_702_, lean_object* v_k_703_){
_start:
{
lean_object* v_res_704_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleHeader_fromJson_spec__0(v_j_702_, v_k_703_);
v_res_704_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_704_, 0, _res.v0);
}
lean_dec_ref(v_k_703_);
lean_dec(v_j_702_);
return v_res_704_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleHeader_fromJson___closed__2(void){
_start:
{
uint8_t v___x_709_; lean_object* v___x_710_; lean_object* v___x_711_; 
v___x_709_ = 1;
v___x_710_ = ((lean_object*)(l_Lean_instFromJsonModuleHeader_fromJson___closed__1));
v___x_711_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_710_, v___x_709_);
return v___x_711_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleHeader_fromJson___closed__3(void){
_start:
{
lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___x_714_; 
v___x_712_ = ((lean_object*)(l_Lean_instFromJsonImport_fromJson___closed__4));
v___x_713_ = lean_obj_once(&l_Lean_instFromJsonModuleHeader_fromJson___closed__2, &l_Lean_instFromJsonModuleHeader_fromJson___closed__2_once, _init_l_Lean_instFromJsonModuleHeader_fromJson___closed__2);
v___x_714_ = lean_string_append(v___x_713_, v___x_712_);
return v___x_714_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleHeader_fromJson___closed__5(void){
_start:
{
uint8_t v___x_717_; lean_object* v___x_718_; lean_object* v___x_719_; 
v___x_717_ = 1;
v___x_718_ = ((lean_object*)(l_Lean_instFromJsonModuleHeader_fromJson___closed__4));
v___x_719_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_718_, v___x_717_);
return v___x_719_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleHeader_fromJson___closed__6(void){
_start:
{
lean_object* v___x_720_; lean_object* v___x_721_; lean_object* v___x_722_; 
v___x_720_ = lean_obj_once(&l_Lean_instFromJsonModuleHeader_fromJson___closed__5, &l_Lean_instFromJsonModuleHeader_fromJson___closed__5_once, _init_l_Lean_instFromJsonModuleHeader_fromJson___closed__5);
v___x_721_ = lean_obj_once(&l_Lean_instFromJsonModuleHeader_fromJson___closed__3, &l_Lean_instFromJsonModuleHeader_fromJson___closed__3_once, _init_l_Lean_instFromJsonModuleHeader_fromJson___closed__3);
v___x_722_ = lean_string_append(v___x_721_, v___x_720_);
return v___x_722_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleHeader_fromJson___closed__7(void){
_start:
{
lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; 
v___x_723_ = ((lean_object*)(l_Lean_instFromJsonImport_fromJson___closed__9));
v___x_724_ = lean_obj_once(&l_Lean_instFromJsonModuleHeader_fromJson___closed__6, &l_Lean_instFromJsonModuleHeader_fromJson___closed__6_once, _init_l_Lean_instFromJsonModuleHeader_fromJson___closed__6);
v___x_725_ = lean_string_append(v___x_724_, v___x_723_);
return v___x_725_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleHeader_fromJson___closed__9(void){
_start:
{
uint8_t v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; 
v___x_728_ = 1;
v___x_729_ = ((lean_object*)(l_Lean_instFromJsonModuleHeader_fromJson___closed__8));
v___x_730_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_729_, v___x_728_);
return v___x_730_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleHeader_fromJson___closed__10(void){
_start:
{
lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; 
v___x_731_ = lean_obj_once(&l_Lean_instFromJsonModuleHeader_fromJson___closed__9, &l_Lean_instFromJsonModuleHeader_fromJson___closed__9_once, _init_l_Lean_instFromJsonModuleHeader_fromJson___closed__9);
v___x_732_ = lean_obj_once(&l_Lean_instFromJsonModuleHeader_fromJson___closed__3, &l_Lean_instFromJsonModuleHeader_fromJson___closed__3_once, _init_l_Lean_instFromJsonModuleHeader_fromJson___closed__3);
v___x_733_ = lean_string_append(v___x_732_, v___x_731_);
return v___x_733_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleHeader_fromJson___closed__11(void){
_start:
{
lean_object* v___x_734_; lean_object* v___x_735_; lean_object* v___x_736_; 
v___x_734_ = ((lean_object*)(l_Lean_instFromJsonImport_fromJson___closed__9));
v___x_735_ = lean_obj_once(&l_Lean_instFromJsonModuleHeader_fromJson___closed__10, &l_Lean_instFromJsonModuleHeader_fromJson___closed__10_once, _init_l_Lean_instFromJsonModuleHeader_fromJson___closed__10);
v___x_736_ = lean_string_append(v___x_735_, v___x_734_);
return v___x_736_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instFromJsonModuleHeader_fromJson(lean_object* v_json_737_){
_start:
{
lean_object* v___x_738_; lean_object* v___y_739_; uint8_t v___y_740_; 
v___x_738_ = ((lean_object*)(l_Lean_instReprModuleHeader_repr___redArg___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleHeader_fromJson_spec__0(v_json_737_, v___x_738_);
v___y_739_ = _res.v0;
v___y_740_ = _res.v1;
}
if (v___y_740_ == 0)
{
lean_object* v___x_741_; lean_object* v___x_742_; uint8_t v_tag_743_; 
v___x_741_ = lean_obj_once(&l_Lean_instFromJsonModuleHeader_fromJson___closed__7, &l_Lean_instFromJsonModuleHeader_fromJson___closed__7_once, _init_l_Lean_instFromJsonModuleHeader_fromJson___closed__7);
v___x_742_ = lean_string_append(v___x_741_, v___y_739_);
lean_dec(v___y_739_);
v_tag_743_ = 0;
struct lean_results_1 _res = {v___x_742_, v_tag_743_};
return _res;
}
else
{
lean_object* v___x_744_; lean_object* v___y_745_; uint8_t v___y_746_; 
v___x_744_ = ((lean_object*)(l_Lean_instReprModuleHeader_repr___redArg___closed__5));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonImport_fromJson_spec__1(v_json_737_, v___x_744_);
v___y_745_ = _res.v0;
v___y_746_ = _res.v1;
}
if (v___y_746_ == 0)
{
lean_object* v___x_747_; lean_object* v___x_748_; uint8_t v_tag_749_; 
lean_dec(v___y_739_);
v___x_747_ = lean_obj_once(&l_Lean_instFromJsonModuleHeader_fromJson___closed__11, &l_Lean_instFromJsonModuleHeader_fromJson___closed__11_once, _init_l_Lean_instFromJsonModuleHeader_fromJson___closed__11);
v___x_748_ = lean_string_append(v___x_747_, v___y_745_);
lean_dec(v___y_745_);
v_tag_749_ = 0;
struct lean_results_1 _res = {v___x_748_, v_tag_749_};
return _res;
}
else
{
lean_object* v___x_750_; uint8_t v___x_751_; uint8_t v_tag_752_; 
v___x_750_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_750_, 0, v___y_739_);
v___x_751_ = lean_unbox(v___y_745_);
lean_dec(v___y_745_);
lean_ctor_set_uint8(v___x_750_, sizeof(void*)*1, v___x_751_);
v_tag_752_ = 1;
struct lean_results_1 _res = {v___x_750_, v_tag_752_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instFromJsonModuleHeader_fromJson___boxed(lean_object* v_json_753_){
_start:
{
lean_object* v_res_754_; 
{
struct lean_results_1 _res = l_Lean_instFromJsonModuleHeader_fromJson(v_json_753_);
v_res_754_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_754_, 0, _res.v0);
}
lean_dec(v_json_753_);
return v_res_754_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0_spec__0_spec__1___lam__0(lean_object* v___y_760_){
_start:
{
lean_object* v___x_761_; lean_object* v___x_762_; lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v___x_766_; 
v___x_761_ = lean_unsigned_to_nat(0u);
v___x_762_ = ((lean_object*)(l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0_spec__0_spec__1___lam__0___closed__1));
v___x_763_ = l_String_quote(v___y_760_);
v___x_764_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_764_, 0, v___x_763_);
v___x_765_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_765_, 0, v___x_762_);
lean_ctor_set(v___x_765_, 1, v___x_764_);
v___x_766_ = l_Repr_addAppParen(v___x_765_, v___x_761_);
return v___x_766_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0_spec__0_spec__1_spec__2_spec__4(lean_object* v_x_767_, lean_object* v_x_768_, lean_object* v_x_769_){
_start:
{
if (!lean_is_scalar(v_x_769_))
{
lean_object* v_head_770_; lean_object* v_tail_771_; lean_object* v___x_773_; uint8_t v_isShared_774_; uint8_t v_isSharedCheck_786_; 
v_head_770_ = lean_ctor_get(v_x_769_, 0);
v_tail_771_ = lean_ctor_get(v_x_769_, 1);
v_isSharedCheck_786_ = !lean_is_exclusive(v_x_769_);
if (v_isSharedCheck_786_ == 0)
{
v___x_773_ = v_x_769_;
v_isShared_774_ = v_isSharedCheck_786_;
goto v_resetjp_772_;
}
else
{
lean_inc(v_tail_771_);
lean_inc(v_head_770_);
lean_dec(v_x_769_);
v___x_773_ = lean_box(0);
v_isShared_774_ = v_isSharedCheck_786_;
goto v_resetjp_772_;
}
v_resetjp_772_:
{
lean_object* v___x_776_; 
lean_inc(v_x_767_);
if (v_isShared_774_ == 0)
{
lean_ctor_set_tag(v___x_773_, 5);
lean_ctor_set(v___x_773_, 1, v_x_767_);
lean_ctor_set(v___x_773_, 0, v_x_768_);
v___x_776_ = v___x_773_;
goto v_reusejp_775_;
}
else
{
lean_object* v_reuseFailAlloc_785_; 
v_reuseFailAlloc_785_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_785_, 0, v_x_768_);
lean_ctor_set(v_reuseFailAlloc_785_, 1, v_x_767_);
v___x_776_ = v_reuseFailAlloc_785_;
goto v_reusejp_775_;
}
v_reusejp_775_:
{
lean_object* v___x_777_; lean_object* v___x_778_; lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; 
v___x_777_ = lean_unsigned_to_nat(0u);
v___x_778_ = ((lean_object*)(l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0_spec__0_spec__1___lam__0___closed__1));
v___x_779_ = l_String_quote(v_head_770_);
v___x_780_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_780_, 0, v___x_779_);
v___x_781_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_781_, 0, v___x_778_);
lean_ctor_set(v___x_781_, 1, v___x_780_);
v___x_782_ = l_Repr_addAppParen(v___x_781_, v___x_777_);
v___x_783_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_783_, 0, v___x_776_);
lean_ctor_set(v___x_783_, 1, v___x_782_);
v_x_768_ = v___x_783_;
v_x_769_ = v_tail_771_;
goto _start;
}
}
}
else
{
lean_dec(v_x_767_);
return v_x_768_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0_spec__0_spec__1_spec__2(lean_object* v_x_787_, lean_object* v_x_788_, lean_object* v_x_789_){
_start:
{
if (!lean_is_scalar(v_x_789_))
{
lean_object* v_head_790_; lean_object* v_tail_791_; lean_object* v___x_793_; uint8_t v_isShared_794_; uint8_t v_isSharedCheck_806_; 
v_head_790_ = lean_ctor_get(v_x_789_, 0);
v_tail_791_ = lean_ctor_get(v_x_789_, 1);
v_isSharedCheck_806_ = !lean_is_exclusive(v_x_789_);
if (v_isSharedCheck_806_ == 0)
{
v___x_793_ = v_x_789_;
v_isShared_794_ = v_isSharedCheck_806_;
goto v_resetjp_792_;
}
else
{
lean_inc(v_tail_791_);
lean_inc(v_head_790_);
lean_dec(v_x_789_);
v___x_793_ = lean_box(0);
v_isShared_794_ = v_isSharedCheck_806_;
goto v_resetjp_792_;
}
v_resetjp_792_:
{
lean_object* v___x_796_; 
lean_inc(v_x_787_);
if (v_isShared_794_ == 0)
{
lean_ctor_set_tag(v___x_793_, 5);
lean_ctor_set(v___x_793_, 1, v_x_787_);
lean_ctor_set(v___x_793_, 0, v_x_788_);
v___x_796_ = v___x_793_;
goto v_reusejp_795_;
}
else
{
lean_object* v_reuseFailAlloc_805_; 
v_reuseFailAlloc_805_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_805_, 0, v_x_788_);
lean_ctor_set(v_reuseFailAlloc_805_, 1, v_x_787_);
v___x_796_ = v_reuseFailAlloc_805_;
goto v_reusejp_795_;
}
v_reusejp_795_:
{
lean_object* v___x_797_; lean_object* v___x_798_; lean_object* v___x_799_; lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v___x_803_; lean_object* v___x_804_; 
v___x_797_ = lean_unsigned_to_nat(0u);
v___x_798_ = ((lean_object*)(l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0_spec__0_spec__1___lam__0___closed__1));
v___x_799_ = l_String_quote(v_head_790_);
v___x_800_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_800_, 0, v___x_799_);
v___x_801_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_801_, 0, v___x_798_);
lean_ctor_set(v___x_801_, 1, v___x_800_);
v___x_802_ = l_Repr_addAppParen(v___x_801_, v___x_797_);
v___x_803_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_803_, 0, v___x_796_);
lean_ctor_set(v___x_803_, 1, v___x_802_);
v___x_804_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0_spec__0_spec__1_spec__2_spec__4(v_x_787_, v___x_803_, v_tail_791_);
return v___x_804_;
}
}
}
else
{
lean_dec(v_x_787_);
return v_x_788_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0_spec__0_spec__1(lean_object* v_x_807_, lean_object* v_x_808_){
_start:
{
if (!lean_is_scalar(v_x_807_))
{
lean_object* v_tail_810_; 
v_tail_810_ = lean_ctor_get(v_x_807_, 1);
if (!lean_is_scalar(v_tail_810_))
{
lean_object* v_head_813_; lean_object* v___x_814_; lean_object* v___x_815_; 
lean_inc_ref(v_tail_810_);
v_head_813_ = lean_ctor_get(v_x_807_, 0);
lean_inc(v_head_813_);
lean_dec_ref_known(v_x_807_, 2);
v___x_814_ = l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0_spec__0_spec__1___lam__0(v_head_813_);
v___x_815_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0_spec__0_spec__1_spec__2(v_x_808_, v___x_814_, v_tail_810_);
return v___x_815_;
}
else
{
lean_object* v_head_811_; lean_object* v___x_812_; 
lean_dec(v_x_808_);
v_head_811_ = lean_ctor_get(v_x_807_, 0);
lean_inc(v_head_811_);
lean_dec_ref_known(v_x_807_, 2);
v___x_812_ = l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0_spec__0_spec__1___lam__0(v_head_811_);
return v___x_812_;
}
}
else
{
lean_object* v___x_809_; 
lean_dec(v_x_808_);
v___x_809_ = lean_box(0);
return v___x_809_;
}
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0_spec__0(lean_object* v_xs_816_){
_start:
{
lean_object* v___x_817_; lean_object* v___x_818_; uint8_t v___x_819_; 
v___x_817_ = lean_array_get_size(v_xs_816_);
v___x_818_ = lean_unsigned_to_nat(0u);
v___x_819_ = lean_nat_dec_eq(v___x_817_, v___x_818_);
if (v___x_819_ == 0)
{
lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___x_828_; lean_object* v___x_829_; 
v___x_820_ = lean_array_to_list(v_xs_816_);
v___x_821_ = ((lean_object*)(l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__1));
v___x_822_ = l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0_spec__0_spec__1(v___x_820_, v___x_821_);
v___x_823_ = lean_obj_once(&l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__4, &l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__4_once, _init_l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__4);
v___x_824_ = ((lean_object*)(l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__5));
v___x_825_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_825_, 0, v___x_824_);
lean_ctor_set(v___x_825_, 1, v___x_822_);
v___x_826_ = ((lean_object*)(l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__6));
v___x_827_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_827_, 0, v___x_825_);
lean_ctor_set(v___x_827_, 1, v___x_826_);
v___x_828_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_828_, 0, v___x_823_);
lean_ctor_set(v___x_828_, 1, v___x_827_);
v___x_829_ = l_Std_Format_fill(v___x_828_);
return v___x_829_;
}
else
{
lean_object* v___x_830_; 
lean_dec_ref(v_xs_816_);
v___x_830_ = ((lean_object*)(l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__8));
return v___x_830_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0_spec__1_spec__3(lean_object* v_x_831_, lean_object* v_x_832_, lean_object* v_x_833_){
_start:
{
if (!lean_is_scalar(v_x_833_))
{
lean_object* v_head_834_; lean_object* v_tail_835_; lean_object* v___x_837_; uint8_t v_isShared_838_; uint8_t v_isSharedCheck_845_; 
v_head_834_ = lean_ctor_get(v_x_833_, 0);
v_tail_835_ = lean_ctor_get(v_x_833_, 1);
v_isSharedCheck_845_ = !lean_is_exclusive(v_x_833_);
if (v_isSharedCheck_845_ == 0)
{
v___x_837_ = v_x_833_;
v_isShared_838_ = v_isSharedCheck_845_;
goto v_resetjp_836_;
}
else
{
lean_inc(v_tail_835_);
lean_inc(v_head_834_);
lean_dec(v_x_833_);
v___x_837_ = lean_box(0);
v_isShared_838_ = v_isSharedCheck_845_;
goto v_resetjp_836_;
}
v_resetjp_836_:
{
lean_object* v___x_840_; 
lean_inc(v_x_831_);
if (v_isShared_838_ == 0)
{
lean_ctor_set_tag(v___x_837_, 5);
lean_ctor_set(v___x_837_, 1, v_x_831_);
lean_ctor_set(v___x_837_, 0, v_x_832_);
v___x_840_ = v___x_837_;
goto v_reusejp_839_;
}
else
{
lean_object* v_reuseFailAlloc_844_; 
v_reuseFailAlloc_844_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_844_, 0, v_x_832_);
lean_ctor_set(v_reuseFailAlloc_844_, 1, v_x_831_);
v___x_840_ = v_reuseFailAlloc_844_;
goto v_reusejp_839_;
}
v_reusejp_839_:
{
lean_object* v___x_841_; lean_object* v___x_842_; 
v___x_841_ = l_Array_repr___at___00Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0_spec__0(v_head_834_);
v___x_842_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_842_, 0, v___x_840_);
lean_ctor_set(v___x_842_, 1, v___x_841_);
v_x_832_ = v___x_842_;
v_x_833_ = v_tail_835_;
goto _start;
}
}
}
else
{
lean_dec(v_x_831_);
return v_x_832_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0_spec__1(lean_object* v_x_846_, lean_object* v_x_847_){
_start:
{
if (!lean_is_scalar(v_x_846_))
{
lean_object* v_tail_849_; 
v_tail_849_ = lean_ctor_get(v_x_846_, 1);
if (!lean_is_scalar(v_tail_849_))
{
lean_object* v_head_852_; lean_object* v___x_853_; lean_object* v___x_854_; 
lean_inc_ref(v_tail_849_);
v_head_852_ = lean_ctor_get(v_x_846_, 0);
lean_inc(v_head_852_);
lean_dec_ref_known(v_x_846_, 2);
v___x_853_ = l_Array_repr___at___00Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0_spec__0(v_head_852_);
v___x_854_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0_spec__1_spec__3(v_x_847_, v___x_853_, v_tail_849_);
return v___x_854_;
}
else
{
lean_object* v_head_850_; lean_object* v___x_851_; 
lean_dec(v_x_847_);
v_head_850_ = lean_ctor_get(v_x_846_, 0);
lean_inc(v_head_850_);
lean_dec_ref_known(v_x_846_, 2);
v___x_851_ = l_Array_repr___at___00Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0_spec__0(v_head_850_);
return v___x_851_;
}
}
else
{
lean_object* v___x_848_; 
lean_dec(v_x_847_);
v___x_848_ = lean_box(0);
return v___x_848_;
}
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0(lean_object* v_xs_855_){
_start:
{
lean_object* v___x_856_; lean_object* v___x_857_; uint8_t v___x_858_; 
v___x_856_ = lean_array_get_size(v_xs_855_);
v___x_857_ = lean_unsigned_to_nat(0u);
v___x_858_ = lean_nat_dec_eq(v___x_856_, v___x_857_);
if (v___x_858_ == 0)
{
lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; lean_object* v___x_865_; lean_object* v___x_866_; lean_object* v___x_867_; lean_object* v___x_868_; 
v___x_859_ = lean_array_to_list(v_xs_855_);
v___x_860_ = ((lean_object*)(l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__1));
v___x_861_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0_spec__1(v___x_859_, v___x_860_);
v___x_862_ = lean_obj_once(&l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__4, &l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__4_once, _init_l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__4);
v___x_863_ = ((lean_object*)(l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__5));
v___x_864_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_864_, 0, v___x_863_);
lean_ctor_set(v___x_864_, 1, v___x_861_);
v___x_865_ = ((lean_object*)(l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__6));
v___x_866_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_866_, 0, v___x_864_);
lean_ctor_set(v___x_866_, 1, v___x_865_);
v___x_867_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_867_, 0, v___x_862_);
lean_ctor_set(v___x_867_, 1, v___x_866_);
v___x_868_ = l_Std_Format_fill(v___x_867_);
return v___x_868_;
}
else
{
lean_object* v___x_869_; 
lean_dec_ref(v_xs_855_);
v___x_869_ = ((lean_object*)(l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__8));
return v___x_869_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instReprImportArtifacts_repr___redArg(lean_object* v_x_879_){
_start:
{
lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___x_882_; lean_object* v___x_883_; uint8_t v___x_884_; lean_object* v___x_885_; lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___x_893_; 
v___x_880_ = ((lean_object*)(l_Lean_instReprImportArtifacts_repr___redArg___closed__3));
v___x_881_ = lean_obj_once(&l_Lean_instReprModuleHeader_repr___redArg___closed__7, &l_Lean_instReprModuleHeader_repr___redArg___closed__7_once, _init_l_Lean_instReprModuleHeader_repr___redArg___closed__7);
v___x_882_ = l_Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0(v_x_879_);
v___x_883_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_883_, 0, v___x_881_);
lean_ctor_set(v___x_883_, 1, v___x_882_);
v___x_884_ = 0;
v___x_885_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_885_, 0, v___x_883_);
lean_ctor_set_uint8(v___x_885_, sizeof(void*)*1, v___x_884_);
v___x_886_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_886_, 0, v___x_880_);
lean_ctor_set(v___x_886_, 1, v___x_885_);
v___x_887_ = lean_obj_once(&l_Lean_instReprImport_repr___redArg___closed__20, &l_Lean_instReprImport_repr___redArg___closed__20_once, _init_l_Lean_instReprImport_repr___redArg___closed__20);
v___x_888_ = ((lean_object*)(l_Lean_instReprImport_repr___redArg___closed__21));
v___x_889_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_889_, 0, v___x_888_);
lean_ctor_set(v___x_889_, 1, v___x_886_);
v___x_890_ = ((lean_object*)(l_Lean_instReprImport_repr___redArg___closed__22));
v___x_891_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_891_, 0, v___x_889_);
lean_ctor_set(v___x_891_, 1, v___x_890_);
v___x_892_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_892_, 0, v___x_887_);
lean_ctor_set(v___x_892_, 1, v___x_891_);
v___x_893_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_893_, 0, v___x_892_);
lean_ctor_set_uint8(v___x_893_, sizeof(void*)*1, v___x_884_);
return v___x_893_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprImportArtifacts_repr(lean_object* v_x_894_, lean_object* v_prec_895_){
_start:
{
lean_object* v___x_896_; 
v___x_896_ = l_Lean_instReprImportArtifacts_repr___redArg(v_x_894_);
return v___x_896_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprImportArtifacts_repr___boxed(lean_object* v_x_897_, lean_object* v_prec_898_){
_start:
{
lean_object* v_res_899_; 
v_res_899_ = l_Lean_instReprImportArtifacts_repr(v_x_897_, v_prec_898_);
lean_dec(v_prec_898_);
return v_res_899_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonImportArtifacts___lam__0(lean_object* v___x_906_, lean_object* v_x_907_){
_start:
{
lean_object* v___x_908_; 
v___x_908_ = l_Lean_Array_toJson___redArg(v___x_906_, v_x_907_);
return v___x_908_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instFromJsonImportArtifacts___lam__0(lean_object* v___x_915_, lean_object* v_x_916_){
_start:
{
lean_object* v___y_917_; uint8_t v___y_918_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___redArg(v___x_915_, v_x_916_);
v___y_917_ = _res.v0;
v___y_918_ = _res.v1;
}
if (v___y_918_ == 0)
{
uint8_t v_tag_919_; 
v_tag_919_ = 0;
struct lean_results_1 _res = {v___y_917_, v_tag_919_};
return _res;
}
else
{
uint8_t v_tag_920_; 
v_tag_920_ = 1;
struct lean_results_1 _res = {v___y_917_, v_tag_920_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instFromJsonImportArtifacts___lam__0___boxed(lean_object* v___x_921_, lean_object* v_x_922_){
_start:
{
lean_object* v_res_923_; 
{
struct lean_results_1 _res = l_Lean_instFromJsonImportArtifacts___lam__0(v___x_921_, v_x_922_);
v_res_923_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_923_, 0, _res.v0);
}
return v_res_923_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportArtifacts_olean_x3f(lean_object* v_arts_930_){
_start:
{
lean_object* v___x_931_; lean_object* v___x_932_; uint8_t v___x_933_; 
v___x_931_ = lean_unsigned_to_nat(0u);
v___x_932_ = lean_array_get_size(v_arts_930_);
v___x_933_ = lean_nat_dec_lt(v___x_931_, v___x_932_);
if (v___x_933_ == 0)
{
lean_object* v___x_934_; 
v___x_934_ = lean_box(0);
return v___x_934_;
}
else
{
lean_object* v___x_935_; lean_object* v___x_936_; uint8_t v___x_937_; 
v___x_935_ = lean_array_fget_borrowed(v_arts_930_, v___x_931_);
v___x_936_ = lean_array_get_size(v___x_935_);
v___x_937_ = lean_nat_dec_lt(v___x_931_, v___x_936_);
if (v___x_937_ == 0)
{
lean_object* v___x_938_; 
v___x_938_ = lean_box(0);
return v___x_938_;
}
else
{
lean_object* v___x_939_; lean_object* v___x_940_; 
v___x_939_ = lean_array_fget_borrowed(v___x_935_, v___x_931_);
lean_inc(v___x_939_);
v___x_940_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_940_, 0, v___x_939_);
return v___x_940_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportArtifacts_olean_x3f___boxed(lean_object* v_arts_941_){
_start:
{
lean_object* v_res_942_; 
v_res_942_ = l_Lean_ImportArtifacts_olean_x3f(v_arts_941_);
lean_dec_ref(v_arts_941_);
return v_res_942_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportArtifacts_oleanServer_x3f(lean_object* v_arts_943_){
_start:
{
lean_object* v___x_944_; lean_object* v___x_945_; uint8_t v___x_946_; 
v___x_944_ = lean_unsigned_to_nat(0u);
v___x_945_ = lean_array_get_size(v_arts_943_);
v___x_946_ = lean_nat_dec_lt(v___x_944_, v___x_945_);
if (v___x_946_ == 0)
{
lean_object* v___x_947_; 
v___x_947_ = lean_box(0);
return v___x_947_;
}
else
{
lean_object* v___x_948_; lean_object* v___x_949_; lean_object* v___x_950_; uint8_t v___x_951_; 
v___x_948_ = lean_array_fget_borrowed(v_arts_943_, v___x_944_);
v___x_949_ = lean_unsigned_to_nat(1u);
v___x_950_ = lean_array_get_size(v___x_948_);
v___x_951_ = lean_nat_dec_lt(v___x_949_, v___x_950_);
if (v___x_951_ == 0)
{
lean_object* v___x_952_; 
v___x_952_ = lean_box(0);
return v___x_952_;
}
else
{
lean_object* v___x_953_; lean_object* v___x_954_; 
v___x_953_ = lean_array_fget_borrowed(v___x_948_, v___x_949_);
lean_inc(v___x_953_);
v___x_954_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_954_, 0, v___x_953_);
return v___x_954_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportArtifacts_oleanServer_x3f___boxed(lean_object* v_arts_955_){
_start:
{
lean_object* v_res_956_; 
v_res_956_ = l_Lean_ImportArtifacts_oleanServer_x3f(v_arts_955_);
lean_dec_ref(v_arts_955_);
return v_res_956_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportArtifacts_oleanPrivate_x3f(lean_object* v_arts_957_){
_start:
{
lean_object* v___x_958_; lean_object* v___x_959_; uint8_t v___x_960_; 
v___x_958_ = lean_unsigned_to_nat(0u);
v___x_959_ = lean_array_get_size(v_arts_957_);
v___x_960_ = lean_nat_dec_lt(v___x_958_, v___x_959_);
if (v___x_960_ == 0)
{
lean_object* v___x_961_; 
v___x_961_ = lean_box(0);
return v___x_961_;
}
else
{
lean_object* v___x_962_; lean_object* v___x_963_; lean_object* v___x_964_; uint8_t v___x_965_; 
v___x_962_ = lean_array_fget_borrowed(v_arts_957_, v___x_958_);
v___x_963_ = lean_unsigned_to_nat(2u);
v___x_964_ = lean_array_get_size(v___x_962_);
v___x_965_ = lean_nat_dec_lt(v___x_963_, v___x_964_);
if (v___x_965_ == 0)
{
lean_object* v___x_966_; 
v___x_966_ = lean_box(0);
return v___x_966_;
}
else
{
lean_object* v___x_967_; lean_object* v___x_968_; 
v___x_967_ = lean_array_fget_borrowed(v___x_962_, v___x_963_);
lean_inc(v___x_967_);
v___x_968_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_968_, 0, v___x_967_);
return v___x_968_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportArtifacts_oleanPrivate_x3f___boxed(lean_object* v_arts_969_){
_start:
{
lean_object* v_res_970_; 
v_res_970_ = l_Lean_ImportArtifacts_oleanPrivate_x3f(v_arts_969_);
lean_dec_ref(v_arts_969_);
return v_res_970_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportArtifacts_irSig_x3f(lean_object* v_arts_971_){
_start:
{
lean_object* v___x_972_; lean_object* v___x_973_; uint8_t v___x_974_; 
v___x_972_ = lean_unsigned_to_nat(1u);
v___x_973_ = lean_array_get_size(v_arts_971_);
v___x_974_ = lean_nat_dec_lt(v___x_972_, v___x_973_);
if (v___x_974_ == 0)
{
lean_object* v___x_975_; 
v___x_975_ = lean_box(0);
return v___x_975_;
}
else
{
lean_object* v___x_976_; lean_object* v___x_977_; lean_object* v___x_978_; uint8_t v___x_979_; 
v___x_976_ = lean_array_fget_borrowed(v_arts_971_, v___x_972_);
v___x_977_ = lean_unsigned_to_nat(0u);
v___x_978_ = lean_array_get_size(v___x_976_);
v___x_979_ = lean_nat_dec_lt(v___x_977_, v___x_978_);
if (v___x_979_ == 0)
{
lean_object* v___x_980_; 
v___x_980_ = lean_box(0);
return v___x_980_;
}
else
{
lean_object* v___x_981_; lean_object* v___x_982_; 
v___x_981_ = lean_array_fget_borrowed(v___x_976_, v___x_977_);
lean_inc(v___x_981_);
v___x_982_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_982_, 0, v___x_981_);
return v___x_982_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportArtifacts_irSig_x3f___boxed(lean_object* v_arts_983_){
_start:
{
lean_object* v_res_984_; 
v_res_984_ = l_Lean_ImportArtifacts_irSig_x3f(v_arts_983_);
lean_dec_ref(v_arts_983_);
return v_res_984_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportArtifacts_ir_x3f(lean_object* v_arts_985_){
_start:
{
lean_object* v___x_986_; lean_object* v___x_987_; uint8_t v___x_988_; 
v___x_986_ = lean_unsigned_to_nat(1u);
v___x_987_ = lean_array_get_size(v_arts_985_);
v___x_988_ = lean_nat_dec_lt(v___x_986_, v___x_987_);
if (v___x_988_ == 0)
{
lean_object* v___x_989_; 
v___x_989_ = lean_box(0);
return v___x_989_;
}
else
{
lean_object* v___x_990_; lean_object* v___x_991_; uint8_t v___x_992_; 
v___x_990_ = lean_array_fget_borrowed(v_arts_985_, v___x_986_);
v___x_991_ = lean_array_get_size(v___x_990_);
v___x_992_ = lean_nat_dec_lt(v___x_986_, v___x_991_);
if (v___x_992_ == 0)
{
lean_object* v___x_993_; 
v___x_993_ = lean_box(0);
return v___x_993_;
}
else
{
lean_object* v___x_994_; lean_object* v___x_995_; 
v___x_994_ = lean_array_fget_borrowed(v___x_990_, v___x_986_);
lean_inc(v___x_994_);
v___x_995_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_995_, 0, v___x_994_);
return v___x_995_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportArtifacts_ir_x3f___boxed(lean_object* v_arts_996_){
_start:
{
lean_object* v_res_997_; 
v_res_997_ = l_Lean_ImportArtifacts_ir_x3f(v_arts_996_);
lean_dec_ref(v_arts_996_);
return v_res_997_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportArtifacts_oleanParts(uint8_t v_inServer_1000_, lean_object* v_arts_1001_){
_start:
{
lean_object* v_fnames_1003_; lean_object* v_fnames_1007_; lean_object* v___x_1008_; 
v_fnames_1007_ = ((lean_object*)(l_Lean_ImportArtifacts_oleanParts___closed__0));
v___x_1008_ = l_Lean_ImportArtifacts_olean_x3f(v_arts_1001_);
if (lean_obj_tag(v___x_1008_) == 1)
{
lean_object* v_val_1009_; lean_object* v_fnames_1010_; lean_object* v___x_1011_; 
v_val_1009_ = lean_ctor_get(v___x_1008_, 0);
lean_inc(v_val_1009_);
lean_dec_ref_known(v___x_1008_, 1);
v_fnames_1010_ = lean_array_push(v_fnames_1007_, v_val_1009_);
v___x_1011_ = l_Lean_ImportArtifacts_oleanServer_x3f(v_arts_1001_);
if (lean_obj_tag(v___x_1011_) == 1)
{
lean_object* v_val_1012_; 
v_val_1012_ = lean_ctor_get(v___x_1011_, 0);
lean_inc(v_val_1012_);
lean_dec_ref_known(v___x_1011_, 1);
if (v_inServer_1000_ == 0)
{
lean_object* v___x_1015_; 
v___x_1015_ = l_Lean_ImportArtifacts_oleanPrivate_x3f(v_arts_1001_);
if (!lean_is_scalar(v___x_1015_))
{
lean_dec_ref_known(v___x_1015_, 1);
goto v___jp_1013_;
}
else
{
lean_dec(v_val_1012_);
v_fnames_1003_ = v_fnames_1010_;
goto v___jp_1002_;
}
}
else
{
goto v___jp_1013_;
}
v___jp_1013_:
{
lean_object* v_fnames_1014_; 
v_fnames_1014_ = lean_array_push(v_fnames_1010_, v_val_1012_);
v_fnames_1003_ = v_fnames_1014_;
goto v___jp_1002_;
}
}
else
{
lean_dec(v___x_1011_);
return v_fnames_1010_;
}
}
else
{
lean_dec(v___x_1008_);
return v_fnames_1007_;
}
v___jp_1002_:
{
lean_object* v___x_1004_; 
v___x_1004_ = l_Lean_ImportArtifacts_oleanPrivate_x3f(v_arts_1001_);
if (lean_obj_tag(v___x_1004_) == 1)
{
lean_object* v_val_1005_; lean_object* v_fnames_1006_; 
v_val_1005_ = lean_ctor_get(v___x_1004_, 0);
lean_inc(v_val_1005_);
lean_dec_ref_known(v___x_1004_, 1);
v_fnames_1006_ = lean_array_push(v_fnames_1003_, v_val_1005_);
return v_fnames_1006_;
}
else
{
lean_dec(v___x_1004_);
return v_fnames_1003_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportArtifacts_oleanParts___boxed(lean_object* v_inServer_1016_, lean_object* v_arts_1017_){
_start:
{
uint8_t v_inServer_boxed_1018_; lean_object* v_res_1019_; 
v_inServer_boxed_1018_ = lean_unbox(v_inServer_1016_);
v_res_1019_ = l_Lean_ImportArtifacts_oleanParts(v_inServer_boxed_1018_, v_arts_1017_);
lean_dec_ref(v_arts_1017_);
return v_res_1019_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportArtifacts_irParts(lean_object* v_arts_1020_){
_start:
{
lean_object* v___x_1021_; lean_object* v___x_1022_; uint8_t v___x_1023_; 
v___x_1021_ = lean_unsigned_to_nat(1u);
v___x_1022_ = lean_array_get_size(v_arts_1020_);
v___x_1023_ = lean_nat_dec_lt(v___x_1021_, v___x_1022_);
if (v___x_1023_ == 0)
{
lean_object* v___x_1024_; 
v___x_1024_ = ((lean_object*)(l_Lean_ImportArtifacts_oleanParts___closed__0));
return v___x_1024_;
}
else
{
lean_object* v___x_1025_; 
v___x_1025_ = lean_array_fget_borrowed(v_arts_1020_, v___x_1021_);
lean_inc(v___x_1025_);
return v___x_1025_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportArtifacts_irParts___boxed(lean_object* v_arts_1026_){
_start:
{
lean_object* v_res_1027_; 
v_res_1027_ = l_Lean_ImportArtifacts_irParts(v_arts_1026_);
lean_dec_ref(v_arts_1026_);
return v_res_1027_;
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_instReprModuleArtifacts_repr_spec__0(lean_object* v_x_1034_, lean_object* v_x_1035_){
_start:
{
if (!lean_is_scalar(v_x_1034_))
{
lean_object* v_val_1037_; lean_object* v___x_1039_; uint8_t v_isShared_1040_; uint8_t v_isSharedCheck_1052_; 
v_val_1037_ = lean_ctor_get(v_x_1034_, 0);
v_isSharedCheck_1052_ = !lean_is_exclusive(v_x_1034_);
if (v_isSharedCheck_1052_ == 0)
{
v___x_1039_ = v_x_1034_;
v_isShared_1040_ = v_isSharedCheck_1052_;
goto v_resetjp_1038_;
}
else
{
lean_inc(v_val_1037_);
lean_dec(v_x_1034_);
v___x_1039_ = lean_box(0);
v_isShared_1040_ = v_isSharedCheck_1052_;
goto v_resetjp_1038_;
}
v_resetjp_1038_:
{
lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; lean_object* v___x_1044_; lean_object* v___x_1046_; 
v___x_1041_ = ((lean_object*)(l_Option_repr___at___00Lean_instReprModuleArtifacts_repr_spec__0___closed__3));
v___x_1042_ = lean_unsigned_to_nat(1024u);
v___x_1043_ = ((lean_object*)(l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0_spec__0_spec__1___lam__0___closed__1));
v___x_1044_ = l_String_quote(v_val_1037_);
if (v_isShared_1040_ == 0)
{
lean_ctor_set_tag(v___x_1039_, 3);
lean_ctor_set(v___x_1039_, 0, v___x_1044_);
v___x_1046_ = v___x_1039_;
goto v_reusejp_1045_;
}
else
{
lean_object* v_reuseFailAlloc_1051_; 
v_reuseFailAlloc_1051_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1051_, 0, v___x_1044_);
v___x_1046_ = v_reuseFailAlloc_1051_;
goto v_reusejp_1045_;
}
v_reusejp_1045_:
{
lean_object* v___x_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; 
v___x_1047_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1047_, 0, v___x_1043_);
lean_ctor_set(v___x_1047_, 1, v___x_1046_);
v___x_1048_ = l_Repr_addAppParen(v___x_1047_, v___x_1042_);
v___x_1049_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1049_, 0, v___x_1041_);
lean_ctor_set(v___x_1049_, 1, v___x_1048_);
v___x_1050_ = l_Repr_addAppParen(v___x_1049_, v_x_1035_);
return v___x_1050_;
}
}
}
else
{
lean_object* v___x_1036_; 
v___x_1036_ = ((lean_object*)(l_Option_repr___at___00Lean_instReprModuleArtifacts_repr_spec__0___closed__1));
return v___x_1036_;
}
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_instReprModuleArtifacts_repr_spec__0___boxed(lean_object* v_x_1053_, lean_object* v_x_1054_){
_start:
{
lean_object* v_res_1055_; 
v_res_1055_ = l_Option_repr___at___00Lean_instReprModuleArtifacts_repr_spec__0(v_x_1053_, v_x_1054_);
lean_dec(v_x_1054_);
return v_res_1055_;
}
}
static lean_object* _init_l_Lean_instReprModuleArtifacts_repr___redArg___closed__4(void){
_start:
{
lean_object* v___x_1065_; lean_object* v___x_1066_; 
v___x_1065_ = lean_unsigned_to_nat(9u);
v___x_1066_ = lean_nat_to_int(v___x_1065_);
return v___x_1066_;
}
}
static lean_object* _init_l_Lean_instReprModuleArtifacts_repr___redArg___closed__9(void){
_start:
{
lean_object* v___x_1073_; lean_object* v___x_1074_; 
v___x_1073_ = lean_unsigned_to_nat(16u);
v___x_1074_ = lean_nat_to_int(v___x_1073_);
return v___x_1074_;
}
}
static lean_object* _init_l_Lean_instReprModuleArtifacts_repr___redArg___closed__12(void){
_start:
{
lean_object* v___x_1078_; lean_object* v___x_1079_; 
v___x_1078_ = lean_unsigned_to_nat(17u);
v___x_1079_ = lean_nat_to_int(v___x_1078_);
return v___x_1079_;
}
}
static lean_object* _init_l_Lean_instReprModuleArtifacts_repr___redArg___closed__19(void){
_start:
{
lean_object* v___x_1089_; lean_object* v___x_1090_; 
v___x_1089_ = lean_unsigned_to_nat(7u);
v___x_1090_ = lean_nat_to_int(v___x_1089_);
return v___x_1090_;
}
}
static lean_object* _init_l_Lean_instReprModuleArtifacts_repr___redArg___closed__22(void){
_start:
{
lean_object* v___x_1094_; lean_object* v___x_1095_; 
v___x_1094_ = lean_unsigned_to_nat(6u);
v___x_1095_ = lean_nat_to_int(v___x_1094_);
return v___x_1095_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprModuleArtifacts_repr___redArg(lean_object* v_x_1099_){
_start:
{
lean_object* v_lean_x3f_1100_; lean_object* v_olean_x3f_1101_; lean_object* v_oleanServer_x3f_1102_; lean_object* v_oleanPrivate_x3f_1103_; lean_object* v_ilean_x3f_1104_; lean_object* v_irSig_x3f_1105_; lean_object* v_ir_x3f_1106_; lean_object* v_c_x3f_1107_; lean_object* v_bc_x3f_1108_; lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; lean_object* v___x_1114_; uint8_t v___x_1115_; lean_object* v___x_1116_; lean_object* v___x_1117_; lean_object* v___x_1118_; lean_object* v___x_1119_; lean_object* v___x_1120_; lean_object* v___x_1121_; lean_object* v___x_1122_; lean_object* v___x_1123_; lean_object* v___x_1124_; lean_object* v___x_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; lean_object* v___x_1135_; lean_object* v___x_1136_; lean_object* v___x_1137_; lean_object* v___x_1138_; lean_object* v___x_1139_; lean_object* v___x_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; lean_object* v___x_1151_; lean_object* v___x_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; lean_object* v___x_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; lean_object* v___x_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; lean_object* v___x_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; lean_object* v___x_1179_; lean_object* v___x_1180_; lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; lean_object* v___x_1184_; lean_object* v___x_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; lean_object* v___x_1191_; lean_object* v___x_1192_; lean_object* v___x_1193_; lean_object* v___x_1194_; lean_object* v___x_1195_; lean_object* v___x_1196_; lean_object* v___x_1197_; lean_object* v___x_1198_; lean_object* v___x_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; 
v_lean_x3f_1100_ = lean_ctor_get(v_x_1099_, 0);
lean_inc(v_lean_x3f_1100_);
v_olean_x3f_1101_ = lean_ctor_get(v_x_1099_, 1);
lean_inc(v_olean_x3f_1101_);
v_oleanServer_x3f_1102_ = lean_ctor_get(v_x_1099_, 2);
lean_inc(v_oleanServer_x3f_1102_);
v_oleanPrivate_x3f_1103_ = lean_ctor_get(v_x_1099_, 3);
lean_inc(v_oleanPrivate_x3f_1103_);
v_ilean_x3f_1104_ = lean_ctor_get(v_x_1099_, 4);
lean_inc(v_ilean_x3f_1104_);
v_irSig_x3f_1105_ = lean_ctor_get(v_x_1099_, 5);
lean_inc(v_irSig_x3f_1105_);
v_ir_x3f_1106_ = lean_ctor_get(v_x_1099_, 6);
lean_inc(v_ir_x3f_1106_);
v_c_x3f_1107_ = lean_ctor_get(v_x_1099_, 7);
lean_inc(v_c_x3f_1107_);
v_bc_x3f_1108_ = lean_ctor_get(v_x_1099_, 8);
lean_inc(v_bc_x3f_1108_);
lean_dec_ref(v_x_1099_);
v___x_1109_ = ((lean_object*)(l_Lean_instReprImport_repr___redArg___closed__5));
v___x_1110_ = ((lean_object*)(l_Lean_instReprModuleArtifacts_repr___redArg___closed__3));
v___x_1111_ = lean_obj_once(&l_Lean_instReprModuleArtifacts_repr___redArg___closed__4, &l_Lean_instReprModuleArtifacts_repr___redArg___closed__4_once, _init_l_Lean_instReprModuleArtifacts_repr___redArg___closed__4);
v___x_1112_ = lean_unsigned_to_nat(0u);
v___x_1113_ = l_Option_repr___at___00Lean_instReprModuleArtifacts_repr_spec__0(v_lean_x3f_1100_, v___x_1112_);
v___x_1114_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1114_, 0, v___x_1111_);
lean_ctor_set(v___x_1114_, 1, v___x_1113_);
v___x_1115_ = 0;
v___x_1116_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1116_, 0, v___x_1114_);
lean_ctor_set_uint8(v___x_1116_, sizeof(void*)*1, v___x_1115_);
v___x_1117_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1117_, 0, v___x_1110_);
lean_ctor_set(v___x_1117_, 1, v___x_1116_);
v___x_1118_ = ((lean_object*)(l_Lean_instReprImport_repr___redArg___closed__9));
v___x_1119_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1119_, 0, v___x_1117_);
lean_ctor_set(v___x_1119_, 1, v___x_1118_);
v___x_1120_ = lean_box(1);
v___x_1121_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1121_, 0, v___x_1119_);
lean_ctor_set(v___x_1121_, 1, v___x_1120_);
v___x_1122_ = ((lean_object*)(l_Lean_instReprModuleArtifacts_repr___redArg___closed__6));
v___x_1123_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1123_, 0, v___x_1121_);
lean_ctor_set(v___x_1123_, 1, v___x_1122_);
v___x_1124_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1124_, 0, v___x_1123_);
lean_ctor_set(v___x_1124_, 1, v___x_1109_);
v___x_1125_ = lean_obj_once(&l_Lean_instReprImport_repr___redArg___closed__7, &l_Lean_instReprImport_repr___redArg___closed__7_once, _init_l_Lean_instReprImport_repr___redArg___closed__7);
v___x_1126_ = l_Option_repr___at___00Lean_instReprModuleArtifacts_repr_spec__0(v_olean_x3f_1101_, v___x_1112_);
v___x_1127_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1127_, 0, v___x_1125_);
lean_ctor_set(v___x_1127_, 1, v___x_1126_);
v___x_1128_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1128_, 0, v___x_1127_);
lean_ctor_set_uint8(v___x_1128_, sizeof(void*)*1, v___x_1115_);
v___x_1129_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1129_, 0, v___x_1124_);
lean_ctor_set(v___x_1129_, 1, v___x_1128_);
v___x_1130_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1130_, 0, v___x_1129_);
lean_ctor_set(v___x_1130_, 1, v___x_1118_);
v___x_1131_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1131_, 0, v___x_1130_);
lean_ctor_set(v___x_1131_, 1, v___x_1120_);
v___x_1132_ = ((lean_object*)(l_Lean_instReprModuleArtifacts_repr___redArg___closed__8));
v___x_1133_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1133_, 0, v___x_1131_);
lean_ctor_set(v___x_1133_, 1, v___x_1132_);
v___x_1134_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1134_, 0, v___x_1133_);
lean_ctor_set(v___x_1134_, 1, v___x_1109_);
v___x_1135_ = lean_obj_once(&l_Lean_instReprModuleArtifacts_repr___redArg___closed__9, &l_Lean_instReprModuleArtifacts_repr___redArg___closed__9_once, _init_l_Lean_instReprModuleArtifacts_repr___redArg___closed__9);
v___x_1136_ = l_Option_repr___at___00Lean_instReprModuleArtifacts_repr_spec__0(v_oleanServer_x3f_1102_, v___x_1112_);
v___x_1137_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1137_, 0, v___x_1135_);
lean_ctor_set(v___x_1137_, 1, v___x_1136_);
v___x_1138_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1138_, 0, v___x_1137_);
lean_ctor_set_uint8(v___x_1138_, sizeof(void*)*1, v___x_1115_);
v___x_1139_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1139_, 0, v___x_1134_);
lean_ctor_set(v___x_1139_, 1, v___x_1138_);
v___x_1140_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1140_, 0, v___x_1139_);
lean_ctor_set(v___x_1140_, 1, v___x_1118_);
v___x_1141_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1141_, 0, v___x_1140_);
lean_ctor_set(v___x_1141_, 1, v___x_1120_);
v___x_1142_ = ((lean_object*)(l_Lean_instReprModuleArtifacts_repr___redArg___closed__11));
v___x_1143_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1143_, 0, v___x_1141_);
lean_ctor_set(v___x_1143_, 1, v___x_1142_);
v___x_1144_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1144_, 0, v___x_1143_);
lean_ctor_set(v___x_1144_, 1, v___x_1109_);
v___x_1145_ = lean_obj_once(&l_Lean_instReprModuleArtifacts_repr___redArg___closed__12, &l_Lean_instReprModuleArtifacts_repr___redArg___closed__12_once, _init_l_Lean_instReprModuleArtifacts_repr___redArg___closed__12);
v___x_1146_ = l_Option_repr___at___00Lean_instReprModuleArtifacts_repr_spec__0(v_oleanPrivate_x3f_1103_, v___x_1112_);
v___x_1147_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1147_, 0, v___x_1145_);
lean_ctor_set(v___x_1147_, 1, v___x_1146_);
v___x_1148_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1148_, 0, v___x_1147_);
lean_ctor_set_uint8(v___x_1148_, sizeof(void*)*1, v___x_1115_);
v___x_1149_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1149_, 0, v___x_1144_);
lean_ctor_set(v___x_1149_, 1, v___x_1148_);
v___x_1150_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1150_, 0, v___x_1149_);
lean_ctor_set(v___x_1150_, 1, v___x_1118_);
v___x_1151_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1151_, 0, v___x_1150_);
lean_ctor_set(v___x_1151_, 1, v___x_1120_);
v___x_1152_ = ((lean_object*)(l_Lean_instReprModuleArtifacts_repr___redArg___closed__14));
v___x_1153_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1153_, 0, v___x_1151_);
lean_ctor_set(v___x_1153_, 1, v___x_1152_);
v___x_1154_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1154_, 0, v___x_1153_);
lean_ctor_set(v___x_1154_, 1, v___x_1109_);
v___x_1155_ = l_Option_repr___at___00Lean_instReprModuleArtifacts_repr_spec__0(v_ilean_x3f_1104_, v___x_1112_);
v___x_1156_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1156_, 0, v___x_1125_);
lean_ctor_set(v___x_1156_, 1, v___x_1155_);
v___x_1157_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1157_, 0, v___x_1156_);
lean_ctor_set_uint8(v___x_1157_, sizeof(void*)*1, v___x_1115_);
v___x_1158_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1158_, 0, v___x_1154_);
lean_ctor_set(v___x_1158_, 1, v___x_1157_);
v___x_1159_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1159_, 0, v___x_1158_);
lean_ctor_set(v___x_1159_, 1, v___x_1118_);
v___x_1160_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1160_, 0, v___x_1159_);
lean_ctor_set(v___x_1160_, 1, v___x_1120_);
v___x_1161_ = ((lean_object*)(l_Lean_instReprModuleArtifacts_repr___redArg___closed__16));
v___x_1162_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1162_, 0, v___x_1160_);
lean_ctor_set(v___x_1162_, 1, v___x_1161_);
v___x_1163_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1163_, 0, v___x_1162_);
lean_ctor_set(v___x_1163_, 1, v___x_1109_);
v___x_1164_ = l_Option_repr___at___00Lean_instReprModuleArtifacts_repr_spec__0(v_irSig_x3f_1105_, v___x_1112_);
v___x_1165_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1165_, 0, v___x_1125_);
lean_ctor_set(v___x_1165_, 1, v___x_1164_);
v___x_1166_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1166_, 0, v___x_1165_);
lean_ctor_set_uint8(v___x_1166_, sizeof(void*)*1, v___x_1115_);
v___x_1167_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1167_, 0, v___x_1163_);
lean_ctor_set(v___x_1167_, 1, v___x_1166_);
v___x_1168_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1168_, 0, v___x_1167_);
lean_ctor_set(v___x_1168_, 1, v___x_1118_);
v___x_1169_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1169_, 0, v___x_1168_);
lean_ctor_set(v___x_1169_, 1, v___x_1120_);
v___x_1170_ = ((lean_object*)(l_Lean_instReprModuleArtifacts_repr___redArg___closed__18));
v___x_1171_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1171_, 0, v___x_1169_);
lean_ctor_set(v___x_1171_, 1, v___x_1170_);
v___x_1172_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1172_, 0, v___x_1171_);
lean_ctor_set(v___x_1172_, 1, v___x_1109_);
v___x_1173_ = lean_obj_once(&l_Lean_instReprModuleArtifacts_repr___redArg___closed__19, &l_Lean_instReprModuleArtifacts_repr___redArg___closed__19_once, _init_l_Lean_instReprModuleArtifacts_repr___redArg___closed__19);
v___x_1174_ = l_Option_repr___at___00Lean_instReprModuleArtifacts_repr_spec__0(v_ir_x3f_1106_, v___x_1112_);
v___x_1175_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1175_, 0, v___x_1173_);
lean_ctor_set(v___x_1175_, 1, v___x_1174_);
v___x_1176_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1176_, 0, v___x_1175_);
lean_ctor_set_uint8(v___x_1176_, sizeof(void*)*1, v___x_1115_);
v___x_1177_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1177_, 0, v___x_1172_);
lean_ctor_set(v___x_1177_, 1, v___x_1176_);
v___x_1178_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1178_, 0, v___x_1177_);
lean_ctor_set(v___x_1178_, 1, v___x_1118_);
v___x_1179_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1179_, 0, v___x_1178_);
lean_ctor_set(v___x_1179_, 1, v___x_1120_);
v___x_1180_ = ((lean_object*)(l_Lean_instReprModuleArtifacts_repr___redArg___closed__21));
v___x_1181_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1181_, 0, v___x_1179_);
lean_ctor_set(v___x_1181_, 1, v___x_1180_);
v___x_1182_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1182_, 0, v___x_1181_);
lean_ctor_set(v___x_1182_, 1, v___x_1109_);
v___x_1183_ = lean_obj_once(&l_Lean_instReprModuleArtifacts_repr___redArg___closed__22, &l_Lean_instReprModuleArtifacts_repr___redArg___closed__22_once, _init_l_Lean_instReprModuleArtifacts_repr___redArg___closed__22);
v___x_1184_ = l_Option_repr___at___00Lean_instReprModuleArtifacts_repr_spec__0(v_c_x3f_1107_, v___x_1112_);
v___x_1185_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1185_, 0, v___x_1183_);
lean_ctor_set(v___x_1185_, 1, v___x_1184_);
v___x_1186_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1186_, 0, v___x_1185_);
lean_ctor_set_uint8(v___x_1186_, sizeof(void*)*1, v___x_1115_);
v___x_1187_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1187_, 0, v___x_1182_);
lean_ctor_set(v___x_1187_, 1, v___x_1186_);
v___x_1188_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1188_, 0, v___x_1187_);
lean_ctor_set(v___x_1188_, 1, v___x_1118_);
v___x_1189_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1189_, 0, v___x_1188_);
lean_ctor_set(v___x_1189_, 1, v___x_1120_);
v___x_1190_ = ((lean_object*)(l_Lean_instReprModuleArtifacts_repr___redArg___closed__24));
v___x_1191_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1191_, 0, v___x_1189_);
lean_ctor_set(v___x_1191_, 1, v___x_1190_);
v___x_1192_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1192_, 0, v___x_1191_);
lean_ctor_set(v___x_1192_, 1, v___x_1109_);
v___x_1193_ = l_Option_repr___at___00Lean_instReprModuleArtifacts_repr_spec__0(v_bc_x3f_1108_, v___x_1112_);
v___x_1194_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1194_, 0, v___x_1173_);
lean_ctor_set(v___x_1194_, 1, v___x_1193_);
v___x_1195_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1195_, 0, v___x_1194_);
lean_ctor_set_uint8(v___x_1195_, sizeof(void*)*1, v___x_1115_);
v___x_1196_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1196_, 0, v___x_1192_);
lean_ctor_set(v___x_1196_, 1, v___x_1195_);
v___x_1197_ = lean_obj_once(&l_Lean_instReprImport_repr___redArg___closed__20, &l_Lean_instReprImport_repr___redArg___closed__20_once, _init_l_Lean_instReprImport_repr___redArg___closed__20);
v___x_1198_ = ((lean_object*)(l_Lean_instReprImport_repr___redArg___closed__21));
v___x_1199_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1199_, 0, v___x_1198_);
lean_ctor_set(v___x_1199_, 1, v___x_1196_);
v___x_1200_ = ((lean_object*)(l_Lean_instReprImport_repr___redArg___closed__22));
v___x_1201_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1201_, 0, v___x_1199_);
lean_ctor_set(v___x_1201_, 1, v___x_1200_);
v___x_1202_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1202_, 0, v___x_1197_);
lean_ctor_set(v___x_1202_, 1, v___x_1201_);
v___x_1203_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1203_, 0, v___x_1202_);
lean_ctor_set_uint8(v___x_1203_, sizeof(void*)*1, v___x_1115_);
return v___x_1203_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprModuleArtifacts_repr(lean_object* v_x_1204_, lean_object* v_prec_1205_){
_start:
{
lean_object* v___x_1206_; 
v___x_1206_ = l_Lean_instReprModuleArtifacts_repr___redArg(v_x_1204_);
return v___x_1206_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprModuleArtifacts_repr___boxed(lean_object* v_x_1207_, lean_object* v_prec_1208_){
_start:
{
lean_object* v_res_1209_; 
v_res_1209_ = l_Lean_instReprModuleArtifacts_repr(v_x_1207_, v_prec_1208_);
lean_dec(v_prec_1208_);
return v_res_1209_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_opt___at___00Lean_instToJsonModuleArtifacts_toJson_spec__0(lean_object* v_k_1216_, lean_object* v_x_1217_){
_start:
{
if (!lean_is_scalar(v_x_1217_))
{
lean_object* v_val_1219_; lean_object* v___x_1221_; uint8_t v_isShared_1222_; uint8_t v_isSharedCheck_1229_; 
v_val_1219_ = lean_ctor_get(v_x_1217_, 0);
v_isSharedCheck_1229_ = !lean_is_exclusive(v_x_1217_);
if (v_isSharedCheck_1229_ == 0)
{
v___x_1221_ = v_x_1217_;
v_isShared_1222_ = v_isSharedCheck_1229_;
goto v_resetjp_1220_;
}
else
{
lean_inc(v_val_1219_);
lean_dec(v_x_1217_);
v___x_1221_ = lean_box(0);
v_isShared_1222_ = v_isSharedCheck_1229_;
goto v_resetjp_1220_;
}
v_resetjp_1220_:
{
lean_object* v___x_1224_; 
if (v_isShared_1222_ == 0)
{
lean_ctor_set_tag(v___x_1221_, 3);
v___x_1224_ = v___x_1221_;
goto v_reusejp_1223_;
}
else
{
lean_object* v_reuseFailAlloc_1228_; 
v_reuseFailAlloc_1228_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1228_, 0, v_val_1219_);
v___x_1224_ = v_reuseFailAlloc_1228_;
goto v_reusejp_1223_;
}
v_reusejp_1223_:
{
lean_object* v___x_1225_; lean_object* v___x_1226_; lean_object* v___x_1227_; 
v___x_1225_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1225_, 0, v_k_1216_);
lean_ctor_set(v___x_1225_, 1, v___x_1224_);
v___x_1226_ = lean_box(0);
v___x_1227_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1227_, 0, v___x_1225_);
lean_ctor_set(v___x_1227_, 1, v___x_1226_);
return v___x_1227_;
}
}
}
else
{
lean_object* v___x_1218_; 
lean_dec_ref(v_k_1216_);
v___x_1218_ = lean_box(0);
return v___x_1218_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonModuleArtifacts_toJson(lean_object* v_x_1239_){
_start:
{
lean_object* v_lean_x3f_1240_; lean_object* v_olean_x3f_1241_; lean_object* v_oleanServer_x3f_1242_; lean_object* v_oleanPrivate_x3f_1243_; lean_object* v_ilean_x3f_1244_; lean_object* v_irSig_x3f_1245_; lean_object* v_ir_x3f_1246_; lean_object* v_c_x3f_1247_; lean_object* v_bc_x3f_1248_; lean_object* v___x_1249_; lean_object* v___x_1250_; lean_object* v___x_1251_; lean_object* v___x_1252_; lean_object* v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v___x_1257_; lean_object* v___x_1258_; lean_object* v___x_1259_; lean_object* v___x_1260_; lean_object* v___x_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; lean_object* v___x_1270_; lean_object* v___x_1271_; lean_object* v___x_1272_; lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; 
v_lean_x3f_1240_ = lean_ctor_get(v_x_1239_, 0);
lean_inc(v_lean_x3f_1240_);
v_olean_x3f_1241_ = lean_ctor_get(v_x_1239_, 1);
lean_inc(v_olean_x3f_1241_);
v_oleanServer_x3f_1242_ = lean_ctor_get(v_x_1239_, 2);
lean_inc(v_oleanServer_x3f_1242_);
v_oleanPrivate_x3f_1243_ = lean_ctor_get(v_x_1239_, 3);
lean_inc(v_oleanPrivate_x3f_1243_);
v_ilean_x3f_1244_ = lean_ctor_get(v_x_1239_, 4);
lean_inc(v_ilean_x3f_1244_);
v_irSig_x3f_1245_ = lean_ctor_get(v_x_1239_, 5);
lean_inc(v_irSig_x3f_1245_);
v_ir_x3f_1246_ = lean_ctor_get(v_x_1239_, 6);
lean_inc(v_ir_x3f_1246_);
v_c_x3f_1247_ = lean_ctor_get(v_x_1239_, 7);
lean_inc(v_c_x3f_1247_);
v_bc_x3f_1248_ = lean_ctor_get(v_x_1239_, 8);
lean_inc(v_bc_x3f_1248_);
lean_dec_ref(v_x_1239_);
v___x_1249_ = ((lean_object*)(l_Lean_instToJsonModuleArtifacts_toJson___closed__0));
v___x_1250_ = l_Lean_Json_opt___at___00Lean_instToJsonModuleArtifacts_toJson_spec__0(v___x_1249_, v_lean_x3f_1240_);
v___x_1251_ = ((lean_object*)(l_Lean_instToJsonModuleArtifacts_toJson___closed__1));
v___x_1252_ = l_Lean_Json_opt___at___00Lean_instToJsonModuleArtifacts_toJson_spec__0(v___x_1251_, v_olean_x3f_1241_);
v___x_1253_ = ((lean_object*)(l_Lean_instToJsonModuleArtifacts_toJson___closed__2));
v___x_1254_ = l_Lean_Json_opt___at___00Lean_instToJsonModuleArtifacts_toJson_spec__0(v___x_1253_, v_oleanServer_x3f_1242_);
v___x_1255_ = ((lean_object*)(l_Lean_instToJsonModuleArtifacts_toJson___closed__3));
v___x_1256_ = l_Lean_Json_opt___at___00Lean_instToJsonModuleArtifacts_toJson_spec__0(v___x_1255_, v_oleanPrivate_x3f_1243_);
v___x_1257_ = ((lean_object*)(l_Lean_instToJsonModuleArtifacts_toJson___closed__4));
v___x_1258_ = l_Lean_Json_opt___at___00Lean_instToJsonModuleArtifacts_toJson_spec__0(v___x_1257_, v_ilean_x3f_1244_);
v___x_1259_ = ((lean_object*)(l_Lean_instToJsonModuleArtifacts_toJson___closed__5));
v___x_1260_ = l_Lean_Json_opt___at___00Lean_instToJsonModuleArtifacts_toJson_spec__0(v___x_1259_, v_irSig_x3f_1245_);
v___x_1261_ = ((lean_object*)(l_Lean_instToJsonModuleArtifacts_toJson___closed__6));
v___x_1262_ = l_Lean_Json_opt___at___00Lean_instToJsonModuleArtifacts_toJson_spec__0(v___x_1261_, v_ir_x3f_1246_);
v___x_1263_ = ((lean_object*)(l_Lean_instToJsonModuleArtifacts_toJson___closed__7));
v___x_1264_ = l_Lean_Json_opt___at___00Lean_instToJsonModuleArtifacts_toJson_spec__0(v___x_1263_, v_c_x3f_1247_);
v___x_1265_ = ((lean_object*)(l_Lean_instToJsonModuleArtifacts_toJson___closed__8));
v___x_1266_ = l_Lean_Json_opt___at___00Lean_instToJsonModuleArtifacts_toJson_spec__0(v___x_1265_, v_bc_x3f_1248_);
v___x_1267_ = lean_box(0);
v___x_1268_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1268_, 0, v___x_1266_);
lean_ctor_set(v___x_1268_, 1, v___x_1267_);
v___x_1269_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1269_, 0, v___x_1264_);
lean_ctor_set(v___x_1269_, 1, v___x_1268_);
v___x_1270_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1270_, 0, v___x_1262_);
lean_ctor_set(v___x_1270_, 1, v___x_1269_);
v___x_1271_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1271_, 0, v___x_1260_);
lean_ctor_set(v___x_1271_, 1, v___x_1270_);
v___x_1272_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1272_, 0, v___x_1258_);
lean_ctor_set(v___x_1272_, 1, v___x_1271_);
v___x_1273_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1273_, 0, v___x_1256_);
lean_ctor_set(v___x_1273_, 1, v___x_1272_);
v___x_1274_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1274_, 0, v___x_1254_);
lean_ctor_set(v___x_1274_, 1, v___x_1273_);
v___x_1275_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1275_, 0, v___x_1252_);
lean_ctor_set(v___x_1275_, 1, v___x_1274_);
v___x_1276_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1276_, 0, v___x_1250_);
lean_ctor_set(v___x_1276_, 1, v___x_1275_);
v___x_1277_ = ((lean_object*)(l_Lean_instToJsonImport_toJson___closed__0));
v___x_1278_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_instToJsonImport_toJson_spec__0(v___x_1276_, v___x_1277_);
v___x_1279_ = l_Lean_Json_mkObj(v___x_1278_);
lean_dec(v___x_1278_);
return v___x_1279_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleArtifacts_fromJson_spec__0_spec__0(lean_object* v_x_1284_){
_start:
{
if (lean_obj_tag(v_x_1284_) == 0)
{
lean_object* v___x_1285_; 
v___x_1285_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleArtifacts_fromJson_spec__0_spec__0___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1285_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1285_);
lean_dec_ref(v___x_1285_);
return _res;
}
else
{
lean_object* v___y_1286_; uint8_t v___y_1287_; 
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v_x_1284_);
v___y_1286_ = _res.v0;
v___y_1287_ = _res.v1;
}
if (v___y_1287_ == 0)
{
uint8_t v_tag_1288_; 
v_tag_1288_ = 0;
struct lean_results_1 _res = {v___y_1286_, v_tag_1288_};
return _res;
}
else
{
lean_object* v___x_1289_; uint8_t v_tag_1290_; 
v___x_1289_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1289_, 0, v___y_1286_);
v_tag_1290_ = 1;
struct lean_results_1 _res = {v___x_1289_, v_tag_1290_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleArtifacts_fromJson_spec__0_spec__0___boxed(lean_object* v_x_1291_){
_start:
{
lean_object* v_res_1292_; 
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleArtifacts_fromJson_spec__0_spec__0(v_x_1291_);
v_res_1292_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1292_, 0, _res.v0);
}
lean_dec(v_x_1291_);
return v_res_1292_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleArtifacts_fromJson_spec__0(lean_object* v_j_1293_, lean_object* v_k_1294_){
_start:
{
lean_object* v___x_1295_; lean_object* v___y_1296_; uint8_t v___y_1297_; 
v___x_1295_ = l_Lean_Json_getObjValD(v_j_1293_, v_k_1294_);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleArtifacts_fromJson_spec__0_spec__0(v___x_1295_);
v___y_1296_ = _res.v0;
v___y_1297_ = _res.v1;
}
lean_dec(v___x_1295_);
struct lean_results_1 _res = {v___y_1296_, v___y_1297_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleArtifacts_fromJson_spec__0___boxed(lean_object* v_j_1298_, lean_object* v_k_1299_){
_start:
{
lean_object* v_res_1300_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleArtifacts_fromJson_spec__0(v_j_1298_, v_k_1299_);
v_res_1300_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1300_, 0, _res.v0);
}
lean_dec_ref(v_k_1299_);
lean_dec(v_j_1298_);
return v_res_1300_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__2(void){
_start:
{
uint8_t v___x_1305_; lean_object* v___x_1306_; lean_object* v___x_1307_; 
v___x_1305_ = 1;
v___x_1306_ = ((lean_object*)(l_Lean_instFromJsonModuleArtifacts_fromJson___closed__1));
v___x_1307_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1306_, v___x_1305_);
return v___x_1307_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__3(void){
_start:
{
lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; 
v___x_1308_ = ((lean_object*)(l_Lean_instFromJsonImport_fromJson___closed__4));
v___x_1309_ = lean_obj_once(&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__2, &l_Lean_instFromJsonModuleArtifacts_fromJson___closed__2_once, _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__2);
v___x_1310_ = lean_string_append(v___x_1309_, v___x_1308_);
return v___x_1310_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__5(void){
_start:
{
uint8_t v___x_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; 
v___x_1313_ = 1;
v___x_1314_ = ((lean_object*)(l_Lean_instFromJsonModuleArtifacts_fromJson___closed__4));
v___x_1315_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1314_, v___x_1313_);
return v___x_1315_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__6(void){
_start:
{
lean_object* v___x_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; 
v___x_1316_ = lean_obj_once(&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__5, &l_Lean_instFromJsonModuleArtifacts_fromJson___closed__5_once, _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__5);
v___x_1317_ = lean_obj_once(&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__3, &l_Lean_instFromJsonModuleArtifacts_fromJson___closed__3_once, _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__3);
v___x_1318_ = lean_string_append(v___x_1317_, v___x_1316_);
return v___x_1318_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__7(void){
_start:
{
lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; 
v___x_1319_ = ((lean_object*)(l_Lean_instFromJsonImport_fromJson___closed__9));
v___x_1320_ = lean_obj_once(&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__6, &l_Lean_instFromJsonModuleArtifacts_fromJson___closed__6_once, _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__6);
v___x_1321_ = lean_string_append(v___x_1320_, v___x_1319_);
return v___x_1321_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__9(void){
_start:
{
uint8_t v___x_1324_; lean_object* v___x_1325_; lean_object* v___x_1326_; 
v___x_1324_ = 1;
v___x_1325_ = ((lean_object*)(l_Lean_instFromJsonModuleArtifacts_fromJson___closed__8));
v___x_1326_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1325_, v___x_1324_);
return v___x_1326_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__10(void){
_start:
{
lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; 
v___x_1327_ = lean_obj_once(&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__9, &l_Lean_instFromJsonModuleArtifacts_fromJson___closed__9_once, _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__9);
v___x_1328_ = lean_obj_once(&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__3, &l_Lean_instFromJsonModuleArtifacts_fromJson___closed__3_once, _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__3);
v___x_1329_ = lean_string_append(v___x_1328_, v___x_1327_);
return v___x_1329_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__11(void){
_start:
{
lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; 
v___x_1330_ = ((lean_object*)(l_Lean_instFromJsonImport_fromJson___closed__9));
v___x_1331_ = lean_obj_once(&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__10, &l_Lean_instFromJsonModuleArtifacts_fromJson___closed__10_once, _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__10);
v___x_1332_ = lean_string_append(v___x_1331_, v___x_1330_);
return v___x_1332_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__13(void){
_start:
{
uint8_t v___x_1335_; lean_object* v___x_1336_; lean_object* v___x_1337_; 
v___x_1335_ = 1;
v___x_1336_ = ((lean_object*)(l_Lean_instFromJsonModuleArtifacts_fromJson___closed__12));
v___x_1337_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1336_, v___x_1335_);
return v___x_1337_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__14(void){
_start:
{
lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; 
v___x_1338_ = lean_obj_once(&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__13, &l_Lean_instFromJsonModuleArtifacts_fromJson___closed__13_once, _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__13);
v___x_1339_ = lean_obj_once(&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__3, &l_Lean_instFromJsonModuleArtifacts_fromJson___closed__3_once, _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__3);
v___x_1340_ = lean_string_append(v___x_1339_, v___x_1338_);
return v___x_1340_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__15(void){
_start:
{
lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; 
v___x_1341_ = ((lean_object*)(l_Lean_instFromJsonImport_fromJson___closed__9));
v___x_1342_ = lean_obj_once(&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__14, &l_Lean_instFromJsonModuleArtifacts_fromJson___closed__14_once, _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__14);
v___x_1343_ = lean_string_append(v___x_1342_, v___x_1341_);
return v___x_1343_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__17(void){
_start:
{
uint8_t v___x_1346_; lean_object* v___x_1347_; lean_object* v___x_1348_; 
v___x_1346_ = 1;
v___x_1347_ = ((lean_object*)(l_Lean_instFromJsonModuleArtifacts_fromJson___closed__16));
v___x_1348_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1347_, v___x_1346_);
return v___x_1348_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__18(void){
_start:
{
lean_object* v___x_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; 
v___x_1349_ = lean_obj_once(&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__17, &l_Lean_instFromJsonModuleArtifacts_fromJson___closed__17_once, _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__17);
v___x_1350_ = lean_obj_once(&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__3, &l_Lean_instFromJsonModuleArtifacts_fromJson___closed__3_once, _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__3);
v___x_1351_ = lean_string_append(v___x_1350_, v___x_1349_);
return v___x_1351_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__19(void){
_start:
{
lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; 
v___x_1352_ = ((lean_object*)(l_Lean_instFromJsonImport_fromJson___closed__9));
v___x_1353_ = lean_obj_once(&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__18, &l_Lean_instFromJsonModuleArtifacts_fromJson___closed__18_once, _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__18);
v___x_1354_ = lean_string_append(v___x_1353_, v___x_1352_);
return v___x_1354_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__21(void){
_start:
{
uint8_t v___x_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; 
v___x_1357_ = 1;
v___x_1358_ = ((lean_object*)(l_Lean_instFromJsonModuleArtifacts_fromJson___closed__20));
v___x_1359_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1358_, v___x_1357_);
return v___x_1359_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__22(void){
_start:
{
lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; 
v___x_1360_ = lean_obj_once(&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__21, &l_Lean_instFromJsonModuleArtifacts_fromJson___closed__21_once, _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__21);
v___x_1361_ = lean_obj_once(&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__3, &l_Lean_instFromJsonModuleArtifacts_fromJson___closed__3_once, _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__3);
v___x_1362_ = lean_string_append(v___x_1361_, v___x_1360_);
return v___x_1362_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__23(void){
_start:
{
lean_object* v___x_1363_; lean_object* v___x_1364_; lean_object* v___x_1365_; 
v___x_1363_ = ((lean_object*)(l_Lean_instFromJsonImport_fromJson___closed__9));
v___x_1364_ = lean_obj_once(&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__22, &l_Lean_instFromJsonModuleArtifacts_fromJson___closed__22_once, _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__22);
v___x_1365_ = lean_string_append(v___x_1364_, v___x_1363_);
return v___x_1365_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__25(void){
_start:
{
uint8_t v___x_1368_; lean_object* v___x_1369_; lean_object* v___x_1370_; 
v___x_1368_ = 1;
v___x_1369_ = ((lean_object*)(l_Lean_instFromJsonModuleArtifacts_fromJson___closed__24));
v___x_1370_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1369_, v___x_1368_);
return v___x_1370_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__26(void){
_start:
{
lean_object* v___x_1371_; lean_object* v___x_1372_; lean_object* v___x_1373_; 
v___x_1371_ = lean_obj_once(&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__25, &l_Lean_instFromJsonModuleArtifacts_fromJson___closed__25_once, _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__25);
v___x_1372_ = lean_obj_once(&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__3, &l_Lean_instFromJsonModuleArtifacts_fromJson___closed__3_once, _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__3);
v___x_1373_ = lean_string_append(v___x_1372_, v___x_1371_);
return v___x_1373_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__27(void){
_start:
{
lean_object* v___x_1374_; lean_object* v___x_1375_; lean_object* v___x_1376_; 
v___x_1374_ = ((lean_object*)(l_Lean_instFromJsonImport_fromJson___closed__9));
v___x_1375_ = lean_obj_once(&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__26, &l_Lean_instFromJsonModuleArtifacts_fromJson___closed__26_once, _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__26);
v___x_1376_ = lean_string_append(v___x_1375_, v___x_1374_);
return v___x_1376_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__29(void){
_start:
{
uint8_t v___x_1379_; lean_object* v___x_1380_; lean_object* v___x_1381_; 
v___x_1379_ = 1;
v___x_1380_ = ((lean_object*)(l_Lean_instFromJsonModuleArtifacts_fromJson___closed__28));
v___x_1381_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1380_, v___x_1379_);
return v___x_1381_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__30(void){
_start:
{
lean_object* v___x_1382_; lean_object* v___x_1383_; lean_object* v___x_1384_; 
v___x_1382_ = lean_obj_once(&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__29, &l_Lean_instFromJsonModuleArtifacts_fromJson___closed__29_once, _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__29);
v___x_1383_ = lean_obj_once(&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__3, &l_Lean_instFromJsonModuleArtifacts_fromJson___closed__3_once, _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__3);
v___x_1384_ = lean_string_append(v___x_1383_, v___x_1382_);
return v___x_1384_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__31(void){
_start:
{
lean_object* v___x_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; 
v___x_1385_ = ((lean_object*)(l_Lean_instFromJsonImport_fromJson___closed__9));
v___x_1386_ = lean_obj_once(&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__30, &l_Lean_instFromJsonModuleArtifacts_fromJson___closed__30_once, _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__30);
v___x_1387_ = lean_string_append(v___x_1386_, v___x_1385_);
return v___x_1387_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__33(void){
_start:
{
uint8_t v___x_1390_; lean_object* v___x_1391_; lean_object* v___x_1392_; 
v___x_1390_ = 1;
v___x_1391_ = ((lean_object*)(l_Lean_instFromJsonModuleArtifacts_fromJson___closed__32));
v___x_1392_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1391_, v___x_1390_);
return v___x_1392_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__34(void){
_start:
{
lean_object* v___x_1393_; lean_object* v___x_1394_; lean_object* v___x_1395_; 
v___x_1393_ = lean_obj_once(&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__33, &l_Lean_instFromJsonModuleArtifacts_fromJson___closed__33_once, _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__33);
v___x_1394_ = lean_obj_once(&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__3, &l_Lean_instFromJsonModuleArtifacts_fromJson___closed__3_once, _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__3);
v___x_1395_ = lean_string_append(v___x_1394_, v___x_1393_);
return v___x_1395_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__35(void){
_start:
{
lean_object* v___x_1396_; lean_object* v___x_1397_; lean_object* v___x_1398_; 
v___x_1396_ = ((lean_object*)(l_Lean_instFromJsonImport_fromJson___closed__9));
v___x_1397_ = lean_obj_once(&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__34, &l_Lean_instFromJsonModuleArtifacts_fromJson___closed__34_once, _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__34);
v___x_1398_ = lean_string_append(v___x_1397_, v___x_1396_);
return v___x_1398_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__37(void){
_start:
{
uint8_t v___x_1401_; lean_object* v___x_1402_; lean_object* v___x_1403_; 
v___x_1401_ = 1;
v___x_1402_ = ((lean_object*)(l_Lean_instFromJsonModuleArtifacts_fromJson___closed__36));
v___x_1403_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1402_, v___x_1401_);
return v___x_1403_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__38(void){
_start:
{
lean_object* v___x_1404_; lean_object* v___x_1405_; lean_object* v___x_1406_; 
v___x_1404_ = lean_obj_once(&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__37, &l_Lean_instFromJsonModuleArtifacts_fromJson___closed__37_once, _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__37);
v___x_1405_ = lean_obj_once(&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__3, &l_Lean_instFromJsonModuleArtifacts_fromJson___closed__3_once, _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__3);
v___x_1406_ = lean_string_append(v___x_1405_, v___x_1404_);
return v___x_1406_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__39(void){
_start:
{
lean_object* v___x_1407_; lean_object* v___x_1408_; lean_object* v___x_1409_; 
v___x_1407_ = ((lean_object*)(l_Lean_instFromJsonImport_fromJson___closed__9));
v___x_1408_ = lean_obj_once(&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__38, &l_Lean_instFromJsonModuleArtifacts_fromJson___closed__38_once, _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__38);
v___x_1409_ = lean_string_append(v___x_1408_, v___x_1407_);
return v___x_1409_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instFromJsonModuleArtifacts_fromJson(lean_object* v_json_1410_){
_start:
{
lean_object* v___x_1411_; lean_object* v___y_1412_; uint8_t v___y_1413_; 
v___x_1411_ = ((lean_object*)(l_Lean_instToJsonModuleArtifacts_toJson___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleArtifacts_fromJson_spec__0(v_json_1410_, v___x_1411_);
v___y_1412_ = _res.v0;
v___y_1413_ = _res.v1;
}
if (v___y_1413_ == 0)
{
lean_object* v___x_1414_; lean_object* v___x_1415_; uint8_t v_tag_1416_; 
v___x_1414_ = lean_obj_once(&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__7, &l_Lean_instFromJsonModuleArtifacts_fromJson___closed__7_once, _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__7);
v___x_1415_ = lean_string_append(v___x_1414_, v___y_1412_);
lean_dec(v___y_1412_);
v_tag_1416_ = 0;
struct lean_results_1 _res = {v___x_1415_, v_tag_1416_};
return _res;
}
else
{
lean_object* v___x_1417_; lean_object* v___y_1418_; uint8_t v___y_1419_; 
v___x_1417_ = ((lean_object*)(l_Lean_instToJsonModuleArtifacts_toJson___closed__1));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleArtifacts_fromJson_spec__0(v_json_1410_, v___x_1417_);
v___y_1418_ = _res.v0;
v___y_1419_ = _res.v1;
}
if (v___y_1419_ == 0)
{
lean_object* v___x_1420_; lean_object* v___x_1421_; uint8_t v_tag_1422_; 
lean_dec(v___y_1412_);
v___x_1420_ = lean_obj_once(&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__11, &l_Lean_instFromJsonModuleArtifacts_fromJson___closed__11_once, _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__11);
v___x_1421_ = lean_string_append(v___x_1420_, v___y_1418_);
lean_dec(v___y_1418_);
v_tag_1422_ = 0;
struct lean_results_1 _res = {v___x_1421_, v_tag_1422_};
return _res;
}
else
{
lean_object* v___x_1423_; lean_object* v___y_1424_; uint8_t v___y_1425_; 
v___x_1423_ = ((lean_object*)(l_Lean_instToJsonModuleArtifacts_toJson___closed__2));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleArtifacts_fromJson_spec__0(v_json_1410_, v___x_1423_);
v___y_1424_ = _res.v0;
v___y_1425_ = _res.v1;
}
if (v___y_1425_ == 0)
{
lean_object* v___x_1426_; lean_object* v___x_1427_; uint8_t v_tag_1428_; 
lean_dec(v___y_1418_);
lean_dec(v___y_1412_);
v___x_1426_ = lean_obj_once(&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__15, &l_Lean_instFromJsonModuleArtifacts_fromJson___closed__15_once, _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__15);
v___x_1427_ = lean_string_append(v___x_1426_, v___y_1424_);
lean_dec(v___y_1424_);
v_tag_1428_ = 0;
struct lean_results_1 _res = {v___x_1427_, v_tag_1428_};
return _res;
}
else
{
lean_object* v___x_1429_; lean_object* v___y_1430_; uint8_t v___y_1431_; 
v___x_1429_ = ((lean_object*)(l_Lean_instToJsonModuleArtifacts_toJson___closed__3));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleArtifacts_fromJson_spec__0(v_json_1410_, v___x_1429_);
v___y_1430_ = _res.v0;
v___y_1431_ = _res.v1;
}
if (v___y_1431_ == 0)
{
lean_object* v___x_1432_; lean_object* v___x_1433_; uint8_t v_tag_1434_; 
lean_dec(v___y_1424_);
lean_dec(v___y_1418_);
lean_dec(v___y_1412_);
v___x_1432_ = lean_obj_once(&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__19, &l_Lean_instFromJsonModuleArtifacts_fromJson___closed__19_once, _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__19);
v___x_1433_ = lean_string_append(v___x_1432_, v___y_1430_);
lean_dec(v___y_1430_);
v_tag_1434_ = 0;
struct lean_results_1 _res = {v___x_1433_, v_tag_1434_};
return _res;
}
else
{
lean_object* v___x_1435_; lean_object* v___y_1436_; uint8_t v___y_1437_; 
v___x_1435_ = ((lean_object*)(l_Lean_instToJsonModuleArtifacts_toJson___closed__4));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleArtifacts_fromJson_spec__0(v_json_1410_, v___x_1435_);
v___y_1436_ = _res.v0;
v___y_1437_ = _res.v1;
}
if (v___y_1437_ == 0)
{
lean_object* v___x_1438_; lean_object* v___x_1439_; uint8_t v_tag_1440_; 
lean_dec(v___y_1430_);
lean_dec(v___y_1424_);
lean_dec(v___y_1418_);
lean_dec(v___y_1412_);
v___x_1438_ = lean_obj_once(&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__23, &l_Lean_instFromJsonModuleArtifacts_fromJson___closed__23_once, _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__23);
v___x_1439_ = lean_string_append(v___x_1438_, v___y_1436_);
lean_dec(v___y_1436_);
v_tag_1440_ = 0;
struct lean_results_1 _res = {v___x_1439_, v_tag_1440_};
return _res;
}
else
{
lean_object* v___x_1441_; lean_object* v___y_1442_; uint8_t v___y_1443_; 
v___x_1441_ = ((lean_object*)(l_Lean_instToJsonModuleArtifacts_toJson___closed__5));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleArtifacts_fromJson_spec__0(v_json_1410_, v___x_1441_);
v___y_1442_ = _res.v0;
v___y_1443_ = _res.v1;
}
if (v___y_1443_ == 0)
{
lean_object* v___x_1444_; lean_object* v___x_1445_; uint8_t v_tag_1446_; 
lean_dec(v___y_1436_);
lean_dec(v___y_1430_);
lean_dec(v___y_1424_);
lean_dec(v___y_1418_);
lean_dec(v___y_1412_);
v___x_1444_ = lean_obj_once(&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__27, &l_Lean_instFromJsonModuleArtifacts_fromJson___closed__27_once, _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__27);
v___x_1445_ = lean_string_append(v___x_1444_, v___y_1442_);
lean_dec(v___y_1442_);
v_tag_1446_ = 0;
struct lean_results_1 _res = {v___x_1445_, v_tag_1446_};
return _res;
}
else
{
lean_object* v___x_1447_; lean_object* v___y_1448_; uint8_t v___y_1449_; 
v___x_1447_ = ((lean_object*)(l_Lean_instToJsonModuleArtifacts_toJson___closed__6));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleArtifacts_fromJson_spec__0(v_json_1410_, v___x_1447_);
v___y_1448_ = _res.v0;
v___y_1449_ = _res.v1;
}
if (v___y_1449_ == 0)
{
lean_object* v___x_1450_; lean_object* v___x_1451_; uint8_t v_tag_1452_; 
lean_dec(v___y_1442_);
lean_dec(v___y_1436_);
lean_dec(v___y_1430_);
lean_dec(v___y_1424_);
lean_dec(v___y_1418_);
lean_dec(v___y_1412_);
v___x_1450_ = lean_obj_once(&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__31, &l_Lean_instFromJsonModuleArtifacts_fromJson___closed__31_once, _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__31);
v___x_1451_ = lean_string_append(v___x_1450_, v___y_1448_);
lean_dec(v___y_1448_);
v_tag_1452_ = 0;
struct lean_results_1 _res = {v___x_1451_, v_tag_1452_};
return _res;
}
else
{
lean_object* v___x_1453_; lean_object* v___y_1454_; uint8_t v___y_1455_; 
v___x_1453_ = ((lean_object*)(l_Lean_instToJsonModuleArtifacts_toJson___closed__7));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleArtifacts_fromJson_spec__0(v_json_1410_, v___x_1453_);
v___y_1454_ = _res.v0;
v___y_1455_ = _res.v1;
}
if (v___y_1455_ == 0)
{
lean_object* v___x_1456_; lean_object* v___x_1457_; uint8_t v_tag_1458_; 
lean_dec(v___y_1448_);
lean_dec(v___y_1442_);
lean_dec(v___y_1436_);
lean_dec(v___y_1430_);
lean_dec(v___y_1424_);
lean_dec(v___y_1418_);
lean_dec(v___y_1412_);
v___x_1456_ = lean_obj_once(&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__35, &l_Lean_instFromJsonModuleArtifacts_fromJson___closed__35_once, _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__35);
v___x_1457_ = lean_string_append(v___x_1456_, v___y_1454_);
lean_dec(v___y_1454_);
v_tag_1458_ = 0;
struct lean_results_1 _res = {v___x_1457_, v_tag_1458_};
return _res;
}
else
{
lean_object* v___x_1459_; lean_object* v___y_1460_; uint8_t v___y_1461_; 
v___x_1459_ = ((lean_object*)(l_Lean_instToJsonModuleArtifacts_toJson___closed__8));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleArtifacts_fromJson_spec__0(v_json_1410_, v___x_1459_);
v___y_1460_ = _res.v0;
v___y_1461_ = _res.v1;
}
if (v___y_1461_ == 0)
{
lean_object* v___x_1462_; lean_object* v___x_1463_; uint8_t v_tag_1464_; 
lean_dec(v___y_1454_);
lean_dec(v___y_1448_);
lean_dec(v___y_1442_);
lean_dec(v___y_1436_);
lean_dec(v___y_1430_);
lean_dec(v___y_1424_);
lean_dec(v___y_1418_);
lean_dec(v___y_1412_);
v___x_1462_ = lean_obj_once(&l_Lean_instFromJsonModuleArtifacts_fromJson___closed__39, &l_Lean_instFromJsonModuleArtifacts_fromJson___closed__39_once, _init_l_Lean_instFromJsonModuleArtifacts_fromJson___closed__39);
v___x_1463_ = lean_string_append(v___x_1462_, v___y_1460_);
lean_dec(v___y_1460_);
v_tag_1464_ = 0;
struct lean_results_1 _res = {v___x_1463_, v_tag_1464_};
return _res;
}
else
{
lean_object* v___x_1465_; uint8_t v_tag_1466_; 
v___x_1465_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_1465_, 0, v___y_1412_);
lean_ctor_set(v___x_1465_, 1, v___y_1418_);
lean_ctor_set(v___x_1465_, 2, v___y_1424_);
lean_ctor_set(v___x_1465_, 3, v___y_1430_);
lean_ctor_set(v___x_1465_, 4, v___y_1436_);
lean_ctor_set(v___x_1465_, 5, v___y_1442_);
lean_ctor_set(v___x_1465_, 6, v___y_1448_);
lean_ctor_set(v___x_1465_, 7, v___y_1454_);
lean_ctor_set(v___x_1465_, 8, v___y_1460_);
v_tag_1466_ = 1;
struct lean_results_1 _res = {v___x_1465_, v_tag_1466_};
return _res;
}
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instFromJsonModuleArtifacts_fromJson___boxed(lean_object* v_json_1467_){
_start:
{
lean_object* v_res_1468_; 
{
struct lean_results_1 _res = l_Lean_instFromJsonModuleArtifacts_fromJson(v_json_1467_);
v_res_1468_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1468_, 0, _res.v0);
}
lean_dec(v_json_1467_);
return v_res_1468_;
}
}
LEAN_EXPORT lean_object* l_Lean_ModuleArtifacts_oleanParts(lean_object* v_arts_1471_){
_start:
{
lean_object* v_olean_x3f_1472_; lean_object* v_oleanServer_x3f_1473_; lean_object* v_oleanPrivate_x3f_1474_; lean_object* v_fnames_1475_; 
v_olean_x3f_1472_ = lean_ctor_get(v_arts_1471_, 1);
lean_inc(v_olean_x3f_1472_);
v_oleanServer_x3f_1473_ = lean_ctor_get(v_arts_1471_, 2);
lean_inc(v_oleanServer_x3f_1473_);
v_oleanPrivate_x3f_1474_ = lean_ctor_get(v_arts_1471_, 3);
lean_inc(v_oleanPrivate_x3f_1474_);
lean_dec_ref(v_arts_1471_);
v_fnames_1475_ = ((lean_object*)(l_Lean_ImportArtifacts_oleanParts___closed__0));
if (lean_obj_tag(v_olean_x3f_1472_) == 1)
{
lean_object* v_val_1476_; lean_object* v_fnames_1477_; 
v_val_1476_ = lean_ctor_get(v_olean_x3f_1472_, 0);
lean_inc(v_val_1476_);
lean_dec_ref_known(v_olean_x3f_1472_, 1);
v_fnames_1477_ = lean_array_push(v_fnames_1475_, v_val_1476_);
if (lean_obj_tag(v_oleanServer_x3f_1473_) == 1)
{
lean_object* v_val_1478_; lean_object* v_fnames_1479_; 
v_val_1478_ = lean_ctor_get(v_oleanServer_x3f_1473_, 0);
lean_inc(v_val_1478_);
lean_dec_ref_known(v_oleanServer_x3f_1473_, 1);
v_fnames_1479_ = lean_array_push(v_fnames_1477_, v_val_1478_);
if (lean_obj_tag(v_oleanPrivate_x3f_1474_) == 1)
{
lean_object* v_val_1480_; lean_object* v_fnames_1481_; 
v_val_1480_ = lean_ctor_get(v_oleanPrivate_x3f_1474_, 0);
lean_inc(v_val_1480_);
lean_dec_ref_known(v_oleanPrivate_x3f_1474_, 1);
v_fnames_1481_ = lean_array_push(v_fnames_1479_, v_val_1480_);
return v_fnames_1481_;
}
else
{
lean_dec(v_oleanPrivate_x3f_1474_);
return v_fnames_1479_;
}
}
else
{
lean_dec(v_oleanPrivate_x3f_1474_);
lean_dec(v_oleanServer_x3f_1473_);
return v_fnames_1477_;
}
}
else
{
lean_dec(v_oleanPrivate_x3f_1474_);
lean_dec(v_oleanServer_x3f_1473_);
lean_dec(v_olean_x3f_1472_);
return v_fnames_1475_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ModuleArtifacts_irParts(lean_object* v_arts_1482_){
_start:
{
lean_object* v_irSig_x3f_1483_; lean_object* v_ir_x3f_1484_; lean_object* v_fnames_1485_; 
v_irSig_x3f_1483_ = lean_ctor_get(v_arts_1482_, 5);
lean_inc(v_irSig_x3f_1483_);
v_ir_x3f_1484_ = lean_ctor_get(v_arts_1482_, 6);
lean_inc(v_ir_x3f_1484_);
lean_dec_ref(v_arts_1482_);
v_fnames_1485_ = ((lean_object*)(l_Lean_ImportArtifacts_oleanParts___closed__0));
if (lean_obj_tag(v_irSig_x3f_1483_) == 1)
{
lean_object* v_val_1486_; lean_object* v_fnames_1487_; 
v_val_1486_ = lean_ctor_get(v_irSig_x3f_1483_, 0);
lean_inc(v_val_1486_);
lean_dec_ref_known(v_irSig_x3f_1483_, 1);
v_fnames_1487_ = lean_array_push(v_fnames_1485_, v_val_1486_);
if (lean_obj_tag(v_ir_x3f_1484_) == 1)
{
lean_object* v_val_1488_; lean_object* v_fnames_1489_; 
v_val_1488_ = lean_ctor_get(v_ir_x3f_1484_, 0);
lean_inc(v_val_1488_);
lean_dec_ref_known(v_ir_x3f_1484_, 1);
v_fnames_1489_ = lean_array_push(v_fnames_1487_, v_val_1488_);
return v_fnames_1489_;
}
else
{
lean_dec(v_ir_x3f_1484_);
return v_fnames_1487_;
}
}
else
{
lean_dec(v_ir_x3f_1484_);
lean_dec(v_irSig_x3f_1483_);
return v_fnames_1485_;
}
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_instReprPlugin_repr_spec__0(lean_object* v_x_1490_, lean_object* v_x_1491_){
_start:
{
if (!lean_is_scalar(v_x_1490_))
{
lean_object* v_val_1493_; lean_object* v___x_1495_; uint8_t v_isShared_1496_; uint8_t v_isSharedCheck_1504_; 
v_val_1493_ = lean_ctor_get(v_x_1490_, 0);
v_isSharedCheck_1504_ = !lean_is_exclusive(v_x_1490_);
if (v_isSharedCheck_1504_ == 0)
{
v___x_1495_ = v_x_1490_;
v_isShared_1496_ = v_isSharedCheck_1504_;
goto v_resetjp_1494_;
}
else
{
lean_inc(v_val_1493_);
lean_dec(v_x_1490_);
v___x_1495_ = lean_box(0);
v_isShared_1496_ = v_isSharedCheck_1504_;
goto v_resetjp_1494_;
}
v_resetjp_1494_:
{
lean_object* v___x_1497_; lean_object* v___x_1498_; lean_object* v___x_1500_; 
v___x_1497_ = ((lean_object*)(l_Option_repr___at___00Lean_instReprModuleArtifacts_repr_spec__0___closed__3));
v___x_1498_ = l_String_quote(v_val_1493_);
if (v_isShared_1496_ == 0)
{
lean_ctor_set_tag(v___x_1495_, 3);
lean_ctor_set(v___x_1495_, 0, v___x_1498_);
v___x_1500_ = v___x_1495_;
goto v_reusejp_1499_;
}
else
{
lean_object* v_reuseFailAlloc_1503_; 
v_reuseFailAlloc_1503_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1503_, 0, v___x_1498_);
v___x_1500_ = v_reuseFailAlloc_1503_;
goto v_reusejp_1499_;
}
v_reusejp_1499_:
{
lean_object* v___x_1501_; lean_object* v___x_1502_; 
v___x_1501_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1501_, 0, v___x_1497_);
lean_ctor_set(v___x_1501_, 1, v___x_1500_);
v___x_1502_ = l_Repr_addAppParen(v___x_1501_, v_x_1491_);
return v___x_1502_;
}
}
}
else
{
lean_object* v___x_1492_; 
v___x_1492_ = ((lean_object*)(l_Option_repr___at___00Lean_instReprModuleArtifacts_repr_spec__0___closed__1));
return v___x_1492_;
}
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_instReprPlugin_repr_spec__0___boxed(lean_object* v_x_1505_, lean_object* v_x_1506_){
_start:
{
lean_object* v_res_1507_; 
v_res_1507_ = l_Option_repr___at___00Lean_instReprPlugin_repr_spec__0(v_x_1505_, v_x_1506_);
lean_dec(v_x_1506_);
return v_res_1507_;
}
}
static lean_object* _init_l_Lean_instReprPlugin_repr___redArg___closed__4(void){
_start:
{
lean_object* v___x_1517_; lean_object* v___x_1518_; 
v___x_1517_ = lean_unsigned_to_nat(8u);
v___x_1518_ = lean_nat_to_int(v___x_1517_);
return v___x_1518_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprPlugin_repr___redArg(lean_object* v_x_1522_){
_start:
{
lean_object* v_path_1523_; lean_object* v_initFn_x3f_1524_; lean_object* v___x_1526_; uint8_t v_isShared_1527_; uint8_t v_isSharedCheck_1562_; 
v_path_1523_ = lean_ctor_get(v_x_1522_, 0);
v_initFn_x3f_1524_ = lean_ctor_get(v_x_1522_, 1);
v_isSharedCheck_1562_ = !lean_is_exclusive(v_x_1522_);
if (v_isSharedCheck_1562_ == 0)
{
v___x_1526_ = v_x_1522_;
v_isShared_1527_ = v_isSharedCheck_1562_;
goto v_resetjp_1525_;
}
else
{
lean_inc(v_initFn_x3f_1524_);
lean_inc(v_path_1523_);
lean_dec(v_x_1522_);
v___x_1526_ = lean_box(0);
v_isShared_1527_ = v_isSharedCheck_1562_;
goto v_resetjp_1525_;
}
v_resetjp_1525_:
{
lean_object* v___x_1528_; lean_object* v___x_1529_; lean_object* v___x_1530_; lean_object* v___x_1531_; lean_object* v___x_1532_; lean_object* v___x_1533_; lean_object* v___x_1534_; lean_object* v___x_1536_; 
v___x_1528_ = ((lean_object*)(l_Lean_instReprImport_repr___redArg___closed__5));
v___x_1529_ = ((lean_object*)(l_Lean_instReprPlugin_repr___redArg___closed__3));
v___x_1530_ = lean_obj_once(&l_Lean_instReprPlugin_repr___redArg___closed__4, &l_Lean_instReprPlugin_repr___redArg___closed__4_once, _init_l_Lean_instReprPlugin_repr___redArg___closed__4);
v___x_1531_ = lean_unsigned_to_nat(0u);
v___x_1532_ = ((lean_object*)(l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0_spec__0_spec__1___lam__0___closed__1));
v___x_1533_ = l_String_quote(v_path_1523_);
v___x_1534_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1534_, 0, v___x_1533_);
if (v_isShared_1527_ == 0)
{
lean_ctor_set_tag(v___x_1526_, 5);
lean_ctor_set(v___x_1526_, 1, v___x_1534_);
lean_ctor_set(v___x_1526_, 0, v___x_1532_);
v___x_1536_ = v___x_1526_;
goto v_reusejp_1535_;
}
else
{
lean_object* v_reuseFailAlloc_1561_; 
v_reuseFailAlloc_1561_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1561_, 0, v___x_1532_);
lean_ctor_set(v_reuseFailAlloc_1561_, 1, v___x_1534_);
v___x_1536_ = v_reuseFailAlloc_1561_;
goto v_reusejp_1535_;
}
v_reusejp_1535_:
{
lean_object* v___x_1537_; lean_object* v___x_1538_; uint8_t v___x_1539_; lean_object* v___x_1540_; lean_object* v___x_1541_; lean_object* v___x_1542_; lean_object* v___x_1543_; lean_object* v___x_1544_; lean_object* v___x_1545_; lean_object* v___x_1546_; lean_object* v___x_1547_; lean_object* v___x_1548_; lean_object* v___x_1549_; lean_object* v___x_1550_; lean_object* v___x_1551_; lean_object* v___x_1552_; lean_object* v___x_1553_; lean_object* v___x_1554_; lean_object* v___x_1555_; lean_object* v___x_1556_; lean_object* v___x_1557_; lean_object* v___x_1558_; lean_object* v___x_1559_; lean_object* v___x_1560_; 
v___x_1537_ = l_Repr_addAppParen(v___x_1536_, v___x_1531_);
v___x_1538_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1538_, 0, v___x_1530_);
lean_ctor_set(v___x_1538_, 1, v___x_1537_);
v___x_1539_ = 0;
v___x_1540_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1540_, 0, v___x_1538_);
lean_ctor_set_uint8(v___x_1540_, sizeof(void*)*1, v___x_1539_);
v___x_1541_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1541_, 0, v___x_1529_);
lean_ctor_set(v___x_1541_, 1, v___x_1540_);
v___x_1542_ = ((lean_object*)(l_Lean_instReprImport_repr___redArg___closed__9));
v___x_1543_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1543_, 0, v___x_1541_);
lean_ctor_set(v___x_1543_, 1, v___x_1542_);
v___x_1544_ = lean_box(1);
v___x_1545_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1545_, 0, v___x_1543_);
lean_ctor_set(v___x_1545_, 1, v___x_1544_);
v___x_1546_ = ((lean_object*)(l_Lean_instReprPlugin_repr___redArg___closed__6));
v___x_1547_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1547_, 0, v___x_1545_);
lean_ctor_set(v___x_1547_, 1, v___x_1546_);
v___x_1548_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1548_, 0, v___x_1547_);
lean_ctor_set(v___x_1548_, 1, v___x_1528_);
v___x_1549_ = lean_obj_once(&l_Lean_instReprModuleHeader_repr___redArg___closed__4, &l_Lean_instReprModuleHeader_repr___redArg___closed__4_once, _init_l_Lean_instReprModuleHeader_repr___redArg___closed__4);
v___x_1550_ = l_Option_repr___at___00Lean_instReprPlugin_repr_spec__0(v_initFn_x3f_1524_, v___x_1531_);
v___x_1551_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1551_, 0, v___x_1549_);
lean_ctor_set(v___x_1551_, 1, v___x_1550_);
v___x_1552_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1552_, 0, v___x_1551_);
lean_ctor_set_uint8(v___x_1552_, sizeof(void*)*1, v___x_1539_);
v___x_1553_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1553_, 0, v___x_1548_);
lean_ctor_set(v___x_1553_, 1, v___x_1552_);
v___x_1554_ = lean_obj_once(&l_Lean_instReprImport_repr___redArg___closed__20, &l_Lean_instReprImport_repr___redArg___closed__20_once, _init_l_Lean_instReprImport_repr___redArg___closed__20);
v___x_1555_ = ((lean_object*)(l_Lean_instReprImport_repr___redArg___closed__21));
v___x_1556_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1556_, 0, v___x_1555_);
lean_ctor_set(v___x_1556_, 1, v___x_1553_);
v___x_1557_ = ((lean_object*)(l_Lean_instReprImport_repr___redArg___closed__22));
v___x_1558_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1558_, 0, v___x_1556_);
lean_ctor_set(v___x_1558_, 1, v___x_1557_);
v___x_1559_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1559_, 0, v___x_1554_);
lean_ctor_set(v___x_1559_, 1, v___x_1558_);
v___x_1560_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1560_, 0, v___x_1559_);
lean_ctor_set_uint8(v___x_1560_, sizeof(void*)*1, v___x_1539_);
return v___x_1560_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instReprPlugin_repr(lean_object* v_x_1563_, lean_object* v_prec_1564_){
_start:
{
lean_object* v___x_1565_; 
v___x_1565_ = l_Lean_instReprPlugin_repr___redArg(v_x_1563_);
return v___x_1565_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprPlugin_repr___boxed(lean_object* v_x_1566_, lean_object* v_prec_1567_){
_start:
{
lean_object* v_res_1568_; 
v_res_1568_ = l_Lean_instReprPlugin_repr(v_x_1566_, v_prec_1567_);
lean_dec(v_prec_1567_);
return v_res_1568_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_opt___at___00Lean_instToJsonPlugin_toJson_spec__0(lean_object* v_k_1571_, lean_object* v_x_1572_){
_start:
{
if (!lean_is_scalar(v_x_1572_))
{
lean_object* v_val_1574_; lean_object* v___x_1576_; uint8_t v_isShared_1577_; uint8_t v_isSharedCheck_1584_; 
v_val_1574_ = lean_ctor_get(v_x_1572_, 0);
v_isSharedCheck_1584_ = !lean_is_exclusive(v_x_1572_);
if (v_isSharedCheck_1584_ == 0)
{
v___x_1576_ = v_x_1572_;
v_isShared_1577_ = v_isSharedCheck_1584_;
goto v_resetjp_1575_;
}
else
{
lean_inc(v_val_1574_);
lean_dec(v_x_1572_);
v___x_1576_ = lean_box(0);
v_isShared_1577_ = v_isSharedCheck_1584_;
goto v_resetjp_1575_;
}
v_resetjp_1575_:
{
lean_object* v___x_1579_; 
if (v_isShared_1577_ == 0)
{
lean_ctor_set_tag(v___x_1576_, 3);
v___x_1579_ = v___x_1576_;
goto v_reusejp_1578_;
}
else
{
lean_object* v_reuseFailAlloc_1583_; 
v_reuseFailAlloc_1583_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1583_, 0, v_val_1574_);
v___x_1579_ = v_reuseFailAlloc_1583_;
goto v_reusejp_1578_;
}
v_reusejp_1578_:
{
lean_object* v___x_1580_; lean_object* v___x_1581_; lean_object* v___x_1582_; 
v___x_1580_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1580_, 0, v_k_1571_);
lean_ctor_set(v___x_1580_, 1, v___x_1579_);
v___x_1581_ = lean_box(0);
v___x_1582_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1582_, 0, v___x_1580_);
lean_ctor_set(v___x_1582_, 1, v___x_1581_);
return v___x_1582_;
}
}
}
else
{
lean_object* v___x_1573_; 
lean_dec_ref(v_k_1571_);
v___x_1573_ = lean_box(0);
return v___x_1573_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonPlugin_toJson(lean_object* v_x_1586_){
_start:
{
lean_object* v_path_1587_; lean_object* v_initFn_x3f_1588_; lean_object* v___x_1590_; uint8_t v_isShared_1591_; uint8_t v_isSharedCheck_1606_; 
v_path_1587_ = lean_ctor_get(v_x_1586_, 0);
v_initFn_x3f_1588_ = lean_ctor_get(v_x_1586_, 1);
v_isSharedCheck_1606_ = !lean_is_exclusive(v_x_1586_);
if (v_isSharedCheck_1606_ == 0)
{
v___x_1590_ = v_x_1586_;
v_isShared_1591_ = v_isSharedCheck_1606_;
goto v_resetjp_1589_;
}
else
{
lean_inc(v_initFn_x3f_1588_);
lean_inc(v_path_1587_);
lean_dec(v_x_1586_);
v___x_1590_ = lean_box(0);
v_isShared_1591_ = v_isSharedCheck_1606_;
goto v_resetjp_1589_;
}
v_resetjp_1589_:
{
lean_object* v___x_1592_; lean_object* v___x_1593_; lean_object* v___x_1595_; 
v___x_1592_ = ((lean_object*)(l_Lean_instReprPlugin_repr___redArg___closed__0));
v___x_1593_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1593_, 0, v_path_1587_);
if (v_isShared_1591_ == 0)
{
lean_ctor_set(v___x_1590_, 1, v___x_1593_);
lean_ctor_set(v___x_1590_, 0, v___x_1592_);
v___x_1595_ = v___x_1590_;
goto v_reusejp_1594_;
}
else
{
lean_object* v_reuseFailAlloc_1605_; 
v_reuseFailAlloc_1605_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1605_, 0, v___x_1592_);
lean_ctor_set(v_reuseFailAlloc_1605_, 1, v___x_1593_);
v___x_1595_ = v_reuseFailAlloc_1605_;
goto v_reusejp_1594_;
}
v_reusejp_1594_:
{
lean_object* v___x_1596_; lean_object* v___x_1597_; lean_object* v___x_1598_; lean_object* v___x_1599_; lean_object* v___x_1600_; lean_object* v___x_1601_; lean_object* v___x_1602_; lean_object* v___x_1603_; lean_object* v___x_1604_; 
v___x_1596_ = lean_box(0);
v___x_1597_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1597_, 0, v___x_1595_);
lean_ctor_set(v___x_1597_, 1, v___x_1596_);
v___x_1598_ = ((lean_object*)(l_Lean_instToJsonPlugin_toJson___closed__0));
v___x_1599_ = l_Lean_Json_opt___at___00Lean_instToJsonPlugin_toJson_spec__0(v___x_1598_, v_initFn_x3f_1588_);
v___x_1600_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1600_, 0, v___x_1599_);
lean_ctor_set(v___x_1600_, 1, v___x_1596_);
v___x_1601_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1601_, 0, v___x_1597_);
lean_ctor_set(v___x_1601_, 1, v___x_1600_);
v___x_1602_ = ((lean_object*)(l_Lean_instToJsonImport_toJson___closed__0));
v___x_1603_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_instToJsonImport_toJson_spec__0(v___x_1601_, v___x_1602_);
v___x_1604_ = l_Lean_Json_mkObj(v___x_1603_);
lean_dec(v___x_1603_);
return v___x_1604_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Plugin_ofFilePath(lean_object* v_path_1609_){
_start:
{
lean_object* v___x_1610_; lean_object* v___x_1611_; 
v___x_1610_ = lean_box(0);
v___x_1611_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1611_, 0, v_path_1609_);
lean_ctor_set(v___x_1611_, 1, v___x_1610_);
return v___x_1611_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Plugin_fromJson_x3f_spec__0(lean_object* v_j_1614_, lean_object* v_k_1615_){
_start:
{
lean_object* v___x_1616_; lean_object* v___y_1617_; uint8_t v___y_1618_; 
v___x_1616_ = l_Lean_Json_getObjValD(v_j_1614_, v_k_1615_);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v___x_1616_);
v___y_1617_ = _res.v0;
v___y_1618_ = _res.v1;
}
lean_dec(v___x_1616_);
if (v___y_1618_ == 0)
{
uint8_t v_tag_1619_; 
v_tag_1619_ = 0;
struct lean_results_1 _res = {v___y_1617_, v_tag_1619_};
return _res;
}
else
{
uint8_t v_tag_1620_; 
v_tag_1620_ = 1;
struct lean_results_1 _res = {v___y_1617_, v_tag_1620_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Plugin_fromJson_x3f_spec__0___boxed(lean_object* v_j_1621_, lean_object* v_k_1622_){
_start:
{
lean_object* v_res_1623_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Plugin_fromJson_x3f_spec__0(v_j_1621_, v_k_1622_);
v_res_1623_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1623_, 0, _res.v0);
}
lean_dec_ref(v_k_1622_);
lean_dec(v_j_1621_);
return v_res_1623_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Plugin_fromJson_x3f_spec__1_spec__1(lean_object* v_x_1624_){
_start:
{
if (lean_obj_tag(v_x_1624_) == 0)
{
lean_object* v___x_1625_; 
v___x_1625_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleArtifacts_fromJson_spec__0_spec__0___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1625_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1625_);
lean_dec_ref(v___x_1625_);
return _res;
}
else
{
lean_object* v___y_1626_; uint8_t v___y_1627_; 
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v_x_1624_);
v___y_1626_ = _res.v0;
v___y_1627_ = _res.v1;
}
if (v___y_1627_ == 0)
{
uint8_t v_tag_1628_; 
v_tag_1628_ = 0;
struct lean_results_1 _res = {v___y_1626_, v_tag_1628_};
return _res;
}
else
{
lean_object* v___x_1629_; uint8_t v_tag_1630_; 
v___x_1629_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1629_, 0, v___y_1626_);
v_tag_1630_ = 1;
struct lean_results_1 _res = {v___x_1629_, v_tag_1630_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Plugin_fromJson_x3f_spec__1_spec__1___boxed(lean_object* v_x_1631_){
_start:
{
lean_object* v_res_1632_; 
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Plugin_fromJson_x3f_spec__1_spec__1(v_x_1631_);
v_res_1632_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1632_, 0, _res.v0);
}
lean_dec(v_x_1631_);
return v_res_1632_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Plugin_fromJson_x3f_spec__1(lean_object* v_j_1633_, lean_object* v_k_1634_){
_start:
{
lean_object* v___x_1635_; lean_object* v___y_1636_; uint8_t v___y_1637_; 
v___x_1635_ = l_Lean_Json_getObjValD(v_j_1633_, v_k_1634_);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Plugin_fromJson_x3f_spec__1_spec__1(v___x_1635_);
v___y_1636_ = _res.v0;
v___y_1637_ = _res.v1;
}
lean_dec(v___x_1635_);
struct lean_results_1 _res = {v___y_1636_, v___y_1637_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Plugin_fromJson_x3f_spec__1___boxed(lean_object* v_j_1638_, lean_object* v_k_1639_){
_start:
{
lean_object* v_res_1640_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Plugin_fromJson_x3f_spec__1(v_j_1638_, v_k_1639_);
v_res_1640_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1640_, 0, _res.v0);
}
lean_dec_ref(v_k_1639_);
lean_dec(v_j_1638_);
return v_res_1640_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Plugin_fromJson_x3f(lean_object* v_data_1644_){
_start:
{
switch(lean_obj_tag(v_data_1644_))
{
case 3:
{
lean_object* v_s_1645_; lean_object* v___x_1646_; uint8_t v_tag_1647_; 
v_s_1645_ = lean_ctor_get(v_data_1644_, 0);
lean_inc_ref(v_s_1645_);
lean_dec_ref_known(v_data_1644_, 1);
v___x_1646_ = l_Lean_Plugin_ofFilePath(v_s_1645_);
v_tag_1647_ = 1;
struct lean_results_1 _res = {v___x_1646_, v_tag_1647_};
return _res;
}
case 5:
{
lean_object* v___x_1648_; lean_object* v___y_1649_; uint8_t v___y_1650_; 
v___x_1648_ = ((lean_object*)(l_Lean_instReprPlugin_repr___redArg___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Plugin_fromJson_x3f_spec__0(v_data_1644_, v___x_1648_);
v___y_1649_ = _res.v0;
v___y_1650_ = _res.v1;
}
if (v___y_1650_ == 0)
{
uint8_t v_tag_1651_; 
lean_dec_ref_known(v_data_1644_, 1);
v_tag_1651_ = 0;
struct lean_results_1 _res = {v___y_1649_, v_tag_1651_};
return _res;
}
else
{
lean_object* v___x_1652_; lean_object* v___y_1653_; uint8_t v___y_1654_; 
v___x_1652_ = ((lean_object*)(l_Lean_instToJsonPlugin_toJson___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Plugin_fromJson_x3f_spec__1(v_data_1644_, v___x_1652_);
v___y_1653_ = _res.v0;
v___y_1654_ = _res.v1;
}
lean_dec_ref_known(v_data_1644_, 1);
if (v___y_1654_ == 0)
{
uint8_t v_tag_1655_; 
lean_dec(v___y_1649_);
v_tag_1655_ = 0;
struct lean_results_1 _res = {v___y_1653_, v_tag_1655_};
return _res;
}
else
{
lean_object* v___x_1656_; uint8_t v_tag_1657_; 
v___x_1656_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1656_, 0, v___y_1649_);
lean_ctor_set(v___x_1656_, 1, v___y_1653_);
v_tag_1657_ = 1;
struct lean_results_1 _res = {v___x_1656_, v_tag_1657_};
return _res;
}
}
}
default: 
{
lean_object* v___x_1658_; 
lean_dec(v_data_1644_);
v___x_1658_ = ((lean_object*)(l_Lean_Plugin_fromJson_x3f___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1658_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1658_);
lean_dec_ref(v___x_1658_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Plugin_fromJson_x3f___boxed(lean_object* v_data_1659_){
_start:
{
lean_object* v_res_1660_; 
{
struct lean_results_1 _res = l_Lean_Plugin_fromJson_x3f(v_data_1659_);
v_res_1660_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1660_, 0, _res.v0);
}
return v_res_1660_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2_spec__3_spec__5(lean_object* v_x_1663_, lean_object* v_x_1664_, lean_object* v_x_1665_){
_start:
{
if (!lean_is_scalar(v_x_1665_))
{
lean_object* v_head_1666_; lean_object* v_tail_1667_; lean_object* v___x_1669_; uint8_t v_isShared_1670_; uint8_t v_isSharedCheck_1676_; 
v_head_1666_ = lean_ctor_get(v_x_1665_, 0);
v_tail_1667_ = lean_ctor_get(v_x_1665_, 1);
v_isSharedCheck_1676_ = !lean_is_exclusive(v_x_1665_);
if (v_isSharedCheck_1676_ == 0)
{
v___x_1669_ = v_x_1665_;
v_isShared_1670_ = v_isSharedCheck_1676_;
goto v_resetjp_1668_;
}
else
{
lean_inc(v_tail_1667_);
lean_inc(v_head_1666_);
lean_dec(v_x_1665_);
v___x_1669_ = lean_box(0);
v_isShared_1670_ = v_isSharedCheck_1676_;
goto v_resetjp_1668_;
}
v_resetjp_1668_:
{
lean_object* v___x_1672_; 
lean_inc(v_x_1663_);
if (v_isShared_1670_ == 0)
{
lean_ctor_set_tag(v___x_1669_, 5);
lean_ctor_set(v___x_1669_, 1, v_x_1663_);
lean_ctor_set(v___x_1669_, 0, v_x_1664_);
v___x_1672_ = v___x_1669_;
goto v_reusejp_1671_;
}
else
{
lean_object* v_reuseFailAlloc_1675_; 
v_reuseFailAlloc_1675_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1675_, 0, v_x_1664_);
lean_ctor_set(v_reuseFailAlloc_1675_, 1, v_x_1663_);
v___x_1672_ = v_reuseFailAlloc_1675_;
goto v_reusejp_1671_;
}
v_reusejp_1671_:
{
lean_object* v___x_1673_; 
v___x_1673_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1673_, 0, v___x_1672_);
lean_ctor_set(v___x_1673_, 1, v_head_1666_);
v_x_1664_ = v___x_1673_;
v_x_1665_ = v_tail_1667_;
goto _start;
}
}
}
else
{
lean_dec(v_x_1663_);
return v_x_1664_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2_spec__3(lean_object* v_x_1677_, lean_object* v_x_1678_){
_start:
{
if (!lean_is_scalar(v_x_1677_))
{
lean_object* v_tail_1680_; 
v_tail_1680_ = lean_ctor_get(v_x_1677_, 1);
if (!lean_is_scalar(v_tail_1680_))
{
lean_object* v_head_1682_; lean_object* v___x_1683_; 
lean_inc_ref(v_tail_1680_);
v_head_1682_ = lean_ctor_get(v_x_1677_, 0);
lean_inc(v_head_1682_);
lean_dec_ref_known(v_x_1677_, 2);
v___x_1683_ = l_List_foldl___at___00Std_Format_joinSep___at___00Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2_spec__3_spec__5(v_x_1678_, v_head_1682_, v_tail_1680_);
return v___x_1683_;
}
else
{
lean_object* v_head_1681_; 
lean_dec(v_x_1678_);
v_head_1681_ = lean_ctor_get(v_x_1677_, 0);
lean_inc(v_head_1681_);
lean_dec_ref_known(v_x_1677_, 2);
return v_head_1681_;
}
}
else
{
lean_object* v___x_1679_; 
lean_dec(v_x_1678_);
v___x_1679_ = lean_box(0);
return v___x_1679_;
}
}
}
static lean_object* _init_l_Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2___redArg___closed__2(void){
_start:
{
lean_object* v___x_1686_; lean_object* v___x_1687_; 
v___x_1686_ = ((lean_object*)(l_Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2___redArg___closed__0));
v___x_1687_ = lean_string_length(v___x_1686_);
return v___x_1687_;
}
}
static lean_object* _init_l_Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2___redArg___closed__3(void){
_start:
{
lean_object* v___x_1688_; lean_object* v___x_1689_; 
v___x_1688_ = lean_obj_once(&l_Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2___redArg___closed__2, &l_Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2___redArg___closed__2_once, _init_l_Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2___redArg___closed__2);
v___x_1689_ = lean_nat_to_int(v___x_1688_);
return v___x_1689_;
}
}
LEAN_EXPORT lean_object* l_Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2___redArg(lean_object* v_x_1694_){
_start:
{
lean_object* v_fst_1695_; lean_object* v_snd_1696_; lean_object* v___x_1698_; uint8_t v_isShared_1699_; uint8_t v_isSharedCheck_1719_; 
v_fst_1695_ = lean_ctor_get(v_x_1694_, 0);
v_snd_1696_ = lean_ctor_get(v_x_1694_, 1);
v_isSharedCheck_1719_ = !lean_is_exclusive(v_x_1694_);
if (v_isSharedCheck_1719_ == 0)
{
v___x_1698_ = v_x_1694_;
v_isShared_1699_ = v_isSharedCheck_1719_;
goto v_resetjp_1697_;
}
else
{
lean_inc(v_snd_1696_);
lean_inc(v_fst_1695_);
lean_dec(v_x_1694_);
v___x_1698_ = lean_box(0);
v_isShared_1699_ = v_isSharedCheck_1719_;
goto v_resetjp_1697_;
}
v_resetjp_1697_:
{
lean_object* v___x_1700_; lean_object* v___x_1701_; lean_object* v___x_1702_; lean_object* v___x_1704_; 
v___x_1700_ = lean_unsigned_to_nat(0u);
v___x_1701_ = l_Lean_Name_reprPrec(v_fst_1695_, v___x_1700_);
v___x_1702_ = lean_box(0);
if (v_isShared_1699_ == 0)
{
lean_ctor_set_tag(v___x_1698_, 1);
lean_ctor_set(v___x_1698_, 1, v___x_1702_);
lean_ctor_set(v___x_1698_, 0, v___x_1701_);
v___x_1704_ = v___x_1698_;
goto v_reusejp_1703_;
}
else
{
lean_object* v_reuseFailAlloc_1718_; 
v_reuseFailAlloc_1718_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1718_, 0, v___x_1701_);
lean_ctor_set(v_reuseFailAlloc_1718_, 1, v___x_1702_);
v___x_1704_ = v_reuseFailAlloc_1718_;
goto v_reusejp_1703_;
}
v_reusejp_1703_:
{
lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; lean_object* v___x_1710_; lean_object* v___x_1711_; lean_object* v___x_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; lean_object* v___x_1715_; uint8_t v___x_1716_; lean_object* v___x_1717_; 
v___x_1705_ = l_Lean_instReprImportArtifacts_repr___redArg(v_snd_1696_);
v___x_1706_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1706_, 0, v___x_1705_);
lean_ctor_set(v___x_1706_, 1, v___x_1704_);
v___x_1707_ = l_List_reverse___redArg(v___x_1706_);
v___x_1708_ = ((lean_object*)(l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__1));
v___x_1709_ = l_Std_Format_joinSep___at___00Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2_spec__3(v___x_1707_, v___x_1708_);
v___x_1710_ = lean_obj_once(&l_Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2___redArg___closed__3, &l_Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2___redArg___closed__3_once, _init_l_Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2___redArg___closed__3);
v___x_1711_ = ((lean_object*)(l_Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2___redArg___closed__4));
v___x_1712_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1712_, 0, v___x_1711_);
lean_ctor_set(v___x_1712_, 1, v___x_1709_);
v___x_1713_ = ((lean_object*)(l_Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2___redArg___closed__5));
v___x_1714_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1714_, 0, v___x_1712_);
lean_ctor_set(v___x_1714_, 1, v___x_1713_);
v___x_1715_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1715_, 0, v___x_1710_);
lean_ctor_set(v___x_1715_, 1, v___x_1714_);
v___x_1716_ = 0;
v___x_1717_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1717_, 0, v___x_1715_);
lean_ctor_set_uint8(v___x_1717_, sizeof(void*)*1, v___x_1716_);
return v___x_1717_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__3_spec__5_spec__8(lean_object* v_x_1720_, lean_object* v_x_1721_, lean_object* v_x_1722_){
_start:
{
if (!lean_is_scalar(v_x_1722_))
{
lean_object* v_head_1723_; lean_object* v_tail_1724_; lean_object* v___x_1726_; uint8_t v_isShared_1727_; uint8_t v_isSharedCheck_1734_; 
v_head_1723_ = lean_ctor_get(v_x_1722_, 0);
v_tail_1724_ = lean_ctor_get(v_x_1722_, 1);
v_isSharedCheck_1734_ = !lean_is_exclusive(v_x_1722_);
if (v_isSharedCheck_1734_ == 0)
{
v___x_1726_ = v_x_1722_;
v_isShared_1727_ = v_isSharedCheck_1734_;
goto v_resetjp_1725_;
}
else
{
lean_inc(v_tail_1724_);
lean_inc(v_head_1723_);
lean_dec(v_x_1722_);
v___x_1726_ = lean_box(0);
v_isShared_1727_ = v_isSharedCheck_1734_;
goto v_resetjp_1725_;
}
v_resetjp_1725_:
{
lean_object* v___x_1729_; 
lean_inc(v_x_1720_);
if (v_isShared_1727_ == 0)
{
lean_ctor_set_tag(v___x_1726_, 5);
lean_ctor_set(v___x_1726_, 1, v_x_1720_);
lean_ctor_set(v___x_1726_, 0, v_x_1721_);
v___x_1729_ = v___x_1726_;
goto v_reusejp_1728_;
}
else
{
lean_object* v_reuseFailAlloc_1733_; 
v_reuseFailAlloc_1733_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1733_, 0, v_x_1721_);
lean_ctor_set(v_reuseFailAlloc_1733_, 1, v_x_1720_);
v___x_1729_ = v_reuseFailAlloc_1733_;
goto v_reusejp_1728_;
}
v_reusejp_1728_:
{
lean_object* v___x_1730_; lean_object* v___x_1731_; 
v___x_1730_ = l_Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2___redArg(v_head_1723_);
v___x_1731_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1731_, 0, v___x_1729_);
lean_ctor_set(v___x_1731_, 1, v___x_1730_);
v_x_1721_ = v___x_1731_;
v_x_1722_ = v_tail_1724_;
goto _start;
}
}
}
else
{
lean_dec(v_x_1720_);
return v_x_1721_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__3_spec__5(lean_object* v_x_1735_, lean_object* v_x_1736_, lean_object* v_x_1737_){
_start:
{
if (!lean_is_scalar(v_x_1737_))
{
lean_object* v_head_1738_; lean_object* v_tail_1739_; lean_object* v___x_1741_; uint8_t v_isShared_1742_; uint8_t v_isSharedCheck_1749_; 
v_head_1738_ = lean_ctor_get(v_x_1737_, 0);
v_tail_1739_ = lean_ctor_get(v_x_1737_, 1);
v_isSharedCheck_1749_ = !lean_is_exclusive(v_x_1737_);
if (v_isSharedCheck_1749_ == 0)
{
v___x_1741_ = v_x_1737_;
v_isShared_1742_ = v_isSharedCheck_1749_;
goto v_resetjp_1740_;
}
else
{
lean_inc(v_tail_1739_);
lean_inc(v_head_1738_);
lean_dec(v_x_1737_);
v___x_1741_ = lean_box(0);
v_isShared_1742_ = v_isSharedCheck_1749_;
goto v_resetjp_1740_;
}
v_resetjp_1740_:
{
lean_object* v___x_1744_; 
lean_inc(v_x_1735_);
if (v_isShared_1742_ == 0)
{
lean_ctor_set_tag(v___x_1741_, 5);
lean_ctor_set(v___x_1741_, 1, v_x_1735_);
lean_ctor_set(v___x_1741_, 0, v_x_1736_);
v___x_1744_ = v___x_1741_;
goto v_reusejp_1743_;
}
else
{
lean_object* v_reuseFailAlloc_1748_; 
v_reuseFailAlloc_1748_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1748_, 0, v_x_1736_);
lean_ctor_set(v_reuseFailAlloc_1748_, 1, v_x_1735_);
v___x_1744_ = v_reuseFailAlloc_1748_;
goto v_reusejp_1743_;
}
v_reusejp_1743_:
{
lean_object* v___x_1745_; lean_object* v___x_1746_; lean_object* v___x_1747_; 
v___x_1745_ = l_Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2___redArg(v_head_1738_);
v___x_1746_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1746_, 0, v___x_1744_);
lean_ctor_set(v___x_1746_, 1, v___x_1745_);
v___x_1747_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__3_spec__5_spec__8(v_x_1735_, v___x_1746_, v_tail_1739_);
return v___x_1747_;
}
}
}
else
{
lean_dec(v_x_1735_);
return v_x_1736_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__3(lean_object* v_x_1750_, lean_object* v_x_1751_){
_start:
{
if (!lean_is_scalar(v_x_1750_))
{
lean_object* v_tail_1753_; 
v_tail_1753_ = lean_ctor_get(v_x_1750_, 1);
if (!lean_is_scalar(v_tail_1753_))
{
lean_object* v_head_1756_; lean_object* v___x_1757_; lean_object* v___x_1758_; 
lean_inc_ref(v_tail_1753_);
v_head_1756_ = lean_ctor_get(v_x_1750_, 0);
lean_inc(v_head_1756_);
lean_dec_ref_known(v_x_1750_, 2);
v___x_1757_ = l_Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2___redArg(v_head_1756_);
v___x_1758_ = l_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__3_spec__5(v_x_1751_, v___x_1757_, v_tail_1753_);
return v___x_1758_;
}
else
{
lean_object* v_head_1754_; lean_object* v___x_1755_; 
lean_dec(v_x_1751_);
v_head_1754_ = lean_ctor_get(v_x_1750_, 0);
lean_inc(v_head_1754_);
lean_dec_ref_known(v_x_1750_, 2);
v___x_1755_ = l_Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2___redArg(v_head_1754_);
return v___x_1755_;
}
}
else
{
lean_object* v___x_1752_; 
lean_dec(v_x_1751_);
v___x_1752_ = lean_box(0);
return v___x_1752_;
}
}
}
static lean_object* _init_l_List_repr___at___00Lean_instReprModuleSetup_repr_spec__2___redArg___closed__3(void){
_start:
{
lean_object* v___x_1763_; lean_object* v___x_1764_; 
v___x_1763_ = ((lean_object*)(l_List_repr___at___00Lean_instReprModuleSetup_repr_spec__2___redArg___closed__2));
v___x_1764_ = lean_string_length(v___x_1763_);
return v___x_1764_;
}
}
static lean_object* _init_l_List_repr___at___00Lean_instReprModuleSetup_repr_spec__2___redArg___closed__4(void){
_start:
{
lean_object* v___x_1765_; lean_object* v___x_1766_; 
v___x_1765_ = lean_obj_once(&l_List_repr___at___00Lean_instReprModuleSetup_repr_spec__2___redArg___closed__3, &l_List_repr___at___00Lean_instReprModuleSetup_repr_spec__2___redArg___closed__3_once, _init_l_List_repr___at___00Lean_instReprModuleSetup_repr_spec__2___redArg___closed__3);
v___x_1766_ = lean_nat_to_int(v___x_1765_);
return v___x_1766_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_instReprModuleSetup_repr_spec__2___redArg(lean_object* v_a_1769_){
_start:
{
if (!lean_is_scalar(v_a_1769_))
{
lean_object* v___x_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; lean_object* v___x_1777_; lean_object* v___x_1778_; uint8_t v___x_1779_; lean_object* v___x_1780_; 
v___x_1771_ = ((lean_object*)(l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__1));
v___x_1772_ = l_Std_Format_joinSep___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__3(v_a_1769_, v___x_1771_);
v___x_1773_ = lean_obj_once(&l_List_repr___at___00Lean_instReprModuleSetup_repr_spec__2___redArg___closed__4, &l_List_repr___at___00Lean_instReprModuleSetup_repr_spec__2___redArg___closed__4_once, _init_l_List_repr___at___00Lean_instReprModuleSetup_repr_spec__2___redArg___closed__4);
v___x_1774_ = ((lean_object*)(l_List_repr___at___00Lean_instReprModuleSetup_repr_spec__2___redArg___closed__5));
v___x_1775_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1775_, 0, v___x_1774_);
lean_ctor_set(v___x_1775_, 1, v___x_1772_);
v___x_1776_ = ((lean_object*)(l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__6));
v___x_1777_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1777_, 0, v___x_1775_);
lean_ctor_set(v___x_1777_, 1, v___x_1776_);
v___x_1778_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1778_, 0, v___x_1773_);
lean_ctor_set(v___x_1778_, 1, v___x_1777_);
v___x_1779_ = 0;
v___x_1780_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1780_, 0, v___x_1778_);
lean_ctor_set_uint8(v___x_1780_, sizeof(void*)*1, v___x_1779_);
return v___x_1780_;
}
else
{
lean_object* v___x_1770_; 
v___x_1770_ = ((lean_object*)(l_List_repr___at___00Lean_instReprModuleSetup_repr_spec__2___redArg___closed__1));
return v___x_1770_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_instReprModuleSetup_repr_spec__1(lean_object* v_init_1781_, lean_object* v_x_1782_){
_start:
{
if (!lean_is_scalar(v_x_1782_))
{
lean_object* v_k_1783_; lean_object* v_v_1784_; lean_object* v_l_1785_; lean_object* v_r_1786_; lean_object* v___x_1787_; lean_object* v___x_1788_; lean_object* v___x_1789_; 
v_k_1783_ = lean_ctor_get(v_x_1782_, 1);
v_v_1784_ = lean_ctor_get(v_x_1782_, 2);
v_l_1785_ = lean_ctor_get(v_x_1782_, 3);
v_r_1786_ = lean_ctor_get(v_x_1782_, 4);
v___x_1787_ = l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_instReprModuleSetup_repr_spec__1(v_init_1781_, v_r_1786_);
lean_inc(v_v_1784_);
lean_inc(v_k_1783_);
v___x_1788_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1788_, 0, v_k_1783_);
lean_ctor_set(v___x_1788_, 1, v_v_1784_);
v___x_1789_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1789_, 0, v___x_1788_);
lean_ctor_set(v___x_1789_, 1, v___x_1787_);
v_init_1781_ = v___x_1789_;
v_x_1782_ = v_l_1785_;
goto _start;
}
else
{
return v_init_1781_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_instReprModuleSetup_repr_spec__1___boxed(lean_object* v_init_1791_, lean_object* v_x_1792_){
_start:
{
lean_object* v_res_1793_; 
v_res_1793_ = l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_instReprModuleSetup_repr_spec__1(v_init_1791_, v_x_1792_);
lean_dec(v_x_1792_);
return v_res_1793_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_instReprModuleSetup_repr_spec__3_spec__5_spec__8_spec__11(lean_object* v_x_1794_, lean_object* v_x_1795_, lean_object* v_x_1796_){
_start:
{
if (!lean_is_scalar(v_x_1796_))
{
lean_object* v_head_1797_; lean_object* v_tail_1798_; lean_object* v___x_1800_; uint8_t v_isShared_1801_; uint8_t v_isSharedCheck_1808_; 
v_head_1797_ = lean_ctor_get(v_x_1796_, 0);
v_tail_1798_ = lean_ctor_get(v_x_1796_, 1);
v_isSharedCheck_1808_ = !lean_is_exclusive(v_x_1796_);
if (v_isSharedCheck_1808_ == 0)
{
v___x_1800_ = v_x_1796_;
v_isShared_1801_ = v_isSharedCheck_1808_;
goto v_resetjp_1799_;
}
else
{
lean_inc(v_tail_1798_);
lean_inc(v_head_1797_);
lean_dec(v_x_1796_);
v___x_1800_ = lean_box(0);
v_isShared_1801_ = v_isSharedCheck_1808_;
goto v_resetjp_1799_;
}
v_resetjp_1799_:
{
lean_object* v___x_1803_; 
lean_inc(v_x_1794_);
if (v_isShared_1801_ == 0)
{
lean_ctor_set_tag(v___x_1800_, 5);
lean_ctor_set(v___x_1800_, 1, v_x_1794_);
lean_ctor_set(v___x_1800_, 0, v_x_1795_);
v___x_1803_ = v___x_1800_;
goto v_reusejp_1802_;
}
else
{
lean_object* v_reuseFailAlloc_1807_; 
v_reuseFailAlloc_1807_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1807_, 0, v_x_1795_);
lean_ctor_set(v_reuseFailAlloc_1807_, 1, v_x_1794_);
v___x_1803_ = v_reuseFailAlloc_1807_;
goto v_reusejp_1802_;
}
v_reusejp_1802_:
{
lean_object* v___x_1804_; lean_object* v___x_1805_; 
v___x_1804_ = l_Lean_instReprPlugin_repr___redArg(v_head_1797_);
v___x_1805_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1805_, 0, v___x_1803_);
lean_ctor_set(v___x_1805_, 1, v___x_1804_);
v_x_1795_ = v___x_1805_;
v_x_1796_ = v_tail_1798_;
goto _start;
}
}
}
else
{
lean_dec(v_x_1794_);
return v_x_1795_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_instReprModuleSetup_repr_spec__3_spec__5_spec__8(lean_object* v_x_1809_, lean_object* v_x_1810_, lean_object* v_x_1811_){
_start:
{
if (!lean_is_scalar(v_x_1811_))
{
lean_object* v_head_1812_; lean_object* v_tail_1813_; lean_object* v___x_1815_; uint8_t v_isShared_1816_; uint8_t v_isSharedCheck_1823_; 
v_head_1812_ = lean_ctor_get(v_x_1811_, 0);
v_tail_1813_ = lean_ctor_get(v_x_1811_, 1);
v_isSharedCheck_1823_ = !lean_is_exclusive(v_x_1811_);
if (v_isSharedCheck_1823_ == 0)
{
v___x_1815_ = v_x_1811_;
v_isShared_1816_ = v_isSharedCheck_1823_;
goto v_resetjp_1814_;
}
else
{
lean_inc(v_tail_1813_);
lean_inc(v_head_1812_);
lean_dec(v_x_1811_);
v___x_1815_ = lean_box(0);
v_isShared_1816_ = v_isSharedCheck_1823_;
goto v_resetjp_1814_;
}
v_resetjp_1814_:
{
lean_object* v___x_1818_; 
lean_inc(v_x_1809_);
if (v_isShared_1816_ == 0)
{
lean_ctor_set_tag(v___x_1815_, 5);
lean_ctor_set(v___x_1815_, 1, v_x_1809_);
lean_ctor_set(v___x_1815_, 0, v_x_1810_);
v___x_1818_ = v___x_1815_;
goto v_reusejp_1817_;
}
else
{
lean_object* v_reuseFailAlloc_1822_; 
v_reuseFailAlloc_1822_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1822_, 0, v_x_1810_);
lean_ctor_set(v_reuseFailAlloc_1822_, 1, v_x_1809_);
v___x_1818_ = v_reuseFailAlloc_1822_;
goto v_reusejp_1817_;
}
v_reusejp_1817_:
{
lean_object* v___x_1819_; lean_object* v___x_1820_; lean_object* v___x_1821_; 
v___x_1819_ = l_Lean_instReprPlugin_repr___redArg(v_head_1812_);
v___x_1820_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1820_, 0, v___x_1818_);
lean_ctor_set(v___x_1820_, 1, v___x_1819_);
v___x_1821_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_instReprModuleSetup_repr_spec__3_spec__5_spec__8_spec__11(v_x_1809_, v___x_1820_, v_tail_1813_);
return v___x_1821_;
}
}
}
else
{
lean_dec(v_x_1809_);
return v_x_1810_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_instReprModuleSetup_repr_spec__3_spec__5(lean_object* v_x_1824_, lean_object* v_x_1825_){
_start:
{
if (!lean_is_scalar(v_x_1824_))
{
lean_object* v_tail_1827_; 
v_tail_1827_ = lean_ctor_get(v_x_1824_, 1);
if (!lean_is_scalar(v_tail_1827_))
{
lean_object* v_head_1830_; lean_object* v___x_1831_; lean_object* v___x_1832_; 
lean_inc_ref(v_tail_1827_);
v_head_1830_ = lean_ctor_get(v_x_1824_, 0);
lean_inc(v_head_1830_);
lean_dec_ref_known(v_x_1824_, 2);
v___x_1831_ = l_Lean_instReprPlugin_repr___redArg(v_head_1830_);
v___x_1832_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_instReprModuleSetup_repr_spec__3_spec__5_spec__8(v_x_1825_, v___x_1831_, v_tail_1827_);
return v___x_1832_;
}
else
{
lean_object* v_head_1828_; lean_object* v___x_1829_; 
lean_dec(v_x_1825_);
v_head_1828_ = lean_ctor_get(v_x_1824_, 0);
lean_inc(v_head_1828_);
lean_dec_ref_known(v_x_1824_, 2);
v___x_1829_ = l_Lean_instReprPlugin_repr___redArg(v_head_1828_);
return v___x_1829_;
}
}
else
{
lean_object* v___x_1826_; 
lean_dec(v_x_1825_);
v___x_1826_ = lean_box(0);
return v___x_1826_;
}
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_instReprModuleSetup_repr_spec__3(lean_object* v_xs_1833_){
_start:
{
lean_object* v___x_1834_; lean_object* v___x_1835_; uint8_t v___x_1836_; 
v___x_1834_ = lean_array_get_size(v_xs_1833_);
v___x_1835_ = lean_unsigned_to_nat(0u);
v___x_1836_ = lean_nat_dec_eq(v___x_1834_, v___x_1835_);
if (v___x_1836_ == 0)
{
lean_object* v___x_1837_; lean_object* v___x_1838_; lean_object* v___x_1839_; lean_object* v___x_1840_; lean_object* v___x_1841_; lean_object* v___x_1842_; lean_object* v___x_1843_; lean_object* v___x_1844_; lean_object* v___x_1845_; lean_object* v___x_1846_; 
v___x_1837_ = lean_array_to_list(v_xs_1833_);
v___x_1838_ = ((lean_object*)(l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__1));
v___x_1839_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_instReprModuleSetup_repr_spec__3_spec__5(v___x_1837_, v___x_1838_);
v___x_1840_ = lean_obj_once(&l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__4, &l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__4_once, _init_l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__4);
v___x_1841_ = ((lean_object*)(l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__5));
v___x_1842_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1842_, 0, v___x_1841_);
lean_ctor_set(v___x_1842_, 1, v___x_1839_);
v___x_1843_ = ((lean_object*)(l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__6));
v___x_1844_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1844_, 0, v___x_1842_);
lean_ctor_set(v___x_1844_, 1, v___x_1843_);
v___x_1845_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1845_, 0, v___x_1840_);
lean_ctor_set(v___x_1845_, 1, v___x_1844_);
v___x_1846_ = l_Std_Format_fill(v___x_1845_);
return v___x_1846_;
}
else
{
lean_object* v___x_1847_; 
lean_dec_ref(v_xs_1833_);
v___x_1847_ = ((lean_object*)(l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0___closed__8));
return v___x_1847_;
}
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_instReprModuleSetup_repr_spec__0(lean_object* v_x_1848_, lean_object* v_x_1849_){
_start:
{
if (!lean_is_scalar(v_x_1848_))
{
lean_object* v_val_1851_; lean_object* v___x_1852_; lean_object* v___x_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; 
v_val_1851_ = lean_ctor_get(v_x_1848_, 0);
lean_inc(v_val_1851_);
lean_dec_ref_known(v_x_1848_, 1);
v___x_1852_ = ((lean_object*)(l_Option_repr___at___00Lean_instReprModuleArtifacts_repr_spec__0___closed__3));
v___x_1853_ = l_Array_repr___at___00Lean_instReprModuleHeader_repr_spec__0(v_val_1851_);
v___x_1854_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1854_, 0, v___x_1852_);
lean_ctor_set(v___x_1854_, 1, v___x_1853_);
v___x_1855_ = l_Repr_addAppParen(v___x_1854_, v_x_1849_);
return v___x_1855_;
}
else
{
lean_object* v___x_1850_; 
v___x_1850_ = ((lean_object*)(l_Option_repr___at___00Lean_instReprModuleArtifacts_repr_spec__0___closed__1));
return v___x_1850_;
}
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_instReprModuleSetup_repr_spec__0___boxed(lean_object* v_x_1856_, lean_object* v_x_1857_){
_start:
{
lean_object* v_res_1858_; 
v_res_1858_ = l_Option_repr___at___00Lean_instReprModuleSetup_repr_spec__0(v_x_1856_, v_x_1857_);
lean_dec(v_x_1857_);
return v_res_1858_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprModuleSetup_repr___redArg(lean_object* v_x_1889_){
_start:
{
lean_object* v_name_1890_; lean_object* v_package_x3f_1891_; uint8_t v_isModule_1892_; lean_object* v_imports_x3f_1893_; lean_object* v_importArts_1894_; lean_object* v_dynlibs_1895_; lean_object* v_plugins_1896_; lean_object* v_options_1897_; lean_object* v___x_1898_; lean_object* v___x_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; lean_object* v___x_1902_; lean_object* v___x_1903_; uint8_t v___x_1904_; lean_object* v___x_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; lean_object* v___x_1912_; lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; lean_object* v___x_1917_; lean_object* v___x_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; lean_object* v___x_1921_; lean_object* v___x_1922_; lean_object* v___x_1923_; lean_object* v___x_1924_; lean_object* v___x_1925_; lean_object* v___x_1926_; lean_object* v___x_1927_; lean_object* v___x_1928_; lean_object* v___x_1929_; lean_object* v___x_1930_; lean_object* v___x_1931_; lean_object* v___x_1932_; lean_object* v___x_1933_; lean_object* v___x_1934_; lean_object* v___x_1935_; lean_object* v___x_1936_; lean_object* v___x_1937_; lean_object* v___x_1938_; lean_object* v___x_1939_; lean_object* v___x_1940_; lean_object* v___x_1941_; lean_object* v___x_1942_; lean_object* v___x_1943_; lean_object* v___x_1944_; lean_object* v___x_1945_; lean_object* v___x_1946_; lean_object* v___x_1947_; lean_object* v___x_1948_; lean_object* v___x_1949_; lean_object* v___x_1950_; lean_object* v___x_1951_; lean_object* v___x_1952_; lean_object* v___x_1953_; lean_object* v___x_1954_; lean_object* v___x_1955_; lean_object* v___x_1956_; lean_object* v___x_1957_; lean_object* v___x_1958_; lean_object* v___x_1959_; lean_object* v___x_1960_; lean_object* v___x_1961_; lean_object* v___x_1962_; lean_object* v___x_1963_; lean_object* v___x_1964_; lean_object* v___x_1965_; lean_object* v___x_1966_; lean_object* v___x_1967_; lean_object* v___x_1968_; lean_object* v___x_1969_; lean_object* v___x_1970_; lean_object* v___x_1971_; lean_object* v___x_1972_; lean_object* v___x_1973_; lean_object* v___x_1974_; lean_object* v___x_1975_; lean_object* v___x_1976_; lean_object* v___x_1977_; lean_object* v___x_1978_; lean_object* v___x_1979_; lean_object* v___x_1980_; lean_object* v___x_1981_; lean_object* v___x_1982_; lean_object* v___x_1983_; lean_object* v___x_1984_; lean_object* v___x_1985_; lean_object* v___x_1986_; 
v_name_1890_ = lean_ctor_get(v_x_1889_, 0);
lean_inc(v_name_1890_);
v_package_x3f_1891_ = lean_ctor_get(v_x_1889_, 1);
lean_inc(v_package_x3f_1891_);
v_isModule_1892_ = lean_ctor_get_uint8(v_x_1889_, sizeof(void*)*7);
v_imports_x3f_1893_ = lean_ctor_get(v_x_1889_, 2);
lean_inc(v_imports_x3f_1893_);
v_importArts_1894_ = lean_ctor_get(v_x_1889_, 3);
lean_inc(v_importArts_1894_);
v_dynlibs_1895_ = lean_ctor_get(v_x_1889_, 4);
lean_inc_ref(v_dynlibs_1895_);
v_plugins_1896_ = lean_ctor_get(v_x_1889_, 5);
lean_inc_ref(v_plugins_1896_);
v_options_1897_ = lean_ctor_get(v_x_1889_, 6);
lean_inc(v_options_1897_);
lean_dec_ref(v_x_1889_);
v___x_1898_ = ((lean_object*)(l_Lean_instReprImport_repr___redArg___closed__5));
v___x_1899_ = ((lean_object*)(l_Lean_instReprModuleSetup_repr___redArg___closed__3));
v___x_1900_ = lean_obj_once(&l_Lean_instReprPlugin_repr___redArg___closed__4, &l_Lean_instReprPlugin_repr___redArg___closed__4_once, _init_l_Lean_instReprPlugin_repr___redArg___closed__4);
v___x_1901_ = lean_unsigned_to_nat(0u);
v___x_1902_ = l_Lean_Name_reprPrec(v_name_1890_, v___x_1901_);
v___x_1903_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1903_, 0, v___x_1900_);
lean_ctor_set(v___x_1903_, 1, v___x_1902_);
v___x_1904_ = 0;
v___x_1905_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1905_, 0, v___x_1903_);
lean_ctor_set_uint8(v___x_1905_, sizeof(void*)*1, v___x_1904_);
v___x_1906_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1906_, 0, v___x_1899_);
lean_ctor_set(v___x_1906_, 1, v___x_1905_);
v___x_1907_ = ((lean_object*)(l_Lean_instReprImport_repr___redArg___closed__9));
v___x_1908_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1908_, 0, v___x_1906_);
lean_ctor_set(v___x_1908_, 1, v___x_1907_);
v___x_1909_ = lean_box(1);
v___x_1910_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1910_, 0, v___x_1908_);
lean_ctor_set(v___x_1910_, 1, v___x_1909_);
v___x_1911_ = ((lean_object*)(l_Lean_instReprModuleSetup_repr___redArg___closed__5));
v___x_1912_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1912_, 0, v___x_1910_);
lean_ctor_set(v___x_1912_, 1, v___x_1911_);
v___x_1913_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1913_, 0, v___x_1912_);
lean_ctor_set(v___x_1913_, 1, v___x_1898_);
v___x_1914_ = lean_obj_once(&l_Lean_instReprModuleHeader_repr___redArg___closed__7, &l_Lean_instReprModuleHeader_repr___redArg___closed__7_once, _init_l_Lean_instReprModuleHeader_repr___redArg___closed__7);
v___x_1915_ = l_Option_repr___at___00Lean_instReprPlugin_repr_spec__0(v_package_x3f_1891_, v___x_1901_);
v___x_1916_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1916_, 0, v___x_1914_);
lean_ctor_set(v___x_1916_, 1, v___x_1915_);
v___x_1917_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1917_, 0, v___x_1916_);
lean_ctor_set_uint8(v___x_1917_, sizeof(void*)*1, v___x_1904_);
v___x_1918_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1918_, 0, v___x_1913_);
lean_ctor_set(v___x_1918_, 1, v___x_1917_);
v___x_1919_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1919_, 0, v___x_1918_);
lean_ctor_set(v___x_1919_, 1, v___x_1907_);
v___x_1920_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1920_, 0, v___x_1919_);
lean_ctor_set(v___x_1920_, 1, v___x_1909_);
v___x_1921_ = ((lean_object*)(l_Lean_instReprModuleHeader_repr___redArg___closed__6));
v___x_1922_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1922_, 0, v___x_1920_);
lean_ctor_set(v___x_1922_, 1, v___x_1921_);
v___x_1923_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1923_, 0, v___x_1922_);
lean_ctor_set(v___x_1923_, 1, v___x_1898_);
v___x_1924_ = l_Bool_repr___redArg(v_isModule_1892_);
v___x_1925_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1925_, 0, v___x_1914_);
lean_ctor_set(v___x_1925_, 1, v___x_1924_);
v___x_1926_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1926_, 0, v___x_1925_);
lean_ctor_set_uint8(v___x_1926_, sizeof(void*)*1, v___x_1904_);
v___x_1927_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1927_, 0, v___x_1923_);
lean_ctor_set(v___x_1927_, 1, v___x_1926_);
v___x_1928_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1928_, 0, v___x_1927_);
lean_ctor_set(v___x_1928_, 1, v___x_1907_);
v___x_1929_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1929_, 0, v___x_1928_);
lean_ctor_set(v___x_1929_, 1, v___x_1909_);
v___x_1930_ = ((lean_object*)(l_Lean_instReprModuleSetup_repr___redArg___closed__7));
v___x_1931_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1931_, 0, v___x_1929_);
lean_ctor_set(v___x_1931_, 1, v___x_1930_);
v___x_1932_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1932_, 0, v___x_1931_);
lean_ctor_set(v___x_1932_, 1, v___x_1898_);
v___x_1933_ = l_Option_repr___at___00Lean_instReprModuleSetup_repr_spec__0(v_imports_x3f_1893_, v___x_1901_);
v___x_1934_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1934_, 0, v___x_1914_);
lean_ctor_set(v___x_1934_, 1, v___x_1933_);
v___x_1935_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1935_, 0, v___x_1934_);
lean_ctor_set_uint8(v___x_1935_, sizeof(void*)*1, v___x_1904_);
v___x_1936_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1936_, 0, v___x_1932_);
lean_ctor_set(v___x_1936_, 1, v___x_1935_);
v___x_1937_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1937_, 0, v___x_1936_);
lean_ctor_set(v___x_1937_, 1, v___x_1907_);
v___x_1938_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1938_, 0, v___x_1937_);
lean_ctor_set(v___x_1938_, 1, v___x_1909_);
v___x_1939_ = ((lean_object*)(l_Lean_instReprModuleSetup_repr___redArg___closed__9));
v___x_1940_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1940_, 0, v___x_1938_);
lean_ctor_set(v___x_1940_, 1, v___x_1939_);
v___x_1941_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1941_, 0, v___x_1940_);
lean_ctor_set(v___x_1941_, 1, v___x_1898_);
v___x_1942_ = lean_obj_once(&l_Lean_instReprImport_repr___redArg___closed__15, &l_Lean_instReprImport_repr___redArg___closed__15_once, _init_l_Lean_instReprImport_repr___redArg___closed__15);
v___x_1943_ = ((lean_object*)(l_Lean_instReprModuleSetup_repr___redArg___closed__11));
v___x_1944_ = lean_box(0);
v___x_1945_ = l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_instReprModuleSetup_repr_spec__1(v___x_1944_, v_importArts_1894_);
lean_dec(v_importArts_1894_);
v___x_1946_ = l_List_repr___at___00Lean_instReprModuleSetup_repr_spec__2___redArg(v___x_1945_);
v___x_1947_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1947_, 0, v___x_1943_);
lean_ctor_set(v___x_1947_, 1, v___x_1946_);
v___x_1948_ = l_Repr_addAppParen(v___x_1947_, v___x_1901_);
v___x_1949_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1949_, 0, v___x_1942_);
lean_ctor_set(v___x_1949_, 1, v___x_1948_);
v___x_1950_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1950_, 0, v___x_1949_);
lean_ctor_set_uint8(v___x_1950_, sizeof(void*)*1, v___x_1904_);
v___x_1951_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1951_, 0, v___x_1941_);
lean_ctor_set(v___x_1951_, 1, v___x_1950_);
v___x_1952_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1952_, 0, v___x_1951_);
lean_ctor_set(v___x_1952_, 1, v___x_1907_);
v___x_1953_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1953_, 0, v___x_1952_);
lean_ctor_set(v___x_1953_, 1, v___x_1909_);
v___x_1954_ = ((lean_object*)(l_Lean_instReprModuleSetup_repr___redArg___closed__13));
v___x_1955_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1955_, 0, v___x_1953_);
lean_ctor_set(v___x_1955_, 1, v___x_1954_);
v___x_1956_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1956_, 0, v___x_1955_);
lean_ctor_set(v___x_1956_, 1, v___x_1898_);
v___x_1957_ = lean_obj_once(&l_Lean_instReprModuleHeader_repr___redArg___closed__4, &l_Lean_instReprModuleHeader_repr___redArg___closed__4_once, _init_l_Lean_instReprModuleHeader_repr___redArg___closed__4);
v___x_1958_ = l_Array_repr___at___00Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0_spec__0(v_dynlibs_1895_);
v___x_1959_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1959_, 0, v___x_1957_);
lean_ctor_set(v___x_1959_, 1, v___x_1958_);
v___x_1960_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1960_, 0, v___x_1959_);
lean_ctor_set_uint8(v___x_1960_, sizeof(void*)*1, v___x_1904_);
v___x_1961_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1961_, 0, v___x_1956_);
lean_ctor_set(v___x_1961_, 1, v___x_1960_);
v___x_1962_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1962_, 0, v___x_1961_);
lean_ctor_set(v___x_1962_, 1, v___x_1907_);
v___x_1963_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1963_, 0, v___x_1962_);
lean_ctor_set(v___x_1963_, 1, v___x_1909_);
v___x_1964_ = ((lean_object*)(l_Lean_instReprModuleSetup_repr___redArg___closed__15));
v___x_1965_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1965_, 0, v___x_1963_);
lean_ctor_set(v___x_1965_, 1, v___x_1964_);
v___x_1966_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1966_, 0, v___x_1965_);
lean_ctor_set(v___x_1966_, 1, v___x_1898_);
v___x_1967_ = l_Array_repr___at___00Lean_instReprModuleSetup_repr_spec__3(v_plugins_1896_);
v___x_1968_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1968_, 0, v___x_1957_);
lean_ctor_set(v___x_1968_, 1, v___x_1967_);
v___x_1969_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1969_, 0, v___x_1968_);
lean_ctor_set_uint8(v___x_1969_, sizeof(void*)*1, v___x_1904_);
v___x_1970_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1970_, 0, v___x_1966_);
lean_ctor_set(v___x_1970_, 1, v___x_1969_);
v___x_1971_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1971_, 0, v___x_1970_);
lean_ctor_set(v___x_1971_, 1, v___x_1907_);
v___x_1972_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1972_, 0, v___x_1971_);
lean_ctor_set(v___x_1972_, 1, v___x_1909_);
v___x_1973_ = ((lean_object*)(l_Lean_instReprModuleSetup_repr___redArg___closed__17));
v___x_1974_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1974_, 0, v___x_1972_);
lean_ctor_set(v___x_1974_, 1, v___x_1973_);
v___x_1975_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1975_, 0, v___x_1974_);
lean_ctor_set(v___x_1975_, 1, v___x_1898_);
v___x_1976_ = l_Lean_instReprLeanOptions_repr___redArg(v_options_1897_);
lean_dec(v_options_1897_);
v___x_1977_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1977_, 0, v___x_1957_);
lean_ctor_set(v___x_1977_, 1, v___x_1976_);
v___x_1978_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1978_, 0, v___x_1977_);
lean_ctor_set_uint8(v___x_1978_, sizeof(void*)*1, v___x_1904_);
v___x_1979_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1979_, 0, v___x_1975_);
lean_ctor_set(v___x_1979_, 1, v___x_1978_);
v___x_1980_ = lean_obj_once(&l_Lean_instReprImport_repr___redArg___closed__20, &l_Lean_instReprImport_repr___redArg___closed__20_once, _init_l_Lean_instReprImport_repr___redArg___closed__20);
v___x_1981_ = ((lean_object*)(l_Lean_instReprImport_repr___redArg___closed__21));
v___x_1982_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1982_, 0, v___x_1981_);
lean_ctor_set(v___x_1982_, 1, v___x_1979_);
v___x_1983_ = ((lean_object*)(l_Lean_instReprImport_repr___redArg___closed__22));
v___x_1984_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1984_, 0, v___x_1982_);
lean_ctor_set(v___x_1984_, 1, v___x_1983_);
v___x_1985_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1985_, 0, v___x_1980_);
lean_ctor_set(v___x_1985_, 1, v___x_1984_);
v___x_1986_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1986_, 0, v___x_1985_);
lean_ctor_set_uint8(v___x_1986_, sizeof(void*)*1, v___x_1904_);
return v___x_1986_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprModuleSetup_repr(lean_object* v_x_1987_, lean_object* v_prec_1988_){
_start:
{
lean_object* v___x_1989_; 
v___x_1989_ = l_Lean_instReprModuleSetup_repr___redArg(v_x_1987_);
return v___x_1989_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprModuleSetup_repr___boxed(lean_object* v_x_1990_, lean_object* v_prec_1991_){
_start:
{
lean_object* v_res_1992_; 
v_res_1992_ = l_Lean_instReprModuleSetup_repr(v_x_1990_, v_prec_1991_);
lean_dec(v_prec_1991_);
return v_res_1992_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_instReprModuleSetup_repr_spec__2(lean_object* v_a_1993_, lean_object* v_n_1994_){
_start:
{
lean_object* v___x_1995_; 
v___x_1995_ = l_List_repr___at___00Lean_instReprModuleSetup_repr_spec__2___redArg(v_a_1993_);
return v___x_1995_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_instReprModuleSetup_repr_spec__2___boxed(lean_object* v_a_1996_, lean_object* v_n_1997_){
_start:
{
lean_object* v_res_1998_; 
v_res_1998_ = l_List_repr___at___00Lean_instReprModuleSetup_repr_spec__2(v_a_1996_, v_n_1997_);
lean_dec(v_n_1997_);
return v_res_1998_;
}
}
LEAN_EXPORT lean_object* l_Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2(lean_object* v_x_1999_, lean_object* v_x_2000_){
_start:
{
lean_object* v___x_2001_; 
v___x_2001_ = l_Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2___redArg(v_x_1999_);
return v___x_2001_;
}
}
LEAN_EXPORT lean_object* l_Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2___boxed(lean_object* v_x_2002_, lean_object* v_x_2003_){
_start:
{
lean_object* v_res_2004_; 
v_res_2004_ = l_Prod_repr___at___00List_repr___at___00Lean_instReprModuleSetup_repr_spec__2_spec__2(v_x_2002_, v_x_2003_);
lean_dec(v_x_2003_);
return v_res_2004_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__2_spec__5(size_t v_sz_2015_, size_t v_i_2016_, lean_object* v_bs_2017_){
_start:
{
uint8_t v___x_2018_; 
v___x_2018_ = lean_usize_dec_lt(v_i_2016_, v_sz_2015_);
if (v___x_2018_ == 0)
{
return v_bs_2017_;
}
else
{
lean_object* v_v_2019_; lean_object* v___x_2020_; lean_object* v_bs_x27_2021_; lean_object* v___x_2022_; size_t v___x_2023_; size_t v___x_2024_; lean_object* v___x_2025_; 
v_v_2019_ = lean_array_uget(v_bs_2017_, v_i_2016_);
v___x_2020_ = lean_unsigned_to_nat(0u);
v_bs_x27_2021_ = lean_array_uset(v_bs_2017_, v_i_2016_, v___x_2020_);
v___x_2022_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2022_, 0, v_v_2019_);
v___x_2023_ = ((size_t)1ULL);
v___x_2024_ = lean_usize_add(v_i_2016_, v___x_2023_);
v___x_2025_ = lean_array_uset(v_bs_x27_2021_, v_i_2016_, v___x_2022_);
v_i_2016_ = v___x_2024_;
v_bs_2017_ = v___x_2025_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__2_spec__5___boxed(lean_object* v_sz_2027_, lean_object* v_i_2028_, lean_object* v_bs_2029_){
_start:
{
size_t v_sz_boxed_2030_; size_t v_i_boxed_2031_; lean_object* v_res_2032_; 
v_sz_boxed_2030_ = lean_unbox_usize(v_sz_2027_);
lean_dec(v_sz_2027_);
v_i_boxed_2031_ = lean_unbox_usize(v_i_2028_);
lean_dec(v_i_2028_);
v_res_2032_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__2_spec__5(v_sz_boxed_2030_, v_i_boxed_2031_, v_bs_2029_);
return v_res_2032_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__2(lean_object* v_a_2033_){
_start:
{
size_t v_sz_2034_; size_t v___x_2035_; lean_object* v___x_2036_; lean_object* v___x_2037_; 
v_sz_2034_ = lean_array_size(v_a_2033_);
v___x_2035_ = ((size_t)0ULL);
v___x_2036_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__2_spec__5(v_sz_2034_, v___x_2035_, v_a_2033_);
v___x_2037_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_2037_, 0, v___x_2036_);
return v___x_2037_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__1_spec__2(size_t v_sz_2038_, size_t v_i_2039_, lean_object* v_bs_2040_){
_start:
{
uint8_t v___x_2041_; 
v___x_2041_ = lean_usize_dec_lt(v_i_2039_, v_sz_2038_);
if (v___x_2041_ == 0)
{
return v_bs_2040_;
}
else
{
lean_object* v_v_2042_; lean_object* v___x_2043_; lean_object* v_bs_x27_2044_; lean_object* v___x_2045_; size_t v___x_2046_; size_t v___x_2047_; lean_object* v___x_2048_; 
v_v_2042_ = lean_array_uget(v_bs_2040_, v_i_2039_);
v___x_2043_ = lean_unsigned_to_nat(0u);
v_bs_x27_2044_ = lean_array_uset(v_bs_2040_, v_i_2039_, v___x_2043_);
v___x_2045_ = l_Lean_Array_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__2(v_v_2042_);
v___x_2046_ = ((size_t)1ULL);
v___x_2047_ = lean_usize_add(v_i_2039_, v___x_2046_);
v___x_2048_ = lean_array_uset(v_bs_x27_2044_, v_i_2039_, v___x_2045_);
v_i_2039_ = v___x_2047_;
v_bs_2040_ = v___x_2048_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__1_spec__2___boxed(lean_object* v_sz_2050_, lean_object* v_i_2051_, lean_object* v_bs_2052_){
_start:
{
size_t v_sz_boxed_2053_; size_t v_i_boxed_2054_; lean_object* v_res_2055_; 
v_sz_boxed_2053_ = lean_unbox_usize(v_sz_2050_);
lean_dec(v_sz_2050_);
v_i_boxed_2054_ = lean_unbox_usize(v_i_2051_);
lean_dec(v_i_2051_);
v_res_2055_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__1_spec__2(v_sz_boxed_2053_, v_i_boxed_2054_, v_bs_2052_);
return v_res_2055_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__1(lean_object* v_a_2056_){
_start:
{
size_t v_sz_2057_; size_t v___x_2058_; lean_object* v___x_2059_; lean_object* v___x_2060_; 
v_sz_2057_ = lean_array_size(v_a_2056_);
v___x_2058_ = ((size_t)0ULL);
v___x_2059_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__1_spec__2(v_sz_2057_, v___x_2058_, v_a_2056_);
v___x_2060_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_2060_, 0, v___x_2059_);
return v___x_2060_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2_spec__4___redArg(lean_object* v_msg_2061_){
_start:
{
lean_object* v___x_2062_; lean_object* v___x_2063_; 
v___x_2062_ = lean_box(1);
v___x_2063_ = lean_panic_fn_borrowed(v___x_2062_, v_msg_2061_);
return v___x_2063_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__3(void){
_start:
{
lean_object* v___x_2067_; lean_object* v___x_2068_; lean_object* v___x_2069_; lean_object* v___x_2070_; lean_object* v___x_2071_; lean_object* v___x_2072_; 
v___x_2067_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__2));
v___x_2068_ = lean_unsigned_to_nat(35u);
v___x_2069_ = lean_unsigned_to_nat(182u);
v___x_2070_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__1));
v___x_2071_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__0));
v___x_2072_ = l_mkPanicMessageWithDecl(v___x_2071_, v___x_2070_, v___x_2069_, v___x_2068_, v___x_2067_);
return v___x_2072_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__4(void){
_start:
{
lean_object* v___x_2073_; lean_object* v___x_2074_; lean_object* v___x_2075_; lean_object* v___x_2076_; lean_object* v___x_2077_; lean_object* v___x_2078_; 
v___x_2073_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__2));
v___x_2074_ = lean_unsigned_to_nat(21u);
v___x_2075_ = lean_unsigned_to_nat(183u);
v___x_2076_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__1));
v___x_2077_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__0));
v___x_2078_ = l_mkPanicMessageWithDecl(v___x_2077_, v___x_2076_, v___x_2075_, v___x_2074_, v___x_2073_);
return v___x_2078_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__7(void){
_start:
{
lean_object* v___x_2081_; lean_object* v___x_2082_; lean_object* v___x_2083_; lean_object* v___x_2084_; lean_object* v___x_2085_; lean_object* v___x_2086_; 
v___x_2081_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__6));
v___x_2082_ = lean_unsigned_to_nat(35u);
v___x_2083_ = lean_unsigned_to_nat(276u);
v___x_2084_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__5));
v___x_2085_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__0));
v___x_2086_ = l_mkPanicMessageWithDecl(v___x_2085_, v___x_2084_, v___x_2083_, v___x_2082_, v___x_2081_);
return v___x_2086_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__8(void){
_start:
{
lean_object* v___x_2087_; lean_object* v___x_2088_; lean_object* v___x_2089_; lean_object* v___x_2090_; lean_object* v___x_2091_; lean_object* v___x_2092_; 
v___x_2087_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__6));
v___x_2088_ = lean_unsigned_to_nat(21u);
v___x_2089_ = lean_unsigned_to_nat(277u);
v___x_2090_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__5));
v___x_2091_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__0));
v___x_2092_ = l_mkPanicMessageWithDecl(v___x_2091_, v___x_2090_, v___x_2089_, v___x_2088_, v___x_2087_);
return v___x_2092_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg(lean_object* v_k_2093_, lean_object* v_v_2094_, lean_object* v_t_2095_){
_start:
{
if (!lean_is_scalar(v_t_2095_))
{
lean_object* v_size_2096_; lean_object* v_k_2097_; lean_object* v_v_2098_; lean_object* v_l_2099_; lean_object* v_r_2100_; lean_object* v___x_2102_; uint8_t v_isShared_2103_; uint8_t v_isSharedCheck_2438_; 
v_size_2096_ = lean_ctor_get(v_t_2095_, 0);
v_k_2097_ = lean_ctor_get(v_t_2095_, 1);
v_v_2098_ = lean_ctor_get(v_t_2095_, 2);
v_l_2099_ = lean_ctor_get(v_t_2095_, 3);
v_r_2100_ = lean_ctor_get(v_t_2095_, 4);
v_isSharedCheck_2438_ = !lean_is_exclusive(v_t_2095_);
if (v_isSharedCheck_2438_ == 0)
{
v___x_2102_ = v_t_2095_;
v_isShared_2103_ = v_isSharedCheck_2438_;
goto v_resetjp_2101_;
}
else
{
lean_inc(v_r_2100_);
lean_inc(v_l_2099_);
lean_inc(v_v_2098_);
lean_inc(v_k_2097_);
lean_inc(v_size_2096_);
lean_dec(v_t_2095_);
v___x_2102_ = lean_box(0);
v_isShared_2103_ = v_isSharedCheck_2438_;
goto v_resetjp_2101_;
}
v_resetjp_2101_:
{
uint8_t v___x_2104_; 
v___x_2104_ = lean_string_compare(v_k_2093_, v_k_2097_);
switch(v___x_2104_)
{
case 0:
{
lean_object* v___x_2105_; 
lean_dec(v_size_2096_);
v___x_2105_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg(v_k_2093_, v_v_2094_, v_l_2099_);
if (!lean_is_scalar(v_r_2100_))
{
if (!lean_is_scalar(v___x_2105_))
{
lean_object* v_size_2106_; lean_object* v_size_2107_; lean_object* v_k_2108_; lean_object* v_v_2109_; lean_object* v_l_2110_; lean_object* v_r_2111_; lean_object* v___x_2112_; lean_object* v___x_2113_; uint8_t v___x_2114_; 
v_size_2106_ = lean_ctor_get(v_r_2100_, 0);
v_size_2107_ = lean_ctor_get(v___x_2105_, 0);
v_k_2108_ = lean_ctor_get(v___x_2105_, 1);
v_v_2109_ = lean_ctor_get(v___x_2105_, 2);
v_l_2110_ = lean_ctor_get(v___x_2105_, 3);
v_r_2111_ = lean_ctor_get(v___x_2105_, 4);
lean_inc(v_r_2111_);
v___x_2112_ = lean_unsigned_to_nat(3u);
v___x_2113_ = lean_nat_mul(v___x_2112_, v_size_2106_);
v___x_2114_ = lean_nat_dec_lt(v___x_2113_, v_size_2107_);
lean_dec(v___x_2113_);
if (v___x_2114_ == 0)
{
lean_object* v___x_2115_; lean_object* v___x_2116_; lean_object* v___x_2117_; lean_object* v___x_2119_; 
lean_dec(v_r_2111_);
v___x_2115_ = lean_unsigned_to_nat(1u);
v___x_2116_ = lean_nat_add(v___x_2115_, v_size_2107_);
v___x_2117_ = lean_nat_add(v___x_2116_, v_size_2106_);
lean_dec(v___x_2116_);
if (v_isShared_2103_ == 0)
{
lean_ctor_set(v___x_2102_, 3, v___x_2105_);
lean_ctor_set(v___x_2102_, 0, v___x_2117_);
v___x_2119_ = v___x_2102_;
goto v_reusejp_2118_;
}
else
{
lean_object* v_reuseFailAlloc_2120_; 
v_reuseFailAlloc_2120_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2120_, 0, v___x_2117_);
lean_ctor_set(v_reuseFailAlloc_2120_, 1, v_k_2097_);
lean_ctor_set(v_reuseFailAlloc_2120_, 2, v_v_2098_);
lean_ctor_set(v_reuseFailAlloc_2120_, 3, v___x_2105_);
lean_ctor_set(v_reuseFailAlloc_2120_, 4, v_r_2100_);
v___x_2119_ = v_reuseFailAlloc_2120_;
goto v_reusejp_2118_;
}
v_reusejp_2118_:
{
return v___x_2119_;
}
}
else
{
lean_object* v___x_2122_; uint8_t v_isShared_2123_; uint8_t v_isSharedCheck_2183_; 
lean_inc(v_l_2110_);
lean_inc(v_v_2109_);
lean_inc(v_k_2108_);
lean_inc(v_size_2107_);
v_isSharedCheck_2183_ = !lean_is_exclusive(v___x_2105_);
if (v_isSharedCheck_2183_ == 0)
{
lean_object* v_unused_2184_; lean_object* v_unused_2185_; lean_object* v_unused_2186_; lean_object* v_unused_2187_; lean_object* v_unused_2188_; 
v_unused_2184_ = lean_ctor_get(v___x_2105_, 4);
lean_dec(v_unused_2184_);
v_unused_2185_ = lean_ctor_get(v___x_2105_, 3);
lean_dec(v_unused_2185_);
v_unused_2186_ = lean_ctor_get(v___x_2105_, 2);
lean_dec(v_unused_2186_);
v_unused_2187_ = lean_ctor_get(v___x_2105_, 1);
lean_dec(v_unused_2187_);
v_unused_2188_ = lean_ctor_get(v___x_2105_, 0);
lean_dec(v_unused_2188_);
v___x_2122_ = v___x_2105_;
v_isShared_2123_ = v_isSharedCheck_2183_;
goto v_resetjp_2121_;
}
else
{
lean_dec(v___x_2105_);
v___x_2122_ = lean_box(0);
v_isShared_2123_ = v_isSharedCheck_2183_;
goto v_resetjp_2121_;
}
v_resetjp_2121_:
{
if (!lean_is_scalar(v_l_2110_))
{
if (!lean_is_scalar(v_r_2111_))
{
lean_object* v_size_2124_; lean_object* v_size_2125_; lean_object* v_k_2126_; lean_object* v_v_2127_; lean_object* v_l_2128_; lean_object* v_r_2129_; lean_object* v___x_2130_; lean_object* v___x_2131_; uint8_t v___x_2132_; 
v_size_2124_ = lean_ctor_get(v_l_2110_, 0);
v_size_2125_ = lean_ctor_get(v_r_2111_, 0);
v_k_2126_ = lean_ctor_get(v_r_2111_, 1);
v_v_2127_ = lean_ctor_get(v_r_2111_, 2);
v_l_2128_ = lean_ctor_get(v_r_2111_, 3);
v_r_2129_ = lean_ctor_get(v_r_2111_, 4);
v___x_2130_ = lean_unsigned_to_nat(2u);
v___x_2131_ = lean_nat_mul(v___x_2130_, v_size_2124_);
v___x_2132_ = lean_nat_dec_lt(v_size_2125_, v___x_2131_);
lean_dec(v___x_2131_);
if (v___x_2132_ == 0)
{
lean_object* v___x_2134_; uint8_t v_isShared_2135_; uint8_t v_isSharedCheck_2162_; 
lean_inc(v_r_2129_);
lean_inc(v_l_2128_);
lean_inc(v_v_2127_);
lean_inc(v_k_2126_);
v_isSharedCheck_2162_ = !lean_is_exclusive(v_r_2111_);
if (v_isSharedCheck_2162_ == 0)
{
lean_object* v_unused_2163_; lean_object* v_unused_2164_; lean_object* v_unused_2165_; lean_object* v_unused_2166_; lean_object* v_unused_2167_; 
v_unused_2163_ = lean_ctor_get(v_r_2111_, 4);
lean_dec(v_unused_2163_);
v_unused_2164_ = lean_ctor_get(v_r_2111_, 3);
lean_dec(v_unused_2164_);
v_unused_2165_ = lean_ctor_get(v_r_2111_, 2);
lean_dec(v_unused_2165_);
v_unused_2166_ = lean_ctor_get(v_r_2111_, 1);
lean_dec(v_unused_2166_);
v_unused_2167_ = lean_ctor_get(v_r_2111_, 0);
lean_dec(v_unused_2167_);
v___x_2134_ = v_r_2111_;
v_isShared_2135_ = v_isSharedCheck_2162_;
goto v_resetjp_2133_;
}
else
{
lean_dec(v_r_2111_);
v___x_2134_ = lean_box(0);
v_isShared_2135_ = v_isSharedCheck_2162_;
goto v_resetjp_2133_;
}
v_resetjp_2133_:
{
lean_object* v___x_2136_; lean_object* v___x_2137_; lean_object* v___x_2138_; lean_object* v___y_2140_; lean_object* v___y_2141_; lean_object* v___y_2142_; lean_object* v___x_2150_; lean_object* v___y_2152_; 
v___x_2136_ = lean_unsigned_to_nat(1u);
v___x_2137_ = lean_nat_add(v___x_2136_, v_size_2107_);
lean_dec(v_size_2107_);
v___x_2138_ = lean_nat_add(v___x_2137_, v_size_2106_);
lean_dec(v___x_2137_);
v___x_2150_ = lean_nat_add(v___x_2136_, v_size_2124_);
if (!lean_is_scalar(v_l_2128_))
{
lean_object* v_size_2160_; 
v_size_2160_ = lean_ctor_get(v_l_2128_, 0);
lean_inc(v_size_2160_);
v___y_2152_ = v_size_2160_;
goto v___jp_2151_;
}
else
{
lean_object* v___x_2161_; 
v___x_2161_ = lean_unsigned_to_nat(0u);
v___y_2152_ = v___x_2161_;
goto v___jp_2151_;
}
v___jp_2139_:
{
lean_object* v___x_2143_; lean_object* v___x_2145_; 
v___x_2143_ = lean_nat_add(v___y_2141_, v___y_2142_);
lean_dec(v___y_2142_);
lean_dec(v___y_2141_);
if (v_isShared_2135_ == 0)
{
lean_ctor_set(v___x_2134_, 4, v_r_2100_);
lean_ctor_set(v___x_2134_, 3, v_r_2129_);
lean_ctor_set(v___x_2134_, 2, v_v_2098_);
lean_ctor_set(v___x_2134_, 1, v_k_2097_);
lean_ctor_set(v___x_2134_, 0, v___x_2143_);
v___x_2145_ = v___x_2134_;
goto v_reusejp_2144_;
}
else
{
lean_object* v_reuseFailAlloc_2149_; 
v_reuseFailAlloc_2149_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2149_, 0, v___x_2143_);
lean_ctor_set(v_reuseFailAlloc_2149_, 1, v_k_2097_);
lean_ctor_set(v_reuseFailAlloc_2149_, 2, v_v_2098_);
lean_ctor_set(v_reuseFailAlloc_2149_, 3, v_r_2129_);
lean_ctor_set(v_reuseFailAlloc_2149_, 4, v_r_2100_);
v___x_2145_ = v_reuseFailAlloc_2149_;
goto v_reusejp_2144_;
}
v_reusejp_2144_:
{
lean_object* v___x_2147_; 
if (v_isShared_2123_ == 0)
{
lean_ctor_set(v___x_2122_, 4, v___x_2145_);
lean_ctor_set(v___x_2122_, 3, v___y_2140_);
lean_ctor_set(v___x_2122_, 2, v_v_2127_);
lean_ctor_set(v___x_2122_, 1, v_k_2126_);
lean_ctor_set(v___x_2122_, 0, v___x_2138_);
v___x_2147_ = v___x_2122_;
goto v_reusejp_2146_;
}
else
{
lean_object* v_reuseFailAlloc_2148_; 
v_reuseFailAlloc_2148_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2148_, 0, v___x_2138_);
lean_ctor_set(v_reuseFailAlloc_2148_, 1, v_k_2126_);
lean_ctor_set(v_reuseFailAlloc_2148_, 2, v_v_2127_);
lean_ctor_set(v_reuseFailAlloc_2148_, 3, v___y_2140_);
lean_ctor_set(v_reuseFailAlloc_2148_, 4, v___x_2145_);
v___x_2147_ = v_reuseFailAlloc_2148_;
goto v_reusejp_2146_;
}
v_reusejp_2146_:
{
return v___x_2147_;
}
}
}
v___jp_2151_:
{
lean_object* v___x_2153_; lean_object* v___x_2155_; 
v___x_2153_ = lean_nat_add(v___x_2150_, v___y_2152_);
lean_dec(v___y_2152_);
lean_dec(v___x_2150_);
if (v_isShared_2103_ == 0)
{
lean_ctor_set(v___x_2102_, 4, v_l_2128_);
lean_ctor_set(v___x_2102_, 3, v_l_2110_);
lean_ctor_set(v___x_2102_, 2, v_v_2109_);
lean_ctor_set(v___x_2102_, 1, v_k_2108_);
lean_ctor_set(v___x_2102_, 0, v___x_2153_);
v___x_2155_ = v___x_2102_;
goto v_reusejp_2154_;
}
else
{
lean_object* v_reuseFailAlloc_2159_; 
v_reuseFailAlloc_2159_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2159_, 0, v___x_2153_);
lean_ctor_set(v_reuseFailAlloc_2159_, 1, v_k_2108_);
lean_ctor_set(v_reuseFailAlloc_2159_, 2, v_v_2109_);
lean_ctor_set(v_reuseFailAlloc_2159_, 3, v_l_2110_);
lean_ctor_set(v_reuseFailAlloc_2159_, 4, v_l_2128_);
v___x_2155_ = v_reuseFailAlloc_2159_;
goto v_reusejp_2154_;
}
v_reusejp_2154_:
{
lean_object* v___x_2156_; 
v___x_2156_ = lean_nat_add(v___x_2136_, v_size_2106_);
if (!lean_is_scalar(v_r_2129_))
{
lean_object* v_size_2157_; 
v_size_2157_ = lean_ctor_get(v_r_2129_, 0);
lean_inc(v_size_2157_);
v___y_2140_ = v___x_2155_;
v___y_2141_ = v___x_2156_;
v___y_2142_ = v_size_2157_;
goto v___jp_2139_;
}
else
{
lean_object* v___x_2158_; 
v___x_2158_ = lean_unsigned_to_nat(0u);
v___y_2140_ = v___x_2155_;
v___y_2141_ = v___x_2156_;
v___y_2142_ = v___x_2158_;
goto v___jp_2139_;
}
}
}
}
}
else
{
lean_object* v___x_2168_; lean_object* v___x_2169_; lean_object* v___x_2170_; lean_object* v___x_2171_; lean_object* v___x_2172_; lean_object* v___x_2174_; 
v___x_2168_ = lean_unsigned_to_nat(1u);
v___x_2169_ = lean_nat_add(v___x_2168_, v_size_2107_);
lean_dec(v_size_2107_);
v___x_2170_ = lean_nat_add(v___x_2169_, v_size_2106_);
lean_dec(v___x_2169_);
v___x_2171_ = lean_nat_add(v___x_2168_, v_size_2106_);
v___x_2172_ = lean_nat_add(v___x_2171_, v_size_2125_);
lean_dec(v___x_2171_);
if (v_isShared_2123_ == 0)
{
lean_ctor_set(v___x_2122_, 4, v_r_2100_);
lean_ctor_set(v___x_2122_, 3, v_r_2111_);
lean_ctor_set(v___x_2122_, 2, v_v_2098_);
lean_ctor_set(v___x_2122_, 1, v_k_2097_);
lean_ctor_set(v___x_2122_, 0, v___x_2172_);
v___x_2174_ = v___x_2122_;
goto v_reusejp_2173_;
}
else
{
lean_object* v_reuseFailAlloc_2178_; 
v_reuseFailAlloc_2178_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2178_, 0, v___x_2172_);
lean_ctor_set(v_reuseFailAlloc_2178_, 1, v_k_2097_);
lean_ctor_set(v_reuseFailAlloc_2178_, 2, v_v_2098_);
lean_ctor_set(v_reuseFailAlloc_2178_, 3, v_r_2111_);
lean_ctor_set(v_reuseFailAlloc_2178_, 4, v_r_2100_);
v___x_2174_ = v_reuseFailAlloc_2178_;
goto v_reusejp_2173_;
}
v_reusejp_2173_:
{
lean_object* v___x_2176_; 
if (v_isShared_2103_ == 0)
{
lean_ctor_set(v___x_2102_, 4, v___x_2174_);
lean_ctor_set(v___x_2102_, 3, v_l_2110_);
lean_ctor_set(v___x_2102_, 2, v_v_2109_);
lean_ctor_set(v___x_2102_, 1, v_k_2108_);
lean_ctor_set(v___x_2102_, 0, v___x_2170_);
v___x_2176_ = v___x_2102_;
goto v_reusejp_2175_;
}
else
{
lean_object* v_reuseFailAlloc_2177_; 
v_reuseFailAlloc_2177_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2177_, 0, v___x_2170_);
lean_ctor_set(v_reuseFailAlloc_2177_, 1, v_k_2108_);
lean_ctor_set(v_reuseFailAlloc_2177_, 2, v_v_2109_);
lean_ctor_set(v_reuseFailAlloc_2177_, 3, v_l_2110_);
lean_ctor_set(v_reuseFailAlloc_2177_, 4, v___x_2174_);
v___x_2176_ = v_reuseFailAlloc_2177_;
goto v_reusejp_2175_;
}
v_reusejp_2175_:
{
return v___x_2176_;
}
}
}
}
else
{
lean_object* v___x_2179_; lean_object* v___x_2180_; 
lean_dec_ref_known(v_l_2110_, 5);
lean_del_object(v___x_2122_);
lean_dec(v_v_2109_);
lean_dec(v_k_2108_);
lean_dec(v_size_2107_);
lean_dec_ref_known(v_r_2100_, 5);
lean_del_object(v___x_2102_);
lean_dec(v_v_2098_);
lean_dec(v_k_2097_);
v___x_2179_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__3);
v___x_2180_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2_spec__4___redArg(v___x_2179_);
return v___x_2180_;
}
}
else
{
lean_object* v___x_2181_; lean_object* v___x_2182_; 
lean_del_object(v___x_2122_);
lean_dec(v_r_2111_);
lean_dec(v_v_2109_);
lean_dec(v_k_2108_);
lean_dec(v_size_2107_);
lean_dec_ref_known(v_r_2100_, 5);
lean_del_object(v___x_2102_);
lean_dec(v_v_2098_);
lean_dec(v_k_2097_);
v___x_2181_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__4, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__4_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__4);
v___x_2182_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2_spec__4___redArg(v___x_2181_);
return v___x_2182_;
}
}
}
}
else
{
lean_object* v_size_2189_; lean_object* v___x_2190_; lean_object* v___x_2191_; lean_object* v___x_2193_; 
v_size_2189_ = lean_ctor_get(v_r_2100_, 0);
v___x_2190_ = lean_unsigned_to_nat(1u);
v___x_2191_ = lean_nat_add(v___x_2190_, v_size_2189_);
if (v_isShared_2103_ == 0)
{
lean_ctor_set(v___x_2102_, 3, v___x_2105_);
lean_ctor_set(v___x_2102_, 0, v___x_2191_);
v___x_2193_ = v___x_2102_;
goto v_reusejp_2192_;
}
else
{
lean_object* v_reuseFailAlloc_2194_; 
v_reuseFailAlloc_2194_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2194_, 0, v___x_2191_);
lean_ctor_set(v_reuseFailAlloc_2194_, 1, v_k_2097_);
lean_ctor_set(v_reuseFailAlloc_2194_, 2, v_v_2098_);
lean_ctor_set(v_reuseFailAlloc_2194_, 3, v___x_2105_);
lean_ctor_set(v_reuseFailAlloc_2194_, 4, v_r_2100_);
v___x_2193_ = v_reuseFailAlloc_2194_;
goto v_reusejp_2192_;
}
v_reusejp_2192_:
{
return v___x_2193_;
}
}
}
else
{
if (!lean_is_scalar(v___x_2105_))
{
lean_object* v_l_2195_; 
v_l_2195_ = lean_ctor_get(v___x_2105_, 3);
if (!lean_is_scalar(v_l_2195_))
{
lean_object* v_r_2196_; 
lean_inc_ref(v_l_2195_);
v_r_2196_ = lean_ctor_get(v___x_2105_, 4);
lean_inc(v_r_2196_);
if (!lean_is_scalar(v_r_2196_))
{
lean_object* v_size_2197_; lean_object* v_k_2198_; lean_object* v_v_2199_; lean_object* v___x_2201_; uint8_t v_isShared_2202_; uint8_t v_isSharedCheck_2213_; 
v_size_2197_ = lean_ctor_get(v___x_2105_, 0);
v_k_2198_ = lean_ctor_get(v___x_2105_, 1);
v_v_2199_ = lean_ctor_get(v___x_2105_, 2);
v_isSharedCheck_2213_ = !lean_is_exclusive(v___x_2105_);
if (v_isSharedCheck_2213_ == 0)
{
lean_object* v_unused_2214_; lean_object* v_unused_2215_; 
v_unused_2214_ = lean_ctor_get(v___x_2105_, 4);
lean_dec(v_unused_2214_);
v_unused_2215_ = lean_ctor_get(v___x_2105_, 3);
lean_dec(v_unused_2215_);
v___x_2201_ = v___x_2105_;
v_isShared_2202_ = v_isSharedCheck_2213_;
goto v_resetjp_2200_;
}
else
{
lean_inc(v_v_2199_);
lean_inc(v_k_2198_);
lean_inc(v_size_2197_);
lean_dec(v___x_2105_);
v___x_2201_ = lean_box(0);
v_isShared_2202_ = v_isSharedCheck_2213_;
goto v_resetjp_2200_;
}
v_resetjp_2200_:
{
lean_object* v_size_2203_; lean_object* v___x_2204_; lean_object* v___x_2205_; lean_object* v___x_2206_; lean_object* v___x_2208_; 
v_size_2203_ = lean_ctor_get(v_r_2196_, 0);
v___x_2204_ = lean_unsigned_to_nat(1u);
v___x_2205_ = lean_nat_add(v___x_2204_, v_size_2197_);
lean_dec(v_size_2197_);
v___x_2206_ = lean_nat_add(v___x_2204_, v_size_2203_);
if (v_isShared_2202_ == 0)
{
lean_ctor_set(v___x_2201_, 4, v_r_2100_);
lean_ctor_set(v___x_2201_, 3, v_r_2196_);
lean_ctor_set(v___x_2201_, 2, v_v_2098_);
lean_ctor_set(v___x_2201_, 1, v_k_2097_);
lean_ctor_set(v___x_2201_, 0, v___x_2206_);
v___x_2208_ = v___x_2201_;
goto v_reusejp_2207_;
}
else
{
lean_object* v_reuseFailAlloc_2212_; 
v_reuseFailAlloc_2212_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2212_, 0, v___x_2206_);
lean_ctor_set(v_reuseFailAlloc_2212_, 1, v_k_2097_);
lean_ctor_set(v_reuseFailAlloc_2212_, 2, v_v_2098_);
lean_ctor_set(v_reuseFailAlloc_2212_, 3, v_r_2196_);
lean_ctor_set(v_reuseFailAlloc_2212_, 4, v_r_2100_);
v___x_2208_ = v_reuseFailAlloc_2212_;
goto v_reusejp_2207_;
}
v_reusejp_2207_:
{
lean_object* v___x_2210_; 
if (v_isShared_2103_ == 0)
{
lean_ctor_set(v___x_2102_, 4, v___x_2208_);
lean_ctor_set(v___x_2102_, 3, v_l_2195_);
lean_ctor_set(v___x_2102_, 2, v_v_2199_);
lean_ctor_set(v___x_2102_, 1, v_k_2198_);
lean_ctor_set(v___x_2102_, 0, v___x_2205_);
v___x_2210_ = v___x_2102_;
goto v_reusejp_2209_;
}
else
{
lean_object* v_reuseFailAlloc_2211_; 
v_reuseFailAlloc_2211_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2211_, 0, v___x_2205_);
lean_ctor_set(v_reuseFailAlloc_2211_, 1, v_k_2198_);
lean_ctor_set(v_reuseFailAlloc_2211_, 2, v_v_2199_);
lean_ctor_set(v_reuseFailAlloc_2211_, 3, v_l_2195_);
lean_ctor_set(v_reuseFailAlloc_2211_, 4, v___x_2208_);
v___x_2210_ = v_reuseFailAlloc_2211_;
goto v_reusejp_2209_;
}
v_reusejp_2209_:
{
return v___x_2210_;
}
}
}
}
else
{
lean_object* v_k_2216_; lean_object* v_v_2217_; lean_object* v___x_2219_; uint8_t v_isShared_2220_; uint8_t v_isSharedCheck_2229_; 
v_k_2216_ = lean_ctor_get(v___x_2105_, 1);
v_v_2217_ = lean_ctor_get(v___x_2105_, 2);
v_isSharedCheck_2229_ = !lean_is_exclusive(v___x_2105_);
if (v_isSharedCheck_2229_ == 0)
{
lean_object* v_unused_2230_; lean_object* v_unused_2231_; lean_object* v_unused_2232_; 
v_unused_2230_ = lean_ctor_get(v___x_2105_, 4);
lean_dec(v_unused_2230_);
v_unused_2231_ = lean_ctor_get(v___x_2105_, 3);
lean_dec(v_unused_2231_);
v_unused_2232_ = lean_ctor_get(v___x_2105_, 0);
lean_dec(v_unused_2232_);
v___x_2219_ = v___x_2105_;
v_isShared_2220_ = v_isSharedCheck_2229_;
goto v_resetjp_2218_;
}
else
{
lean_inc(v_v_2217_);
lean_inc(v_k_2216_);
lean_dec(v___x_2105_);
v___x_2219_ = lean_box(0);
v_isShared_2220_ = v_isSharedCheck_2229_;
goto v_resetjp_2218_;
}
v_resetjp_2218_:
{
lean_object* v___x_2221_; lean_object* v___x_2222_; lean_object* v___x_2224_; 
v___x_2221_ = lean_unsigned_to_nat(3u);
v___x_2222_ = lean_unsigned_to_nat(1u);
if (v_isShared_2220_ == 0)
{
lean_ctor_set(v___x_2219_, 3, v_r_2196_);
lean_ctor_set(v___x_2219_, 2, v_v_2098_);
lean_ctor_set(v___x_2219_, 1, v_k_2097_);
lean_ctor_set(v___x_2219_, 0, v___x_2222_);
v___x_2224_ = v___x_2219_;
goto v_reusejp_2223_;
}
else
{
lean_object* v_reuseFailAlloc_2228_; 
v_reuseFailAlloc_2228_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2228_, 0, v___x_2222_);
lean_ctor_set(v_reuseFailAlloc_2228_, 1, v_k_2097_);
lean_ctor_set(v_reuseFailAlloc_2228_, 2, v_v_2098_);
lean_ctor_set(v_reuseFailAlloc_2228_, 3, v_r_2196_);
lean_ctor_set(v_reuseFailAlloc_2228_, 4, v_r_2196_);
v___x_2224_ = v_reuseFailAlloc_2228_;
goto v_reusejp_2223_;
}
v_reusejp_2223_:
{
lean_object* v___x_2226_; 
if (v_isShared_2103_ == 0)
{
lean_ctor_set(v___x_2102_, 4, v___x_2224_);
lean_ctor_set(v___x_2102_, 3, v_l_2195_);
lean_ctor_set(v___x_2102_, 2, v_v_2217_);
lean_ctor_set(v___x_2102_, 1, v_k_2216_);
lean_ctor_set(v___x_2102_, 0, v___x_2221_);
v___x_2226_ = v___x_2102_;
goto v_reusejp_2225_;
}
else
{
lean_object* v_reuseFailAlloc_2227_; 
v_reuseFailAlloc_2227_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2227_, 0, v___x_2221_);
lean_ctor_set(v_reuseFailAlloc_2227_, 1, v_k_2216_);
lean_ctor_set(v_reuseFailAlloc_2227_, 2, v_v_2217_);
lean_ctor_set(v_reuseFailAlloc_2227_, 3, v_l_2195_);
lean_ctor_set(v_reuseFailAlloc_2227_, 4, v___x_2224_);
v___x_2226_ = v_reuseFailAlloc_2227_;
goto v_reusejp_2225_;
}
v_reusejp_2225_:
{
return v___x_2226_;
}
}
}
}
}
else
{
lean_object* v_r_2233_; 
v_r_2233_ = lean_ctor_get(v___x_2105_, 4);
lean_inc(v_r_2233_);
if (!lean_is_scalar(v_r_2233_))
{
lean_object* v_k_2234_; lean_object* v_v_2235_; lean_object* v___x_2237_; uint8_t v_isShared_2238_; uint8_t v_isSharedCheck_2259_; 
lean_inc(v_l_2195_);
v_k_2234_ = lean_ctor_get(v___x_2105_, 1);
v_v_2235_ = lean_ctor_get(v___x_2105_, 2);
v_isSharedCheck_2259_ = !lean_is_exclusive(v___x_2105_);
if (v_isSharedCheck_2259_ == 0)
{
lean_object* v_unused_2260_; lean_object* v_unused_2261_; lean_object* v_unused_2262_; 
v_unused_2260_ = lean_ctor_get(v___x_2105_, 4);
lean_dec(v_unused_2260_);
v_unused_2261_ = lean_ctor_get(v___x_2105_, 3);
lean_dec(v_unused_2261_);
v_unused_2262_ = lean_ctor_get(v___x_2105_, 0);
lean_dec(v_unused_2262_);
v___x_2237_ = v___x_2105_;
v_isShared_2238_ = v_isSharedCheck_2259_;
goto v_resetjp_2236_;
}
else
{
lean_inc(v_v_2235_);
lean_inc(v_k_2234_);
lean_dec(v___x_2105_);
v___x_2237_ = lean_box(0);
v_isShared_2238_ = v_isSharedCheck_2259_;
goto v_resetjp_2236_;
}
v_resetjp_2236_:
{
lean_object* v_k_2239_; lean_object* v_v_2240_; lean_object* v___x_2242_; uint8_t v_isShared_2243_; uint8_t v_isSharedCheck_2255_; 
v_k_2239_ = lean_ctor_get(v_r_2233_, 1);
v_v_2240_ = lean_ctor_get(v_r_2233_, 2);
v_isSharedCheck_2255_ = !lean_is_exclusive(v_r_2233_);
if (v_isSharedCheck_2255_ == 0)
{
lean_object* v_unused_2256_; lean_object* v_unused_2257_; lean_object* v_unused_2258_; 
v_unused_2256_ = lean_ctor_get(v_r_2233_, 4);
lean_dec(v_unused_2256_);
v_unused_2257_ = lean_ctor_get(v_r_2233_, 3);
lean_dec(v_unused_2257_);
v_unused_2258_ = lean_ctor_get(v_r_2233_, 0);
lean_dec(v_unused_2258_);
v___x_2242_ = v_r_2233_;
v_isShared_2243_ = v_isSharedCheck_2255_;
goto v_resetjp_2241_;
}
else
{
lean_inc(v_v_2240_);
lean_inc(v_k_2239_);
lean_dec(v_r_2233_);
v___x_2242_ = lean_box(0);
v_isShared_2243_ = v_isSharedCheck_2255_;
goto v_resetjp_2241_;
}
v_resetjp_2241_:
{
lean_object* v___x_2244_; lean_object* v___x_2245_; lean_object* v___x_2247_; 
v___x_2244_ = lean_unsigned_to_nat(3u);
v___x_2245_ = lean_unsigned_to_nat(1u);
if (v_isShared_2243_ == 0)
{
lean_ctor_set(v___x_2242_, 4, v_l_2195_);
lean_ctor_set(v___x_2242_, 3, v_l_2195_);
lean_ctor_set(v___x_2242_, 2, v_v_2235_);
lean_ctor_set(v___x_2242_, 1, v_k_2234_);
lean_ctor_set(v___x_2242_, 0, v___x_2245_);
v___x_2247_ = v___x_2242_;
goto v_reusejp_2246_;
}
else
{
lean_object* v_reuseFailAlloc_2254_; 
v_reuseFailAlloc_2254_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2254_, 0, v___x_2245_);
lean_ctor_set(v_reuseFailAlloc_2254_, 1, v_k_2234_);
lean_ctor_set(v_reuseFailAlloc_2254_, 2, v_v_2235_);
lean_ctor_set(v_reuseFailAlloc_2254_, 3, v_l_2195_);
lean_ctor_set(v_reuseFailAlloc_2254_, 4, v_l_2195_);
v___x_2247_ = v_reuseFailAlloc_2254_;
goto v_reusejp_2246_;
}
v_reusejp_2246_:
{
lean_object* v___x_2249_; 
if (v_isShared_2238_ == 0)
{
lean_ctor_set(v___x_2237_, 4, v_l_2195_);
lean_ctor_set(v___x_2237_, 2, v_v_2098_);
lean_ctor_set(v___x_2237_, 1, v_k_2097_);
lean_ctor_set(v___x_2237_, 0, v___x_2245_);
v___x_2249_ = v___x_2237_;
goto v_reusejp_2248_;
}
else
{
lean_object* v_reuseFailAlloc_2253_; 
v_reuseFailAlloc_2253_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2253_, 0, v___x_2245_);
lean_ctor_set(v_reuseFailAlloc_2253_, 1, v_k_2097_);
lean_ctor_set(v_reuseFailAlloc_2253_, 2, v_v_2098_);
lean_ctor_set(v_reuseFailAlloc_2253_, 3, v_l_2195_);
lean_ctor_set(v_reuseFailAlloc_2253_, 4, v_l_2195_);
v___x_2249_ = v_reuseFailAlloc_2253_;
goto v_reusejp_2248_;
}
v_reusejp_2248_:
{
lean_object* v___x_2251_; 
if (v_isShared_2103_ == 0)
{
lean_ctor_set(v___x_2102_, 4, v___x_2249_);
lean_ctor_set(v___x_2102_, 3, v___x_2247_);
lean_ctor_set(v___x_2102_, 2, v_v_2240_);
lean_ctor_set(v___x_2102_, 1, v_k_2239_);
lean_ctor_set(v___x_2102_, 0, v___x_2244_);
v___x_2251_ = v___x_2102_;
goto v_reusejp_2250_;
}
else
{
lean_object* v_reuseFailAlloc_2252_; 
v_reuseFailAlloc_2252_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2252_, 0, v___x_2244_);
lean_ctor_set(v_reuseFailAlloc_2252_, 1, v_k_2239_);
lean_ctor_set(v_reuseFailAlloc_2252_, 2, v_v_2240_);
lean_ctor_set(v_reuseFailAlloc_2252_, 3, v___x_2247_);
lean_ctor_set(v_reuseFailAlloc_2252_, 4, v___x_2249_);
v___x_2251_ = v_reuseFailAlloc_2252_;
goto v_reusejp_2250_;
}
v_reusejp_2250_:
{
return v___x_2251_;
}
}
}
}
}
}
else
{
lean_object* v___x_2263_; lean_object* v___x_2265_; 
v___x_2263_ = lean_unsigned_to_nat(2u);
if (v_isShared_2103_ == 0)
{
lean_ctor_set(v___x_2102_, 4, v_r_2233_);
lean_ctor_set(v___x_2102_, 3, v___x_2105_);
lean_ctor_set(v___x_2102_, 0, v___x_2263_);
v___x_2265_ = v___x_2102_;
goto v_reusejp_2264_;
}
else
{
lean_object* v_reuseFailAlloc_2266_; 
v_reuseFailAlloc_2266_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2266_, 0, v___x_2263_);
lean_ctor_set(v_reuseFailAlloc_2266_, 1, v_k_2097_);
lean_ctor_set(v_reuseFailAlloc_2266_, 2, v_v_2098_);
lean_ctor_set(v_reuseFailAlloc_2266_, 3, v___x_2105_);
lean_ctor_set(v_reuseFailAlloc_2266_, 4, v_r_2233_);
v___x_2265_ = v_reuseFailAlloc_2266_;
goto v_reusejp_2264_;
}
v_reusejp_2264_:
{
return v___x_2265_;
}
}
}
}
else
{
lean_object* v___x_2267_; lean_object* v___x_2269_; 
v___x_2267_ = lean_unsigned_to_nat(1u);
if (v_isShared_2103_ == 0)
{
lean_ctor_set(v___x_2102_, 4, v___x_2105_);
lean_ctor_set(v___x_2102_, 3, v___x_2105_);
lean_ctor_set(v___x_2102_, 0, v___x_2267_);
v___x_2269_ = v___x_2102_;
goto v_reusejp_2268_;
}
else
{
lean_object* v_reuseFailAlloc_2270_; 
v_reuseFailAlloc_2270_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2270_, 0, v___x_2267_);
lean_ctor_set(v_reuseFailAlloc_2270_, 1, v_k_2097_);
lean_ctor_set(v_reuseFailAlloc_2270_, 2, v_v_2098_);
lean_ctor_set(v_reuseFailAlloc_2270_, 3, v___x_2105_);
lean_ctor_set(v_reuseFailAlloc_2270_, 4, v___x_2105_);
v___x_2269_ = v_reuseFailAlloc_2270_;
goto v_reusejp_2268_;
}
v_reusejp_2268_:
{
return v___x_2269_;
}
}
}
}
case 1:
{
lean_object* v___x_2272_; 
lean_dec(v_v_2098_);
lean_dec(v_k_2097_);
if (v_isShared_2103_ == 0)
{
lean_ctor_set(v___x_2102_, 2, v_v_2094_);
lean_ctor_set(v___x_2102_, 1, v_k_2093_);
v___x_2272_ = v___x_2102_;
goto v_reusejp_2271_;
}
else
{
lean_object* v_reuseFailAlloc_2273_; 
v_reuseFailAlloc_2273_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2273_, 0, v_size_2096_);
lean_ctor_set(v_reuseFailAlloc_2273_, 1, v_k_2093_);
lean_ctor_set(v_reuseFailAlloc_2273_, 2, v_v_2094_);
lean_ctor_set(v_reuseFailAlloc_2273_, 3, v_l_2099_);
lean_ctor_set(v_reuseFailAlloc_2273_, 4, v_r_2100_);
v___x_2272_ = v_reuseFailAlloc_2273_;
goto v_reusejp_2271_;
}
v_reusejp_2271_:
{
return v___x_2272_;
}
}
case 2:
{
lean_object* v___x_2274_; 
lean_dec(v_size_2096_);
v___x_2274_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg(v_k_2093_, v_v_2094_, v_r_2100_);
if (!lean_is_scalar(v_l_2099_))
{
if (!lean_is_scalar(v___x_2274_))
{
lean_object* v_size_2275_; lean_object* v_size_2276_; lean_object* v_k_2277_; lean_object* v_v_2278_; lean_object* v_l_2279_; lean_object* v_r_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; uint8_t v___x_2283_; 
v_size_2275_ = lean_ctor_get(v_l_2099_, 0);
v_size_2276_ = lean_ctor_get(v___x_2274_, 0);
v_k_2277_ = lean_ctor_get(v___x_2274_, 1);
v_v_2278_ = lean_ctor_get(v___x_2274_, 2);
v_l_2279_ = lean_ctor_get(v___x_2274_, 3);
lean_inc(v_l_2279_);
v_r_2280_ = lean_ctor_get(v___x_2274_, 4);
v___x_2281_ = lean_unsigned_to_nat(3u);
v___x_2282_ = lean_nat_mul(v___x_2281_, v_size_2275_);
v___x_2283_ = lean_nat_dec_lt(v___x_2282_, v_size_2276_);
lean_dec(v___x_2282_);
if (v___x_2283_ == 0)
{
lean_object* v___x_2284_; lean_object* v___x_2285_; lean_object* v___x_2286_; lean_object* v___x_2288_; 
lean_dec(v_l_2279_);
v___x_2284_ = lean_unsigned_to_nat(1u);
v___x_2285_ = lean_nat_add(v___x_2284_, v_size_2275_);
v___x_2286_ = lean_nat_add(v___x_2285_, v_size_2276_);
lean_dec(v___x_2285_);
if (v_isShared_2103_ == 0)
{
lean_ctor_set(v___x_2102_, 4, v___x_2274_);
lean_ctor_set(v___x_2102_, 0, v___x_2286_);
v___x_2288_ = v___x_2102_;
goto v_reusejp_2287_;
}
else
{
lean_object* v_reuseFailAlloc_2289_; 
v_reuseFailAlloc_2289_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2289_, 0, v___x_2286_);
lean_ctor_set(v_reuseFailAlloc_2289_, 1, v_k_2097_);
lean_ctor_set(v_reuseFailAlloc_2289_, 2, v_v_2098_);
lean_ctor_set(v_reuseFailAlloc_2289_, 3, v_l_2099_);
lean_ctor_set(v_reuseFailAlloc_2289_, 4, v___x_2274_);
v___x_2288_ = v_reuseFailAlloc_2289_;
goto v_reusejp_2287_;
}
v_reusejp_2287_:
{
return v___x_2288_;
}
}
else
{
lean_object* v___x_2291_; uint8_t v_isShared_2292_; uint8_t v_isSharedCheck_2350_; 
lean_inc(v_r_2280_);
lean_inc(v_v_2278_);
lean_inc(v_k_2277_);
lean_inc(v_size_2276_);
v_isSharedCheck_2350_ = !lean_is_exclusive(v___x_2274_);
if (v_isSharedCheck_2350_ == 0)
{
lean_object* v_unused_2351_; lean_object* v_unused_2352_; lean_object* v_unused_2353_; lean_object* v_unused_2354_; lean_object* v_unused_2355_; 
v_unused_2351_ = lean_ctor_get(v___x_2274_, 4);
lean_dec(v_unused_2351_);
v_unused_2352_ = lean_ctor_get(v___x_2274_, 3);
lean_dec(v_unused_2352_);
v_unused_2353_ = lean_ctor_get(v___x_2274_, 2);
lean_dec(v_unused_2353_);
v_unused_2354_ = lean_ctor_get(v___x_2274_, 1);
lean_dec(v_unused_2354_);
v_unused_2355_ = lean_ctor_get(v___x_2274_, 0);
lean_dec(v_unused_2355_);
v___x_2291_ = v___x_2274_;
v_isShared_2292_ = v_isSharedCheck_2350_;
goto v_resetjp_2290_;
}
else
{
lean_dec(v___x_2274_);
v___x_2291_ = lean_box(0);
v_isShared_2292_ = v_isSharedCheck_2350_;
goto v_resetjp_2290_;
}
v_resetjp_2290_:
{
if (!lean_is_scalar(v_l_2279_))
{
if (!lean_is_scalar(v_r_2280_))
{
lean_object* v_size_2293_; lean_object* v_k_2294_; lean_object* v_v_2295_; lean_object* v_l_2296_; lean_object* v_r_2297_; lean_object* v_size_2298_; lean_object* v___x_2299_; lean_object* v___x_2300_; uint8_t v___x_2301_; 
v_size_2293_ = lean_ctor_get(v_l_2279_, 0);
v_k_2294_ = lean_ctor_get(v_l_2279_, 1);
v_v_2295_ = lean_ctor_get(v_l_2279_, 2);
v_l_2296_ = lean_ctor_get(v_l_2279_, 3);
v_r_2297_ = lean_ctor_get(v_l_2279_, 4);
v_size_2298_ = lean_ctor_get(v_r_2280_, 0);
v___x_2299_ = lean_unsigned_to_nat(2u);
v___x_2300_ = lean_nat_mul(v___x_2299_, v_size_2298_);
v___x_2301_ = lean_nat_dec_lt(v_size_2293_, v___x_2300_);
lean_dec(v___x_2300_);
if (v___x_2301_ == 0)
{
lean_object* v___x_2303_; uint8_t v_isShared_2304_; uint8_t v_isSharedCheck_2330_; 
lean_inc(v_r_2297_);
lean_inc(v_l_2296_);
lean_inc(v_v_2295_);
lean_inc(v_k_2294_);
v_isSharedCheck_2330_ = !lean_is_exclusive(v_l_2279_);
if (v_isSharedCheck_2330_ == 0)
{
lean_object* v_unused_2331_; lean_object* v_unused_2332_; lean_object* v_unused_2333_; lean_object* v_unused_2334_; lean_object* v_unused_2335_; 
v_unused_2331_ = lean_ctor_get(v_l_2279_, 4);
lean_dec(v_unused_2331_);
v_unused_2332_ = lean_ctor_get(v_l_2279_, 3);
lean_dec(v_unused_2332_);
v_unused_2333_ = lean_ctor_get(v_l_2279_, 2);
lean_dec(v_unused_2333_);
v_unused_2334_ = lean_ctor_get(v_l_2279_, 1);
lean_dec(v_unused_2334_);
v_unused_2335_ = lean_ctor_get(v_l_2279_, 0);
lean_dec(v_unused_2335_);
v___x_2303_ = v_l_2279_;
v_isShared_2304_ = v_isSharedCheck_2330_;
goto v_resetjp_2302_;
}
else
{
lean_dec(v_l_2279_);
v___x_2303_ = lean_box(0);
v_isShared_2304_ = v_isSharedCheck_2330_;
goto v_resetjp_2302_;
}
v_resetjp_2302_:
{
lean_object* v___x_2305_; lean_object* v___x_2306_; lean_object* v___x_2307_; lean_object* v___y_2309_; lean_object* v___y_2310_; lean_object* v___y_2311_; lean_object* v___y_2320_; 
v___x_2305_ = lean_unsigned_to_nat(1u);
v___x_2306_ = lean_nat_add(v___x_2305_, v_size_2275_);
v___x_2307_ = lean_nat_add(v___x_2306_, v_size_2276_);
lean_dec(v_size_2276_);
if (!lean_is_scalar(v_l_2296_))
{
lean_object* v_size_2328_; 
v_size_2328_ = lean_ctor_get(v_l_2296_, 0);
lean_inc(v_size_2328_);
v___y_2320_ = v_size_2328_;
goto v___jp_2319_;
}
else
{
lean_object* v___x_2329_; 
v___x_2329_ = lean_unsigned_to_nat(0u);
v___y_2320_ = v___x_2329_;
goto v___jp_2319_;
}
v___jp_2308_:
{
lean_object* v___x_2312_; lean_object* v___x_2314_; 
v___x_2312_ = lean_nat_add(v___y_2309_, v___y_2311_);
lean_dec(v___y_2311_);
lean_dec(v___y_2309_);
if (v_isShared_2304_ == 0)
{
lean_ctor_set(v___x_2303_, 4, v_r_2280_);
lean_ctor_set(v___x_2303_, 3, v_r_2297_);
lean_ctor_set(v___x_2303_, 2, v_v_2278_);
lean_ctor_set(v___x_2303_, 1, v_k_2277_);
lean_ctor_set(v___x_2303_, 0, v___x_2312_);
v___x_2314_ = v___x_2303_;
goto v_reusejp_2313_;
}
else
{
lean_object* v_reuseFailAlloc_2318_; 
v_reuseFailAlloc_2318_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2318_, 0, v___x_2312_);
lean_ctor_set(v_reuseFailAlloc_2318_, 1, v_k_2277_);
lean_ctor_set(v_reuseFailAlloc_2318_, 2, v_v_2278_);
lean_ctor_set(v_reuseFailAlloc_2318_, 3, v_r_2297_);
lean_ctor_set(v_reuseFailAlloc_2318_, 4, v_r_2280_);
v___x_2314_ = v_reuseFailAlloc_2318_;
goto v_reusejp_2313_;
}
v_reusejp_2313_:
{
lean_object* v___x_2316_; 
if (v_isShared_2292_ == 0)
{
lean_ctor_set(v___x_2291_, 4, v___x_2314_);
lean_ctor_set(v___x_2291_, 3, v___y_2310_);
lean_ctor_set(v___x_2291_, 2, v_v_2295_);
lean_ctor_set(v___x_2291_, 1, v_k_2294_);
lean_ctor_set(v___x_2291_, 0, v___x_2307_);
v___x_2316_ = v___x_2291_;
goto v_reusejp_2315_;
}
else
{
lean_object* v_reuseFailAlloc_2317_; 
v_reuseFailAlloc_2317_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2317_, 0, v___x_2307_);
lean_ctor_set(v_reuseFailAlloc_2317_, 1, v_k_2294_);
lean_ctor_set(v_reuseFailAlloc_2317_, 2, v_v_2295_);
lean_ctor_set(v_reuseFailAlloc_2317_, 3, v___y_2310_);
lean_ctor_set(v_reuseFailAlloc_2317_, 4, v___x_2314_);
v___x_2316_ = v_reuseFailAlloc_2317_;
goto v_reusejp_2315_;
}
v_reusejp_2315_:
{
return v___x_2316_;
}
}
}
v___jp_2319_:
{
lean_object* v___x_2321_; lean_object* v___x_2323_; 
v___x_2321_ = lean_nat_add(v___x_2306_, v___y_2320_);
lean_dec(v___y_2320_);
lean_dec(v___x_2306_);
if (v_isShared_2103_ == 0)
{
lean_ctor_set(v___x_2102_, 4, v_l_2296_);
lean_ctor_set(v___x_2102_, 0, v___x_2321_);
v___x_2323_ = v___x_2102_;
goto v_reusejp_2322_;
}
else
{
lean_object* v_reuseFailAlloc_2327_; 
v_reuseFailAlloc_2327_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2327_, 0, v___x_2321_);
lean_ctor_set(v_reuseFailAlloc_2327_, 1, v_k_2097_);
lean_ctor_set(v_reuseFailAlloc_2327_, 2, v_v_2098_);
lean_ctor_set(v_reuseFailAlloc_2327_, 3, v_l_2099_);
lean_ctor_set(v_reuseFailAlloc_2327_, 4, v_l_2296_);
v___x_2323_ = v_reuseFailAlloc_2327_;
goto v_reusejp_2322_;
}
v_reusejp_2322_:
{
lean_object* v___x_2324_; 
v___x_2324_ = lean_nat_add(v___x_2305_, v_size_2298_);
if (!lean_is_scalar(v_r_2297_))
{
lean_object* v_size_2325_; 
v_size_2325_ = lean_ctor_get(v_r_2297_, 0);
lean_inc(v_size_2325_);
v___y_2309_ = v___x_2324_;
v___y_2310_ = v___x_2323_;
v___y_2311_ = v_size_2325_;
goto v___jp_2308_;
}
else
{
lean_object* v___x_2326_; 
v___x_2326_ = lean_unsigned_to_nat(0u);
v___y_2309_ = v___x_2324_;
v___y_2310_ = v___x_2323_;
v___y_2311_ = v___x_2326_;
goto v___jp_2308_;
}
}
}
}
}
else
{
lean_object* v___x_2336_; lean_object* v___x_2337_; lean_object* v___x_2338_; lean_object* v___x_2339_; lean_object* v___x_2341_; 
v___x_2336_ = lean_unsigned_to_nat(1u);
v___x_2337_ = lean_nat_add(v___x_2336_, v_size_2275_);
v___x_2338_ = lean_nat_add(v___x_2337_, v_size_2276_);
lean_dec(v_size_2276_);
v___x_2339_ = lean_nat_add(v___x_2337_, v_size_2293_);
lean_dec(v___x_2337_);
if (v_isShared_2292_ == 0)
{
lean_ctor_set(v___x_2291_, 4, v_l_2279_);
lean_ctor_set(v___x_2291_, 3, v_l_2099_);
lean_ctor_set(v___x_2291_, 2, v_v_2098_);
lean_ctor_set(v___x_2291_, 1, v_k_2097_);
lean_ctor_set(v___x_2291_, 0, v___x_2339_);
v___x_2341_ = v___x_2291_;
goto v_reusejp_2340_;
}
else
{
lean_object* v_reuseFailAlloc_2345_; 
v_reuseFailAlloc_2345_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2345_, 0, v___x_2339_);
lean_ctor_set(v_reuseFailAlloc_2345_, 1, v_k_2097_);
lean_ctor_set(v_reuseFailAlloc_2345_, 2, v_v_2098_);
lean_ctor_set(v_reuseFailAlloc_2345_, 3, v_l_2099_);
lean_ctor_set(v_reuseFailAlloc_2345_, 4, v_l_2279_);
v___x_2341_ = v_reuseFailAlloc_2345_;
goto v_reusejp_2340_;
}
v_reusejp_2340_:
{
lean_object* v___x_2343_; 
if (v_isShared_2103_ == 0)
{
lean_ctor_set(v___x_2102_, 4, v_r_2280_);
lean_ctor_set(v___x_2102_, 3, v___x_2341_);
lean_ctor_set(v___x_2102_, 2, v_v_2278_);
lean_ctor_set(v___x_2102_, 1, v_k_2277_);
lean_ctor_set(v___x_2102_, 0, v___x_2338_);
v___x_2343_ = v___x_2102_;
goto v_reusejp_2342_;
}
else
{
lean_object* v_reuseFailAlloc_2344_; 
v_reuseFailAlloc_2344_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2344_, 0, v___x_2338_);
lean_ctor_set(v_reuseFailAlloc_2344_, 1, v_k_2277_);
lean_ctor_set(v_reuseFailAlloc_2344_, 2, v_v_2278_);
lean_ctor_set(v_reuseFailAlloc_2344_, 3, v___x_2341_);
lean_ctor_set(v_reuseFailAlloc_2344_, 4, v_r_2280_);
v___x_2343_ = v_reuseFailAlloc_2344_;
goto v_reusejp_2342_;
}
v_reusejp_2342_:
{
return v___x_2343_;
}
}
}
}
else
{
lean_object* v___x_2346_; lean_object* v___x_2347_; 
lean_dec_ref_known(v_l_2279_, 5);
lean_del_object(v___x_2291_);
lean_dec(v_v_2278_);
lean_dec(v_k_2277_);
lean_dec(v_size_2276_);
lean_dec_ref_known(v_l_2099_, 5);
lean_del_object(v___x_2102_);
lean_dec(v_v_2098_);
lean_dec(v_k_2097_);
v___x_2346_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__7, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__7_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__7);
v___x_2347_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2_spec__4___redArg(v___x_2346_);
return v___x_2347_;
}
}
else
{
lean_object* v___x_2348_; lean_object* v___x_2349_; 
lean_del_object(v___x_2291_);
lean_dec(v_r_2280_);
lean_dec(v_v_2278_);
lean_dec(v_k_2277_);
lean_dec(v_size_2276_);
lean_dec_ref_known(v_l_2099_, 5);
lean_del_object(v___x_2102_);
lean_dec(v_v_2098_);
lean_dec(v_k_2097_);
v___x_2348_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__8, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__8_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg___closed__8);
v___x_2349_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2_spec__4___redArg(v___x_2348_);
return v___x_2349_;
}
}
}
}
else
{
lean_object* v_size_2356_; lean_object* v___x_2357_; lean_object* v___x_2358_; lean_object* v___x_2360_; 
v_size_2356_ = lean_ctor_get(v_l_2099_, 0);
v___x_2357_ = lean_unsigned_to_nat(1u);
v___x_2358_ = lean_nat_add(v___x_2357_, v_size_2356_);
if (v_isShared_2103_ == 0)
{
lean_ctor_set(v___x_2102_, 4, v___x_2274_);
lean_ctor_set(v___x_2102_, 0, v___x_2358_);
v___x_2360_ = v___x_2102_;
goto v_reusejp_2359_;
}
else
{
lean_object* v_reuseFailAlloc_2361_; 
v_reuseFailAlloc_2361_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2361_, 0, v___x_2358_);
lean_ctor_set(v_reuseFailAlloc_2361_, 1, v_k_2097_);
lean_ctor_set(v_reuseFailAlloc_2361_, 2, v_v_2098_);
lean_ctor_set(v_reuseFailAlloc_2361_, 3, v_l_2099_);
lean_ctor_set(v_reuseFailAlloc_2361_, 4, v___x_2274_);
v___x_2360_ = v_reuseFailAlloc_2361_;
goto v_reusejp_2359_;
}
v_reusejp_2359_:
{
return v___x_2360_;
}
}
}
else
{
if (!lean_is_scalar(v___x_2274_))
{
lean_object* v_l_2362_; 
v_l_2362_ = lean_ctor_get(v___x_2274_, 3);
lean_inc(v_l_2362_);
if (!lean_is_scalar(v_l_2362_))
{
lean_object* v_r_2363_; 
v_r_2363_ = lean_ctor_get(v___x_2274_, 4);
lean_inc(v_r_2363_);
if (!lean_is_scalar(v_r_2363_))
{
lean_object* v_size_2364_; lean_object* v_k_2365_; lean_object* v_v_2366_; lean_object* v___x_2368_; uint8_t v_isShared_2369_; uint8_t v_isSharedCheck_2380_; 
v_size_2364_ = lean_ctor_get(v___x_2274_, 0);
v_k_2365_ = lean_ctor_get(v___x_2274_, 1);
v_v_2366_ = lean_ctor_get(v___x_2274_, 2);
v_isSharedCheck_2380_ = !lean_is_exclusive(v___x_2274_);
if (v_isSharedCheck_2380_ == 0)
{
lean_object* v_unused_2381_; lean_object* v_unused_2382_; 
v_unused_2381_ = lean_ctor_get(v___x_2274_, 4);
lean_dec(v_unused_2381_);
v_unused_2382_ = lean_ctor_get(v___x_2274_, 3);
lean_dec(v_unused_2382_);
v___x_2368_ = v___x_2274_;
v_isShared_2369_ = v_isSharedCheck_2380_;
goto v_resetjp_2367_;
}
else
{
lean_inc(v_v_2366_);
lean_inc(v_k_2365_);
lean_inc(v_size_2364_);
lean_dec(v___x_2274_);
v___x_2368_ = lean_box(0);
v_isShared_2369_ = v_isSharedCheck_2380_;
goto v_resetjp_2367_;
}
v_resetjp_2367_:
{
lean_object* v_size_2370_; lean_object* v___x_2371_; lean_object* v___x_2372_; lean_object* v___x_2373_; lean_object* v___x_2375_; 
v_size_2370_ = lean_ctor_get(v_l_2362_, 0);
v___x_2371_ = lean_unsigned_to_nat(1u);
v___x_2372_ = lean_nat_add(v___x_2371_, v_size_2364_);
lean_dec(v_size_2364_);
v___x_2373_ = lean_nat_add(v___x_2371_, v_size_2370_);
if (v_isShared_2369_ == 0)
{
lean_ctor_set(v___x_2368_, 4, v_l_2362_);
lean_ctor_set(v___x_2368_, 3, v_l_2099_);
lean_ctor_set(v___x_2368_, 2, v_v_2098_);
lean_ctor_set(v___x_2368_, 1, v_k_2097_);
lean_ctor_set(v___x_2368_, 0, v___x_2373_);
v___x_2375_ = v___x_2368_;
goto v_reusejp_2374_;
}
else
{
lean_object* v_reuseFailAlloc_2379_; 
v_reuseFailAlloc_2379_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2379_, 0, v___x_2373_);
lean_ctor_set(v_reuseFailAlloc_2379_, 1, v_k_2097_);
lean_ctor_set(v_reuseFailAlloc_2379_, 2, v_v_2098_);
lean_ctor_set(v_reuseFailAlloc_2379_, 3, v_l_2099_);
lean_ctor_set(v_reuseFailAlloc_2379_, 4, v_l_2362_);
v___x_2375_ = v_reuseFailAlloc_2379_;
goto v_reusejp_2374_;
}
v_reusejp_2374_:
{
lean_object* v___x_2377_; 
if (v_isShared_2103_ == 0)
{
lean_ctor_set(v___x_2102_, 4, v_r_2363_);
lean_ctor_set(v___x_2102_, 3, v___x_2375_);
lean_ctor_set(v___x_2102_, 2, v_v_2366_);
lean_ctor_set(v___x_2102_, 1, v_k_2365_);
lean_ctor_set(v___x_2102_, 0, v___x_2372_);
v___x_2377_ = v___x_2102_;
goto v_reusejp_2376_;
}
else
{
lean_object* v_reuseFailAlloc_2378_; 
v_reuseFailAlloc_2378_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2378_, 0, v___x_2372_);
lean_ctor_set(v_reuseFailAlloc_2378_, 1, v_k_2365_);
lean_ctor_set(v_reuseFailAlloc_2378_, 2, v_v_2366_);
lean_ctor_set(v_reuseFailAlloc_2378_, 3, v___x_2375_);
lean_ctor_set(v_reuseFailAlloc_2378_, 4, v_r_2363_);
v___x_2377_ = v_reuseFailAlloc_2378_;
goto v_reusejp_2376_;
}
v_reusejp_2376_:
{
return v___x_2377_;
}
}
}
}
else
{
lean_object* v_k_2383_; lean_object* v_v_2384_; lean_object* v___x_2386_; uint8_t v_isShared_2387_; uint8_t v_isSharedCheck_2408_; 
v_k_2383_ = lean_ctor_get(v___x_2274_, 1);
v_v_2384_ = lean_ctor_get(v___x_2274_, 2);
v_isSharedCheck_2408_ = !lean_is_exclusive(v___x_2274_);
if (v_isSharedCheck_2408_ == 0)
{
lean_object* v_unused_2409_; lean_object* v_unused_2410_; lean_object* v_unused_2411_; 
v_unused_2409_ = lean_ctor_get(v___x_2274_, 4);
lean_dec(v_unused_2409_);
v_unused_2410_ = lean_ctor_get(v___x_2274_, 3);
lean_dec(v_unused_2410_);
v_unused_2411_ = lean_ctor_get(v___x_2274_, 0);
lean_dec(v_unused_2411_);
v___x_2386_ = v___x_2274_;
v_isShared_2387_ = v_isSharedCheck_2408_;
goto v_resetjp_2385_;
}
else
{
lean_inc(v_v_2384_);
lean_inc(v_k_2383_);
lean_dec(v___x_2274_);
v___x_2386_ = lean_box(0);
v_isShared_2387_ = v_isSharedCheck_2408_;
goto v_resetjp_2385_;
}
v_resetjp_2385_:
{
lean_object* v_k_2388_; lean_object* v_v_2389_; lean_object* v___x_2391_; uint8_t v_isShared_2392_; uint8_t v_isSharedCheck_2404_; 
v_k_2388_ = lean_ctor_get(v_l_2362_, 1);
v_v_2389_ = lean_ctor_get(v_l_2362_, 2);
v_isSharedCheck_2404_ = !lean_is_exclusive(v_l_2362_);
if (v_isSharedCheck_2404_ == 0)
{
lean_object* v_unused_2405_; lean_object* v_unused_2406_; lean_object* v_unused_2407_; 
v_unused_2405_ = lean_ctor_get(v_l_2362_, 4);
lean_dec(v_unused_2405_);
v_unused_2406_ = lean_ctor_get(v_l_2362_, 3);
lean_dec(v_unused_2406_);
v_unused_2407_ = lean_ctor_get(v_l_2362_, 0);
lean_dec(v_unused_2407_);
v___x_2391_ = v_l_2362_;
v_isShared_2392_ = v_isSharedCheck_2404_;
goto v_resetjp_2390_;
}
else
{
lean_inc(v_v_2389_);
lean_inc(v_k_2388_);
lean_dec(v_l_2362_);
v___x_2391_ = lean_box(0);
v_isShared_2392_ = v_isSharedCheck_2404_;
goto v_resetjp_2390_;
}
v_resetjp_2390_:
{
lean_object* v___x_2393_; lean_object* v___x_2394_; lean_object* v___x_2396_; 
v___x_2393_ = lean_unsigned_to_nat(3u);
v___x_2394_ = lean_unsigned_to_nat(1u);
if (v_isShared_2392_ == 0)
{
lean_ctor_set(v___x_2391_, 4, v_r_2363_);
lean_ctor_set(v___x_2391_, 3, v_r_2363_);
lean_ctor_set(v___x_2391_, 2, v_v_2098_);
lean_ctor_set(v___x_2391_, 1, v_k_2097_);
lean_ctor_set(v___x_2391_, 0, v___x_2394_);
v___x_2396_ = v___x_2391_;
goto v_reusejp_2395_;
}
else
{
lean_object* v_reuseFailAlloc_2403_; 
v_reuseFailAlloc_2403_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2403_, 0, v___x_2394_);
lean_ctor_set(v_reuseFailAlloc_2403_, 1, v_k_2097_);
lean_ctor_set(v_reuseFailAlloc_2403_, 2, v_v_2098_);
lean_ctor_set(v_reuseFailAlloc_2403_, 3, v_r_2363_);
lean_ctor_set(v_reuseFailAlloc_2403_, 4, v_r_2363_);
v___x_2396_ = v_reuseFailAlloc_2403_;
goto v_reusejp_2395_;
}
v_reusejp_2395_:
{
lean_object* v___x_2398_; 
if (v_isShared_2387_ == 0)
{
lean_ctor_set(v___x_2386_, 3, v_r_2363_);
lean_ctor_set(v___x_2386_, 0, v___x_2394_);
v___x_2398_ = v___x_2386_;
goto v_reusejp_2397_;
}
else
{
lean_object* v_reuseFailAlloc_2402_; 
v_reuseFailAlloc_2402_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2402_, 0, v___x_2394_);
lean_ctor_set(v_reuseFailAlloc_2402_, 1, v_k_2383_);
lean_ctor_set(v_reuseFailAlloc_2402_, 2, v_v_2384_);
lean_ctor_set(v_reuseFailAlloc_2402_, 3, v_r_2363_);
lean_ctor_set(v_reuseFailAlloc_2402_, 4, v_r_2363_);
v___x_2398_ = v_reuseFailAlloc_2402_;
goto v_reusejp_2397_;
}
v_reusejp_2397_:
{
lean_object* v___x_2400_; 
if (v_isShared_2103_ == 0)
{
lean_ctor_set(v___x_2102_, 4, v___x_2398_);
lean_ctor_set(v___x_2102_, 3, v___x_2396_);
lean_ctor_set(v___x_2102_, 2, v_v_2389_);
lean_ctor_set(v___x_2102_, 1, v_k_2388_);
lean_ctor_set(v___x_2102_, 0, v___x_2393_);
v___x_2400_ = v___x_2102_;
goto v_reusejp_2399_;
}
else
{
lean_object* v_reuseFailAlloc_2401_; 
v_reuseFailAlloc_2401_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2401_, 0, v___x_2393_);
lean_ctor_set(v_reuseFailAlloc_2401_, 1, v_k_2388_);
lean_ctor_set(v_reuseFailAlloc_2401_, 2, v_v_2389_);
lean_ctor_set(v_reuseFailAlloc_2401_, 3, v___x_2396_);
lean_ctor_set(v_reuseFailAlloc_2401_, 4, v___x_2398_);
v___x_2400_ = v_reuseFailAlloc_2401_;
goto v_reusejp_2399_;
}
v_reusejp_2399_:
{
return v___x_2400_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_2412_; 
v_r_2412_ = lean_ctor_get(v___x_2274_, 4);
lean_inc(v_r_2412_);
if (!lean_is_scalar(v_r_2412_))
{
lean_object* v_k_2413_; lean_object* v_v_2414_; lean_object* v___x_2416_; uint8_t v_isShared_2417_; uint8_t v_isSharedCheck_2426_; 
v_k_2413_ = lean_ctor_get(v___x_2274_, 1);
v_v_2414_ = lean_ctor_get(v___x_2274_, 2);
v_isSharedCheck_2426_ = !lean_is_exclusive(v___x_2274_);
if (v_isSharedCheck_2426_ == 0)
{
lean_object* v_unused_2427_; lean_object* v_unused_2428_; lean_object* v_unused_2429_; 
v_unused_2427_ = lean_ctor_get(v___x_2274_, 4);
lean_dec(v_unused_2427_);
v_unused_2428_ = lean_ctor_get(v___x_2274_, 3);
lean_dec(v_unused_2428_);
v_unused_2429_ = lean_ctor_get(v___x_2274_, 0);
lean_dec(v_unused_2429_);
v___x_2416_ = v___x_2274_;
v_isShared_2417_ = v_isSharedCheck_2426_;
goto v_resetjp_2415_;
}
else
{
lean_inc(v_v_2414_);
lean_inc(v_k_2413_);
lean_dec(v___x_2274_);
v___x_2416_ = lean_box(0);
v_isShared_2417_ = v_isSharedCheck_2426_;
goto v_resetjp_2415_;
}
v_resetjp_2415_:
{
lean_object* v___x_2418_; lean_object* v___x_2419_; lean_object* v___x_2421_; 
v___x_2418_ = lean_unsigned_to_nat(3u);
v___x_2419_ = lean_unsigned_to_nat(1u);
if (v_isShared_2417_ == 0)
{
lean_ctor_set(v___x_2416_, 4, v_l_2362_);
lean_ctor_set(v___x_2416_, 2, v_v_2098_);
lean_ctor_set(v___x_2416_, 1, v_k_2097_);
lean_ctor_set(v___x_2416_, 0, v___x_2419_);
v___x_2421_ = v___x_2416_;
goto v_reusejp_2420_;
}
else
{
lean_object* v_reuseFailAlloc_2425_; 
v_reuseFailAlloc_2425_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2425_, 0, v___x_2419_);
lean_ctor_set(v_reuseFailAlloc_2425_, 1, v_k_2097_);
lean_ctor_set(v_reuseFailAlloc_2425_, 2, v_v_2098_);
lean_ctor_set(v_reuseFailAlloc_2425_, 3, v_l_2362_);
lean_ctor_set(v_reuseFailAlloc_2425_, 4, v_l_2362_);
v___x_2421_ = v_reuseFailAlloc_2425_;
goto v_reusejp_2420_;
}
v_reusejp_2420_:
{
lean_object* v___x_2423_; 
if (v_isShared_2103_ == 0)
{
lean_ctor_set(v___x_2102_, 4, v_r_2412_);
lean_ctor_set(v___x_2102_, 3, v___x_2421_);
lean_ctor_set(v___x_2102_, 2, v_v_2414_);
lean_ctor_set(v___x_2102_, 1, v_k_2413_);
lean_ctor_set(v___x_2102_, 0, v___x_2418_);
v___x_2423_ = v___x_2102_;
goto v_reusejp_2422_;
}
else
{
lean_object* v_reuseFailAlloc_2424_; 
v_reuseFailAlloc_2424_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2424_, 0, v___x_2418_);
lean_ctor_set(v_reuseFailAlloc_2424_, 1, v_k_2413_);
lean_ctor_set(v_reuseFailAlloc_2424_, 2, v_v_2414_);
lean_ctor_set(v_reuseFailAlloc_2424_, 3, v___x_2421_);
lean_ctor_set(v_reuseFailAlloc_2424_, 4, v_r_2412_);
v___x_2423_ = v_reuseFailAlloc_2424_;
goto v_reusejp_2422_;
}
v_reusejp_2422_:
{
return v___x_2423_;
}
}
}
}
else
{
lean_object* v___x_2430_; lean_object* v___x_2432_; 
v___x_2430_ = lean_unsigned_to_nat(2u);
if (v_isShared_2103_ == 0)
{
lean_ctor_set(v___x_2102_, 4, v___x_2274_);
lean_ctor_set(v___x_2102_, 3, v_r_2412_);
lean_ctor_set(v___x_2102_, 0, v___x_2430_);
v___x_2432_ = v___x_2102_;
goto v_reusejp_2431_;
}
else
{
lean_object* v_reuseFailAlloc_2433_; 
v_reuseFailAlloc_2433_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2433_, 0, v___x_2430_);
lean_ctor_set(v_reuseFailAlloc_2433_, 1, v_k_2097_);
lean_ctor_set(v_reuseFailAlloc_2433_, 2, v_v_2098_);
lean_ctor_set(v_reuseFailAlloc_2433_, 3, v_r_2412_);
lean_ctor_set(v_reuseFailAlloc_2433_, 4, v___x_2274_);
v___x_2432_ = v_reuseFailAlloc_2433_;
goto v_reusejp_2431_;
}
v_reusejp_2431_:
{
return v___x_2432_;
}
}
}
}
else
{
lean_object* v___x_2434_; lean_object* v___x_2436_; 
v___x_2434_ = lean_unsigned_to_nat(1u);
if (v_isShared_2103_ == 0)
{
lean_ctor_set(v___x_2102_, 4, v___x_2274_);
lean_ctor_set(v___x_2102_, 3, v___x_2274_);
lean_ctor_set(v___x_2102_, 0, v___x_2434_);
v___x_2436_ = v___x_2102_;
goto v_reusejp_2435_;
}
else
{
lean_object* v_reuseFailAlloc_2437_; 
v_reuseFailAlloc_2437_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2437_, 0, v___x_2434_);
lean_ctor_set(v_reuseFailAlloc_2437_, 1, v_k_2097_);
lean_ctor_set(v_reuseFailAlloc_2437_, 2, v_v_2098_);
lean_ctor_set(v_reuseFailAlloc_2437_, 3, v___x_2274_);
lean_ctor_set(v_reuseFailAlloc_2437_, 4, v___x_2274_);
v___x_2436_ = v_reuseFailAlloc_2437_;
goto v_reusejp_2435_;
}
v_reusejp_2435_:
{
return v___x_2436_;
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
lean_object* v___x_2439_; lean_object* v___x_2440_; 
v___x_2439_ = lean_unsigned_to_nat(1u);
v___x_2440_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2440_, 0, v___x_2439_);
lean_ctor_set(v___x_2440_, 1, v_k_2093_);
lean_ctor_set(v___x_2440_, 2, v_v_2094_);
lean_ctor_set(v___x_2440_, 3, v_t_2095_);
lean_ctor_set(v___x_2440_, 4, v_t_2095_);
return v___x_2440_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__3_spec__6(lean_object* v_init_2441_, lean_object* v_x_2442_){
_start:
{
if (!lean_is_scalar(v_x_2442_))
{
lean_object* v_k_2443_; lean_object* v_v_2444_; lean_object* v_l_2445_; lean_object* v_r_2446_; lean_object* v___x_2447_; uint8_t v___x_2448_; lean_object* v___x_2449_; lean_object* v___x_2450_; lean_object* v___x_2451_; 
v_k_2443_ = lean_ctor_get(v_x_2442_, 1);
lean_inc(v_k_2443_);
v_v_2444_ = lean_ctor_get(v_x_2442_, 2);
lean_inc(v_v_2444_);
v_l_2445_ = lean_ctor_get(v_x_2442_, 3);
lean_inc(v_l_2445_);
v_r_2446_ = lean_ctor_get(v_x_2442_, 4);
lean_inc(v_r_2446_);
lean_dec_ref_known(v_x_2442_, 5);
v___x_2447_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__3_spec__6(v_init_2441_, v_l_2445_);
v___x_2448_ = 1;
v___x_2449_ = l_Lean_Name_toString(v_k_2443_, v___x_2448_);
v___x_2450_ = l_Lean_Array_toJson___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__1(v_v_2444_);
v___x_2451_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg(v___x_2449_, v___x_2450_, v___x_2447_);
v_init_2441_ = v___x_2451_;
v_x_2442_ = v_r_2446_;
goto _start;
}
else
{
return v_init_2441_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1(lean_object* v_m_2453_){
_start:
{
lean_object* v___x_2454_; lean_object* v___x_2455_; lean_object* v___x_2456_; 
v___x_2454_ = lean_box(1);
v___x_2455_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__3_spec__6(v___x_2454_, v_m_2453_);
v___x_2456_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_2456_, 0, v___x_2455_);
return v___x_2456_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_opt___at___00Lean_instToJsonModuleSetup_toJson_spec__0(lean_object* v_k_2457_, lean_object* v_x_2458_){
_start:
{
if (!lean_is_scalar(v_x_2458_))
{
lean_object* v_val_2460_; lean_object* v___x_2461_; lean_object* v___x_2462_; lean_object* v___x_2463_; lean_object* v___x_2464_; 
v_val_2460_ = lean_ctor_get(v_x_2458_, 0);
lean_inc(v_val_2460_);
lean_dec_ref_known(v_x_2458_, 1);
v___x_2461_ = l_Lean_Array_toJson___at___00Lean_instToJsonModuleHeader_toJson_spec__0(v_val_2460_);
v___x_2462_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2462_, 0, v_k_2457_);
lean_ctor_set(v___x_2462_, 1, v___x_2461_);
v___x_2463_ = lean_box(0);
v___x_2464_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2464_, 0, v___x_2462_);
lean_ctor_set(v___x_2464_, 1, v___x_2463_);
return v___x_2464_;
}
else
{
lean_object* v___x_2459_; 
lean_dec_ref(v_k_2457_);
v___x_2459_ = lean_box(0);
return v___x_2459_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__4_spec__9_spec__13(lean_object* v_init_2465_, lean_object* v_x_2466_){
_start:
{
if (!lean_is_scalar(v_x_2466_))
{
lean_object* v_k_2467_; lean_object* v_v_2468_; lean_object* v_l_2469_; lean_object* v_r_2470_; lean_object* v___x_2471_; uint8_t v___x_2472_; lean_object* v___x_2473_; lean_object* v___y_2475_; 
v_k_2467_ = lean_ctor_get(v_x_2466_, 1);
lean_inc(v_k_2467_);
v_v_2468_ = lean_ctor_get(v_x_2466_, 2);
lean_inc(v_v_2468_);
v_l_2469_ = lean_ctor_get(v_x_2466_, 3);
lean_inc(v_l_2469_);
v_r_2470_ = lean_ctor_get(v_x_2466_, 4);
lean_inc(v_r_2470_);
lean_dec_ref_known(v_x_2466_, 5);
v___x_2471_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__4_spec__9_spec__13(v_init_2465_, v_l_2469_);
v___x_2472_ = 1;
v___x_2473_ = l_Lean_Name_toString(v_k_2467_, v___x_2472_);
switch(lean_obj_tag(v_v_2468_))
{
case 0:
{
lean_object* v_s_2478_; lean_object* v___x_2480_; uint8_t v_isShared_2481_; uint8_t v_isSharedCheck_2485_; 
v_s_2478_ = lean_ctor_get(v_v_2468_, 0);
v_isSharedCheck_2485_ = !lean_is_exclusive(v_v_2468_);
if (v_isSharedCheck_2485_ == 0)
{
v___x_2480_ = v_v_2468_;
v_isShared_2481_ = v_isSharedCheck_2485_;
goto v_resetjp_2479_;
}
else
{
lean_inc(v_s_2478_);
lean_dec(v_v_2468_);
v___x_2480_ = lean_box(0);
v_isShared_2481_ = v_isSharedCheck_2485_;
goto v_resetjp_2479_;
}
v_resetjp_2479_:
{
lean_object* v___x_2483_; 
if (v_isShared_2481_ == 0)
{
lean_ctor_set_tag(v___x_2480_, 3);
v___x_2483_ = v___x_2480_;
goto v_reusejp_2482_;
}
else
{
lean_object* v_reuseFailAlloc_2484_; 
v_reuseFailAlloc_2484_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2484_, 0, v_s_2478_);
v___x_2483_ = v_reuseFailAlloc_2484_;
goto v_reusejp_2482_;
}
v_reusejp_2482_:
{
v___y_2475_ = v___x_2483_;
goto v___jp_2474_;
}
}
}
case 1:
{
uint8_t v_b_2486_; lean_object* v___x_2488_; uint8_t v_isShared_2489_; uint8_t v_isSharedCheck_2493_; 
v_b_2486_ = lean_ctor_get_uint8(v_v_2468_, 0);
v_isSharedCheck_2493_ = !lean_is_exclusive(v_v_2468_);
if (v_isSharedCheck_2493_ == 0)
{
v___x_2488_ = v_v_2468_;
v_isShared_2489_ = v_isSharedCheck_2493_;
goto v_resetjp_2487_;
}
else
{
lean_dec(v_v_2468_);
v___x_2488_ = lean_box(0);
v_isShared_2489_ = v_isSharedCheck_2493_;
goto v_resetjp_2487_;
}
v_resetjp_2487_:
{
lean_object* v___x_2491_; 
if (v_isShared_2489_ == 0)
{
v___x_2491_ = v___x_2488_;
goto v_reusejp_2490_;
}
else
{
lean_object* v_reuseFailAlloc_2492_; 
v_reuseFailAlloc_2492_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v_reuseFailAlloc_2492_, 0, v_b_2486_);
v___x_2491_ = v_reuseFailAlloc_2492_;
goto v_reusejp_2490_;
}
v_reusejp_2490_:
{
v___y_2475_ = v___x_2491_;
goto v___jp_2474_;
}
}
}
case 2:
{
lean_object* v_n_2494_; lean_object* v___x_2496_; uint8_t v_isShared_2497_; uint8_t v_isSharedCheck_2502_; 
v_n_2494_ = lean_ctor_get(v_v_2468_, 0);
v_isSharedCheck_2502_ = !lean_is_exclusive(v_v_2468_);
if (v_isSharedCheck_2502_ == 0)
{
v___x_2496_ = v_v_2468_;
v_isShared_2497_ = v_isSharedCheck_2502_;
goto v_resetjp_2495_;
}
else
{
lean_inc(v_n_2494_);
lean_dec(v_v_2468_);
v___x_2496_ = lean_box(0);
v_isShared_2497_ = v_isSharedCheck_2502_;
goto v_resetjp_2495_;
}
v_resetjp_2495_:
{
lean_object* v___x_2498_; lean_object* v___x_2500_; 
v___x_2498_ = l_Lean_JsonNumber_fromNat(v_n_2494_);
if (v_isShared_2497_ == 0)
{
lean_ctor_set(v___x_2496_, 0, v___x_2498_);
v___x_2500_ = v___x_2496_;
goto v_reusejp_2499_;
}
else
{
lean_object* v_reuseFailAlloc_2501_; 
v_reuseFailAlloc_2501_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2501_, 0, v___x_2498_);
v___x_2500_ = v_reuseFailAlloc_2501_;
goto v_reusejp_2499_;
}
v_reusejp_2499_:
{
v___y_2475_ = v___x_2500_;
goto v___jp_2474_;
}
}
}
default: LEAN_UNREACHABLE();
}
v___jp_2474_:
{
lean_object* v___x_2476_; 
v___x_2476_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg(v___x_2473_, v___y_2475_, v___x_2471_);
v_init_2465_ = v___x_2476_;
v_x_2466_ = v_r_2470_;
goto _start;
}
}
else
{
return v_init_2465_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__4(lean_object* v_m_2503_){
_start:
{
lean_object* v___x_2504_; lean_object* v___x_2505_; lean_object* v___x_2506_; 
v___x_2504_ = lean_box(1);
v___x_2505_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__4_spec__9_spec__13(v___x_2504_, v_m_2503_);
v___x_2506_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_2506_, 0, v___x_2505_);
return v___x_2506_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__3_spec__7(size_t v_sz_2507_, size_t v_i_2508_, lean_object* v_bs_2509_){
_start:
{
uint8_t v___x_2510_; 
v___x_2510_ = lean_usize_dec_lt(v_i_2508_, v_sz_2507_);
if (v___x_2510_ == 0)
{
return v_bs_2509_;
}
else
{
lean_object* v_v_2511_; lean_object* v___x_2512_; lean_object* v_bs_x27_2513_; lean_object* v___x_2514_; size_t v___x_2515_; size_t v___x_2516_; lean_object* v___x_2517_; 
v_v_2511_ = lean_array_uget(v_bs_2509_, v_i_2508_);
v___x_2512_ = lean_unsigned_to_nat(0u);
v_bs_x27_2513_ = lean_array_uset(v_bs_2509_, v_i_2508_, v___x_2512_);
v___x_2514_ = l_Lean_instToJsonPlugin_toJson(v_v_2511_);
v___x_2515_ = ((size_t)1ULL);
v___x_2516_ = lean_usize_add(v_i_2508_, v___x_2515_);
v___x_2517_ = lean_array_uset(v_bs_x27_2513_, v_i_2508_, v___x_2514_);
v_i_2508_ = v___x_2516_;
v_bs_2509_ = v___x_2517_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__3_spec__7___boxed(lean_object* v_sz_2519_, lean_object* v_i_2520_, lean_object* v_bs_2521_){
_start:
{
size_t v_sz_boxed_2522_; size_t v_i_boxed_2523_; lean_object* v_res_2524_; 
v_sz_boxed_2522_ = lean_unbox_usize(v_sz_2519_);
lean_dec(v_sz_2519_);
v_i_boxed_2523_ = lean_unbox_usize(v_i_2520_);
lean_dec(v_i_2520_);
v_res_2524_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__3_spec__7(v_sz_boxed_2522_, v_i_boxed_2523_, v_bs_2521_);
return v_res_2524_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__3(lean_object* v_a_2525_){
_start:
{
size_t v_sz_2526_; size_t v___x_2527_; lean_object* v___x_2528_; lean_object* v___x_2529_; 
v_sz_2526_ = lean_array_size(v_a_2525_);
v___x_2527_ = ((size_t)0ULL);
v___x_2528_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__3_spec__7(v_sz_2526_, v___x_2527_, v_a_2525_);
v___x_2529_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_2529_, 0, v___x_2528_);
return v___x_2529_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonModuleSetup_toJson(lean_object* v_x_2531_){
_start:
{
lean_object* v_name_2532_; lean_object* v_package_x3f_2533_; uint8_t v_isModule_2534_; lean_object* v_imports_x3f_2535_; lean_object* v_importArts_2536_; lean_object* v_dynlibs_2537_; lean_object* v_plugins_2538_; lean_object* v_options_2539_; lean_object* v___x_2540_; uint8_t v___x_2541_; lean_object* v___x_2542_; lean_object* v___x_2543_; lean_object* v___x_2544_; lean_object* v___x_2545_; lean_object* v___x_2546_; lean_object* v___x_2547_; lean_object* v___x_2548_; lean_object* v___x_2549_; lean_object* v___x_2550_; lean_object* v___x_2551_; lean_object* v___x_2552_; lean_object* v___x_2553_; lean_object* v___x_2554_; lean_object* v___x_2555_; lean_object* v___x_2556_; lean_object* v___x_2557_; lean_object* v___x_2558_; lean_object* v___x_2559_; lean_object* v___x_2560_; lean_object* v___x_2561_; lean_object* v___x_2562_; lean_object* v___x_2563_; lean_object* v___x_2564_; lean_object* v___x_2565_; lean_object* v___x_2566_; lean_object* v___x_2567_; lean_object* v___x_2568_; lean_object* v___x_2569_; lean_object* v___x_2570_; lean_object* v___x_2571_; lean_object* v___x_2572_; lean_object* v___x_2573_; lean_object* v___x_2574_; lean_object* v___x_2575_; lean_object* v___x_2576_; lean_object* v___x_2577_; lean_object* v___x_2578_; lean_object* v___x_2579_; lean_object* v___x_2580_; lean_object* v___x_2581_; 
v_name_2532_ = lean_ctor_get(v_x_2531_, 0);
lean_inc(v_name_2532_);
v_package_x3f_2533_ = lean_ctor_get(v_x_2531_, 1);
lean_inc(v_package_x3f_2533_);
v_isModule_2534_ = lean_ctor_get_uint8(v_x_2531_, sizeof(void*)*7);
v_imports_x3f_2535_ = lean_ctor_get(v_x_2531_, 2);
lean_inc(v_imports_x3f_2535_);
v_importArts_2536_ = lean_ctor_get(v_x_2531_, 3);
lean_inc(v_importArts_2536_);
v_dynlibs_2537_ = lean_ctor_get(v_x_2531_, 4);
lean_inc_ref(v_dynlibs_2537_);
v_plugins_2538_ = lean_ctor_get(v_x_2531_, 5);
lean_inc_ref(v_plugins_2538_);
v_options_2539_ = lean_ctor_get(v_x_2531_, 6);
lean_inc(v_options_2539_);
lean_dec_ref(v_x_2531_);
v___x_2540_ = ((lean_object*)(l_Lean_instReprModuleSetup_repr___redArg___closed__0));
v___x_2541_ = 1;
v___x_2542_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_2532_, v___x_2541_);
v___x_2543_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2543_, 0, v___x_2542_);
v___x_2544_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2544_, 0, v___x_2540_);
lean_ctor_set(v___x_2544_, 1, v___x_2543_);
v___x_2545_ = lean_box(0);
v___x_2546_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2546_, 0, v___x_2544_);
lean_ctor_set(v___x_2546_, 1, v___x_2545_);
v___x_2547_ = ((lean_object*)(l_Lean_instToJsonModuleSetup_toJson___closed__0));
v___x_2548_ = l_Lean_Json_opt___at___00Lean_instToJsonPlugin_toJson_spec__0(v___x_2547_, v_package_x3f_2533_);
v___x_2549_ = ((lean_object*)(l_Lean_instReprModuleHeader_repr___redArg___closed__5));
v___x_2550_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_2550_, 0, v_isModule_2534_);
v___x_2551_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2551_, 0, v___x_2549_);
lean_ctor_set(v___x_2551_, 1, v___x_2550_);
v___x_2552_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2552_, 0, v___x_2551_);
lean_ctor_set(v___x_2552_, 1, v___x_2545_);
v___x_2553_ = ((lean_object*)(l_Lean_instReprModuleHeader_repr___redArg___closed__0));
v___x_2554_ = l_Lean_Json_opt___at___00Lean_instToJsonModuleSetup_toJson_spec__0(v___x_2553_, v_imports_x3f_2535_);
v___x_2555_ = ((lean_object*)(l_Lean_instReprModuleSetup_repr___redArg___closed__8));
v___x_2556_ = l_Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1(v_importArts_2536_);
v___x_2557_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2557_, 0, v___x_2555_);
lean_ctor_set(v___x_2557_, 1, v___x_2556_);
v___x_2558_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2558_, 0, v___x_2557_);
lean_ctor_set(v___x_2558_, 1, v___x_2545_);
v___x_2559_ = ((lean_object*)(l_Lean_instReprModuleSetup_repr___redArg___closed__12));
v___x_2560_ = l_Lean_Array_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__2(v_dynlibs_2537_);
v___x_2561_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2561_, 0, v___x_2559_);
lean_ctor_set(v___x_2561_, 1, v___x_2560_);
v___x_2562_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2562_, 0, v___x_2561_);
lean_ctor_set(v___x_2562_, 1, v___x_2545_);
v___x_2563_ = ((lean_object*)(l_Lean_instReprModuleSetup_repr___redArg___closed__14));
v___x_2564_ = l_Lean_Array_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__3(v_plugins_2538_);
v___x_2565_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2565_, 0, v___x_2563_);
lean_ctor_set(v___x_2565_, 1, v___x_2564_);
v___x_2566_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2566_, 0, v___x_2565_);
lean_ctor_set(v___x_2566_, 1, v___x_2545_);
v___x_2567_ = ((lean_object*)(l_Lean_instReprModuleSetup_repr___redArg___closed__16));
v___x_2568_ = l_Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__4(v_options_2539_);
v___x_2569_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2569_, 0, v___x_2567_);
lean_ctor_set(v___x_2569_, 1, v___x_2568_);
v___x_2570_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2570_, 0, v___x_2569_);
lean_ctor_set(v___x_2570_, 1, v___x_2545_);
v___x_2571_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2571_, 0, v___x_2570_);
lean_ctor_set(v___x_2571_, 1, v___x_2545_);
v___x_2572_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2572_, 0, v___x_2566_);
lean_ctor_set(v___x_2572_, 1, v___x_2571_);
v___x_2573_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2573_, 0, v___x_2562_);
lean_ctor_set(v___x_2573_, 1, v___x_2572_);
v___x_2574_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2574_, 0, v___x_2558_);
lean_ctor_set(v___x_2574_, 1, v___x_2573_);
v___x_2575_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2575_, 0, v___x_2554_);
lean_ctor_set(v___x_2575_, 1, v___x_2574_);
v___x_2576_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2576_, 0, v___x_2552_);
lean_ctor_set(v___x_2576_, 1, v___x_2575_);
v___x_2577_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2577_, 0, v___x_2548_);
lean_ctor_set(v___x_2577_, 1, v___x_2576_);
v___x_2578_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2578_, 0, v___x_2546_);
lean_ctor_set(v___x_2578_, 1, v___x_2577_);
v___x_2579_ = ((lean_object*)(l_Lean_instToJsonImport_toJson___closed__0));
v___x_2580_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_instToJsonImport_toJson_spec__0(v___x_2578_, v___x_2579_);
v___x_2581_ = l_Lean_Json_mkObj(v___x_2580_);
lean_dec(v___x_2580_);
return v___x_2581_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_2582_, lean_object* v_msg_2583_){
_start:
{
lean_object* v___x_2584_; 
v___x_2584_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2_spec__4___redArg(v_msg_2583_);
return v___x_2584_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2(lean_object* v_00_u03b2_2585_, lean_object* v_k_2586_, lean_object* v_v_2587_, lean_object* v_t_2588_){
_start:
{
lean_object* v___x_2589_; 
v___x_2589_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__2___redArg(v_k_2586_, v_v_2587_, v_t_2588_);
return v___x_2589_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__3(lean_object* v_init_2590_, lean_object* v_t_2591_){
_start:
{
lean_object* v___x_2592_; 
v___x_2592_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__1_spec__3_spec__6(v_init_2590_, v_t_2591_);
return v___x_2592_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__4_spec__9(lean_object* v_init_2593_, lean_object* v_t_2594_){
_start:
{
lean_object* v___x_2595_; 
v___x_2595_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00Lean_instToJsonModuleSetup_toJson_spec__4_spec__9_spec__13(v_init_2593_, v_t_2594_);
return v___x_2595_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8_spec__13___closed__3(void){
_start:
{
lean_object* v_natZero_2602_; lean_object* v_intZero_2603_; 
v_natZero_2602_ = lean_unsigned_to_nat(0u);
v_intZero_2603_ = lean_nat_to_int(v_natZero_2602_);
return v_intZero_2603_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8_spec__13(lean_object* v_init_2605_, lean_object* v_x_2606_){
_start:
{
if (!lean_is_scalar(v_x_2606_))
{
lean_object* v_k_2611_; lean_object* v_v_2612_; lean_object* v_l_2613_; lean_object* v_r_2614_; lean_object* v___y_2615_; uint8_t v___y_2616_; 
v_k_2611_ = lean_ctor_get(v_x_2606_, 1);
lean_inc(v_k_2611_);
v_v_2612_ = lean_ctor_get(v_x_2606_, 2);
lean_inc(v_v_2612_);
v_l_2613_ = lean_ctor_get(v_x_2606_, 3);
lean_inc(v_l_2613_);
v_r_2614_ = lean_ctor_get(v_x_2606_, 4);
lean_inc(v_r_2614_);
lean_dec_ref_known(v_x_2606_, 5);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8_spec__13(v_init_2605_, v_l_2613_);
v___y_2615_ = _res.v0;
v___y_2616_ = _res.v1;
}
if (v___y_2616_ == 0)
{
lean_dec(v_r_2614_);
lean_dec(v_v_2612_);
lean_dec(v_k_2611_);
struct lean_results_1 _res = {v___y_2615_, v___y_2616_};
return _res;
}
else
{
lean_object* v_a_2618_; lean_object* v___x_2623_; uint8_t v___x_2624_; 
v___x_2623_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8_spec__13___closed__2));
v___x_2624_ = lean_string_dec_eq(v_k_2611_, v___x_2623_);
if (v___x_2624_ == 0)
{
lean_object* v_n_2625_; lean_object* v_a_2627_; uint8_t v___x_2631_; 
lean_inc(v_k_2611_);
v_n_2625_ = l_String_toName(v_k_2611_);
v___x_2631_ = l_Lean_Name_isAnonymous(v_n_2625_);
if (v___x_2631_ == 0)
{
lean_dec(v_k_2611_);
switch(lean_obj_tag(v_v_2612_))
{
case 3:
{
lean_object* v_s_2632_; lean_object* v___x_2634_; uint8_t v_isShared_2635_; uint8_t v_isSharedCheck_2639_; 
v_s_2632_ = lean_ctor_get(v_v_2612_, 0);
v_isSharedCheck_2639_ = !lean_is_exclusive(v_v_2612_);
if (v_isSharedCheck_2639_ == 0)
{
v___x_2634_ = v_v_2612_;
v_isShared_2635_ = v_isSharedCheck_2639_;
goto v_resetjp_2633_;
}
else
{
lean_inc(v_s_2632_);
lean_dec(v_v_2612_);
v___x_2634_ = lean_box(0);
v_isShared_2635_ = v_isSharedCheck_2639_;
goto v_resetjp_2633_;
}
v_resetjp_2633_:
{
lean_object* v___x_2637_; 
if (v_isShared_2635_ == 0)
{
lean_ctor_set_tag(v___x_2634_, 0);
v___x_2637_ = v___x_2634_;
goto v_reusejp_2636_;
}
else
{
lean_object* v_reuseFailAlloc_2638_; 
v_reuseFailAlloc_2638_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2638_, 0, v_s_2632_);
v___x_2637_ = v_reuseFailAlloc_2638_;
goto v_reusejp_2636_;
}
v_reusejp_2636_:
{
v_a_2627_ = v___x_2637_;
goto v___jp_2626_;
}
}
}
case 1:
{
uint8_t v_b_2640_; lean_object* v___x_2642_; uint8_t v_isShared_2643_; uint8_t v_isSharedCheck_2647_; 
v_b_2640_ = lean_ctor_get_uint8(v_v_2612_, 0);
v_isSharedCheck_2647_ = !lean_is_exclusive(v_v_2612_);
if (v_isSharedCheck_2647_ == 0)
{
v___x_2642_ = v_v_2612_;
v_isShared_2643_ = v_isSharedCheck_2647_;
goto v_resetjp_2641_;
}
else
{
lean_dec(v_v_2612_);
v___x_2642_ = lean_box(0);
v_isShared_2643_ = v_isSharedCheck_2647_;
goto v_resetjp_2641_;
}
v_resetjp_2641_:
{
lean_object* v___x_2645_; 
if (v_isShared_2643_ == 0)
{
v___x_2645_ = v___x_2642_;
goto v_reusejp_2644_;
}
else
{
lean_object* v_reuseFailAlloc_2646_; 
v_reuseFailAlloc_2646_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v_reuseFailAlloc_2646_, 0, v_b_2640_);
v___x_2645_ = v_reuseFailAlloc_2646_;
goto v_reusejp_2644_;
}
v_reusejp_2644_:
{
v_a_2627_ = v___x_2645_;
goto v___jp_2626_;
}
}
}
case 2:
{
lean_object* v_n_2648_; lean_object* v___x_2650_; uint8_t v_isShared_2651_; uint8_t v_isSharedCheck_2662_; 
v_n_2648_ = lean_ctor_get(v_v_2612_, 0);
v_isSharedCheck_2662_ = !lean_is_exclusive(v_v_2612_);
if (v_isSharedCheck_2662_ == 0)
{
v___x_2650_ = v_v_2612_;
v_isShared_2651_ = v_isSharedCheck_2662_;
goto v_resetjp_2649_;
}
else
{
lean_inc(v_n_2648_);
lean_dec(v_v_2612_);
v___x_2650_ = lean_box(0);
v_isShared_2651_ = v_isSharedCheck_2662_;
goto v_resetjp_2649_;
}
v_resetjp_2649_:
{
lean_object* v_mantissa_2652_; lean_object* v_exponent_2653_; lean_object* v_natZero_2654_; lean_object* v_intZero_2655_; uint8_t v_isNeg_2656_; 
v_mantissa_2652_ = lean_ctor_get(v_n_2648_, 0);
lean_inc(v_mantissa_2652_);
v_exponent_2653_ = lean_ctor_get(v_n_2648_, 1);
lean_inc(v_exponent_2653_);
lean_dec_ref(v_n_2648_);
v_natZero_2654_ = lean_unsigned_to_nat(0u);
v_intZero_2655_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8_spec__13___closed__3, &l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8_spec__13___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8_spec__13___closed__3);
v_isNeg_2656_ = lean_int_dec_lt(v_mantissa_2652_, v_intZero_2655_);
if (v_isNeg_2656_ == 0)
{
uint8_t v___x_2657_; 
v___x_2657_ = lean_nat_dec_eq(v_exponent_2653_, v_natZero_2654_);
lean_dec(v_exponent_2653_);
if (v___x_2657_ == 0)
{
lean_dec(v_mantissa_2652_);
lean_del_object(v___x_2650_);
lean_dec(v_n_2625_);
lean_dec(v___y_2615_);
lean_dec(v_r_2614_);
goto v___jp_2609_;
}
else
{
lean_object* v_a_2658_; lean_object* v___x_2660_; 
v_a_2658_ = lean_nat_abs(v_mantissa_2652_);
lean_dec(v_mantissa_2652_);
if (v_isShared_2651_ == 0)
{
lean_ctor_set(v___x_2650_, 0, v_a_2658_);
v___x_2660_ = v___x_2650_;
goto v_reusejp_2659_;
}
else
{
lean_object* v_reuseFailAlloc_2661_; 
v_reuseFailAlloc_2661_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2661_, 0, v_a_2658_);
v___x_2660_ = v_reuseFailAlloc_2661_;
goto v_reusejp_2659_;
}
v_reusejp_2659_:
{
v_a_2627_ = v___x_2660_;
goto v___jp_2626_;
}
}
}
else
{
lean_dec(v_exponent_2653_);
lean_dec(v_mantissa_2652_);
lean_del_object(v___x_2650_);
lean_dec(v_n_2625_);
lean_dec(v___y_2615_);
lean_dec(v_r_2614_);
goto v___jp_2609_;
}
}
}
default: 
{
lean_dec(v_n_2625_);
lean_dec(v___y_2615_);
lean_dec(v_r_2614_);
lean_dec(v_v_2612_);
goto v___jp_2609_;
}
}
}
else
{
lean_object* v___x_2663_; lean_object* v___x_2664_; lean_object* v___x_2665_; lean_object* v___x_2666_; uint8_t v_tag_2667_; 
lean_dec(v_n_2625_);
lean_dec(v___y_2615_);
lean_dec(v_r_2614_);
lean_dec(v_v_2612_);
v___x_2663_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8_spec__13___closed__4));
v___x_2664_ = lean_string_append(v___x_2663_, v_k_2611_);
lean_dec(v_k_2611_);
v___x_2665_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleHeader_fromJson_spec__0_spec__0___closed__1));
v___x_2666_ = lean_string_append(v___x_2664_, v___x_2665_);
v_tag_2667_ = 0;
struct lean_results_1 _res = {v___x_2666_, v_tag_2667_};
return _res;
}
v___jp_2626_:
{
lean_object* v___x_2628_; 
v___x_2628_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_n_2625_, v_a_2627_, v___y_2615_);
v_init_2605_ = v___x_2628_;
v_x_2606_ = v_r_2614_;
goto _start;
}
}
else
{
lean_dec(v_k_2611_);
switch(lean_obj_tag(v_v_2612_))
{
case 3:
{
lean_object* v_s_2668_; lean_object* v___x_2670_; uint8_t v_isShared_2671_; uint8_t v_isSharedCheck_2675_; 
v_s_2668_ = lean_ctor_get(v_v_2612_, 0);
v_isSharedCheck_2675_ = !lean_is_exclusive(v_v_2612_);
if (v_isSharedCheck_2675_ == 0)
{
v___x_2670_ = v_v_2612_;
v_isShared_2671_ = v_isSharedCheck_2675_;
goto v_resetjp_2669_;
}
else
{
lean_inc(v_s_2668_);
lean_dec(v_v_2612_);
v___x_2670_ = lean_box(0);
v_isShared_2671_ = v_isSharedCheck_2675_;
goto v_resetjp_2669_;
}
v_resetjp_2669_:
{
lean_object* v___x_2673_; 
if (v_isShared_2671_ == 0)
{
lean_ctor_set_tag(v___x_2670_, 0);
v___x_2673_ = v___x_2670_;
goto v_reusejp_2672_;
}
else
{
lean_object* v_reuseFailAlloc_2674_; 
v_reuseFailAlloc_2674_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2674_, 0, v_s_2668_);
v___x_2673_ = v_reuseFailAlloc_2674_;
goto v_reusejp_2672_;
}
v_reusejp_2672_:
{
v_a_2618_ = v___x_2673_;
goto v___jp_2617_;
}
}
}
case 1:
{
uint8_t v_b_2676_; lean_object* v___x_2678_; uint8_t v_isShared_2679_; uint8_t v_isSharedCheck_2683_; 
v_b_2676_ = lean_ctor_get_uint8(v_v_2612_, 0);
v_isSharedCheck_2683_ = !lean_is_exclusive(v_v_2612_);
if (v_isSharedCheck_2683_ == 0)
{
v___x_2678_ = v_v_2612_;
v_isShared_2679_ = v_isSharedCheck_2683_;
goto v_resetjp_2677_;
}
else
{
lean_dec(v_v_2612_);
v___x_2678_ = lean_box(0);
v_isShared_2679_ = v_isSharedCheck_2683_;
goto v_resetjp_2677_;
}
v_resetjp_2677_:
{
lean_object* v___x_2681_; 
if (v_isShared_2679_ == 0)
{
v___x_2681_ = v___x_2678_;
goto v_reusejp_2680_;
}
else
{
lean_object* v_reuseFailAlloc_2682_; 
v_reuseFailAlloc_2682_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v_reuseFailAlloc_2682_, 0, v_b_2676_);
v___x_2681_ = v_reuseFailAlloc_2682_;
goto v_reusejp_2680_;
}
v_reusejp_2680_:
{
v_a_2618_ = v___x_2681_;
goto v___jp_2617_;
}
}
}
case 2:
{
lean_object* v_n_2684_; lean_object* v___x_2686_; uint8_t v_isShared_2687_; uint8_t v_isSharedCheck_2698_; 
v_n_2684_ = lean_ctor_get(v_v_2612_, 0);
v_isSharedCheck_2698_ = !lean_is_exclusive(v_v_2612_);
if (v_isSharedCheck_2698_ == 0)
{
v___x_2686_ = v_v_2612_;
v_isShared_2687_ = v_isSharedCheck_2698_;
goto v_resetjp_2685_;
}
else
{
lean_inc(v_n_2684_);
lean_dec(v_v_2612_);
v___x_2686_ = lean_box(0);
v_isShared_2687_ = v_isSharedCheck_2698_;
goto v_resetjp_2685_;
}
v_resetjp_2685_:
{
lean_object* v_mantissa_2688_; lean_object* v_exponent_2689_; lean_object* v_natZero_2690_; lean_object* v_intZero_2691_; uint8_t v_isNeg_2692_; 
v_mantissa_2688_ = lean_ctor_get(v_n_2684_, 0);
lean_inc(v_mantissa_2688_);
v_exponent_2689_ = lean_ctor_get(v_n_2684_, 1);
lean_inc(v_exponent_2689_);
lean_dec_ref(v_n_2684_);
v_natZero_2690_ = lean_unsigned_to_nat(0u);
v_intZero_2691_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8_spec__13___closed__3, &l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8_spec__13___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8_spec__13___closed__3);
v_isNeg_2692_ = lean_int_dec_lt(v_mantissa_2688_, v_intZero_2691_);
if (v_isNeg_2692_ == 0)
{
uint8_t v___x_2693_; 
v___x_2693_ = lean_nat_dec_eq(v_exponent_2689_, v_natZero_2690_);
lean_dec(v_exponent_2689_);
if (v___x_2693_ == 0)
{
lean_dec(v_mantissa_2688_);
lean_del_object(v___x_2686_);
lean_dec(v___y_2615_);
lean_dec(v_r_2614_);
goto v___jp_2607_;
}
else
{
lean_object* v_a_2694_; lean_object* v___x_2696_; 
v_a_2694_ = lean_nat_abs(v_mantissa_2688_);
lean_dec(v_mantissa_2688_);
if (v_isShared_2687_ == 0)
{
lean_ctor_set(v___x_2686_, 0, v_a_2694_);
v___x_2696_ = v___x_2686_;
goto v_reusejp_2695_;
}
else
{
lean_object* v_reuseFailAlloc_2697_; 
v_reuseFailAlloc_2697_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2697_, 0, v_a_2694_);
v___x_2696_ = v_reuseFailAlloc_2697_;
goto v_reusejp_2695_;
}
v_reusejp_2695_:
{
v_a_2618_ = v___x_2696_;
goto v___jp_2617_;
}
}
}
else
{
lean_dec(v_exponent_2689_);
lean_dec(v_mantissa_2688_);
lean_del_object(v___x_2686_);
lean_dec(v___y_2615_);
lean_dec(v_r_2614_);
goto v___jp_2607_;
}
}
}
default: 
{
lean_dec(v___y_2615_);
lean_dec(v_r_2614_);
lean_dec(v_v_2612_);
goto v___jp_2607_;
}
}
}
v___jp_2617_:
{
lean_object* v___x_2619_; lean_object* v___x_2620_; 
v___x_2619_ = lean_box(0);
v___x_2620_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v___x_2619_, v_a_2618_, v___y_2615_);
v_init_2605_ = v___x_2620_;
v_x_2606_ = v_r_2614_;
goto _start;
}
}
}
else
{
uint8_t v_tag_2699_; 
v_tag_2699_ = 1;
struct lean_results_1 _res = {v_init_2605_, v_tag_2699_};
return _res;
}
v___jp_2607_:
{
lean_object* v___x_2608_; 
v___x_2608_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8_spec__13___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2608_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2608_);
lean_dec_ref(v___x_2608_);
return _res;
}
v___jp_2609_:
{
lean_object* v___x_2610_; 
v___x_2610_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8_spec__13___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2610_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2610_);
lean_dec_ref(v___x_2610_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8_spec__13___boxed(lean_object* v_init_2700_, lean_object* v_x_2701_){
_start:
{
lean_object* v_res_2702_; 
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8_spec__13(v_init_2700_, v_x_2701_);
v_res_2702_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2702_, 0, _res.v0);
}
return v_res_2702_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8(lean_object* v_x_2704_){
_start:
{
if (lean_obj_tag(v_x_2704_) == 5)
{
lean_object* v_kvPairs_2705_; lean_object* v___x_2706_; 
v_kvPairs_2705_ = lean_ctor_get(v_x_2704_, 0);
lean_inc(v_kvPairs_2705_);
lean_dec_ref_known(v_x_2704_, 1);
v___x_2706_ = lean_box(1);
return l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8_spec__13(v___x_2706_, v_kvPairs_2705_);
}
else
{
lean_object* v___x_2709_; lean_object* v___x_2710_; lean_object* v___x_2711_; lean_object* v___x_2712_; lean_object* v___x_2713_; lean_object* v___x_2714_; uint8_t v_tag_2715_; 
v___x_2709_ = ((lean_object*)(l_Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8___closed__0));
v___x_2710_ = lean_unsigned_to_nat(80u);
v___x_2711_ = l_Lean_Json_pretty(v_x_2704_, v___x_2710_);
v___x_2712_ = lean_string_append(v___x_2709_, v___x_2711_);
lean_dec_ref(v___x_2711_);
v___x_2713_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleHeader_fromJson_spec__0_spec__0___closed__1));
v___x_2714_ = lean_string_append(v___x_2712_, v___x_2713_);
v_tag_2715_ = 0;
struct lean_results_1 _res = {v___x_2714_, v_tag_2715_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8___boxed(lean_object* v_x_2716_){
_start:
{
lean_object* v_res_2717_; 
{
struct lean_results_1 _res = l_Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8(v_x_2716_);
v_res_2717_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2717_, 0, _res.v0);
}
return v_res_2717_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4(lean_object* v_j_2718_, lean_object* v_k_2719_){
_start:
{
lean_object* v___x_2720_; lean_object* v___y_2721_; uint8_t v___y_2722_; 
v___x_2720_ = l_Lean_Json_getObjValD(v_j_2718_, v_k_2719_);
{
struct lean_results_1 _res = l_Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8(v___x_2720_);
v___y_2721_ = _res.v0;
v___y_2722_ = _res.v1;
}
if (v___y_2722_ == 0)
{
uint8_t v_tag_2723_; 
v_tag_2723_ = 0;
struct lean_results_1 _res = {v___y_2721_, v_tag_2723_};
return _res;
}
else
{
uint8_t v_tag_2724_; 
v_tag_2724_ = 1;
struct lean_results_1 _res = {v___y_2721_, v_tag_2724_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4___boxed(lean_object* v_j_2725_, lean_object* v_k_2726_){
_start:
{
lean_object* v_res_2727_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4(v_j_2725_, v_k_2726_);
v_res_2727_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2727_, 0, _res.v0);
}
lean_dec_ref(v_k_2726_);
lean_dec(v_j_2725_);
return v_res_2727_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__3_spec__6_spec__10(size_t v_sz_2728_, size_t v_i_2729_, lean_object* v_bs_2730_){
_start:
{
uint8_t v___x_2731_; 
v___x_2731_ = lean_usize_dec_lt(v_i_2729_, v_sz_2728_);
if (v___x_2731_ == 0)
{
uint8_t v_tag_2732_; 
v_tag_2732_ = 1;
struct lean_results_1 _res = {v_bs_2730_, v_tag_2732_};
return _res;
}
else
{
lean_object* v_v_2733_; lean_object* v___y_2734_; uint8_t v___y_2735_; 
v_v_2733_ = lean_array_uget_borrowed(v_bs_2730_, v_i_2729_);
lean_inc(v_v_2733_);
{
struct lean_results_1 _res = l_Lean_Plugin_fromJson_x3f(v_v_2733_);
v___y_2734_ = _res.v0;
v___y_2735_ = _res.v1;
}
if (v___y_2735_ == 0)
{
uint8_t v_tag_2736_; 
lean_dec_ref(v_bs_2730_);
v_tag_2736_ = 0;
struct lean_results_1 _res = {v___y_2734_, v_tag_2736_};
return _res;
}
else
{
lean_object* v___x_2737_; lean_object* v_bs_x27_2738_; size_t v___x_2739_; size_t v___x_2740_; lean_object* v___x_2741_; 
v___x_2737_ = lean_unsigned_to_nat(0u);
v_bs_x27_2738_ = lean_array_uset(v_bs_2730_, v_i_2729_, v___x_2737_);
v___x_2739_ = ((size_t)1ULL);
v___x_2740_ = lean_usize_add(v_i_2729_, v___x_2739_);
v___x_2741_ = lean_array_uset(v_bs_x27_2738_, v_i_2729_, v___y_2734_);
v_i_2729_ = v___x_2740_;
v_bs_2730_ = v___x_2741_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__3_spec__6_spec__10___boxed(lean_object* v_sz_2744_, lean_object* v_i_2745_, lean_object* v_bs_2746_){
_start:
{
size_t v_sz_boxed_2747_; size_t v_i_boxed_2748_; lean_object* v_res_2749_; 
v_sz_boxed_2747_ = lean_unbox_usize(v_sz_2744_);
lean_dec(v_sz_2744_);
v_i_boxed_2748_ = lean_unbox_usize(v_i_2745_);
lean_dec(v_i_2745_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__3_spec__6_spec__10(v_sz_boxed_2747_, v_i_boxed_2748_, v_bs_2746_);
v_res_2749_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2749_, 0, _res.v0);
}
return v_res_2749_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__3_spec__6(lean_object* v_x_2750_){
_start:
{
if (lean_obj_tag(v_x_2750_) == 4)
{
lean_object* v_elems_2751_; size_t v_sz_2752_; size_t v___x_2753_; 
v_elems_2751_ = lean_ctor_get(v_x_2750_, 0);
lean_inc_ref(v_elems_2751_);
lean_dec_ref_known(v_x_2750_, 1);
v_sz_2752_ = lean_array_size(v_elems_2751_);
v___x_2753_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__3_spec__6_spec__10(v_sz_2752_, v___x_2753_, v_elems_2751_);
}
else
{
lean_object* v___x_2756_; lean_object* v___x_2757_; lean_object* v___x_2758_; lean_object* v___x_2759_; lean_object* v___x_2760_; lean_object* v___x_2761_; uint8_t v_tag_2762_; 
v___x_2756_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleHeader_fromJson_spec__0_spec__0___closed__0));
v___x_2757_ = lean_unsigned_to_nat(80u);
v___x_2758_ = l_Lean_Json_pretty(v_x_2750_, v___x_2757_);
v___x_2759_ = lean_string_append(v___x_2756_, v___x_2758_);
lean_dec_ref(v___x_2758_);
v___x_2760_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleHeader_fromJson_spec__0_spec__0___closed__1));
v___x_2761_ = lean_string_append(v___x_2759_, v___x_2760_);
v_tag_2762_ = 0;
struct lean_results_1 _res = {v___x_2761_, v_tag_2762_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__3_spec__6___boxed(lean_object* v_x_2763_){
_start:
{
lean_object* v_res_2764_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__3_spec__6(v_x_2763_);
v_res_2764_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2764_, 0, _res.v0);
}
return v_res_2764_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__3(lean_object* v_j_2765_, lean_object* v_k_2766_){
_start:
{
lean_object* v___x_2767_; 
v___x_2767_ = l_Lean_Json_getObjValD(v_j_2765_, v_k_2766_);
return l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__3_spec__6(v___x_2767_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__3___boxed(lean_object* v_j_2770_, lean_object* v_k_2771_){
_start:
{
lean_object* v_res_2772_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__3(v_j_2770_, v_k_2771_);
v_res_2772_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2772_, 0, _res.v0);
}
lean_dec_ref(v_k_2771_);
lean_dec(v_j_2770_);
return v_res_2772_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__0_spec__0(lean_object* v_x_2775_){
_start:
{
if (lean_obj_tag(v_x_2775_) == 0)
{
lean_object* v___x_2776_; 
v___x_2776_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__0_spec__0___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2776_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2776_);
lean_dec_ref(v___x_2776_);
return _res;
}
else
{
lean_object* v___y_2777_; uint8_t v___y_2778_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleHeader_fromJson_spec__0_spec__0(v_x_2775_);
v___y_2777_ = _res.v0;
v___y_2778_ = _res.v1;
}
if (v___y_2778_ == 0)
{
uint8_t v_tag_2779_; 
v_tag_2779_ = 0;
struct lean_results_1 _res = {v___y_2777_, v_tag_2779_};
return _res;
}
else
{
lean_object* v___x_2780_; uint8_t v_tag_2781_; 
v___x_2780_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2780_, 0, v___y_2777_);
v_tag_2781_ = 1;
struct lean_results_1 _res = {v___x_2780_, v_tag_2781_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__0_spec__0___boxed(lean_object* v_x_2782_){
_start:
{
lean_object* v_res_2783_; 
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__0_spec__0(v_x_2782_);
v_res_2783_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2783_, 0, _res.v0);
}
return v_res_2783_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__0(lean_object* v_j_2784_, lean_object* v_k_2785_){
_start:
{
lean_object* v___x_2786_; 
v___x_2786_ = l_Lean_Json_getObjValD(v_j_2784_, v_k_2785_);
return l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__0_spec__0(v___x_2786_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__0___boxed(lean_object* v_j_2789_, lean_object* v_k_2790_){
_start:
{
lean_object* v_res_2791_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__0(v_j_2789_, v_k_2790_);
v_res_2791_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2791_, 0, _res.v0);
}
lean_dec_ref(v_k_2790_);
lean_dec(v_j_2789_);
return v_res_2791_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__2_spec__4_spec__7(size_t v_sz_2792_, size_t v_i_2793_, lean_object* v_bs_2794_){
_start:
{
uint8_t v___x_2795_; 
v___x_2795_ = lean_usize_dec_lt(v_i_2793_, v_sz_2792_);
if (v___x_2795_ == 0)
{
uint8_t v_tag_2796_; 
v_tag_2796_ = 1;
struct lean_results_1 _res = {v_bs_2794_, v_tag_2796_};
return _res;
}
else
{
lean_object* v_v_2797_; lean_object* v___y_2798_; uint8_t v___y_2799_; 
v_v_2797_ = lean_array_uget_borrowed(v_bs_2794_, v_i_2793_);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v_v_2797_);
v___y_2798_ = _res.v0;
v___y_2799_ = _res.v1;
}
if (v___y_2799_ == 0)
{
uint8_t v_tag_2800_; 
lean_dec_ref(v_bs_2794_);
v_tag_2800_ = 0;
struct lean_results_1 _res = {v___y_2798_, v_tag_2800_};
return _res;
}
else
{
lean_object* v___x_2801_; lean_object* v_bs_x27_2802_; size_t v___x_2803_; size_t v___x_2804_; lean_object* v___x_2805_; 
v___x_2801_ = lean_unsigned_to_nat(0u);
v_bs_x27_2802_ = lean_array_uset(v_bs_2794_, v_i_2793_, v___x_2801_);
v___x_2803_ = ((size_t)1ULL);
v___x_2804_ = lean_usize_add(v_i_2793_, v___x_2803_);
v___x_2805_ = lean_array_uset(v_bs_x27_2802_, v_i_2793_, v___y_2798_);
v_i_2793_ = v___x_2804_;
v_bs_2794_ = v___x_2805_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__2_spec__4_spec__7___boxed(lean_object* v_sz_2808_, lean_object* v_i_2809_, lean_object* v_bs_2810_){
_start:
{
size_t v_sz_boxed_2811_; size_t v_i_boxed_2812_; lean_object* v_res_2813_; 
v_sz_boxed_2811_ = lean_unbox_usize(v_sz_2808_);
lean_dec(v_sz_2808_);
v_i_boxed_2812_ = lean_unbox_usize(v_i_2809_);
lean_dec(v_i_2809_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__2_spec__4_spec__7(v_sz_boxed_2811_, v_i_boxed_2812_, v_bs_2810_);
v_res_2813_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2813_, 0, _res.v0);
}
return v_res_2813_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__2_spec__4(lean_object* v_x_2814_){
_start:
{
if (lean_obj_tag(v_x_2814_) == 4)
{
lean_object* v_elems_2815_; size_t v_sz_2816_; size_t v___x_2817_; 
v_elems_2815_ = lean_ctor_get(v_x_2814_, 0);
lean_inc_ref(v_elems_2815_);
lean_dec_ref_known(v_x_2814_, 1);
v_sz_2816_ = lean_array_size(v_elems_2815_);
v___x_2817_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__2_spec__4_spec__7(v_sz_2816_, v___x_2817_, v_elems_2815_);
}
else
{
lean_object* v___x_2820_; lean_object* v___x_2821_; lean_object* v___x_2822_; lean_object* v___x_2823_; lean_object* v___x_2824_; lean_object* v___x_2825_; uint8_t v_tag_2826_; 
v___x_2820_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleHeader_fromJson_spec__0_spec__0___closed__0));
v___x_2821_ = lean_unsigned_to_nat(80u);
v___x_2822_ = l_Lean_Json_pretty(v_x_2814_, v___x_2821_);
v___x_2823_ = lean_string_append(v___x_2820_, v___x_2822_);
lean_dec_ref(v___x_2822_);
v___x_2824_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleHeader_fromJson_spec__0_spec__0___closed__1));
v___x_2825_ = lean_string_append(v___x_2823_, v___x_2824_);
v_tag_2826_ = 0;
struct lean_results_1 _res = {v___x_2825_, v_tag_2826_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__2_spec__4___boxed(lean_object* v_x_2827_){
_start:
{
lean_object* v_res_2828_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__2_spec__4(v_x_2827_);
v_res_2828_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2828_, 0, _res.v0);
}
return v_res_2828_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__1_spec__2_spec__3_spec__7(size_t v_sz_2829_, size_t v_i_2830_, lean_object* v_bs_2831_){
_start:
{
uint8_t v___x_2832_; 
v___x_2832_ = lean_usize_dec_lt(v_i_2830_, v_sz_2829_);
if (v___x_2832_ == 0)
{
uint8_t v_tag_2833_; 
v_tag_2833_ = 1;
struct lean_results_1 _res = {v_bs_2831_, v_tag_2833_};
return _res;
}
else
{
lean_object* v_v_2834_; lean_object* v___y_2835_; uint8_t v___y_2836_; 
v_v_2834_ = lean_array_uget_borrowed(v_bs_2831_, v_i_2830_);
lean_inc(v_v_2834_);
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__2_spec__4(v_v_2834_);
v___y_2835_ = _res.v0;
v___y_2836_ = _res.v1;
}
if (v___y_2836_ == 0)
{
uint8_t v_tag_2837_; 
lean_dec_ref(v_bs_2831_);
v_tag_2837_ = 0;
struct lean_results_1 _res = {v___y_2835_, v_tag_2837_};
return _res;
}
else
{
lean_object* v___x_2838_; lean_object* v_bs_x27_2839_; size_t v___x_2840_; size_t v___x_2841_; lean_object* v___x_2842_; 
v___x_2838_ = lean_unsigned_to_nat(0u);
v_bs_x27_2839_ = lean_array_uset(v_bs_2831_, v_i_2830_, v___x_2838_);
v___x_2840_ = ((size_t)1ULL);
v___x_2841_ = lean_usize_add(v_i_2830_, v___x_2840_);
v___x_2842_ = lean_array_uset(v_bs_x27_2839_, v_i_2830_, v___y_2835_);
v_i_2830_ = v___x_2841_;
v_bs_2831_ = v___x_2842_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__1_spec__2_spec__3_spec__7___boxed(lean_object* v_sz_2845_, lean_object* v_i_2846_, lean_object* v_bs_2847_){
_start:
{
size_t v_sz_boxed_2848_; size_t v_i_boxed_2849_; lean_object* v_res_2850_; 
v_sz_boxed_2848_ = lean_unbox_usize(v_sz_2845_);
lean_dec(v_sz_2845_);
v_i_boxed_2849_ = lean_unbox_usize(v_i_2846_);
lean_dec(v_i_2846_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__1_spec__2_spec__3_spec__7(v_sz_boxed_2848_, v_i_boxed_2849_, v_bs_2847_);
v_res_2850_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2850_, 0, _res.v0);
}
return v_res_2850_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__1_spec__2_spec__3(lean_object* v_x_2851_){
_start:
{
if (lean_obj_tag(v_x_2851_) == 4)
{
lean_object* v_elems_2852_; size_t v_sz_2853_; size_t v___x_2854_; 
v_elems_2852_ = lean_ctor_get(v_x_2851_, 0);
lean_inc_ref(v_elems_2852_);
lean_dec_ref_known(v_x_2851_, 1);
v_sz_2853_ = lean_array_size(v_elems_2852_);
v___x_2854_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__1_spec__2_spec__3_spec__7(v_sz_2853_, v___x_2854_, v_elems_2852_);
}
else
{
lean_object* v___x_2857_; lean_object* v___x_2858_; lean_object* v___x_2859_; lean_object* v___x_2860_; lean_object* v___x_2861_; lean_object* v___x_2862_; uint8_t v_tag_2863_; 
v___x_2857_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleHeader_fromJson_spec__0_spec__0___closed__0));
v___x_2858_ = lean_unsigned_to_nat(80u);
v___x_2859_ = l_Lean_Json_pretty(v_x_2851_, v___x_2858_);
v___x_2860_ = lean_string_append(v___x_2857_, v___x_2859_);
lean_dec_ref(v___x_2859_);
v___x_2861_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleHeader_fromJson_spec__0_spec__0___closed__1));
v___x_2862_ = lean_string_append(v___x_2860_, v___x_2861_);
v_tag_2863_ = 0;
struct lean_results_1 _res = {v___x_2862_, v_tag_2863_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__1_spec__2_spec__3___boxed(lean_object* v_x_2864_){
_start:
{
lean_object* v_res_2865_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__1_spec__2_spec__3(v_x_2864_);
v_res_2865_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2865_, 0, _res.v0);
}
return v_res_2865_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__1_spec__2_spec__4(lean_object* v_init_2866_, lean_object* v_x_2867_){
_start:
{
if (!lean_is_scalar(v_x_2867_))
{
lean_object* v_k_2868_; lean_object* v_v_2869_; lean_object* v_l_2870_; lean_object* v_r_2871_; lean_object* v___y_2872_; uint8_t v___y_2873_; 
v_k_2868_ = lean_ctor_get(v_x_2867_, 1);
lean_inc(v_k_2868_);
v_v_2869_ = lean_ctor_get(v_x_2867_, 2);
lean_inc(v_v_2869_);
v_l_2870_ = lean_ctor_get(v_x_2867_, 3);
lean_inc(v_l_2870_);
v_r_2871_ = lean_ctor_get(v_x_2867_, 4);
lean_inc(v_r_2871_);
lean_dec_ref_known(v_x_2867_, 5);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__1_spec__2_spec__4(v_init_2866_, v_l_2870_);
v___y_2872_ = _res.v0;
v___y_2873_ = _res.v1;
}
if (v___y_2873_ == 0)
{
lean_dec(v_r_2871_);
lean_dec(v_v_2869_);
lean_dec(v_k_2868_);
struct lean_results_1 _res = {v___y_2872_, v___y_2873_};
return _res;
}
else
{
lean_object* v___x_2874_; uint8_t v___x_2875_; 
v___x_2874_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8_spec__13___closed__2));
v___x_2875_ = lean_string_dec_eq(v_k_2868_, v___x_2874_);
if (v___x_2875_ == 0)
{
lean_object* v_n_2876_; uint8_t v___x_2877_; 
lean_inc(v_k_2868_);
v_n_2876_ = l_String_toName(v_k_2868_);
v___x_2877_ = l_Lean_Name_isAnonymous(v_n_2876_);
if (v___x_2877_ == 0)
{
lean_object* v___y_2878_; uint8_t v___y_2879_; 
lean_dec(v_k_2868_);
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__1_spec__2_spec__3(v_v_2869_);
v___y_2878_ = _res.v0;
v___y_2879_ = _res.v1;
}
if (v___y_2879_ == 0)
{
uint8_t v_tag_2880_; 
lean_dec(v_n_2876_);
lean_dec(v___y_2872_);
lean_dec(v_r_2871_);
v_tag_2880_ = 0;
struct lean_results_1 _res = {v___y_2878_, v_tag_2880_};
return _res;
}
else
{
lean_object* v___x_2881_; 
v___x_2881_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_n_2876_, v___y_2878_, v___y_2872_);
v_init_2866_ = v___x_2881_;
v_x_2867_ = v_r_2871_;
goto _start;
}
}
else
{
lean_object* v___x_2884_; lean_object* v___x_2885_; lean_object* v___x_2886_; lean_object* v___x_2887_; uint8_t v_tag_2888_; 
lean_dec(v_n_2876_);
lean_dec(v___y_2872_);
lean_dec(v_r_2871_);
lean_dec(v_v_2869_);
v___x_2884_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8_spec__13___closed__4));
v___x_2885_ = lean_string_append(v___x_2884_, v_k_2868_);
lean_dec(v_k_2868_);
v___x_2886_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleHeader_fromJson_spec__0_spec__0___closed__1));
v___x_2887_ = lean_string_append(v___x_2885_, v___x_2886_);
v_tag_2888_ = 0;
struct lean_results_1 _res = {v___x_2887_, v_tag_2888_};
return _res;
}
}
else
{
lean_object* v___y_2889_; uint8_t v___y_2890_; 
lean_dec(v_k_2868_);
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__1_spec__2_spec__3(v_v_2869_);
v___y_2889_ = _res.v0;
v___y_2890_ = _res.v1;
}
if (v___y_2890_ == 0)
{
uint8_t v_tag_2891_; 
lean_dec(v___y_2872_);
lean_dec(v_r_2871_);
v_tag_2891_ = 0;
struct lean_results_1 _res = {v___y_2889_, v_tag_2891_};
return _res;
}
else
{
lean_object* v___x_2892_; lean_object* v___x_2893_; 
v___x_2892_ = lean_box(0);
v___x_2893_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v___x_2892_, v___y_2889_, v___y_2872_);
v_init_2866_ = v___x_2893_;
v_x_2867_ = v_r_2871_;
goto _start;
}
}
}
}
else
{
uint8_t v_tag_2896_; 
v_tag_2896_ = 1;
struct lean_results_1 _res = {v_init_2866_, v_tag_2896_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__1_spec__2_spec__4___boxed(lean_object* v_init_2897_, lean_object* v_x_2898_){
_start:
{
lean_object* v_res_2899_; 
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__1_spec__2_spec__4(v_init_2897_, v_x_2898_);
v_res_2899_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2899_, 0, _res.v0);
}
return v_res_2899_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__1_spec__2(lean_object* v_x_2900_){
_start:
{
if (lean_obj_tag(v_x_2900_) == 5)
{
lean_object* v_kvPairs_2901_; lean_object* v___x_2902_; 
v_kvPairs_2901_ = lean_ctor_get(v_x_2900_, 0);
lean_inc(v_kvPairs_2901_);
lean_dec_ref_known(v_x_2900_, 1);
v___x_2902_ = lean_box(1);
return l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__1_spec__2_spec__4(v___x_2902_, v_kvPairs_2901_);
}
else
{
lean_object* v___x_2905_; lean_object* v___x_2906_; lean_object* v___x_2907_; lean_object* v___x_2908_; lean_object* v___x_2909_; lean_object* v___x_2910_; uint8_t v_tag_2911_; 
v___x_2905_ = ((lean_object*)(l_Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4_spec__8___closed__0));
v___x_2906_ = lean_unsigned_to_nat(80u);
v___x_2907_ = l_Lean_Json_pretty(v_x_2900_, v___x_2906_);
v___x_2908_ = lean_string_append(v___x_2905_, v___x_2907_);
lean_dec_ref(v___x_2907_);
v___x_2909_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleHeader_fromJson_spec__0_spec__0___closed__1));
v___x_2910_ = lean_string_append(v___x_2908_, v___x_2909_);
v_tag_2911_ = 0;
struct lean_results_1 _res = {v___x_2910_, v_tag_2911_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__1_spec__2___boxed(lean_object* v_x_2912_){
_start:
{
lean_object* v_res_2913_; 
{
struct lean_results_1 _res = l_Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__1_spec__2(v_x_2912_);
v_res_2913_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2913_, 0, _res.v0);
}
return v_res_2913_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__1(lean_object* v_j_2914_, lean_object* v_k_2915_){
_start:
{
lean_object* v___x_2916_; 
v___x_2916_ = l_Lean_Json_getObjValD(v_j_2914_, v_k_2915_);
return l_Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__1_spec__2(v___x_2916_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__1___boxed(lean_object* v_j_2919_, lean_object* v_k_2920_){
_start:
{
lean_object* v_res_2921_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__1(v_j_2919_, v_k_2920_);
v_res_2921_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2921_, 0, _res.v0);
}
lean_dec_ref(v_k_2920_);
lean_dec(v_j_2919_);
return v_res_2921_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__2(lean_object* v_j_2922_, lean_object* v_k_2923_){
_start:
{
lean_object* v___x_2924_; 
v___x_2924_ = l_Lean_Json_getObjValD(v_j_2922_, v_k_2923_);
return l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__2_spec__4(v___x_2924_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__2___boxed(lean_object* v_j_2927_, lean_object* v_k_2928_){
_start:
{
lean_object* v_res_2929_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__2(v_j_2927_, v_k_2928_);
v_res_2929_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2929_, 0, _res.v0);
}
lean_dec_ref(v_k_2928_);
lean_dec(v_j_2927_);
return v_res_2929_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__2(void){
_start:
{
uint8_t v___x_2934_; lean_object* v___x_2935_; lean_object* v___x_2936_; 
v___x_2934_ = 1;
v___x_2935_ = ((lean_object*)(l_Lean_instFromJsonModuleSetup_fromJson___closed__1));
v___x_2936_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2935_, v___x_2934_);
return v___x_2936_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__3(void){
_start:
{
lean_object* v___x_2937_; lean_object* v___x_2938_; lean_object* v___x_2939_; 
v___x_2937_ = ((lean_object*)(l_Lean_instFromJsonImport_fromJson___closed__4));
v___x_2938_ = lean_obj_once(&l_Lean_instFromJsonModuleSetup_fromJson___closed__2, &l_Lean_instFromJsonModuleSetup_fromJson___closed__2_once, _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__2);
v___x_2939_ = lean_string_append(v___x_2938_, v___x_2937_);
return v___x_2939_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__5(void){
_start:
{
uint8_t v___x_2942_; lean_object* v___x_2943_; lean_object* v___x_2944_; 
v___x_2942_ = 1;
v___x_2943_ = ((lean_object*)(l_Lean_instFromJsonModuleSetup_fromJson___closed__4));
v___x_2944_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2943_, v___x_2942_);
return v___x_2944_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__6(void){
_start:
{
lean_object* v___x_2945_; lean_object* v___x_2946_; lean_object* v___x_2947_; 
v___x_2945_ = lean_obj_once(&l_Lean_instFromJsonModuleSetup_fromJson___closed__5, &l_Lean_instFromJsonModuleSetup_fromJson___closed__5_once, _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__5);
v___x_2946_ = lean_obj_once(&l_Lean_instFromJsonModuleSetup_fromJson___closed__3, &l_Lean_instFromJsonModuleSetup_fromJson___closed__3_once, _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__3);
v___x_2947_ = lean_string_append(v___x_2946_, v___x_2945_);
return v___x_2947_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__7(void){
_start:
{
lean_object* v___x_2948_; lean_object* v___x_2949_; lean_object* v___x_2950_; 
v___x_2948_ = ((lean_object*)(l_Lean_instFromJsonImport_fromJson___closed__9));
v___x_2949_ = lean_obj_once(&l_Lean_instFromJsonModuleSetup_fromJson___closed__6, &l_Lean_instFromJsonModuleSetup_fromJson___closed__6_once, _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__6);
v___x_2950_ = lean_string_append(v___x_2949_, v___x_2948_);
return v___x_2950_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__9(void){
_start:
{
uint8_t v___x_2953_; lean_object* v___x_2954_; lean_object* v___x_2955_; 
v___x_2953_ = 1;
v___x_2954_ = ((lean_object*)(l_Lean_instFromJsonModuleSetup_fromJson___closed__8));
v___x_2955_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2954_, v___x_2953_);
return v___x_2955_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__10(void){
_start:
{
lean_object* v___x_2956_; lean_object* v___x_2957_; lean_object* v___x_2958_; 
v___x_2956_ = lean_obj_once(&l_Lean_instFromJsonModuleSetup_fromJson___closed__9, &l_Lean_instFromJsonModuleSetup_fromJson___closed__9_once, _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__9);
v___x_2957_ = lean_obj_once(&l_Lean_instFromJsonModuleSetup_fromJson___closed__3, &l_Lean_instFromJsonModuleSetup_fromJson___closed__3_once, _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__3);
v___x_2958_ = lean_string_append(v___x_2957_, v___x_2956_);
return v___x_2958_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__11(void){
_start:
{
lean_object* v___x_2959_; lean_object* v___x_2960_; lean_object* v___x_2961_; 
v___x_2959_ = ((lean_object*)(l_Lean_instFromJsonImport_fromJson___closed__9));
v___x_2960_ = lean_obj_once(&l_Lean_instFromJsonModuleSetup_fromJson___closed__10, &l_Lean_instFromJsonModuleSetup_fromJson___closed__10_once, _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__10);
v___x_2961_ = lean_string_append(v___x_2960_, v___x_2959_);
return v___x_2961_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__12(void){
_start:
{
lean_object* v___x_2962_; lean_object* v___x_2963_; lean_object* v___x_2964_; 
v___x_2962_ = lean_obj_once(&l_Lean_instFromJsonModuleHeader_fromJson___closed__9, &l_Lean_instFromJsonModuleHeader_fromJson___closed__9_once, _init_l_Lean_instFromJsonModuleHeader_fromJson___closed__9);
v___x_2963_ = lean_obj_once(&l_Lean_instFromJsonModuleSetup_fromJson___closed__3, &l_Lean_instFromJsonModuleSetup_fromJson___closed__3_once, _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__3);
v___x_2964_ = lean_string_append(v___x_2963_, v___x_2962_);
return v___x_2964_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__13(void){
_start:
{
lean_object* v___x_2965_; lean_object* v___x_2966_; lean_object* v___x_2967_; 
v___x_2965_ = ((lean_object*)(l_Lean_instFromJsonImport_fromJson___closed__9));
v___x_2966_ = lean_obj_once(&l_Lean_instFromJsonModuleSetup_fromJson___closed__12, &l_Lean_instFromJsonModuleSetup_fromJson___closed__12_once, _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__12);
v___x_2967_ = lean_string_append(v___x_2966_, v___x_2965_);
return v___x_2967_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__15(void){
_start:
{
uint8_t v___x_2970_; lean_object* v___x_2971_; lean_object* v___x_2972_; 
v___x_2970_ = 1;
v___x_2971_ = ((lean_object*)(l_Lean_instFromJsonModuleSetup_fromJson___closed__14));
v___x_2972_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2971_, v___x_2970_);
return v___x_2972_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__16(void){
_start:
{
lean_object* v___x_2973_; lean_object* v___x_2974_; lean_object* v___x_2975_; 
v___x_2973_ = lean_obj_once(&l_Lean_instFromJsonModuleSetup_fromJson___closed__15, &l_Lean_instFromJsonModuleSetup_fromJson___closed__15_once, _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__15);
v___x_2974_ = lean_obj_once(&l_Lean_instFromJsonModuleSetup_fromJson___closed__3, &l_Lean_instFromJsonModuleSetup_fromJson___closed__3_once, _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__3);
v___x_2975_ = lean_string_append(v___x_2974_, v___x_2973_);
return v___x_2975_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__17(void){
_start:
{
lean_object* v___x_2976_; lean_object* v___x_2977_; lean_object* v___x_2978_; 
v___x_2976_ = ((lean_object*)(l_Lean_instFromJsonImport_fromJson___closed__9));
v___x_2977_ = lean_obj_once(&l_Lean_instFromJsonModuleSetup_fromJson___closed__16, &l_Lean_instFromJsonModuleSetup_fromJson___closed__16_once, _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__16);
v___x_2978_ = lean_string_append(v___x_2977_, v___x_2976_);
return v___x_2978_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__19(void){
_start:
{
uint8_t v___x_2981_; lean_object* v___x_2982_; lean_object* v___x_2983_; 
v___x_2981_ = 1;
v___x_2982_ = ((lean_object*)(l_Lean_instFromJsonModuleSetup_fromJson___closed__18));
v___x_2983_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2982_, v___x_2981_);
return v___x_2983_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__20(void){
_start:
{
lean_object* v___x_2984_; lean_object* v___x_2985_; lean_object* v___x_2986_; 
v___x_2984_ = lean_obj_once(&l_Lean_instFromJsonModuleSetup_fromJson___closed__19, &l_Lean_instFromJsonModuleSetup_fromJson___closed__19_once, _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__19);
v___x_2985_ = lean_obj_once(&l_Lean_instFromJsonModuleSetup_fromJson___closed__3, &l_Lean_instFromJsonModuleSetup_fromJson___closed__3_once, _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__3);
v___x_2986_ = lean_string_append(v___x_2985_, v___x_2984_);
return v___x_2986_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__21(void){
_start:
{
lean_object* v___x_2987_; lean_object* v___x_2988_; lean_object* v___x_2989_; 
v___x_2987_ = ((lean_object*)(l_Lean_instFromJsonImport_fromJson___closed__9));
v___x_2988_ = lean_obj_once(&l_Lean_instFromJsonModuleSetup_fromJson___closed__20, &l_Lean_instFromJsonModuleSetup_fromJson___closed__20_once, _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__20);
v___x_2989_ = lean_string_append(v___x_2988_, v___x_2987_);
return v___x_2989_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__23(void){
_start:
{
uint8_t v___x_2992_; lean_object* v___x_2993_; lean_object* v___x_2994_; 
v___x_2992_ = 1;
v___x_2993_ = ((lean_object*)(l_Lean_instFromJsonModuleSetup_fromJson___closed__22));
v___x_2994_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2993_, v___x_2992_);
return v___x_2994_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__24(void){
_start:
{
lean_object* v___x_2995_; lean_object* v___x_2996_; lean_object* v___x_2997_; 
v___x_2995_ = lean_obj_once(&l_Lean_instFromJsonModuleSetup_fromJson___closed__23, &l_Lean_instFromJsonModuleSetup_fromJson___closed__23_once, _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__23);
v___x_2996_ = lean_obj_once(&l_Lean_instFromJsonModuleSetup_fromJson___closed__3, &l_Lean_instFromJsonModuleSetup_fromJson___closed__3_once, _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__3);
v___x_2997_ = lean_string_append(v___x_2996_, v___x_2995_);
return v___x_2997_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__25(void){
_start:
{
lean_object* v___x_2998_; lean_object* v___x_2999_; lean_object* v___x_3000_; 
v___x_2998_ = ((lean_object*)(l_Lean_instFromJsonImport_fromJson___closed__9));
v___x_2999_ = lean_obj_once(&l_Lean_instFromJsonModuleSetup_fromJson___closed__24, &l_Lean_instFromJsonModuleSetup_fromJson___closed__24_once, _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__24);
v___x_3000_ = lean_string_append(v___x_2999_, v___x_2998_);
return v___x_3000_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__27(void){
_start:
{
uint8_t v___x_3003_; lean_object* v___x_3004_; lean_object* v___x_3005_; 
v___x_3003_ = 1;
v___x_3004_ = ((lean_object*)(l_Lean_instFromJsonModuleSetup_fromJson___closed__26));
v___x_3005_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3004_, v___x_3003_);
return v___x_3005_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__28(void){
_start:
{
lean_object* v___x_3006_; lean_object* v___x_3007_; lean_object* v___x_3008_; 
v___x_3006_ = lean_obj_once(&l_Lean_instFromJsonModuleSetup_fromJson___closed__27, &l_Lean_instFromJsonModuleSetup_fromJson___closed__27_once, _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__27);
v___x_3007_ = lean_obj_once(&l_Lean_instFromJsonModuleSetup_fromJson___closed__3, &l_Lean_instFromJsonModuleSetup_fromJson___closed__3_once, _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__3);
v___x_3008_ = lean_string_append(v___x_3007_, v___x_3006_);
return v___x_3008_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__29(void){
_start:
{
lean_object* v___x_3009_; lean_object* v___x_3010_; lean_object* v___x_3011_; 
v___x_3009_ = ((lean_object*)(l_Lean_instFromJsonImport_fromJson___closed__9));
v___x_3010_ = lean_obj_once(&l_Lean_instFromJsonModuleSetup_fromJson___closed__28, &l_Lean_instFromJsonModuleSetup_fromJson___closed__28_once, _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__28);
v___x_3011_ = lean_string_append(v___x_3010_, v___x_3009_);
return v___x_3011_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__31(void){
_start:
{
uint8_t v___x_3014_; lean_object* v___x_3015_; lean_object* v___x_3016_; 
v___x_3014_ = 1;
v___x_3015_ = ((lean_object*)(l_Lean_instFromJsonModuleSetup_fromJson___closed__30));
v___x_3016_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3015_, v___x_3014_);
return v___x_3016_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__32(void){
_start:
{
lean_object* v___x_3017_; lean_object* v___x_3018_; lean_object* v___x_3019_; 
v___x_3017_ = lean_obj_once(&l_Lean_instFromJsonModuleSetup_fromJson___closed__31, &l_Lean_instFromJsonModuleSetup_fromJson___closed__31_once, _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__31);
v___x_3018_ = lean_obj_once(&l_Lean_instFromJsonModuleSetup_fromJson___closed__3, &l_Lean_instFromJsonModuleSetup_fromJson___closed__3_once, _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__3);
v___x_3019_ = lean_string_append(v___x_3018_, v___x_3017_);
return v___x_3019_;
}
}
static lean_object* _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__33(void){
_start:
{
lean_object* v___x_3020_; lean_object* v___x_3021_; lean_object* v___x_3022_; 
v___x_3020_ = ((lean_object*)(l_Lean_instFromJsonImport_fromJson___closed__9));
v___x_3021_ = lean_obj_once(&l_Lean_instFromJsonModuleSetup_fromJson___closed__32, &l_Lean_instFromJsonModuleSetup_fromJson___closed__32_once, _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__32);
v___x_3022_ = lean_string_append(v___x_3021_, v___x_3020_);
return v___x_3022_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instFromJsonModuleSetup_fromJson(lean_object* v_json_3023_){
_start:
{
lean_object* v___x_3024_; lean_object* v___y_3025_; uint8_t v___y_3026_; 
v___x_3024_ = ((lean_object*)(l_Lean_instReprModuleSetup_repr___redArg___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonImport_fromJson_spec__0(v_json_3023_, v___x_3024_);
v___y_3025_ = _res.v0;
v___y_3026_ = _res.v1;
}
if (v___y_3026_ == 0)
{
lean_object* v___x_3027_; lean_object* v___x_3028_; uint8_t v_tag_3029_; 
v___x_3027_ = lean_obj_once(&l_Lean_instFromJsonModuleSetup_fromJson___closed__7, &l_Lean_instFromJsonModuleSetup_fromJson___closed__7_once, _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__7);
v___x_3028_ = lean_string_append(v___x_3027_, v___y_3025_);
lean_dec(v___y_3025_);
v_tag_3029_ = 0;
struct lean_results_1 _res = {v___x_3028_, v_tag_3029_};
return _res;
}
else
{
lean_object* v___x_3030_; lean_object* v___y_3031_; uint8_t v___y_3032_; 
v___x_3030_ = ((lean_object*)(l_Lean_instToJsonModuleSetup_toJson___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Plugin_fromJson_x3f_spec__1(v_json_3023_, v___x_3030_);
v___y_3031_ = _res.v0;
v___y_3032_ = _res.v1;
}
if (v___y_3032_ == 0)
{
lean_object* v___x_3033_; lean_object* v___x_3034_; uint8_t v_tag_3035_; 
lean_dec(v___y_3025_);
v___x_3033_ = lean_obj_once(&l_Lean_instFromJsonModuleSetup_fromJson___closed__11, &l_Lean_instFromJsonModuleSetup_fromJson___closed__11_once, _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__11);
v___x_3034_ = lean_string_append(v___x_3033_, v___y_3031_);
lean_dec(v___y_3031_);
v_tag_3035_ = 0;
struct lean_results_1 _res = {v___x_3034_, v_tag_3035_};
return _res;
}
else
{
lean_object* v___x_3036_; lean_object* v___y_3037_; uint8_t v___y_3038_; 
v___x_3036_ = ((lean_object*)(l_Lean_instReprModuleHeader_repr___redArg___closed__5));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonImport_fromJson_spec__1(v_json_3023_, v___x_3036_);
v___y_3037_ = _res.v0;
v___y_3038_ = _res.v1;
}
if (v___y_3038_ == 0)
{
lean_object* v___x_3039_; lean_object* v___x_3040_; uint8_t v_tag_3041_; 
lean_dec(v___y_3031_);
lean_dec(v___y_3025_);
v___x_3039_ = lean_obj_once(&l_Lean_instFromJsonModuleSetup_fromJson___closed__13, &l_Lean_instFromJsonModuleSetup_fromJson___closed__13_once, _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__13);
v___x_3040_ = lean_string_append(v___x_3039_, v___y_3037_);
lean_dec(v___y_3037_);
v_tag_3041_ = 0;
struct lean_results_1 _res = {v___x_3040_, v_tag_3041_};
return _res;
}
else
{
lean_object* v___x_3042_; lean_object* v___y_3043_; uint8_t v___y_3044_; 
v___x_3042_ = ((lean_object*)(l_Lean_instReprModuleHeader_repr___redArg___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__0(v_json_3023_, v___x_3042_);
v___y_3043_ = _res.v0;
v___y_3044_ = _res.v1;
}
if (v___y_3044_ == 0)
{
lean_object* v___x_3045_; lean_object* v___x_3046_; uint8_t v_tag_3047_; 
lean_dec(v___y_3037_);
lean_dec(v___y_3031_);
lean_dec(v___y_3025_);
v___x_3045_ = lean_obj_once(&l_Lean_instFromJsonModuleSetup_fromJson___closed__17, &l_Lean_instFromJsonModuleSetup_fromJson___closed__17_once, _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__17);
v___x_3046_ = lean_string_append(v___x_3045_, v___y_3043_);
lean_dec(v___y_3043_);
v_tag_3047_ = 0;
struct lean_results_1 _res = {v___x_3046_, v_tag_3047_};
return _res;
}
else
{
lean_object* v___x_3048_; lean_object* v___y_3049_; uint8_t v___y_3050_; 
v___x_3048_ = ((lean_object*)(l_Lean_instReprModuleSetup_repr___redArg___closed__8));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__1(v_json_3023_, v___x_3048_);
v___y_3049_ = _res.v0;
v___y_3050_ = _res.v1;
}
if (v___y_3050_ == 0)
{
lean_object* v___x_3051_; lean_object* v___x_3052_; uint8_t v_tag_3053_; 
lean_dec(v___y_3043_);
lean_dec(v___y_3037_);
lean_dec(v___y_3031_);
lean_dec(v___y_3025_);
v___x_3051_ = lean_obj_once(&l_Lean_instFromJsonModuleSetup_fromJson___closed__21, &l_Lean_instFromJsonModuleSetup_fromJson___closed__21_once, _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__21);
v___x_3052_ = lean_string_append(v___x_3051_, v___y_3049_);
lean_dec(v___y_3049_);
v_tag_3053_ = 0;
struct lean_results_1 _res = {v___x_3052_, v_tag_3053_};
return _res;
}
else
{
lean_object* v___x_3054_; lean_object* v___y_3055_; uint8_t v___y_3056_; 
v___x_3054_ = ((lean_object*)(l_Lean_instReprModuleSetup_repr___redArg___closed__12));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__2(v_json_3023_, v___x_3054_);
v___y_3055_ = _res.v0;
v___y_3056_ = _res.v1;
}
if (v___y_3056_ == 0)
{
lean_object* v___x_3057_; lean_object* v___x_3058_; uint8_t v_tag_3059_; 
lean_dec(v___y_3049_);
lean_dec(v___y_3043_);
lean_dec(v___y_3037_);
lean_dec(v___y_3031_);
lean_dec(v___y_3025_);
v___x_3057_ = lean_obj_once(&l_Lean_instFromJsonModuleSetup_fromJson___closed__25, &l_Lean_instFromJsonModuleSetup_fromJson___closed__25_once, _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__25);
v___x_3058_ = lean_string_append(v___x_3057_, v___y_3055_);
lean_dec(v___y_3055_);
v_tag_3059_ = 0;
struct lean_results_1 _res = {v___x_3058_, v_tag_3059_};
return _res;
}
else
{
lean_object* v___x_3060_; lean_object* v___y_3061_; uint8_t v___y_3062_; 
v___x_3060_ = ((lean_object*)(l_Lean_instReprModuleSetup_repr___redArg___closed__14));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__3(v_json_3023_, v___x_3060_);
v___y_3061_ = _res.v0;
v___y_3062_ = _res.v1;
}
if (v___y_3062_ == 0)
{
lean_object* v___x_3063_; lean_object* v___x_3064_; uint8_t v_tag_3065_; 
lean_dec(v___y_3055_);
lean_dec(v___y_3049_);
lean_dec(v___y_3043_);
lean_dec(v___y_3037_);
lean_dec(v___y_3031_);
lean_dec(v___y_3025_);
v___x_3063_ = lean_obj_once(&l_Lean_instFromJsonModuleSetup_fromJson___closed__29, &l_Lean_instFromJsonModuleSetup_fromJson___closed__29_once, _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__29);
v___x_3064_ = lean_string_append(v___x_3063_, v___y_3061_);
lean_dec(v___y_3061_);
v_tag_3065_ = 0;
struct lean_results_1 _res = {v___x_3064_, v_tag_3065_};
return _res;
}
else
{
lean_object* v___x_3066_; lean_object* v___y_3067_; uint8_t v___y_3068_; 
v___x_3066_ = ((lean_object*)(l_Lean_instReprModuleSetup_repr___redArg___closed__16));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonModuleSetup_fromJson_spec__4(v_json_3023_, v___x_3066_);
v___y_3067_ = _res.v0;
v___y_3068_ = _res.v1;
}
if (v___y_3068_ == 0)
{
lean_object* v___x_3069_; lean_object* v___x_3070_; uint8_t v_tag_3071_; 
lean_dec(v___y_3061_);
lean_dec(v___y_3055_);
lean_dec(v___y_3049_);
lean_dec(v___y_3043_);
lean_dec(v___y_3037_);
lean_dec(v___y_3031_);
lean_dec(v___y_3025_);
v___x_3069_ = lean_obj_once(&l_Lean_instFromJsonModuleSetup_fromJson___closed__33, &l_Lean_instFromJsonModuleSetup_fromJson___closed__33_once, _init_l_Lean_instFromJsonModuleSetup_fromJson___closed__33);
v___x_3070_ = lean_string_append(v___x_3069_, v___y_3067_);
lean_dec(v___y_3067_);
v_tag_3071_ = 0;
struct lean_results_1 _res = {v___x_3070_, v_tag_3071_};
return _res;
}
else
{
lean_object* v___x_3072_; uint8_t v___x_3073_; uint8_t v_tag_3074_; 
v___x_3072_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_3072_, 0, v___y_3025_);
lean_ctor_set(v___x_3072_, 1, v___y_3031_);
lean_ctor_set(v___x_3072_, 2, v___y_3043_);
lean_ctor_set(v___x_3072_, 3, v___y_3049_);
lean_ctor_set(v___x_3072_, 4, v___y_3055_);
lean_ctor_set(v___x_3072_, 5, v___y_3061_);
lean_ctor_set(v___x_3072_, 6, v___y_3067_);
v___x_3073_ = lean_unbox(v___y_3037_);
lean_dec(v___y_3037_);
lean_ctor_set_uint8(v___x_3072_, sizeof(void*)*7, v___x_3073_);
v_tag_3074_ = 1;
struct lean_results_1 _res = {v___x_3072_, v_tag_3074_};
return _res;
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instFromJsonModuleSetup_fromJson___boxed(lean_object* v_json_3075_){
_start:
{
lean_object* v_res_3076_; 
{
struct lean_results_1 _res = l_Lean_instFromJsonModuleSetup_fromJson(v_json_3075_);
v_res_3076_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3076_, 0, _res.v0);
}
lean_dec(v_json_3075_);
return v_res_3076_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ModuleSetup_load(lean_object* v_path_3080_){
_start:
{
lean_object* v___y_3082_; uint8_t v___y_3083_; 
{
struct lean_results_1 _res = l_IO_FS_readFile(v_path_3080_);
v___y_3082_ = _res.v0;
v___y_3083_ = _res.v1;
}
if (v___y_3083_ == 0)
{
lean_object* v_a_3085_; lean_object* v___y_3093_; uint8_t v___y_3094_; 
{
struct lean_results_1 _res = l_Lean_Json_parse(v___y_3082_);
v___y_3093_ = _res.v0;
v___y_3094_ = _res.v1;
}
if (v___y_3094_ == 0)
{
v_a_3085_ = v___y_3093_;
goto v___jp_3084_;
}
else
{
lean_object* v___y_3095_; uint8_t v___y_3096_; 
{
struct lean_results_1 _res = l_Lean_instFromJsonModuleSetup_fromJson(v___y_3093_);
v___y_3095_ = _res.v0;
v___y_3096_ = _res.v1;
}
lean_dec(v___y_3093_);
if (v___y_3096_ == 0)
{
v_a_3085_ = v___y_3095_;
goto v___jp_3084_;
}
else
{
uint8_t v_tag_3097_; 
v_tag_3097_ = 0;
struct lean_results_1 _res = {v___y_3095_, v_tag_3097_};
return _res;
}
}
v___jp_3084_:
{
lean_object* v___x_3086_; lean_object* v___x_3087_; lean_object* v___x_3088_; lean_object* v___x_3089_; lean_object* v___x_3090_; lean_object* v___x_3091_; uint8_t v_tag_3092_; 
v___x_3086_ = ((lean_object*)(l_Lean_ModuleSetup_load___closed__0));
v___x_3087_ = lean_string_append(v___x_3086_, v_path_3080_);
v___x_3088_ = ((lean_object*)(l_Lean_instFromJsonImport_fromJson___closed__9));
v___x_3089_ = lean_string_append(v___x_3087_, v___x_3088_);
v___x_3090_ = lean_string_append(v___x_3089_, v_a_3085_);
lean_dec_ref(v_a_3085_);
v___x_3091_ = lean_mk_io_user_error(v___x_3090_);
v_tag_3092_ = 1;
struct lean_results_1 _res = {v___x_3091_, v_tag_3092_};
return _res;
}
}
else
{
uint8_t v_tag_3098_; 
v_tag_3098_ = 1;
struct lean_results_1 _res = {v___y_3082_, v_tag_3098_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ModuleSetup_load___boxed(lean_object* v_path_3099_, lean_object* v_a_3100_){
_start:
{
lean_object* v_res_3101_; 
{
struct lean_results_1 _res = l_Lean_ModuleSetup_load(v_path_3099_);
v_res_3101_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3101_, 0, _res.v0);
}
lean_dec_ref(v_path_3099_);
return v_res_3101_;
}
}
lean_object* runtime_initialize_Lean_Data_Json_Parser(uint8_t builtin);
lean_object* runtime_initialize_Lean_Util_LeanOptions(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Setup(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Data_Json_Parser(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_LeanOptions(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_instInhabitedIRPhases_default = _init_l_Lean_instInhabitedIRPhases_default();
l_Lean_instInhabitedIRPhases = _init_l_Lean_instInhabitedIRPhases();
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Setup(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Data_Json_Parser(uint8_t builtin);
lean_object* initialize_Lean_Util_LeanOptions(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Setup(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Data_Json_Parser(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Util_LeanOptions(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Setup(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Setup(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Setup(builtin);
}
#ifdef __cplusplus
}
#endif
