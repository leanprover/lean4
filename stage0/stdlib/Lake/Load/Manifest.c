// Lean compiler output
// Module: Lake.Load.Manifest
// Imports: public import Lake.Util.Version public import Lake.Config.Defaults public import Lake.Util.Git import Lake.Util.Error public import Lake.Util.FilePath import Lake.Util.JsonObject import Init.Data.Option.Coe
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
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_string_append(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Json_getObj_x3f(lean_object*);
lean_object* l_Lake_JsonObject_getJson_x3f(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Name_fromJson_x3f(lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
struct lean_results_1 l_Lean_Json_getStr_x3f(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Json_getBool_x3f(lean_object*);
extern lean_object* l_Lake_defaultManifestFile;
extern lean_object* l_Lake_defaultConfigFile;
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Json_pretty(lean_object*, lean_object*);
lean_object* l_String_toName(lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
lean_object* lean_array_uget(lean_object*, size_t);
uint8_t l_Lake_StdVer_compare(lean_object*, lean_object*);
lean_object* l_Lean_Json_getTag_x3f(lean_object*);
struct lean_results_1 l_Lean_Json_parseCtorFields(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
uint8_t lean_string_compare(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
uint8_t l_Lake_instOrdSemVerCore_ord(lean_object*, lean_object*);
lean_object* l_Lake_SemVerCore_toString(lean_object*);
lean_object* l_Lake_StdVer_toString(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_abs(lean_object*);
struct lean_results_1 l_Lake_StdVer_parse(lean_object*);
extern lean_object* l_Lake_defaultLakeDir;
lean_object* l_Lake_mkRelPathString(lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Json_mkObj(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
struct lean_results_1 l_IO_FS_readFile(lean_object*);
lean_object* lean_mk_io_user_error(lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
struct lean_results_1 l_Lean_Json_parse(lean_object*);
lean_object* lean_string_push(lean_object*, uint32_t);
struct lean_results_1 l_IO_FS_writeFile(lean_object*, lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
lean_object* l_Lake_joinRelative(lean_object*, lean_object*);
static const lean_ctor_object l_Lake_Manifest_version___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(3) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lake_Manifest_version___closed__0 = (const lean_object*)&l_Lake_Manifest_version___closed__0_value;
static const lean_string_object l_Lake_Manifest_version___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lake_Manifest_version___closed__1 = (const lean_object*)&l_Lake_Manifest_version___closed__1_value;
static const lean_ctor_object l_Lake_Manifest_version___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_Manifest_version___closed__0_value),((lean_object*)&l_Lake_Manifest_version___closed__1_value)}};
static const lean_object* l_Lake_Manifest_version___closed__2 = (const lean_object*)&l_Lake_Manifest_version___closed__2_value;
LEAN_EXPORT const lean_object* l_Lake_Manifest_version = (const lean_object*)&l_Lake_Manifest_version___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lake_Load_Manifest_0__Lake_PackageEntryV6_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Manifest_0__Lake_PackageEntryV6_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Manifest_0__Lake_PackageEntryV6_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Manifest_0__Lake_PackageEntryV6_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Manifest_0__Lake_PackageEntryV6_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Manifest_0__Lake_PackageEntryV6_path_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Manifest_0__Lake_PackageEntryV6_path_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Manifest_0__Lake_PackageEntryV6_git_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Manifest_0__Lake_PackageEntryV6_git_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__1___closed__0 = (const lean_object*)&l_Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__2___boxed(lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "[anonymous]"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__0_spec__0___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__0_spec__0___closed__0_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__0_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "expected a `Name`, got '"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__0_spec__0___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__0_spec__0___closed__1_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__0_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__0_spec__0___closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__0_spec__0___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__0_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_NameMap_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "expected a `NameMap`, got '"};
static const lean_object* l_Lean_NameMap_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__0___closed__0 = (const lean_object*)&l_Lean_NameMap_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_NameMap_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameMap_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__0___boxed(lean_object*);
static const lean_string_object l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "no inductive tag found"};
static const lean_object* l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__0 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__0_value;
static const lean_ctor_object l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__0_value)}};
static const lean_object* l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__1 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__1_value;
static const lean_string_object l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "path"};
static const lean_object* l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__2 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__2_value;
static const lean_string_object l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "git"};
static const lean_object* l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__3 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__3_value;
static const lean_string_object l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "no inductive constructor matched"};
static const lean_object* l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__4 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__4_value;
static const lean_ctor_object l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__4_value)}};
static const lean_object* l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__5 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__5_value;
static const lean_string_object l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "name"};
static const lean_object* l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__6 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__6_value;
static const lean_ctor_object l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__6_value),LEAN_SCALAR_PTR_LITERAL(84, 246, 234, 130, 97, 205, 144, 82)}};
static const lean_object* l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__7 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__7_value;
static const lean_string_object l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "opts"};
static const lean_object* l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__8 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__8_value;
static const lean_ctor_object l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__8_value),LEAN_SCALAR_PTR_LITERAL(49, 15, 216, 57, 127, 228, 200, 93)}};
static const lean_object* l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__9 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__9_value;
static const lean_string_object l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "inherited"};
static const lean_object* l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__10 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__10_value;
static const lean_ctor_object l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__10_value),LEAN_SCALAR_PTR_LITERAL(5, 243, 84, 167, 125, 155, 180, 170)}};
static const lean_object* l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__11 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__11_value;
static const lean_string_object l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "url"};
static const lean_object* l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__12 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__12_value;
static const lean_ctor_object l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__12_value),LEAN_SCALAR_PTR_LITERAL(223, 8, 114, 234, 1, 186, 24, 188)}};
static const lean_object* l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__13 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__13_value;
static const lean_string_object l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "rev"};
static const lean_object* l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__14 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__14_value;
static const lean_ctor_object l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__14_value),LEAN_SCALAR_PTR_LITERAL(215, 226, 195, 78, 237, 95, 37, 186)}};
static const lean_object* l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__15 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__15_value;
static const lean_string_object l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "inputRev\?"};
static const lean_object* l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__16 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__16_value;
static const lean_ctor_object l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__16_value),LEAN_SCALAR_PTR_LITERAL(35, 252, 185, 60, 100, 164, 29, 176)}};
static const lean_object* l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__17 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__17_value;
static const lean_string_object l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "subDir\?"};
static const lean_object* l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__18 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__18_value;
static const lean_ctor_object l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__18_value),LEAN_SCALAR_PTR_LITERAL(200, 131, 32, 198, 225, 97, 240, 33)}};
static const lean_object* l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__19 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__19_value;
static const lean_array_object l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*7, .m_other = 0, .m_tag = 246}, .m_size = 7, .m_capacity = 7, .m_data = {((lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__7_value),((lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__9_value),((lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__11_value),((lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__13_value),((lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__15_value),((lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__17_value),((lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__19_value)}};
static const lean_object* l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__20 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__20_value;
static const lean_ctor_object l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__20_value)}};
static const lean_object* l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__21 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__21_value;
static const lean_string_object l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "dir"};
static const lean_object* l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__22 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__22_value;
static const lean_ctor_object l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__22_value),LEAN_SCALAR_PTR_LITERAL(133, 174, 87, 196, 58, 217, 0, 187)}};
static const lean_object* l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__23 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__23_value;
static const lean_array_object l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 246}, .m_size = 4, .m_capacity = 4, .m_data = {((lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__7_value),((lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__9_value),((lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__11_value),((lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__23_value)}};
static const lean_object* l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__24 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__24_value;
static const lean_ctor_object l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__24_value)}};
static const lean_object* l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__25 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__25_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___boxed(lean_object*);
static const lean_closure_object l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6___closed__0 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Option_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0_spec__3___redArg(lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.Data.DTreeMap.Internal.Balancing"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__0_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.DTreeMap.Internal.Impl.balanceL!"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__1_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "balanceL! input was not balanced"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__2_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__3;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__4;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.DTreeMap.Internal.Impl.balanceR!"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__5 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__5_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "balanceR! input was not balanced"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__6 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__6_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__7;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__8;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__1_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__1(lean_object*, lean_object*);
static const lean_closure_object l___private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6___closed__0 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6___closed__0_value;
static const lean_ctor_object l_Lake_instInhabitedPackageEntryV6_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 8, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l_Lake_Manifest_version___closed__1_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lake_instInhabitedPackageEntryV6_default___closed__0 = (const lean_object*)&l_Lake_instInhabitedPackageEntryV6_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instInhabitedPackageEntryV6_default = (const lean_object*)&l_Lake_instInhabitedPackageEntryV6_default___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_Load_Manifest_0__Lake_instInhabitedPackageEntryV6 = (const lean_object*)&l_Lake_instInhabitedPackageEntryV6_default___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_PackageEntrySrc_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lake_PackageEntrySrc_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_PackageEntrySrc_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_PackageEntrySrc_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_PackageEntrySrc_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_PackageEntrySrc_path_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_PackageEntrySrc_path_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_PackageEntrySrc_git_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_PackageEntrySrc_git_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lake_instInhabitedPackageEntrySrc_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_Manifest_version___closed__1_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lake_instInhabitedPackageEntrySrc_default___closed__0 = (const lean_object*)&l_Lake_instInhabitedPackageEntrySrc_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instInhabitedPackageEntrySrc_default = (const lean_object*)&l_Lake_instInhabitedPackageEntrySrc_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instInhabitedPackageEntrySrc = (const lean_object*)&l_Lake_instInhabitedPackageEntrySrc_default___closed__0_value;
static lean_once_cell_t l_Lake_instInhabitedPackageEntry_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instInhabitedPackageEntry_default___closed__0;
LEAN_EXPORT lean_object* l_Lake_instInhabitedPackageEntry_default;
LEAN_EXPORT lean_object* l_Lake_instInhabitedPackageEntry;
static const lean_string_object l_Lake_PackageEntry_toJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "scope"};
static const lean_object* l_Lake_PackageEntry_toJson___closed__0 = (const lean_object*)&l_Lake_PackageEntry_toJson___closed__0_value;
static const lean_string_object l_Lake_PackageEntry_toJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "configFile"};
static const lean_object* l_Lake_PackageEntry_toJson___closed__1 = (const lean_object*)&l_Lake_PackageEntry_toJson___closed__1_value;
static const lean_string_object l_Lake_PackageEntry_toJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "manifestFile"};
static const lean_object* l_Lake_PackageEntry_toJson___closed__2 = (const lean_object*)&l_Lake_PackageEntry_toJson___closed__2_value;
static const lean_string_object l_Lake_PackageEntry_toJson___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "type"};
static const lean_object* l_Lake_PackageEntry_toJson___closed__3 = (const lean_object*)&l_Lake_PackageEntry_toJson___closed__3_value;
static const lean_ctor_object l_Lake_PackageEntry_toJson___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__2_value)}};
static const lean_object* l_Lake_PackageEntry_toJson___closed__4 = (const lean_object*)&l_Lake_PackageEntry_toJson___closed__4_value;
static const lean_ctor_object l_Lake_PackageEntry_toJson___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_PackageEntry_toJson___closed__3_value),((lean_object*)&l_Lake_PackageEntry_toJson___closed__4_value)}};
static const lean_object* l_Lake_PackageEntry_toJson___closed__5 = (const lean_object*)&l_Lake_PackageEntry_toJson___closed__5_value;
static const lean_string_object l_Lake_PackageEntry_toJson___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "copy"};
static const lean_object* l_Lake_PackageEntry_toJson___closed__6 = (const lean_object*)&l_Lake_PackageEntry_toJson___closed__6_value;
static const lean_ctor_object l_Lake_PackageEntry_toJson___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__3_value)}};
static const lean_object* l_Lake_PackageEntry_toJson___closed__7 = (const lean_object*)&l_Lake_PackageEntry_toJson___closed__7_value;
static const lean_ctor_object l_Lake_PackageEntry_toJson___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_PackageEntry_toJson___closed__3_value),((lean_object*)&l_Lake_PackageEntry_toJson___closed__7_value)}};
static const lean_object* l_Lake_PackageEntry_toJson___closed__8 = (const lean_object*)&l_Lake_PackageEntry_toJson___closed__8_value;
static const lean_string_object l_Lake_PackageEntry_toJson___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "inputRev"};
static const lean_object* l_Lake_PackageEntry_toJson___closed__9 = (const lean_object*)&l_Lake_PackageEntry_toJson___closed__9_value;
static const lean_string_object l_Lake_PackageEntry_toJson___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "subDir"};
static const lean_object* l_Lake_PackageEntry_toJson___closed__10 = (const lean_object*)&l_Lake_PackageEntry_toJson___closed__10_value;
LEAN_EXPORT lean_object* l_Lake_PackageEntry_toJson(lean_object*);
static const lean_closure_object l_Lake_PackageEntry_instToJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_PackageEntry_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_PackageEntry_instToJson___closed__0 = (const lean_object*)&l_Lake_PackageEntry_instToJson___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_PackageEntry_instToJson = (const lean_object*)&l_Lake_PackageEntry_instToJson___closed__0_value;
static const lean_ctor_object l_Lean_Option_fromJson_x3f___at___00Lake_PackageEntry_fromJson_x3f_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_PackageEntry_fromJson_x3f_spec__0___closed__0 = (const lean_object*)&l_Lean_Option_fromJson_x3f___at___00Lake_PackageEntry_fromJson_x3f_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lake_PackageEntry_fromJson_x3f_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_PackageEntry_fromJson_x3f_spec__0___boxed(lean_object*);
static const lean_string_object l_Lake_PackageEntry_fromJson_x3f___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "package entry: "};
static const lean_object* l_Lake_PackageEntry_fromJson_x3f___lam__0___closed__0 = (const lean_object*)&l_Lake_PackageEntry_fromJson_x3f___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_PackageEntry_fromJson_x3f___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lake_PackageEntry_fromJson_x3f___lam__0___boxed(lean_object*);
static const lean_string_object l_Lake_PackageEntry_fromJson_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "property not found: name"};
static const lean_object* l_Lake_PackageEntry_fromJson_x3f___closed__0 = (const lean_object*)&l_Lake_PackageEntry_fromJson_x3f___closed__0_value;
static const lean_string_object l_Lake_PackageEntry_fromJson_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "name: "};
static const lean_object* l_Lake_PackageEntry_fromJson_x3f___closed__1 = (const lean_object*)&l_Lake_PackageEntry_fromJson_x3f___closed__1_value;
static const lean_string_object l_Lake_PackageEntry_fromJson_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "package entry '"};
static const lean_object* l_Lake_PackageEntry_fromJson_x3f___closed__2 = (const lean_object*)&l_Lake_PackageEntry_fromJson_x3f___closed__2_value;
static const lean_string_object l_Lake_PackageEntry_fromJson_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "': "};
static const lean_object* l_Lake_PackageEntry_fromJson_x3f___closed__3 = (const lean_object*)&l_Lake_PackageEntry_fromJson_x3f___closed__3_value;
static const lean_string_object l_Lake_PackageEntry_fromJson_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "subDir: "};
static const lean_object* l_Lake_PackageEntry_fromJson_x3f___closed__4 = (const lean_object*)&l_Lake_PackageEntry_fromJson_x3f___closed__4_value;
static const lean_string_object l_Lake_PackageEntry_fromJson_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "unknown package entry type '"};
static const lean_object* l_Lake_PackageEntry_fromJson_x3f___closed__5 = (const lean_object*)&l_Lake_PackageEntry_fromJson_x3f___closed__5_value;
static const lean_string_object l_Lake_PackageEntry_fromJson_x3f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "property not found: url"};
static const lean_object* l_Lake_PackageEntry_fromJson_x3f___closed__6 = (const lean_object*)&l_Lake_PackageEntry_fromJson_x3f___closed__6_value;
static const lean_string_object l_Lake_PackageEntry_fromJson_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "url: "};
static const lean_object* l_Lake_PackageEntry_fromJson_x3f___closed__7 = (const lean_object*)&l_Lake_PackageEntry_fromJson_x3f___closed__7_value;
static const lean_string_object l_Lake_PackageEntry_fromJson_x3f___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "property not found: rev"};
static const lean_object* l_Lake_PackageEntry_fromJson_x3f___closed__8 = (const lean_object*)&l_Lake_PackageEntry_fromJson_x3f___closed__8_value;
static const lean_string_object l_Lake_PackageEntry_fromJson_x3f___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "rev: "};
static const lean_object* l_Lake_PackageEntry_fromJson_x3f___closed__9 = (const lean_object*)&l_Lake_PackageEntry_fromJson_x3f___closed__9_value;
static const lean_string_object l_Lake_PackageEntry_fromJson_x3f___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "inputRev: "};
static const lean_object* l_Lake_PackageEntry_fromJson_x3f___closed__10 = (const lean_object*)&l_Lake_PackageEntry_fromJson_x3f___closed__10_value;
static const lean_string_object l_Lake_PackageEntry_fromJson_x3f___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "property not found: dir"};
static const lean_object* l_Lake_PackageEntry_fromJson_x3f___closed__11 = (const lean_object*)&l_Lake_PackageEntry_fromJson_x3f___closed__11_value;
static const lean_string_object l_Lake_PackageEntry_fromJson_x3f___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "dir: "};
static const lean_object* l_Lake_PackageEntry_fromJson_x3f___closed__12 = (const lean_object*)&l_Lake_PackageEntry_fromJson_x3f___closed__12_value;
static const lean_string_object l_Lake_PackageEntry_fromJson_x3f___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "copy: "};
static const lean_object* l_Lake_PackageEntry_fromJson_x3f___closed__13 = (const lean_object*)&l_Lake_PackageEntry_fromJson_x3f___closed__13_value;
static const lean_string_object l_Lake_PackageEntry_fromJson_x3f___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "manifestFile: "};
static const lean_object* l_Lake_PackageEntry_fromJson_x3f___closed__14 = (const lean_object*)&l_Lake_PackageEntry_fromJson_x3f___closed__14_value;
static const lean_string_object l_Lake_PackageEntry_fromJson_x3f___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "property not found: type"};
static const lean_object* l_Lake_PackageEntry_fromJson_x3f___closed__15 = (const lean_object*)&l_Lake_PackageEntry_fromJson_x3f___closed__15_value;
static const lean_string_object l_Lake_PackageEntry_fromJson_x3f___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "type: "};
static const lean_object* l_Lake_PackageEntry_fromJson_x3f___closed__16 = (const lean_object*)&l_Lake_PackageEntry_fromJson_x3f___closed__16_value;
static const lean_string_object l_Lake_PackageEntry_fromJson_x3f___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "property not found: inherited"};
static const lean_object* l_Lake_PackageEntry_fromJson_x3f___closed__17 = (const lean_object*)&l_Lake_PackageEntry_fromJson_x3f___closed__17_value;
static const lean_string_object l_Lake_PackageEntry_fromJson_x3f___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "inherited: "};
static const lean_object* l_Lake_PackageEntry_fromJson_x3f___closed__18 = (const lean_object*)&l_Lake_PackageEntry_fromJson_x3f___closed__18_value;
static const lean_string_object l_Lake_PackageEntry_fromJson_x3f___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "configFile: "};
static const lean_object* l_Lake_PackageEntry_fromJson_x3f___closed__19 = (const lean_object*)&l_Lake_PackageEntry_fromJson_x3f___closed__19_value;
static const lean_string_object l_Lake_PackageEntry_fromJson_x3f___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "scope: "};
static const lean_object* l_Lake_PackageEntry_fromJson_x3f___closed__20 = (const lean_object*)&l_Lake_PackageEntry_fromJson_x3f___closed__20_value;
LEAN_EXPORT struct lean_results_1 l_Lake_PackageEntry_fromJson_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lake_PackageEntry_fromJson_x3f___boxed(lean_object*);
static const lean_closure_object l_Lake_PackageEntry_instFromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_PackageEntry_fromJson_x3f___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_PackageEntry_instFromJson___closed__0 = (const lean_object*)&l_Lake_PackageEntry_instFromJson___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_PackageEntry_instFromJson = (const lean_object*)&l_Lake_PackageEntry_instFromJson___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_PackageEntry_prettyName(lean_object*);
LEAN_EXPORT lean_object* l_Lake_PackageEntry_dirName(lean_object*);
LEAN_EXPORT lean_object* l_Lake_PackageEntry_inputRev_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lake_PackageEntry_inputRev_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_PackageEntry_setInherited(lean_object*);
LEAN_EXPORT lean_object* l_Lake_PackageEntry_setConfigFile(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_PackageEntry_setManifestFile(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_PackageEntry_inDirectory(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Manifest_0__Lake_PackageEntry_ofV6(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Manifest_0__Lake_PackageEntry_ofV6___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Manifest_addPackage(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_Manifest_toJson_spec__0_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_Manifest_toJson_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lake_Manifest_toJson_spec__0(lean_object*);
static const lean_string_object l_Lake_Manifest_toJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "version"};
static const lean_object* l_Lake_Manifest_toJson___closed__0 = (const lean_object*)&l_Lake_Manifest_toJson___closed__0_value;
static lean_once_cell_t l_Lake_Manifest_toJson___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Manifest_toJson___closed__1;
static lean_once_cell_t l_Lake_Manifest_toJson___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Manifest_toJson___closed__2;
static lean_once_cell_t l_Lake_Manifest_toJson___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Manifest_toJson___closed__3;
static const lean_string_object l_Lake_Manifest_toJson___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "fixedToolchain"};
static const lean_object* l_Lake_Manifest_toJson___closed__4 = (const lean_object*)&l_Lake_Manifest_toJson___closed__4_value;
static const lean_string_object l_Lake_Manifest_toJson___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "lakeDir"};
static const lean_object* l_Lake_Manifest_toJson___closed__5 = (const lean_object*)&l_Lake_Manifest_toJson___closed__5_value;
static const lean_string_object l_Lake_Manifest_toJson___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "packagesDir"};
static const lean_object* l_Lake_Manifest_toJson___closed__6 = (const lean_object*)&l_Lake_Manifest_toJson___closed__6_value;
static const lean_string_object l_Lake_Manifest_toJson___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "packages"};
static const lean_object* l_Lake_Manifest_toJson___closed__7 = (const lean_object*)&l_Lake_Manifest_toJson___closed__7_value;
LEAN_EXPORT lean_object* l_Lake_Manifest_toJson(lean_object*);
static const lean_closure_object l_Lake_Manifest_instToJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_Manifest_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Manifest_instToJson___closed__0 = (const lean_object*)&l_Lake_Manifest_instToJson___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_Manifest_instToJson = (const lean_object*)&l_Lake_Manifest_instToJson___closed__0_value;
static const lean_string_object l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "invalid version '"};
static const lean_object* l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___closed__0 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___closed__0_value;
static const lean_string_object l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = "'; you may need to update your 'lean-toolchain'"};
static const lean_object* l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___closed__1 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___closed__1_value;
static const lean_ctor_object l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(5) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___closed__2 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___closed__2_value;
static const lean_string_object l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "incompatible manifest version '"};
static const lean_object* l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___closed__3 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___closed__3_value;
static const lean_string_object l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "schema version '"};
static const lean_object* l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___closed__4 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___closed__4_value;
static const lean_string_object l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 49, .m_data = "' is of a higher major version than this Lake's '"};
static const lean_object* l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___closed__5 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___closed__5_value;
static lean_once_cell_t l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___closed__6;
static const lean_string_object l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "schemaVersion"};
static const lean_object* l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___closed__7 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___closed__7_value;
static const lean_string_object l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "property not found: schemaVersion"};
static const lean_object* l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___closed__8 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___closed__8_value;
static const lean_ctor_object l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___closed__8_value)}};
static const lean_object* l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___closed__9 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___closed__9_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__2_spec__3_spec__5(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__2_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__2_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "expected JSON array, got '"};
static const lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__2_spec__3___closed__0 = (const lean_object*)&l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__2_spec__3___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__2_spec__3(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__2_spec__3___boxed(lean_object*);
static const lean_ctor_object l_Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__2___closed__0 = (const lean_object*)&l_Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__2___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__2___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__1_spec__1_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__1_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__1_spec__1___boxed(lean_object*);
static const lean_ctor_object l_Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__1___closed__0 = (const lean_object*)&l_Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lake_Load_Manifest_0__Lake_Manifest_getPackages___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lake_Load_Manifest_0__Lake_Manifest_getPackages___closed__0 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_Manifest_getPackages___closed__0_value;
static const lean_ctor_object l___private_Lake_Load_Manifest_0__Lake_Manifest_getPackages___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Load_Manifest_0__Lake_Manifest_getPackages___closed__0_value)}};
static const lean_object* l___private_Lake_Load_Manifest_0__Lake_Manifest_getPackages___closed__1 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_Manifest_getPackages___closed__1_value;
static const lean_string_object l___private_Lake_Load_Manifest_0__Lake_Manifest_getPackages___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "packages: "};
static const lean_object* l___private_Lake_Load_Manifest_0__Lake_Manifest_getPackages___closed__2 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_Manifest_getPackages___closed__2_value;
static const lean_array_object l___private_Lake_Load_Manifest_0__Lake_Manifest_getPackages___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lake_Load_Manifest_0__Lake_Manifest_getPackages___closed__3 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_Manifest_getPackages___closed__3_value;
static const lean_ctor_object l___private_Lake_Load_Manifest_0__Lake_Manifest_getPackages___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(7) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lake_Load_Manifest_0__Lake_Manifest_getPackages___closed__4 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_Manifest_getPackages___closed__4_value;
static const lean_ctor_object l___private_Lake_Load_Manifest_0__Lake_Manifest_getPackages___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_Load_Manifest_0__Lake_Manifest_getPackages___closed__4_value),((lean_object*)&l_Lake_Manifest_version___closed__1_value)}};
static const lean_object* l___private_Lake_Load_Manifest_0__Lake_Manifest_getPackages___closed__5 = (const lean_object*)&l___private_Lake_Load_Manifest_0__Lake_Manifest_getPackages___closed__5_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Manifest_0__Lake_Manifest_getPackages(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Manifest_0__Lake_Manifest_getPackages___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Option_fromJson_x3f___at___00Lake_Manifest_fromJson_x3f_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_Manifest_fromJson_x3f_spec__0___closed__0 = (const lean_object*)&l_Lean_Option_fromJson_x3f___at___00Lake_Manifest_fromJson_x3f_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lake_Manifest_fromJson_x3f_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_Manifest_fromJson_x3f_spec__0___boxed(lean_object*);
static const lean_string_object l_Lake_Manifest_fromJson_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "packagesDir: "};
static const lean_object* l_Lake_Manifest_fromJson_x3f___closed__0 = (const lean_object*)&l_Lake_Manifest_fromJson_x3f___closed__0_value;
static const lean_string_object l_Lake_Manifest_fromJson_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "lakeDir: "};
static const lean_object* l_Lake_Manifest_fromJson_x3f___closed__1 = (const lean_object*)&l_Lake_Manifest_fromJson_x3f___closed__1_value;
static const lean_string_object l_Lake_Manifest_fromJson_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fixedToolchain: "};
static const lean_object* l_Lake_Manifest_fromJson_x3f___closed__2 = (const lean_object*)&l_Lake_Manifest_fromJson_x3f___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lake_Manifest_fromJson_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Manifest_fromJson_x3f___boxed(lean_object*);
static const lean_closure_object l_Lake_Manifest_instFromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_Manifest_fromJson_x3f___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Manifest_instFromJson___closed__0 = (const lean_object*)&l_Lake_Manifest_instFromJson___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_Manifest_instFromJson = (const lean_object*)&l_Lake_Manifest_instFromJson___closed__0_value;
static const lean_string_object l_Lake_Manifest_parse___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "invalid JSON: "};
static const lean_object* l_Lake_Manifest_parse___closed__0 = (const lean_object*)&l_Lake_Manifest_parse___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lake_Manifest_parse(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Manifest_parse___boxed(lean_object*);
static const lean_string_object l_Lake_Manifest_load___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ": "};
static const lean_object* l_Lake_Manifest_load___closed__0 = (const lean_object*)&l_Lake_Manifest_load___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lake_Manifest_load(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Manifest_load___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_Manifest_load_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Manifest_load_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_Manifest_save(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Manifest_save___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_Manifest_decodeEntries(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Manifest_decodeEntries___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_Manifest_parseEntries(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Manifest_parseEntries___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_Manifest_loadEntries(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Manifest_loadEntries___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_Manifest_tryLoadEntries(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Manifest_tryLoadEntries___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lake_Manifest_saveEntries___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Manifest_saveEntries___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lake_Manifest_saveEntries(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Manifest_saveEntries___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Manifest_0__Lake_PackageEntryV6_ctorIdx___impl(lean_object* v_x_10_){
_start:
{
lean_object* v___x_11_; 
v___x_11_ = lean_obj_tag_nat(v_x_10_);
return v___x_11_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Manifest_0__Lake_PackageEntryV6_ctorIdx___impl___boxed(lean_object* v_x_12_){
_start:
{
lean_object* v_res_13_; 
v_res_13_ = l___private_Lake_Load_Manifest_0__Lake_PackageEntryV6_ctorIdx___impl(v_x_12_);
lean_dec_ref(v_x_12_);
return v_res_13_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Manifest_0__Lake_PackageEntryV6_ctorElim___redArg(lean_object* v_t_14_, lean_object* v_k_15_){
_start:
{
if (lean_ptr_tag(v_t_14_) == 0)
{
lean_object* v_name_16_; lean_object* v_opts_17_; uint8_t v_inherited_18_; lean_object* v_dir_19_; lean_object* v___x_20_; lean_object* v___x_21_; 
v_name_16_ = lean_ctor_get(v_t_14_, 0);
lean_inc(v_name_16_);
v_opts_17_ = lean_ctor_get(v_t_14_, 1);
lean_inc(v_opts_17_);
v_inherited_18_ = lean_ctor_get_uint8(v_t_14_, sizeof(void*)*3);
v_dir_19_ = lean_ctor_get(v_t_14_, 2);
lean_inc_ref(v_dir_19_);
lean_dec_ref_known(v_t_14_, 3);
v___x_20_ = lean_box(v_inherited_18_);
v___x_21_ = lean_apply_4(v_k_15_, v_name_16_, v_opts_17_, v___x_20_, v_dir_19_);
return v___x_21_;
}
else
{
lean_object* v_name_22_; lean_object* v_opts_23_; uint8_t v_inherited_24_; lean_object* v_url_25_; lean_object* v_rev_26_; lean_object* v_inputRev_x3f_27_; lean_object* v_subDir_x3f_28_; lean_object* v___x_29_; lean_object* v___x_30_; 
v_name_22_ = lean_ctor_get(v_t_14_, 0);
lean_inc(v_name_22_);
v_opts_23_ = lean_ctor_get(v_t_14_, 1);
lean_inc(v_opts_23_);
v_inherited_24_ = lean_ctor_get_uint8(v_t_14_, sizeof(void*)*6);
v_url_25_ = lean_ctor_get(v_t_14_, 2);
lean_inc_ref(v_url_25_);
v_rev_26_ = lean_ctor_get(v_t_14_, 3);
lean_inc_ref(v_rev_26_);
v_inputRev_x3f_27_ = lean_ctor_get(v_t_14_, 4);
lean_inc(v_inputRev_x3f_27_);
v_subDir_x3f_28_ = lean_ctor_get(v_t_14_, 5);
lean_inc(v_subDir_x3f_28_);
lean_dec_ref_known(v_t_14_, 6);
v___x_29_ = lean_box(v_inherited_24_);
v___x_30_ = lean_apply_7(v_k_15_, v_name_22_, v_opts_23_, v___x_29_, v_url_25_, v_rev_26_, v_inputRev_x3f_27_, v_subDir_x3f_28_);
return v___x_30_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Manifest_0__Lake_PackageEntryV6_ctorElim(lean_object* v_motive_31_, lean_object* v_ctorIdx_32_, lean_object* v_t_33_, lean_object* v_h_34_, lean_object* v_k_35_){
_start:
{
lean_object* v___x_36_; 
v___x_36_ = l___private_Lake_Load_Manifest_0__Lake_PackageEntryV6_ctorElim___redArg(v_t_33_, v_k_35_);
return v___x_36_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Manifest_0__Lake_PackageEntryV6_ctorElim___boxed(lean_object* v_motive_37_, lean_object* v_ctorIdx_38_, lean_object* v_t_39_, lean_object* v_h_40_, lean_object* v_k_41_){
_start:
{
lean_object* v_res_42_; 
v_res_42_ = l___private_Lake_Load_Manifest_0__Lake_PackageEntryV6_ctorElim(v_motive_37_, v_ctorIdx_38_, v_t_39_, v_h_40_, v_k_41_);
lean_dec(v_ctorIdx_38_);
return v_res_42_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Manifest_0__Lake_PackageEntryV6_path_elim___redArg(lean_object* v_t_43_, lean_object* v_path_44_){
_start:
{
lean_object* v___x_45_; 
v___x_45_ = l___private_Lake_Load_Manifest_0__Lake_PackageEntryV6_ctorElim___redArg(v_t_43_, v_path_44_);
return v___x_45_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Manifest_0__Lake_PackageEntryV6_path_elim(lean_object* v_motive_46_, lean_object* v_t_47_, lean_object* v_h_48_, lean_object* v_path_49_){
_start:
{
lean_object* v___x_50_; 
v___x_50_ = l___private_Lake_Load_Manifest_0__Lake_PackageEntryV6_ctorElim___redArg(v_t_47_, v_path_49_);
return v___x_50_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Manifest_0__Lake_PackageEntryV6_git_elim___redArg(lean_object* v_t_51_, lean_object* v_git_52_){
_start:
{
lean_object* v___x_53_; 
v___x_53_ = l___private_Lake_Load_Manifest_0__Lake_PackageEntryV6_ctorElim___redArg(v_t_51_, v_git_52_);
return v___x_53_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Manifest_0__Lake_PackageEntryV6_git_elim(lean_object* v_motive_54_, lean_object* v_t_55_, lean_object* v_h_56_, lean_object* v_git_57_){
_start:
{
lean_object* v___x_58_; 
v___x_58_ = l___private_Lake_Load_Manifest_0__Lake_PackageEntryV6_ctorElim___redArg(v_t_55_, v_git_57_);
return v___x_58_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__1(lean_object* v_x_61_){
_start:
{
if (lean_obj_tag(v_x_61_) == 0)
{
lean_object* v___x_62_; 
v___x_62_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__1___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_62_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_62_);
lean_dec_ref(v___x_62_);
return _res;
}
else
{
lean_object* v___y_63_; uint8_t v___y_64_; 
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v_x_61_);
v___y_63_ = _res.v0;
v___y_64_ = _res.v1;
}
if (v___y_64_ == 0)
{
uint8_t v_tag_65_; 
v_tag_65_ = 0;
struct lean_results_1 _res = {v___y_63_, v_tag_65_};
return _res;
}
else
{
lean_object* v___x_66_; uint8_t v_tag_67_; 
v___x_66_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_66_, 0, v___y_63_);
v_tag_67_ = 1;
struct lean_results_1 _res = {v___x_66_, v_tag_67_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__1___boxed(lean_object* v_x_68_){
_start:
{
lean_object* v_res_69_; 
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__1(v_x_68_);
v_res_69_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_69_, 0, _res.v0);
}
lean_dec(v_x_68_);
return v_res_69_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__2(lean_object* v_x_70_){
_start:
{
if (lean_obj_tag(v_x_70_) == 0)
{
lean_object* v___x_71_; 
v___x_71_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__1___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_71_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_71_);
lean_dec_ref(v___x_71_);
return _res;
}
else
{
lean_object* v___y_72_; uint8_t v___y_73_; 
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v_x_70_);
v___y_72_ = _res.v0;
v___y_73_ = _res.v1;
}
if (v___y_73_ == 0)
{
uint8_t v_tag_74_; 
v_tag_74_ = 0;
struct lean_results_1 _res = {v___y_72_, v_tag_74_};
return _res;
}
else
{
lean_object* v___x_75_; uint8_t v_tag_76_; 
v___x_75_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_75_, 0, v___y_72_);
v_tag_76_ = 1;
struct lean_results_1 _res = {v___x_75_, v_tag_76_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__2___boxed(lean_object* v_x_77_){
_start:
{
lean_object* v_res_78_; 
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__2(v_x_77_);
v_res_78_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_78_, 0, _res.v0);
}
lean_dec(v_x_77_);
return v_res_78_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__0_spec__0(lean_object* v_init_82_, lean_object* v_x_83_){
_start:
{
if (!lean_is_scalar(v_x_83_))
{
lean_object* v_k_84_; lean_object* v_v_85_; lean_object* v_l_86_; lean_object* v_r_87_; lean_object* v___y_88_; uint8_t v___y_89_; 
v_k_84_ = lean_ctor_get(v_x_83_, 1);
lean_inc(v_k_84_);
v_v_85_ = lean_ctor_get(v_x_83_, 2);
lean_inc(v_v_85_);
v_l_86_ = lean_ctor_get(v_x_83_, 3);
lean_inc(v_l_86_);
v_r_87_ = lean_ctor_get(v_x_83_, 4);
lean_inc(v_r_87_);
lean_dec_ref_known(v_x_83_, 5);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__0_spec__0(v_init_82_, v_l_86_);
v___y_88_ = _res.v0;
v___y_89_ = _res.v1;
}
if (v___y_89_ == 0)
{
lean_dec(v_r_87_);
lean_dec(v_v_85_);
lean_dec(v_k_84_);
struct lean_results_1 _res = {v___y_88_, v___y_89_};
return _res;
}
else
{
lean_object* v___x_90_; uint8_t v___x_91_; 
v___x_90_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__0_spec__0___closed__0));
v___x_91_ = lean_string_dec_eq(v_k_84_, v___x_90_);
if (v___x_91_ == 0)
{
lean_object* v_n_92_; uint8_t v___x_93_; 
lean_inc(v_k_84_);
v_n_92_ = l_String_toName(v_k_84_);
v___x_93_ = l_Lean_Name_isAnonymous(v_n_92_);
if (v___x_93_ == 0)
{
lean_object* v___y_94_; uint8_t v___y_95_; 
lean_dec(v_k_84_);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v_v_85_);
v___y_94_ = _res.v0;
v___y_95_ = _res.v1;
}
lean_dec(v_v_85_);
if (v___y_95_ == 0)
{
uint8_t v_tag_96_; 
lean_dec(v_n_92_);
lean_dec(v___y_88_);
lean_dec(v_r_87_);
v_tag_96_ = 0;
struct lean_results_1 _res = {v___y_94_, v_tag_96_};
return _res;
}
else
{
lean_object* v___x_97_; 
v___x_97_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_n_92_, v___y_94_, v___y_88_);
v_init_82_ = v___x_97_;
v_x_83_ = v_r_87_;
goto _start;
}
}
else
{
lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; uint8_t v_tag_104_; 
lean_dec(v_n_92_);
lean_dec(v___y_88_);
lean_dec(v_r_87_);
lean_dec(v_v_85_);
v___x_100_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__0_spec__0___closed__1));
v___x_101_ = lean_string_append(v___x_100_, v_k_84_);
lean_dec(v_k_84_);
v___x_102_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__0_spec__0___closed__2));
v___x_103_ = lean_string_append(v___x_101_, v___x_102_);
v_tag_104_ = 0;
struct lean_results_1 _res = {v___x_103_, v_tag_104_};
return _res;
}
}
else
{
lean_object* v___y_105_; uint8_t v___y_106_; 
lean_dec(v_k_84_);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v_v_85_);
v___y_105_ = _res.v0;
v___y_106_ = _res.v1;
}
lean_dec(v_v_85_);
if (v___y_106_ == 0)
{
uint8_t v_tag_107_; 
lean_dec(v___y_88_);
lean_dec(v_r_87_);
v_tag_107_ = 0;
struct lean_results_1 _res = {v___y_105_, v_tag_107_};
return _res;
}
else
{
lean_object* v___x_108_; lean_object* v___x_109_; 
v___x_108_ = lean_box(0);
v___x_109_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v___x_108_, v___y_105_, v___y_88_);
v_init_82_ = v___x_109_;
v_x_83_ = v_r_87_;
goto _start;
}
}
}
}
else
{
uint8_t v_tag_112_; 
v_tag_112_ = 1;
struct lean_results_1 _res = {v_init_82_, v_tag_112_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__0_spec__0___boxed(lean_object* v_init_113_, lean_object* v_x_114_){
_start:
{
lean_object* v_res_115_; 
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__0_spec__0(v_init_113_, v_x_114_);
v_res_115_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_115_, 0, _res.v0);
}
return v_res_115_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_NameMap_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__0(lean_object* v_x_117_){
_start:
{
if (lean_obj_tag(v_x_117_) == 5)
{
lean_object* v_kvPairs_118_; lean_object* v___x_119_; 
v_kvPairs_118_ = lean_ctor_get(v_x_117_, 0);
lean_inc(v_kvPairs_118_);
lean_dec_ref_known(v_x_117_, 1);
v___x_119_ = lean_box(1);
return l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__0_spec__0(v___x_119_, v_kvPairs_118_);
}
else
{
lean_object* v___x_122_; lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; uint8_t v_tag_128_; 
v___x_122_ = ((lean_object*)(l_Lean_NameMap_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__0___closed__0));
v___x_123_ = lean_unsigned_to_nat(80u);
v___x_124_ = l_Lean_Json_pretty(v_x_117_, v___x_123_);
v___x_125_ = lean_string_append(v___x_122_, v___x_124_);
lean_dec_ref(v___x_124_);
v___x_126_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__0_spec__0___closed__2));
v___x_127_ = lean_string_append(v___x_125_, v___x_126_);
v_tag_128_ = 0;
struct lean_results_1 _res = {v___x_127_, v_tag_128_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__0___boxed(lean_object* v_x_129_){
_start:
{
lean_object* v_res_130_; 
{
struct lean_results_1 _res = l_Lean_NameMap_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__0(v_x_129_);
v_res_130_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_130_, 0, _res.v0);
}
return v_res_130_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson(lean_object* v_json_193_){
_start:
{
lean_object* v___x_194_; 
lean_inc(v_json_193_);
v___x_194_ = l_Lean_Json_getTag_x3f(v_json_193_);
if (!lean_is_scalar(v___x_194_))
{
lean_object* v_val_196_; lean_object* v___x_197_; lean_object* v___x_198_; uint8_t v___x_199_; 
v_val_196_ = lean_ctor_get(v___x_194_, 0);
lean_inc(v_val_196_);
lean_dec_ref_known(v___x_194_, 1);
v___x_197_ = lean_box(0);
v___x_198_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__2));
v___x_199_ = lean_string_dec_eq(v_val_196_, v___x_198_);
if (v___x_199_ == 0)
{
lean_object* v___x_200_; uint8_t v___x_201_; 
v___x_200_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__3));
v___x_201_ = lean_string_dec_eq(v_val_196_, v___x_200_);
lean_dec(v_val_196_);
if (v___x_201_ == 0)
{
lean_object* v___x_202_; 
lean_dec(v_json_193_);
v___x_202_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__5));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_202_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_202_);
lean_dec_ref(v___x_202_);
return _res;
}
else
{
lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v___y_205_; uint8_t v___y_206_; 
v___x_203_ = lean_unsigned_to_nat(7u);
v___x_204_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__21));
{
struct lean_results_1 _res = l_Lean_Json_parseCtorFields(v_json_193_, v___x_200_, v___x_203_, v___x_204_);
v___y_205_ = _res.v0;
v___y_206_ = _res.v1;
}
lean_dec(v_json_193_);
if (v___y_206_ == 0)
{
uint8_t v_tag_207_; 
v_tag_207_ = 0;
struct lean_results_1 _res = {v___y_205_, v_tag_207_};
return _res;
}
else
{
lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___y_210_; uint8_t v___y_211_; 
v___x_208_ = lean_unsigned_to_nat(0u);
v___x_209_ = lean_array_get_borrowed(v___x_197_, v___y_205_, v___x_208_);
lean_inc(v___x_209_);
{
struct lean_results_1 _res = l_Lean_Name_fromJson_x3f(v___x_209_);
v___y_210_ = _res.v0;
v___y_211_ = _res.v1;
}
if (v___y_211_ == 0)
{
uint8_t v_tag_212_; 
lean_dec(v___y_205_);
v_tag_212_ = 0;
struct lean_results_1 _res = {v___y_210_, v_tag_212_};
return _res;
}
else
{
lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v___y_215_; uint8_t v___y_216_; 
v___x_213_ = lean_unsigned_to_nat(1u);
v___x_214_ = lean_array_get_borrowed(v___x_197_, v___y_205_, v___x_213_);
lean_inc(v___x_214_);
{
struct lean_results_1 _res = l_Lean_NameMap_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__0(v___x_214_);
v___y_215_ = _res.v0;
v___y_216_ = _res.v1;
}
if (v___y_216_ == 0)
{
uint8_t v_tag_217_; 
lean_dec(v___y_210_);
lean_dec(v___y_205_);
v_tag_217_ = 0;
struct lean_results_1 _res = {v___y_215_, v_tag_217_};
return _res;
}
else
{
lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___y_220_; uint8_t v___y_221_; 
v___x_218_ = lean_unsigned_to_nat(2u);
v___x_219_ = lean_array_get_borrowed(v___x_197_, v___y_205_, v___x_218_);
{
struct lean_results_1 _res = l_Lean_Json_getBool_x3f(v___x_219_);
v___y_220_ = _res.v0;
v___y_221_ = _res.v1;
}
if (v___y_221_ == 0)
{
uint8_t v_tag_222_; 
lean_dec(v___y_215_);
lean_dec(v___y_210_);
lean_dec(v___y_205_);
v_tag_222_ = 0;
struct lean_results_1 _res = {v___y_220_, v_tag_222_};
return _res;
}
else
{
lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___y_225_; uint8_t v___y_226_; 
v___x_223_ = lean_unsigned_to_nat(3u);
v___x_224_ = lean_array_get_borrowed(v___x_197_, v___y_205_, v___x_223_);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v___x_224_);
v___y_225_ = _res.v0;
v___y_226_ = _res.v1;
}
if (v___y_226_ == 0)
{
uint8_t v_tag_227_; 
lean_dec(v___y_220_);
lean_dec(v___y_215_);
lean_dec(v___y_210_);
lean_dec(v___y_205_);
v_tag_227_ = 0;
struct lean_results_1 _res = {v___y_225_, v_tag_227_};
return _res;
}
else
{
lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___y_230_; uint8_t v___y_231_; 
v___x_228_ = lean_unsigned_to_nat(4u);
v___x_229_ = lean_array_get_borrowed(v___x_197_, v___y_205_, v___x_228_);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v___x_229_);
v___y_230_ = _res.v0;
v___y_231_ = _res.v1;
}
if (v___y_231_ == 0)
{
uint8_t v_tag_232_; 
lean_dec(v___y_225_);
lean_dec(v___y_220_);
lean_dec(v___y_215_);
lean_dec(v___y_210_);
lean_dec(v___y_205_);
v_tag_232_ = 0;
struct lean_results_1 _res = {v___y_230_, v_tag_232_};
return _res;
}
else
{
lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___y_235_; uint8_t v___y_236_; 
v___x_233_ = lean_unsigned_to_nat(5u);
v___x_234_ = lean_array_get_borrowed(v___x_197_, v___y_205_, v___x_233_);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__1(v___x_234_);
v___y_235_ = _res.v0;
v___y_236_ = _res.v1;
}
if (v___y_236_ == 0)
{
uint8_t v_tag_237_; 
lean_dec(v___y_230_);
lean_dec(v___y_225_);
lean_dec(v___y_220_);
lean_dec(v___y_215_);
lean_dec(v___y_210_);
lean_dec(v___y_205_);
v_tag_237_ = 0;
struct lean_results_1 _res = {v___y_235_, v_tag_237_};
return _res;
}
else
{
lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___y_240_; uint8_t v___y_241_; 
v___x_238_ = lean_unsigned_to_nat(6u);
v___x_239_ = lean_array_get(v___x_197_, v___y_205_, v___x_238_);
lean_dec(v___y_205_);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__2(v___x_239_);
v___y_240_ = _res.v0;
v___y_241_ = _res.v1;
}
lean_dec(v___x_239_);
if (v___y_241_ == 0)
{
uint8_t v_tag_242_; 
lean_dec(v___y_235_);
lean_dec(v___y_230_);
lean_dec(v___y_225_);
lean_dec(v___y_220_);
lean_dec(v___y_215_);
lean_dec(v___y_210_);
v_tag_242_ = 0;
struct lean_results_1 _res = {v___y_240_, v_tag_242_};
return _res;
}
else
{
lean_object* v___x_243_; uint8_t v___x_244_; uint8_t v_tag_245_; 
v___x_243_ = lean_alloc_ctor(1, 6, 1);
lean_ctor_set(v___x_243_, 0, v___y_210_);
lean_ctor_set(v___x_243_, 1, v___y_215_);
lean_ctor_set(v___x_243_, 2, v___y_225_);
lean_ctor_set(v___x_243_, 3, v___y_230_);
lean_ctor_set(v___x_243_, 4, v___y_235_);
lean_ctor_set(v___x_243_, 5, v___y_240_);
v___x_244_ = lean_unbox(v___y_220_);
lean_dec(v___y_220_);
lean_ctor_set_uint8(v___x_243_, sizeof(void*)*6, v___x_244_);
v_tag_245_ = 1;
struct lean_results_1 _res = {v___x_243_, v_tag_245_};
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
else
{
lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___y_248_; uint8_t v___y_249_; 
lean_dec(v_val_196_);
v___x_246_ = lean_unsigned_to_nat(4u);
v___x_247_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__25));
{
struct lean_results_1 _res = l_Lean_Json_parseCtorFields(v_json_193_, v___x_198_, v___x_246_, v___x_247_);
v___y_248_ = _res.v0;
v___y_249_ = _res.v1;
}
lean_dec(v_json_193_);
if (v___y_249_ == 0)
{
uint8_t v_tag_250_; 
v_tag_250_ = 0;
struct lean_results_1 _res = {v___y_248_, v_tag_250_};
return _res;
}
else
{
lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___y_253_; uint8_t v___y_254_; 
v___x_251_ = lean_unsigned_to_nat(0u);
v___x_252_ = lean_array_get_borrowed(v___x_197_, v___y_248_, v___x_251_);
lean_inc(v___x_252_);
{
struct lean_results_1 _res = l_Lean_Name_fromJson_x3f(v___x_252_);
v___y_253_ = _res.v0;
v___y_254_ = _res.v1;
}
if (v___y_254_ == 0)
{
uint8_t v_tag_255_; 
lean_dec(v___y_248_);
v_tag_255_ = 0;
struct lean_results_1 _res = {v___y_253_, v_tag_255_};
return _res;
}
else
{
lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___y_258_; uint8_t v___y_259_; 
v___x_256_ = lean_unsigned_to_nat(1u);
v___x_257_ = lean_array_get_borrowed(v___x_197_, v___y_248_, v___x_256_);
lean_inc(v___x_257_);
{
struct lean_results_1 _res = l_Lean_NameMap_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__0(v___x_257_);
v___y_258_ = _res.v0;
v___y_259_ = _res.v1;
}
if (v___y_259_ == 0)
{
uint8_t v_tag_260_; 
lean_dec(v___y_253_);
lean_dec(v___y_248_);
v_tag_260_ = 0;
struct lean_results_1 _res = {v___y_258_, v_tag_260_};
return _res;
}
else
{
lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___y_263_; uint8_t v___y_264_; 
v___x_261_ = lean_unsigned_to_nat(2u);
v___x_262_ = lean_array_get_borrowed(v___x_197_, v___y_248_, v___x_261_);
{
struct lean_results_1 _res = l_Lean_Json_getBool_x3f(v___x_262_);
v___y_263_ = _res.v0;
v___y_264_ = _res.v1;
}
if (v___y_264_ == 0)
{
uint8_t v_tag_265_; 
lean_dec(v___y_258_);
lean_dec(v___y_253_);
lean_dec(v___y_248_);
v_tag_265_ = 0;
struct lean_results_1 _res = {v___y_263_, v_tag_265_};
return _res;
}
else
{
lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___y_268_; uint8_t v___y_269_; 
v___x_266_ = lean_unsigned_to_nat(3u);
v___x_267_ = lean_array_get(v___x_197_, v___y_248_, v___x_266_);
lean_dec(v___y_248_);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v___x_267_);
v___y_268_ = _res.v0;
v___y_269_ = _res.v1;
}
lean_dec(v___x_267_);
if (v___y_269_ == 0)
{
uint8_t v_tag_270_; 
lean_dec(v___y_263_);
lean_dec(v___y_258_);
lean_dec(v___y_253_);
v_tag_270_ = 0;
struct lean_results_1 _res = {v___y_268_, v_tag_270_};
return _res;
}
else
{
lean_object* v___x_271_; uint8_t v___x_272_; uint8_t v_tag_273_; 
v___x_271_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_271_, 0, v___y_253_);
lean_ctor_set(v___x_271_, 1, v___y_258_);
lean_ctor_set(v___x_271_, 2, v___y_268_);
v___x_272_ = lean_unbox(v___y_263_);
lean_dec(v___y_263_);
lean_ctor_set_uint8(v___x_271_, sizeof(void*)*3, v___x_272_);
v_tag_273_ = 1;
struct lean_results_1 _res = {v___x_271_, v_tag_273_};
return _res;
}
}
}
}
}
}
}
else
{
lean_object* v___x_195_; 
lean_dec(v_json_193_);
v___x_195_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_195_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_195_);
lean_dec_ref(v___x_195_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___boxed(lean_object* v_json_274_){
_start:
{
lean_object* v_res_275_; 
{
struct lean_results_1 _res = l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson(v_json_274_);
v_res_275_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_275_, 0, _res.v0);
}
return v_res_275_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__1(lean_object* v_x_278_){
_start:
{
if (!lean_is_scalar(v_x_278_))
{
lean_object* v_val_280_; lean_object* v___x_282_; uint8_t v_isShared_283_; uint8_t v_isSharedCheck_287_; 
v_val_280_ = lean_ctor_get(v_x_278_, 0);
v_isSharedCheck_287_ = !lean_is_exclusive(v_x_278_);
if (v_isSharedCheck_287_ == 0)
{
v___x_282_ = v_x_278_;
v_isShared_283_ = v_isSharedCheck_287_;
goto v_resetjp_281_;
}
else
{
lean_inc(v_val_280_);
lean_dec(v_x_278_);
v___x_282_ = lean_box(0);
v_isShared_283_ = v_isSharedCheck_287_;
goto v_resetjp_281_;
}
v_resetjp_281_:
{
lean_object* v___x_285_; 
if (v_isShared_283_ == 0)
{
lean_ctor_set_tag(v___x_282_, 3);
v___x_285_ = v___x_282_;
goto v_reusejp_284_;
}
else
{
lean_object* v_reuseFailAlloc_286_; 
v_reuseFailAlloc_286_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_286_, 0, v_val_280_);
v___x_285_ = v_reuseFailAlloc_286_;
goto v_reusejp_284_;
}
v_reusejp_284_:
{
return v___x_285_;
}
}
}
else
{
lean_object* v___x_279_; 
v___x_279_ = lean_box(0);
return v___x_279_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__2(lean_object* v_x_288_){
_start:
{
if (!lean_is_scalar(v_x_288_))
{
lean_object* v_val_290_; lean_object* v___x_292_; uint8_t v_isShared_293_; uint8_t v_isSharedCheck_298_; 
v_val_290_ = lean_ctor_get(v_x_288_, 0);
v_isSharedCheck_298_ = !lean_is_exclusive(v_x_288_);
if (v_isSharedCheck_298_ == 0)
{
v___x_292_ = v_x_288_;
v_isShared_293_ = v_isSharedCheck_298_;
goto v_resetjp_291_;
}
else
{
lean_inc(v_val_290_);
lean_dec(v_x_288_);
v___x_292_ = lean_box(0);
v_isShared_293_ = v_isSharedCheck_298_;
goto v_resetjp_291_;
}
v_resetjp_291_:
{
lean_object* v___x_294_; lean_object* v___x_296_; 
v___x_294_ = l_Lake_mkRelPathString(v_val_290_);
if (v_isShared_293_ == 0)
{
lean_ctor_set_tag(v___x_292_, 3);
lean_ctor_set(v___x_292_, 0, v___x_294_);
v___x_296_ = v___x_292_;
goto v_reusejp_295_;
}
else
{
lean_object* v_reuseFailAlloc_297_; 
v_reuseFailAlloc_297_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_297_, 0, v___x_294_);
v___x_296_ = v_reuseFailAlloc_297_;
goto v_reusejp_295_;
}
v_reusejp_295_:
{
return v___x_296_;
}
}
}
else
{
lean_object* v___x_289_; 
v___x_289_ = lean_box(0);
return v___x_289_;
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0_spec__3___redArg(lean_object* v_msg_299_){
_start:
{
lean_object* v___x_300_; lean_object* v___x_301_; 
v___x_300_ = lean_box(1);
v___x_301_ = lean_panic_fn_borrowed(v___x_300_, v_msg_299_);
return v___x_301_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___x_308_; lean_object* v___x_309_; lean_object* v___x_310_; 
v___x_305_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__2));
v___x_306_ = lean_unsigned_to_nat(35u);
v___x_307_ = lean_unsigned_to_nat(182u);
v___x_308_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__1));
v___x_309_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__0));
v___x_310_ = l_mkPanicMessageWithDecl(v___x_309_, v___x_308_, v___x_307_, v___x_306_, v___x_305_);
return v___x_310_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__4(void){
_start:
{
lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; 
v___x_311_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__2));
v___x_312_ = lean_unsigned_to_nat(21u);
v___x_313_ = lean_unsigned_to_nat(183u);
v___x_314_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__1));
v___x_315_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__0));
v___x_316_ = l_mkPanicMessageWithDecl(v___x_315_, v___x_314_, v___x_313_, v___x_312_, v___x_311_);
return v___x_316_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__7(void){
_start:
{
lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_322_; lean_object* v___x_323_; lean_object* v___x_324_; 
v___x_319_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__6));
v___x_320_ = lean_unsigned_to_nat(35u);
v___x_321_ = lean_unsigned_to_nat(276u);
v___x_322_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__5));
v___x_323_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__0));
v___x_324_ = l_mkPanicMessageWithDecl(v___x_323_, v___x_322_, v___x_321_, v___x_320_, v___x_319_);
return v___x_324_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__8(void){
_start:
{
lean_object* v___x_325_; lean_object* v___x_326_; lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; 
v___x_325_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__6));
v___x_326_ = lean_unsigned_to_nat(21u);
v___x_327_ = lean_unsigned_to_nat(277u);
v___x_328_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__5));
v___x_329_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__0));
v___x_330_ = l_mkPanicMessageWithDecl(v___x_329_, v___x_328_, v___x_327_, v___x_326_, v___x_325_);
return v___x_330_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg(lean_object* v_k_331_, lean_object* v_v_332_, lean_object* v_t_333_){
_start:
{
if (!lean_is_scalar(v_t_333_))
{
lean_object* v_size_334_; lean_object* v_k_335_; lean_object* v_v_336_; lean_object* v_l_337_; lean_object* v_r_338_; lean_object* v___x_340_; uint8_t v_isShared_341_; uint8_t v_isSharedCheck_676_; 
v_size_334_ = lean_ctor_get(v_t_333_, 0);
v_k_335_ = lean_ctor_get(v_t_333_, 1);
v_v_336_ = lean_ctor_get(v_t_333_, 2);
v_l_337_ = lean_ctor_get(v_t_333_, 3);
v_r_338_ = lean_ctor_get(v_t_333_, 4);
v_isSharedCheck_676_ = !lean_is_exclusive(v_t_333_);
if (v_isSharedCheck_676_ == 0)
{
v___x_340_ = v_t_333_;
v_isShared_341_ = v_isSharedCheck_676_;
goto v_resetjp_339_;
}
else
{
lean_inc(v_r_338_);
lean_inc(v_l_337_);
lean_inc(v_v_336_);
lean_inc(v_k_335_);
lean_inc(v_size_334_);
lean_dec(v_t_333_);
v___x_340_ = lean_box(0);
v_isShared_341_ = v_isSharedCheck_676_;
goto v_resetjp_339_;
}
v_resetjp_339_:
{
uint8_t v___x_342_; 
v___x_342_ = lean_string_compare(v_k_331_, v_k_335_);
switch(v___x_342_)
{
case 0:
{
lean_object* v___x_343_; 
lean_dec(v_size_334_);
v___x_343_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg(v_k_331_, v_v_332_, v_l_337_);
if (!lean_is_scalar(v_r_338_))
{
if (!lean_is_scalar(v___x_343_))
{
lean_object* v_size_344_; lean_object* v_size_345_; lean_object* v_k_346_; lean_object* v_v_347_; lean_object* v_l_348_; lean_object* v_r_349_; lean_object* v___x_350_; lean_object* v___x_351_; uint8_t v___x_352_; 
v_size_344_ = lean_ctor_get(v_r_338_, 0);
v_size_345_ = lean_ctor_get(v___x_343_, 0);
v_k_346_ = lean_ctor_get(v___x_343_, 1);
v_v_347_ = lean_ctor_get(v___x_343_, 2);
v_l_348_ = lean_ctor_get(v___x_343_, 3);
v_r_349_ = lean_ctor_get(v___x_343_, 4);
lean_inc(v_r_349_);
v___x_350_ = lean_unsigned_to_nat(3u);
v___x_351_ = lean_nat_mul(v___x_350_, v_size_344_);
v___x_352_ = lean_nat_dec_lt(v___x_351_, v_size_345_);
lean_dec(v___x_351_);
if (v___x_352_ == 0)
{
lean_object* v___x_353_; lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_357_; 
lean_dec(v_r_349_);
v___x_353_ = lean_unsigned_to_nat(1u);
v___x_354_ = lean_nat_add(v___x_353_, v_size_345_);
v___x_355_ = lean_nat_add(v___x_354_, v_size_344_);
lean_dec(v___x_354_);
if (v_isShared_341_ == 0)
{
lean_ctor_set(v___x_340_, 3, v___x_343_);
lean_ctor_set(v___x_340_, 0, v___x_355_);
v___x_357_ = v___x_340_;
goto v_reusejp_356_;
}
else
{
lean_object* v_reuseFailAlloc_358_; 
v_reuseFailAlloc_358_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_358_, 0, v___x_355_);
lean_ctor_set(v_reuseFailAlloc_358_, 1, v_k_335_);
lean_ctor_set(v_reuseFailAlloc_358_, 2, v_v_336_);
lean_ctor_set(v_reuseFailAlloc_358_, 3, v___x_343_);
lean_ctor_set(v_reuseFailAlloc_358_, 4, v_r_338_);
v___x_357_ = v_reuseFailAlloc_358_;
goto v_reusejp_356_;
}
v_reusejp_356_:
{
return v___x_357_;
}
}
else
{
lean_object* v___x_360_; uint8_t v_isShared_361_; uint8_t v_isSharedCheck_421_; 
lean_inc(v_l_348_);
lean_inc(v_v_347_);
lean_inc(v_k_346_);
lean_inc(v_size_345_);
v_isSharedCheck_421_ = !lean_is_exclusive(v___x_343_);
if (v_isSharedCheck_421_ == 0)
{
lean_object* v_unused_422_; lean_object* v_unused_423_; lean_object* v_unused_424_; lean_object* v_unused_425_; lean_object* v_unused_426_; 
v_unused_422_ = lean_ctor_get(v___x_343_, 4);
lean_dec(v_unused_422_);
v_unused_423_ = lean_ctor_get(v___x_343_, 3);
lean_dec(v_unused_423_);
v_unused_424_ = lean_ctor_get(v___x_343_, 2);
lean_dec(v_unused_424_);
v_unused_425_ = lean_ctor_get(v___x_343_, 1);
lean_dec(v_unused_425_);
v_unused_426_ = lean_ctor_get(v___x_343_, 0);
lean_dec(v_unused_426_);
v___x_360_ = v___x_343_;
v_isShared_361_ = v_isSharedCheck_421_;
goto v_resetjp_359_;
}
else
{
lean_dec(v___x_343_);
v___x_360_ = lean_box(0);
v_isShared_361_ = v_isSharedCheck_421_;
goto v_resetjp_359_;
}
v_resetjp_359_:
{
if (!lean_is_scalar(v_l_348_))
{
if (!lean_is_scalar(v_r_349_))
{
lean_object* v_size_362_; lean_object* v_size_363_; lean_object* v_k_364_; lean_object* v_v_365_; lean_object* v_l_366_; lean_object* v_r_367_; lean_object* v___x_368_; lean_object* v___x_369_; uint8_t v___x_370_; 
v_size_362_ = lean_ctor_get(v_l_348_, 0);
v_size_363_ = lean_ctor_get(v_r_349_, 0);
v_k_364_ = lean_ctor_get(v_r_349_, 1);
v_v_365_ = lean_ctor_get(v_r_349_, 2);
v_l_366_ = lean_ctor_get(v_r_349_, 3);
v_r_367_ = lean_ctor_get(v_r_349_, 4);
v___x_368_ = lean_unsigned_to_nat(2u);
v___x_369_ = lean_nat_mul(v___x_368_, v_size_362_);
v___x_370_ = lean_nat_dec_lt(v_size_363_, v___x_369_);
lean_dec(v___x_369_);
if (v___x_370_ == 0)
{
lean_object* v___x_372_; uint8_t v_isShared_373_; uint8_t v_isSharedCheck_400_; 
lean_inc(v_r_367_);
lean_inc(v_l_366_);
lean_inc(v_v_365_);
lean_inc(v_k_364_);
v_isSharedCheck_400_ = !lean_is_exclusive(v_r_349_);
if (v_isSharedCheck_400_ == 0)
{
lean_object* v_unused_401_; lean_object* v_unused_402_; lean_object* v_unused_403_; lean_object* v_unused_404_; lean_object* v_unused_405_; 
v_unused_401_ = lean_ctor_get(v_r_349_, 4);
lean_dec(v_unused_401_);
v_unused_402_ = lean_ctor_get(v_r_349_, 3);
lean_dec(v_unused_402_);
v_unused_403_ = lean_ctor_get(v_r_349_, 2);
lean_dec(v_unused_403_);
v_unused_404_ = lean_ctor_get(v_r_349_, 1);
lean_dec(v_unused_404_);
v_unused_405_ = lean_ctor_get(v_r_349_, 0);
lean_dec(v_unused_405_);
v___x_372_ = v_r_349_;
v_isShared_373_ = v_isSharedCheck_400_;
goto v_resetjp_371_;
}
else
{
lean_dec(v_r_349_);
v___x_372_ = lean_box(0);
v_isShared_373_ = v_isSharedCheck_400_;
goto v_resetjp_371_;
}
v_resetjp_371_:
{
lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___y_378_; lean_object* v___y_379_; lean_object* v___y_380_; lean_object* v___x_388_; lean_object* v___y_390_; 
v___x_374_ = lean_unsigned_to_nat(1u);
v___x_375_ = lean_nat_add(v___x_374_, v_size_345_);
lean_dec(v_size_345_);
v___x_376_ = lean_nat_add(v___x_375_, v_size_344_);
lean_dec(v___x_375_);
v___x_388_ = lean_nat_add(v___x_374_, v_size_362_);
if (!lean_is_scalar(v_l_366_))
{
lean_object* v_size_398_; 
v_size_398_ = lean_ctor_get(v_l_366_, 0);
lean_inc(v_size_398_);
v___y_390_ = v_size_398_;
goto v___jp_389_;
}
else
{
lean_object* v___x_399_; 
v___x_399_ = lean_unsigned_to_nat(0u);
v___y_390_ = v___x_399_;
goto v___jp_389_;
}
v___jp_377_:
{
lean_object* v___x_381_; lean_object* v___x_383_; 
v___x_381_ = lean_nat_add(v___y_378_, v___y_380_);
lean_dec(v___y_380_);
lean_dec(v___y_378_);
if (v_isShared_373_ == 0)
{
lean_ctor_set(v___x_372_, 4, v_r_338_);
lean_ctor_set(v___x_372_, 3, v_r_367_);
lean_ctor_set(v___x_372_, 2, v_v_336_);
lean_ctor_set(v___x_372_, 1, v_k_335_);
lean_ctor_set(v___x_372_, 0, v___x_381_);
v___x_383_ = v___x_372_;
goto v_reusejp_382_;
}
else
{
lean_object* v_reuseFailAlloc_387_; 
v_reuseFailAlloc_387_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_387_, 0, v___x_381_);
lean_ctor_set(v_reuseFailAlloc_387_, 1, v_k_335_);
lean_ctor_set(v_reuseFailAlloc_387_, 2, v_v_336_);
lean_ctor_set(v_reuseFailAlloc_387_, 3, v_r_367_);
lean_ctor_set(v_reuseFailAlloc_387_, 4, v_r_338_);
v___x_383_ = v_reuseFailAlloc_387_;
goto v_reusejp_382_;
}
v_reusejp_382_:
{
lean_object* v___x_385_; 
if (v_isShared_361_ == 0)
{
lean_ctor_set(v___x_360_, 4, v___x_383_);
lean_ctor_set(v___x_360_, 3, v___y_379_);
lean_ctor_set(v___x_360_, 2, v_v_365_);
lean_ctor_set(v___x_360_, 1, v_k_364_);
lean_ctor_set(v___x_360_, 0, v___x_376_);
v___x_385_ = v___x_360_;
goto v_reusejp_384_;
}
else
{
lean_object* v_reuseFailAlloc_386_; 
v_reuseFailAlloc_386_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_386_, 0, v___x_376_);
lean_ctor_set(v_reuseFailAlloc_386_, 1, v_k_364_);
lean_ctor_set(v_reuseFailAlloc_386_, 2, v_v_365_);
lean_ctor_set(v_reuseFailAlloc_386_, 3, v___y_379_);
lean_ctor_set(v_reuseFailAlloc_386_, 4, v___x_383_);
v___x_385_ = v_reuseFailAlloc_386_;
goto v_reusejp_384_;
}
v_reusejp_384_:
{
return v___x_385_;
}
}
}
v___jp_389_:
{
lean_object* v___x_391_; lean_object* v___x_393_; 
v___x_391_ = lean_nat_add(v___x_388_, v___y_390_);
lean_dec(v___y_390_);
lean_dec(v___x_388_);
if (v_isShared_341_ == 0)
{
lean_ctor_set(v___x_340_, 4, v_l_366_);
lean_ctor_set(v___x_340_, 3, v_l_348_);
lean_ctor_set(v___x_340_, 2, v_v_347_);
lean_ctor_set(v___x_340_, 1, v_k_346_);
lean_ctor_set(v___x_340_, 0, v___x_391_);
v___x_393_ = v___x_340_;
goto v_reusejp_392_;
}
else
{
lean_object* v_reuseFailAlloc_397_; 
v_reuseFailAlloc_397_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_397_, 0, v___x_391_);
lean_ctor_set(v_reuseFailAlloc_397_, 1, v_k_346_);
lean_ctor_set(v_reuseFailAlloc_397_, 2, v_v_347_);
lean_ctor_set(v_reuseFailAlloc_397_, 3, v_l_348_);
lean_ctor_set(v_reuseFailAlloc_397_, 4, v_l_366_);
v___x_393_ = v_reuseFailAlloc_397_;
goto v_reusejp_392_;
}
v_reusejp_392_:
{
lean_object* v___x_394_; 
v___x_394_ = lean_nat_add(v___x_374_, v_size_344_);
if (!lean_is_scalar(v_r_367_))
{
lean_object* v_size_395_; 
v_size_395_ = lean_ctor_get(v_r_367_, 0);
lean_inc(v_size_395_);
v___y_378_ = v___x_394_;
v___y_379_ = v___x_393_;
v___y_380_ = v_size_395_;
goto v___jp_377_;
}
else
{
lean_object* v___x_396_; 
v___x_396_ = lean_unsigned_to_nat(0u);
v___y_378_ = v___x_394_;
v___y_379_ = v___x_393_;
v___y_380_ = v___x_396_;
goto v___jp_377_;
}
}
}
}
}
else
{
lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_412_; 
v___x_406_ = lean_unsigned_to_nat(1u);
v___x_407_ = lean_nat_add(v___x_406_, v_size_345_);
lean_dec(v_size_345_);
v___x_408_ = lean_nat_add(v___x_407_, v_size_344_);
lean_dec(v___x_407_);
v___x_409_ = lean_nat_add(v___x_406_, v_size_344_);
v___x_410_ = lean_nat_add(v___x_409_, v_size_363_);
lean_dec(v___x_409_);
if (v_isShared_361_ == 0)
{
lean_ctor_set(v___x_360_, 4, v_r_338_);
lean_ctor_set(v___x_360_, 3, v_r_349_);
lean_ctor_set(v___x_360_, 2, v_v_336_);
lean_ctor_set(v___x_360_, 1, v_k_335_);
lean_ctor_set(v___x_360_, 0, v___x_410_);
v___x_412_ = v___x_360_;
goto v_reusejp_411_;
}
else
{
lean_object* v_reuseFailAlloc_416_; 
v_reuseFailAlloc_416_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_416_, 0, v___x_410_);
lean_ctor_set(v_reuseFailAlloc_416_, 1, v_k_335_);
lean_ctor_set(v_reuseFailAlloc_416_, 2, v_v_336_);
lean_ctor_set(v_reuseFailAlloc_416_, 3, v_r_349_);
lean_ctor_set(v_reuseFailAlloc_416_, 4, v_r_338_);
v___x_412_ = v_reuseFailAlloc_416_;
goto v_reusejp_411_;
}
v_reusejp_411_:
{
lean_object* v___x_414_; 
if (v_isShared_341_ == 0)
{
lean_ctor_set(v___x_340_, 4, v___x_412_);
lean_ctor_set(v___x_340_, 3, v_l_348_);
lean_ctor_set(v___x_340_, 2, v_v_347_);
lean_ctor_set(v___x_340_, 1, v_k_346_);
lean_ctor_set(v___x_340_, 0, v___x_408_);
v___x_414_ = v___x_340_;
goto v_reusejp_413_;
}
else
{
lean_object* v_reuseFailAlloc_415_; 
v_reuseFailAlloc_415_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_415_, 0, v___x_408_);
lean_ctor_set(v_reuseFailAlloc_415_, 1, v_k_346_);
lean_ctor_set(v_reuseFailAlloc_415_, 2, v_v_347_);
lean_ctor_set(v_reuseFailAlloc_415_, 3, v_l_348_);
lean_ctor_set(v_reuseFailAlloc_415_, 4, v___x_412_);
v___x_414_ = v_reuseFailAlloc_415_;
goto v_reusejp_413_;
}
v_reusejp_413_:
{
return v___x_414_;
}
}
}
}
else
{
lean_object* v___x_417_; lean_object* v___x_418_; 
lean_dec_ref_known(v_l_348_, 5);
lean_del_object(v___x_360_);
lean_dec(v_v_347_);
lean_dec(v_k_346_);
lean_dec(v_size_345_);
lean_dec_ref_known(v_r_338_, 5);
lean_del_object(v___x_340_);
lean_dec(v_v_336_);
lean_dec(v_k_335_);
v___x_417_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__3);
v___x_418_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0_spec__3___redArg(v___x_417_);
return v___x_418_;
}
}
else
{
lean_object* v___x_419_; lean_object* v___x_420_; 
lean_del_object(v___x_360_);
lean_dec(v_r_349_);
lean_dec(v_v_347_);
lean_dec(v_k_346_);
lean_dec(v_size_345_);
lean_dec_ref_known(v_r_338_, 5);
lean_del_object(v___x_340_);
lean_dec(v_v_336_);
lean_dec(v_k_335_);
v___x_419_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__4, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__4_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__4);
v___x_420_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0_spec__3___redArg(v___x_419_);
return v___x_420_;
}
}
}
}
else
{
lean_object* v_size_427_; lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_431_; 
v_size_427_ = lean_ctor_get(v_r_338_, 0);
v___x_428_ = lean_unsigned_to_nat(1u);
v___x_429_ = lean_nat_add(v___x_428_, v_size_427_);
if (v_isShared_341_ == 0)
{
lean_ctor_set(v___x_340_, 3, v___x_343_);
lean_ctor_set(v___x_340_, 0, v___x_429_);
v___x_431_ = v___x_340_;
goto v_reusejp_430_;
}
else
{
lean_object* v_reuseFailAlloc_432_; 
v_reuseFailAlloc_432_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_432_, 0, v___x_429_);
lean_ctor_set(v_reuseFailAlloc_432_, 1, v_k_335_);
lean_ctor_set(v_reuseFailAlloc_432_, 2, v_v_336_);
lean_ctor_set(v_reuseFailAlloc_432_, 3, v___x_343_);
lean_ctor_set(v_reuseFailAlloc_432_, 4, v_r_338_);
v___x_431_ = v_reuseFailAlloc_432_;
goto v_reusejp_430_;
}
v_reusejp_430_:
{
return v___x_431_;
}
}
}
else
{
if (!lean_is_scalar(v___x_343_))
{
lean_object* v_l_433_; 
v_l_433_ = lean_ctor_get(v___x_343_, 3);
if (!lean_is_scalar(v_l_433_))
{
lean_object* v_r_434_; 
lean_inc_ref(v_l_433_);
v_r_434_ = lean_ctor_get(v___x_343_, 4);
lean_inc(v_r_434_);
if (!lean_is_scalar(v_r_434_))
{
lean_object* v_size_435_; lean_object* v_k_436_; lean_object* v_v_437_; lean_object* v___x_439_; uint8_t v_isShared_440_; uint8_t v_isSharedCheck_451_; 
v_size_435_ = lean_ctor_get(v___x_343_, 0);
v_k_436_ = lean_ctor_get(v___x_343_, 1);
v_v_437_ = lean_ctor_get(v___x_343_, 2);
v_isSharedCheck_451_ = !lean_is_exclusive(v___x_343_);
if (v_isSharedCheck_451_ == 0)
{
lean_object* v_unused_452_; lean_object* v_unused_453_; 
v_unused_452_ = lean_ctor_get(v___x_343_, 4);
lean_dec(v_unused_452_);
v_unused_453_ = lean_ctor_get(v___x_343_, 3);
lean_dec(v_unused_453_);
v___x_439_ = v___x_343_;
v_isShared_440_ = v_isSharedCheck_451_;
goto v_resetjp_438_;
}
else
{
lean_inc(v_v_437_);
lean_inc(v_k_436_);
lean_inc(v_size_435_);
lean_dec(v___x_343_);
v___x_439_ = lean_box(0);
v_isShared_440_ = v_isSharedCheck_451_;
goto v_resetjp_438_;
}
v_resetjp_438_:
{
lean_object* v_size_441_; lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_446_; 
v_size_441_ = lean_ctor_get(v_r_434_, 0);
v___x_442_ = lean_unsigned_to_nat(1u);
v___x_443_ = lean_nat_add(v___x_442_, v_size_435_);
lean_dec(v_size_435_);
v___x_444_ = lean_nat_add(v___x_442_, v_size_441_);
if (v_isShared_440_ == 0)
{
lean_ctor_set(v___x_439_, 4, v_r_338_);
lean_ctor_set(v___x_439_, 3, v_r_434_);
lean_ctor_set(v___x_439_, 2, v_v_336_);
lean_ctor_set(v___x_439_, 1, v_k_335_);
lean_ctor_set(v___x_439_, 0, v___x_444_);
v___x_446_ = v___x_439_;
goto v_reusejp_445_;
}
else
{
lean_object* v_reuseFailAlloc_450_; 
v_reuseFailAlloc_450_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_450_, 0, v___x_444_);
lean_ctor_set(v_reuseFailAlloc_450_, 1, v_k_335_);
lean_ctor_set(v_reuseFailAlloc_450_, 2, v_v_336_);
lean_ctor_set(v_reuseFailAlloc_450_, 3, v_r_434_);
lean_ctor_set(v_reuseFailAlloc_450_, 4, v_r_338_);
v___x_446_ = v_reuseFailAlloc_450_;
goto v_reusejp_445_;
}
v_reusejp_445_:
{
lean_object* v___x_448_; 
if (v_isShared_341_ == 0)
{
lean_ctor_set(v___x_340_, 4, v___x_446_);
lean_ctor_set(v___x_340_, 3, v_l_433_);
lean_ctor_set(v___x_340_, 2, v_v_437_);
lean_ctor_set(v___x_340_, 1, v_k_436_);
lean_ctor_set(v___x_340_, 0, v___x_443_);
v___x_448_ = v___x_340_;
goto v_reusejp_447_;
}
else
{
lean_object* v_reuseFailAlloc_449_; 
v_reuseFailAlloc_449_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_449_, 0, v___x_443_);
lean_ctor_set(v_reuseFailAlloc_449_, 1, v_k_436_);
lean_ctor_set(v_reuseFailAlloc_449_, 2, v_v_437_);
lean_ctor_set(v_reuseFailAlloc_449_, 3, v_l_433_);
lean_ctor_set(v_reuseFailAlloc_449_, 4, v___x_446_);
v___x_448_ = v_reuseFailAlloc_449_;
goto v_reusejp_447_;
}
v_reusejp_447_:
{
return v___x_448_;
}
}
}
}
else
{
lean_object* v_k_454_; lean_object* v_v_455_; lean_object* v___x_457_; uint8_t v_isShared_458_; uint8_t v_isSharedCheck_467_; 
v_k_454_ = lean_ctor_get(v___x_343_, 1);
v_v_455_ = lean_ctor_get(v___x_343_, 2);
v_isSharedCheck_467_ = !lean_is_exclusive(v___x_343_);
if (v_isSharedCheck_467_ == 0)
{
lean_object* v_unused_468_; lean_object* v_unused_469_; lean_object* v_unused_470_; 
v_unused_468_ = lean_ctor_get(v___x_343_, 4);
lean_dec(v_unused_468_);
v_unused_469_ = lean_ctor_get(v___x_343_, 3);
lean_dec(v_unused_469_);
v_unused_470_ = lean_ctor_get(v___x_343_, 0);
lean_dec(v_unused_470_);
v___x_457_ = v___x_343_;
v_isShared_458_ = v_isSharedCheck_467_;
goto v_resetjp_456_;
}
else
{
lean_inc(v_v_455_);
lean_inc(v_k_454_);
lean_dec(v___x_343_);
v___x_457_ = lean_box(0);
v_isShared_458_ = v_isSharedCheck_467_;
goto v_resetjp_456_;
}
v_resetjp_456_:
{
lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_462_; 
v___x_459_ = lean_unsigned_to_nat(3u);
v___x_460_ = lean_unsigned_to_nat(1u);
if (v_isShared_458_ == 0)
{
lean_ctor_set(v___x_457_, 3, v_r_434_);
lean_ctor_set(v___x_457_, 2, v_v_336_);
lean_ctor_set(v___x_457_, 1, v_k_335_);
lean_ctor_set(v___x_457_, 0, v___x_460_);
v___x_462_ = v___x_457_;
goto v_reusejp_461_;
}
else
{
lean_object* v_reuseFailAlloc_466_; 
v_reuseFailAlloc_466_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_466_, 0, v___x_460_);
lean_ctor_set(v_reuseFailAlloc_466_, 1, v_k_335_);
lean_ctor_set(v_reuseFailAlloc_466_, 2, v_v_336_);
lean_ctor_set(v_reuseFailAlloc_466_, 3, v_r_434_);
lean_ctor_set(v_reuseFailAlloc_466_, 4, v_r_434_);
v___x_462_ = v_reuseFailAlloc_466_;
goto v_reusejp_461_;
}
v_reusejp_461_:
{
lean_object* v___x_464_; 
if (v_isShared_341_ == 0)
{
lean_ctor_set(v___x_340_, 4, v___x_462_);
lean_ctor_set(v___x_340_, 3, v_l_433_);
lean_ctor_set(v___x_340_, 2, v_v_455_);
lean_ctor_set(v___x_340_, 1, v_k_454_);
lean_ctor_set(v___x_340_, 0, v___x_459_);
v___x_464_ = v___x_340_;
goto v_reusejp_463_;
}
else
{
lean_object* v_reuseFailAlloc_465_; 
v_reuseFailAlloc_465_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_465_, 0, v___x_459_);
lean_ctor_set(v_reuseFailAlloc_465_, 1, v_k_454_);
lean_ctor_set(v_reuseFailAlloc_465_, 2, v_v_455_);
lean_ctor_set(v_reuseFailAlloc_465_, 3, v_l_433_);
lean_ctor_set(v_reuseFailAlloc_465_, 4, v___x_462_);
v___x_464_ = v_reuseFailAlloc_465_;
goto v_reusejp_463_;
}
v_reusejp_463_:
{
return v___x_464_;
}
}
}
}
}
else
{
lean_object* v_r_471_; 
v_r_471_ = lean_ctor_get(v___x_343_, 4);
lean_inc(v_r_471_);
if (!lean_is_scalar(v_r_471_))
{
lean_object* v_k_472_; lean_object* v_v_473_; lean_object* v___x_475_; uint8_t v_isShared_476_; uint8_t v_isSharedCheck_497_; 
lean_inc(v_l_433_);
v_k_472_ = lean_ctor_get(v___x_343_, 1);
v_v_473_ = lean_ctor_get(v___x_343_, 2);
v_isSharedCheck_497_ = !lean_is_exclusive(v___x_343_);
if (v_isSharedCheck_497_ == 0)
{
lean_object* v_unused_498_; lean_object* v_unused_499_; lean_object* v_unused_500_; 
v_unused_498_ = lean_ctor_get(v___x_343_, 4);
lean_dec(v_unused_498_);
v_unused_499_ = lean_ctor_get(v___x_343_, 3);
lean_dec(v_unused_499_);
v_unused_500_ = lean_ctor_get(v___x_343_, 0);
lean_dec(v_unused_500_);
v___x_475_ = v___x_343_;
v_isShared_476_ = v_isSharedCheck_497_;
goto v_resetjp_474_;
}
else
{
lean_inc(v_v_473_);
lean_inc(v_k_472_);
lean_dec(v___x_343_);
v___x_475_ = lean_box(0);
v_isShared_476_ = v_isSharedCheck_497_;
goto v_resetjp_474_;
}
v_resetjp_474_:
{
lean_object* v_k_477_; lean_object* v_v_478_; lean_object* v___x_480_; uint8_t v_isShared_481_; uint8_t v_isSharedCheck_493_; 
v_k_477_ = lean_ctor_get(v_r_471_, 1);
v_v_478_ = lean_ctor_get(v_r_471_, 2);
v_isSharedCheck_493_ = !lean_is_exclusive(v_r_471_);
if (v_isSharedCheck_493_ == 0)
{
lean_object* v_unused_494_; lean_object* v_unused_495_; lean_object* v_unused_496_; 
v_unused_494_ = lean_ctor_get(v_r_471_, 4);
lean_dec(v_unused_494_);
v_unused_495_ = lean_ctor_get(v_r_471_, 3);
lean_dec(v_unused_495_);
v_unused_496_ = lean_ctor_get(v_r_471_, 0);
lean_dec(v_unused_496_);
v___x_480_ = v_r_471_;
v_isShared_481_ = v_isSharedCheck_493_;
goto v_resetjp_479_;
}
else
{
lean_inc(v_v_478_);
lean_inc(v_k_477_);
lean_dec(v_r_471_);
v___x_480_ = lean_box(0);
v_isShared_481_ = v_isSharedCheck_493_;
goto v_resetjp_479_;
}
v_resetjp_479_:
{
lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_485_; 
v___x_482_ = lean_unsigned_to_nat(3u);
v___x_483_ = lean_unsigned_to_nat(1u);
if (v_isShared_481_ == 0)
{
lean_ctor_set(v___x_480_, 4, v_l_433_);
lean_ctor_set(v___x_480_, 3, v_l_433_);
lean_ctor_set(v___x_480_, 2, v_v_473_);
lean_ctor_set(v___x_480_, 1, v_k_472_);
lean_ctor_set(v___x_480_, 0, v___x_483_);
v___x_485_ = v___x_480_;
goto v_reusejp_484_;
}
else
{
lean_object* v_reuseFailAlloc_492_; 
v_reuseFailAlloc_492_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_492_, 0, v___x_483_);
lean_ctor_set(v_reuseFailAlloc_492_, 1, v_k_472_);
lean_ctor_set(v_reuseFailAlloc_492_, 2, v_v_473_);
lean_ctor_set(v_reuseFailAlloc_492_, 3, v_l_433_);
lean_ctor_set(v_reuseFailAlloc_492_, 4, v_l_433_);
v___x_485_ = v_reuseFailAlloc_492_;
goto v_reusejp_484_;
}
v_reusejp_484_:
{
lean_object* v___x_487_; 
if (v_isShared_476_ == 0)
{
lean_ctor_set(v___x_475_, 4, v_l_433_);
lean_ctor_set(v___x_475_, 2, v_v_336_);
lean_ctor_set(v___x_475_, 1, v_k_335_);
lean_ctor_set(v___x_475_, 0, v___x_483_);
v___x_487_ = v___x_475_;
goto v_reusejp_486_;
}
else
{
lean_object* v_reuseFailAlloc_491_; 
v_reuseFailAlloc_491_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_491_, 0, v___x_483_);
lean_ctor_set(v_reuseFailAlloc_491_, 1, v_k_335_);
lean_ctor_set(v_reuseFailAlloc_491_, 2, v_v_336_);
lean_ctor_set(v_reuseFailAlloc_491_, 3, v_l_433_);
lean_ctor_set(v_reuseFailAlloc_491_, 4, v_l_433_);
v___x_487_ = v_reuseFailAlloc_491_;
goto v_reusejp_486_;
}
v_reusejp_486_:
{
lean_object* v___x_489_; 
if (v_isShared_341_ == 0)
{
lean_ctor_set(v___x_340_, 4, v___x_487_);
lean_ctor_set(v___x_340_, 3, v___x_485_);
lean_ctor_set(v___x_340_, 2, v_v_478_);
lean_ctor_set(v___x_340_, 1, v_k_477_);
lean_ctor_set(v___x_340_, 0, v___x_482_);
v___x_489_ = v___x_340_;
goto v_reusejp_488_;
}
else
{
lean_object* v_reuseFailAlloc_490_; 
v_reuseFailAlloc_490_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_490_, 0, v___x_482_);
lean_ctor_set(v_reuseFailAlloc_490_, 1, v_k_477_);
lean_ctor_set(v_reuseFailAlloc_490_, 2, v_v_478_);
lean_ctor_set(v_reuseFailAlloc_490_, 3, v___x_485_);
lean_ctor_set(v_reuseFailAlloc_490_, 4, v___x_487_);
v___x_489_ = v_reuseFailAlloc_490_;
goto v_reusejp_488_;
}
v_reusejp_488_:
{
return v___x_489_;
}
}
}
}
}
}
else
{
lean_object* v___x_501_; lean_object* v___x_503_; 
v___x_501_ = lean_unsigned_to_nat(2u);
if (v_isShared_341_ == 0)
{
lean_ctor_set(v___x_340_, 4, v_r_471_);
lean_ctor_set(v___x_340_, 3, v___x_343_);
lean_ctor_set(v___x_340_, 0, v___x_501_);
v___x_503_ = v___x_340_;
goto v_reusejp_502_;
}
else
{
lean_object* v_reuseFailAlloc_504_; 
v_reuseFailAlloc_504_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_504_, 0, v___x_501_);
lean_ctor_set(v_reuseFailAlloc_504_, 1, v_k_335_);
lean_ctor_set(v_reuseFailAlloc_504_, 2, v_v_336_);
lean_ctor_set(v_reuseFailAlloc_504_, 3, v___x_343_);
lean_ctor_set(v_reuseFailAlloc_504_, 4, v_r_471_);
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
else
{
lean_object* v___x_505_; lean_object* v___x_507_; 
v___x_505_ = lean_unsigned_to_nat(1u);
if (v_isShared_341_ == 0)
{
lean_ctor_set(v___x_340_, 4, v___x_343_);
lean_ctor_set(v___x_340_, 3, v___x_343_);
lean_ctor_set(v___x_340_, 0, v___x_505_);
v___x_507_ = v___x_340_;
goto v_reusejp_506_;
}
else
{
lean_object* v_reuseFailAlloc_508_; 
v_reuseFailAlloc_508_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_508_, 0, v___x_505_);
lean_ctor_set(v_reuseFailAlloc_508_, 1, v_k_335_);
lean_ctor_set(v_reuseFailAlloc_508_, 2, v_v_336_);
lean_ctor_set(v_reuseFailAlloc_508_, 3, v___x_343_);
lean_ctor_set(v_reuseFailAlloc_508_, 4, v___x_343_);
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
case 1:
{
lean_object* v___x_510_; 
lean_dec(v_v_336_);
lean_dec(v_k_335_);
if (v_isShared_341_ == 0)
{
lean_ctor_set(v___x_340_, 2, v_v_332_);
lean_ctor_set(v___x_340_, 1, v_k_331_);
v___x_510_ = v___x_340_;
goto v_reusejp_509_;
}
else
{
lean_object* v_reuseFailAlloc_511_; 
v_reuseFailAlloc_511_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_511_, 0, v_size_334_);
lean_ctor_set(v_reuseFailAlloc_511_, 1, v_k_331_);
lean_ctor_set(v_reuseFailAlloc_511_, 2, v_v_332_);
lean_ctor_set(v_reuseFailAlloc_511_, 3, v_l_337_);
lean_ctor_set(v_reuseFailAlloc_511_, 4, v_r_338_);
v___x_510_ = v_reuseFailAlloc_511_;
goto v_reusejp_509_;
}
v_reusejp_509_:
{
return v___x_510_;
}
}
case 2:
{
lean_object* v___x_512_; 
lean_dec(v_size_334_);
v___x_512_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg(v_k_331_, v_v_332_, v_r_338_);
if (!lean_is_scalar(v_l_337_))
{
if (!lean_is_scalar(v___x_512_))
{
lean_object* v_size_513_; lean_object* v_size_514_; lean_object* v_k_515_; lean_object* v_v_516_; lean_object* v_l_517_; lean_object* v_r_518_; lean_object* v___x_519_; lean_object* v___x_520_; uint8_t v___x_521_; 
v_size_513_ = lean_ctor_get(v_l_337_, 0);
v_size_514_ = lean_ctor_get(v___x_512_, 0);
v_k_515_ = lean_ctor_get(v___x_512_, 1);
v_v_516_ = lean_ctor_get(v___x_512_, 2);
v_l_517_ = lean_ctor_get(v___x_512_, 3);
lean_inc(v_l_517_);
v_r_518_ = lean_ctor_get(v___x_512_, 4);
v___x_519_ = lean_unsigned_to_nat(3u);
v___x_520_ = lean_nat_mul(v___x_519_, v_size_513_);
v___x_521_ = lean_nat_dec_lt(v___x_520_, v_size_514_);
lean_dec(v___x_520_);
if (v___x_521_ == 0)
{
lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_526_; 
lean_dec(v_l_517_);
v___x_522_ = lean_unsigned_to_nat(1u);
v___x_523_ = lean_nat_add(v___x_522_, v_size_513_);
v___x_524_ = lean_nat_add(v___x_523_, v_size_514_);
lean_dec(v___x_523_);
if (v_isShared_341_ == 0)
{
lean_ctor_set(v___x_340_, 4, v___x_512_);
lean_ctor_set(v___x_340_, 0, v___x_524_);
v___x_526_ = v___x_340_;
goto v_reusejp_525_;
}
else
{
lean_object* v_reuseFailAlloc_527_; 
v_reuseFailAlloc_527_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_527_, 0, v___x_524_);
lean_ctor_set(v_reuseFailAlloc_527_, 1, v_k_335_);
lean_ctor_set(v_reuseFailAlloc_527_, 2, v_v_336_);
lean_ctor_set(v_reuseFailAlloc_527_, 3, v_l_337_);
lean_ctor_set(v_reuseFailAlloc_527_, 4, v___x_512_);
v___x_526_ = v_reuseFailAlloc_527_;
goto v_reusejp_525_;
}
v_reusejp_525_:
{
return v___x_526_;
}
}
else
{
lean_object* v___x_529_; uint8_t v_isShared_530_; uint8_t v_isSharedCheck_588_; 
lean_inc(v_r_518_);
lean_inc(v_v_516_);
lean_inc(v_k_515_);
lean_inc(v_size_514_);
v_isSharedCheck_588_ = !lean_is_exclusive(v___x_512_);
if (v_isSharedCheck_588_ == 0)
{
lean_object* v_unused_589_; lean_object* v_unused_590_; lean_object* v_unused_591_; lean_object* v_unused_592_; lean_object* v_unused_593_; 
v_unused_589_ = lean_ctor_get(v___x_512_, 4);
lean_dec(v_unused_589_);
v_unused_590_ = lean_ctor_get(v___x_512_, 3);
lean_dec(v_unused_590_);
v_unused_591_ = lean_ctor_get(v___x_512_, 2);
lean_dec(v_unused_591_);
v_unused_592_ = lean_ctor_get(v___x_512_, 1);
lean_dec(v_unused_592_);
v_unused_593_ = lean_ctor_get(v___x_512_, 0);
lean_dec(v_unused_593_);
v___x_529_ = v___x_512_;
v_isShared_530_ = v_isSharedCheck_588_;
goto v_resetjp_528_;
}
else
{
lean_dec(v___x_512_);
v___x_529_ = lean_box(0);
v_isShared_530_ = v_isSharedCheck_588_;
goto v_resetjp_528_;
}
v_resetjp_528_:
{
if (!lean_is_scalar(v_l_517_))
{
if (!lean_is_scalar(v_r_518_))
{
lean_object* v_size_531_; lean_object* v_k_532_; lean_object* v_v_533_; lean_object* v_l_534_; lean_object* v_r_535_; lean_object* v_size_536_; lean_object* v___x_537_; lean_object* v___x_538_; uint8_t v___x_539_; 
v_size_531_ = lean_ctor_get(v_l_517_, 0);
v_k_532_ = lean_ctor_get(v_l_517_, 1);
v_v_533_ = lean_ctor_get(v_l_517_, 2);
v_l_534_ = lean_ctor_get(v_l_517_, 3);
v_r_535_ = lean_ctor_get(v_l_517_, 4);
v_size_536_ = lean_ctor_get(v_r_518_, 0);
v___x_537_ = lean_unsigned_to_nat(2u);
v___x_538_ = lean_nat_mul(v___x_537_, v_size_536_);
v___x_539_ = lean_nat_dec_lt(v_size_531_, v___x_538_);
lean_dec(v___x_538_);
if (v___x_539_ == 0)
{
lean_object* v___x_541_; uint8_t v_isShared_542_; uint8_t v_isSharedCheck_568_; 
lean_inc(v_r_535_);
lean_inc(v_l_534_);
lean_inc(v_v_533_);
lean_inc(v_k_532_);
v_isSharedCheck_568_ = !lean_is_exclusive(v_l_517_);
if (v_isSharedCheck_568_ == 0)
{
lean_object* v_unused_569_; lean_object* v_unused_570_; lean_object* v_unused_571_; lean_object* v_unused_572_; lean_object* v_unused_573_; 
v_unused_569_ = lean_ctor_get(v_l_517_, 4);
lean_dec(v_unused_569_);
v_unused_570_ = lean_ctor_get(v_l_517_, 3);
lean_dec(v_unused_570_);
v_unused_571_ = lean_ctor_get(v_l_517_, 2);
lean_dec(v_unused_571_);
v_unused_572_ = lean_ctor_get(v_l_517_, 1);
lean_dec(v_unused_572_);
v_unused_573_ = lean_ctor_get(v_l_517_, 0);
lean_dec(v_unused_573_);
v___x_541_ = v_l_517_;
v_isShared_542_ = v_isSharedCheck_568_;
goto v_resetjp_540_;
}
else
{
lean_dec(v_l_517_);
v___x_541_ = lean_box(0);
v_isShared_542_ = v_isSharedCheck_568_;
goto v_resetjp_540_;
}
v_resetjp_540_:
{
lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; lean_object* v___y_547_; lean_object* v___y_548_; lean_object* v___y_549_; lean_object* v___y_558_; 
v___x_543_ = lean_unsigned_to_nat(1u);
v___x_544_ = lean_nat_add(v___x_543_, v_size_513_);
v___x_545_ = lean_nat_add(v___x_544_, v_size_514_);
lean_dec(v_size_514_);
if (!lean_is_scalar(v_l_534_))
{
lean_object* v_size_566_; 
v_size_566_ = lean_ctor_get(v_l_534_, 0);
lean_inc(v_size_566_);
v___y_558_ = v_size_566_;
goto v___jp_557_;
}
else
{
lean_object* v___x_567_; 
v___x_567_ = lean_unsigned_to_nat(0u);
v___y_558_ = v___x_567_;
goto v___jp_557_;
}
v___jp_546_:
{
lean_object* v___x_550_; lean_object* v___x_552_; 
v___x_550_ = lean_nat_add(v___y_547_, v___y_549_);
lean_dec(v___y_549_);
lean_dec(v___y_547_);
if (v_isShared_542_ == 0)
{
lean_ctor_set(v___x_541_, 4, v_r_518_);
lean_ctor_set(v___x_541_, 3, v_r_535_);
lean_ctor_set(v___x_541_, 2, v_v_516_);
lean_ctor_set(v___x_541_, 1, v_k_515_);
lean_ctor_set(v___x_541_, 0, v___x_550_);
v___x_552_ = v___x_541_;
goto v_reusejp_551_;
}
else
{
lean_object* v_reuseFailAlloc_556_; 
v_reuseFailAlloc_556_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_556_, 0, v___x_550_);
lean_ctor_set(v_reuseFailAlloc_556_, 1, v_k_515_);
lean_ctor_set(v_reuseFailAlloc_556_, 2, v_v_516_);
lean_ctor_set(v_reuseFailAlloc_556_, 3, v_r_535_);
lean_ctor_set(v_reuseFailAlloc_556_, 4, v_r_518_);
v___x_552_ = v_reuseFailAlloc_556_;
goto v_reusejp_551_;
}
v_reusejp_551_:
{
lean_object* v___x_554_; 
if (v_isShared_530_ == 0)
{
lean_ctor_set(v___x_529_, 4, v___x_552_);
lean_ctor_set(v___x_529_, 3, v___y_548_);
lean_ctor_set(v___x_529_, 2, v_v_533_);
lean_ctor_set(v___x_529_, 1, v_k_532_);
lean_ctor_set(v___x_529_, 0, v___x_545_);
v___x_554_ = v___x_529_;
goto v_reusejp_553_;
}
else
{
lean_object* v_reuseFailAlloc_555_; 
v_reuseFailAlloc_555_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_555_, 0, v___x_545_);
lean_ctor_set(v_reuseFailAlloc_555_, 1, v_k_532_);
lean_ctor_set(v_reuseFailAlloc_555_, 2, v_v_533_);
lean_ctor_set(v_reuseFailAlloc_555_, 3, v___y_548_);
lean_ctor_set(v_reuseFailAlloc_555_, 4, v___x_552_);
v___x_554_ = v_reuseFailAlloc_555_;
goto v_reusejp_553_;
}
v_reusejp_553_:
{
return v___x_554_;
}
}
}
v___jp_557_:
{
lean_object* v___x_559_; lean_object* v___x_561_; 
v___x_559_ = lean_nat_add(v___x_544_, v___y_558_);
lean_dec(v___y_558_);
lean_dec(v___x_544_);
if (v_isShared_341_ == 0)
{
lean_ctor_set(v___x_340_, 4, v_l_534_);
lean_ctor_set(v___x_340_, 0, v___x_559_);
v___x_561_ = v___x_340_;
goto v_reusejp_560_;
}
else
{
lean_object* v_reuseFailAlloc_565_; 
v_reuseFailAlloc_565_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_565_, 0, v___x_559_);
lean_ctor_set(v_reuseFailAlloc_565_, 1, v_k_335_);
lean_ctor_set(v_reuseFailAlloc_565_, 2, v_v_336_);
lean_ctor_set(v_reuseFailAlloc_565_, 3, v_l_337_);
lean_ctor_set(v_reuseFailAlloc_565_, 4, v_l_534_);
v___x_561_ = v_reuseFailAlloc_565_;
goto v_reusejp_560_;
}
v_reusejp_560_:
{
lean_object* v___x_562_; 
v___x_562_ = lean_nat_add(v___x_543_, v_size_536_);
if (!lean_is_scalar(v_r_535_))
{
lean_object* v_size_563_; 
v_size_563_ = lean_ctor_get(v_r_535_, 0);
lean_inc(v_size_563_);
v___y_547_ = v___x_562_;
v___y_548_ = v___x_561_;
v___y_549_ = v_size_563_;
goto v___jp_546_;
}
else
{
lean_object* v___x_564_; 
v___x_564_ = lean_unsigned_to_nat(0u);
v___y_547_ = v___x_562_;
v___y_548_ = v___x_561_;
v___y_549_ = v___x_564_;
goto v___jp_546_;
}
}
}
}
}
else
{
lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_577_; lean_object* v___x_579_; 
v___x_574_ = lean_unsigned_to_nat(1u);
v___x_575_ = lean_nat_add(v___x_574_, v_size_513_);
v___x_576_ = lean_nat_add(v___x_575_, v_size_514_);
lean_dec(v_size_514_);
v___x_577_ = lean_nat_add(v___x_575_, v_size_531_);
lean_dec(v___x_575_);
if (v_isShared_530_ == 0)
{
lean_ctor_set(v___x_529_, 4, v_l_517_);
lean_ctor_set(v___x_529_, 3, v_l_337_);
lean_ctor_set(v___x_529_, 2, v_v_336_);
lean_ctor_set(v___x_529_, 1, v_k_335_);
lean_ctor_set(v___x_529_, 0, v___x_577_);
v___x_579_ = v___x_529_;
goto v_reusejp_578_;
}
else
{
lean_object* v_reuseFailAlloc_583_; 
v_reuseFailAlloc_583_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_583_, 0, v___x_577_);
lean_ctor_set(v_reuseFailAlloc_583_, 1, v_k_335_);
lean_ctor_set(v_reuseFailAlloc_583_, 2, v_v_336_);
lean_ctor_set(v_reuseFailAlloc_583_, 3, v_l_337_);
lean_ctor_set(v_reuseFailAlloc_583_, 4, v_l_517_);
v___x_579_ = v_reuseFailAlloc_583_;
goto v_reusejp_578_;
}
v_reusejp_578_:
{
lean_object* v___x_581_; 
if (v_isShared_341_ == 0)
{
lean_ctor_set(v___x_340_, 4, v_r_518_);
lean_ctor_set(v___x_340_, 3, v___x_579_);
lean_ctor_set(v___x_340_, 2, v_v_516_);
lean_ctor_set(v___x_340_, 1, v_k_515_);
lean_ctor_set(v___x_340_, 0, v___x_576_);
v___x_581_ = v___x_340_;
goto v_reusejp_580_;
}
else
{
lean_object* v_reuseFailAlloc_582_; 
v_reuseFailAlloc_582_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_582_, 0, v___x_576_);
lean_ctor_set(v_reuseFailAlloc_582_, 1, v_k_515_);
lean_ctor_set(v_reuseFailAlloc_582_, 2, v_v_516_);
lean_ctor_set(v_reuseFailAlloc_582_, 3, v___x_579_);
lean_ctor_set(v_reuseFailAlloc_582_, 4, v_r_518_);
v___x_581_ = v_reuseFailAlloc_582_;
goto v_reusejp_580_;
}
v_reusejp_580_:
{
return v___x_581_;
}
}
}
}
else
{
lean_object* v___x_584_; lean_object* v___x_585_; 
lean_dec_ref_known(v_l_517_, 5);
lean_del_object(v___x_529_);
lean_dec(v_v_516_);
lean_dec(v_k_515_);
lean_dec(v_size_514_);
lean_dec_ref_known(v_l_337_, 5);
lean_del_object(v___x_340_);
lean_dec(v_v_336_);
lean_dec(v_k_335_);
v___x_584_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__7, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__7_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__7);
v___x_585_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0_spec__3___redArg(v___x_584_);
return v___x_585_;
}
}
else
{
lean_object* v___x_586_; lean_object* v___x_587_; 
lean_del_object(v___x_529_);
lean_dec(v_r_518_);
lean_dec(v_v_516_);
lean_dec(v_k_515_);
lean_dec(v_size_514_);
lean_dec_ref_known(v_l_337_, 5);
lean_del_object(v___x_340_);
lean_dec(v_v_336_);
lean_dec(v_k_335_);
v___x_586_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__8, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__8_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg___closed__8);
v___x_587_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0_spec__3___redArg(v___x_586_);
return v___x_587_;
}
}
}
}
else
{
lean_object* v_size_594_; lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___x_598_; 
v_size_594_ = lean_ctor_get(v_l_337_, 0);
v___x_595_ = lean_unsigned_to_nat(1u);
v___x_596_ = lean_nat_add(v___x_595_, v_size_594_);
if (v_isShared_341_ == 0)
{
lean_ctor_set(v___x_340_, 4, v___x_512_);
lean_ctor_set(v___x_340_, 0, v___x_596_);
v___x_598_ = v___x_340_;
goto v_reusejp_597_;
}
else
{
lean_object* v_reuseFailAlloc_599_; 
v_reuseFailAlloc_599_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_599_, 0, v___x_596_);
lean_ctor_set(v_reuseFailAlloc_599_, 1, v_k_335_);
lean_ctor_set(v_reuseFailAlloc_599_, 2, v_v_336_);
lean_ctor_set(v_reuseFailAlloc_599_, 3, v_l_337_);
lean_ctor_set(v_reuseFailAlloc_599_, 4, v___x_512_);
v___x_598_ = v_reuseFailAlloc_599_;
goto v_reusejp_597_;
}
v_reusejp_597_:
{
return v___x_598_;
}
}
}
else
{
if (!lean_is_scalar(v___x_512_))
{
lean_object* v_l_600_; 
v_l_600_ = lean_ctor_get(v___x_512_, 3);
lean_inc(v_l_600_);
if (!lean_is_scalar(v_l_600_))
{
lean_object* v_r_601_; 
v_r_601_ = lean_ctor_get(v___x_512_, 4);
lean_inc(v_r_601_);
if (!lean_is_scalar(v_r_601_))
{
lean_object* v_size_602_; lean_object* v_k_603_; lean_object* v_v_604_; lean_object* v___x_606_; uint8_t v_isShared_607_; uint8_t v_isSharedCheck_618_; 
v_size_602_ = lean_ctor_get(v___x_512_, 0);
v_k_603_ = lean_ctor_get(v___x_512_, 1);
v_v_604_ = lean_ctor_get(v___x_512_, 2);
v_isSharedCheck_618_ = !lean_is_exclusive(v___x_512_);
if (v_isSharedCheck_618_ == 0)
{
lean_object* v_unused_619_; lean_object* v_unused_620_; 
v_unused_619_ = lean_ctor_get(v___x_512_, 4);
lean_dec(v_unused_619_);
v_unused_620_ = lean_ctor_get(v___x_512_, 3);
lean_dec(v_unused_620_);
v___x_606_ = v___x_512_;
v_isShared_607_ = v_isSharedCheck_618_;
goto v_resetjp_605_;
}
else
{
lean_inc(v_v_604_);
lean_inc(v_k_603_);
lean_inc(v_size_602_);
lean_dec(v___x_512_);
v___x_606_ = lean_box(0);
v_isShared_607_ = v_isSharedCheck_618_;
goto v_resetjp_605_;
}
v_resetjp_605_:
{
lean_object* v_size_608_; lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; lean_object* v___x_613_; 
v_size_608_ = lean_ctor_get(v_l_600_, 0);
v___x_609_ = lean_unsigned_to_nat(1u);
v___x_610_ = lean_nat_add(v___x_609_, v_size_602_);
lean_dec(v_size_602_);
v___x_611_ = lean_nat_add(v___x_609_, v_size_608_);
if (v_isShared_607_ == 0)
{
lean_ctor_set(v___x_606_, 4, v_l_600_);
lean_ctor_set(v___x_606_, 3, v_l_337_);
lean_ctor_set(v___x_606_, 2, v_v_336_);
lean_ctor_set(v___x_606_, 1, v_k_335_);
lean_ctor_set(v___x_606_, 0, v___x_611_);
v___x_613_ = v___x_606_;
goto v_reusejp_612_;
}
else
{
lean_object* v_reuseFailAlloc_617_; 
v_reuseFailAlloc_617_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_617_, 0, v___x_611_);
lean_ctor_set(v_reuseFailAlloc_617_, 1, v_k_335_);
lean_ctor_set(v_reuseFailAlloc_617_, 2, v_v_336_);
lean_ctor_set(v_reuseFailAlloc_617_, 3, v_l_337_);
lean_ctor_set(v_reuseFailAlloc_617_, 4, v_l_600_);
v___x_613_ = v_reuseFailAlloc_617_;
goto v_reusejp_612_;
}
v_reusejp_612_:
{
lean_object* v___x_615_; 
if (v_isShared_341_ == 0)
{
lean_ctor_set(v___x_340_, 4, v_r_601_);
lean_ctor_set(v___x_340_, 3, v___x_613_);
lean_ctor_set(v___x_340_, 2, v_v_604_);
lean_ctor_set(v___x_340_, 1, v_k_603_);
lean_ctor_set(v___x_340_, 0, v___x_610_);
v___x_615_ = v___x_340_;
goto v_reusejp_614_;
}
else
{
lean_object* v_reuseFailAlloc_616_; 
v_reuseFailAlloc_616_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_616_, 0, v___x_610_);
lean_ctor_set(v_reuseFailAlloc_616_, 1, v_k_603_);
lean_ctor_set(v_reuseFailAlloc_616_, 2, v_v_604_);
lean_ctor_set(v_reuseFailAlloc_616_, 3, v___x_613_);
lean_ctor_set(v_reuseFailAlloc_616_, 4, v_r_601_);
v___x_615_ = v_reuseFailAlloc_616_;
goto v_reusejp_614_;
}
v_reusejp_614_:
{
return v___x_615_;
}
}
}
}
else
{
lean_object* v_k_621_; lean_object* v_v_622_; lean_object* v___x_624_; uint8_t v_isShared_625_; uint8_t v_isSharedCheck_646_; 
v_k_621_ = lean_ctor_get(v___x_512_, 1);
v_v_622_ = lean_ctor_get(v___x_512_, 2);
v_isSharedCheck_646_ = !lean_is_exclusive(v___x_512_);
if (v_isSharedCheck_646_ == 0)
{
lean_object* v_unused_647_; lean_object* v_unused_648_; lean_object* v_unused_649_; 
v_unused_647_ = lean_ctor_get(v___x_512_, 4);
lean_dec(v_unused_647_);
v_unused_648_ = lean_ctor_get(v___x_512_, 3);
lean_dec(v_unused_648_);
v_unused_649_ = lean_ctor_get(v___x_512_, 0);
lean_dec(v_unused_649_);
v___x_624_ = v___x_512_;
v_isShared_625_ = v_isSharedCheck_646_;
goto v_resetjp_623_;
}
else
{
lean_inc(v_v_622_);
lean_inc(v_k_621_);
lean_dec(v___x_512_);
v___x_624_ = lean_box(0);
v_isShared_625_ = v_isSharedCheck_646_;
goto v_resetjp_623_;
}
v_resetjp_623_:
{
lean_object* v_k_626_; lean_object* v_v_627_; lean_object* v___x_629_; uint8_t v_isShared_630_; uint8_t v_isSharedCheck_642_; 
v_k_626_ = lean_ctor_get(v_l_600_, 1);
v_v_627_ = lean_ctor_get(v_l_600_, 2);
v_isSharedCheck_642_ = !lean_is_exclusive(v_l_600_);
if (v_isSharedCheck_642_ == 0)
{
lean_object* v_unused_643_; lean_object* v_unused_644_; lean_object* v_unused_645_; 
v_unused_643_ = lean_ctor_get(v_l_600_, 4);
lean_dec(v_unused_643_);
v_unused_644_ = lean_ctor_get(v_l_600_, 3);
lean_dec(v_unused_644_);
v_unused_645_ = lean_ctor_get(v_l_600_, 0);
lean_dec(v_unused_645_);
v___x_629_ = v_l_600_;
v_isShared_630_ = v_isSharedCheck_642_;
goto v_resetjp_628_;
}
else
{
lean_inc(v_v_627_);
lean_inc(v_k_626_);
lean_dec(v_l_600_);
v___x_629_ = lean_box(0);
v_isShared_630_ = v_isSharedCheck_642_;
goto v_resetjp_628_;
}
v_resetjp_628_:
{
lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_634_; 
v___x_631_ = lean_unsigned_to_nat(3u);
v___x_632_ = lean_unsigned_to_nat(1u);
if (v_isShared_630_ == 0)
{
lean_ctor_set(v___x_629_, 4, v_r_601_);
lean_ctor_set(v___x_629_, 3, v_r_601_);
lean_ctor_set(v___x_629_, 2, v_v_336_);
lean_ctor_set(v___x_629_, 1, v_k_335_);
lean_ctor_set(v___x_629_, 0, v___x_632_);
v___x_634_ = v___x_629_;
goto v_reusejp_633_;
}
else
{
lean_object* v_reuseFailAlloc_641_; 
v_reuseFailAlloc_641_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_641_, 0, v___x_632_);
lean_ctor_set(v_reuseFailAlloc_641_, 1, v_k_335_);
lean_ctor_set(v_reuseFailAlloc_641_, 2, v_v_336_);
lean_ctor_set(v_reuseFailAlloc_641_, 3, v_r_601_);
lean_ctor_set(v_reuseFailAlloc_641_, 4, v_r_601_);
v___x_634_ = v_reuseFailAlloc_641_;
goto v_reusejp_633_;
}
v_reusejp_633_:
{
lean_object* v___x_636_; 
if (v_isShared_625_ == 0)
{
lean_ctor_set(v___x_624_, 3, v_r_601_);
lean_ctor_set(v___x_624_, 0, v___x_632_);
v___x_636_ = v___x_624_;
goto v_reusejp_635_;
}
else
{
lean_object* v_reuseFailAlloc_640_; 
v_reuseFailAlloc_640_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_640_, 0, v___x_632_);
lean_ctor_set(v_reuseFailAlloc_640_, 1, v_k_621_);
lean_ctor_set(v_reuseFailAlloc_640_, 2, v_v_622_);
lean_ctor_set(v_reuseFailAlloc_640_, 3, v_r_601_);
lean_ctor_set(v_reuseFailAlloc_640_, 4, v_r_601_);
v___x_636_ = v_reuseFailAlloc_640_;
goto v_reusejp_635_;
}
v_reusejp_635_:
{
lean_object* v___x_638_; 
if (v_isShared_341_ == 0)
{
lean_ctor_set(v___x_340_, 4, v___x_636_);
lean_ctor_set(v___x_340_, 3, v___x_634_);
lean_ctor_set(v___x_340_, 2, v_v_627_);
lean_ctor_set(v___x_340_, 1, v_k_626_);
lean_ctor_set(v___x_340_, 0, v___x_631_);
v___x_638_ = v___x_340_;
goto v_reusejp_637_;
}
else
{
lean_object* v_reuseFailAlloc_639_; 
v_reuseFailAlloc_639_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_639_, 0, v___x_631_);
lean_ctor_set(v_reuseFailAlloc_639_, 1, v_k_626_);
lean_ctor_set(v_reuseFailAlloc_639_, 2, v_v_627_);
lean_ctor_set(v_reuseFailAlloc_639_, 3, v___x_634_);
lean_ctor_set(v_reuseFailAlloc_639_, 4, v___x_636_);
v___x_638_ = v_reuseFailAlloc_639_;
goto v_reusejp_637_;
}
v_reusejp_637_:
{
return v___x_638_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_650_; 
v_r_650_ = lean_ctor_get(v___x_512_, 4);
lean_inc(v_r_650_);
if (!lean_is_scalar(v_r_650_))
{
lean_object* v_k_651_; lean_object* v_v_652_; lean_object* v___x_654_; uint8_t v_isShared_655_; uint8_t v_isSharedCheck_664_; 
v_k_651_ = lean_ctor_get(v___x_512_, 1);
v_v_652_ = lean_ctor_get(v___x_512_, 2);
v_isSharedCheck_664_ = !lean_is_exclusive(v___x_512_);
if (v_isSharedCheck_664_ == 0)
{
lean_object* v_unused_665_; lean_object* v_unused_666_; lean_object* v_unused_667_; 
v_unused_665_ = lean_ctor_get(v___x_512_, 4);
lean_dec(v_unused_665_);
v_unused_666_ = lean_ctor_get(v___x_512_, 3);
lean_dec(v_unused_666_);
v_unused_667_ = lean_ctor_get(v___x_512_, 0);
lean_dec(v_unused_667_);
v___x_654_ = v___x_512_;
v_isShared_655_ = v_isSharedCheck_664_;
goto v_resetjp_653_;
}
else
{
lean_inc(v_v_652_);
lean_inc(v_k_651_);
lean_dec(v___x_512_);
v___x_654_ = lean_box(0);
v_isShared_655_ = v_isSharedCheck_664_;
goto v_resetjp_653_;
}
v_resetjp_653_:
{
lean_object* v___x_656_; lean_object* v___x_657_; lean_object* v___x_659_; 
v___x_656_ = lean_unsigned_to_nat(3u);
v___x_657_ = lean_unsigned_to_nat(1u);
if (v_isShared_655_ == 0)
{
lean_ctor_set(v___x_654_, 4, v_l_600_);
lean_ctor_set(v___x_654_, 2, v_v_336_);
lean_ctor_set(v___x_654_, 1, v_k_335_);
lean_ctor_set(v___x_654_, 0, v___x_657_);
v___x_659_ = v___x_654_;
goto v_reusejp_658_;
}
else
{
lean_object* v_reuseFailAlloc_663_; 
v_reuseFailAlloc_663_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_663_, 0, v___x_657_);
lean_ctor_set(v_reuseFailAlloc_663_, 1, v_k_335_);
lean_ctor_set(v_reuseFailAlloc_663_, 2, v_v_336_);
lean_ctor_set(v_reuseFailAlloc_663_, 3, v_l_600_);
lean_ctor_set(v_reuseFailAlloc_663_, 4, v_l_600_);
v___x_659_ = v_reuseFailAlloc_663_;
goto v_reusejp_658_;
}
v_reusejp_658_:
{
lean_object* v___x_661_; 
if (v_isShared_341_ == 0)
{
lean_ctor_set(v___x_340_, 4, v_r_650_);
lean_ctor_set(v___x_340_, 3, v___x_659_);
lean_ctor_set(v___x_340_, 2, v_v_652_);
lean_ctor_set(v___x_340_, 1, v_k_651_);
lean_ctor_set(v___x_340_, 0, v___x_656_);
v___x_661_ = v___x_340_;
goto v_reusejp_660_;
}
else
{
lean_object* v_reuseFailAlloc_662_; 
v_reuseFailAlloc_662_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_662_, 0, v___x_656_);
lean_ctor_set(v_reuseFailAlloc_662_, 1, v_k_651_);
lean_ctor_set(v_reuseFailAlloc_662_, 2, v_v_652_);
lean_ctor_set(v_reuseFailAlloc_662_, 3, v___x_659_);
lean_ctor_set(v_reuseFailAlloc_662_, 4, v_r_650_);
v___x_661_ = v_reuseFailAlloc_662_;
goto v_reusejp_660_;
}
v_reusejp_660_:
{
return v___x_661_;
}
}
}
}
else
{
lean_object* v___x_668_; lean_object* v___x_670_; 
v___x_668_ = lean_unsigned_to_nat(2u);
if (v_isShared_341_ == 0)
{
lean_ctor_set(v___x_340_, 4, v___x_512_);
lean_ctor_set(v___x_340_, 3, v_r_650_);
lean_ctor_set(v___x_340_, 0, v___x_668_);
v___x_670_ = v___x_340_;
goto v_reusejp_669_;
}
else
{
lean_object* v_reuseFailAlloc_671_; 
v_reuseFailAlloc_671_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_671_, 0, v___x_668_);
lean_ctor_set(v_reuseFailAlloc_671_, 1, v_k_335_);
lean_ctor_set(v_reuseFailAlloc_671_, 2, v_v_336_);
lean_ctor_set(v_reuseFailAlloc_671_, 3, v_r_650_);
lean_ctor_set(v_reuseFailAlloc_671_, 4, v___x_512_);
v___x_670_ = v_reuseFailAlloc_671_;
goto v_reusejp_669_;
}
v_reusejp_669_:
{
return v___x_670_;
}
}
}
}
else
{
lean_object* v___x_672_; lean_object* v___x_674_; 
v___x_672_ = lean_unsigned_to_nat(1u);
if (v_isShared_341_ == 0)
{
lean_ctor_set(v___x_340_, 4, v___x_512_);
lean_ctor_set(v___x_340_, 3, v___x_512_);
lean_ctor_set(v___x_340_, 0, v___x_672_);
v___x_674_ = v___x_340_;
goto v_reusejp_673_;
}
else
{
lean_object* v_reuseFailAlloc_675_; 
v_reuseFailAlloc_675_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_675_, 0, v___x_672_);
lean_ctor_set(v_reuseFailAlloc_675_, 1, v_k_335_);
lean_ctor_set(v_reuseFailAlloc_675_, 2, v_v_336_);
lean_ctor_set(v_reuseFailAlloc_675_, 3, v___x_512_);
lean_ctor_set(v_reuseFailAlloc_675_, 4, v___x_512_);
v___x_674_ = v_reuseFailAlloc_675_;
goto v_reusejp_673_;
}
v_reusejp_673_:
{
return v___x_674_;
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
lean_object* v___x_677_; lean_object* v___x_678_; 
v___x_677_ = lean_unsigned_to_nat(1u);
v___x_678_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_678_, 0, v___x_677_);
lean_ctor_set(v___x_678_, 1, v_k_331_);
lean_ctor_set(v___x_678_, 2, v_v_332_);
lean_ctor_set(v___x_678_, 3, v_t_333_);
lean_ctor_set(v___x_678_, 4, v_t_333_);
return v___x_678_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__1_spec__5(lean_object* v_init_679_, lean_object* v_x_680_){
_start:
{
if (!lean_is_scalar(v_x_680_))
{
lean_object* v_k_681_; lean_object* v_v_682_; lean_object* v_l_683_; lean_object* v_r_684_; lean_object* v___x_685_; uint8_t v___x_686_; lean_object* v___x_687_; lean_object* v___x_688_; lean_object* v___x_689_; 
v_k_681_ = lean_ctor_get(v_x_680_, 1);
lean_inc(v_k_681_);
v_v_682_ = lean_ctor_get(v_x_680_, 2);
lean_inc(v_v_682_);
v_l_683_ = lean_ctor_get(v_x_680_, 3);
lean_inc(v_l_683_);
v_r_684_ = lean_ctor_get(v_x_680_, 4);
lean_inc(v_r_684_);
lean_dec_ref_known(v_x_680_, 5);
v___x_685_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__1_spec__5(v_init_679_, v_l_683_);
v___x_686_ = 1;
v___x_687_ = l_Lean_Name_toString(v_k_681_, v___x_686_);
v___x_688_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_688_, 0, v_v_682_);
v___x_689_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg(v___x_687_, v___x_688_, v___x_685_);
v_init_679_ = v___x_689_;
v_x_680_ = v_r_684_;
goto _start;
}
else
{
return v_init_679_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0(lean_object* v_m_691_){
_start:
{
lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v___x_694_; 
v___x_692_ = lean_box(1);
v___x_693_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__1_spec__5(v___x_692_, v_m_691_);
v___x_694_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_694_, 0, v___x_693_);
return v___x_694_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson(lean_object* v_x_695_){
_start:
{
if (lean_ptr_tag(v_x_695_) == 0)
{
lean_object* v_name_696_; lean_object* v_opts_697_; uint8_t v_inherited_698_; lean_object* v_dir_699_; lean_object* v___x_700_; lean_object* v___x_701_; uint8_t v___x_702_; lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___x_707_; lean_object* v___x_708_; lean_object* v___x_709_; lean_object* v___x_710_; lean_object* v___x_711_; lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___x_714_; lean_object* v___x_715_; lean_object* v___x_716_; lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___x_724_; 
v_name_696_ = lean_ctor_get(v_x_695_, 0);
lean_inc(v_name_696_);
v_opts_697_ = lean_ctor_get(v_x_695_, 1);
lean_inc(v_opts_697_);
v_inherited_698_ = lean_ctor_get_uint8(v_x_695_, sizeof(void*)*3);
v_dir_699_ = lean_ctor_get(v_x_695_, 2);
lean_inc_ref(v_dir_699_);
lean_dec_ref_known(v_x_695_, 3);
v___x_700_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__2));
v___x_701_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__6));
v___x_702_ = 1;
v___x_703_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_696_, v___x_702_);
v___x_704_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_704_, 0, v___x_703_);
v___x_705_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_705_, 0, v___x_701_);
lean_ctor_set(v___x_705_, 1, v___x_704_);
v___x_706_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__8));
v___x_707_ = l_Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0(v_opts_697_);
v___x_708_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_708_, 0, v___x_706_);
lean_ctor_set(v___x_708_, 1, v___x_707_);
v___x_709_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__10));
v___x_710_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_710_, 0, v_inherited_698_);
v___x_711_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_711_, 0, v___x_709_);
lean_ctor_set(v___x_711_, 1, v___x_710_);
v___x_712_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__22));
v___x_713_ = l_Lake_mkRelPathString(v_dir_699_);
v___x_714_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_714_, 0, v___x_713_);
v___x_715_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_715_, 0, v___x_712_);
lean_ctor_set(v___x_715_, 1, v___x_714_);
v___x_716_ = lean_box(0);
v___x_717_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_717_, 0, v___x_715_);
lean_ctor_set(v___x_717_, 1, v___x_716_);
v___x_718_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_718_, 0, v___x_711_);
lean_ctor_set(v___x_718_, 1, v___x_717_);
v___x_719_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_719_, 0, v___x_708_);
lean_ctor_set(v___x_719_, 1, v___x_718_);
v___x_720_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_720_, 0, v___x_705_);
lean_ctor_set(v___x_720_, 1, v___x_719_);
v___x_721_ = l_Lean_Json_mkObj(v___x_720_);
lean_dec_ref_known(v___x_720_, 2);
v___x_722_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_722_, 0, v___x_700_);
lean_ctor_set(v___x_722_, 1, v___x_721_);
v___x_723_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_723_, 0, v___x_722_);
lean_ctor_set(v___x_723_, 1, v___x_716_);
v___x_724_ = l_Lean_Json_mkObj(v___x_723_);
lean_dec_ref_known(v___x_723_, 2);
return v___x_724_;
}
else
{
lean_object* v_name_725_; lean_object* v_opts_726_; uint8_t v_inherited_727_; lean_object* v_url_728_; lean_object* v_rev_729_; lean_object* v_inputRev_x3f_730_; lean_object* v_subDir_x3f_731_; lean_object* v___x_732_; lean_object* v___x_733_; uint8_t v___x_734_; lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v___x_737_; lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___x_747_; lean_object* v___x_748_; lean_object* v___x_749_; lean_object* v___x_750_; lean_object* v___x_751_; lean_object* v___x_752_; lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v___x_758_; lean_object* v___x_759_; lean_object* v___x_760_; lean_object* v___x_761_; lean_object* v___x_762_; lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v___x_766_; lean_object* v___x_767_; 
v_name_725_ = lean_ctor_get(v_x_695_, 0);
lean_inc(v_name_725_);
v_opts_726_ = lean_ctor_get(v_x_695_, 1);
lean_inc(v_opts_726_);
v_inherited_727_ = lean_ctor_get_uint8(v_x_695_, sizeof(void*)*6);
v_url_728_ = lean_ctor_get(v_x_695_, 2);
lean_inc_ref(v_url_728_);
v_rev_729_ = lean_ctor_get(v_x_695_, 3);
lean_inc_ref(v_rev_729_);
v_inputRev_x3f_730_ = lean_ctor_get(v_x_695_, 4);
lean_inc(v_inputRev_x3f_730_);
v_subDir_x3f_731_ = lean_ctor_get(v_x_695_, 5);
lean_inc(v_subDir_x3f_731_);
lean_dec_ref_known(v_x_695_, 6);
v___x_732_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__3));
v___x_733_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__6));
v___x_734_ = 1;
v___x_735_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_725_, v___x_734_);
v___x_736_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_736_, 0, v___x_735_);
v___x_737_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_737_, 0, v___x_733_);
lean_ctor_set(v___x_737_, 1, v___x_736_);
v___x_738_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__8));
v___x_739_ = l_Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0(v_opts_726_);
v___x_740_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_740_, 0, v___x_738_);
lean_ctor_set(v___x_740_, 1, v___x_739_);
v___x_741_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__10));
v___x_742_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_742_, 0, v_inherited_727_);
v___x_743_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_743_, 0, v___x_741_);
lean_ctor_set(v___x_743_, 1, v___x_742_);
v___x_744_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__12));
v___x_745_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_745_, 0, v_url_728_);
v___x_746_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_746_, 0, v___x_744_);
lean_ctor_set(v___x_746_, 1, v___x_745_);
v___x_747_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__14));
v___x_748_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_748_, 0, v_rev_729_);
v___x_749_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_749_, 0, v___x_747_);
lean_ctor_set(v___x_749_, 1, v___x_748_);
v___x_750_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__16));
v___x_751_ = l_Lean_Option_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__1(v_inputRev_x3f_730_);
v___x_752_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_752_, 0, v___x_750_);
lean_ctor_set(v___x_752_, 1, v___x_751_);
v___x_753_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__18));
v___x_754_ = l_Lean_Option_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__2(v_subDir_x3f_731_);
v___x_755_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_755_, 0, v___x_753_);
lean_ctor_set(v___x_755_, 1, v___x_754_);
v___x_756_ = lean_box(0);
v___x_757_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_757_, 0, v___x_755_);
lean_ctor_set(v___x_757_, 1, v___x_756_);
v___x_758_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_758_, 0, v___x_752_);
lean_ctor_set(v___x_758_, 1, v___x_757_);
v___x_759_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_759_, 0, v___x_749_);
lean_ctor_set(v___x_759_, 1, v___x_758_);
v___x_760_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_760_, 0, v___x_746_);
lean_ctor_set(v___x_760_, 1, v___x_759_);
v___x_761_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_761_, 0, v___x_743_);
lean_ctor_set(v___x_761_, 1, v___x_760_);
v___x_762_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_762_, 0, v___x_740_);
lean_ctor_set(v___x_762_, 1, v___x_761_);
v___x_763_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_763_, 0, v___x_737_);
lean_ctor_set(v___x_763_, 1, v___x_762_);
v___x_764_ = l_Lean_Json_mkObj(v___x_763_);
lean_dec_ref_known(v___x_763_, 2);
v___x_765_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_765_, 0, v___x_732_);
lean_ctor_set(v___x_765_, 1, v___x_764_);
v___x_766_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_766_, 0, v___x_765_);
lean_ctor_set(v___x_766_, 1, v___x_756_);
v___x_767_ = l_Lean_Json_mkObj(v___x_766_);
lean_dec_ref_known(v___x_766_, 2);
return v___x_767_;
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0_spec__3(lean_object* v_00_u03b2_768_, lean_object* v_msg_769_){
_start:
{
lean_object* v___x_770_; 
v___x_770_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0_spec__3___redArg(v_msg_769_);
return v___x_770_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0(lean_object* v_00_u03b2_771_, lean_object* v_k_772_, lean_object* v_v_773_, lean_object* v_t_774_){
_start:
{
lean_object* v___x_775_; 
v___x_775_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__0___redArg(v_k_772_, v_v_773_, v_t_774_);
return v___x_775_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__1(lean_object* v_init_776_, lean_object* v_t_777_){
_start:
{
lean_object* v___x_778_; 
v___x_778_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__0_spec__1_spec__5(v_init_776_, v_t_777_);
return v___x_778_;
}
}
LEAN_EXPORT lean_object* l_Lake_PackageEntrySrc_ctorIdx___impl(lean_object* v_x_788_){
_start:
{
lean_object* v___x_789_; 
v___x_789_ = lean_obj_tag_nat(v_x_788_);
return v___x_789_;
}
}
LEAN_EXPORT lean_object* l_Lake_PackageEntrySrc_ctorIdx___impl___boxed(lean_object* v_x_790_){
_start:
{
lean_object* v_res_791_; 
v_res_791_ = l_Lake_PackageEntrySrc_ctorIdx___impl(v_x_790_);
lean_dec_ref(v_x_790_);
return v_res_791_;
}
}
LEAN_EXPORT lean_object* l_Lake_PackageEntrySrc_ctorElim___redArg(lean_object* v_t_792_, lean_object* v_k_793_){
_start:
{
if (lean_ptr_tag(v_t_792_) == 0)
{
lean_object* v_dir_794_; uint8_t v_copy_795_; lean_object* v___x_796_; lean_object* v___x_797_; 
v_dir_794_ = lean_ctor_get(v_t_792_, 0);
lean_inc_ref(v_dir_794_);
v_copy_795_ = lean_ctor_get_uint8(v_t_792_, sizeof(void*)*1);
lean_dec_ref_known(v_t_792_, 1);
v___x_796_ = lean_box(v_copy_795_);
v___x_797_ = lean_apply_2(v_k_793_, v_dir_794_, v___x_796_);
return v___x_797_;
}
else
{
lean_object* v_url_798_; lean_object* v_rev_799_; lean_object* v_inputRev_x3f_800_; lean_object* v_subDir_x3f_801_; lean_object* v___x_802_; 
v_url_798_ = lean_ctor_get(v_t_792_, 0);
lean_inc_ref(v_url_798_);
v_rev_799_ = lean_ctor_get(v_t_792_, 1);
lean_inc_ref(v_rev_799_);
v_inputRev_x3f_800_ = lean_ctor_get(v_t_792_, 2);
lean_inc(v_inputRev_x3f_800_);
v_subDir_x3f_801_ = lean_ctor_get(v_t_792_, 3);
lean_inc(v_subDir_x3f_801_);
lean_dec_ref_known(v_t_792_, 4);
v___x_802_ = lean_apply_4(v_k_793_, v_url_798_, v_rev_799_, v_inputRev_x3f_800_, v_subDir_x3f_801_);
return v___x_802_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_PackageEntrySrc_ctorElim(lean_object* v_motive_803_, lean_object* v_ctorIdx_804_, lean_object* v_t_805_, lean_object* v_h_806_, lean_object* v_k_807_){
_start:
{
lean_object* v___x_808_; 
v___x_808_ = l_Lake_PackageEntrySrc_ctorElim___redArg(v_t_805_, v_k_807_);
return v___x_808_;
}
}
LEAN_EXPORT lean_object* l_Lake_PackageEntrySrc_ctorElim___boxed(lean_object* v_motive_809_, lean_object* v_ctorIdx_810_, lean_object* v_t_811_, lean_object* v_h_812_, lean_object* v_k_813_){
_start:
{
lean_object* v_res_814_; 
v_res_814_ = l_Lake_PackageEntrySrc_ctorElim(v_motive_809_, v_ctorIdx_810_, v_t_811_, v_h_812_, v_k_813_);
lean_dec(v_ctorIdx_810_);
return v_res_814_;
}
}
LEAN_EXPORT lean_object* l_Lake_PackageEntrySrc_path_elim___redArg(lean_object* v_t_815_, lean_object* v_path_816_){
_start:
{
lean_object* v___x_817_; 
v___x_817_ = l_Lake_PackageEntrySrc_ctorElim___redArg(v_t_815_, v_path_816_);
return v___x_817_;
}
}
LEAN_EXPORT lean_object* l_Lake_PackageEntrySrc_path_elim(lean_object* v_motive_818_, lean_object* v_t_819_, lean_object* v_h_820_, lean_object* v_path_821_){
_start:
{
lean_object* v___x_822_; 
v___x_822_ = l_Lake_PackageEntrySrc_ctorElim___redArg(v_t_819_, v_path_821_);
return v___x_822_;
}
}
LEAN_EXPORT lean_object* l_Lake_PackageEntrySrc_git_elim___redArg(lean_object* v_t_823_, lean_object* v_git_824_){
_start:
{
lean_object* v___x_825_; 
v___x_825_ = l_Lake_PackageEntrySrc_ctorElim___redArg(v_t_823_, v_git_824_);
return v___x_825_;
}
}
LEAN_EXPORT lean_object* l_Lake_PackageEntrySrc_git_elim(lean_object* v_motive_826_, lean_object* v_t_827_, lean_object* v_h_828_, lean_object* v_git_829_){
_start:
{
lean_object* v___x_830_; 
v___x_830_ = l_Lake_PackageEntrySrc_ctorElim___redArg(v_t_827_, v_git_829_);
return v___x_830_;
}
}
static lean_object* _init_l_Lake_instInhabitedPackageEntry_default___closed__0(void){
_start:
{
lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v___x_838_; uint8_t v___x_839_; lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v___x_842_; 
v___x_836_ = ((lean_object*)(l_Lake_instInhabitedPackageEntrySrc_default));
v___x_837_ = lean_box(0);
v___x_838_ = l_Lake_defaultConfigFile;
v___x_839_ = 0;
v___x_840_ = ((lean_object*)(l_Lake_Manifest_version___closed__1));
v___x_841_ = lean_box(0);
v___x_842_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_842_, 0, v___x_841_);
lean_ctor_set(v___x_842_, 1, v___x_840_);
lean_ctor_set(v___x_842_, 2, v___x_838_);
lean_ctor_set(v___x_842_, 3, v___x_837_);
lean_ctor_set(v___x_842_, 4, v___x_836_);
lean_ctor_set_uint8(v___x_842_, sizeof(void*)*5, v___x_839_);
return v___x_842_;
}
}
static lean_object* _init_l_Lake_instInhabitedPackageEntry_default(void){
_start:
{
lean_object* v___x_843_; 
v___x_843_ = lean_obj_once(&l_Lake_instInhabitedPackageEntry_default___closed__0, &l_Lake_instInhabitedPackageEntry_default___closed__0_once, _init_l_Lake_instInhabitedPackageEntry_default___closed__0);
return v___x_843_;
}
}
static lean_object* _init_l_Lake_instInhabitedPackageEntry(void){
_start:
{
lean_object* v___x_844_; 
v___x_844_ = l_Lake_instInhabitedPackageEntry_default;
return v___x_844_;
}
}
LEAN_EXPORT lean_object* l_Lake_PackageEntry_toJson(lean_object* v_entry_862_){
_start:
{
lean_object* v_name_863_; lean_object* v_scope_864_; uint8_t v_inherited_865_; lean_object* v_configFile_866_; lean_object* v_manifestFile_x3f_867_; lean_object* v_src_868_; lean_object* v___x_869_; uint8_t v___x_870_; lean_object* v___x_871_; lean_object* v___x_872_; lean_object* v___x_873_; lean_object* v___x_874_; lean_object* v___x_875_; lean_object* v___x_876_; lean_object* v___x_877_; lean_object* v___x_878_; lean_object* v___x_879_; lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___x_882_; lean_object* v___x_883_; lean_object* v___x_884_; lean_object* v___x_885_; lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v_fields_892_; 
v_name_863_ = lean_ctor_get(v_entry_862_, 0);
lean_inc(v_name_863_);
v_scope_864_ = lean_ctor_get(v_entry_862_, 1);
lean_inc_ref(v_scope_864_);
v_inherited_865_ = lean_ctor_get_uint8(v_entry_862_, sizeof(void*)*5);
v_configFile_866_ = lean_ctor_get(v_entry_862_, 2);
lean_inc_ref(v_configFile_866_);
v_manifestFile_x3f_867_ = lean_ctor_get(v_entry_862_, 3);
lean_inc(v_manifestFile_x3f_867_);
v_src_868_ = lean_ctor_get(v_entry_862_, 4);
lean_inc_ref(v_src_868_);
lean_dec_ref(v_entry_862_);
v___x_869_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__6));
v___x_870_ = 1;
v___x_871_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_863_, v___x_870_);
v___x_872_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_872_, 0, v___x_871_);
v___x_873_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_873_, 0, v___x_869_);
lean_ctor_set(v___x_873_, 1, v___x_872_);
v___x_874_ = ((lean_object*)(l_Lake_PackageEntry_toJson___closed__0));
v___x_875_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_875_, 0, v_scope_864_);
v___x_876_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_876_, 0, v___x_874_);
lean_ctor_set(v___x_876_, 1, v___x_875_);
v___x_877_ = ((lean_object*)(l_Lake_PackageEntry_toJson___closed__1));
v___x_878_ = l_Lake_mkRelPathString(v_configFile_866_);
v___x_879_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_879_, 0, v___x_878_);
v___x_880_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_880_, 0, v___x_877_);
lean_ctor_set(v___x_880_, 1, v___x_879_);
v___x_881_ = ((lean_object*)(l_Lake_PackageEntry_toJson___closed__2));
v___x_882_ = l_Lean_Option_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__2(v_manifestFile_x3f_867_);
v___x_883_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_883_, 0, v___x_881_);
lean_ctor_set(v___x_883_, 1, v___x_882_);
v___x_884_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__10));
v___x_885_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_885_, 0, v_inherited_865_);
v___x_886_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_886_, 0, v___x_884_);
lean_ctor_set(v___x_886_, 1, v___x_885_);
v___x_887_ = lean_box(0);
v___x_888_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_888_, 0, v___x_886_);
lean_ctor_set(v___x_888_, 1, v___x_887_);
v___x_889_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_889_, 0, v___x_883_);
lean_ctor_set(v___x_889_, 1, v___x_888_);
v___x_890_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_890_, 0, v___x_880_);
lean_ctor_set(v___x_890_, 1, v___x_889_);
v___x_891_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_891_, 0, v___x_876_);
lean_ctor_set(v___x_891_, 1, v___x_890_);
v_fields_892_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_fields_892_, 0, v___x_873_);
lean_ctor_set(v_fields_892_, 1, v___x_891_);
if (lean_ptr_tag(v_src_868_) == 0)
{
lean_object* v_dir_893_; uint8_t v_copy_894_; lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; 
v_dir_893_ = lean_ctor_get(v_src_868_, 0);
lean_inc_ref(v_dir_893_);
v_copy_894_ = lean_ctor_get_uint8(v_src_868_, sizeof(void*)*1);
lean_dec_ref_known(v_src_868_, 1);
v___x_895_ = ((lean_object*)(l_Lake_PackageEntry_toJson___closed__5));
v___x_896_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__22));
v___x_897_ = l_Lake_mkRelPathString(v_dir_893_);
v___x_898_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_898_, 0, v___x_897_);
v___x_899_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_899_, 0, v___x_896_);
lean_ctor_set(v___x_899_, 1, v___x_898_);
v___x_900_ = ((lean_object*)(l_Lake_PackageEntry_toJson___closed__6));
v___x_901_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_901_, 0, v_copy_894_);
v___x_902_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_902_, 0, v___x_900_);
lean_ctor_set(v___x_902_, 1, v___x_901_);
v___x_903_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_903_, 0, v___x_902_);
lean_ctor_set(v___x_903_, 1, v___x_887_);
v___x_904_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_904_, 0, v___x_899_);
lean_ctor_set(v___x_904_, 1, v___x_903_);
v___x_905_ = l_List_appendTR___redArg(v_fields_892_, v___x_904_);
v___x_906_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_906_, 0, v___x_895_);
lean_ctor_set(v___x_906_, 1, v___x_905_);
v___x_907_ = l_Lean_Json_mkObj(v___x_906_);
lean_dec_ref_known(v___x_906_, 2);
return v___x_907_;
}
else
{
lean_object* v_url_908_; lean_object* v_rev_909_; lean_object* v_inputRev_x3f_910_; lean_object* v_subDir_x3f_911_; lean_object* v___x_912_; lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v___x_920_; lean_object* v___x_921_; lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v___x_924_; lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; lean_object* v___x_931_; 
v_url_908_ = lean_ctor_get(v_src_868_, 0);
lean_inc_ref(v_url_908_);
v_rev_909_ = lean_ctor_get(v_src_868_, 1);
lean_inc_ref(v_rev_909_);
v_inputRev_x3f_910_ = lean_ctor_get(v_src_868_, 2);
lean_inc(v_inputRev_x3f_910_);
v_subDir_x3f_911_ = lean_ctor_get(v_src_868_, 3);
lean_inc(v_subDir_x3f_911_);
lean_dec_ref_known(v_src_868_, 4);
v___x_912_ = ((lean_object*)(l_Lake_PackageEntry_toJson___closed__8));
v___x_913_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__12));
v___x_914_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_914_, 0, v_url_908_);
v___x_915_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_915_, 0, v___x_913_);
lean_ctor_set(v___x_915_, 1, v___x_914_);
v___x_916_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__14));
v___x_917_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_917_, 0, v_rev_909_);
v___x_918_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_918_, 0, v___x_916_);
lean_ctor_set(v___x_918_, 1, v___x_917_);
v___x_919_ = ((lean_object*)(l_Lake_PackageEntry_toJson___closed__9));
v___x_920_ = l_Lean_Option_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__1(v_inputRev_x3f_910_);
v___x_921_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_921_, 0, v___x_919_);
lean_ctor_set(v___x_921_, 1, v___x_920_);
v___x_922_ = ((lean_object*)(l_Lake_PackageEntry_toJson___closed__10));
v___x_923_ = l_Lean_Option_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__2(v_subDir_x3f_911_);
v___x_924_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_924_, 0, v___x_922_);
lean_ctor_set(v___x_924_, 1, v___x_923_);
v___x_925_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_925_, 0, v___x_924_);
lean_ctor_set(v___x_925_, 1, v___x_887_);
v___x_926_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_926_, 0, v___x_921_);
lean_ctor_set(v___x_926_, 1, v___x_925_);
v___x_927_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_927_, 0, v___x_918_);
lean_ctor_set(v___x_927_, 1, v___x_926_);
v___x_928_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_928_, 0, v___x_915_);
lean_ctor_set(v___x_928_, 1, v___x_927_);
v___x_929_ = l_List_appendTR___redArg(v_fields_892_, v___x_928_);
v___x_930_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_930_, 0, v___x_912_);
lean_ctor_set(v___x_930_, 1, v___x_929_);
v___x_931_ = l_Lean_Json_mkObj(v___x_930_);
lean_dec_ref_known(v___x_930_, 2);
return v___x_931_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lake_PackageEntry_fromJson_x3f_spec__0(lean_object* v_x_936_){
_start:
{
if (lean_obj_tag(v_x_936_) == 0)
{
lean_object* v___x_937_; 
v___x_937_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00Lake_PackageEntry_fromJson_x3f_spec__0___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_937_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_937_);
lean_dec_ref(v___x_937_);
return _res;
}
else
{
lean_object* v___y_938_; uint8_t v___y_939_; 
{
struct lean_results_1 _res = l_Lean_Json_getBool_x3f(v_x_936_);
v___y_938_ = _res.v0;
v___y_939_ = _res.v1;
}
if (v___y_939_ == 0)
{
uint8_t v_tag_940_; 
v_tag_940_ = 0;
struct lean_results_1 _res = {v___y_938_, v_tag_940_};
return _res;
}
else
{
lean_object* v___x_941_; uint8_t v_tag_942_; 
v___x_941_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_941_, 0, v___y_938_);
v_tag_942_ = 1;
struct lean_results_1 _res = {v___x_941_, v_tag_942_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_PackageEntry_fromJson_x3f_spec__0___boxed(lean_object* v_x_943_){
_start:
{
lean_object* v_res_944_; 
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lake_PackageEntry_fromJson_x3f_spec__0(v_x_943_);
v_res_944_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_944_, 0, _res.v0);
}
lean_dec(v_x_943_);
return v_res_944_;
}
}
LEAN_EXPORT lean_object* l_Lake_PackageEntry_fromJson_x3f___lam__0(lean_object* v_x_946_){
_start:
{
lean_object* v___x_947_; lean_object* v___x_948_; 
v___x_947_ = ((lean_object*)(l_Lake_PackageEntry_fromJson_x3f___lam__0___closed__0));
v___x_948_ = lean_string_append(v___x_947_, v_x_946_);
return v___x_948_;
}
}
LEAN_EXPORT lean_object* l_Lake_PackageEntry_fromJson_x3f___lam__0___boxed(lean_object* v_x_949_){
_start:
{
lean_object* v_res_950_; 
v_res_950_ = l_Lake_PackageEntry_fromJson_x3f___lam__0(v_x_949_);
lean_dec_ref(v_x_949_);
return v_res_950_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_PackageEntry_fromJson_x3f(lean_object* v_json_972_){
_start:
{
lean_object* v_a_974_; lean_object* v___y_977_; uint8_t v___y_978_; 
{
struct lean_results_1 _res = l_Lean_Json_getObj_x3f(v_json_972_);
v___y_977_ = _res.v0;
v___y_978_ = _res.v1;
}
if (v___y_978_ == 0)
{
lean_object* v___x_979_; uint8_t v_tag_980_; 
v___x_979_ = l_Lake_PackageEntry_fromJson_x3f___lam__0(v___y_977_);
lean_dec(v___y_977_);
v_tag_980_ = 0;
struct lean_results_1 _res = {v___x_979_, v_tag_980_};
return _res;
}
else
{
lean_object* v___x_981_; lean_object* v___x_982_; 
v___x_981_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__6));
v___x_982_ = l_Lake_JsonObject_getJson_x3f(v___y_977_, v___x_981_);
if (!lean_is_scalar(v___x_982_))
{
lean_object* v_val_984_; lean_object* v___x_986_; uint8_t v_isShared_987_; uint8_t v_isSharedCheck_1173_; 
v_val_984_ = lean_ctor_get(v___x_982_, 0);
v_isSharedCheck_1173_ = !lean_is_exclusive(v___x_982_);
if (v_isSharedCheck_1173_ == 0)
{
v___x_986_ = v___x_982_;
v_isShared_987_ = v_isSharedCheck_1173_;
goto v_resetjp_985_;
}
else
{
lean_inc(v_val_984_);
lean_dec(v___x_982_);
v___x_986_ = lean_box(0);
v_isShared_987_ = v_isSharedCheck_1173_;
goto v_resetjp_985_;
}
v_resetjp_985_:
{
lean_object* v___y_988_; uint8_t v___y_989_; 
{
struct lean_results_1 _res = l_Lean_Name_fromJson_x3f(v_val_984_);
v___y_988_ = _res.v0;
v___y_989_ = _res.v1;
}
if (v___y_989_ == 0)
{
lean_object* v___x_990_; lean_object* v___x_991_; 
lean_del_object(v___x_986_);
lean_dec(v___y_977_);
v___x_990_ = ((lean_object*)(l_Lake_PackageEntry_fromJson_x3f___closed__1));
v___x_991_ = lean_string_append(v___x_990_, v___y_988_);
lean_dec(v___y_988_);
v_a_974_ = v___x_991_;
goto v___jp_973_;
}
else
{
lean_object* v_a_993_; lean_object* v___y_1003_; lean_object* v___y_1004_; uint8_t v___y_1005_; lean_object* v___y_1006_; lean_object* v_a_1007_; lean_object* v___y_1014_; lean_object* v___y_1015_; lean_object* v___y_1016_; lean_object* v___y_1017_; lean_object* v___y_1018_; uint8_t v___y_1019_; lean_object* v___y_1020_; lean_object* v_a_1021_; lean_object* v___y_1024_; lean_object* v___y_1025_; lean_object* v___y_1026_; lean_object* v___y_1027_; uint8_t v___y_1028_; lean_object* v___y_1029_; lean_object* v_a_1030_; lean_object* v___y_1040_; lean_object* v___y_1041_; lean_object* v___y_1042_; uint8_t v___y_1043_; lean_object* v___y_1044_; uint8_t v_a_1045_; lean_object* v___y_1048_; lean_object* v___y_1049_; lean_object* v___y_1050_; uint8_t v___y_1051_; lean_object* v___y_1052_; lean_object* v___y_1055_; lean_object* v___y_1056_; uint8_t v___y_1057_; lean_object* v___y_1058_; lean_object* v_a_1059_; lean_object* v___y_1110_; lean_object* v___y_1111_; uint8_t v___y_1112_; lean_object* v___y_1113_; lean_object* v___y_1116_; lean_object* v___y_1117_; uint8_t v___y_1118_; lean_object* v_a_1119_; lean_object* v___y_1129_; lean_object* v___y_1130_; uint8_t v___y_1131_; lean_object* v_a_1134_; lean_object* v___x_1164_; lean_object* v___x_1165_; 
v___x_1164_ = ((lean_object*)(l_Lake_PackageEntry_toJson___closed__0));
v___x_1165_ = l_Lake_JsonObject_getJson_x3f(v___y_977_, v___x_1164_);
if (!lean_is_scalar(v___x_1165_))
{
lean_object* v_val_1166_; lean_object* v___y_1167_; uint8_t v___y_1168_; 
v_val_1166_ = lean_ctor_get(v___x_1165_, 0);
lean_inc(v_val_1166_);
lean_dec_ref_known(v___x_1165_, 1);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__1(v_val_1166_);
v___y_1167_ = _res.v0;
v___y_1168_ = _res.v1;
}
lean_dec(v_val_1166_);
if (v___y_1168_ == 0)
{
lean_object* v___x_1169_; lean_object* v___x_1170_; uint8_t v_tag_1171_; 
lean_dec(v___y_988_);
lean_del_object(v___x_986_);
lean_dec(v___y_977_);
v___x_1169_ = ((lean_object*)(l_Lake_PackageEntry_fromJson_x3f___closed__20));
v___x_1170_ = lean_string_append(v___x_1169_, v___y_1167_);
lean_dec(v___y_1167_);
v_tag_1171_ = 0;
struct lean_results_1 _res = {v___x_1170_, v_tag_1171_};
return _res;
}
else
{
if (!lean_is_scalar(v___y_1167_))
{
lean_object* v_val_1172_; 
v_val_1172_ = lean_ctor_get(v___y_1167_, 0);
lean_inc(v_val_1172_);
lean_dec_ref_known(v___y_1167_, 1);
v_a_1134_ = v_val_1172_;
goto v___jp_1133_;
}
else
{
goto v___jp_1162_;
}
}
}
else
{
goto v___jp_1162_;
}
v___jp_992_:
{
lean_object* v___x_994_; uint8_t v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; lean_object* v___x_998_; lean_object* v___x_999_; lean_object* v___x_1000_; uint8_t v_tag_1001_; 
v___x_994_ = ((lean_object*)(l_Lake_PackageEntry_fromJson_x3f___closed__2));
v___x_995_ = 1;
v___x_996_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___y_988_, v___x_995_);
v___x_997_ = lean_string_append(v___x_994_, v___x_996_);
lean_dec_ref(v___x_996_);
v___x_998_ = ((lean_object*)(l_Lake_PackageEntry_fromJson_x3f___closed__3));
v___x_999_ = lean_string_append(v___x_997_, v___x_998_);
v___x_1000_ = lean_string_append(v___x_999_, v_a_993_);
lean_dec_ref(v_a_993_);
v_tag_1001_ = 0;
struct lean_results_1 _res = {v___x_1000_, v_tag_1001_};
return _res;
}
v___jp_1002_:
{
lean_object* v___x_1009_; 
if (v_isShared_987_ == 0)
{
lean_ctor_set(v___x_986_, 0, v___y_1003_);
v___x_1009_ = v___x_986_;
goto v_reusejp_1008_;
}
else
{
lean_object* v_reuseFailAlloc_1012_; 
v_reuseFailAlloc_1012_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1012_, 0, v___y_1003_);
v___x_1009_ = v_reuseFailAlloc_1012_;
goto v_reusejp_1008_;
}
v_reusejp_1008_:
{
lean_object* v___x_1010_; uint8_t v_tag_1011_; 
v___x_1010_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_1010_, 0, v___y_988_);
lean_ctor_set(v___x_1010_, 1, v___y_1004_);
lean_ctor_set(v___x_1010_, 2, v___y_1006_);
lean_ctor_set(v___x_1010_, 3, v___x_1009_);
lean_ctor_set(v___x_1010_, 4, v_a_1007_);
lean_ctor_set_uint8(v___x_1010_, sizeof(void*)*5, v___y_1005_);
v_tag_1011_ = 1;
struct lean_results_1 _res = {v___x_1010_, v_tag_1011_};
return _res;
}
}
v___jp_1013_:
{
lean_object* v___x_1022_; 
v___x_1022_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_1022_, 0, v___y_1017_);
lean_ctor_set(v___x_1022_, 1, v___y_1016_);
lean_ctor_set(v___x_1022_, 2, v___y_1015_);
lean_ctor_set(v___x_1022_, 3, v_a_1021_);
v___y_1003_ = v___y_1014_;
v___y_1004_ = v___y_1018_;
v___y_1005_ = v___y_1019_;
v___y_1006_ = v___y_1020_;
v_a_1007_ = v___x_1022_;
goto v___jp_1002_;
}
v___jp_1023_:
{
lean_object* v___x_1031_; lean_object* v___x_1032_; 
v___x_1031_ = ((lean_object*)(l_Lake_PackageEntry_toJson___closed__10));
v___x_1032_ = l_Lake_JsonObject_getJson_x3f(v___y_977_, v___x_1031_);
lean_dec(v___y_977_);
if (!lean_is_scalar(v___x_1032_))
{
lean_object* v_val_1034_; lean_object* v___y_1035_; uint8_t v___y_1036_; 
v_val_1034_ = lean_ctor_get(v___x_1032_, 0);
lean_inc(v_val_1034_);
lean_dec_ref_known(v___x_1032_, 1);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__2(v_val_1034_);
v___y_1035_ = _res.v0;
v___y_1036_ = _res.v1;
}
lean_dec(v_val_1034_);
if (v___y_1036_ == 0)
{
lean_object* v___x_1037_; lean_object* v___x_1038_; 
lean_dec(v_a_1030_);
lean_dec_ref(v___y_1029_);
lean_dec_ref(v___y_1027_);
lean_dec_ref(v___y_1026_);
lean_dec_ref(v___y_1025_);
lean_dec_ref(v___y_1024_);
lean_del_object(v___x_986_);
v___x_1037_ = ((lean_object*)(l_Lake_PackageEntry_fromJson_x3f___closed__4));
v___x_1038_ = lean_string_append(v___x_1037_, v___y_1035_);
lean_dec(v___y_1035_);
v_a_993_ = v___x_1038_;
goto v___jp_992_;
}
else
{
v___y_1014_ = v___y_1025_;
v___y_1015_ = v_a_1030_;
v___y_1016_ = v___y_1024_;
v___y_1017_ = v___y_1026_;
v___y_1018_ = v___y_1027_;
v___y_1019_ = v___y_1028_;
v___y_1020_ = v___y_1029_;
v_a_1021_ = v___y_1035_;
goto v___jp_1013_;
}
}
else
{
lean_object* v___x_1033_; 
v___x_1033_ = lean_box(0);
v___y_1014_ = v___y_1025_;
v___y_1015_ = v_a_1030_;
v___y_1016_ = v___y_1024_;
v___y_1017_ = v___y_1026_;
v___y_1018_ = v___y_1027_;
v___y_1019_ = v___y_1028_;
v___y_1020_ = v___y_1029_;
v_a_1021_ = v___x_1033_;
goto v___jp_1013_;
}
}
v___jp_1039_:
{
lean_object* v___x_1046_; 
v___x_1046_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1046_, 0, v___y_1042_);
lean_ctor_set_uint8(v___x_1046_, sizeof(void*)*1, v_a_1045_);
v___y_1003_ = v___y_1040_;
v___y_1004_ = v___y_1041_;
v___y_1005_ = v___y_1043_;
v___y_1006_ = v___y_1044_;
v_a_1007_ = v___x_1046_;
goto v___jp_1002_;
}
v___jp_1047_:
{
uint8_t v___x_1053_; 
v___x_1053_ = 0;
v___y_1040_ = v___y_1048_;
v___y_1041_ = v___y_1049_;
v___y_1042_ = v___y_1050_;
v___y_1043_ = v___y_1051_;
v___y_1044_ = v___y_1052_;
v_a_1045_ = v___x_1053_;
goto v___jp_1039_;
}
v___jp_1054_:
{
lean_object* v___x_1060_; uint8_t v___x_1061_; 
v___x_1060_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__2));
v___x_1061_ = lean_string_dec_eq(v___y_1055_, v___x_1060_);
if (v___x_1061_ == 0)
{
lean_object* v___x_1062_; uint8_t v___x_1063_; 
v___x_1062_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__3));
v___x_1063_ = lean_string_dec_eq(v___y_1055_, v___x_1062_);
if (v___x_1063_ == 0)
{
lean_object* v___x_1064_; lean_object* v___x_1065_; lean_object* v___x_1066_; lean_object* v___x_1067_; 
lean_dec_ref(v_a_1059_);
lean_dec_ref(v___y_1058_);
lean_dec_ref(v___y_1056_);
lean_del_object(v___x_986_);
lean_dec(v___y_977_);
v___x_1064_ = ((lean_object*)(l_Lake_PackageEntry_fromJson_x3f___closed__5));
v___x_1065_ = lean_string_append(v___x_1064_, v___y_1055_);
lean_dec_ref(v___y_1055_);
v___x_1066_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__0_spec__0___closed__2));
v___x_1067_ = lean_string_append(v___x_1065_, v___x_1066_);
v_a_993_ = v___x_1067_;
goto v___jp_992_;
}
else
{
lean_object* v___x_1068_; lean_object* v___x_1069_; 
lean_dec_ref(v___y_1055_);
v___x_1068_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__12));
v___x_1069_ = l_Lake_JsonObject_getJson_x3f(v___y_977_, v___x_1068_);
if (!lean_is_scalar(v___x_1069_))
{
lean_object* v_val_1071_; lean_object* v___y_1072_; uint8_t v___y_1073_; 
v_val_1071_ = lean_ctor_get(v___x_1069_, 0);
lean_inc(v_val_1071_);
lean_dec_ref_known(v___x_1069_, 1);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v_val_1071_);
v___y_1072_ = _res.v0;
v___y_1073_ = _res.v1;
}
lean_dec(v_val_1071_);
if (v___y_1073_ == 0)
{
lean_object* v___x_1074_; lean_object* v___x_1075_; 
lean_dec_ref(v_a_1059_);
lean_dec_ref(v___y_1058_);
lean_dec_ref(v___y_1056_);
lean_del_object(v___x_986_);
lean_dec(v___y_977_);
v___x_1074_ = ((lean_object*)(l_Lake_PackageEntry_fromJson_x3f___closed__7));
v___x_1075_ = lean_string_append(v___x_1074_, v___y_1072_);
lean_dec(v___y_1072_);
v_a_993_ = v___x_1075_;
goto v___jp_992_;
}
else
{
lean_object* v___x_1076_; lean_object* v___x_1077_; 
v___x_1076_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__14));
v___x_1077_ = l_Lake_JsonObject_getJson_x3f(v___y_977_, v___x_1076_);
if (!lean_is_scalar(v___x_1077_))
{
lean_object* v_val_1079_; lean_object* v___y_1080_; uint8_t v___y_1081_; 
v_val_1079_ = lean_ctor_get(v___x_1077_, 0);
lean_inc(v_val_1079_);
lean_dec_ref_known(v___x_1077_, 1);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v_val_1079_);
v___y_1080_ = _res.v0;
v___y_1081_ = _res.v1;
}
lean_dec(v_val_1079_);
if (v___y_1081_ == 0)
{
lean_object* v___x_1082_; lean_object* v___x_1083_; 
lean_dec(v___y_1072_);
lean_dec_ref(v_a_1059_);
lean_dec_ref(v___y_1058_);
lean_dec_ref(v___y_1056_);
lean_del_object(v___x_986_);
lean_dec(v___y_977_);
v___x_1082_ = ((lean_object*)(l_Lake_PackageEntry_fromJson_x3f___closed__9));
v___x_1083_ = lean_string_append(v___x_1082_, v___y_1080_);
lean_dec(v___y_1080_);
v_a_993_ = v___x_1083_;
goto v___jp_992_;
}
else
{
lean_object* v___x_1084_; lean_object* v___x_1085_; 
v___x_1084_ = ((lean_object*)(l_Lake_PackageEntry_toJson___closed__9));
v___x_1085_ = l_Lake_JsonObject_getJson_x3f(v___y_977_, v___x_1084_);
if (!lean_is_scalar(v___x_1085_))
{
lean_object* v_val_1087_; lean_object* v___y_1088_; uint8_t v___y_1089_; 
v_val_1087_ = lean_ctor_get(v___x_1085_, 0);
lean_inc(v_val_1087_);
lean_dec_ref_known(v___x_1085_, 1);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__1(v_val_1087_);
v___y_1088_ = _res.v0;
v___y_1089_ = _res.v1;
}
lean_dec(v_val_1087_);
if (v___y_1089_ == 0)
{
lean_object* v___x_1090_; lean_object* v___x_1091_; 
lean_dec(v___y_1080_);
lean_dec(v___y_1072_);
lean_dec_ref(v_a_1059_);
lean_dec_ref(v___y_1058_);
lean_dec_ref(v___y_1056_);
lean_del_object(v___x_986_);
lean_dec(v___y_977_);
v___x_1090_ = ((lean_object*)(l_Lake_PackageEntry_fromJson_x3f___closed__10));
v___x_1091_ = lean_string_append(v___x_1090_, v___y_1088_);
lean_dec(v___y_1088_);
v_a_993_ = v___x_1091_;
goto v___jp_992_;
}
else
{
v___y_1024_ = v___y_1080_;
v___y_1025_ = v_a_1059_;
v___y_1026_ = v___y_1072_;
v___y_1027_ = v___y_1056_;
v___y_1028_ = v___y_1057_;
v___y_1029_ = v___y_1058_;
v_a_1030_ = v___y_1088_;
goto v___jp_1023_;
}
}
else
{
lean_object* v___x_1086_; 
v___x_1086_ = lean_box(0);
v___y_1024_ = v___y_1080_;
v___y_1025_ = v_a_1059_;
v___y_1026_ = v___y_1072_;
v___y_1027_ = v___y_1056_;
v___y_1028_ = v___y_1057_;
v___y_1029_ = v___y_1058_;
v_a_1030_ = v___x_1086_;
goto v___jp_1023_;
}
}
}
else
{
lean_object* v___x_1078_; 
lean_dec(v___y_1072_);
lean_dec_ref(v_a_1059_);
lean_dec_ref(v___y_1058_);
lean_dec_ref(v___y_1056_);
lean_del_object(v___x_986_);
lean_dec(v___y_977_);
v___x_1078_ = ((lean_object*)(l_Lake_PackageEntry_fromJson_x3f___closed__8));
v_a_993_ = v___x_1078_;
goto v___jp_992_;
}
}
}
else
{
lean_object* v___x_1070_; 
lean_dec_ref(v_a_1059_);
lean_dec_ref(v___y_1058_);
lean_dec_ref(v___y_1056_);
lean_del_object(v___x_986_);
lean_dec(v___y_977_);
v___x_1070_ = ((lean_object*)(l_Lake_PackageEntry_fromJson_x3f___closed__6));
v_a_993_ = v___x_1070_;
goto v___jp_992_;
}
}
}
else
{
lean_object* v___x_1092_; lean_object* v___x_1093_; 
lean_dec_ref(v___y_1055_);
v___x_1092_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__22));
v___x_1093_ = l_Lake_JsonObject_getJson_x3f(v___y_977_, v___x_1092_);
if (!lean_is_scalar(v___x_1093_))
{
lean_object* v_val_1095_; lean_object* v___y_1096_; uint8_t v___y_1097_; 
v_val_1095_ = lean_ctor_get(v___x_1093_, 0);
lean_inc(v_val_1095_);
lean_dec_ref_known(v___x_1093_, 1);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v_val_1095_);
v___y_1096_ = _res.v0;
v___y_1097_ = _res.v1;
}
lean_dec(v_val_1095_);
if (v___y_1097_ == 0)
{
lean_object* v___x_1098_; lean_object* v___x_1099_; 
lean_dec_ref(v_a_1059_);
lean_dec_ref(v___y_1058_);
lean_dec_ref(v___y_1056_);
lean_del_object(v___x_986_);
lean_dec(v___y_977_);
v___x_1098_ = ((lean_object*)(l_Lake_PackageEntry_fromJson_x3f___closed__12));
v___x_1099_ = lean_string_append(v___x_1098_, v___y_1096_);
lean_dec(v___y_1096_);
v_a_993_ = v___x_1099_;
goto v___jp_992_;
}
else
{
lean_object* v___x_1100_; lean_object* v___x_1101_; 
v___x_1100_ = ((lean_object*)(l_Lake_PackageEntry_toJson___closed__6));
v___x_1101_ = l_Lake_JsonObject_getJson_x3f(v___y_977_, v___x_1100_);
lean_dec(v___y_977_);
if (!lean_is_scalar(v___x_1101_))
{
lean_object* v_val_1102_; lean_object* v___y_1103_; uint8_t v___y_1104_; 
v_val_1102_ = lean_ctor_get(v___x_1101_, 0);
lean_inc(v_val_1102_);
lean_dec_ref_known(v___x_1101_, 1);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lake_PackageEntry_fromJson_x3f_spec__0(v_val_1102_);
v___y_1103_ = _res.v0;
v___y_1104_ = _res.v1;
}
lean_dec(v_val_1102_);
if (v___y_1104_ == 0)
{
lean_object* v___x_1105_; lean_object* v___x_1106_; 
lean_dec(v___y_1096_);
lean_dec_ref(v_a_1059_);
lean_dec_ref(v___y_1058_);
lean_dec_ref(v___y_1056_);
lean_del_object(v___x_986_);
v___x_1105_ = ((lean_object*)(l_Lake_PackageEntry_fromJson_x3f___closed__13));
v___x_1106_ = lean_string_append(v___x_1105_, v___y_1103_);
lean_dec(v___y_1103_);
v_a_993_ = v___x_1106_;
goto v___jp_992_;
}
else
{
if (!lean_is_scalar(v___y_1103_))
{
lean_object* v_val_1107_; uint8_t v___x_1108_; 
v_val_1107_ = lean_ctor_get(v___y_1103_, 0);
lean_inc(v_val_1107_);
lean_dec_ref_known(v___y_1103_, 1);
v___x_1108_ = lean_unbox(v_val_1107_);
lean_dec(v_val_1107_);
v___y_1040_ = v_a_1059_;
v___y_1041_ = v___y_1056_;
v___y_1042_ = v___y_1096_;
v___y_1043_ = v___y_1057_;
v___y_1044_ = v___y_1058_;
v_a_1045_ = v___x_1108_;
goto v___jp_1039_;
}
else
{
v___y_1048_ = v_a_1059_;
v___y_1049_ = v___y_1056_;
v___y_1050_ = v___y_1096_;
v___y_1051_ = v___y_1057_;
v___y_1052_ = v___y_1058_;
goto v___jp_1047_;
}
}
}
else
{
v___y_1048_ = v_a_1059_;
v___y_1049_ = v___y_1056_;
v___y_1050_ = v___y_1096_;
v___y_1051_ = v___y_1057_;
v___y_1052_ = v___y_1058_;
goto v___jp_1047_;
}
}
}
else
{
lean_object* v___x_1094_; 
lean_dec_ref(v_a_1059_);
lean_dec_ref(v___y_1058_);
lean_dec_ref(v___y_1056_);
lean_del_object(v___x_986_);
lean_dec(v___y_977_);
v___x_1094_ = ((lean_object*)(l_Lake_PackageEntry_fromJson_x3f___closed__11));
v_a_993_ = v___x_1094_;
goto v___jp_992_;
}
}
}
v___jp_1109_:
{
lean_object* v___x_1114_; 
v___x_1114_ = l_Lake_defaultManifestFile;
v___y_1055_ = v___y_1110_;
v___y_1056_ = v___y_1111_;
v___y_1057_ = v___y_1112_;
v___y_1058_ = v___y_1113_;
v_a_1059_ = v___x_1114_;
goto v___jp_1054_;
}
v___jp_1115_:
{
lean_object* v___x_1120_; lean_object* v___x_1121_; 
v___x_1120_ = ((lean_object*)(l_Lake_PackageEntry_toJson___closed__2));
v___x_1121_ = l_Lake_JsonObject_getJson_x3f(v___y_977_, v___x_1120_);
if (!lean_is_scalar(v___x_1121_))
{
lean_object* v_val_1122_; lean_object* v___y_1123_; uint8_t v___y_1124_; 
v_val_1122_ = lean_ctor_get(v___x_1121_, 0);
lean_inc(v_val_1122_);
lean_dec_ref_known(v___x_1121_, 1);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__2(v_val_1122_);
v___y_1123_ = _res.v0;
v___y_1124_ = _res.v1;
}
lean_dec(v_val_1122_);
if (v___y_1124_ == 0)
{
lean_object* v___x_1125_; lean_object* v___x_1126_; 
lean_dec_ref(v_a_1119_);
lean_dec_ref(v___y_1117_);
lean_dec_ref(v___y_1116_);
lean_del_object(v___x_986_);
lean_dec(v___y_977_);
v___x_1125_ = ((lean_object*)(l_Lake_PackageEntry_fromJson_x3f___closed__14));
v___x_1126_ = lean_string_append(v___x_1125_, v___y_1123_);
lean_dec(v___y_1123_);
v_a_993_ = v___x_1126_;
goto v___jp_992_;
}
else
{
if (!lean_is_scalar(v___y_1123_))
{
lean_object* v_val_1127_; 
v_val_1127_ = lean_ctor_get(v___y_1123_, 0);
lean_inc(v_val_1127_);
lean_dec_ref_known(v___y_1123_, 1);
v___y_1055_ = v___y_1116_;
v___y_1056_ = v___y_1117_;
v___y_1057_ = v___y_1118_;
v___y_1058_ = v_a_1119_;
v_a_1059_ = v_val_1127_;
goto v___jp_1054_;
}
else
{
v___y_1110_ = v___y_1116_;
v___y_1111_ = v___y_1117_;
v___y_1112_ = v___y_1118_;
v___y_1113_ = v_a_1119_;
goto v___jp_1109_;
}
}
}
else
{
v___y_1110_ = v___y_1116_;
v___y_1111_ = v___y_1117_;
v___y_1112_ = v___y_1118_;
v___y_1113_ = v_a_1119_;
goto v___jp_1109_;
}
}
v___jp_1128_:
{
lean_object* v___x_1132_; 
v___x_1132_ = l_Lake_defaultConfigFile;
v___y_1116_ = v___y_1129_;
v___y_1117_ = v___y_1130_;
v___y_1118_ = v___y_1131_;
v_a_1119_ = v___x_1132_;
goto v___jp_1115_;
}
v___jp_1133_:
{
lean_object* v___x_1135_; lean_object* v___x_1136_; 
v___x_1135_ = ((lean_object*)(l_Lake_PackageEntry_toJson___closed__3));
v___x_1136_ = l_Lake_JsonObject_getJson_x3f(v___y_977_, v___x_1135_);
if (!lean_is_scalar(v___x_1136_))
{
lean_object* v_val_1138_; lean_object* v___y_1139_; uint8_t v___y_1140_; 
v_val_1138_ = lean_ctor_get(v___x_1136_, 0);
lean_inc(v_val_1138_);
lean_dec_ref_known(v___x_1136_, 1);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v_val_1138_);
v___y_1139_ = _res.v0;
v___y_1140_ = _res.v1;
}
lean_dec(v_val_1138_);
if (v___y_1140_ == 0)
{
lean_object* v___x_1141_; lean_object* v___x_1142_; 
lean_dec_ref(v_a_1134_);
lean_del_object(v___x_986_);
lean_dec(v___y_977_);
v___x_1141_ = ((lean_object*)(l_Lake_PackageEntry_fromJson_x3f___closed__16));
v___x_1142_ = lean_string_append(v___x_1141_, v___y_1139_);
lean_dec(v___y_1139_);
v_a_993_ = v___x_1142_;
goto v___jp_992_;
}
else
{
lean_object* v___x_1143_; lean_object* v___x_1144_; 
v___x_1143_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__10));
v___x_1144_ = l_Lake_JsonObject_getJson_x3f(v___y_977_, v___x_1143_);
if (!lean_is_scalar(v___x_1144_))
{
lean_object* v_val_1146_; lean_object* v___y_1147_; uint8_t v___y_1148_; 
v_val_1146_ = lean_ctor_get(v___x_1144_, 0);
lean_inc(v_val_1146_);
lean_dec_ref_known(v___x_1144_, 1);
{
struct lean_results_1 _res = l_Lean_Json_getBool_x3f(v_val_1146_);
v___y_1147_ = _res.v0;
v___y_1148_ = _res.v1;
}
lean_dec(v_val_1146_);
if (v___y_1148_ == 0)
{
lean_object* v___x_1149_; lean_object* v___x_1150_; 
lean_dec(v___y_1139_);
lean_dec_ref(v_a_1134_);
lean_del_object(v___x_986_);
lean_dec(v___y_977_);
v___x_1149_ = ((lean_object*)(l_Lake_PackageEntry_fromJson_x3f___closed__18));
v___x_1150_ = lean_string_append(v___x_1149_, v___y_1147_);
lean_dec(v___y_1147_);
v_a_993_ = v___x_1150_;
goto v___jp_992_;
}
else
{
lean_object* v___x_1151_; lean_object* v___x_1152_; 
v___x_1151_ = ((lean_object*)(l_Lake_PackageEntry_toJson___closed__1));
v___x_1152_ = l_Lake_JsonObject_getJson_x3f(v___y_977_, v___x_1151_);
if (!lean_is_scalar(v___x_1152_))
{
lean_object* v_val_1154_; lean_object* v___y_1155_; uint8_t v___y_1156_; 
v_val_1154_ = lean_ctor_get(v___x_1152_, 0);
lean_inc(v_val_1154_);
lean_dec_ref_known(v___x_1152_, 1);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__2(v_val_1154_);
v___y_1155_ = _res.v0;
v___y_1156_ = _res.v1;
}
lean_dec(v_val_1154_);
if (v___y_1156_ == 0)
{
lean_object* v___x_1157_; lean_object* v___x_1158_; 
lean_dec(v___y_1147_);
lean_dec(v___y_1139_);
lean_dec_ref(v_a_1134_);
lean_del_object(v___x_986_);
lean_dec(v___y_977_);
v___x_1157_ = ((lean_object*)(l_Lake_PackageEntry_fromJson_x3f___closed__19));
v___x_1158_ = lean_string_append(v___x_1157_, v___y_1155_);
lean_dec(v___y_1155_);
v_a_993_ = v___x_1158_;
goto v___jp_992_;
}
else
{
if (!lean_is_scalar(v___y_1155_))
{
lean_object* v_val_1160_; uint8_t v___x_1161_; 
v_val_1160_ = lean_ctor_get(v___y_1155_, 0);
lean_inc(v_val_1160_);
lean_dec_ref_known(v___y_1155_, 1);
v___x_1161_ = lean_unbox(v___y_1147_);
lean_dec(v___y_1147_);
v___y_1116_ = v___y_1139_;
v___y_1117_ = v_a_1134_;
v___y_1118_ = v___x_1161_;
v_a_1119_ = v_val_1160_;
goto v___jp_1115_;
}
else
{
uint8_t v___x_1159_; 
v___x_1159_ = lean_unbox(v___y_1147_);
lean_dec(v___y_1147_);
v___y_1129_ = v___y_1139_;
v___y_1130_ = v_a_1134_;
v___y_1131_ = v___x_1159_;
goto v___jp_1128_;
}
}
}
else
{
uint8_t v___x_1153_; 
v___x_1153_ = lean_unbox(v___y_1147_);
lean_dec(v___y_1147_);
v___y_1129_ = v___y_1139_;
v___y_1130_ = v_a_1134_;
v___y_1131_ = v___x_1153_;
goto v___jp_1128_;
}
}
}
else
{
lean_object* v___x_1145_; 
lean_dec(v___y_1139_);
lean_dec_ref(v_a_1134_);
lean_del_object(v___x_986_);
lean_dec(v___y_977_);
v___x_1145_ = ((lean_object*)(l_Lake_PackageEntry_fromJson_x3f___closed__17));
v_a_993_ = v___x_1145_;
goto v___jp_992_;
}
}
}
else
{
lean_object* v___x_1137_; 
lean_dec_ref(v_a_1134_);
lean_del_object(v___x_986_);
lean_dec(v___y_977_);
v___x_1137_ = ((lean_object*)(l_Lake_PackageEntry_fromJson_x3f___closed__15));
v_a_993_ = v___x_1137_;
goto v___jp_992_;
}
}
v___jp_1162_:
{
lean_object* v___x_1163_; 
v___x_1163_ = ((lean_object*)(l_Lake_Manifest_version___closed__1));
v_a_1134_ = v___x_1163_;
goto v___jp_1133_;
}
}
}
}
else
{
lean_object* v___x_983_; 
lean_dec(v___y_977_);
v___x_983_ = ((lean_object*)(l_Lake_PackageEntry_fromJson_x3f___closed__0));
v_a_974_ = v___x_983_;
goto v___jp_973_;
}
}
v___jp_973_:
{
lean_object* v___x_975_; uint8_t v_tag_976_; 
v___x_975_ = l_Lake_PackageEntry_fromJson_x3f___lam__0(v_a_974_);
lean_dec_ref(v_a_974_);
v_tag_976_ = 0;
struct lean_results_1 _res = {v___x_975_, v_tag_976_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_PackageEntry_fromJson_x3f___boxed(lean_object* v_json_1174_){
_start:
{
lean_object* v_res_1175_; 
{
struct lean_results_1 _res = l_Lake_PackageEntry_fromJson_x3f(v_json_1174_);
v_res_1175_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1175_, 0, _res.v0);
}
lean_dec(v_json_1174_);
return v_res_1175_;
}
}
LEAN_EXPORT lean_object* l_Lake_PackageEntry_prettyName(lean_object* v_entry_1178_){
_start:
{
lean_object* v_name_1179_; uint8_t v___x_1180_; lean_object* v___x_1181_; 
v_name_1179_ = lean_ctor_get(v_entry_1178_, 0);
lean_inc(v_name_1179_);
lean_dec_ref(v_entry_1178_);
v___x_1180_ = 0;
v___x_1181_ = l_Lean_Name_toString(v_name_1179_, v___x_1180_);
return v___x_1181_;
}
}
LEAN_EXPORT lean_object* l_Lake_PackageEntry_dirName(lean_object* v_entry_1182_){
_start:
{
lean_object* v_name_1183_; uint8_t v___x_1184_; lean_object* v___x_1185_; 
v_name_1183_ = lean_ctor_get(v_entry_1182_, 0);
lean_inc(v_name_1183_);
lean_dec_ref(v_entry_1182_);
v___x_1184_ = 0;
v___x_1185_ = l_Lean_Name_toString(v_name_1183_, v___x_1184_);
return v___x_1185_;
}
}
LEAN_EXPORT lean_object* l_Lake_PackageEntry_inputRev_x3f(lean_object* v_entry_1186_){
_start:
{
lean_object* v_src_1187_; 
v_src_1187_ = lean_ctor_get(v_entry_1186_, 4);
if (lean_ptr_tag(v_src_1187_) == 0)
{
lean_object* v___x_1188_; 
v___x_1188_ = lean_box(0);
return v___x_1188_;
}
else
{
lean_object* v_inputRev_x3f_1189_; 
v_inputRev_x3f_1189_ = lean_ctor_get(v_src_1187_, 2);
lean_inc(v_inputRev_x3f_1189_);
return v_inputRev_x3f_1189_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_PackageEntry_inputRev_x3f___boxed(lean_object* v_entry_1190_){
_start:
{
lean_object* v_res_1191_; 
v_res_1191_ = l_Lake_PackageEntry_inputRev_x3f(v_entry_1190_);
lean_dec_ref(v_entry_1190_);
return v_res_1191_;
}
}
LEAN_EXPORT lean_object* l_Lake_PackageEntry_setInherited(lean_object* v_entry_1192_){
_start:
{
lean_object* v_name_1193_; lean_object* v_scope_1194_; lean_object* v_configFile_1195_; lean_object* v_manifestFile_x3f_1196_; lean_object* v_src_1197_; lean_object* v___x_1199_; uint8_t v_isShared_1200_; uint8_t v_isSharedCheck_1205_; 
v_name_1193_ = lean_ctor_get(v_entry_1192_, 0);
v_scope_1194_ = lean_ctor_get(v_entry_1192_, 1);
v_configFile_1195_ = lean_ctor_get(v_entry_1192_, 2);
v_manifestFile_x3f_1196_ = lean_ctor_get(v_entry_1192_, 3);
v_src_1197_ = lean_ctor_get(v_entry_1192_, 4);
v_isSharedCheck_1205_ = !lean_is_exclusive(v_entry_1192_);
if (v_isSharedCheck_1205_ == 0)
{
v___x_1199_ = v_entry_1192_;
v_isShared_1200_ = v_isSharedCheck_1205_;
goto v_resetjp_1198_;
}
else
{
lean_inc(v_src_1197_);
lean_inc(v_manifestFile_x3f_1196_);
lean_inc(v_configFile_1195_);
lean_inc(v_scope_1194_);
lean_inc(v_name_1193_);
lean_dec(v_entry_1192_);
v___x_1199_ = lean_box(0);
v_isShared_1200_ = v_isSharedCheck_1205_;
goto v_resetjp_1198_;
}
v_resetjp_1198_:
{
uint8_t v___x_1201_; lean_object* v___x_1203_; 
v___x_1201_ = 1;
if (v_isShared_1200_ == 0)
{
v___x_1203_ = v___x_1199_;
goto v_reusejp_1202_;
}
else
{
lean_object* v_reuseFailAlloc_1204_; 
v_reuseFailAlloc_1204_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1204_, 0, v_name_1193_);
lean_ctor_set(v_reuseFailAlloc_1204_, 1, v_scope_1194_);
lean_ctor_set(v_reuseFailAlloc_1204_, 2, v_configFile_1195_);
lean_ctor_set(v_reuseFailAlloc_1204_, 3, v_manifestFile_x3f_1196_);
lean_ctor_set(v_reuseFailAlloc_1204_, 4, v_src_1197_);
v___x_1203_ = v_reuseFailAlloc_1204_;
goto v_reusejp_1202_;
}
v_reusejp_1202_:
{
lean_ctor_set_uint8(v___x_1203_, sizeof(void*)*5, v___x_1201_);
return v___x_1203_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_PackageEntry_setConfigFile(lean_object* v_path_1206_, lean_object* v_entry_1207_){
_start:
{
lean_object* v_name_1208_; lean_object* v_scope_1209_; uint8_t v_inherited_1210_; lean_object* v_manifestFile_x3f_1211_; lean_object* v_src_1212_; lean_object* v___x_1214_; uint8_t v_isShared_1215_; uint8_t v_isSharedCheck_1219_; 
v_name_1208_ = lean_ctor_get(v_entry_1207_, 0);
v_scope_1209_ = lean_ctor_get(v_entry_1207_, 1);
v_inherited_1210_ = lean_ctor_get_uint8(v_entry_1207_, sizeof(void*)*5);
v_manifestFile_x3f_1211_ = lean_ctor_get(v_entry_1207_, 3);
v_src_1212_ = lean_ctor_get(v_entry_1207_, 4);
v_isSharedCheck_1219_ = !lean_is_exclusive(v_entry_1207_);
if (v_isSharedCheck_1219_ == 0)
{
lean_object* v_unused_1220_; 
v_unused_1220_ = lean_ctor_get(v_entry_1207_, 2);
lean_dec(v_unused_1220_);
v___x_1214_ = v_entry_1207_;
v_isShared_1215_ = v_isSharedCheck_1219_;
goto v_resetjp_1213_;
}
else
{
lean_inc(v_src_1212_);
lean_inc(v_manifestFile_x3f_1211_);
lean_inc(v_scope_1209_);
lean_inc(v_name_1208_);
lean_dec(v_entry_1207_);
v___x_1214_ = lean_box(0);
v_isShared_1215_ = v_isSharedCheck_1219_;
goto v_resetjp_1213_;
}
v_resetjp_1213_:
{
lean_object* v___x_1217_; 
if (v_isShared_1215_ == 0)
{
lean_ctor_set(v___x_1214_, 2, v_path_1206_);
v___x_1217_ = v___x_1214_;
goto v_reusejp_1216_;
}
else
{
lean_object* v_reuseFailAlloc_1218_; 
v_reuseFailAlloc_1218_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1218_, 0, v_name_1208_);
lean_ctor_set(v_reuseFailAlloc_1218_, 1, v_scope_1209_);
lean_ctor_set(v_reuseFailAlloc_1218_, 2, v_path_1206_);
lean_ctor_set(v_reuseFailAlloc_1218_, 3, v_manifestFile_x3f_1211_);
lean_ctor_set(v_reuseFailAlloc_1218_, 4, v_src_1212_);
lean_ctor_set_uint8(v_reuseFailAlloc_1218_, sizeof(void*)*5, v_inherited_1210_);
v___x_1217_ = v_reuseFailAlloc_1218_;
goto v_reusejp_1216_;
}
v_reusejp_1216_:
{
return v___x_1217_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_PackageEntry_setManifestFile(lean_object* v_path_x3f_1221_, lean_object* v_entry_1222_){
_start:
{
lean_object* v_name_1223_; lean_object* v_scope_1224_; uint8_t v_inherited_1225_; lean_object* v_configFile_1226_; lean_object* v_src_1227_; lean_object* v___x_1229_; uint8_t v_isShared_1230_; uint8_t v_isSharedCheck_1234_; 
v_name_1223_ = lean_ctor_get(v_entry_1222_, 0);
v_scope_1224_ = lean_ctor_get(v_entry_1222_, 1);
v_inherited_1225_ = lean_ctor_get_uint8(v_entry_1222_, sizeof(void*)*5);
v_configFile_1226_ = lean_ctor_get(v_entry_1222_, 2);
v_src_1227_ = lean_ctor_get(v_entry_1222_, 4);
v_isSharedCheck_1234_ = !lean_is_exclusive(v_entry_1222_);
if (v_isSharedCheck_1234_ == 0)
{
lean_object* v_unused_1235_; 
v_unused_1235_ = lean_ctor_get(v_entry_1222_, 3);
lean_dec(v_unused_1235_);
v___x_1229_ = v_entry_1222_;
v_isShared_1230_ = v_isSharedCheck_1234_;
goto v_resetjp_1228_;
}
else
{
lean_inc(v_src_1227_);
lean_inc(v_configFile_1226_);
lean_inc(v_scope_1224_);
lean_inc(v_name_1223_);
lean_dec(v_entry_1222_);
v___x_1229_ = lean_box(0);
v_isShared_1230_ = v_isSharedCheck_1234_;
goto v_resetjp_1228_;
}
v_resetjp_1228_:
{
lean_object* v___x_1232_; 
if (v_isShared_1230_ == 0)
{
lean_ctor_set(v___x_1229_, 3, v_path_x3f_1221_);
v___x_1232_ = v___x_1229_;
goto v_reusejp_1231_;
}
else
{
lean_object* v_reuseFailAlloc_1233_; 
v_reuseFailAlloc_1233_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1233_, 0, v_name_1223_);
lean_ctor_set(v_reuseFailAlloc_1233_, 1, v_scope_1224_);
lean_ctor_set(v_reuseFailAlloc_1233_, 2, v_configFile_1226_);
lean_ctor_set(v_reuseFailAlloc_1233_, 3, v_path_x3f_1221_);
lean_ctor_set(v_reuseFailAlloc_1233_, 4, v_src_1227_);
lean_ctor_set_uint8(v_reuseFailAlloc_1233_, sizeof(void*)*5, v_inherited_1225_);
v___x_1232_ = v_reuseFailAlloc_1233_;
goto v_reusejp_1231_;
}
v_reusejp_1231_:
{
return v___x_1232_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_PackageEntry_inDirectory(lean_object* v_pkgDir_1236_, lean_object* v_entry_1237_){
_start:
{
lean_object* v_src_1238_; 
v_src_1238_ = lean_ctor_get(v_entry_1237_, 4);
lean_inc_ref(v_src_1238_);
if (lean_ptr_tag(v_src_1238_) == 0)
{
uint8_t v_copy_1239_; 
v_copy_1239_ = lean_ctor_get_uint8(v_src_1238_, sizeof(void*)*1);
if (v_copy_1239_ == 0)
{
lean_object* v_name_1240_; lean_object* v_scope_1241_; uint8_t v_inherited_1242_; lean_object* v_configFile_1243_; lean_object* v_manifestFile_x3f_1244_; lean_object* v___x_1246_; uint8_t v_isShared_1247_; uint8_t v_isSharedCheck_1260_; 
v_name_1240_ = lean_ctor_get(v_entry_1237_, 0);
v_scope_1241_ = lean_ctor_get(v_entry_1237_, 1);
v_inherited_1242_ = lean_ctor_get_uint8(v_entry_1237_, sizeof(void*)*5);
v_configFile_1243_ = lean_ctor_get(v_entry_1237_, 2);
v_manifestFile_x3f_1244_ = lean_ctor_get(v_entry_1237_, 3);
v_isSharedCheck_1260_ = !lean_is_exclusive(v_entry_1237_);
if (v_isSharedCheck_1260_ == 0)
{
lean_object* v_unused_1261_; 
v_unused_1261_ = lean_ctor_get(v_entry_1237_, 4);
lean_dec(v_unused_1261_);
v___x_1246_ = v_entry_1237_;
v_isShared_1247_ = v_isSharedCheck_1260_;
goto v_resetjp_1245_;
}
else
{
lean_inc(v_manifestFile_x3f_1244_);
lean_inc(v_configFile_1243_);
lean_inc(v_scope_1241_);
lean_inc(v_name_1240_);
lean_dec(v_entry_1237_);
v___x_1246_ = lean_box(0);
v_isShared_1247_ = v_isSharedCheck_1260_;
goto v_resetjp_1245_;
}
v_resetjp_1245_:
{
lean_object* v_dir_1248_; lean_object* v___x_1250_; uint8_t v_isShared_1251_; uint8_t v_isSharedCheck_1259_; 
v_dir_1248_ = lean_ctor_get(v_src_1238_, 0);
v_isSharedCheck_1259_ = !lean_is_exclusive(v_src_1238_);
if (v_isSharedCheck_1259_ == 0)
{
v___x_1250_ = v_src_1238_;
v_isShared_1251_ = v_isSharedCheck_1259_;
goto v_resetjp_1249_;
}
else
{
lean_inc(v_dir_1248_);
lean_dec(v_src_1238_);
v___x_1250_ = lean_box(0);
v_isShared_1251_ = v_isSharedCheck_1259_;
goto v_resetjp_1249_;
}
v_resetjp_1249_:
{
lean_object* v___x_1252_; lean_object* v___x_1254_; 
v___x_1252_ = l_Lake_joinRelative(v_pkgDir_1236_, v_dir_1248_);
if (v_isShared_1251_ == 0)
{
lean_ctor_set(v___x_1250_, 0, v___x_1252_);
v___x_1254_ = v___x_1250_;
goto v_reusejp_1253_;
}
else
{
lean_object* v_reuseFailAlloc_1258_; 
v_reuseFailAlloc_1258_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1258_, 0, v___x_1252_);
lean_ctor_set_uint8(v_reuseFailAlloc_1258_, sizeof(void*)*1, v_copy_1239_);
v___x_1254_ = v_reuseFailAlloc_1258_;
goto v_reusejp_1253_;
}
v_reusejp_1253_:
{
lean_object* v___x_1256_; 
if (v_isShared_1247_ == 0)
{
lean_ctor_set(v___x_1246_, 4, v___x_1254_);
v___x_1256_ = v___x_1246_;
goto v_reusejp_1255_;
}
else
{
lean_object* v_reuseFailAlloc_1257_; 
v_reuseFailAlloc_1257_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1257_, 0, v_name_1240_);
lean_ctor_set(v_reuseFailAlloc_1257_, 1, v_scope_1241_);
lean_ctor_set(v_reuseFailAlloc_1257_, 2, v_configFile_1243_);
lean_ctor_set(v_reuseFailAlloc_1257_, 3, v_manifestFile_x3f_1244_);
lean_ctor_set(v_reuseFailAlloc_1257_, 4, v___x_1254_);
lean_ctor_set_uint8(v_reuseFailAlloc_1257_, sizeof(void*)*5, v_inherited_1242_);
v___x_1256_ = v_reuseFailAlloc_1257_;
goto v_reusejp_1255_;
}
v_reusejp_1255_:
{
return v___x_1256_;
}
}
}
}
}
else
{
lean_dec_ref_known(v_src_1238_, 1);
lean_dec_ref(v_pkgDir_1236_);
return v_entry_1237_;
}
}
else
{
lean_dec_ref(v_src_1238_);
lean_dec_ref(v_pkgDir_1236_);
return v_entry_1237_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Manifest_0__Lake_PackageEntry_ofV6(lean_object* v_x_1262_){
_start:
{
if (lean_ptr_tag(v_x_1262_) == 0)
{
lean_object* v_name_1263_; uint8_t v_inherited_1264_; lean_object* v_dir_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; uint8_t v___x_1269_; lean_object* v___x_1270_; lean_object* v___x_1271_; 
v_name_1263_ = lean_ctor_get(v_x_1262_, 0);
v_inherited_1264_ = lean_ctor_get_uint8(v_x_1262_, sizeof(void*)*3);
v_dir_1265_ = lean_ctor_get(v_x_1262_, 2);
v___x_1266_ = ((lean_object*)(l_Lake_Manifest_version___closed__1));
v___x_1267_ = l_Lake_defaultConfigFile;
v___x_1268_ = lean_box(0);
v___x_1269_ = 0;
lean_inc_ref(v_dir_1265_);
v___x_1270_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1270_, 0, v_dir_1265_);
lean_ctor_set_uint8(v___x_1270_, sizeof(void*)*1, v___x_1269_);
lean_inc(v_name_1263_);
v___x_1271_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_1271_, 0, v_name_1263_);
lean_ctor_set(v___x_1271_, 1, v___x_1266_);
lean_ctor_set(v___x_1271_, 2, v___x_1267_);
lean_ctor_set(v___x_1271_, 3, v___x_1268_);
lean_ctor_set(v___x_1271_, 4, v___x_1270_);
lean_ctor_set_uint8(v___x_1271_, sizeof(void*)*5, v_inherited_1264_);
return v___x_1271_;
}
else
{
lean_object* v_name_1272_; uint8_t v_inherited_1273_; lean_object* v_url_1274_; lean_object* v_rev_1275_; lean_object* v_inputRev_x3f_1276_; lean_object* v_subDir_x3f_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; 
v_name_1272_ = lean_ctor_get(v_x_1262_, 0);
v_inherited_1273_ = lean_ctor_get_uint8(v_x_1262_, sizeof(void*)*6);
v_url_1274_ = lean_ctor_get(v_x_1262_, 2);
v_rev_1275_ = lean_ctor_get(v_x_1262_, 3);
v_inputRev_x3f_1276_ = lean_ctor_get(v_x_1262_, 4);
v_subDir_x3f_1277_ = lean_ctor_get(v_x_1262_, 5);
v___x_1278_ = ((lean_object*)(l_Lake_Manifest_version___closed__1));
v___x_1279_ = l_Lake_defaultConfigFile;
v___x_1280_ = lean_box(0);
lean_inc(v_subDir_x3f_1277_);
lean_inc(v_inputRev_x3f_1276_);
lean_inc_ref(v_rev_1275_);
lean_inc_ref(v_url_1274_);
v___x_1281_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_1281_, 0, v_url_1274_);
lean_ctor_set(v___x_1281_, 1, v_rev_1275_);
lean_ctor_set(v___x_1281_, 2, v_inputRev_x3f_1276_);
lean_ctor_set(v___x_1281_, 3, v_subDir_x3f_1277_);
lean_inc(v_name_1272_);
v___x_1282_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_1282_, 0, v_name_1272_);
lean_ctor_set(v___x_1282_, 1, v___x_1278_);
lean_ctor_set(v___x_1282_, 2, v___x_1279_);
lean_ctor_set(v___x_1282_, 3, v___x_1280_);
lean_ctor_set(v___x_1282_, 4, v___x_1281_);
lean_ctor_set_uint8(v___x_1282_, sizeof(void*)*5, v_inherited_1273_);
return v___x_1282_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Manifest_0__Lake_PackageEntry_ofV6___boxed(lean_object* v_x_1283_){
_start:
{
lean_object* v_res_1284_; 
v_res_1284_ = l___private_Lake_Load_Manifest_0__Lake_PackageEntry_ofV6(v_x_1283_);
lean_dec_ref(v_x_1283_);
return v_res_1284_;
}
}
LEAN_EXPORT lean_object* l_Lake_Manifest_addPackage(lean_object* v_entry_1285_, lean_object* v_self_1286_){
_start:
{
lean_object* v_name_1287_; lean_object* v_lakeDir_1288_; uint8_t v_fixedToolchain_1289_; lean_object* v_packagesDir_x3f_1290_; lean_object* v_packages_1291_; lean_object* v___x_1293_; uint8_t v_isShared_1294_; uint8_t v_isSharedCheck_1299_; 
v_name_1287_ = lean_ctor_get(v_self_1286_, 0);
v_lakeDir_1288_ = lean_ctor_get(v_self_1286_, 1);
v_fixedToolchain_1289_ = lean_ctor_get_uint8(v_self_1286_, sizeof(void*)*4);
v_packagesDir_x3f_1290_ = lean_ctor_get(v_self_1286_, 2);
v_packages_1291_ = lean_ctor_get(v_self_1286_, 3);
v_isSharedCheck_1299_ = !lean_is_exclusive(v_self_1286_);
if (v_isSharedCheck_1299_ == 0)
{
v___x_1293_ = v_self_1286_;
v_isShared_1294_ = v_isSharedCheck_1299_;
goto v_resetjp_1292_;
}
else
{
lean_inc(v_packages_1291_);
lean_inc(v_packagesDir_x3f_1290_);
lean_inc(v_lakeDir_1288_);
lean_inc(v_name_1287_);
lean_dec(v_self_1286_);
v___x_1293_ = lean_box(0);
v_isShared_1294_ = v_isSharedCheck_1299_;
goto v_resetjp_1292_;
}
v_resetjp_1292_:
{
lean_object* v___x_1295_; lean_object* v___x_1297_; 
v___x_1295_ = lean_array_push(v_packages_1291_, v_entry_1285_);
if (v_isShared_1294_ == 0)
{
lean_ctor_set(v___x_1293_, 3, v___x_1295_);
v___x_1297_ = v___x_1293_;
goto v_reusejp_1296_;
}
else
{
lean_object* v_reuseFailAlloc_1298_; 
v_reuseFailAlloc_1298_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_1298_, 0, v_name_1287_);
lean_ctor_set(v_reuseFailAlloc_1298_, 1, v_lakeDir_1288_);
lean_ctor_set(v_reuseFailAlloc_1298_, 2, v_packagesDir_x3f_1290_);
lean_ctor_set(v_reuseFailAlloc_1298_, 3, v___x_1295_);
lean_ctor_set_uint8(v_reuseFailAlloc_1298_, sizeof(void*)*4, v_fixedToolchain_1289_);
v___x_1297_ = v_reuseFailAlloc_1298_;
goto v_reusejp_1296_;
}
v_reusejp_1296_:
{
return v___x_1297_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_Manifest_toJson_spec__0_spec__0(size_t v_sz_1300_, size_t v_i_1301_, lean_object* v_bs_1302_){
_start:
{
uint8_t v___x_1303_; 
v___x_1303_ = lean_usize_dec_lt(v_i_1301_, v_sz_1300_);
if (v___x_1303_ == 0)
{
return v_bs_1302_;
}
else
{
lean_object* v_v_1304_; lean_object* v___x_1305_; lean_object* v_bs_x27_1306_; lean_object* v___x_1307_; size_t v___x_1308_; size_t v___x_1309_; lean_object* v___x_1310_; 
v_v_1304_ = lean_array_uget(v_bs_1302_, v_i_1301_);
v___x_1305_ = lean_unsigned_to_nat(0u);
v_bs_x27_1306_ = lean_array_uset(v_bs_1302_, v_i_1301_, v___x_1305_);
v___x_1307_ = l_Lake_PackageEntry_toJson(v_v_1304_);
v___x_1308_ = ((size_t)1ULL);
v___x_1309_ = lean_usize_add(v_i_1301_, v___x_1308_);
v___x_1310_ = lean_array_uset(v_bs_x27_1306_, v_i_1301_, v___x_1307_);
v_i_1301_ = v___x_1309_;
v_bs_1302_ = v___x_1310_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_Manifest_toJson_spec__0_spec__0___boxed(lean_object* v_sz_1312_, lean_object* v_i_1313_, lean_object* v_bs_1314_){
_start:
{
size_t v_sz_boxed_1315_; size_t v_i_boxed_1316_; lean_object* v_res_1317_; 
v_sz_boxed_1315_ = lean_unbox_usize(v_sz_1312_);
lean_dec(v_sz_1312_);
v_i_boxed_1316_ = lean_unbox_usize(v_i_1313_);
lean_dec(v_i_1313_);
v_res_1317_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_Manifest_toJson_spec__0_spec__0(v_sz_boxed_1315_, v_i_boxed_1316_, v_bs_1314_);
return v_res_1317_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lake_Manifest_toJson_spec__0(lean_object* v_a_1318_){
_start:
{
size_t v_sz_1319_; size_t v___x_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; 
v_sz_1319_ = lean_array_size(v_a_1318_);
v___x_1320_ = ((size_t)0ULL);
v___x_1321_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_Manifest_toJson_spec__0_spec__0(v_sz_1319_, v___x_1320_, v_a_1318_);
v___x_1322_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1322_, 0, v___x_1321_);
return v___x_1322_;
}
}
static lean_object* _init_l_Lake_Manifest_toJson___closed__1(void){
_start:
{
lean_object* v___x_1324_; lean_object* v___x_1325_; 
v___x_1324_ = ((lean_object*)(l_Lake_Manifest_version___closed__2));
v___x_1325_ = l_Lake_StdVer_toString(v___x_1324_);
return v___x_1325_;
}
}
static lean_object* _init_l_Lake_Manifest_toJson___closed__2(void){
_start:
{
lean_object* v___x_1326_; lean_object* v___x_1327_; 
v___x_1326_ = lean_obj_once(&l_Lake_Manifest_toJson___closed__1, &l_Lake_Manifest_toJson___closed__1_once, _init_l_Lake_Manifest_toJson___closed__1);
v___x_1327_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1327_, 0, v___x_1326_);
return v___x_1327_;
}
}
static lean_object* _init_l_Lake_Manifest_toJson___closed__3(void){
_start:
{
lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; 
v___x_1328_ = lean_obj_once(&l_Lake_Manifest_toJson___closed__2, &l_Lake_Manifest_toJson___closed__2_once, _init_l_Lake_Manifest_toJson___closed__2);
v___x_1329_ = ((lean_object*)(l_Lake_Manifest_toJson___closed__0));
v___x_1330_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1330_, 0, v___x_1329_);
lean_ctor_set(v___x_1330_, 1, v___x_1328_);
return v___x_1330_;
}
}
LEAN_EXPORT lean_object* l_Lake_Manifest_toJson(lean_object* v_self_1335_){
_start:
{
lean_object* v_name_1336_; lean_object* v_lakeDir_1337_; uint8_t v_fixedToolchain_1338_; lean_object* v_packagesDir_x3f_1339_; lean_object* v_packages_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; lean_object* v___x_1345_; uint8_t v___x_1346_; lean_object* v___x_1347_; lean_object* v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; lean_object* v___x_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; lean_object* v___x_1365_; lean_object* v___x_1366_; lean_object* v___x_1367_; 
v_name_1336_ = lean_ctor_get(v_self_1335_, 0);
lean_inc(v_name_1336_);
v_lakeDir_1337_ = lean_ctor_get(v_self_1335_, 1);
lean_inc_ref(v_lakeDir_1337_);
v_fixedToolchain_1338_ = lean_ctor_get_uint8(v_self_1335_, sizeof(void*)*4);
v_packagesDir_x3f_1339_ = lean_ctor_get(v_self_1335_, 2);
lean_inc(v_packagesDir_x3f_1339_);
v_packages_1340_ = lean_ctor_get(v_self_1335_, 3);
lean_inc_ref(v_packages_1340_);
lean_dec_ref(v_self_1335_);
v___x_1341_ = lean_obj_once(&l_Lake_Manifest_toJson___closed__3, &l_Lake_Manifest_toJson___closed__3_once, _init_l_Lake_Manifest_toJson___closed__3);
v___x_1342_ = ((lean_object*)(l_Lake_Manifest_toJson___closed__4));
v___x_1343_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_1343_, 0, v_fixedToolchain_1338_);
v___x_1344_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1344_, 0, v___x_1342_);
lean_ctor_set(v___x_1344_, 1, v___x_1343_);
v___x_1345_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__6));
v___x_1346_ = 1;
v___x_1347_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1336_, v___x_1346_);
v___x_1348_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1348_, 0, v___x_1347_);
v___x_1349_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1349_, 0, v___x_1345_);
lean_ctor_set(v___x_1349_, 1, v___x_1348_);
v___x_1350_ = ((lean_object*)(l_Lake_Manifest_toJson___closed__5));
v___x_1351_ = l_Lake_mkRelPathString(v_lakeDir_1337_);
v___x_1352_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1352_, 0, v___x_1351_);
v___x_1353_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1353_, 0, v___x_1350_);
lean_ctor_set(v___x_1353_, 1, v___x_1352_);
v___x_1354_ = ((lean_object*)(l_Lake_Manifest_toJson___closed__6));
v___x_1355_ = l_Lean_Option_toJson___at___00__private_Lake_Load_Manifest_0__Lake_instToJsonPackageEntryV6_toJson_spec__2(v_packagesDir_x3f_1339_);
v___x_1356_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1356_, 0, v___x_1354_);
lean_ctor_set(v___x_1356_, 1, v___x_1355_);
v___x_1357_ = ((lean_object*)(l_Lake_Manifest_toJson___closed__7));
v___x_1358_ = l_Lean_Array_toJson___at___00Lake_Manifest_toJson_spec__0(v_packages_1340_);
v___x_1359_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1359_, 0, v___x_1357_);
lean_ctor_set(v___x_1359_, 1, v___x_1358_);
v___x_1360_ = lean_box(0);
v___x_1361_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1361_, 0, v___x_1359_);
lean_ctor_set(v___x_1361_, 1, v___x_1360_);
v___x_1362_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1362_, 0, v___x_1356_);
lean_ctor_set(v___x_1362_, 1, v___x_1361_);
v___x_1363_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1363_, 0, v___x_1353_);
lean_ctor_set(v___x_1363_, 1, v___x_1362_);
v___x_1364_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1364_, 0, v___x_1349_);
lean_ctor_set(v___x_1364_, 1, v___x_1363_);
v___x_1365_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1365_, 0, v___x_1344_);
lean_ctor_set(v___x_1365_, 1, v___x_1364_);
v___x_1366_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1366_, 0, v___x_1341_);
lean_ctor_set(v___x_1366_, 1, v___x_1365_);
v___x_1367_ = l_Lean_Json_mkObj(v___x_1366_);
lean_dec_ref_known(v___x_1366_, 2);
return v___x_1367_;
}
}
static lean_object* _init_l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___closed__6(void){
_start:
{
lean_object* v_natZero_1378_; lean_object* v_intZero_1379_; 
v_natZero_1378_ = lean_unsigned_to_nat(0u);
v_intZero_1379_ = lean_nat_to_int(v_natZero_1378_);
return v_intZero_1379_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion(lean_object* v_obj_1384_){
_start:
{
lean_object* v_ver_1386_; lean_object* v_ver_1395_; lean_object* v_major_1396_; lean_object* v_a_1419_; lean_object* v___x_1435_; lean_object* v___x_1436_; 
v___x_1435_ = ((lean_object*)(l_Lake_Manifest_toJson___closed__0));
v___x_1436_ = l_Lake_JsonObject_getJson_x3f(v_obj_1384_, v___x_1435_);
if (!lean_is_scalar(v___x_1436_))
{
lean_object* v_val_1441_; 
v_val_1441_ = lean_ctor_get(v___x_1436_, 0);
lean_inc(v_val_1441_);
lean_dec_ref_known(v___x_1436_, 1);
v_a_1419_ = v_val_1441_;
goto v___jp_1418_;
}
else
{
lean_object* v___x_1437_; lean_object* v___x_1438_; 
v___x_1437_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___closed__7));
v___x_1438_ = l_Lake_JsonObject_getJson_x3f(v_obj_1384_, v___x_1437_);
if (!lean_is_scalar(v___x_1438_))
{
lean_object* v_val_1440_; 
v_val_1440_ = lean_ctor_get(v___x_1438_, 0);
lean_inc(v_val_1440_);
lean_dec_ref_known(v___x_1438_, 1);
v_a_1419_ = v_val_1440_;
goto v___jp_1418_;
}
else
{
lean_object* v___x_1439_; 
v___x_1439_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___closed__9));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1439_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1439_);
lean_dec_ref(v___x_1439_);
return _res;
}
}
v___jp_1385_:
{
lean_object* v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; lean_object* v___x_1392_; uint8_t v_tag_1393_; 
v___x_1387_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___closed__0));
v___x_1388_ = lean_unsigned_to_nat(80u);
v___x_1389_ = l_Lean_Json_pretty(v_ver_1386_, v___x_1388_);
v___x_1390_ = lean_string_append(v___x_1387_, v___x_1389_);
lean_dec_ref(v___x_1389_);
v___x_1391_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___closed__1));
v___x_1392_ = lean_string_append(v___x_1390_, v___x_1391_);
v_tag_1393_ = 0;
struct lean_results_1 _res = {v___x_1392_, v_tag_1393_};
return _res;
}
v___jp_1394_:
{
lean_object* v___x_1397_; uint8_t v___x_1398_; 
v___x_1397_ = lean_unsigned_to_nat(1u);
v___x_1398_ = lean_nat_dec_lt(v___x_1397_, v_major_1396_);
lean_dec(v_major_1396_);
if (v___x_1398_ == 0)
{
lean_object* v___x_1399_; uint8_t v___x_1400_; 
v___x_1399_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___closed__2));
v___x_1400_ = l_Lake_instOrdSemVerCore_ord(v_ver_1395_, v___x_1399_);
if (v___x_1400_ == 0)
{
lean_object* v___x_1401_; lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; uint8_t v_tag_1406_; 
v___x_1401_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___closed__3));
v___x_1402_ = l_Lake_SemVerCore_toString(v_ver_1395_);
lean_dec_ref(v_ver_1395_);
v___x_1403_ = lean_string_append(v___x_1401_, v___x_1402_);
lean_dec_ref(v___x_1402_);
v___x_1404_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__0_spec__0___closed__2));
v___x_1405_ = lean_string_append(v___x_1403_, v___x_1404_);
v_tag_1406_ = 0;
struct lean_results_1 _res = {v___x_1405_, v_tag_1406_};
return _res;
}
else
{
uint8_t v_tag_1407_; 
v_tag_1407_ = 1;
struct lean_results_1 _res = {v_ver_1395_, v_tag_1407_};
return _res;
}
}
else
{
lean_object* v___x_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; lean_object* v___x_1412_; lean_object* v___x_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; lean_object* v___x_1416_; uint8_t v_tag_1417_; 
v___x_1408_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___closed__4));
v___x_1409_ = l_Lake_SemVerCore_toString(v_ver_1395_);
lean_dec_ref(v_ver_1395_);
v___x_1410_ = lean_string_append(v___x_1408_, v___x_1409_);
lean_dec_ref(v___x_1409_);
v___x_1411_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___closed__5));
v___x_1412_ = lean_string_append(v___x_1410_, v___x_1411_);
v___x_1413_ = lean_obj_once(&l_Lake_Manifest_toJson___closed__1, &l_Lake_Manifest_toJson___closed__1_once, _init_l_Lake_Manifest_toJson___closed__1);
v___x_1414_ = lean_string_append(v___x_1412_, v___x_1413_);
v___x_1415_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___closed__1));
v___x_1416_ = lean_string_append(v___x_1414_, v___x_1415_);
v_tag_1417_ = 0;
struct lean_results_1 _res = {v___x_1416_, v_tag_1417_};
return _res;
}
}
v___jp_1418_:
{
switch(lean_obj_tag(v_a_1419_))
{
case 2:
{
lean_object* v_n_1420_; lean_object* v_mantissa_1421_; lean_object* v_exponent_1422_; lean_object* v_natZero_1423_; lean_object* v_intZero_1424_; uint8_t v_isNeg_1425_; 
v_n_1420_ = lean_ctor_get(v_a_1419_, 0);
v_mantissa_1421_ = lean_ctor_get(v_n_1420_, 0);
v_exponent_1422_ = lean_ctor_get(v_n_1420_, 1);
v_natZero_1423_ = lean_unsigned_to_nat(0u);
v_intZero_1424_ = lean_obj_once(&l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___closed__6, &l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___closed__6_once, _init_l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___closed__6);
v_isNeg_1425_ = lean_int_dec_lt(v_mantissa_1421_, v_intZero_1424_);
if (v_isNeg_1425_ == 0)
{
uint8_t v___x_1426_; 
v___x_1426_ = lean_nat_dec_eq(v_exponent_1422_, v_natZero_1423_);
if (v___x_1426_ == 0)
{
v_ver_1386_ = v_a_1419_;
goto v___jp_1385_;
}
else
{
lean_object* v_a_1427_; lean_object* v___x_1428_; 
lean_inc(v_mantissa_1421_);
lean_dec_ref_known(v_a_1419_, 1);
v_a_1427_ = lean_nat_abs(v_mantissa_1421_);
lean_dec(v_mantissa_1421_);
v___x_1428_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1428_, 0, v_natZero_1423_);
lean_ctor_set(v___x_1428_, 1, v_a_1427_);
lean_ctor_set(v___x_1428_, 2, v_natZero_1423_);
v_ver_1395_ = v___x_1428_;
v_major_1396_ = v_natZero_1423_;
goto v___jp_1394_;
}
}
else
{
v_ver_1386_ = v_a_1419_;
goto v___jp_1385_;
}
}
case 3:
{
lean_object* v_s_1429_; lean_object* v___y_1430_; uint8_t v___y_1431_; 
v_s_1429_ = lean_ctor_get(v_a_1419_, 0);
lean_inc_ref(v_s_1429_);
lean_dec_ref_known(v_a_1419_, 1);
{
struct lean_results_1 _res = l_Lake_StdVer_parse(v_s_1429_);
v___y_1430_ = _res.v0;
v___y_1431_ = _res.v1;
}
if (v___y_1431_ == 0)
{
uint8_t v_tag_1432_; 
v_tag_1432_ = 0;
struct lean_results_1 _res = {v___y_1430_, v_tag_1432_};
return _res;
}
else
{
lean_object* v_toSemVerCore_1433_; lean_object* v_major_1434_; 
v_toSemVerCore_1433_ = lean_ctor_get(v___y_1430_, 0);
lean_inc_ref(v_toSemVerCore_1433_);
lean_dec(v___y_1430_);
v_major_1434_ = lean_ctor_get(v_toSemVerCore_1433_, 0);
lean_inc(v_major_1434_);
v_ver_1395_ = v_toSemVerCore_1433_;
v_major_1396_ = v_major_1434_;
goto v___jp_1394_;
}
}
default: 
{
v_ver_1386_ = v_a_1419_;
goto v___jp_1385_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___boxed(lean_object* v_obj_1442_){
_start:
{
lean_object* v_res_1443_; 
{
struct lean_results_1 _res = l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion(v_obj_1442_);
v_res_1443_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1443_, 0, _res.v0);
}
lean_dec(v_obj_1442_);
return v_res_1443_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__2_spec__3_spec__5(size_t v_sz_1444_, size_t v_i_1445_, lean_object* v_bs_1446_){
_start:
{
uint8_t v___x_1447_; 
v___x_1447_ = lean_usize_dec_lt(v_i_1445_, v_sz_1444_);
if (v___x_1447_ == 0)
{
uint8_t v_tag_1448_; 
v_tag_1448_ = 1;
struct lean_results_1 _res = {v_bs_1446_, v_tag_1448_};
return _res;
}
else
{
lean_object* v_v_1449_; lean_object* v___y_1450_; uint8_t v___y_1451_; 
v_v_1449_ = lean_array_uget_borrowed(v_bs_1446_, v_i_1445_);
lean_inc(v_v_1449_);
{
struct lean_results_1 _res = l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson(v_v_1449_);
v___y_1450_ = _res.v0;
v___y_1451_ = _res.v1;
}
if (v___y_1451_ == 0)
{
uint8_t v_tag_1452_; 
lean_dec_ref(v_bs_1446_);
v_tag_1452_ = 0;
struct lean_results_1 _res = {v___y_1450_, v_tag_1452_};
return _res;
}
else
{
lean_object* v___x_1453_; lean_object* v_bs_x27_1454_; size_t v___x_1455_; size_t v___x_1456_; lean_object* v___x_1457_; 
v___x_1453_ = lean_unsigned_to_nat(0u);
v_bs_x27_1454_ = lean_array_uset(v_bs_1446_, v_i_1445_, v___x_1453_);
v___x_1455_ = ((size_t)1ULL);
v___x_1456_ = lean_usize_add(v_i_1445_, v___x_1455_);
v___x_1457_ = lean_array_uset(v_bs_x27_1454_, v_i_1445_, v___y_1450_);
v_i_1445_ = v___x_1456_;
v_bs_1446_ = v___x_1457_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__2_spec__3_spec__5___boxed(lean_object* v_sz_1460_, lean_object* v_i_1461_, lean_object* v_bs_1462_){
_start:
{
size_t v_sz_boxed_1463_; size_t v_i_boxed_1464_; lean_object* v_res_1465_; 
v_sz_boxed_1463_ = lean_unbox_usize(v_sz_1460_);
lean_dec(v_sz_1460_);
v_i_boxed_1464_ = lean_unbox_usize(v_i_1461_);
lean_dec(v_i_1461_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__2_spec__3_spec__5(v_sz_boxed_1463_, v_i_boxed_1464_, v_bs_1462_);
v_res_1465_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1465_, 0, _res.v0);
}
return v_res_1465_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__2_spec__3(lean_object* v_x_1467_){
_start:
{
if (lean_obj_tag(v_x_1467_) == 4)
{
lean_object* v_elems_1468_; size_t v_sz_1469_; size_t v___x_1470_; 
v_elems_1468_ = lean_ctor_get(v_x_1467_, 0);
lean_inc_ref(v_elems_1468_);
lean_dec_ref_known(v_x_1467_, 1);
v_sz_1469_ = lean_array_size(v_elems_1468_);
v___x_1470_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__2_spec__3_spec__5(v_sz_1469_, v___x_1470_, v_elems_1468_);
}
else
{
lean_object* v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; uint8_t v_tag_1479_; 
v___x_1473_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__2_spec__3___closed__0));
v___x_1474_ = lean_unsigned_to_nat(80u);
v___x_1475_ = l_Lean_Json_pretty(v_x_1467_, v___x_1474_);
v___x_1476_ = lean_string_append(v___x_1473_, v___x_1475_);
lean_dec_ref(v___x_1475_);
v___x_1477_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__0_spec__0___closed__2));
v___x_1478_ = lean_string_append(v___x_1476_, v___x_1477_);
v_tag_1479_ = 0;
struct lean_results_1 _res = {v___x_1478_, v_tag_1479_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__2_spec__3___boxed(lean_object* v_x_1480_){
_start:
{
lean_object* v_res_1481_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__2_spec__3(v_x_1480_);
v_res_1481_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1481_, 0, _res.v0);
}
return v_res_1481_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__2(lean_object* v_x_1484_){
_start:
{
if (lean_obj_tag(v_x_1484_) == 0)
{
lean_object* v___x_1485_; 
v___x_1485_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__2___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1485_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1485_);
lean_dec_ref(v___x_1485_);
return _res;
}
else
{
lean_object* v___y_1486_; uint8_t v___y_1487_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__2_spec__3(v_x_1484_);
v___y_1486_ = _res.v0;
v___y_1487_ = _res.v1;
}
if (v___y_1487_ == 0)
{
uint8_t v_tag_1488_; 
v_tag_1488_ = 0;
struct lean_results_1 _res = {v___y_1486_, v_tag_1488_};
return _res;
}
else
{
lean_object* v___x_1489_; uint8_t v_tag_1490_; 
v___x_1489_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1489_, 0, v___y_1486_);
v_tag_1490_ = 1;
struct lean_results_1 _res = {v___x_1489_, v_tag_1490_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__2___boxed(lean_object* v_x_1491_){
_start:
{
lean_object* v_res_1492_; 
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__2(v_x_1491_);
v_res_1492_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1492_, 0, _res.v0);
}
return v_res_1492_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__1_spec__1_spec__2(size_t v_sz_1493_, size_t v_i_1494_, lean_object* v_bs_1495_){
_start:
{
uint8_t v___x_1496_; 
v___x_1496_ = lean_usize_dec_lt(v_i_1494_, v_sz_1493_);
if (v___x_1496_ == 0)
{
uint8_t v_tag_1497_; 
v_tag_1497_ = 1;
struct lean_results_1 _res = {v_bs_1495_, v_tag_1497_};
return _res;
}
else
{
lean_object* v_v_1498_; lean_object* v___y_1499_; uint8_t v___y_1500_; 
v_v_1498_ = lean_array_uget_borrowed(v_bs_1495_, v_i_1494_);
{
struct lean_results_1 _res = l_Lake_PackageEntry_fromJson_x3f(v_v_1498_);
v___y_1499_ = _res.v0;
v___y_1500_ = _res.v1;
}
if (v___y_1500_ == 0)
{
uint8_t v_tag_1501_; 
lean_dec_ref(v_bs_1495_);
v_tag_1501_ = 0;
struct lean_results_1 _res = {v___y_1499_, v_tag_1501_};
return _res;
}
else
{
lean_object* v___x_1502_; lean_object* v_bs_x27_1503_; size_t v___x_1504_; size_t v___x_1505_; lean_object* v___x_1506_; 
v___x_1502_ = lean_unsigned_to_nat(0u);
v_bs_x27_1503_ = lean_array_uset(v_bs_1495_, v_i_1494_, v___x_1502_);
v___x_1504_ = ((size_t)1ULL);
v___x_1505_ = lean_usize_add(v_i_1494_, v___x_1504_);
v___x_1506_ = lean_array_uset(v_bs_x27_1503_, v_i_1494_, v___y_1499_);
v_i_1494_ = v___x_1505_;
v_bs_1495_ = v___x_1506_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__1_spec__1_spec__2___boxed(lean_object* v_sz_1509_, lean_object* v_i_1510_, lean_object* v_bs_1511_){
_start:
{
size_t v_sz_boxed_1512_; size_t v_i_boxed_1513_; lean_object* v_res_1514_; 
v_sz_boxed_1512_ = lean_unbox_usize(v_sz_1509_);
lean_dec(v_sz_1509_);
v_i_boxed_1513_ = lean_unbox_usize(v_i_1510_);
lean_dec(v_i_1510_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__1_spec__1_spec__2(v_sz_boxed_1512_, v_i_boxed_1513_, v_bs_1511_);
v_res_1514_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1514_, 0, _res.v0);
}
return v_res_1514_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__1_spec__1(lean_object* v_x_1515_){
_start:
{
if (lean_obj_tag(v_x_1515_) == 4)
{
lean_object* v_elems_1516_; size_t v_sz_1517_; size_t v___x_1518_; 
v_elems_1516_ = lean_ctor_get(v_x_1515_, 0);
lean_inc_ref(v_elems_1516_);
lean_dec_ref_known(v_x_1515_, 1);
v_sz_1517_ = lean_array_size(v_elems_1516_);
v___x_1518_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__1_spec__1_spec__2(v_sz_1517_, v___x_1518_, v_elems_1516_);
}
else
{
lean_object* v___x_1521_; lean_object* v___x_1522_; lean_object* v___x_1523_; lean_object* v___x_1524_; lean_object* v___x_1525_; lean_object* v___x_1526_; uint8_t v_tag_1527_; 
v___x_1521_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__2_spec__3___closed__0));
v___x_1522_ = lean_unsigned_to_nat(80u);
v___x_1523_ = l_Lean_Json_pretty(v_x_1515_, v___x_1522_);
v___x_1524_ = lean_string_append(v___x_1521_, v___x_1523_);
lean_dec_ref(v___x_1523_);
v___x_1525_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__0_spec__0___closed__2));
v___x_1526_ = lean_string_append(v___x_1524_, v___x_1525_);
v_tag_1527_ = 0;
struct lean_results_1 _res = {v___x_1526_, v_tag_1527_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__1_spec__1___boxed(lean_object* v_x_1528_){
_start:
{
lean_object* v_res_1529_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__1_spec__1(v_x_1528_);
v_res_1529_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1529_, 0, _res.v0);
}
return v_res_1529_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__1(lean_object* v_x_1532_){
_start:
{
if (lean_obj_tag(v_x_1532_) == 0)
{
lean_object* v___x_1533_; 
v___x_1533_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__1___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1533_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1533_);
lean_dec_ref(v___x_1533_);
return _res;
}
else
{
lean_object* v___y_1534_; uint8_t v___y_1535_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__1_spec__1(v_x_1532_);
v___y_1534_ = _res.v0;
v___y_1535_ = _res.v1;
}
if (v___y_1535_ == 0)
{
uint8_t v_tag_1536_; 
v_tag_1536_ = 0;
struct lean_results_1 _res = {v___y_1534_, v_tag_1536_};
return _res;
}
else
{
lean_object* v___x_1537_; uint8_t v_tag_1538_; 
v___x_1537_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1537_, 0, v___y_1534_);
v_tag_1538_ = 1;
struct lean_results_1 _res = {v___x_1537_, v_tag_1538_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__1___boxed(lean_object* v_x_1539_){
_start:
{
lean_object* v_res_1540_; 
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__1(v_x_1539_);
v_res_1540_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1540_, 0, _res.v0);
}
return v_res_1540_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__0(size_t v_sz_1541_, size_t v_i_1542_, lean_object* v_bs_1543_){
_start:
{
uint8_t v___x_1544_; 
v___x_1544_ = lean_usize_dec_lt(v_i_1542_, v_sz_1541_);
if (v___x_1544_ == 0)
{
return v_bs_1543_;
}
else
{
lean_object* v_v_1545_; lean_object* v___x_1546_; lean_object* v_bs_x27_1547_; lean_object* v___x_1548_; size_t v___x_1549_; size_t v___x_1550_; lean_object* v___x_1551_; 
v_v_1545_ = lean_array_uget(v_bs_1543_, v_i_1542_);
v___x_1546_ = lean_unsigned_to_nat(0u);
v_bs_x27_1547_ = lean_array_uset(v_bs_1543_, v_i_1542_, v___x_1546_);
v___x_1548_ = l___private_Lake_Load_Manifest_0__Lake_PackageEntry_ofV6(v_v_1545_);
lean_dec(v_v_1545_);
v___x_1549_ = ((size_t)1ULL);
v___x_1550_ = lean_usize_add(v_i_1542_, v___x_1549_);
v___x_1551_ = lean_array_uset(v_bs_x27_1547_, v_i_1542_, v___x_1548_);
v_i_1542_ = v___x_1550_;
v_bs_1543_ = v___x_1551_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__0___boxed(lean_object* v_sz_1553_, lean_object* v_i_1554_, lean_object* v_bs_1555_){
_start:
{
size_t v_sz_boxed_1556_; size_t v_i_boxed_1557_; lean_object* v_res_1558_; 
v_sz_boxed_1556_ = lean_unbox_usize(v_sz_1553_);
lean_dec(v_sz_1553_);
v_i_boxed_1557_ = lean_unbox_usize(v_i_1554_);
lean_dec(v_i_1554_);
v_res_1558_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__0(v_sz_boxed_1556_, v_i_boxed_1557_, v_bs_1555_);
return v_res_1558_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Manifest_0__Lake_Manifest_getPackages(lean_object* v_ver_1572_, lean_object* v_obj_1573_){
_start:
{
lean_object* v_a_1588_; lean_object* v___x_1595_; uint8_t v___x_1596_; 
v___x_1595_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_Manifest_getPackages___closed__5));
v___x_1596_ = l_Lake_StdVer_compare(v_ver_1572_, v___x_1595_);
if (v___x_1596_ == 0)
{
lean_object* v___x_1597_; lean_object* v___x_1598_; 
v___x_1597_ = ((lean_object*)(l_Lake_Manifest_toJson___closed__7));
v___x_1598_ = l_Lake_JsonObject_getJson_x3f(v_obj_1573_, v___x_1597_);
if (!lean_is_scalar(v___x_1598_))
{
lean_object* v_val_1599_; lean_object* v___y_1600_; uint8_t v___y_1601_; 
v_val_1599_ = lean_ctor_get(v___x_1598_, 0);
lean_inc(v_val_1599_);
lean_dec_ref_known(v___x_1598_, 1);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__2(v_val_1599_);
v___y_1600_ = _res.v0;
v___y_1601_ = _res.v1;
}
if (v___y_1601_ == 0)
{
lean_object* v___x_1602_; lean_object* v___x_1603_; uint8_t v_tag_1604_; 
v___x_1602_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_Manifest_getPackages___closed__2));
v___x_1603_ = lean_string_append(v___x_1602_, v___y_1600_);
lean_dec(v___y_1600_);
v_tag_1604_ = 0;
struct lean_results_1 _res = {v___x_1603_, v_tag_1604_};
return _res;
}
else
{
if (!lean_is_scalar(v___y_1600_))
{
lean_object* v_val_1605_; 
v_val_1605_ = lean_ctor_get(v___y_1600_, 0);
lean_inc(v_val_1605_);
lean_dec_ref_known(v___y_1600_, 1);
v_a_1588_ = v_val_1605_;
goto v___jp_1587_;
}
else
{
goto v___jp_1593_;
}
}
}
else
{
goto v___jp_1593_;
}
}
else
{
goto v___jp_1576_;
}
v___jp_1574_:
{
lean_object* v___x_1575_; 
v___x_1575_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_Manifest_getPackages___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1575_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1575_);
lean_dec_ref(v___x_1575_);
return _res;
}
v___jp_1576_:
{
lean_object* v___x_1577_; lean_object* v___x_1578_; 
v___x_1577_ = ((lean_object*)(l_Lake_Manifest_toJson___closed__7));
v___x_1578_ = l_Lake_JsonObject_getJson_x3f(v_obj_1573_, v___x_1577_);
if (!lean_is_scalar(v___x_1578_))
{
lean_object* v_val_1579_; lean_object* v___y_1580_; uint8_t v___y_1581_; 
v_val_1579_ = lean_ctor_get(v___x_1578_, 0);
lean_inc(v_val_1579_);
lean_dec_ref_known(v___x_1578_, 1);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__1(v_val_1579_);
v___y_1580_ = _res.v0;
v___y_1581_ = _res.v1;
}
if (v___y_1581_ == 0)
{
lean_object* v___x_1582_; lean_object* v___x_1583_; uint8_t v_tag_1584_; 
v___x_1582_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_Manifest_getPackages___closed__2));
v___x_1583_ = lean_string_append(v___x_1582_, v___y_1580_);
lean_dec(v___y_1580_);
v_tag_1584_ = 0;
struct lean_results_1 _res = {v___x_1583_, v_tag_1584_};
return _res;
}
else
{
if (!lean_is_scalar(v___y_1580_))
{
lean_object* v_val_1585_; uint8_t v_tag_1586_; 
v_val_1585_ = lean_ctor_get(v___y_1580_, 0);
lean_inc(v_val_1585_);
lean_dec_ref_known(v___y_1580_, 1);
v_tag_1586_ = 1;
struct lean_results_1 _res = {v_val_1585_, v_tag_1586_};
return _res;
}
else
{
goto v___jp_1574_;
}
}
}
else
{
goto v___jp_1574_;
}
}
v___jp_1587_:
{
size_t v_sz_1589_; size_t v___x_1590_; lean_object* v___x_1591_; uint8_t v_tag_1592_; 
v_sz_1589_ = lean_array_size(v_a_1588_);
v___x_1590_ = ((size_t)0ULL);
v___x_1591_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Load_Manifest_0__Lake_Manifest_getPackages_spec__0(v_sz_1589_, v___x_1590_, v_a_1588_);
v_tag_1592_ = 1;
struct lean_results_1 _res = {v___x_1591_, v_tag_1592_};
return _res;
}
v___jp_1593_:
{
lean_object* v___x_1594_; 
v___x_1594_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_Manifest_getPackages___closed__3));
v_a_1588_ = v___x_1594_;
goto v___jp_1587_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Manifest_0__Lake_Manifest_getPackages___boxed(lean_object* v_ver_1606_, lean_object* v_obj_1607_){
_start:
{
lean_object* v_res_1608_; 
{
struct lean_results_1 _res = l___private_Lake_Load_Manifest_0__Lake_Manifest_getPackages(v_ver_1606_, v_obj_1607_);
v_res_1608_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1608_, 0, _res.v0);
}
lean_dec(v_obj_1607_);
lean_dec_ref(v_ver_1606_);
return v_res_1608_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lake_Manifest_fromJson_x3f_spec__0(lean_object* v_x_1611_){
_start:
{
if (lean_obj_tag(v_x_1611_) == 0)
{
lean_object* v___x_1612_; 
v___x_1612_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00Lake_Manifest_fromJson_x3f_spec__0___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1612_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1612_);
lean_dec_ref(v___x_1612_);
return _res;
}
else
{
lean_object* v___y_1613_; uint8_t v___y_1614_; 
{
struct lean_results_1 _res = l_Lean_Name_fromJson_x3f(v_x_1611_);
v___y_1613_ = _res.v0;
v___y_1614_ = _res.v1;
}
if (v___y_1614_ == 0)
{
uint8_t v_tag_1615_; 
v_tag_1615_ = 0;
struct lean_results_1 _res = {v___y_1613_, v_tag_1615_};
return _res;
}
else
{
lean_object* v___x_1616_; uint8_t v_tag_1617_; 
v___x_1616_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1616_, 0, v___y_1613_);
v_tag_1617_ = 1;
struct lean_results_1 _res = {v___x_1616_, v_tag_1617_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_Manifest_fromJson_x3f_spec__0___boxed(lean_object* v_x_1618_){
_start:
{
lean_object* v_res_1619_; 
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lake_Manifest_fromJson_x3f_spec__0(v_x_1618_);
v_res_1619_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1619_, 0, _res.v0);
}
return v_res_1619_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_Manifest_fromJson_x3f(lean_object* v_json_1623_){
_start:
{
lean_object* v___y_1624_; uint8_t v___y_1625_; 
{
struct lean_results_1 _res = l_Lean_Json_getObj_x3f(v_json_1623_);
v___y_1624_ = _res.v0;
v___y_1625_ = _res.v1;
}
if (v___y_1625_ == 0)
{
uint8_t v_tag_1626_; 
v_tag_1626_ = 0;
struct lean_results_1 _res = {v___y_1624_, v_tag_1626_};
return _res;
}
else
{
lean_object* v___y_1627_; uint8_t v___y_1628_; 
{
struct lean_results_1 _res = l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion(v___y_1624_);
v___y_1627_ = _res.v0;
v___y_1628_ = _res.v1;
}
if (v___y_1628_ == 0)
{
uint8_t v_tag_1629_; 
lean_dec(v___y_1624_);
v_tag_1629_ = 0;
struct lean_results_1 _res = {v___y_1627_, v_tag_1629_};
return _res;
}
else
{
lean_object* v___y_1631_; uint8_t v___y_1632_; lean_object* v___y_1633_; lean_object* v_a_1634_; lean_object* v___y_1643_; uint8_t v___y_1644_; lean_object* v_a_1645_; uint8_t v___y_1656_; lean_object* v___y_1657_; uint8_t v___y_1660_; lean_object* v_a_1661_; uint8_t v___y_1672_; uint8_t v_a_1675_; lean_object* v___x_1687_; lean_object* v___x_1688_; 
v___x_1687_ = ((lean_object*)(l_Lake_Manifest_toJson___closed__4));
v___x_1688_ = l_Lake_JsonObject_getJson_x3f(v___y_1624_, v___x_1687_);
if (!lean_is_scalar(v___x_1688_))
{
lean_object* v_val_1689_; lean_object* v___y_1690_; uint8_t v___y_1691_; 
v_val_1689_ = lean_ctor_get(v___x_1688_, 0);
lean_inc(v_val_1689_);
lean_dec_ref_known(v___x_1688_, 1);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lake_PackageEntry_fromJson_x3f_spec__0(v_val_1689_);
v___y_1690_ = _res.v0;
v___y_1691_ = _res.v1;
}
lean_dec(v_val_1689_);
if (v___y_1691_ == 0)
{
lean_object* v___x_1692_; lean_object* v___x_1693_; uint8_t v_tag_1694_; 
lean_dec(v___y_1627_);
lean_dec(v___y_1624_);
v___x_1692_ = ((lean_object*)(l_Lake_Manifest_fromJson_x3f___closed__2));
v___x_1693_ = lean_string_append(v___x_1692_, v___y_1690_);
lean_dec(v___y_1690_);
v_tag_1694_ = 0;
struct lean_results_1 _res = {v___x_1693_, v_tag_1694_};
return _res;
}
else
{
if (!lean_is_scalar(v___y_1690_))
{
lean_object* v_val_1695_; uint8_t v___x_1696_; 
v_val_1695_ = lean_ctor_get(v___y_1690_, 0);
lean_inc(v_val_1695_);
lean_dec_ref_known(v___y_1690_, 1);
v___x_1696_ = lean_unbox(v_val_1695_);
lean_dec(v_val_1695_);
v_a_1675_ = v___x_1696_;
goto v___jp_1674_;
}
else
{
goto v___jp_1685_;
}
}
}
else
{
goto v___jp_1685_;
}
v___jp_1630_:
{
lean_object* v___x_1635_; lean_object* v___x_1636_; lean_object* v___y_1637_; uint8_t v___y_1638_; 
v___x_1635_ = ((lean_object*)(l_Lake_Manifest_version___closed__1));
v___x_1636_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1636_, 0, v___y_1627_);
lean_ctor_set(v___x_1636_, 1, v___x_1635_);
{
struct lean_results_1 _res = l___private_Lake_Load_Manifest_0__Lake_Manifest_getPackages(v___x_1636_, v___y_1624_);
v___y_1637_ = _res.v0;
v___y_1638_ = _res.v1;
}
lean_dec(v___y_1624_);
lean_dec_ref_known(v___x_1636_, 2);
if (v___y_1638_ == 0)
{
uint8_t v_tag_1639_; 
lean_dec(v_a_1634_);
lean_dec(v___y_1633_);
lean_dec_ref(v___y_1631_);
v_tag_1639_ = 0;
struct lean_results_1 _res = {v___y_1637_, v_tag_1639_};
return _res;
}
else
{
lean_object* v___x_1640_; uint8_t v_tag_1641_; 
v___x_1640_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_1640_, 0, v___y_1633_);
lean_ctor_set(v___x_1640_, 1, v___y_1631_);
lean_ctor_set(v___x_1640_, 2, v_a_1634_);
lean_ctor_set(v___x_1640_, 3, v___y_1637_);
lean_ctor_set_uint8(v___x_1640_, sizeof(void*)*4, v___y_1632_);
v_tag_1641_ = 1;
struct lean_results_1 _res = {v___x_1640_, v_tag_1641_};
return _res;
}
}
v___jp_1642_:
{
lean_object* v___x_1646_; lean_object* v___x_1647_; 
v___x_1646_ = ((lean_object*)(l_Lake_Manifest_toJson___closed__6));
v___x_1647_ = l_Lake_JsonObject_getJson_x3f(v___y_1624_, v___x_1646_);
if (!lean_is_scalar(v___x_1647_))
{
lean_object* v_val_1649_; lean_object* v___y_1650_; uint8_t v___y_1651_; 
v_val_1649_ = lean_ctor_get(v___x_1647_, 0);
lean_inc(v_val_1649_);
lean_dec_ref_known(v___x_1647_, 1);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__2(v_val_1649_);
v___y_1650_ = _res.v0;
v___y_1651_ = _res.v1;
}
lean_dec(v_val_1649_);
if (v___y_1651_ == 0)
{
lean_object* v___x_1652_; lean_object* v___x_1653_; uint8_t v_tag_1654_; 
lean_dec_ref(v_a_1645_);
lean_dec(v___y_1643_);
lean_dec(v___y_1627_);
lean_dec(v___y_1624_);
v___x_1652_ = ((lean_object*)(l_Lake_Manifest_fromJson_x3f___closed__0));
v___x_1653_ = lean_string_append(v___x_1652_, v___y_1650_);
lean_dec(v___y_1650_);
v_tag_1654_ = 0;
struct lean_results_1 _res = {v___x_1653_, v_tag_1654_};
return _res;
}
else
{
v___y_1631_ = v_a_1645_;
v___y_1632_ = v___y_1644_;
v___y_1633_ = v___y_1643_;
v_a_1634_ = v___y_1650_;
goto v___jp_1630_;
}
}
else
{
lean_object* v___x_1648_; 
v___x_1648_ = lean_box(0);
v___y_1631_ = v_a_1645_;
v___y_1632_ = v___y_1644_;
v___y_1633_ = v___y_1643_;
v_a_1634_ = v___x_1648_;
goto v___jp_1630_;
}
}
v___jp_1655_:
{
lean_object* v___x_1658_; 
v___x_1658_ = l_Lake_defaultLakeDir;
v___y_1643_ = v___y_1657_;
v___y_1644_ = v___y_1656_;
v_a_1645_ = v___x_1658_;
goto v___jp_1642_;
}
v___jp_1659_:
{
lean_object* v___x_1662_; lean_object* v___x_1663_; 
v___x_1662_ = ((lean_object*)(l_Lake_Manifest_toJson___closed__5));
v___x_1663_ = l_Lake_JsonObject_getJson_x3f(v___y_1624_, v___x_1662_);
if (!lean_is_scalar(v___x_1663_))
{
lean_object* v_val_1664_; lean_object* v___y_1665_; uint8_t v___y_1666_; 
v_val_1664_ = lean_ctor_get(v___x_1663_, 0);
lean_inc(v_val_1664_);
lean_dec_ref_known(v___x_1663_, 1);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00__private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson_spec__2(v_val_1664_);
v___y_1665_ = _res.v0;
v___y_1666_ = _res.v1;
}
lean_dec(v_val_1664_);
if (v___y_1666_ == 0)
{
lean_object* v___x_1667_; lean_object* v___x_1668_; uint8_t v_tag_1669_; 
lean_dec(v_a_1661_);
lean_dec(v___y_1627_);
lean_dec(v___y_1624_);
v___x_1667_ = ((lean_object*)(l_Lake_Manifest_fromJson_x3f___closed__1));
v___x_1668_ = lean_string_append(v___x_1667_, v___y_1665_);
lean_dec(v___y_1665_);
v_tag_1669_ = 0;
struct lean_results_1 _res = {v___x_1668_, v_tag_1669_};
return _res;
}
else
{
if (!lean_is_scalar(v___y_1665_))
{
lean_object* v_val_1670_; 
v_val_1670_ = lean_ctor_get(v___y_1665_, 0);
lean_inc(v_val_1670_);
lean_dec_ref_known(v___y_1665_, 1);
v___y_1643_ = v_a_1661_;
v___y_1644_ = v___y_1660_;
v_a_1645_ = v_val_1670_;
goto v___jp_1642_;
}
else
{
v___y_1656_ = v___y_1660_;
v___y_1657_ = v_a_1661_;
goto v___jp_1655_;
}
}
}
else
{
v___y_1656_ = v___y_1660_;
v___y_1657_ = v_a_1661_;
goto v___jp_1655_;
}
}
v___jp_1671_:
{
lean_object* v___x_1673_; 
v___x_1673_ = lean_box(0);
v___y_1660_ = v___y_1672_;
v_a_1661_ = v___x_1673_;
goto v___jp_1659_;
}
v___jp_1674_:
{
lean_object* v___x_1676_; lean_object* v___x_1677_; 
v___x_1676_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_instFromJsonPackageEntryV6_fromJson___closed__6));
v___x_1677_ = l_Lake_JsonObject_getJson_x3f(v___y_1624_, v___x_1676_);
if (!lean_is_scalar(v___x_1677_))
{
lean_object* v_val_1678_; lean_object* v___y_1679_; uint8_t v___y_1680_; 
v_val_1678_ = lean_ctor_get(v___x_1677_, 0);
lean_inc(v_val_1678_);
lean_dec_ref_known(v___x_1677_, 1);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lake_Manifest_fromJson_x3f_spec__0(v_val_1678_);
v___y_1679_ = _res.v0;
v___y_1680_ = _res.v1;
}
if (v___y_1680_ == 0)
{
lean_object* v___x_1681_; lean_object* v___x_1682_; uint8_t v_tag_1683_; 
lean_dec(v___y_1627_);
lean_dec(v___y_1624_);
v___x_1681_ = ((lean_object*)(l_Lake_PackageEntry_fromJson_x3f___closed__1));
v___x_1682_ = lean_string_append(v___x_1681_, v___y_1679_);
lean_dec(v___y_1679_);
v_tag_1683_ = 0;
struct lean_results_1 _res = {v___x_1682_, v_tag_1683_};
return _res;
}
else
{
if (!lean_is_scalar(v___y_1679_))
{
lean_object* v_val_1684_; 
v_val_1684_ = lean_ctor_get(v___y_1679_, 0);
lean_inc(v_val_1684_);
lean_dec_ref_known(v___y_1679_, 1);
v___y_1660_ = v_a_1675_;
v_a_1661_ = v_val_1684_;
goto v___jp_1659_;
}
else
{
v___y_1672_ = v_a_1675_;
goto v___jp_1671_;
}
}
}
else
{
v___y_1672_ = v_a_1675_;
goto v___jp_1671_;
}
}
v___jp_1685_:
{
uint8_t v___x_1686_; 
v___x_1686_ = 0;
v_a_1675_ = v___x_1686_;
goto v___jp_1674_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Manifest_fromJson_x3f___boxed(lean_object* v_json_1697_){
_start:
{
lean_object* v_res_1698_; 
{
struct lean_results_1 _res = l_Lake_Manifest_fromJson_x3f(v_json_1697_);
v_res_1698_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1698_, 0, _res.v0);
}
lean_dec(v_json_1697_);
return v_res_1698_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_Manifest_parse(lean_object* v_data_1702_){
_start:
{
lean_object* v___y_1703_; uint8_t v___y_1704_; 
{
struct lean_results_1 _res = l_Lean_Json_parse(v_data_1702_);
v___y_1703_ = _res.v0;
v___y_1704_ = _res.v1;
}
if (v___y_1704_ == 0)
{
lean_object* v___x_1705_; lean_object* v___x_1706_; uint8_t v_tag_1707_; 
v___x_1705_ = ((lean_object*)(l_Lake_Manifest_parse___closed__0));
v___x_1706_ = lean_string_append(v___x_1705_, v___y_1703_);
lean_dec(v___y_1703_);
v_tag_1707_ = 0;
struct lean_results_1 _res = {v___x_1706_, v_tag_1707_};
return _res;
}
else
{
lean_object* v___y_1708_; uint8_t v___y_1709_; 
{
struct lean_results_1 _res = l_Lake_Manifest_fromJson_x3f(v___y_1703_);
v___y_1708_ = _res.v0;
v___y_1709_ = _res.v1;
}
lean_dec(v___y_1703_);
struct lean_results_1 _res = {v___y_1708_, v___y_1709_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Manifest_parse___boxed(lean_object* v_data_1710_){
_start:
{
lean_object* v_res_1711_; 
{
struct lean_results_1 _res = l_Lake_Manifest_parse(v_data_1710_);
v_res_1711_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1711_, 0, _res.v0);
}
return v_res_1711_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_Manifest_load(lean_object* v_file_1713_){
_start:
{
lean_object* v___y_1715_; uint8_t v___y_1716_; 
{
struct lean_results_1 _res = l_IO_FS_readFile(v_file_1713_);
v___y_1715_ = _res.v0;
v___y_1716_ = _res.v1;
}
if (v___y_1716_ == 0)
{
lean_object* v_a_1718_; lean_object* v___x_1724_; lean_object* v___x_1725_; uint8_t v___x_1726_; 
v___x_1724_ = lean_string_utf8_byte_size(v___y_1715_);
v___x_1725_ = lean_unsigned_to_nat(0u);
v___x_1726_ = lean_nat_dec_eq(v___x_1724_, v___x_1725_);
if (v___x_1726_ == 0)
{
lean_object* v___y_1727_; uint8_t v___y_1728_; 
{
struct lean_results_1 _res = l_Lean_Json_parse(v___y_1715_);
v___y_1727_ = _res.v0;
v___y_1728_ = _res.v1;
}
if (v___y_1728_ == 0)
{
lean_object* v___x_1729_; lean_object* v___x_1730_; 
v___x_1729_ = ((lean_object*)(l_Lake_Manifest_parse___closed__0));
v___x_1730_ = lean_string_append(v___x_1729_, v___y_1727_);
lean_dec(v___y_1727_);
v_a_1718_ = v___x_1730_;
goto v___jp_1717_;
}
else
{
lean_object* v___y_1731_; uint8_t v___y_1732_; 
{
struct lean_results_1 _res = l_Lake_Manifest_fromJson_x3f(v___y_1727_);
v___y_1731_ = _res.v0;
v___y_1732_ = _res.v1;
}
lean_dec(v___y_1727_);
if (v___y_1732_ == 0)
{
v_a_1718_ = v___y_1731_;
goto v___jp_1717_;
}
else
{
uint8_t v_tag_1733_; 
lean_dec_ref(v_file_1713_);
v_tag_1733_ = 0;
struct lean_results_1 _res = {v___y_1731_, v_tag_1733_};
return _res;
}
}
}
else
{
uint32_t v___x_1734_; lean_object* v___x_1735_; lean_object* v___x_1736_; uint8_t v_tag_1737_; 
lean_dec(v___y_1715_);
v___x_1734_ = 0;
v___x_1735_ = ((lean_object*)(l_Lake_Manifest_version___closed__1));
v___x_1736_ = lean_alloc_ctor(11, 2, 4);
lean_ctor_set(v___x_1736_, 0, v_file_1713_);
lean_ctor_set(v___x_1736_, 1, v___x_1735_);
lean_ctor_set_uint32(v___x_1736_, sizeof(void*)*2, v___x_1734_);
v_tag_1737_ = 1;
struct lean_results_1 _res = {v___x_1736_, v_tag_1737_};
return _res;
}
v___jp_1717_:
{
lean_object* v___x_1719_; lean_object* v___x_1720_; lean_object* v___x_1721_; lean_object* v___x_1722_; uint8_t v_tag_1723_; 
v___x_1719_ = ((lean_object*)(l_Lake_Manifest_load___closed__0));
v___x_1720_ = lean_string_append(v_file_1713_, v___x_1719_);
v___x_1721_ = lean_string_append(v___x_1720_, v_a_1718_);
lean_dec_ref(v_a_1718_);
v___x_1722_ = lean_mk_io_user_error(v___x_1721_);
v_tag_1723_ = 1;
struct lean_results_1 _res = {v___x_1722_, v_tag_1723_};
return _res;
}
}
else
{
uint8_t v_tag_1738_; 
lean_dec_ref(v_file_1713_);
v_tag_1738_ = 1;
struct lean_results_1 _res = {v___y_1715_, v_tag_1738_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Manifest_load___boxed(lean_object* v_file_1739_, lean_object* v_a_1740_){
_start:
{
lean_object* v_res_1741_; 
{
struct lean_results_1 _res = l_Lake_Manifest_load(v_file_1739_);
v_res_1741_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1741_, 0, _res.v0);
}
return v_res_1741_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_Manifest_load_x3f(lean_object* v_file_1742_){
_start:
{
lean_object* v_a_1748_; lean_object* v___y_1750_; uint8_t v___y_1751_; 
{
struct lean_results_1 _res = l_IO_FS_readFile(v_file_1742_);
v___y_1750_ = _res.v0;
v___y_1751_ = _res.v1;
}
if (v___y_1751_ == 0)
{
lean_object* v_a_1753_; lean_object* v___x_1758_; lean_object* v___x_1759_; uint8_t v___x_1760_; 
v___x_1758_ = lean_string_utf8_byte_size(v___y_1750_);
v___x_1759_ = lean_unsigned_to_nat(0u);
v___x_1760_ = lean_nat_dec_eq(v___x_1758_, v___x_1759_);
if (v___x_1760_ == 0)
{
lean_object* v___y_1761_; uint8_t v___y_1762_; 
{
struct lean_results_1 _res = l_Lean_Json_parse(v___y_1750_);
v___y_1761_ = _res.v0;
v___y_1762_ = _res.v1;
}
if (v___y_1762_ == 0)
{
lean_object* v___x_1763_; lean_object* v___x_1764_; 
v___x_1763_ = ((lean_object*)(l_Lake_Manifest_parse___closed__0));
v___x_1764_ = lean_string_append(v___x_1763_, v___y_1761_);
lean_dec(v___y_1761_);
v_a_1753_ = v___x_1764_;
goto v___jp_1752_;
}
else
{
lean_object* v___y_1765_; uint8_t v___y_1766_; 
{
struct lean_results_1 _res = l_Lake_Manifest_fromJson_x3f(v___y_1761_);
v___y_1765_ = _res.v0;
v___y_1766_ = _res.v1;
}
lean_dec(v___y_1761_);
if (v___y_1766_ == 0)
{
v_a_1753_ = v___y_1765_;
goto v___jp_1752_;
}
else
{
lean_object* v___x_1767_; uint8_t v_tag_1768_; 
lean_dec_ref(v_file_1742_);
v___x_1767_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1767_, 0, v___y_1765_);
v_tag_1768_ = 0;
struct lean_results_1 _res = {v___x_1767_, v_tag_1768_};
return _res;
}
}
}
else
{
lean_dec(v___y_1750_);
lean_dec_ref(v_file_1742_);
goto v___jp_1744_;
}
v___jp_1752_:
{
lean_object* v___x_1754_; lean_object* v___x_1755_; lean_object* v___x_1756_; lean_object* v___x_1757_; 
v___x_1754_ = ((lean_object*)(l_Lake_Manifest_load___closed__0));
v___x_1755_ = lean_string_append(v_file_1742_, v___x_1754_);
v___x_1756_ = lean_string_append(v___x_1755_, v_a_1753_);
lean_dec_ref(v_a_1753_);
v___x_1757_ = lean_mk_io_user_error(v___x_1756_);
v_a_1748_ = v___x_1757_;
goto v___jp_1747_;
}
}
else
{
lean_dec_ref(v_file_1742_);
v_a_1748_ = v___y_1750_;
goto v___jp_1747_;
}
v___jp_1744_:
{
lean_object* v___x_1745_; uint8_t v_tag_1746_; 
v___x_1745_ = lean_box(0);
v_tag_1746_ = 0;
struct lean_results_1 _res = {v___x_1745_, v_tag_1746_};
return _res;
}
v___jp_1747_:
{
if (lean_obj_tag(v_a_1748_) == 11)
{
lean_dec_ref_known(v_a_1748_, 2);
goto v___jp_1744_;
}
else
{
uint8_t v_tag_1749_; 
v_tag_1749_ = 1;
struct lean_results_1 _res = {v_a_1748_, v_tag_1749_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Manifest_load_x3f___boxed(lean_object* v_file_1769_, lean_object* v_a_1770_){
_start:
{
lean_object* v_res_1771_; 
{
struct lean_results_1 _res = l_Lake_Manifest_load_x3f(v_file_1769_);
v_res_1771_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1771_, 0, _res.v0);
}
return v_res_1771_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_Manifest_save(lean_object* v_self_1772_, lean_object* v_manifestFile_1773_){
_start:
{
lean_object* v___x_1775_; lean_object* v___x_1776_; lean_object* v_contents_1777_; uint32_t v___x_1778_; lean_object* v___x_1779_; lean_object* v___y_1780_; uint8_t v___y_1781_; 
v___x_1775_ = l_Lake_Manifest_toJson(v_self_1772_);
v___x_1776_ = lean_unsigned_to_nat(80u);
v_contents_1777_ = l_Lean_Json_pretty(v___x_1775_, v___x_1776_);
v___x_1778_ = 10;
v___x_1779_ = lean_string_push(v_contents_1777_, v___x_1778_);
{
struct lean_results_1 _res = l_IO_FS_writeFile(v_manifestFile_1773_, v___x_1779_);
v___y_1780_ = _res.v0;
v___y_1781_ = _res.v1;
}
lean_dec_ref(v___x_1779_);
struct lean_results_1 _res = {v___y_1780_, v___y_1781_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lake_Manifest_save___boxed(lean_object* v_self_1782_, lean_object* v_manifestFile_1783_, lean_object* v_a_1784_){
_start:
{
lean_object* v_res_1785_; 
{
struct lean_results_1 _res = l_Lake_Manifest_save(v_self_1782_, v_manifestFile_1783_);
v_res_1785_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1785_, 0, _res.v0);
}
lean_dec_ref(v_manifestFile_1783_);
return v_res_1785_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_Manifest_decodeEntries(lean_object* v_data_1786_){
_start:
{
lean_object* v___y_1787_; uint8_t v___y_1788_; 
{
struct lean_results_1 _res = l_Lean_Json_getObj_x3f(v_data_1786_);
v___y_1787_ = _res.v0;
v___y_1788_ = _res.v1;
}
if (v___y_1788_ == 0)
{
uint8_t v_tag_1789_; 
v_tag_1789_ = 0;
struct lean_results_1 _res = {v___y_1787_, v_tag_1789_};
return _res;
}
else
{
lean_object* v___y_1790_; uint8_t v___y_1791_; 
{
struct lean_results_1 _res = l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion(v___y_1787_);
v___y_1790_ = _res.v0;
v___y_1791_ = _res.v1;
}
if (v___y_1791_ == 0)
{
uint8_t v_tag_1792_; 
lean_dec(v___y_1787_);
v_tag_1792_ = 0;
struct lean_results_1 _res = {v___y_1790_, v_tag_1792_};
return _res;
}
else
{
lean_object* v___x_1793_; lean_object* v___x_1794_; lean_object* v___y_1795_; uint8_t v___y_1796_; 
v___x_1793_ = ((lean_object*)(l_Lake_Manifest_version___closed__1));
v___x_1794_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1794_, 0, v___y_1790_);
lean_ctor_set(v___x_1794_, 1, v___x_1793_);
{
struct lean_results_1 _res = l___private_Lake_Load_Manifest_0__Lake_Manifest_getPackages(v___x_1794_, v___y_1787_);
v___y_1795_ = _res.v0;
v___y_1796_ = _res.v1;
}
lean_dec(v___y_1787_);
lean_dec_ref_known(v___x_1794_, 2);
struct lean_results_1 _res = {v___y_1795_, v___y_1796_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Manifest_decodeEntries___boxed(lean_object* v_data_1797_){
_start:
{
lean_object* v_res_1798_; 
{
struct lean_results_1 _res = l_Lake_Manifest_decodeEntries(v_data_1797_);
v_res_1798_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1798_, 0, _res.v0);
}
lean_dec(v_data_1797_);
return v_res_1798_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_Manifest_parseEntries(lean_object* v_data_1799_){
_start:
{
lean_object* v___y_1800_; uint8_t v___y_1801_; 
{
struct lean_results_1 _res = l_Lean_Json_parse(v_data_1799_);
v___y_1800_ = _res.v0;
v___y_1801_ = _res.v1;
}
if (v___y_1801_ == 0)
{
lean_object* v___x_1802_; lean_object* v___x_1803_; uint8_t v_tag_1804_; 
v___x_1802_ = ((lean_object*)(l_Lake_Manifest_parse___closed__0));
v___x_1803_ = lean_string_append(v___x_1802_, v___y_1800_);
lean_dec(v___y_1800_);
v_tag_1804_ = 0;
struct lean_results_1 _res = {v___x_1803_, v_tag_1804_};
return _res;
}
else
{
lean_object* v___y_1805_; uint8_t v___y_1806_; 
{
struct lean_results_1 _res = l_Lake_Manifest_decodeEntries(v___y_1800_);
v___y_1805_ = _res.v0;
v___y_1806_ = _res.v1;
}
lean_dec(v___y_1800_);
struct lean_results_1 _res = {v___y_1805_, v___y_1806_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Manifest_parseEntries___boxed(lean_object* v_data_1807_){
_start:
{
lean_object* v_res_1808_; 
{
struct lean_results_1 _res = l_Lake_Manifest_parseEntries(v_data_1807_);
v_res_1808_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1808_, 0, _res.v0);
}
return v_res_1808_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_Manifest_loadEntries(lean_object* v_file_1809_){
_start:
{
lean_object* v___y_1811_; uint8_t v___y_1812_; 
{
struct lean_results_1 _res = l_IO_FS_readFile(v_file_1809_);
v___y_1811_ = _res.v0;
v___y_1812_ = _res.v1;
}
if (v___y_1812_ == 0)
{
lean_object* v_a_1814_; lean_object* v___y_1820_; uint8_t v___y_1821_; 
{
struct lean_results_1 _res = l_Lean_Json_parse(v___y_1811_);
v___y_1820_ = _res.v0;
v___y_1821_ = _res.v1;
}
if (v___y_1821_ == 0)
{
lean_object* v___x_1822_; lean_object* v___x_1823_; 
v___x_1822_ = ((lean_object*)(l_Lake_Manifest_parse___closed__0));
v___x_1823_ = lean_string_append(v___x_1822_, v___y_1820_);
lean_dec(v___y_1820_);
v_a_1814_ = v___x_1823_;
goto v___jp_1813_;
}
else
{
lean_object* v___y_1824_; uint8_t v___y_1825_; 
{
struct lean_results_1 _res = l_Lake_Manifest_decodeEntries(v___y_1820_);
v___y_1824_ = _res.v0;
v___y_1825_ = _res.v1;
}
lean_dec(v___y_1820_);
if (v___y_1825_ == 0)
{
v_a_1814_ = v___y_1824_;
goto v___jp_1813_;
}
else
{
uint8_t v_tag_1826_; 
lean_dec_ref(v_file_1809_);
v_tag_1826_ = 0;
struct lean_results_1 _res = {v___y_1824_, v_tag_1826_};
return _res;
}
}
v___jp_1813_:
{
lean_object* v___x_1815_; lean_object* v___x_1816_; lean_object* v___x_1817_; lean_object* v___x_1818_; uint8_t v_tag_1819_; 
v___x_1815_ = ((lean_object*)(l_Lake_Manifest_load___closed__0));
v___x_1816_ = lean_string_append(v_file_1809_, v___x_1815_);
v___x_1817_ = lean_string_append(v___x_1816_, v_a_1814_);
lean_dec_ref(v_a_1814_);
v___x_1818_ = lean_mk_io_user_error(v___x_1817_);
v_tag_1819_ = 1;
struct lean_results_1 _res = {v___x_1818_, v_tag_1819_};
return _res;
}
}
else
{
uint8_t v_tag_1827_; 
lean_dec_ref(v_file_1809_);
v_tag_1827_ = 1;
struct lean_results_1 _res = {v___y_1811_, v_tag_1827_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Manifest_loadEntries___boxed(lean_object* v_file_1828_, lean_object* v_a_1829_){
_start:
{
lean_object* v_res_1830_; 
{
struct lean_results_1 _res = l_Lake_Manifest_loadEntries(v_file_1828_);
v_res_1830_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1830_, 0, _res.v0);
}
return v_res_1830_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_Manifest_tryLoadEntries(lean_object* v_file_1831_){
_start:
{
lean_object* v_a_1834_; lean_object* v___y_1843_; uint8_t v___y_1844_; 
{
struct lean_results_1 _res = l_IO_FS_readFile(v_file_1831_);
v___y_1843_ = _res.v0;
v___y_1844_ = _res.v1;
}
if (v___y_1844_ == 0)
{
lean_object* v_a_1846_; lean_object* v___y_1851_; uint8_t v___y_1852_; 
{
struct lean_results_1 _res = l_Lean_Json_parse(v___y_1843_);
v___y_1851_ = _res.v0;
v___y_1852_ = _res.v1;
}
if (v___y_1852_ == 0)
{
lean_object* v___x_1853_; lean_object* v___x_1854_; 
v___x_1853_ = ((lean_object*)(l_Lake_Manifest_parse___closed__0));
v___x_1854_ = lean_string_append(v___x_1853_, v___y_1851_);
lean_dec(v___y_1851_);
v_a_1846_ = v___x_1854_;
goto v___jp_1845_;
}
else
{
lean_object* v___y_1855_; uint8_t v___y_1856_; 
{
struct lean_results_1 _res = l_Lake_Manifest_decodeEntries(v___y_1851_);
v___y_1855_ = _res.v0;
v___y_1856_ = _res.v1;
}
lean_dec(v___y_1851_);
if (v___y_1856_ == 0)
{
v_a_1846_ = v___y_1855_;
goto v___jp_1845_;
}
else
{
uint8_t v_tag_1857_; 
lean_dec_ref(v_file_1831_);
v_tag_1857_ = 0;
struct lean_results_1 _res = {v___y_1855_, v_tag_1857_};
return _res;
}
}
v___jp_1845_:
{
lean_object* v___x_1847_; lean_object* v___x_1848_; lean_object* v___x_1849_; lean_object* v___x_1850_; 
v___x_1847_ = ((lean_object*)(l_Lake_Manifest_load___closed__0));
lean_inc_ref(v_file_1831_);
v___x_1848_ = lean_string_append(v_file_1831_, v___x_1847_);
v___x_1849_ = lean_string_append(v___x_1848_, v_a_1846_);
lean_dec_ref(v_a_1846_);
v___x_1850_ = lean_mk_io_user_error(v___x_1849_);
v_a_1834_ = v___x_1850_;
goto v___jp_1833_;
}
}
else
{
v_a_1834_ = v___y_1843_;
goto v___jp_1833_;
}
v___jp_1833_:
{
if (lean_obj_tag(v_a_1834_) == 11)
{
lean_object* v___x_1835_; uint8_t v_tag_1836_; 
lean_dec_ref_known(v_a_1834_, 2);
lean_dec_ref(v_file_1831_);
v___x_1835_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_Manifest_getPackages___closed__0));
v_tag_1836_ = 0;
struct lean_results_1 _res = {v___x_1835_, v_tag_1836_};
return _res;
}
else
{
lean_object* v___x_1837_; lean_object* v___x_1838_; lean_object* v___x_1839_; lean_object* v___x_1840_; lean_object* v___x_1841_; uint8_t v_tag_1842_; 
v___x_1837_ = ((lean_object*)(l_Lake_Manifest_load___closed__0));
v___x_1838_ = lean_string_append(v_file_1831_, v___x_1837_);
v___x_1839_ = lean_io_error_to_string(v_a_1834_);
v___x_1840_ = lean_string_append(v___x_1838_, v___x_1839_);
lean_dec_ref(v___x_1839_);
v___x_1841_ = lean_mk_io_user_error(v___x_1840_);
v_tag_1842_ = 1;
struct lean_results_1 _res = {v___x_1841_, v_tag_1842_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Manifest_tryLoadEntries___boxed(lean_object* v_file_1858_, lean_object* v_a_1859_){
_start:
{
lean_object* v_res_1860_; 
{
struct lean_results_1 _res = l_Lake_Manifest_tryLoadEntries(v_file_1858_);
v_res_1860_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1860_, 0, _res.v0);
}
return v_res_1860_;
}
}
static lean_object* _init_l_Lake_Manifest_saveEntries___closed__0(void){
_start:
{
lean_object* v___x_1861_; lean_object* v___x_1862_; lean_object* v___x_1863_; 
v___x_1861_ = lean_obj_once(&l_Lake_Manifest_toJson___closed__2, &l_Lake_Manifest_toJson___closed__2_once, _init_l_Lake_Manifest_toJson___closed__2);
v___x_1862_ = ((lean_object*)(l___private_Lake_Load_Manifest_0__Lake_Manifest_getVersion___closed__7));
v___x_1863_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1863_, 0, v___x_1862_);
lean_ctor_set(v___x_1863_, 1, v___x_1861_);
return v___x_1863_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_Manifest_saveEntries(lean_object* v_file_1864_, lean_object* v_entries_1865_){
_start:
{
lean_object* v___x_1867_; lean_object* v___x_1868_; lean_object* v___x_1869_; lean_object* v___x_1870_; lean_object* v___x_1871_; lean_object* v___x_1872_; lean_object* v___x_1873_; lean_object* v___x_1874_; lean_object* v___x_1875_; lean_object* v_contents_1876_; uint32_t v___x_1877_; lean_object* v___x_1878_; lean_object* v___y_1879_; uint8_t v___y_1880_; 
v___x_1867_ = lean_obj_once(&l_Lake_Manifest_saveEntries___closed__0, &l_Lake_Manifest_saveEntries___closed__0_once, _init_l_Lake_Manifest_saveEntries___closed__0);
v___x_1868_ = ((lean_object*)(l_Lake_Manifest_toJson___closed__7));
v___x_1869_ = l_Lean_Array_toJson___at___00Lake_Manifest_toJson_spec__0(v_entries_1865_);
v___x_1870_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1870_, 0, v___x_1868_);
lean_ctor_set(v___x_1870_, 1, v___x_1869_);
v___x_1871_ = lean_box(0);
v___x_1872_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1872_, 0, v___x_1870_);
lean_ctor_set(v___x_1872_, 1, v___x_1871_);
v___x_1873_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1873_, 0, v___x_1867_);
lean_ctor_set(v___x_1873_, 1, v___x_1872_);
v___x_1874_ = l_Lean_Json_mkObj(v___x_1873_);
lean_dec_ref_known(v___x_1873_, 2);
v___x_1875_ = lean_unsigned_to_nat(80u);
v_contents_1876_ = l_Lean_Json_pretty(v___x_1874_, v___x_1875_);
v___x_1877_ = 10;
v___x_1878_ = lean_string_push(v_contents_1876_, v___x_1877_);
{
struct lean_results_1 _res = l_IO_FS_writeFile(v_file_1864_, v___x_1878_);
v___y_1879_ = _res.v0;
v___y_1880_ = _res.v1;
}
lean_dec_ref(v___x_1878_);
struct lean_results_1 _res = {v___y_1879_, v___y_1880_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lake_Manifest_saveEntries___boxed(lean_object* v_file_1881_, lean_object* v_entries_1882_, lean_object* v_a_1883_){
_start:
{
lean_object* v_res_1884_; 
{
struct lean_results_1 _res = l_Lake_Manifest_saveEntries(v_file_1881_, v_entries_1882_);
v_res_1884_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1884_, 0, _res.v0);
}
lean_dec_ref(v_file_1881_);
return v_res_1884_;
}
}
lean_object* runtime_initialize_Lake_Util_Version(uint8_t builtin);
lean_object* runtime_initialize_Lake_Config_Defaults(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_Git(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_Error(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_FilePath(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_JsonObject(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Option_Coe(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Load_Manifest(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Lake_Util_Version(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Config_Defaults(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_Git(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_Error(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_FilePath(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_JsonObject(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Option_Coe(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lake_instInhabitedPackageEntry_default = _init_l_Lake_instInhabitedPackageEntry_default();
lean_mark_persistent(l_Lake_instInhabitedPackageEntry_default);
l_Lake_instInhabitedPackageEntry = _init_l_Lake_instInhabitedPackageEntry();
lean_mark_persistent(l_Lake_instInhabitedPackageEntry);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Load_Manifest(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lake_Util_Version(uint8_t builtin);
lean_object* initialize_Lake_Config_Defaults(uint8_t builtin);
lean_object* initialize_Lake_Util_Git(uint8_t builtin);
lean_object* initialize_Lake_Util_Error(uint8_t builtin);
lean_object* initialize_Lake_Util_FilePath(uint8_t builtin);
lean_object* initialize_Lake_Util_JsonObject(uint8_t builtin);
lean_object* initialize_Init_Data_Option_Coe(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Load_Manifest(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lake_Util_Version(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Config_Defaults(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_Git(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_Error(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_FilePath(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_JsonObject(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Option_Coe(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Load_Manifest(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Load_Manifest(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Load_Manifest(builtin);
}
#ifdef __cplusplus
}
#endif
