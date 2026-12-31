// Lean compiler output
// Module: Lake.Reservoir
// Imports: import Init.Control.Do public import Lake.Util.JsonObject public import Lake.Util.Version public import Lake.Config.Env public import Lake.Util.Reservoir import Lake.Util.Url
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
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_string_append(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Json_getObj_x3f(lean_object*);
lean_object* l_Lake_JsonObject_getJson_x3f(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Json_getStr_x3f(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
size_t lean_array_size(lean_object*);
struct lean_results_1 l_Lake_StdVer_parse(lean_object*);
lean_object* l_Lean_Json_pretty(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Json_getNat_x3f(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Lake_uriEncode(lean_object*, lean_object*);
extern lean_object* l_Lake_Reservoir_lakeHeaders;
lean_object* l_Lake_getUrl(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Json_parse(lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* l_String_Slice_trimAscii(lean_object*);
lean_object* l_String_Slice_toString(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RegistrySrc_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lake_RegistrySrc_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_RegistrySrc_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RegistrySrc_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RegistrySrc_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RegistrySrc_git_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RegistrySrc_git_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RegistrySrc_other_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RegistrySrc_other_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_instInhabitedRegistrySrc_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lake_instInhabitedRegistrySrc_default___closed__0 = (const lean_object*)&l_Lake_instInhabitedRegistrySrc_default___closed__0_value;
static const lean_ctor_object l_Lake_instInhabitedRegistrySrc_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l_Lake_instInhabitedRegistrySrc_default___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lake_instInhabitedRegistrySrc_default___closed__1 = (const lean_object*)&l_Lake_instInhabitedRegistrySrc_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lake_instInhabitedRegistrySrc_default = (const lean_object*)&l_Lake_instInhabitedRegistrySrc_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lake_instInhabitedRegistrySrc = (const lean_object*)&l_Lake_instInhabitedRegistrySrc_default___closed__1_value;
LEAN_EXPORT uint8_t l_Lake_RegistrySrc_isGit(lean_object*);
LEAN_EXPORT lean_object* l_Lake_RegistrySrc_isGit___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_RegistrySrc_data(lean_object*);
LEAN_EXPORT lean_object* l_Lake_RegistrySrc_data___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_RegistrySrc_toJson(lean_object*);
static const lean_closure_object l_Lake_RegistrySrc_instToJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_RegistrySrc_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_RegistrySrc_instToJson___closed__0 = (const lean_object*)&l_Lake_RegistrySrc_instToJson___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_RegistrySrc_instToJson = (const lean_object*)&l_Lake_RegistrySrc_instToJson___closed__0_value;
static const lean_ctor_object l_Lean_Option_fromJson_x3f___at___00Lake_RegistrySrc_fromJson_x3f_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_RegistrySrc_fromJson_x3f_spec__0___closed__0 = (const lean_object*)&l_Lean_Option_fromJson_x3f___at___00Lake_RegistrySrc_fromJson_x3f_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lake_RegistrySrc_fromJson_x3f_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_RegistrySrc_fromJson_x3f_spec__0___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lake_RegistrySrc_fromJson_x3f_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_RegistrySrc_fromJson_x3f_spec__1___boxed(lean_object*);
static const lean_string_object l_Lake_RegistrySrc_fromJson_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "invalid registry source: "};
static const lean_object* l_Lake_RegistrySrc_fromJson_x3f___closed__0 = (const lean_object*)&l_Lake_RegistrySrc_fromJson_x3f___closed__0_value;
static const lean_string_object l_Lake_RegistrySrc_fromJson_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "gitUrl"};
static const lean_object* l_Lake_RegistrySrc_fromJson_x3f___closed__1 = (const lean_object*)&l_Lake_RegistrySrc_fromJson_x3f___closed__1_value;
static const lean_string_object l_Lake_RegistrySrc_fromJson_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "gitUrl: "};
static const lean_object* l_Lake_RegistrySrc_fromJson_x3f___closed__2 = (const lean_object*)&l_Lake_RegistrySrc_fromJson_x3f___closed__2_value;
static const lean_string_object l_Lake_RegistrySrc_fromJson_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "subDir"};
static const lean_object* l_Lake_RegistrySrc_fromJson_x3f___closed__3 = (const lean_object*)&l_Lake_RegistrySrc_fromJson_x3f___closed__3_value;
static const lean_string_object l_Lake_RegistrySrc_fromJson_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "subDir: "};
static const lean_object* l_Lake_RegistrySrc_fromJson_x3f___closed__4 = (const lean_object*)&l_Lake_RegistrySrc_fromJson_x3f___closed__4_value;
static const lean_string_object l_Lake_RegistrySrc_fromJson_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "defaultBranch"};
static const lean_object* l_Lake_RegistrySrc_fromJson_x3f___closed__5 = (const lean_object*)&l_Lake_RegistrySrc_fromJson_x3f___closed__5_value;
static const lean_string_object l_Lake_RegistrySrc_fromJson_x3f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "defaultBranch: "};
static const lean_object* l_Lake_RegistrySrc_fromJson_x3f___closed__6 = (const lean_object*)&l_Lake_RegistrySrc_fromJson_x3f___closed__6_value;
static const lean_string_object l_Lake_RegistrySrc_fromJson_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "host"};
static const lean_object* l_Lake_RegistrySrc_fromJson_x3f___closed__7 = (const lean_object*)&l_Lake_RegistrySrc_fromJson_x3f___closed__7_value;
static const lean_string_object l_Lake_RegistrySrc_fromJson_x3f___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "host: "};
static const lean_object* l_Lake_RegistrySrc_fromJson_x3f___closed__8 = (const lean_object*)&l_Lake_RegistrySrc_fromJson_x3f___closed__8_value;
static const lean_string_object l_Lake_RegistrySrc_fromJson_x3f___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "github"};
static const lean_object* l_Lake_RegistrySrc_fromJson_x3f___closed__9 = (const lean_object*)&l_Lake_RegistrySrc_fromJson_x3f___closed__9_value;
static const lean_string_object l_Lake_RegistrySrc_fromJson_x3f___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "repoUrl"};
static const lean_object* l_Lake_RegistrySrc_fromJson_x3f___closed__10 = (const lean_object*)&l_Lake_RegistrySrc_fromJson_x3f___closed__10_value;
static const lean_string_object l_Lake_RegistrySrc_fromJson_x3f___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "repoUrl: "};
static const lean_object* l_Lake_RegistrySrc_fromJson_x3f___closed__11 = (const lean_object*)&l_Lake_RegistrySrc_fromJson_x3f___closed__11_value;
LEAN_EXPORT struct lean_results_1 l_Lake_RegistrySrc_fromJson_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lake_RegistrySrc_fromJson_x3f___boxed(lean_object*);
static const lean_closure_object l_Lake_RegistrySrc_instFromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_RegistrySrc_fromJson_x3f___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_RegistrySrc_instFromJson___closed__0 = (const lean_object*)&l_Lake_RegistrySrc_instFromJson___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_RegistrySrc_instFromJson = (const lean_object*)&l_Lake_RegistrySrc_instFromJson___closed__0_value;
static const lean_array_object l_Lake_instInhabitedRegistryPkg_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_instInhabitedRegistryPkg_default___closed__0 = (const lean_object*)&l_Lake_instInhabitedRegistryPkg_default___closed__0_value;
static const lean_ctor_object l_Lake_instInhabitedRegistryPkg_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_instInhabitedRegistrySrc_default___closed__0_value),((lean_object*)&l_Lake_instInhabitedRegistrySrc_default___closed__0_value),((lean_object*)&l_Lake_instInhabitedRegistryPkg_default___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lake_instInhabitedRegistryPkg_default___closed__1 = (const lean_object*)&l_Lake_instInhabitedRegistryPkg_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lake_instInhabitedRegistryPkg_default = (const lean_object*)&l_Lake_instInhabitedRegistryPkg_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lake_instInhabitedRegistryPkg = (const lean_object*)&l_Lake_instInhabitedRegistryPkg_default___closed__1_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_RegistryPkg_gitSrc_x3f_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_RegistryPkg_gitSrc_x3f_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_RegistryPkg_gitSrc_x3f_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_RegistryPkg_gitSrc_x3f_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_RegistryPkg_gitSrc_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RegistryPkg_gitSrc_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lake_RegistryPkg_gitSrc_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_RegistryPkg_toJson(lean_object*);
LEAN_EXPORT lean_object* l_Lake_RegistryPkg_toJson___boxed(lean_object*);
static const lean_closure_object l___private_Lake_Reservoir_0__Lake_RegistryPkg_instToJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_RegistryPkg_toJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lake_Reservoir_0__Lake_RegistryPkg_instToJson___closed__0 = (const lean_object*)&l___private_Lake_Reservoir_0__Lake_RegistryPkg_instToJson___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_Reservoir_0__Lake_RegistryPkg_instToJson = (const lean_object*)&l___private_Lake_Reservoir_0__Lake_RegistryPkg_instToJson___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_RegistryPkg_fromJson_x3f_spec__1_spec__1_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_RegistryPkg_fromJson_x3f_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_RegistryPkg_fromJson_x3f_spec__1_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "expected JSON array, got '"};
static const lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_RegistryPkg_fromJson_x3f_spec__1_spec__1___closed__0 = (const lean_object*)&l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_RegistryPkg_fromJson_x3f_spec__1_spec__1___closed__0_value;
static const lean_string_object l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_RegistryPkg_fromJson_x3f_spec__1_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_RegistryPkg_fromJson_x3f_spec__1_spec__1___closed__1 = (const lean_object*)&l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_RegistryPkg_fromJson_x3f_spec__1_spec__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_RegistryPkg_fromJson_x3f_spec__1_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_RegistryPkg_fromJson_x3f_spec__1_spec__1___boxed(lean_object*);
static const lean_ctor_object l_Lean_Option_fromJson_x3f___at___00Lake_RegistryPkg_fromJson_x3f_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_RegistryPkg_fromJson_x3f_spec__1___closed__0 = (const lean_object*)&l_Lean_Option_fromJson_x3f___at___00Lake_RegistryPkg_fromJson_x3f_spec__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lake_RegistryPkg_fromJson_x3f_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_RegistryPkg_fromJson_x3f_spec__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_RegistryPkg_fromJson_x3f_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_RegistryPkg_fromJson_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_RegistryPkg_fromJson_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "invalid registry package: "};
static const lean_object* l_Lake_RegistryPkg_fromJson_x3f___closed__0 = (const lean_object*)&l_Lake_RegistryPkg_fromJson_x3f___closed__0_value;
static const lean_string_object l_Lake_RegistryPkg_fromJson_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "name"};
static const lean_object* l_Lake_RegistryPkg_fromJson_x3f___closed__1 = (const lean_object*)&l_Lake_RegistryPkg_fromJson_x3f___closed__1_value;
static const lean_string_object l_Lake_RegistryPkg_fromJson_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "property not found: name"};
static const lean_object* l_Lake_RegistryPkg_fromJson_x3f___closed__2 = (const lean_object*)&l_Lake_RegistryPkg_fromJson_x3f___closed__2_value;
static const lean_string_object l_Lake_RegistryPkg_fromJson_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "name: "};
static const lean_object* l_Lake_RegistryPkg_fromJson_x3f___closed__3 = (const lean_object*)&l_Lake_RegistryPkg_fromJson_x3f___closed__3_value;
static const lean_string_object l_Lake_RegistryPkg_fromJson_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "fullName"};
static const lean_object* l_Lake_RegistryPkg_fromJson_x3f___closed__4 = (const lean_object*)&l_Lake_RegistryPkg_fromJson_x3f___closed__4_value;
static const lean_string_object l_Lake_RegistryPkg_fromJson_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "property not found: fullName"};
static const lean_object* l_Lake_RegistryPkg_fromJson_x3f___closed__5 = (const lean_object*)&l_Lake_RegistryPkg_fromJson_x3f___closed__5_value;
static const lean_string_object l_Lake_RegistryPkg_fromJson_x3f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fullName: "};
static const lean_object* l_Lake_RegistryPkg_fromJson_x3f___closed__6 = (const lean_object*)&l_Lake_RegistryPkg_fromJson_x3f___closed__6_value;
static const lean_array_object l_Lake_RegistryPkg_fromJson_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_RegistryPkg_fromJson_x3f___closed__7 = (const lean_object*)&l_Lake_RegistryPkg_fromJson_x3f___closed__7_value;
static const lean_string_object l_Lake_RegistryPkg_fromJson_x3f___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "sources"};
static const lean_object* l_Lake_RegistryPkg_fromJson_x3f___closed__8 = (const lean_object*)&l_Lake_RegistryPkg_fromJson_x3f___closed__8_value;
static const lean_string_object l_Lake_RegistryPkg_fromJson_x3f___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "sources: "};
static const lean_object* l_Lake_RegistryPkg_fromJson_x3f___closed__9 = (const lean_object*)&l_Lake_RegistryPkg_fromJson_x3f___closed__9_value;
LEAN_EXPORT struct lean_results_1 l_Lake_RegistryPkg_fromJson_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lake_RegistryPkg_fromJson_x3f___boxed(lean_object*);
static const lean_closure_object l_Lake_RegistryPkg_instFromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_RegistryPkg_fromJson_x3f___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_RegistryPkg_instFromJson___closed__0 = (const lean_object*)&l_Lake_RegistryPkg_instFromJson___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_RegistryPkg_instFromJson = (const lean_object*)&l_Lake_RegistryPkg_instFromJson___closed__0_value;
static const lean_string_object l_Lake_Reservoir_pkgApiUrl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "/packages/"};
static const lean_object* l_Lake_Reservoir_pkgApiUrl___closed__0 = (const lean_object*)&l_Lake_Reservoir_pkgApiUrl___closed__0_value;
static const lean_string_object l_Lake_Reservoir_pkgApiUrl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "/"};
static const lean_object* l_Lake_Reservoir_pkgApiUrl___closed__1 = (const lean_object*)&l_Lake_Reservoir_pkgApiUrl___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_Reservoir_pkgApiUrl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Reservoir_pkgApiUrl___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Option_fromJson_x3f___at___00Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0_spec__1___closed__0 = (const lean_object*)&l_Lean_Option_fromJson_x3f___at___00Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0_spec__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0_spec__1___boxed(lean_object*);
static const lean_ctor_object l_Lean_Option_fromJson_x3f___at___00Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0_spec__0___closed__0 = (const lean_object*)&l_Lean_Option_fromJson_x3f___at___00Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0_spec__0___boxed(lean_object*);
static const lean_string_object l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "data"};
static const lean_object* l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__0 = (const lean_object*)&l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__0_value;
static const lean_string_object l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "error"};
static const lean_object* l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__1 = (const lean_object*)&l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__1_value;
static const lean_string_object l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "error: "};
static const lean_object* l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__2 = (const lean_object*)&l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__2_value;
static const lean_string_object l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "status"};
static const lean_object* l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__3 = (const lean_object*)&l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__3_value;
static const lean_string_object l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "property not found: status"};
static const lean_object* l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__4 = (const lean_object*)&l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__4_value;
static const lean_ctor_object l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__4_value)}};
static const lean_object* l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__5 = (const lean_object*)&l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__5_value;
static const lean_string_object l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "status: "};
static const lean_object* l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__6 = (const lean_object*)&l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__6_value;
static const lean_string_object l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "message"};
static const lean_object* l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__7 = (const lean_object*)&l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__7_value;
static const lean_string_object l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "property not found: message"};
static const lean_object* l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__8 = (const lean_object*)&l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__8_value;
static const lean_ctor_object l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__8_value)}};
static const lean_object* l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__9 = (const lean_object*)&l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__9_value;
static const lean_string_object l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "message: "};
static const lean_object* l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__10 = (const lean_object*)&l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__10_value;
LEAN_EXPORT struct lean_results_1 l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___boxed(lean_object*);
static const lean_string_object l_Lake_Reservoir_fetchPkg_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 58, .m_capacity = 58, .m_length = 57, .m_data = ": Reservoir lookup failed; server returned invalid JSON: "};
static const lean_object* l_Lake_Reservoir_fetchPkg_x3f___closed__0 = (const lean_object*)&l_Lake_Reservoir_fetchPkg_x3f___closed__0_value;
static const lean_string_object l_Lake_Reservoir_fetchPkg_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = ": Reservoir responded with:\n"};
static const lean_object* l_Lake_Reservoir_fetchPkg_x3f___closed__1 = (const lean_object*)&l_Lake_Reservoir_fetchPkg_x3f___closed__1_value;
static const lean_string_object l_Lake_Reservoir_fetchPkg_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 62, .m_capacity = 62, .m_length = 61, .m_data = ": Reservoir lookup failed; server returned unsupported JSON: "};
static const lean_object* l_Lake_Reservoir_fetchPkg_x3f___closed__2 = (const lean_object*)&l_Lake_Reservoir_fetchPkg_x3f___closed__2_value;
static const lean_string_object l_Lake_Reservoir_fetchPkg_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = ": Reservoir lookup failed: "};
static const lean_object* l_Lake_Reservoir_fetchPkg_x3f___closed__3 = (const lean_object*)&l_Lake_Reservoir_fetchPkg_x3f___closed__3_value;
static const lean_string_object l_Lake_Reservoir_fetchPkg_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = ": Reservoir lookup failed"};
static const lean_object* l_Lake_Reservoir_fetchPkg_x3f___closed__4 = (const lean_object*)&l_Lake_Reservoir_fetchPkg_x3f___closed__4_value;
LEAN_EXPORT lean_object* l_Lake_Reservoir_fetchPkg_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Reservoir_fetchPkg_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_RegistryVer_fromJson_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "invalid registry version: "};
static const lean_object* l_Lake_RegistryVer_fromJson_x3f___closed__0 = (const lean_object*)&l_Lake_RegistryVer_fromJson_x3f___closed__0_value;
static const lean_string_object l_Lake_RegistryVer_fromJson_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "version: "};
static const lean_object* l_Lake_RegistryVer_fromJson_x3f___closed__1 = (const lean_object*)&l_Lake_RegistryVer_fromJson_x3f___closed__1_value;
static const lean_string_object l_Lake_RegistryVer_fromJson_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "version"};
static const lean_object* l_Lake_RegistryVer_fromJson_x3f___closed__2 = (const lean_object*)&l_Lake_RegistryVer_fromJson_x3f___closed__2_value;
static const lean_string_object l_Lake_RegistryVer_fromJson_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "property not found: version"};
static const lean_object* l_Lake_RegistryVer_fromJson_x3f___closed__3 = (const lean_object*)&l_Lake_RegistryVer_fromJson_x3f___closed__3_value;
static const lean_string_object l_Lake_RegistryVer_fromJson_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "revision"};
static const lean_object* l_Lake_RegistryVer_fromJson_x3f___closed__4 = (const lean_object*)&l_Lake_RegistryVer_fromJson_x3f___closed__4_value;
static const lean_string_object l_Lake_RegistryVer_fromJson_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "property not found: revision"};
static const lean_object* l_Lake_RegistryVer_fromJson_x3f___closed__5 = (const lean_object*)&l_Lake_RegistryVer_fromJson_x3f___closed__5_value;
static const lean_string_object l_Lake_RegistryVer_fromJson_x3f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "revision: "};
static const lean_object* l_Lake_RegistryVer_fromJson_x3f___closed__6 = (const lean_object*)&l_Lake_RegistryVer_fromJson_x3f___closed__6_value;
LEAN_EXPORT struct lean_results_1 l_Lake_RegistryVer_fromJson_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lake_RegistryVer_fromJson_x3f___boxed(lean_object*);
static const lean_closure_object l_Lake_instFromJsonRegistryVer___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_RegistryVer_fromJson_x3f___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instFromJsonRegistryVer___closed__0 = (const lean_object*)&l_Lake_instFromJsonRegistryVer___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instFromJsonRegistryVer = (const lean_object*)&l_Lake_instFromJsonRegistryVer___closed__0_value;
static const lean_string_object l_Lake_Reservoir_pkgVersionsApiUrl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "/versions"};
static const lean_object* l_Lake_Reservoir_pkgVersionsApiUrl___closed__0 = (const lean_object*)&l_Lake_Reservoir_pkgVersionsApiUrl___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Reservoir_pkgVersionsApiUrl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Reservoir_pkgVersionsApiUrl___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkgVersions_spec__0_spec__0_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkgVersions_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkgVersions_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkgVersions_spec__0_spec__0___boxed(lean_object*);
static const lean_ctor_object l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkgVersions_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__4_value)}};
static const lean_object* l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkgVersions_spec__0___closed__0 = (const lean_object*)&l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkgVersions_spec__0___closed__0_value;
static const lean_ctor_object l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkgVersions_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__8_value)}};
static const lean_object* l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkgVersions_spec__0___closed__1 = (const lean_object*)&l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkgVersions_spec__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkgVersions_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkgVersions_spec__0___boxed(lean_object*);
static const lean_string_object l_Lake_Reservoir_fetchPkgVersions___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = ": Reservoir lookup failed (code: "};
static const lean_object* l_Lake_Reservoir_fetchPkgVersions___closed__0 = (const lean_object*)&l_Lake_Reservoir_fetchPkgVersions___closed__0_value;
static const lean_string_object l_Lake_Reservoir_fetchPkgVersions___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "): "};
static const lean_object* l_Lake_Reservoir_fetchPkgVersions___closed__1 = (const lean_object*)&l_Lake_Reservoir_fetchPkgVersions___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_Reservoir_fetchPkgVersions(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Reservoir_fetchPkgVersions___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RegistrySrc_ctorIdx___impl(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Lake_RegistrySrc_ctorIdx___impl___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Lake_RegistrySrc_ctorIdx___impl(v_x_3_);
lean_dec_ref(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Lake_RegistrySrc_ctorElim___redArg(lean_object* v_t_5_, lean_object* v_k_6_){
_start:
{
if (lean_ptr_tag(v_t_5_) == 0)
{
lean_object* v_data_7_; lean_object* v_url_8_; lean_object* v_githubUrl_x3f_9_; lean_object* v_defaultBranch_x3f_10_; lean_object* v_subDir_x3f_11_; lean_object* v___x_12_; 
v_data_7_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_data_7_);
v_url_8_ = lean_ctor_get(v_t_5_, 1);
lean_inc_ref(v_url_8_);
v_githubUrl_x3f_9_ = lean_ctor_get(v_t_5_, 2);
lean_inc(v_githubUrl_x3f_9_);
v_defaultBranch_x3f_10_ = lean_ctor_get(v_t_5_, 3);
lean_inc(v_defaultBranch_x3f_10_);
v_subDir_x3f_11_ = lean_ctor_get(v_t_5_, 4);
lean_inc(v_subDir_x3f_11_);
lean_dec_ref_known(v_t_5_, 5);
v___x_12_ = lean_apply_5(v_k_6_, v_data_7_, v_url_8_, v_githubUrl_x3f_9_, v_defaultBranch_x3f_10_, v_subDir_x3f_11_);
return v___x_12_;
}
else
{
lean_object* v_data_13_; lean_object* v___x_14_; 
v_data_13_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_data_13_);
lean_dec_ref_known(v_t_5_, 1);
v___x_14_ = lean_apply_1(v_k_6_, v_data_13_);
return v___x_14_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_RegistrySrc_ctorElim(lean_object* v_motive_15_, lean_object* v_ctorIdx_16_, lean_object* v_t_17_, lean_object* v_h_18_, lean_object* v_k_19_){
_start:
{
lean_object* v___x_20_; 
v___x_20_ = l_Lake_RegistrySrc_ctorElim___redArg(v_t_17_, v_k_19_);
return v___x_20_;
}
}
LEAN_EXPORT lean_object* l_Lake_RegistrySrc_ctorElim___boxed(lean_object* v_motive_21_, lean_object* v_ctorIdx_22_, lean_object* v_t_23_, lean_object* v_h_24_, lean_object* v_k_25_){
_start:
{
lean_object* v_res_26_; 
v_res_26_ = l_Lake_RegistrySrc_ctorElim(v_motive_21_, v_ctorIdx_22_, v_t_23_, v_h_24_, v_k_25_);
lean_dec(v_ctorIdx_22_);
return v_res_26_;
}
}
LEAN_EXPORT lean_object* l_Lake_RegistrySrc_git_elim___redArg(lean_object* v_t_27_, lean_object* v_git_28_){
_start:
{
lean_object* v___x_29_; 
v___x_29_ = l_Lake_RegistrySrc_ctorElim___redArg(v_t_27_, v_git_28_);
return v___x_29_;
}
}
LEAN_EXPORT lean_object* l_Lake_RegistrySrc_git_elim(lean_object* v_motive_30_, lean_object* v_t_31_, lean_object* v_h_32_, lean_object* v_git_33_){
_start:
{
lean_object* v___x_34_; 
v___x_34_ = l_Lake_RegistrySrc_ctorElim___redArg(v_t_31_, v_git_33_);
return v___x_34_;
}
}
LEAN_EXPORT lean_object* l_Lake_RegistrySrc_other_elim___redArg(lean_object* v_t_35_, lean_object* v_other_36_){
_start:
{
lean_object* v___x_37_; 
v___x_37_ = l_Lake_RegistrySrc_ctorElim___redArg(v_t_35_, v_other_36_);
return v___x_37_;
}
}
LEAN_EXPORT lean_object* l_Lake_RegistrySrc_other_elim(lean_object* v_motive_38_, lean_object* v_t_39_, lean_object* v_h_40_, lean_object* v_other_41_){
_start:
{
lean_object* v___x_42_; 
v___x_42_ = l_Lake_RegistrySrc_ctorElim___redArg(v_t_39_, v_other_41_);
return v___x_42_;
}
}
LEAN_EXPORT uint8_t l_Lake_RegistrySrc_isGit(lean_object* v_src_50_){
_start:
{
if (lean_ptr_tag(v_src_50_) == 0)
{
uint8_t v___x_51_; 
v___x_51_ = 1;
return v___x_51_;
}
else
{
uint8_t v___x_52_; 
v___x_52_ = 0;
return v___x_52_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_RegistrySrc_isGit___boxed(lean_object* v_src_53_){
_start:
{
uint8_t v_res_54_; lean_object* v_r_55_; 
v_res_54_ = l_Lake_RegistrySrc_isGit(v_src_53_);
lean_dec_ref(v_src_53_);
v_r_55_ = lean_box(v_res_54_);
return v_r_55_;
}
}
LEAN_EXPORT lean_object* l_Lake_RegistrySrc_data(lean_object* v_src_56_){
_start:
{
lean_object* v_data_57_; 
v_data_57_ = lean_ctor_get(v_src_56_, 0);
lean_inc(v_data_57_);
return v_data_57_;
}
}
LEAN_EXPORT lean_object* l_Lake_RegistrySrc_data___boxed(lean_object* v_src_58_){
_start:
{
lean_object* v_res_59_; 
v_res_59_ = l_Lake_RegistrySrc_data(v_src_58_);
lean_dec_ref(v_src_58_);
return v_res_59_;
}
}
LEAN_EXPORT lean_object* l_Lake_RegistrySrc_toJson(lean_object* v_src_60_){
_start:
{
if (lean_ptr_tag(v_src_60_) == 0)
{
lean_object* v_data_61_; lean_object* v___x_62_; 
v_data_61_ = lean_ctor_get(v_src_60_, 0);
lean_inc(v_data_61_);
lean_dec_ref_known(v_src_60_, 5);
v___x_62_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_62_, 0, v_data_61_);
return v___x_62_;
}
else
{
lean_object* v_data_63_; lean_object* v___x_65_; uint8_t v_isShared_66_; uint8_t v_isSharedCheck_70_; 
v_data_63_ = lean_ctor_get(v_src_60_, 0);
v_isSharedCheck_70_ = !lean_is_exclusive(v_src_60_);
if (v_isSharedCheck_70_ == 0)
{
v___x_65_ = v_src_60_;
v_isShared_66_ = v_isSharedCheck_70_;
goto v_resetjp_64_;
}
else
{
lean_inc(v_data_63_);
lean_dec(v_src_60_);
v___x_65_ = lean_box(0);
v_isShared_66_ = v_isSharedCheck_70_;
goto v_resetjp_64_;
}
v_resetjp_64_:
{
lean_object* v___x_68_; 
if (v_isShared_66_ == 0)
{
lean_ctor_set_tag(v___x_65_, 5);
v___x_68_ = v___x_65_;
goto v_reusejp_67_;
}
else
{
lean_object* v_reuseFailAlloc_69_; 
v_reuseFailAlloc_69_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v_reuseFailAlloc_69_, 0, v_data_63_);
v___x_68_ = v_reuseFailAlloc_69_;
goto v_reusejp_67_;
}
v_reusejp_67_:
{
return v___x_68_;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lake_RegistrySrc_fromJson_x3f_spec__0(lean_object* v_x_75_){
_start:
{
if (lean_obj_tag(v_x_75_) == 0)
{
lean_object* v___x_76_; 
v___x_76_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00Lake_RegistrySrc_fromJson_x3f_spec__0___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_76_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_76_);
lean_dec_ref(v___x_76_);
return _res;
}
else
{
lean_object* v___y_77_; uint8_t v___y_78_; 
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v_x_75_);
v___y_77_ = _res.v0;
v___y_78_ = _res.v1;
}
if (v___y_78_ == 0)
{
uint8_t v_tag_79_; 
v_tag_79_ = 0;
struct lean_results_1 _res = {v___y_77_, v_tag_79_};
return _res;
}
else
{
lean_object* v___x_80_; uint8_t v_tag_81_; 
v___x_80_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_80_, 0, v___y_77_);
v_tag_81_ = 1;
struct lean_results_1 _res = {v___x_80_, v_tag_81_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_RegistrySrc_fromJson_x3f_spec__0___boxed(lean_object* v_x_82_){
_start:
{
lean_object* v_res_83_; 
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lake_RegistrySrc_fromJson_x3f_spec__0(v_x_82_);
v_res_83_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_83_, 0, _res.v0);
}
lean_dec(v_x_82_);
return v_res_83_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lake_RegistrySrc_fromJson_x3f_spec__1(lean_object* v_x_84_){
_start:
{
if (lean_obj_tag(v_x_84_) == 0)
{
lean_object* v___x_85_; 
v___x_85_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00Lake_RegistrySrc_fromJson_x3f_spec__0___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_85_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_85_);
lean_dec_ref(v___x_85_);
return _res;
}
else
{
lean_object* v___y_86_; uint8_t v___y_87_; 
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v_x_84_);
v___y_86_ = _res.v0;
v___y_87_ = _res.v1;
}
if (v___y_87_ == 0)
{
uint8_t v_tag_88_; 
v_tag_88_ = 0;
struct lean_results_1 _res = {v___y_86_, v_tag_88_};
return _res;
}
else
{
lean_object* v___x_89_; uint8_t v_tag_90_; 
v___x_89_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_89_, 0, v___y_86_);
v_tag_90_ = 1;
struct lean_results_1 _res = {v___x_89_, v_tag_90_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_RegistrySrc_fromJson_x3f_spec__1___boxed(lean_object* v_x_91_){
_start:
{
lean_object* v_res_92_; 
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lake_RegistrySrc_fromJson_x3f_spec__1(v_x_91_);
v_res_92_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_92_, 0, _res.v0);
}
lean_dec(v_x_91_);
return v_res_92_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_RegistrySrc_fromJson_x3f(lean_object* v_val_105_){
_start:
{
lean_object* v_a_107_; lean_object* v___y_111_; uint8_t v___y_112_; 
{
struct lean_results_1 _res = l_Lean_Json_getObj_x3f(v_val_105_);
v___y_111_ = _res.v0;
v___y_112_ = _res.v1;
}
if (v___y_112_ == 0)
{
v_a_107_ = v___y_111_;
goto v___jp_106_;
}
else
{
lean_object* v___x_116_; lean_object* v___x_117_; 
v___x_116_ = ((lean_object*)(l_Lake_RegistrySrc_fromJson_x3f___closed__1));
v___x_117_ = l_Lake_JsonObject_getJson_x3f(v___y_111_, v___x_116_);
if (!lean_is_scalar(v___x_117_))
{
lean_object* v_val_118_; lean_object* v___y_119_; uint8_t v___y_120_; 
v_val_118_ = lean_ctor_get(v___x_117_, 0);
lean_inc(v_val_118_);
lean_dec_ref_known(v___x_117_, 1);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lake_RegistrySrc_fromJson_x3f_spec__0(v_val_118_);
v___y_119_ = _res.v0;
v___y_120_ = _res.v1;
}
lean_dec(v_val_118_);
if (v___y_120_ == 0)
{
lean_object* v___x_121_; lean_object* v___x_122_; 
lean_dec(v___y_111_);
v___x_121_ = ((lean_object*)(l_Lake_RegistrySrc_fromJson_x3f___closed__2));
v___x_122_ = lean_string_append(v___x_121_, v___y_119_);
lean_dec(v___y_119_);
v_a_107_ = v___x_122_;
goto v___jp_106_;
}
else
{
if (lean_obj_tag(v___y_119_) == 1)
{
lean_object* v_val_123_; lean_object* v___y_125_; lean_object* v___y_126_; lean_object* v_a_127_; lean_object* v___y_131_; lean_object* v_a_132_; lean_object* v_a_142_; lean_object* v___x_151_; lean_object* v___x_152_; 
v_val_123_ = lean_ctor_get(v___y_119_, 0);
lean_inc(v_val_123_);
lean_dec_ref_known(v___y_119_, 1);
v___x_151_ = ((lean_object*)(l_Lake_RegistrySrc_fromJson_x3f___closed__7));
v___x_152_ = l_Lake_JsonObject_getJson_x3f(v___y_111_, v___x_151_);
if (!lean_is_scalar(v___x_152_))
{
lean_object* v_val_154_; lean_object* v___y_155_; uint8_t v___y_156_; 
v_val_154_ = lean_ctor_get(v___x_152_, 0);
lean_inc(v_val_154_);
lean_dec_ref_known(v___x_152_, 1);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lake_RegistrySrc_fromJson_x3f_spec__0(v_val_154_);
v___y_155_ = _res.v0;
v___y_156_ = _res.v1;
}
lean_dec(v_val_154_);
if (v___y_156_ == 0)
{
lean_object* v___x_157_; lean_object* v___x_158_; 
lean_dec(v_val_123_);
lean_dec(v___y_111_);
v___x_157_ = ((lean_object*)(l_Lake_RegistrySrc_fromJson_x3f___closed__8));
v___x_158_ = lean_string_append(v___x_157_, v___y_155_);
lean_dec(v___y_155_);
v_a_107_ = v___x_158_;
goto v___jp_106_;
}
else
{
if (!lean_is_scalar(v___y_155_))
{
lean_object* v_val_159_; lean_object* v___x_160_; uint8_t v___x_161_; 
v_val_159_ = lean_ctor_get(v___y_155_, 0);
lean_inc(v_val_159_);
lean_dec_ref_known(v___y_155_, 1);
v___x_160_ = ((lean_object*)(l_Lake_RegistrySrc_fromJson_x3f___closed__9));
v___x_161_ = lean_string_dec_eq(v_val_159_, v___x_160_);
lean_dec(v_val_159_);
if (v___x_161_ == 0)
{
lean_object* v___x_162_; 
v___x_162_ = lean_box(0);
v_a_142_ = v___x_162_;
goto v___jp_141_;
}
else
{
lean_object* v___x_163_; lean_object* v___x_164_; 
v___x_163_ = ((lean_object*)(l_Lake_RegistrySrc_fromJson_x3f___closed__10));
v___x_164_ = l_Lake_JsonObject_getJson_x3f(v___y_111_, v___x_163_);
if (!lean_is_scalar(v___x_164_))
{
lean_object* v_val_166_; lean_object* v___y_167_; uint8_t v___y_168_; 
v_val_166_ = lean_ctor_get(v___x_164_, 0);
lean_inc(v_val_166_);
lean_dec_ref_known(v___x_164_, 1);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lake_RegistrySrc_fromJson_x3f_spec__0(v_val_166_);
v___y_167_ = _res.v0;
v___y_168_ = _res.v1;
}
lean_dec(v_val_166_);
if (v___y_168_ == 0)
{
lean_object* v___x_169_; lean_object* v___x_170_; 
lean_dec(v_val_123_);
lean_dec(v___y_111_);
v___x_169_ = ((lean_object*)(l_Lake_RegistrySrc_fromJson_x3f___closed__11));
v___x_170_ = lean_string_append(v___x_169_, v___y_167_);
lean_dec(v___y_167_);
v_a_107_ = v___x_170_;
goto v___jp_106_;
}
else
{
v_a_142_ = v___y_167_;
goto v___jp_141_;
}
}
else
{
lean_object* v___x_165_; 
v___x_165_ = lean_box(0);
v_a_142_ = v___x_165_;
goto v___jp_141_;
}
}
}
else
{
v_a_142_ = v___y_155_;
goto v___jp_141_;
}
}
}
else
{
lean_object* v___x_153_; 
v___x_153_ = lean_box(0);
v_a_142_ = v___x_153_;
goto v___jp_141_;
}
v___jp_124_:
{
lean_object* v___x_128_; uint8_t v_tag_129_; 
v___x_128_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_128_, 0, v___y_111_);
lean_ctor_set(v___x_128_, 1, v_val_123_);
lean_ctor_set(v___x_128_, 2, v___y_126_);
lean_ctor_set(v___x_128_, 3, v___y_125_);
lean_ctor_set(v___x_128_, 4, v_a_127_);
v_tag_129_ = 1;
struct lean_results_1 _res = {v___x_128_, v_tag_129_};
return _res;
}
v___jp_130_:
{
lean_object* v___x_133_; lean_object* v___x_134_; 
v___x_133_ = ((lean_object*)(l_Lake_RegistrySrc_fromJson_x3f___closed__3));
v___x_134_ = l_Lake_JsonObject_getJson_x3f(v___y_111_, v___x_133_);
if (!lean_is_scalar(v___x_134_))
{
lean_object* v_val_136_; lean_object* v___y_137_; uint8_t v___y_138_; 
v_val_136_ = lean_ctor_get(v___x_134_, 0);
lean_inc(v_val_136_);
lean_dec_ref_known(v___x_134_, 1);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lake_RegistrySrc_fromJson_x3f_spec__1(v_val_136_);
v___y_137_ = _res.v0;
v___y_138_ = _res.v1;
}
lean_dec(v_val_136_);
if (v___y_138_ == 0)
{
lean_object* v___x_139_; lean_object* v___x_140_; 
lean_dec(v_a_132_);
lean_dec(v___y_131_);
lean_dec(v_val_123_);
lean_dec(v___y_111_);
v___x_139_ = ((lean_object*)(l_Lake_RegistrySrc_fromJson_x3f___closed__4));
v___x_140_ = lean_string_append(v___x_139_, v___y_137_);
lean_dec(v___y_137_);
v_a_107_ = v___x_140_;
goto v___jp_106_;
}
else
{
v___y_125_ = v_a_132_;
v___y_126_ = v___y_131_;
v_a_127_ = v___y_137_;
goto v___jp_124_;
}
}
else
{
lean_object* v___x_135_; 
v___x_135_ = lean_box(0);
v___y_125_ = v_a_132_;
v___y_126_ = v___y_131_;
v_a_127_ = v___x_135_;
goto v___jp_124_;
}
}
v___jp_141_:
{
lean_object* v___x_143_; lean_object* v___x_144_; 
v___x_143_ = ((lean_object*)(l_Lake_RegistrySrc_fromJson_x3f___closed__5));
v___x_144_ = l_Lake_JsonObject_getJson_x3f(v___y_111_, v___x_143_);
if (!lean_is_scalar(v___x_144_))
{
lean_object* v_val_146_; lean_object* v___y_147_; uint8_t v___y_148_; 
v_val_146_ = lean_ctor_get(v___x_144_, 0);
lean_inc(v_val_146_);
lean_dec_ref_known(v___x_144_, 1);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lake_RegistrySrc_fromJson_x3f_spec__0(v_val_146_);
v___y_147_ = _res.v0;
v___y_148_ = _res.v1;
}
lean_dec(v_val_146_);
if (v___y_148_ == 0)
{
lean_object* v___x_149_; lean_object* v___x_150_; 
lean_dec(v_a_142_);
lean_dec(v_val_123_);
lean_dec(v___y_111_);
v___x_149_ = ((lean_object*)(l_Lake_RegistrySrc_fromJson_x3f___closed__6));
v___x_150_ = lean_string_append(v___x_149_, v___y_147_);
lean_dec(v___y_147_);
v_a_107_ = v___x_150_;
goto v___jp_106_;
}
else
{
v___y_131_ = v_a_142_;
v_a_132_ = v___y_147_;
goto v___jp_130_;
}
}
else
{
lean_object* v___x_145_; 
v___x_145_ = lean_box(0);
v___y_131_ = v_a_142_;
v_a_132_ = v___x_145_;
goto v___jp_130_;
}
}
}
else
{
lean_dec(v___y_119_);
goto v___jp_113_;
}
}
}
else
{
goto v___jp_113_;
}
v___jp_113_:
{
lean_object* v___x_114_; uint8_t v_tag_115_; 
v___x_114_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_114_, 0, v___y_111_);
v_tag_115_ = 1;
struct lean_results_1 _res = {v___x_114_, v_tag_115_};
return _res;
}
}
v___jp_106_:
{
lean_object* v___x_108_; lean_object* v___x_109_; uint8_t v_tag_110_; 
v___x_108_ = ((lean_object*)(l_Lake_RegistrySrc_fromJson_x3f___closed__0));
v___x_109_ = lean_string_append(v___x_108_, v_a_107_);
lean_dec_ref(v_a_107_);
v_tag_110_ = 0;
struct lean_results_1 _res = {v___x_109_, v_tag_110_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_RegistrySrc_fromJson_x3f___boxed(lean_object* v_val_171_){
_start:
{
lean_object* v_res_172_; 
{
struct lean_results_1 _res = l_Lake_RegistrySrc_fromJson_x3f(v_val_171_);
v_res_172_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_172_, 0, _res.v0);
}
lean_dec(v_val_171_);
return v_res_172_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_RegistryPkg_gitSrc_x3f_spec__0(lean_object* v_as_186_, size_t v_sz_187_, size_t v_i_188_, lean_object* v_b_189_){
_start:
{
uint8_t v___x_190_; 
v___x_190_ = lean_usize_dec_lt(v_i_188_, v_sz_187_);
if (v___x_190_ == 0)
{
lean_inc_ref(v_b_189_);
return v_b_189_;
}
else
{
lean_object* v___x_191_; lean_object* v_a_192_; uint8_t v___x_193_; 
v___x_191_ = lean_box(0);
v_a_192_ = lean_array_uget_borrowed(v_as_186_, v_i_188_);
v___x_193_ = l_Lake_RegistrySrc_isGit(v_a_192_);
if (v___x_193_ == 0)
{
lean_object* v___x_194_; size_t v___x_195_; size_t v___x_196_; 
v___x_194_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_RegistryPkg_gitSrc_x3f_spec__0___closed__0));
v___x_195_ = ((size_t)1ULL);
v___x_196_ = lean_usize_add(v_i_188_, v___x_195_);
v_i_188_ = v___x_196_;
v_b_189_ = v___x_194_;
goto _start;
}
else
{
lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; 
lean_inc(v_a_192_);
v___x_198_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_198_, 0, v_a_192_);
v___x_199_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_199_, 0, v___x_198_);
v___x_200_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_200_, 0, v___x_199_);
lean_ctor_set(v___x_200_, 1, v___x_191_);
return v___x_200_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_RegistryPkg_gitSrc_x3f_spec__0___boxed(lean_object* v_as_201_, lean_object* v_sz_202_, lean_object* v_i_203_, lean_object* v_b_204_){
_start:
{
size_t v_sz_boxed_205_; size_t v_i_boxed_206_; lean_object* v_res_207_; 
v_sz_boxed_205_ = lean_unbox_usize(v_sz_202_);
lean_dec(v_sz_202_);
v_i_boxed_206_ = lean_unbox_usize(v_i_203_);
lean_dec(v_i_203_);
v_res_207_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_RegistryPkg_gitSrc_x3f_spec__0(v_as_201_, v_sz_boxed_205_, v_i_boxed_206_, v_b_204_);
lean_dec_ref(v_b_204_);
lean_dec_ref(v_as_201_);
return v_res_207_;
}
}
LEAN_EXPORT lean_object* l_Lake_RegistryPkg_gitSrc_x3f(lean_object* v_pkg_208_){
_start:
{
lean_object* v_sources_209_; lean_object* v___x_210_; lean_object* v___x_211_; size_t v_sz_212_; size_t v___x_213_; lean_object* v___x_214_; lean_object* v_fst_215_; 
v_sources_209_ = lean_ctor_get(v_pkg_208_, 2);
v___x_210_ = lean_box(0);
v___x_211_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_RegistryPkg_gitSrc_x3f_spec__0___closed__0));
v_sz_212_ = lean_array_size(v_sources_209_);
v___x_213_ = ((size_t)0ULL);
v___x_214_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_RegistryPkg_gitSrc_x3f_spec__0(v_sources_209_, v_sz_212_, v___x_213_, v___x_211_);
v_fst_215_ = lean_ctor_get(v___x_214_, 0);
lean_inc(v_fst_215_);
lean_dec_ref(v___x_214_);
if (!lean_is_scalar(v_fst_215_))
{
lean_object* v_val_216_; 
v_val_216_ = lean_ctor_get(v_fst_215_, 0);
lean_inc(v_val_216_);
lean_dec_ref_known(v_fst_215_, 1);
return v_val_216_;
}
else
{
return v___x_210_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_RegistryPkg_gitSrc_x3f___boxed(lean_object* v_pkg_217_){
_start:
{
lean_object* v_res_218_; 
v_res_218_ = l_Lake_RegistryPkg_gitSrc_x3f(v_pkg_217_);
lean_dec_ref(v_pkg_217_);
return v_res_218_;
}
}
LEAN_EXPORT lean_object* l_Lake_RegistryPkg_toJson(lean_object* v_src_219_){
_start:
{
lean_object* v_data_220_; 
v_data_220_ = lean_ctor_get(v_src_219_, 3);
lean_inc(v_data_220_);
return v_data_220_;
}
}
LEAN_EXPORT lean_object* l_Lake_RegistryPkg_toJson___boxed(lean_object* v_src_221_){
_start:
{
lean_object* v_res_222_; 
v_res_222_ = l_Lake_RegistryPkg_toJson(v_src_221_);
lean_dec_ref(v_src_221_);
return v_res_222_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_RegistryPkg_fromJson_x3f_spec__1_spec__1_spec__2(size_t v_sz_225_, size_t v_i_226_, lean_object* v_bs_227_){
_start:
{
uint8_t v___x_228_; 
v___x_228_ = lean_usize_dec_lt(v_i_226_, v_sz_225_);
if (v___x_228_ == 0)
{
uint8_t v_tag_229_; 
v_tag_229_ = 1;
struct lean_results_1 _res = {v_bs_227_, v_tag_229_};
return _res;
}
else
{
lean_object* v_v_230_; lean_object* v___x_231_; lean_object* v_bs_x27_232_; size_t v___x_233_; size_t v___x_234_; lean_object* v___x_235_; 
v_v_230_ = lean_array_uget(v_bs_227_, v_i_226_);
v___x_231_ = lean_unsigned_to_nat(0u);
v_bs_x27_232_ = lean_array_uset(v_bs_227_, v_i_226_, v___x_231_);
v___x_233_ = ((size_t)1ULL);
v___x_234_ = lean_usize_add(v_i_226_, v___x_233_);
v___x_235_ = lean_array_uset(v_bs_x27_232_, v_i_226_, v_v_230_);
v_i_226_ = v___x_234_;
v_bs_227_ = v___x_235_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_RegistryPkg_fromJson_x3f_spec__1_spec__1_spec__2___boxed(lean_object* v_sz_238_, lean_object* v_i_239_, lean_object* v_bs_240_){
_start:
{
size_t v_sz_boxed_241_; size_t v_i_boxed_242_; lean_object* v_res_243_; 
v_sz_boxed_241_ = lean_unbox_usize(v_sz_238_);
lean_dec(v_sz_238_);
v_i_boxed_242_ = lean_unbox_usize(v_i_239_);
lean_dec(v_i_239_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_RegistryPkg_fromJson_x3f_spec__1_spec__1_spec__2(v_sz_boxed_241_, v_i_boxed_242_, v_bs_240_);
v_res_243_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_243_, 0, _res.v0);
}
return v_res_243_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_RegistryPkg_fromJson_x3f_spec__1_spec__1(lean_object* v_x_246_){
_start:
{
if (lean_obj_tag(v_x_246_) == 4)
{
lean_object* v_elems_247_; size_t v_sz_248_; size_t v___x_249_; 
v_elems_247_ = lean_ctor_get(v_x_246_, 0);
lean_inc_ref(v_elems_247_);
lean_dec_ref_known(v_x_246_, 1);
v_sz_248_ = lean_array_size(v_elems_247_);
v___x_249_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_RegistryPkg_fromJson_x3f_spec__1_spec__1_spec__2(v_sz_248_, v___x_249_, v_elems_247_);
}
else
{
lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; uint8_t v_tag_258_; 
v___x_252_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_RegistryPkg_fromJson_x3f_spec__1_spec__1___closed__0));
v___x_253_ = lean_unsigned_to_nat(80u);
v___x_254_ = l_Lean_Json_pretty(v_x_246_, v___x_253_);
v___x_255_ = lean_string_append(v___x_252_, v___x_254_);
lean_dec_ref(v___x_254_);
v___x_256_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_RegistryPkg_fromJson_x3f_spec__1_spec__1___closed__1));
v___x_257_ = lean_string_append(v___x_255_, v___x_256_);
v_tag_258_ = 0;
struct lean_results_1 _res = {v___x_257_, v_tag_258_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_RegistryPkg_fromJson_x3f_spec__1_spec__1___boxed(lean_object* v_x_259_){
_start:
{
lean_object* v_res_260_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_RegistryPkg_fromJson_x3f_spec__1_spec__1(v_x_259_);
v_res_260_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_260_, 0, _res.v0);
}
return v_res_260_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lake_RegistryPkg_fromJson_x3f_spec__1(lean_object* v_x_263_){
_start:
{
if (lean_obj_tag(v_x_263_) == 0)
{
lean_object* v___x_264_; 
v___x_264_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00Lake_RegistryPkg_fromJson_x3f_spec__1___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_264_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_264_);
lean_dec_ref(v___x_264_);
return _res;
}
else
{
lean_object* v___y_265_; uint8_t v___y_266_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_RegistryPkg_fromJson_x3f_spec__1_spec__1(v_x_263_);
v___y_265_ = _res.v0;
v___y_266_ = _res.v1;
}
if (v___y_266_ == 0)
{
uint8_t v_tag_267_; 
v_tag_267_ = 0;
struct lean_results_1 _res = {v___y_265_, v_tag_267_};
return _res;
}
else
{
lean_object* v___x_268_; uint8_t v_tag_269_; 
v___x_268_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_268_, 0, v___y_265_);
v_tag_269_ = 1;
struct lean_results_1 _res = {v___x_268_, v_tag_269_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_RegistryPkg_fromJson_x3f_spec__1___boxed(lean_object* v_x_270_){
_start:
{
lean_object* v_res_271_; 
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lake_RegistryPkg_fromJson_x3f_spec__1(v_x_270_);
v_res_271_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_271_, 0, _res.v0);
}
return v_res_271_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_RegistryPkg_fromJson_x3f_spec__0(size_t v_sz_272_, size_t v_i_273_, lean_object* v_bs_274_){
_start:
{
uint8_t v___x_275_; 
v___x_275_ = lean_usize_dec_lt(v_i_273_, v_sz_272_);
if (v___x_275_ == 0)
{
uint8_t v_tag_276_; 
v_tag_276_ = 1;
struct lean_results_1 _res = {v_bs_274_, v_tag_276_};
return _res;
}
else
{
lean_object* v_v_277_; lean_object* v___y_278_; uint8_t v___y_279_; 
v_v_277_ = lean_array_uget_borrowed(v_bs_274_, v_i_273_);
{
struct lean_results_1 _res = l_Lake_RegistrySrc_fromJson_x3f(v_v_277_);
v___y_278_ = _res.v0;
v___y_279_ = _res.v1;
}
if (v___y_279_ == 0)
{
uint8_t v_tag_280_; 
lean_dec_ref(v_bs_274_);
v_tag_280_ = 0;
struct lean_results_1 _res = {v___y_278_, v_tag_280_};
return _res;
}
else
{
lean_object* v___x_281_; lean_object* v_bs_x27_282_; size_t v___x_283_; size_t v___x_284_; lean_object* v___x_285_; 
v___x_281_ = lean_unsigned_to_nat(0u);
v_bs_x27_282_ = lean_array_uset(v_bs_274_, v_i_273_, v___x_281_);
v___x_283_ = ((size_t)1ULL);
v___x_284_ = lean_usize_add(v_i_273_, v___x_283_);
v___x_285_ = lean_array_uset(v_bs_x27_282_, v_i_273_, v___y_278_);
v_i_273_ = v___x_284_;
v_bs_274_ = v___x_285_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_RegistryPkg_fromJson_x3f_spec__0___boxed(lean_object* v_sz_288_, lean_object* v_i_289_, lean_object* v_bs_290_){
_start:
{
size_t v_sz_boxed_291_; size_t v_i_boxed_292_; lean_object* v_res_293_; 
v_sz_boxed_291_ = lean_unbox_usize(v_sz_288_);
lean_dec(v_sz_288_);
v_i_boxed_292_ = lean_unbox_usize(v_i_289_);
lean_dec(v_i_289_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_RegistryPkg_fromJson_x3f_spec__0(v_sz_boxed_291_, v_i_boxed_292_, v_bs_290_);
v_res_293_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_293_, 0, _res.v0);
}
return v_res_293_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_RegistryPkg_fromJson_x3f(lean_object* v_val_305_){
_start:
{
lean_object* v_a_307_; lean_object* v___y_311_; uint8_t v___y_312_; 
{
struct lean_results_1 _res = l_Lean_Json_getObj_x3f(v_val_305_);
v___y_311_ = _res.v0;
v___y_312_ = _res.v1;
}
if (v___y_312_ == 0)
{
v_a_307_ = v___y_311_;
goto v___jp_306_;
}
else
{
lean_object* v___x_313_; lean_object* v___x_314_; 
v___x_313_ = ((lean_object*)(l_Lake_RegistryPkg_fromJson_x3f___closed__1));
v___x_314_ = l_Lake_JsonObject_getJson_x3f(v___y_311_, v___x_313_);
if (!lean_is_scalar(v___x_314_))
{
lean_object* v_val_316_; lean_object* v___y_317_; uint8_t v___y_318_; 
v_val_316_ = lean_ctor_get(v___x_314_, 0);
lean_inc(v_val_316_);
lean_dec_ref_known(v___x_314_, 1);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v_val_316_);
v___y_317_ = _res.v0;
v___y_318_ = _res.v1;
}
lean_dec(v_val_316_);
if (v___y_318_ == 0)
{
lean_object* v___x_319_; lean_object* v___x_320_; 
lean_dec(v___y_311_);
v___x_319_ = ((lean_object*)(l_Lake_RegistryPkg_fromJson_x3f___closed__3));
v___x_320_ = lean_string_append(v___x_319_, v___y_317_);
lean_dec(v___y_317_);
v_a_307_ = v___x_320_;
goto v___jp_306_;
}
else
{
lean_object* v___x_321_; lean_object* v___x_322_; 
v___x_321_ = ((lean_object*)(l_Lake_RegistryPkg_fromJson_x3f___closed__4));
v___x_322_ = l_Lake_JsonObject_getJson_x3f(v___y_311_, v___x_321_);
if (!lean_is_scalar(v___x_322_))
{
lean_object* v_val_324_; lean_object* v___x_326_; uint8_t v_isShared_327_; uint8_t v_isSharedCheck_353_; 
v_val_324_ = lean_ctor_get(v___x_322_, 0);
v_isSharedCheck_353_ = !lean_is_exclusive(v___x_322_);
if (v_isSharedCheck_353_ == 0)
{
v___x_326_ = v___x_322_;
v_isShared_327_ = v_isSharedCheck_353_;
goto v_resetjp_325_;
}
else
{
lean_inc(v_val_324_);
lean_dec(v___x_322_);
v___x_326_ = lean_box(0);
v_isShared_327_ = v_isSharedCheck_353_;
goto v_resetjp_325_;
}
v_resetjp_325_:
{
lean_object* v___y_328_; uint8_t v___y_329_; 
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v_val_324_);
v___y_328_ = _res.v0;
v___y_329_ = _res.v1;
}
lean_dec(v_val_324_);
if (v___y_329_ == 0)
{
lean_object* v___x_330_; lean_object* v___x_331_; 
lean_del_object(v___x_326_);
lean_dec(v___y_317_);
lean_dec(v___y_311_);
v___x_330_ = ((lean_object*)(l_Lake_RegistryPkg_fromJson_x3f___closed__6));
v___x_331_ = lean_string_append(v___x_330_, v___y_328_);
lean_dec(v___y_328_);
v_a_307_ = v___x_331_;
goto v___jp_306_;
}
else
{
lean_object* v_a_333_; lean_object* v___x_345_; lean_object* v___x_346_; 
v___x_345_ = ((lean_object*)(l_Lake_RegistryPkg_fromJson_x3f___closed__8));
v___x_346_ = l_Lake_JsonObject_getJson_x3f(v___y_311_, v___x_345_);
if (!lean_is_scalar(v___x_346_))
{
lean_object* v_val_347_; lean_object* v___y_348_; uint8_t v___y_349_; 
v_val_347_ = lean_ctor_get(v___x_346_, 0);
lean_inc(v_val_347_);
lean_dec_ref_known(v___x_346_, 1);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lake_RegistryPkg_fromJson_x3f_spec__1(v_val_347_);
v___y_348_ = _res.v0;
v___y_349_ = _res.v1;
}
if (v___y_349_ == 0)
{
lean_object* v___x_350_; lean_object* v___x_351_; 
lean_dec(v___y_328_);
lean_del_object(v___x_326_);
lean_dec(v___y_317_);
lean_dec(v___y_311_);
v___x_350_ = ((lean_object*)(l_Lake_RegistryPkg_fromJson_x3f___closed__9));
v___x_351_ = lean_string_append(v___x_350_, v___y_348_);
lean_dec(v___y_348_);
v_a_307_ = v___x_351_;
goto v___jp_306_;
}
else
{
if (!lean_is_scalar(v___y_348_))
{
lean_object* v_val_352_; 
v_val_352_ = lean_ctor_get(v___y_348_, 0);
lean_inc(v_val_352_);
lean_dec_ref_known(v___y_348_, 1);
v_a_333_ = v_val_352_;
goto v___jp_332_;
}
else
{
goto v___jp_343_;
}
}
}
else
{
goto v___jp_343_;
}
v___jp_332_:
{
size_t v_sz_334_; size_t v___x_335_; lean_object* v___y_336_; uint8_t v___y_337_; 
v_sz_334_ = lean_array_size(v_a_333_);
v___x_335_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_RegistryPkg_fromJson_x3f_spec__0(v_sz_334_, v___x_335_, v_a_333_);
v___y_336_ = _res.v0;
v___y_337_ = _res.v1;
}
if (v___y_337_ == 0)
{
lean_dec(v___y_328_);
lean_del_object(v___x_326_);
lean_dec(v___y_317_);
lean_dec(v___y_311_);
v_a_307_ = v___y_336_;
goto v___jp_306_;
}
else
{
lean_object* v___x_339_; 
if (v_isShared_327_ == 0)
{
lean_ctor_set_tag(v___x_326_, 5);
lean_ctor_set(v___x_326_, 0, v___y_311_);
v___x_339_ = v___x_326_;
goto v_reusejp_338_;
}
else
{
lean_object* v_reuseFailAlloc_342_; 
v_reuseFailAlloc_342_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v_reuseFailAlloc_342_, 0, v___y_311_);
v___x_339_ = v_reuseFailAlloc_342_;
goto v_reusejp_338_;
}
v_reusejp_338_:
{
lean_object* v___x_340_; uint8_t v_tag_341_; 
v___x_340_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_340_, 0, v___y_317_);
lean_ctor_set(v___x_340_, 1, v___y_328_);
lean_ctor_set(v___x_340_, 2, v___y_336_);
lean_ctor_set(v___x_340_, 3, v___x_339_);
v_tag_341_ = 1;
struct lean_results_1 _res = {v___x_340_, v_tag_341_};
return _res;
}
}
}
v___jp_343_:
{
lean_object* v___x_344_; 
v___x_344_ = ((lean_object*)(l_Lake_RegistryPkg_fromJson_x3f___closed__7));
v_a_333_ = v___x_344_;
goto v___jp_332_;
}
}
}
}
else
{
lean_object* v___x_323_; 
lean_dec(v___y_317_);
lean_dec(v___y_311_);
v___x_323_ = ((lean_object*)(l_Lake_RegistryPkg_fromJson_x3f___closed__5));
v_a_307_ = v___x_323_;
goto v___jp_306_;
}
}
}
else
{
lean_object* v___x_315_; 
lean_dec(v___y_311_);
v___x_315_ = ((lean_object*)(l_Lake_RegistryPkg_fromJson_x3f___closed__2));
v_a_307_ = v___x_315_;
goto v___jp_306_;
}
}
v___jp_306_:
{
lean_object* v___x_308_; lean_object* v___x_309_; uint8_t v_tag_310_; 
v___x_308_ = ((lean_object*)(l_Lake_RegistryPkg_fromJson_x3f___closed__0));
v___x_309_ = lean_string_append(v___x_308_, v_a_307_);
lean_dec_ref(v_a_307_);
v_tag_310_ = 0;
struct lean_results_1 _res = {v___x_309_, v_tag_310_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_RegistryPkg_fromJson_x3f___boxed(lean_object* v_val_354_){
_start:
{
lean_object* v_res_355_; 
{
struct lean_results_1 _res = l_Lake_RegistryPkg_fromJson_x3f(v_val_354_);
v_res_355_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_355_, 0, _res.v0);
}
lean_dec(v_val_354_);
return v_res_355_;
}
}
LEAN_EXPORT lean_object* l_Lake_Reservoir_pkgApiUrl(lean_object* v_lakeEnv_360_, lean_object* v_owner_361_, lean_object* v_pkg_362_){
_start:
{
lean_object* v_reservoirApiUrl_363_; lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___x_372_; 
v_reservoirApiUrl_363_ = lean_ctor_get(v_lakeEnv_360_, 3);
lean_inc_ref(v_reservoirApiUrl_363_);
lean_dec_ref(v_lakeEnv_360_);
v___x_364_ = ((lean_object*)(l_Lake_Reservoir_pkgApiUrl___closed__0));
v___x_365_ = lean_string_append(v_reservoirApiUrl_363_, v___x_364_);
v___x_366_ = ((lean_object*)(l_Lake_instInhabitedRegistrySrc_default___closed__0));
v___x_367_ = l_Lake_uriEncode(v_owner_361_, v___x_366_);
v___x_368_ = lean_string_append(v___x_365_, v___x_367_);
lean_dec_ref(v___x_367_);
v___x_369_ = ((lean_object*)(l_Lake_Reservoir_pkgApiUrl___closed__1));
v___x_370_ = lean_string_append(v___x_368_, v___x_369_);
v___x_371_ = l_Lake_uriEncode(v_pkg_362_, v___x_366_);
v___x_372_ = lean_string_append(v___x_370_, v___x_371_);
lean_dec_ref(v___x_371_);
return v___x_372_;
}
}
LEAN_EXPORT lean_object* l_Lake_Reservoir_pkgApiUrl___boxed(lean_object* v_lakeEnv_373_, lean_object* v_owner_374_, lean_object* v_pkg_375_){
_start:
{
lean_object* v_res_376_; 
v_res_376_ = l_Lake_Reservoir_pkgApiUrl(v_lakeEnv_373_, v_owner_374_, v_pkg_375_);
lean_dec_ref(v_pkg_375_);
lean_dec_ref(v_owner_374_);
return v_res_376_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0_spec__1(lean_object* v_x_379_){
_start:
{
if (lean_obj_tag(v_x_379_) == 0)
{
lean_object* v___x_380_; 
v___x_380_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0_spec__1___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_380_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_380_);
lean_dec_ref(v___x_380_);
return _res;
}
else
{
lean_object* v___y_381_; uint8_t v___y_382_; 
{
struct lean_results_1 _res = l_Lean_Json_getObj_x3f(v_x_379_);
v___y_381_ = _res.v0;
v___y_382_ = _res.v1;
}
if (v___y_382_ == 0)
{
uint8_t v_tag_383_; 
v_tag_383_ = 0;
struct lean_results_1 _res = {v___y_381_, v_tag_383_};
return _res;
}
else
{
lean_object* v___x_384_; uint8_t v_tag_385_; 
v___x_384_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_384_, 0, v___y_381_);
v_tag_385_ = 1;
struct lean_results_1 _res = {v___x_384_, v_tag_385_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0_spec__1___boxed(lean_object* v_x_386_){
_start:
{
lean_object* v_res_387_; 
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0_spec__1(v_x_386_);
v_res_387_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_387_, 0, _res.v0);
}
lean_dec(v_x_386_);
return v_res_387_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0_spec__0(lean_object* v_x_390_){
_start:
{
if (lean_obj_tag(v_x_390_) == 0)
{
lean_object* v___x_391_; 
v___x_391_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0_spec__0___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_391_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_391_);
lean_dec_ref(v___x_391_);
return _res;
}
else
{
lean_object* v___x_392_; uint8_t v_tag_393_; 
v___x_392_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_392_, 0, v_x_390_);
v_tag_393_ = 1;
struct lean_results_1 _res = {v___x_392_, v_tag_393_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0_spec__0___boxed(lean_object* v_x_394_){
_start:
{
lean_object* v_res_395_; 
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0_spec__0(v_x_394_);
v_res_395_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_395_, 0, _res.v0);
}
return v_res_395_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0(lean_object* v_val_409_){
_start:
{
lean_object* v___y_416_; uint8_t v___y_417_; 
{
struct lean_results_1 _res = l_Lean_Json_getObj_x3f(v_val_409_);
v___y_416_ = _res.v0;
v___y_417_ = _res.v1;
}
if (v___y_417_ == 1)
{
lean_object* v___x_436_; lean_object* v___x_437_; 
v___x_436_ = ((lean_object*)(l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__1));
v___x_437_ = l_Lake_JsonObject_getJson_x3f(v___y_416_, v___x_436_);
if (!lean_is_scalar(v___x_437_))
{
lean_object* v_val_438_; lean_object* v___y_439_; uint8_t v___y_440_; 
v_val_438_ = lean_ctor_get(v___x_437_, 0);
lean_inc(v_val_438_);
lean_dec_ref_known(v___x_437_, 1);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0_spec__1(v_val_438_);
v___y_439_ = _res.v0;
v___y_440_ = _res.v1;
}
lean_dec(v_val_438_);
if (v___y_440_ == 0)
{
lean_object* v___x_441_; lean_object* v___x_442_; uint8_t v_tag_443_; 
lean_dec(v___y_416_);
v___x_441_ = ((lean_object*)(l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__2));
v___x_442_ = lean_string_append(v___x_441_, v___y_439_);
lean_dec(v___y_439_);
v_tag_443_ = 0;
struct lean_results_1 _res = {v___x_442_, v_tag_443_};
return _res;
}
else
{
if (lean_obj_tag(v___y_439_) == 1)
{
lean_object* v_val_444_; lean_object* v___x_445_; lean_object* v___x_446_; 
lean_dec(v___y_416_);
v_val_444_ = lean_ctor_get(v___y_439_, 0);
lean_inc(v_val_444_);
lean_dec_ref_known(v___y_439_, 1);
v___x_445_ = ((lean_object*)(l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__3));
v___x_446_ = l_Lake_JsonObject_getJson_x3f(v_val_444_, v___x_445_);
if (!lean_is_scalar(v___x_446_))
{
lean_object* v_val_448_; lean_object* v___y_449_; uint8_t v___y_450_; 
v_val_448_ = lean_ctor_get(v___x_446_, 0);
lean_inc(v_val_448_);
lean_dec_ref_known(v___x_446_, 1);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v_val_448_);
v___y_449_ = _res.v0;
v___y_450_ = _res.v1;
}
lean_dec(v_val_448_);
if (v___y_450_ == 0)
{
lean_object* v___x_451_; lean_object* v___x_452_; uint8_t v_tag_453_; 
lean_dec(v_val_444_);
v___x_451_ = ((lean_object*)(l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__6));
v___x_452_ = lean_string_append(v___x_451_, v___y_449_);
lean_dec(v___y_449_);
v_tag_453_ = 0;
struct lean_results_1 _res = {v___x_452_, v_tag_453_};
return _res;
}
else
{
lean_object* v___x_454_; lean_object* v___x_455_; 
v___x_454_ = ((lean_object*)(l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__7));
v___x_455_ = l_Lake_JsonObject_getJson_x3f(v_val_444_, v___x_454_);
lean_dec(v_val_444_);
if (!lean_is_scalar(v___x_455_))
{
lean_object* v_val_457_; lean_object* v___y_458_; uint8_t v___y_459_; 
v_val_457_ = lean_ctor_get(v___x_455_, 0);
lean_inc(v_val_457_);
lean_dec_ref_known(v___x_455_, 1);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v_val_457_);
v___y_458_ = _res.v0;
v___y_459_ = _res.v1;
}
lean_dec(v_val_457_);
if (v___y_459_ == 0)
{
lean_object* v___x_460_; lean_object* v___x_461_; uint8_t v_tag_462_; 
lean_dec(v___y_449_);
v___x_460_ = ((lean_object*)(l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__10));
v___x_461_ = lean_string_append(v___x_460_, v___y_458_);
lean_dec(v___y_458_);
v_tag_462_ = 0;
struct lean_results_1 _res = {v___x_461_, v_tag_462_};
return _res;
}
else
{
lean_object* v___x_463_; uint8_t v_tag_464_; 
v___x_463_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_463_, 0, v___y_449_);
lean_ctor_set(v___x_463_, 1, v___y_458_);
v_tag_464_ = 1;
struct lean_results_1 _res = {v___x_463_, v_tag_464_};
return _res;
}
}
else
{
lean_object* v___x_456_; 
lean_dec(v___y_449_);
v___x_456_ = ((lean_object*)(l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__9));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_456_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_456_);
lean_dec_ref(v___x_456_);
return _res;
}
}
}
else
{
lean_object* v___x_447_; 
lean_dec(v_val_444_);
v___x_447_ = ((lean_object*)(l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__5));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_447_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_447_);
lean_dec_ref(v___x_447_);
return _res;
}
}
else
{
lean_dec(v___y_439_);
goto v___jp_418_;
}
}
}
else
{
goto v___jp_418_;
}
v___jp_418_:
{
lean_object* v___x_419_; lean_object* v___x_420_; 
v___x_419_ = ((lean_object*)(l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__0));
v___x_420_ = l_Lake_JsonObject_getJson_x3f(v___y_416_, v___x_419_);
lean_dec(v___y_416_);
if (!lean_is_scalar(v___x_420_))
{
lean_object* v_val_421_; lean_object* v___y_422_; uint8_t v___y_423_; 
v_val_421_ = lean_ctor_get(v___x_420_, 0);
lean_inc(v_val_421_);
lean_dec_ref_known(v___x_420_, 1);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0_spec__0(v_val_421_);
v___y_422_ = _res.v0;
v___y_423_ = _res.v1;
}
if (lean_obj_tag(v___y_422_) == 1)
{
lean_object* v_val_424_; lean_object* v___x_426_; uint8_t v_isShared_427_; uint8_t v_isSharedCheck_435_; 
v_val_424_ = lean_ctor_get(v___y_422_, 0);
v_isSharedCheck_435_ = !lean_is_exclusive(v___y_422_);
if (v_isSharedCheck_435_ == 0)
{
v___x_426_ = v___y_422_;
v_isShared_427_ = v_isSharedCheck_435_;
goto v_resetjp_425_;
}
else
{
lean_inc(v_val_424_);
lean_dec(v___y_422_);
v___x_426_ = lean_box(0);
v_isShared_427_ = v_isSharedCheck_435_;
goto v_resetjp_425_;
}
v_resetjp_425_:
{
lean_object* v___y_428_; uint8_t v___y_429_; 
{
struct lean_results_1 _res = l_Lake_RegistryPkg_fromJson_x3f(v_val_424_);
v___y_428_ = _res.v0;
v___y_429_ = _res.v1;
}
lean_dec(v_val_424_);
if (v___y_429_ == 0)
{
uint8_t v_tag_430_; 
lean_del_object(v___x_426_);
v_tag_430_ = 0;
struct lean_results_1 _res = {v___y_428_, v_tag_430_};
return _res;
}
else
{
lean_object* v___x_432_; 
if (v_isShared_427_ == 0)
{
lean_ctor_set_tag(v___x_426_, 0);
lean_ctor_set(v___x_426_, 0, v___y_428_);
v___x_432_ = v___x_426_;
goto v_reusejp_431_;
}
else
{
lean_object* v_reuseFailAlloc_434_; 
v_reuseFailAlloc_434_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_434_, 0, v___y_428_);
v___x_432_ = v_reuseFailAlloc_434_;
goto v_reusejp_431_;
}
v_reusejp_431_:
{
uint8_t v_tag_433_; 
v_tag_433_ = 1;
struct lean_results_1 _res = {v___x_432_, v_tag_433_};
return _res;
}
}
}
}
else
{
lean_dec(v___y_422_);
goto v___jp_410_;
}
}
else
{
goto v___jp_410_;
}
}
}
else
{
lean_object* v___y_465_; uint8_t v___y_466_; 
lean_dec(v___y_416_);
{
struct lean_results_1 _res = l_Lake_RegistryPkg_fromJson_x3f(v_val_409_);
v___y_465_ = _res.v0;
v___y_466_ = _res.v1;
}
if (v___y_466_ == 0)
{
uint8_t v_tag_467_; 
v_tag_467_ = 0;
struct lean_results_1 _res = {v___y_465_, v_tag_467_};
return _res;
}
else
{
lean_object* v___x_468_; uint8_t v_tag_469_; 
v___x_468_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_468_, 0, v___y_465_);
v_tag_469_ = 1;
struct lean_results_1 _res = {v___x_468_, v_tag_469_};
return _res;
}
}
v___jp_410_:
{
lean_object* v___y_411_; uint8_t v___y_412_; 
{
struct lean_results_1 _res = l_Lake_RegistryPkg_fromJson_x3f(v_val_409_);
v___y_411_ = _res.v0;
v___y_412_ = _res.v1;
}
if (v___y_412_ == 0)
{
uint8_t v_tag_413_; 
v_tag_413_ = 0;
struct lean_results_1 _res = {v___y_411_, v_tag_413_};
return _res;
}
else
{
lean_object* v___x_414_; uint8_t v_tag_415_; 
v___x_414_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_414_, 0, v___y_411_);
v_tag_415_ = 1;
struct lean_results_1 _res = {v___x_414_, v_tag_415_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___boxed(lean_object* v_val_470_){
_start:
{
lean_object* v_res_471_; 
{
struct lean_results_1 _res = l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0(v_val_470_);
v_res_471_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_471_, 0, _res.v0);
}
lean_dec(v_val_470_);
return v_res_471_;
}
}
LEAN_EXPORT lean_object* l_Lake_Reservoir_fetchPkg_x3f(lean_object* v_lakeEnv_477_, lean_object* v_owner_478_, lean_object* v_pkg_479_, lean_object* v_a_480_){
_start:
{
lean_object* v_url_482_; lean_object* v___x_483_; lean_object* v___x_484_; 
v_url_482_ = l_Lake_Reservoir_pkgApiUrl(v_lakeEnv_477_, v_owner_478_, v_pkg_479_);
v___x_483_ = l_Lake_Reservoir_lakeHeaders;
v___x_484_ = l_Lake_getUrl(v_url_482_, v___x_483_, v_a_480_);
if (lean_ptr_tag(v___x_484_) == 0)
{
lean_object* v_a_485_; lean_object* v_a_486_; lean_object* v___x_488_; uint8_t v_isShared_489_; uint8_t v_isSharedCheck_574_; 
v_a_485_ = lean_ctor_get(v___x_484_, 0);
v_a_486_ = lean_ctor_get(v___x_484_, 1);
v_isSharedCheck_574_ = !lean_is_exclusive(v___x_484_);
if (v_isSharedCheck_574_ == 0)
{
v___x_488_ = v___x_484_;
v_isShared_489_ = v_isSharedCheck_574_;
goto v_resetjp_487_;
}
else
{
lean_inc(v_a_486_);
lean_inc(v_a_485_);
lean_dec(v___x_484_);
v___x_488_ = lean_box(0);
v_isShared_489_ = v_isSharedCheck_574_;
goto v_resetjp_487_;
}
v_resetjp_487_:
{
lean_object* v___y_490_; uint8_t v___y_491_; 
lean_inc(v_a_485_);
{
struct lean_results_1 _res = l_Lean_Json_parse(v_a_485_);
v___y_490_ = _res.v0;
v___y_491_ = _res.v1;
}
if (v___y_491_ == 0)
{
lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___x_494_; lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; uint8_t v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; uint8_t v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_514_; 
v___x_492_ = ((lean_object*)(l_Lake_Reservoir_pkgApiUrl___closed__1));
v___x_493_ = lean_string_append(v_owner_478_, v___x_492_);
v___x_494_ = lean_string_append(v___x_493_, v_pkg_479_);
v___x_495_ = ((lean_object*)(l_Lake_Reservoir_fetchPkg_x3f___closed__0));
lean_inc_ref(v___x_494_);
v___x_496_ = lean_string_append(v___x_494_, v___x_495_);
v___x_497_ = lean_string_append(v___x_496_, v___y_490_);
lean_dec(v___y_490_);
v___x_498_ = 3;
v___x_499_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_499_, 0, v___x_497_);
lean_ctor_set_uint8(v___x_499_, sizeof(void*)*1, v___x_498_);
v___x_500_ = lean_array_get_size(v_a_486_);
v___x_501_ = lean_array_push(v_a_486_, v___x_499_);
v___x_502_ = ((lean_object*)(l_Lake_Reservoir_fetchPkg_x3f___closed__1));
v___x_503_ = lean_string_append(v___x_494_, v___x_502_);
v___x_504_ = lean_unsigned_to_nat(0u);
v___x_505_ = lean_string_utf8_byte_size(v_a_485_);
v___x_506_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_506_, 0, v_a_485_);
lean_ctor_set(v___x_506_, 1, v___x_504_);
lean_ctor_set(v___x_506_, 2, v___x_505_);
v___x_507_ = l_String_Slice_trimAscii(v___x_506_);
v___x_508_ = l_String_Slice_toString(v___x_507_);
lean_dec_ref(v___x_507_);
v___x_509_ = lean_string_append(v___x_503_, v___x_508_);
lean_dec_ref(v___x_508_);
v___x_510_ = 0;
v___x_511_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_511_, 0, v___x_509_);
lean_ctor_set_uint8(v___x_511_, sizeof(void*)*1, v___x_510_);
v___x_512_ = lean_array_push(v___x_501_, v___x_511_);
if (v_isShared_489_ == 0)
{
lean_ctor_set_tag(v___x_488_, 1);
lean_ctor_set(v___x_488_, 1, v___x_512_);
lean_ctor_set(v___x_488_, 0, v___x_500_);
v___x_514_ = v___x_488_;
goto v_reusejp_513_;
}
else
{
lean_object* v_reuseFailAlloc_515_; 
v_reuseFailAlloc_515_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_515_, 0, v___x_500_);
lean_ctor_set(v_reuseFailAlloc_515_, 1, v___x_512_);
v___x_514_ = v_reuseFailAlloc_515_;
goto v_reusejp_513_;
}
v_reusejp_513_:
{
return v___x_514_;
}
}
else
{
lean_object* v___y_516_; uint8_t v___y_517_; 
{
struct lean_results_1 _res = l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0(v___y_490_);
v___y_516_ = _res.v0;
v___y_517_ = _res.v1;
}
lean_dec(v___y_490_);
if (v___y_517_ == 0)
{
lean_object* v___x_518_; lean_object* v___x_519_; lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; uint8_t v___x_524_; lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v___x_527_; lean_object* v___x_528_; lean_object* v___x_529_; lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v___x_535_; uint8_t v___x_536_; lean_object* v___x_537_; lean_object* v___x_538_; lean_object* v___x_540_; 
v___x_518_ = ((lean_object*)(l_Lake_Reservoir_pkgApiUrl___closed__1));
v___x_519_ = lean_string_append(v_owner_478_, v___x_518_);
v___x_520_ = lean_string_append(v___x_519_, v_pkg_479_);
v___x_521_ = ((lean_object*)(l_Lake_Reservoir_fetchPkg_x3f___closed__2));
lean_inc_ref(v___x_520_);
v___x_522_ = lean_string_append(v___x_520_, v___x_521_);
v___x_523_ = lean_string_append(v___x_522_, v___y_516_);
lean_dec(v___y_516_);
v___x_524_ = 3;
v___x_525_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_525_, 0, v___x_523_);
lean_ctor_set_uint8(v___x_525_, sizeof(void*)*1, v___x_524_);
v___x_526_ = lean_array_get_size(v_a_486_);
v___x_527_ = lean_array_push(v_a_486_, v___x_525_);
v___x_528_ = ((lean_object*)(l_Lake_Reservoir_fetchPkg_x3f___closed__1));
v___x_529_ = lean_string_append(v___x_520_, v___x_528_);
v___x_530_ = lean_unsigned_to_nat(0u);
v___x_531_ = lean_string_utf8_byte_size(v_a_485_);
v___x_532_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_532_, 0, v_a_485_);
lean_ctor_set(v___x_532_, 1, v___x_530_);
lean_ctor_set(v___x_532_, 2, v___x_531_);
v___x_533_ = l_String_Slice_trimAscii(v___x_532_);
v___x_534_ = l_String_Slice_toString(v___x_533_);
lean_dec_ref(v___x_533_);
v___x_535_ = lean_string_append(v___x_529_, v___x_534_);
lean_dec_ref(v___x_534_);
v___x_536_ = 0;
v___x_537_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_537_, 0, v___x_535_);
lean_ctor_set_uint8(v___x_537_, sizeof(void*)*1, v___x_536_);
v___x_538_ = lean_array_push(v___x_527_, v___x_537_);
if (v_isShared_489_ == 0)
{
lean_ctor_set_tag(v___x_488_, 1);
lean_ctor_set(v___x_488_, 1, v___x_538_);
lean_ctor_set(v___x_488_, 0, v___x_526_);
v___x_540_ = v___x_488_;
goto v_reusejp_539_;
}
else
{
lean_object* v_reuseFailAlloc_541_; 
v_reuseFailAlloc_541_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_541_, 0, v___x_526_);
lean_ctor_set(v_reuseFailAlloc_541_, 1, v___x_538_);
v___x_540_ = v_reuseFailAlloc_541_;
goto v_reusejp_539_;
}
v_reusejp_539_:
{
return v___x_540_;
}
}
else
{
lean_dec(v_a_485_);
if (lean_obj_tag(v___y_516_) == 0)
{
lean_object* v_a_542_; lean_object* v___x_544_; uint8_t v_isShared_545_; uint8_t v_isSharedCheck_552_; 
lean_dec_ref(v_owner_478_);
v_a_542_ = lean_ctor_get(v___y_516_, 0);
v_isSharedCheck_552_ = !lean_is_exclusive(v___y_516_);
if (v_isSharedCheck_552_ == 0)
{
v___x_544_ = v___y_516_;
v_isShared_545_ = v_isSharedCheck_552_;
goto v_resetjp_543_;
}
else
{
lean_inc(v_a_542_);
lean_dec(v___y_516_);
v___x_544_ = lean_box(0);
v_isShared_545_ = v_isSharedCheck_552_;
goto v_resetjp_543_;
}
v_resetjp_543_:
{
lean_object* v___x_547_; 
if (v_isShared_545_ == 0)
{
lean_ctor_set_tag(v___x_544_, 1);
v___x_547_ = v___x_544_;
goto v_reusejp_546_;
}
else
{
lean_object* v_reuseFailAlloc_551_; 
v_reuseFailAlloc_551_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_551_, 0, v_a_542_);
v___x_547_ = v_reuseFailAlloc_551_;
goto v_reusejp_546_;
}
v_reusejp_546_:
{
lean_object* v___x_549_; 
if (v_isShared_489_ == 0)
{
lean_ctor_set(v___x_488_, 0, v___x_547_);
v___x_549_ = v___x_488_;
goto v_reusejp_548_;
}
else
{
lean_object* v_reuseFailAlloc_550_; 
v_reuseFailAlloc_550_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_550_, 0, v___x_547_);
lean_ctor_set(v_reuseFailAlloc_550_, 1, v_a_486_);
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
else
{
lean_object* v_status_553_; lean_object* v_message_554_; lean_object* v___x_555_; uint8_t v___x_556_; 
v_status_553_ = lean_ctor_get(v___y_516_, 0);
lean_inc(v_status_553_);
v_message_554_ = lean_ctor_get(v___y_516_, 1);
lean_inc_ref(v_message_554_);
lean_dec_ref_known(v___y_516_, 2);
v___x_555_ = lean_unsigned_to_nat(404u);
v___x_556_ = lean_nat_dec_eq(v_status_553_, v___x_555_);
lean_dec(v_status_553_);
if (v___x_556_ == 0)
{
lean_object* v___x_557_; lean_object* v___x_558_; lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; uint8_t v___x_563_; lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v___x_566_; lean_object* v___x_568_; 
v___x_557_ = ((lean_object*)(l_Lake_Reservoir_pkgApiUrl___closed__1));
v___x_558_ = lean_string_append(v_owner_478_, v___x_557_);
v___x_559_ = lean_string_append(v___x_558_, v_pkg_479_);
v___x_560_ = ((lean_object*)(l_Lake_Reservoir_fetchPkg_x3f___closed__3));
v___x_561_ = lean_string_append(v___x_559_, v___x_560_);
v___x_562_ = lean_string_append(v___x_561_, v_message_554_);
lean_dec_ref(v_message_554_);
v___x_563_ = 3;
v___x_564_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_564_, 0, v___x_562_);
lean_ctor_set_uint8(v___x_564_, sizeof(void*)*1, v___x_563_);
v___x_565_ = lean_array_get_size(v_a_486_);
v___x_566_ = lean_array_push(v_a_486_, v___x_564_);
if (v_isShared_489_ == 0)
{
lean_ctor_set_tag(v___x_488_, 1);
lean_ctor_set(v___x_488_, 1, v___x_566_);
lean_ctor_set(v___x_488_, 0, v___x_565_);
v___x_568_ = v___x_488_;
goto v_reusejp_567_;
}
else
{
lean_object* v_reuseFailAlloc_569_; 
v_reuseFailAlloc_569_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_569_, 0, v___x_565_);
lean_ctor_set(v_reuseFailAlloc_569_, 1, v___x_566_);
v___x_568_ = v_reuseFailAlloc_569_;
goto v_reusejp_567_;
}
v_reusejp_567_:
{
return v___x_568_;
}
}
else
{
lean_object* v___x_570_; lean_object* v___x_572_; 
lean_dec_ref(v_message_554_);
lean_dec_ref(v_owner_478_);
v___x_570_ = lean_box(0);
if (v_isShared_489_ == 0)
{
lean_ctor_set(v___x_488_, 0, v___x_570_);
v___x_572_ = v___x_488_;
goto v_reusejp_571_;
}
else
{
lean_object* v_reuseFailAlloc_573_; 
v_reuseFailAlloc_573_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_573_, 0, v___x_570_);
lean_ctor_set(v_reuseFailAlloc_573_, 1, v_a_486_);
v___x_572_ = v_reuseFailAlloc_573_;
goto v_reusejp_571_;
}
v_reusejp_571_:
{
return v___x_572_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_575_; lean_object* v_a_576_; lean_object* v___x_578_; uint8_t v_isShared_579_; uint8_t v_isSharedCheck_591_; 
v_a_575_ = lean_ctor_get(v___x_484_, 0);
v_a_576_ = lean_ctor_get(v___x_484_, 1);
v_isSharedCheck_591_ = !lean_is_exclusive(v___x_484_);
if (v_isSharedCheck_591_ == 0)
{
v___x_578_ = v___x_484_;
v_isShared_579_ = v_isSharedCheck_591_;
goto v_resetjp_577_;
}
else
{
lean_inc(v_a_576_);
lean_inc(v_a_575_);
lean_dec(v___x_484_);
v___x_578_ = lean_box(0);
v_isShared_579_ = v_isSharedCheck_591_;
goto v_resetjp_577_;
}
v_resetjp_577_:
{
lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; lean_object* v___x_583_; lean_object* v___x_584_; uint8_t v___x_585_; lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_589_; 
v___x_580_ = ((lean_object*)(l_Lake_Reservoir_pkgApiUrl___closed__1));
v___x_581_ = lean_string_append(v_owner_478_, v___x_580_);
v___x_582_ = lean_string_append(v___x_581_, v_pkg_479_);
v___x_583_ = ((lean_object*)(l_Lake_Reservoir_fetchPkg_x3f___closed__4));
v___x_584_ = lean_string_append(v___x_582_, v___x_583_);
v___x_585_ = 3;
v___x_586_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_586_, 0, v___x_584_);
lean_ctor_set_uint8(v___x_586_, sizeof(void*)*1, v___x_585_);
v___x_587_ = lean_array_push(v_a_576_, v___x_586_);
if (v_isShared_579_ == 0)
{
lean_ctor_set(v___x_578_, 1, v___x_587_);
v___x_589_ = v___x_578_;
goto v_reusejp_588_;
}
else
{
lean_object* v_reuseFailAlloc_590_; 
v_reuseFailAlloc_590_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_590_, 0, v_a_575_);
lean_ctor_set(v_reuseFailAlloc_590_, 1, v___x_587_);
v___x_589_ = v_reuseFailAlloc_590_;
goto v_reusejp_588_;
}
v_reusejp_588_:
{
return v___x_589_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Reservoir_fetchPkg_x3f___boxed(lean_object* v_lakeEnv_592_, lean_object* v_owner_593_, lean_object* v_pkg_594_, lean_object* v_a_595_, lean_object* v_a_596_){
_start:
{
lean_object* v_res_597_; 
v_res_597_ = l_Lake_Reservoir_fetchPkg_x3f(v_lakeEnv_592_, v_owner_593_, v_pkg_594_, v_a_595_);
lean_dec_ref(v_pkg_594_);
return v_res_597_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_RegistryVer_fromJson_x3f(lean_object* v_val_605_){
_start:
{
lean_object* v_a_607_; lean_object* v_a_612_; lean_object* v___y_615_; uint8_t v___y_616_; 
{
struct lean_results_1 _res = l_Lean_Json_getObj_x3f(v_val_605_);
v___y_615_ = _res.v0;
v___y_616_ = _res.v1;
}
if (v___y_616_ == 0)
{
v_a_607_ = v___y_615_;
goto v___jp_606_;
}
else
{
lean_object* v___x_617_; lean_object* v___x_618_; 
v___x_617_ = ((lean_object*)(l_Lake_RegistryVer_fromJson_x3f___closed__2));
v___x_618_ = l_Lake_JsonObject_getJson_x3f(v___y_615_, v___x_617_);
if (!lean_is_scalar(v___x_618_))
{
lean_object* v_val_620_; lean_object* v___y_621_; uint8_t v___y_622_; 
v_val_620_ = lean_ctor_get(v___x_618_, 0);
lean_inc(v_val_620_);
lean_dec_ref_known(v___x_618_, 1);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v_val_620_);
v___y_621_ = _res.v0;
v___y_622_ = _res.v1;
}
lean_dec(v_val_620_);
if (v___y_622_ == 0)
{
lean_dec(v___y_615_);
v_a_612_ = v___y_621_;
goto v___jp_611_;
}
else
{
lean_object* v___y_623_; uint8_t v___y_624_; 
{
struct lean_results_1 _res = l_Lake_StdVer_parse(v___y_621_);
v___y_623_ = _res.v0;
v___y_624_ = _res.v1;
}
if (v___y_624_ == 0)
{
lean_dec(v___y_615_);
v_a_612_ = v___y_623_;
goto v___jp_611_;
}
else
{
lean_object* v___x_625_; lean_object* v___x_626_; 
v___x_625_ = ((lean_object*)(l_Lake_RegistryVer_fromJson_x3f___closed__4));
v___x_626_ = l_Lake_JsonObject_getJson_x3f(v___y_615_, v___x_625_);
lean_dec(v___y_615_);
if (!lean_is_scalar(v___x_626_))
{
lean_object* v_val_628_; lean_object* v___y_629_; uint8_t v___y_630_; 
v_val_628_ = lean_ctor_get(v___x_626_, 0);
lean_inc(v_val_628_);
lean_dec_ref_known(v___x_626_, 1);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v_val_628_);
v___y_629_ = _res.v0;
v___y_630_ = _res.v1;
}
lean_dec(v_val_628_);
if (v___y_630_ == 0)
{
lean_object* v___x_631_; lean_object* v___x_632_; 
lean_dec(v___y_623_);
v___x_631_ = ((lean_object*)(l_Lake_RegistryVer_fromJson_x3f___closed__6));
v___x_632_ = lean_string_append(v___x_631_, v___y_629_);
lean_dec(v___y_629_);
v_a_607_ = v___x_632_;
goto v___jp_606_;
}
else
{
lean_object* v___x_633_; uint8_t v_tag_634_; 
v___x_633_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_633_, 0, v___y_623_);
lean_ctor_set(v___x_633_, 1, v___y_629_);
v_tag_634_ = 1;
struct lean_results_1 _res = {v___x_633_, v_tag_634_};
return _res;
}
}
else
{
lean_object* v___x_627_; 
lean_dec(v___y_623_);
v___x_627_ = ((lean_object*)(l_Lake_RegistryVer_fromJson_x3f___closed__5));
v_a_607_ = v___x_627_;
goto v___jp_606_;
}
}
}
}
else
{
lean_object* v___x_619_; 
lean_dec(v___y_615_);
v___x_619_ = ((lean_object*)(l_Lake_RegistryVer_fromJson_x3f___closed__3));
v_a_607_ = v___x_619_;
goto v___jp_606_;
}
}
v___jp_606_:
{
lean_object* v___x_608_; lean_object* v___x_609_; uint8_t v_tag_610_; 
v___x_608_ = ((lean_object*)(l_Lake_RegistryVer_fromJson_x3f___closed__0));
v___x_609_ = lean_string_append(v___x_608_, v_a_607_);
lean_dec_ref(v_a_607_);
v_tag_610_ = 0;
struct lean_results_1 _res = {v___x_609_, v_tag_610_};
return _res;
}
v___jp_611_:
{
lean_object* v___x_613_; lean_object* v___x_614_; 
v___x_613_ = ((lean_object*)(l_Lake_RegistryVer_fromJson_x3f___closed__1));
v___x_614_ = lean_string_append(v___x_613_, v_a_612_);
lean_dec_ref(v_a_612_);
v_a_607_ = v___x_614_;
goto v___jp_606_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_RegistryVer_fromJson_x3f___boxed(lean_object* v_val_635_){
_start:
{
lean_object* v_res_636_; 
{
struct lean_results_1 _res = l_Lake_RegistryVer_fromJson_x3f(v_val_635_);
v_res_636_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_636_, 0, _res.v0);
}
lean_dec(v_val_635_);
return v_res_636_;
}
}
LEAN_EXPORT lean_object* l_Lake_Reservoir_pkgVersionsApiUrl(lean_object* v_lakeEnv_640_, lean_object* v_owner_641_, lean_object* v_pkg_642_){
_start:
{
lean_object* v_reservoirApiUrl_643_; lean_object* v___x_644_; lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___x_652_; lean_object* v___x_653_; lean_object* v___x_654_; 
v_reservoirApiUrl_643_ = lean_ctor_get(v_lakeEnv_640_, 3);
lean_inc_ref(v_reservoirApiUrl_643_);
lean_dec_ref(v_lakeEnv_640_);
v___x_644_ = ((lean_object*)(l_Lake_Reservoir_pkgApiUrl___closed__0));
v___x_645_ = lean_string_append(v_reservoirApiUrl_643_, v___x_644_);
v___x_646_ = ((lean_object*)(l_Lake_instInhabitedRegistrySrc_default___closed__0));
v___x_647_ = l_Lake_uriEncode(v_owner_641_, v___x_646_);
v___x_648_ = lean_string_append(v___x_645_, v___x_647_);
lean_dec_ref(v___x_647_);
v___x_649_ = ((lean_object*)(l_Lake_Reservoir_pkgApiUrl___closed__1));
v___x_650_ = lean_string_append(v___x_648_, v___x_649_);
v___x_651_ = l_Lake_uriEncode(v_pkg_642_, v___x_646_);
v___x_652_ = lean_string_append(v___x_650_, v___x_651_);
lean_dec_ref(v___x_651_);
v___x_653_ = ((lean_object*)(l_Lake_Reservoir_pkgVersionsApiUrl___closed__0));
v___x_654_ = lean_string_append(v___x_652_, v___x_653_);
return v___x_654_;
}
}
LEAN_EXPORT lean_object* l_Lake_Reservoir_pkgVersionsApiUrl___boxed(lean_object* v_lakeEnv_655_, lean_object* v_owner_656_, lean_object* v_pkg_657_){
_start:
{
lean_object* v_res_658_; 
v_res_658_ = l_Lake_Reservoir_pkgVersionsApiUrl(v_lakeEnv_655_, v_owner_656_, v_pkg_657_);
lean_dec_ref(v_pkg_657_);
lean_dec_ref(v_owner_656_);
return v_res_658_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkgVersions_spec__0_spec__0_spec__1(size_t v_sz_659_, size_t v_i_660_, lean_object* v_bs_661_){
_start:
{
uint8_t v___x_662_; 
v___x_662_ = lean_usize_dec_lt(v_i_660_, v_sz_659_);
if (v___x_662_ == 0)
{
uint8_t v_tag_663_; 
v_tag_663_ = 1;
struct lean_results_1 _res = {v_bs_661_, v_tag_663_};
return _res;
}
else
{
lean_object* v_v_664_; lean_object* v___y_665_; uint8_t v___y_666_; 
v_v_664_ = lean_array_uget_borrowed(v_bs_661_, v_i_660_);
{
struct lean_results_1 _res = l_Lake_RegistryVer_fromJson_x3f(v_v_664_);
v___y_665_ = _res.v0;
v___y_666_ = _res.v1;
}
if (v___y_666_ == 0)
{
uint8_t v_tag_667_; 
lean_dec_ref(v_bs_661_);
v_tag_667_ = 0;
struct lean_results_1 _res = {v___y_665_, v_tag_667_};
return _res;
}
else
{
lean_object* v___x_668_; lean_object* v_bs_x27_669_; size_t v___x_670_; size_t v___x_671_; lean_object* v___x_672_; 
v___x_668_ = lean_unsigned_to_nat(0u);
v_bs_x27_669_ = lean_array_uset(v_bs_661_, v_i_660_, v___x_668_);
v___x_670_ = ((size_t)1ULL);
v___x_671_ = lean_usize_add(v_i_660_, v___x_670_);
v___x_672_ = lean_array_uset(v_bs_x27_669_, v_i_660_, v___y_665_);
v_i_660_ = v___x_671_;
v_bs_661_ = v___x_672_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkgVersions_spec__0_spec__0_spec__1___boxed(lean_object* v_sz_675_, lean_object* v_i_676_, lean_object* v_bs_677_){
_start:
{
size_t v_sz_boxed_678_; size_t v_i_boxed_679_; lean_object* v_res_680_; 
v_sz_boxed_678_ = lean_unbox_usize(v_sz_675_);
lean_dec(v_sz_675_);
v_i_boxed_679_ = lean_unbox_usize(v_i_676_);
lean_dec(v_i_676_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkgVersions_spec__0_spec__0_spec__1(v_sz_boxed_678_, v_i_boxed_679_, v_bs_677_);
v_res_680_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_680_, 0, _res.v0);
}
return v_res_680_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkgVersions_spec__0_spec__0(lean_object* v_x_681_){
_start:
{
if (lean_obj_tag(v_x_681_) == 4)
{
lean_object* v_elems_682_; size_t v_sz_683_; size_t v___x_684_; 
v_elems_682_ = lean_ctor_get(v_x_681_, 0);
lean_inc_ref(v_elems_682_);
lean_dec_ref_known(v_x_681_, 1);
v_sz_683_ = lean_array_size(v_elems_682_);
v___x_684_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkgVersions_spec__0_spec__0_spec__1(v_sz_683_, v___x_684_, v_elems_682_);
}
else
{
lean_object* v___x_687_; lean_object* v___x_688_; lean_object* v___x_689_; lean_object* v___x_690_; lean_object* v___x_691_; lean_object* v___x_692_; uint8_t v_tag_693_; 
v___x_687_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_RegistryPkg_fromJson_x3f_spec__1_spec__1___closed__0));
v___x_688_ = lean_unsigned_to_nat(80u);
v___x_689_ = l_Lean_Json_pretty(v_x_681_, v___x_688_);
v___x_690_ = lean_string_append(v___x_687_, v___x_689_);
lean_dec_ref(v___x_689_);
v___x_691_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lake_RegistryPkg_fromJson_x3f_spec__1_spec__1___closed__1));
v___x_692_ = lean_string_append(v___x_690_, v___x_691_);
v_tag_693_ = 0;
struct lean_results_1 _res = {v___x_692_, v_tag_693_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkgVersions_spec__0_spec__0___boxed(lean_object* v_x_694_){
_start:
{
lean_object* v_res_695_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkgVersions_spec__0_spec__0(v_x_694_);
v_res_695_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_695_, 0, _res.v0);
}
return v_res_695_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkgVersions_spec__0(lean_object* v_val_700_){
_start:
{
lean_object* v___y_707_; uint8_t v___y_708_; 
{
struct lean_results_1 _res = l_Lean_Json_getObj_x3f(v_val_700_);
v___y_707_ = _res.v0;
v___y_708_ = _res.v1;
}
if (v___y_708_ == 1)
{
lean_object* v___x_727_; lean_object* v___x_728_; 
v___x_727_ = ((lean_object*)(l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__1));
v___x_728_ = l_Lake_JsonObject_getJson_x3f(v___y_707_, v___x_727_);
if (!lean_is_scalar(v___x_728_))
{
lean_object* v_val_729_; lean_object* v___y_730_; uint8_t v___y_731_; 
v_val_729_ = lean_ctor_get(v___x_728_, 0);
lean_inc(v_val_729_);
lean_dec_ref_known(v___x_728_, 1);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0_spec__1(v_val_729_);
v___y_730_ = _res.v0;
v___y_731_ = _res.v1;
}
lean_dec(v_val_729_);
if (v___y_731_ == 0)
{
lean_object* v___x_732_; lean_object* v___x_733_; uint8_t v_tag_734_; 
lean_dec(v___y_707_);
lean_dec(v_val_700_);
v___x_732_ = ((lean_object*)(l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__2));
v___x_733_ = lean_string_append(v___x_732_, v___y_730_);
lean_dec(v___y_730_);
v_tag_734_ = 0;
struct lean_results_1 _res = {v___x_733_, v_tag_734_};
return _res;
}
else
{
if (lean_obj_tag(v___y_730_) == 1)
{
lean_object* v_val_735_; lean_object* v___x_736_; lean_object* v___x_737_; 
lean_dec(v___y_707_);
lean_dec(v_val_700_);
v_val_735_ = lean_ctor_get(v___y_730_, 0);
lean_inc(v_val_735_);
lean_dec_ref_known(v___y_730_, 1);
v___x_736_ = ((lean_object*)(l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__3));
v___x_737_ = l_Lake_JsonObject_getJson_x3f(v_val_735_, v___x_736_);
if (!lean_is_scalar(v___x_737_))
{
lean_object* v_val_739_; lean_object* v___y_740_; uint8_t v___y_741_; 
v_val_739_ = lean_ctor_get(v___x_737_, 0);
lean_inc(v_val_739_);
lean_dec_ref_known(v___x_737_, 1);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v_val_739_);
v___y_740_ = _res.v0;
v___y_741_ = _res.v1;
}
lean_dec(v_val_739_);
if (v___y_741_ == 0)
{
lean_object* v___x_742_; lean_object* v___x_743_; uint8_t v_tag_744_; 
lean_dec(v_val_735_);
v___x_742_ = ((lean_object*)(l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__6));
v___x_743_ = lean_string_append(v___x_742_, v___y_740_);
lean_dec(v___y_740_);
v_tag_744_ = 0;
struct lean_results_1 _res = {v___x_743_, v_tag_744_};
return _res;
}
else
{
lean_object* v___x_745_; lean_object* v___x_746_; 
v___x_745_ = ((lean_object*)(l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__7));
v___x_746_ = l_Lake_JsonObject_getJson_x3f(v_val_735_, v___x_745_);
lean_dec(v_val_735_);
if (!lean_is_scalar(v___x_746_))
{
lean_object* v_val_748_; lean_object* v___y_749_; uint8_t v___y_750_; 
v_val_748_ = lean_ctor_get(v___x_746_, 0);
lean_inc(v_val_748_);
lean_dec_ref_known(v___x_746_, 1);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v_val_748_);
v___y_749_ = _res.v0;
v___y_750_ = _res.v1;
}
lean_dec(v_val_748_);
if (v___y_750_ == 0)
{
lean_object* v___x_751_; lean_object* v___x_752_; uint8_t v_tag_753_; 
lean_dec(v___y_740_);
v___x_751_ = ((lean_object*)(l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__10));
v___x_752_ = lean_string_append(v___x_751_, v___y_749_);
lean_dec(v___y_749_);
v_tag_753_ = 0;
struct lean_results_1 _res = {v___x_752_, v_tag_753_};
return _res;
}
else
{
lean_object* v___x_754_; uint8_t v_tag_755_; 
v___x_754_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_754_, 0, v___y_740_);
lean_ctor_set(v___x_754_, 1, v___y_749_);
v_tag_755_ = 1;
struct lean_results_1 _res = {v___x_754_, v_tag_755_};
return _res;
}
}
else
{
lean_object* v___x_747_; 
lean_dec(v___y_740_);
v___x_747_ = ((lean_object*)(l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkgVersions_spec__0___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_747_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_747_);
lean_dec_ref(v___x_747_);
return _res;
}
}
}
else
{
lean_object* v___x_738_; 
lean_dec(v_val_735_);
v___x_738_ = ((lean_object*)(l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkgVersions_spec__0___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_738_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_738_);
lean_dec_ref(v___x_738_);
return _res;
}
}
else
{
lean_dec(v___y_730_);
goto v___jp_709_;
}
}
}
else
{
goto v___jp_709_;
}
v___jp_709_:
{
lean_object* v___x_710_; lean_object* v___x_711_; 
v___x_710_ = ((lean_object*)(l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0___closed__0));
v___x_711_ = l_Lake_JsonObject_getJson_x3f(v___y_707_, v___x_710_);
lean_dec(v___y_707_);
if (!lean_is_scalar(v___x_711_))
{
lean_object* v_val_712_; lean_object* v___y_713_; uint8_t v___y_714_; 
v_val_712_ = lean_ctor_get(v___x_711_, 0);
lean_inc(v_val_712_);
lean_dec_ref_known(v___x_711_, 1);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkg_x3f_spec__0_spec__0(v_val_712_);
v___y_713_ = _res.v0;
v___y_714_ = _res.v1;
}
if (lean_obj_tag(v___y_713_) == 1)
{
lean_object* v_val_715_; lean_object* v___x_717_; uint8_t v_isShared_718_; uint8_t v_isSharedCheck_726_; 
lean_dec(v_val_700_);
v_val_715_ = lean_ctor_get(v___y_713_, 0);
v_isSharedCheck_726_ = !lean_is_exclusive(v___y_713_);
if (v_isSharedCheck_726_ == 0)
{
v___x_717_ = v___y_713_;
v_isShared_718_ = v_isSharedCheck_726_;
goto v_resetjp_716_;
}
else
{
lean_inc(v_val_715_);
lean_dec(v___y_713_);
v___x_717_ = lean_box(0);
v_isShared_718_ = v_isSharedCheck_726_;
goto v_resetjp_716_;
}
v_resetjp_716_:
{
lean_object* v___y_719_; uint8_t v___y_720_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkgVersions_spec__0_spec__0(v_val_715_);
v___y_719_ = _res.v0;
v___y_720_ = _res.v1;
}
if (v___y_720_ == 0)
{
uint8_t v_tag_721_; 
lean_del_object(v___x_717_);
v_tag_721_ = 0;
struct lean_results_1 _res = {v___y_719_, v_tag_721_};
return _res;
}
else
{
lean_object* v___x_723_; 
if (v_isShared_718_ == 0)
{
lean_ctor_set_tag(v___x_717_, 0);
lean_ctor_set(v___x_717_, 0, v___y_719_);
v___x_723_ = v___x_717_;
goto v_reusejp_722_;
}
else
{
lean_object* v_reuseFailAlloc_725_; 
v_reuseFailAlloc_725_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_725_, 0, v___y_719_);
v___x_723_ = v_reuseFailAlloc_725_;
goto v_reusejp_722_;
}
v_reusejp_722_:
{
uint8_t v_tag_724_; 
v_tag_724_ = 1;
struct lean_results_1 _res = {v___x_723_, v_tag_724_};
return _res;
}
}
}
}
else
{
lean_dec(v___y_713_);
goto v___jp_701_;
}
}
else
{
goto v___jp_701_;
}
}
}
else
{
lean_object* v___y_756_; uint8_t v___y_757_; 
lean_dec(v___y_707_);
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkgVersions_spec__0_spec__0(v_val_700_);
v___y_756_ = _res.v0;
v___y_757_ = _res.v1;
}
if (v___y_757_ == 0)
{
uint8_t v_tag_758_; 
v_tag_758_ = 0;
struct lean_results_1 _res = {v___y_756_, v_tag_758_};
return _res;
}
else
{
lean_object* v___x_759_; uint8_t v_tag_760_; 
v___x_759_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_759_, 0, v___y_756_);
v_tag_760_ = 1;
struct lean_results_1 _res = {v___x_759_, v_tag_760_};
return _res;
}
}
v___jp_701_:
{
lean_object* v___y_702_; uint8_t v___y_703_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkgVersions_spec__0_spec__0(v_val_700_);
v___y_702_ = _res.v0;
v___y_703_ = _res.v1;
}
if (v___y_703_ == 0)
{
uint8_t v_tag_704_; 
v_tag_704_ = 0;
struct lean_results_1 _res = {v___y_702_, v_tag_704_};
return _res;
}
else
{
lean_object* v___x_705_; uint8_t v_tag_706_; 
v___x_705_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_705_, 0, v___y_702_);
v_tag_706_ = 1;
struct lean_results_1 _res = {v___x_705_, v_tag_706_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkgVersions_spec__0___boxed(lean_object* v_val_761_){
_start:
{
lean_object* v_res_762_; 
{
struct lean_results_1 _res = l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkgVersions_spec__0(v_val_761_);
v_res_762_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_762_, 0, _res.v0);
}
return v_res_762_;
}
}
LEAN_EXPORT lean_object* l_Lake_Reservoir_fetchPkgVersions(lean_object* v_lakeEnv_765_, lean_object* v_owner_766_, lean_object* v_pkg_767_, lean_object* v_a_768_){
_start:
{
lean_object* v_url_770_; lean_object* v___x_771_; lean_object* v___x_772_; 
v_url_770_ = l_Lake_Reservoir_pkgVersionsApiUrl(v_lakeEnv_765_, v_owner_766_, v_pkg_767_);
v___x_771_ = l_Lake_Reservoir_lakeHeaders;
v___x_772_ = l_Lake_getUrl(v_url_770_, v___x_771_, v_a_768_);
if (lean_ptr_tag(v___x_772_) == 0)
{
lean_object* v_a_773_; lean_object* v_a_774_; lean_object* v___x_776_; uint8_t v_isShared_777_; uint8_t v_isSharedCheck_853_; 
v_a_773_ = lean_ctor_get(v___x_772_, 0);
v_a_774_ = lean_ctor_get(v___x_772_, 1);
v_isSharedCheck_853_ = !lean_is_exclusive(v___x_772_);
if (v_isSharedCheck_853_ == 0)
{
v___x_776_ = v___x_772_;
v_isShared_777_ = v_isSharedCheck_853_;
goto v_resetjp_775_;
}
else
{
lean_inc(v_a_774_);
lean_inc(v_a_773_);
lean_dec(v___x_772_);
v___x_776_ = lean_box(0);
v_isShared_777_ = v_isSharedCheck_853_;
goto v_resetjp_775_;
}
v_resetjp_775_:
{
lean_object* v___y_778_; uint8_t v___y_779_; 
lean_inc(v_a_773_);
{
struct lean_results_1 _res = l_Lean_Json_parse(v_a_773_);
v___y_778_ = _res.v0;
v___y_779_ = _res.v1;
}
if (v___y_779_ == 0)
{
lean_object* v___x_780_; lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___x_784_; lean_object* v___x_785_; uint8_t v___x_786_; lean_object* v___x_787_; lean_object* v___x_788_; lean_object* v___x_789_; lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___x_796_; lean_object* v___x_797_; uint8_t v___x_798_; lean_object* v___x_799_; lean_object* v___x_800_; lean_object* v___x_802_; 
v___x_780_ = ((lean_object*)(l_Lake_Reservoir_pkgApiUrl___closed__1));
v___x_781_ = lean_string_append(v_owner_766_, v___x_780_);
v___x_782_ = lean_string_append(v___x_781_, v_pkg_767_);
v___x_783_ = ((lean_object*)(l_Lake_Reservoir_fetchPkg_x3f___closed__0));
lean_inc_ref(v___x_782_);
v___x_784_ = lean_string_append(v___x_782_, v___x_783_);
v___x_785_ = lean_string_append(v___x_784_, v___y_778_);
lean_dec(v___y_778_);
v___x_786_ = 3;
v___x_787_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_787_, 0, v___x_785_);
lean_ctor_set_uint8(v___x_787_, sizeof(void*)*1, v___x_786_);
v___x_788_ = lean_array_get_size(v_a_774_);
v___x_789_ = lean_array_push(v_a_774_, v___x_787_);
v___x_790_ = ((lean_object*)(l_Lake_Reservoir_fetchPkg_x3f___closed__1));
v___x_791_ = lean_string_append(v___x_782_, v___x_790_);
v___x_792_ = lean_unsigned_to_nat(0u);
v___x_793_ = lean_string_utf8_byte_size(v_a_773_);
v___x_794_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_794_, 0, v_a_773_);
lean_ctor_set(v___x_794_, 1, v___x_792_);
lean_ctor_set(v___x_794_, 2, v___x_793_);
v___x_795_ = l_String_Slice_trimAscii(v___x_794_);
v___x_796_ = l_String_Slice_toString(v___x_795_);
lean_dec_ref(v___x_795_);
v___x_797_ = lean_string_append(v___x_791_, v___x_796_);
lean_dec_ref(v___x_796_);
v___x_798_ = 0;
v___x_799_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_799_, 0, v___x_797_);
lean_ctor_set_uint8(v___x_799_, sizeof(void*)*1, v___x_798_);
v___x_800_ = lean_array_push(v___x_789_, v___x_799_);
if (v_isShared_777_ == 0)
{
lean_ctor_set_tag(v___x_776_, 1);
lean_ctor_set(v___x_776_, 1, v___x_800_);
lean_ctor_set(v___x_776_, 0, v___x_788_);
v___x_802_ = v___x_776_;
goto v_reusejp_801_;
}
else
{
lean_object* v_reuseFailAlloc_803_; 
v_reuseFailAlloc_803_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_803_, 0, v___x_788_);
lean_ctor_set(v_reuseFailAlloc_803_, 1, v___x_800_);
v___x_802_ = v_reuseFailAlloc_803_;
goto v_reusejp_801_;
}
v_reusejp_801_:
{
return v___x_802_;
}
}
else
{
lean_object* v___y_804_; uint8_t v___y_805_; 
{
struct lean_results_1 _res = l_Lake_ReservoirResp_fromJson_x3f___at___00Lake_Reservoir_fetchPkgVersions_spec__0(v___y_778_);
v___y_804_ = _res.v0;
v___y_805_ = _res.v1;
}
if (v___y_805_ == 0)
{
lean_object* v___x_806_; lean_object* v___x_807_; lean_object* v___x_808_; lean_object* v___x_809_; lean_object* v___x_810_; lean_object* v___x_811_; uint8_t v___x_812_; lean_object* v___x_813_; lean_object* v___x_814_; lean_object* v___x_815_; lean_object* v___x_816_; lean_object* v___x_817_; lean_object* v___x_818_; lean_object* v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; uint8_t v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v___x_828_; 
v___x_806_ = ((lean_object*)(l_Lake_Reservoir_pkgApiUrl___closed__1));
v___x_807_ = lean_string_append(v_owner_766_, v___x_806_);
v___x_808_ = lean_string_append(v___x_807_, v_pkg_767_);
v___x_809_ = ((lean_object*)(l_Lake_Reservoir_fetchPkg_x3f___closed__2));
lean_inc_ref(v___x_808_);
v___x_810_ = lean_string_append(v___x_808_, v___x_809_);
v___x_811_ = lean_string_append(v___x_810_, v___y_804_);
lean_dec(v___y_804_);
v___x_812_ = 3;
v___x_813_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_813_, 0, v___x_811_);
lean_ctor_set_uint8(v___x_813_, sizeof(void*)*1, v___x_812_);
v___x_814_ = lean_array_get_size(v_a_774_);
v___x_815_ = lean_array_push(v_a_774_, v___x_813_);
v___x_816_ = ((lean_object*)(l_Lake_Reservoir_fetchPkg_x3f___closed__1));
v___x_817_ = lean_string_append(v___x_808_, v___x_816_);
v___x_818_ = lean_unsigned_to_nat(0u);
v___x_819_ = lean_string_utf8_byte_size(v_a_773_);
v___x_820_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_820_, 0, v_a_773_);
lean_ctor_set(v___x_820_, 1, v___x_818_);
lean_ctor_set(v___x_820_, 2, v___x_819_);
v___x_821_ = l_String_Slice_trimAscii(v___x_820_);
v___x_822_ = l_String_Slice_toString(v___x_821_);
lean_dec_ref(v___x_821_);
v___x_823_ = lean_string_append(v___x_817_, v___x_822_);
lean_dec_ref(v___x_822_);
v___x_824_ = 0;
v___x_825_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_825_, 0, v___x_823_);
lean_ctor_set_uint8(v___x_825_, sizeof(void*)*1, v___x_824_);
v___x_826_ = lean_array_push(v___x_815_, v___x_825_);
if (v_isShared_777_ == 0)
{
lean_ctor_set_tag(v___x_776_, 1);
lean_ctor_set(v___x_776_, 1, v___x_826_);
lean_ctor_set(v___x_776_, 0, v___x_814_);
v___x_828_ = v___x_776_;
goto v_reusejp_827_;
}
else
{
lean_object* v_reuseFailAlloc_829_; 
v_reuseFailAlloc_829_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_829_, 0, v___x_814_);
lean_ctor_set(v_reuseFailAlloc_829_, 1, v___x_826_);
v___x_828_ = v_reuseFailAlloc_829_;
goto v_reusejp_827_;
}
v_reusejp_827_:
{
return v___x_828_;
}
}
else
{
lean_dec(v_a_773_);
if (lean_obj_tag(v___y_804_) == 0)
{
lean_object* v_a_830_; lean_object* v___x_832_; 
lean_dec_ref(v_owner_766_);
v_a_830_ = lean_ctor_get(v___y_804_, 0);
lean_inc(v_a_830_);
lean_dec_ref_known(v___y_804_, 1);
if (v_isShared_777_ == 0)
{
lean_ctor_set(v___x_776_, 0, v_a_830_);
v___x_832_ = v___x_776_;
goto v_reusejp_831_;
}
else
{
lean_object* v_reuseFailAlloc_833_; 
v_reuseFailAlloc_833_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_833_, 0, v_a_830_);
lean_ctor_set(v_reuseFailAlloc_833_, 1, v_a_774_);
v___x_832_ = v_reuseFailAlloc_833_;
goto v_reusejp_831_;
}
v_reusejp_831_:
{
return v___x_832_;
}
}
else
{
lean_object* v_status_834_; lean_object* v_message_835_; lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v___x_839_; lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___x_845_; uint8_t v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___x_849_; lean_object* v___x_851_; 
v_status_834_ = lean_ctor_get(v___y_804_, 0);
lean_inc(v_status_834_);
v_message_835_ = lean_ctor_get(v___y_804_, 1);
lean_inc_ref(v_message_835_);
lean_dec_ref_known(v___y_804_, 2);
v___x_836_ = ((lean_object*)(l_Lake_Reservoir_pkgApiUrl___closed__1));
v___x_837_ = lean_string_append(v_owner_766_, v___x_836_);
v___x_838_ = lean_string_append(v___x_837_, v_pkg_767_);
v___x_839_ = ((lean_object*)(l_Lake_Reservoir_fetchPkgVersions___closed__0));
v___x_840_ = lean_string_append(v___x_838_, v___x_839_);
v___x_841_ = l_Nat_reprFast(v_status_834_);
lean_dec(v_status_834_);
v___x_842_ = lean_string_append(v___x_840_, v___x_841_);
lean_dec_ref(v___x_841_);
v___x_843_ = ((lean_object*)(l_Lake_Reservoir_fetchPkgVersions___closed__1));
v___x_844_ = lean_string_append(v___x_842_, v___x_843_);
v___x_845_ = lean_string_append(v___x_844_, v_message_835_);
lean_dec_ref(v_message_835_);
v___x_846_ = 3;
v___x_847_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_847_, 0, v___x_845_);
lean_ctor_set_uint8(v___x_847_, sizeof(void*)*1, v___x_846_);
v___x_848_ = lean_array_get_size(v_a_774_);
v___x_849_ = lean_array_push(v_a_774_, v___x_847_);
if (v_isShared_777_ == 0)
{
lean_ctor_set_tag(v___x_776_, 1);
lean_ctor_set(v___x_776_, 1, v___x_849_);
lean_ctor_set(v___x_776_, 0, v___x_848_);
v___x_851_ = v___x_776_;
goto v_reusejp_850_;
}
else
{
lean_object* v_reuseFailAlloc_852_; 
v_reuseFailAlloc_852_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_852_, 0, v___x_848_);
lean_ctor_set(v_reuseFailAlloc_852_, 1, v___x_849_);
v___x_851_ = v_reuseFailAlloc_852_;
goto v_reusejp_850_;
}
v_reusejp_850_:
{
return v___x_851_;
}
}
}
}
}
}
else
{
lean_object* v_a_854_; lean_object* v_a_855_; lean_object* v___x_857_; uint8_t v_isShared_858_; uint8_t v_isSharedCheck_870_; 
v_a_854_ = lean_ctor_get(v___x_772_, 0);
v_a_855_ = lean_ctor_get(v___x_772_, 1);
v_isSharedCheck_870_ = !lean_is_exclusive(v___x_772_);
if (v_isSharedCheck_870_ == 0)
{
v___x_857_ = v___x_772_;
v_isShared_858_ = v_isSharedCheck_870_;
goto v_resetjp_856_;
}
else
{
lean_inc(v_a_855_);
lean_inc(v_a_854_);
lean_dec(v___x_772_);
v___x_857_ = lean_box(0);
v_isShared_858_ = v_isSharedCheck_870_;
goto v_resetjp_856_;
}
v_resetjp_856_:
{
lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v___x_863_; uint8_t v___x_864_; lean_object* v___x_865_; lean_object* v___x_866_; lean_object* v___x_868_; 
v___x_859_ = ((lean_object*)(l_Lake_Reservoir_pkgApiUrl___closed__1));
v___x_860_ = lean_string_append(v_owner_766_, v___x_859_);
v___x_861_ = lean_string_append(v___x_860_, v_pkg_767_);
v___x_862_ = ((lean_object*)(l_Lake_Reservoir_fetchPkg_x3f___closed__4));
v___x_863_ = lean_string_append(v___x_861_, v___x_862_);
v___x_864_ = 3;
v___x_865_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_865_, 0, v___x_863_);
lean_ctor_set_uint8(v___x_865_, sizeof(void*)*1, v___x_864_);
v___x_866_ = lean_array_push(v_a_855_, v___x_865_);
if (v_isShared_858_ == 0)
{
lean_ctor_set(v___x_857_, 1, v___x_866_);
v___x_868_ = v___x_857_;
goto v_reusejp_867_;
}
else
{
lean_object* v_reuseFailAlloc_869_; 
v_reuseFailAlloc_869_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_869_, 0, v_a_854_);
lean_ctor_set(v_reuseFailAlloc_869_, 1, v___x_866_);
v___x_868_ = v_reuseFailAlloc_869_;
goto v_reusejp_867_;
}
v_reusejp_867_:
{
return v___x_868_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Reservoir_fetchPkgVersions___boxed(lean_object* v_lakeEnv_871_, lean_object* v_owner_872_, lean_object* v_pkg_873_, lean_object* v_a_874_, lean_object* v_a_875_){
_start:
{
lean_object* v_res_876_; 
v_res_876_ = l_Lake_Reservoir_fetchPkgVersions(v_lakeEnv_871_, v_owner_872_, v_pkg_873_, v_a_874_);
lean_dec_ref(v_pkg_873_);
return v_res_876_;
}
}
lean_object* runtime_initialize_Init_Control_Do(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_JsonObject(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_Version(uint8_t builtin);
lean_object* runtime_initialize_Lake_Config_Env(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_Reservoir(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_Url(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Reservoir(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Init_Control_Do(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_JsonObject(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_Version(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Config_Env(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_Reservoir(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_Url(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Reservoir(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Control_Do(uint8_t builtin);
lean_object* initialize_Lake_Util_JsonObject(uint8_t builtin);
lean_object* initialize_Lake_Util_Version(uint8_t builtin);
lean_object* initialize_Lake_Config_Env(uint8_t builtin);
lean_object* initialize_Lake_Util_Reservoir(uint8_t builtin);
lean_object* initialize_Lake_Util_Url(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Reservoir(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Control_Do(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_JsonObject(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_Version(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Config_Env(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_Reservoir(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_Url(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Reservoir(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Reservoir(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Reservoir(builtin);
}
#ifdef __cplusplus
}
#endif
