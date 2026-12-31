// Lean compiler output
// Module: Lake.Build.ExternLib
// Imports: public import Lake.Config.FacetConfig public import Lake.Build.Job.Monad import Lake.Build.Job.Register import Lake.Build.Common import Lake.Build.Infos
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
lean_object* l_Lake_mkRelPathString(lean_object*);
lean_object* l_Lean_Json_compress(lean_object*);
extern lean_object* l_Lake_instDataKindFilePath;
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lake_ensureJob___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lake_Job_toOpaque___redArg(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lake_Job_renew___redArg(lean_object*);
extern lean_object* l_Lake_ExternLib_keyword;
lean_object* l_Lake_BuildTrace_nil(lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* l_System_FilePath_fileStem(lean_object*);
extern uint8_t l_System_Platform_isWindows;
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_string_memcmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_Pos_nextn(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
extern lean_object* l_Lake_instDataKindDynlib;
lean_object* l_Lake_Job_mapM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
extern uint64_t l_Lake_Hash_nil;
uint64_t lean_string_hash(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lake_BuildTrace_mix(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* lean_nat_to_int(lean_object*);
extern lean_object* l_Lake_platformTrace;
extern lean_object* l_Lake_sharedLibExt;
lean_object* l_System_FilePath_withExtension(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lake_compileSharedLib(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern uint8_t l_System_Platform_isOSX;
lean_object* l_Lake_buildFileUnlessUpToDate_x27(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
extern lean_object* l_Lake_ExternLib_staticFacet;
extern lean_object* l_Lake_ExternLib_defaultFacet;
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
extern lean_object* l_Lake_ExternLib_sharedFacet;
extern lean_object* l_Lake_ExternLib_dynlibFacet;
LEAN_EXPORT lean_object* l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildStatic___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildStatic___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildStatic___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "static"};
static const lean_object* l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildStatic___closed__0 = (const lean_object*)&l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildStatic___closed__0_value;
static const lean_string_object l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildStatic___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = ":static"};
static const lean_object* l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildStatic___closed__1 = (const lean_object*)&l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildStatic___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildStatic(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildStatic___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_ExternLib_staticFacetConfig_spec__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_ExternLib_staticFacetConfig_spec__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_ExternLib_staticFacetConfig___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_formatQuery___at___00Lake_ExternLib_staticFacetConfig_spec__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_ExternLib_staticFacetConfig___closed__0 = (const lean_object*)&l_Lake_ExternLib_staticFacetConfig___closed__0_value;
static const lean_closure_object l_Lake_ExternLib_staticFacetConfig___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildStatic___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_ExternLib_staticFacetConfig___closed__1 = (const lean_object*)&l_Lake_ExternLib_staticFacetConfig___closed__1_value;
static lean_once_cell_t l_Lake_ExternLib_staticFacetConfig___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_ExternLib_staticFacetConfig___closed__2;
LEAN_EXPORT lean_object* l_Lake_ExternLib_staticFacetConfig;
static const lean_string_object l_Lake_buildLeanSharedLibOfStatic___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "-L"};
static const lean_object* l_Lake_buildLeanSharedLibOfStatic___lam__0___closed__0 = (const lean_object*)&l_Lake_buildLeanSharedLibOfStatic___lam__0___closed__0_value;
static lean_once_cell_t l_Lake_buildLeanSharedLibOfStatic___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_buildLeanSharedLibOfStatic___lam__0___closed__1;
static const lean_string_object l_Lake_buildLeanSharedLibOfStatic___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "-Wl,--whole-archive"};
static const lean_object* l_Lake_buildLeanSharedLibOfStatic___lam__0___closed__2 = (const lean_object*)&l_Lake_buildLeanSharedLibOfStatic___lam__0___closed__2_value;
static const lean_string_object l_Lake_buildLeanSharedLibOfStatic___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "-Wl,--no-whole-archive"};
static const lean_object* l_Lake_buildLeanSharedLibOfStatic___lam__0___closed__3 = (const lean_object*)&l_Lake_buildLeanSharedLibOfStatic___lam__0___closed__3_value;
static lean_once_cell_t l_Lake_buildLeanSharedLibOfStatic___lam__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_buildLeanSharedLibOfStatic___lam__0___closed__4;
static const lean_string_object l_Lake_buildLeanSharedLibOfStatic___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "-Wl,-force_load,"};
static const lean_object* l_Lake_buildLeanSharedLibOfStatic___lam__0___closed__5 = (const lean_object*)&l_Lake_buildLeanSharedLibOfStatic___lam__0___closed__5_value;
LEAN_EXPORT lean_object* l_Lake_buildLeanSharedLibOfStatic___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildLeanSharedLibOfStatic___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint64_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_buildLeanSharedLibOfStatic_spec__1(lean_object*, size_t, size_t, uint64_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_buildLeanSharedLibOfStatic_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_foldl___at___00List_toString___at___00Lake_buildLeanSharedLibOfStatic_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l_List_foldl___at___00List_toString___at___00Lake_buildLeanSharedLibOfStatic_spec__0_spec__0___closed__0 = (const lean_object*)&l_List_foldl___at___00List_toString___at___00Lake_buildLeanSharedLibOfStatic_spec__0_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00Lake_buildLeanSharedLibOfStatic_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00Lake_buildLeanSharedLibOfStatic_spec__0_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_List_toString___at___00Lake_buildLeanSharedLibOfStatic_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "[]"};
static const lean_object* l_List_toString___at___00Lake_buildLeanSharedLibOfStatic_spec__0___closed__0 = (const lean_object*)&l_List_toString___at___00Lake_buildLeanSharedLibOfStatic_spec__0___closed__0_value;
static const lean_string_object l_List_toString___at___00Lake_buildLeanSharedLibOfStatic_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_List_toString___at___00Lake_buildLeanSharedLibOfStatic_spec__0___closed__1 = (const lean_object*)&l_List_toString___at___00Lake_buildLeanSharedLibOfStatic_spec__0___closed__1_value;
static const lean_string_object l_List_toString___at___00Lake_buildLeanSharedLibOfStatic_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_List_toString___at___00Lake_buildLeanSharedLibOfStatic_spec__0___closed__2 = (const lean_object*)&l_List_toString___at___00Lake_buildLeanSharedLibOfStatic_spec__0___closed__2_value;
LEAN_EXPORT lean_object* l_List_toString___at___00Lake_buildLeanSharedLibOfStatic_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_List_toString___at___00Lake_buildLeanSharedLibOfStatic_spec__0___boxed(lean_object*);
static const lean_string_object l_Lake_buildLeanSharedLibOfStatic___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "pure: "};
static const lean_object* l_Lake_buildLeanSharedLibOfStatic___lam__1___closed__0 = (const lean_object*)&l_Lake_buildLeanSharedLibOfStatic___lam__1___closed__0_value;
static const lean_string_object l_Lake_buildLeanSharedLibOfStatic___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "#"};
static const lean_object* l_Lake_buildLeanSharedLibOfStatic___lam__1___closed__1 = (const lean_object*)&l_Lake_buildLeanSharedLibOfStatic___lam__1___closed__1_value;
static lean_once_cell_t l_Lake_buildLeanSharedLibOfStatic___lam__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_buildLeanSharedLibOfStatic___lam__1___closed__2;
static lean_once_cell_t l_Lake_buildLeanSharedLibOfStatic___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_buildLeanSharedLibOfStatic___lam__1___closed__3;
LEAN_EXPORT lean_object* l_Lake_buildLeanSharedLibOfStatic___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildLeanSharedLibOfStatic___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildLeanSharedLibOfStatic(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildLeanSharedLibOfStatic___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildShared___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildShared___lam__0___closed__0 = (const lean_object*)&l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildShared___lam__0___closed__0_value;
static const lean_string_object l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildShared___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "<nil>"};
static const lean_object* l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildShared___lam__0___closed__1 = (const lean_object*)&l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildShared___lam__0___closed__1_value;
static lean_once_cell_t l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildShared___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildShared___lam__0___closed__2;
LEAN_EXPORT lean_object* l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildShared___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildShared___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildShared___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = ":shared"};
static const lean_object* l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildShared___closed__0 = (const lean_object*)&l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildShared___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildShared(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildShared___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_ExternLib_sharedFacetConfig___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildShared___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_ExternLib_sharedFacetConfig___closed__0 = (const lean_object*)&l_Lake_ExternLib_sharedFacetConfig___closed__0_value;
static lean_once_cell_t l_Lake_ExternLib_sharedFacetConfig___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_ExternLib_sharedFacetConfig___closed__1;
LEAN_EXPORT lean_object* l_Lake_ExternLib_sharedFacetConfig;
static const lean_string_object l___private_Lake_Build_ExternLib_0__Lake_computeDynlibOfShared___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "shared library `"};
static const lean_object* l___private_Lake_Build_ExternLib_0__Lake_computeDynlibOfShared___lam__0___closed__0 = (const lean_object*)&l___private_Lake_Build_ExternLib_0__Lake_computeDynlibOfShared___lam__0___closed__0_value;
static const lean_string_object l___private_Lake_Build_ExternLib_0__Lake_computeDynlibOfShared___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 59, .m_capacity = 59, .m_length = 58, .m_data = "` does not start with `lib`; this is not supported on Unix"};
static const lean_object* l___private_Lake_Build_ExternLib_0__Lake_computeDynlibOfShared___lam__0___closed__1 = (const lean_object*)&l___private_Lake_Build_ExternLib_0__Lake_computeDynlibOfShared___lam__0___closed__1_value;
static const lean_string_object l___private_Lake_Build_ExternLib_0__Lake_computeDynlibOfShared___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "lib"};
static const lean_object* l___private_Lake_Build_ExternLib_0__Lake_computeDynlibOfShared___lam__0___closed__2 = (const lean_object*)&l___private_Lake_Build_ExternLib_0__Lake_computeDynlibOfShared___lam__0___closed__2_value;
static const lean_array_object l___private_Lake_Build_ExternLib_0__Lake_computeDynlibOfShared___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lake_Build_ExternLib_0__Lake_computeDynlibOfShared___lam__0___closed__3 = (const lean_object*)&l___private_Lake_Build_ExternLib_0__Lake_computeDynlibOfShared___lam__0___closed__3_value;
static const lean_string_object l___private_Lake_Build_ExternLib_0__Lake_computeDynlibOfShared___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "` has no file name"};
static const lean_object* l___private_Lake_Build_ExternLib_0__Lake_computeDynlibOfShared___lam__0___closed__4 = (const lean_object*)&l___private_Lake_Build_ExternLib_0__Lake_computeDynlibOfShared___lam__0___closed__4_value;
LEAN_EXPORT lean_object* l___private_Lake_Build_ExternLib_0__Lake_computeDynlibOfShared___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_ExternLib_0__Lake_computeDynlibOfShared___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lake_Build_ExternLib_0__Lake_computeDynlibOfShared___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lake_Build_ExternLib_0__Lake_computeDynlibOfShared___lam__0___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lake_Build_ExternLib_0__Lake_computeDynlibOfShared___closed__0 = (const lean_object*)&l___private_Lake_Build_ExternLib_0__Lake_computeDynlibOfShared___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_Build_ExternLib_0__Lake_computeDynlibOfShared(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_ExternLib_0__Lake_computeDynlibOfShared___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recComputeDynlib___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recComputeDynlib___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recComputeDynlib___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = ":dynlib"};
static const lean_object* l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recComputeDynlib___closed__0 = (const lean_object*)&l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recComputeDynlib___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recComputeDynlib(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recComputeDynlib___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_ExternLib_dynlibFacetConfig_spec__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_ExternLib_dynlibFacetConfig_spec__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_ExternLib_dynlibFacetConfig___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_formatQuery___at___00Lake_ExternLib_dynlibFacetConfig_spec__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_ExternLib_dynlibFacetConfig___closed__0 = (const lean_object*)&l_Lake_ExternLib_dynlibFacetConfig___closed__0_value;
static const lean_closure_object l_Lake_ExternLib_dynlibFacetConfig___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recComputeDynlib___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_ExternLib_dynlibFacetConfig___closed__1 = (const lean_object*)&l_Lake_ExternLib_dynlibFacetConfig___closed__1_value;
static lean_once_cell_t l_Lake_ExternLib_dynlibFacetConfig___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_ExternLib_dynlibFacetConfig___closed__2;
LEAN_EXPORT lean_object* l_Lake_ExternLib_dynlibFacetConfig;
LEAN_EXPORT lean_object* l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildDefault(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildDefault___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_ExternLib_defaultFacetConfig___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildDefault___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_ExternLib_defaultFacetConfig___closed__0 = (const lean_object*)&l_Lake_ExternLib_defaultFacetConfig___closed__0_value;
static lean_once_cell_t l_Lake_ExternLib_defaultFacetConfig___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_ExternLib_defaultFacetConfig___closed__1;
LEAN_EXPORT lean_object* l_Lake_ExternLib_defaultFacetConfig;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_ExternLib_initFacetConfigs_spec__0___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lake_ExternLib_initFacetConfigs___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_ExternLib_initFacetConfigs___closed__0;
static lean_once_cell_t l_Lake_ExternLib_initFacetConfigs___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_ExternLib_initFacetConfigs___closed__1;
static lean_once_cell_t l_Lake_ExternLib_initFacetConfigs___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_ExternLib_initFacetConfigs___closed__2;
static lean_once_cell_t l_Lake_ExternLib_initFacetConfigs___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_ExternLib_initFacetConfigs___closed__3;
LEAN_EXPORT lean_object* l_Lake_ExternLib_initFacetConfigs;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_ExternLib_initFacetConfigs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildStatic___lam__0(lean_object* v___x_1_, lean_object* v_config_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_, lean_object* v___y_7_, lean_object* v___y_8_){
_start:
{
lean_object* v___x_10_; 
lean_inc_ref(v___y_7_);
lean_inc_ref(v___y_6_);
lean_inc(v___y_5_);
lean_inc(v___y_4_);
v___x_10_ = lean_apply_7(v___y_3_, v___x_1_, v___y_4_, v___y_5_, v___y_6_, v___y_7_, v___y_8_, lean_box(0));
if (lean_ptr_tag(v___x_10_) == 0)
{
lean_object* v_a_11_; lean_object* v_a_12_; lean_object* v___x_14_; uint8_t v_isShared_15_; uint8_t v_isSharedCheck_20_; 
v_a_11_ = lean_ctor_get(v___x_10_, 0);
v_a_12_ = lean_ctor_get(v___x_10_, 1);
v_isSharedCheck_20_ = !lean_is_exclusive(v___x_10_);
if (v_isSharedCheck_20_ == 0)
{
v___x_14_ = v___x_10_;
v_isShared_15_ = v_isSharedCheck_20_;
goto v_resetjp_13_;
}
else
{
lean_inc(v_a_12_);
lean_inc(v_a_11_);
lean_dec(v___x_10_);
v___x_14_ = lean_box(0);
v_isShared_15_ = v_isSharedCheck_20_;
goto v_resetjp_13_;
}
v_resetjp_13_:
{
lean_object* v___x_16_; lean_object* v___x_18_; 
v___x_16_ = lean_apply_1(v_config_2_, v_a_11_);
if (v_isShared_15_ == 0)
{
lean_ctor_set(v___x_14_, 0, v___x_16_);
v___x_18_ = v___x_14_;
goto v_reusejp_17_;
}
else
{
lean_object* v_reuseFailAlloc_19_; 
v_reuseFailAlloc_19_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_19_, 0, v___x_16_);
lean_ctor_set(v_reuseFailAlloc_19_, 1, v_a_12_);
v___x_18_ = v_reuseFailAlloc_19_;
goto v_reusejp_17_;
}
v_reusejp_17_:
{
return v___x_18_;
}
}
}
else
{
lean_object* v_a_21_; lean_object* v_a_22_; lean_object* v___x_24_; uint8_t v_isShared_25_; uint8_t v_isSharedCheck_29_; 
lean_dec(v_config_2_);
v_a_21_ = lean_ctor_get(v___x_10_, 0);
v_a_22_ = lean_ctor_get(v___x_10_, 1);
v_isSharedCheck_29_ = !lean_is_exclusive(v___x_10_);
if (v_isSharedCheck_29_ == 0)
{
v___x_24_ = v___x_10_;
v_isShared_25_ = v_isSharedCheck_29_;
goto v_resetjp_23_;
}
else
{
lean_inc(v_a_22_);
lean_inc(v_a_21_);
lean_dec(v___x_10_);
v___x_24_ = lean_box(0);
v_isShared_25_ = v_isSharedCheck_29_;
goto v_resetjp_23_;
}
v_resetjp_23_:
{
lean_object* v___x_27_; 
if (v_isShared_25_ == 0)
{
v___x_27_ = v___x_24_;
goto v_reusejp_26_;
}
else
{
lean_object* v_reuseFailAlloc_28_; 
v_reuseFailAlloc_28_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_28_, 0, v_a_21_);
lean_ctor_set(v_reuseFailAlloc_28_, 1, v_a_22_);
v___x_27_ = v_reuseFailAlloc_28_;
goto v_reusejp_26_;
}
v_reusejp_26_:
{
return v___x_27_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildStatic___lam__0___boxed(lean_object* v___x_30_, lean_object* v_config_31_, lean_object* v___y_32_, lean_object* v___y_33_, lean_object* v___y_34_, lean_object* v___y_35_, lean_object* v___y_36_, lean_object* v___y_37_, lean_object* v___y_38_){
_start:
{
lean_object* v_res_39_; 
v_res_39_ = l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildStatic___lam__0(v___x_30_, v_config_31_, v___y_32_, v___y_33_, v___y_34_, v___y_35_, v___y_36_, v___y_37_);
lean_dec_ref(v___y_36_);
lean_dec_ref(v___y_35_);
lean_dec(v___y_34_);
lean_dec(v___y_33_);
return v_res_39_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildStatic(lean_object* v_lib_42_, lean_object* v_a_43_, lean_object* v_a_44_, lean_object* v_a_45_, lean_object* v_a_46_, lean_object* v_a_47_, lean_object* v_a_48_){
_start:
{
lean_object* v_pkg_50_; lean_object* v_name_51_; lean_object* v_config_52_; lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; uint8_t v___x_56_; lean_object* v___x_57_; lean_object* v___x_58_; lean_object* v___x_59_; lean_object* v___x_60_; lean_object* v___f_61_; uint8_t v___x_62_; lean_object* v___x_63_; 
v_pkg_50_ = lean_ctor_get(v_lib_42_, 0);
lean_inc_ref(v_pkg_50_);
v_name_51_ = lean_ctor_get(v_lib_42_, 1);
lean_inc(v_name_51_);
v_config_52_ = lean_ctor_get(v_lib_42_, 2);
lean_inc(v_config_52_);
lean_dec_ref(v_lib_42_);
v___x_53_ = l_Lake_instDataKindFilePath;
v___x_54_ = ((lean_object*)(l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildStatic___closed__0));
v___x_55_ = l_Lean_Name_str___override(v_name_51_, v___x_54_);
v___x_56_ = 1;
lean_inc(v___x_55_);
v___x_57_ = l_Lean_Name_toString(v___x_55_, v___x_56_);
v___x_58_ = ((lean_object*)(l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildStatic___closed__1));
v___x_59_ = lean_string_append(v___x_57_, v___x_58_);
v___x_60_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_60_, 0, v_pkg_50_);
lean_ctor_set(v___x_60_, 1, v___x_55_);
v___f_61_ = lean_alloc_closure((void*)(l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildStatic___lam__0___boxed), 9, 2);
lean_closure_set(v___f_61_, 0, v___x_60_);
lean_closure_set(v___f_61_, 1, v_config_52_);
v___x_62_ = 0;
v___x_63_ = l_Lake_ensureJob___redArg(v___x_53_, v___f_61_, v_a_43_, v_a_44_, v_a_45_, v_a_46_, v_a_47_, v_a_48_);
if (lean_ptr_tag(v___x_63_) == 0)
{
lean_object* v_a_64_; lean_object* v_a_65_; lean_object* v___x_67_; uint8_t v_isShared_68_; uint8_t v_isSharedCheck_88_; 
v_a_64_ = lean_ctor_get(v___x_63_, 0);
v_a_65_ = lean_ctor_get(v___x_63_, 1);
v_isSharedCheck_88_ = !lean_is_exclusive(v___x_63_);
if (v_isSharedCheck_88_ == 0)
{
v___x_67_ = v___x_63_;
v_isShared_68_ = v_isSharedCheck_88_;
goto v_resetjp_66_;
}
else
{
lean_inc(v_a_65_);
lean_inc(v_a_64_);
lean_dec(v___x_63_);
v___x_67_ = lean_box(0);
v_isShared_68_ = v_isSharedCheck_88_;
goto v_resetjp_66_;
}
v_resetjp_66_:
{
lean_object* v_task_69_; lean_object* v_kind_70_; lean_object* v___x_72_; uint8_t v_isShared_73_; uint8_t v_isSharedCheck_86_; 
v_task_69_ = lean_ctor_get(v_a_64_, 0);
v_kind_70_ = lean_ctor_get(v_a_64_, 1);
v_isSharedCheck_86_ = !lean_is_exclusive(v_a_64_);
if (v_isSharedCheck_86_ == 0)
{
lean_object* v_unused_87_; 
v_unused_87_ = lean_ctor_get(v_a_64_, 2);
lean_dec(v_unused_87_);
v___x_72_ = v_a_64_;
v_isShared_73_ = v_isSharedCheck_86_;
goto v_resetjp_71_;
}
else
{
lean_inc(v_kind_70_);
lean_inc(v_task_69_);
lean_dec(v_a_64_);
v___x_72_ = lean_box(0);
v_isShared_73_ = v_isSharedCheck_86_;
goto v_resetjp_71_;
}
v_resetjp_71_:
{
lean_object* v_registeredJobs_74_; lean_object* v_job_76_; 
v_registeredJobs_74_ = lean_ctor_get(v_a_47_, 4);
if (v_isShared_73_ == 0)
{
lean_ctor_set(v___x_72_, 2, v___x_59_);
v_job_76_ = v___x_72_;
goto v_reusejp_75_;
}
else
{
lean_object* v_reuseFailAlloc_85_; 
v_reuseFailAlloc_85_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_85_, 0, v_task_69_);
lean_ctor_set(v_reuseFailAlloc_85_, 1, v_kind_70_);
lean_ctor_set(v_reuseFailAlloc_85_, 2, v___x_59_);
v_job_76_ = v_reuseFailAlloc_85_;
goto v_reusejp_75_;
}
v_reusejp_75_:
{
lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_83_; 
lean_ctor_set_uint8(v_job_76_, sizeof(void*)*3, v___x_62_);
v___x_77_ = lean_st_ref_take(v_registeredJobs_74_);
lean_inc_ref(v_job_76_);
v___x_78_ = l_Lake_Job_toOpaque___redArg(v_job_76_);
v___x_79_ = lean_array_push(v___x_77_, v___x_78_);
v___x_80_ = lean_st_ref_put(v_registeredJobs_74_, v___x_79_);
v___x_81_ = l_Lake_Job_renew___redArg(v_job_76_);
if (v_isShared_68_ == 0)
{
lean_ctor_set(v___x_67_, 0, v___x_81_);
v___x_83_ = v___x_67_;
goto v_reusejp_82_;
}
else
{
lean_object* v_reuseFailAlloc_84_; 
v_reuseFailAlloc_84_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_84_, 0, v___x_81_);
lean_ctor_set(v_reuseFailAlloc_84_, 1, v_a_65_);
v___x_83_ = v_reuseFailAlloc_84_;
goto v_reusejp_82_;
}
v_reusejp_82_:
{
return v___x_83_;
}
}
}
}
}
else
{
lean_dec_ref(v___x_59_);
return v___x_63_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildStatic___boxed(lean_object* v_lib_89_, lean_object* v_a_90_, lean_object* v_a_91_, lean_object* v_a_92_, lean_object* v_a_93_, lean_object* v_a_94_, lean_object* v_a_95_, lean_object* v_a_96_){
_start:
{
lean_object* v_res_97_; 
v_res_97_ = l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildStatic(v_lib_89_, v_a_90_, v_a_91_, v_a_92_, v_a_93_, v_a_94_, v_a_95_);
lean_dec_ref(v_a_94_);
lean_dec_ref(v_a_93_);
lean_dec(v_a_92_);
lean_dec(v_a_91_);
return v_res_97_;
}
}
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_ExternLib_staticFacetConfig_spec__0(uint8_t v_fmt_98_, lean_object* v_a_99_){
_start:
{
if (v_fmt_98_ == 0)
{
return v_a_99_;
}
else
{
lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; 
v___x_100_ = l_Lake_mkRelPathString(v_a_99_);
v___x_101_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_101_, 0, v___x_100_);
v___x_102_ = l_Lean_Json_compress(v___x_101_);
return v___x_102_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_ExternLib_staticFacetConfig_spec__0___boxed(lean_object* v_fmt_103_, lean_object* v_a_104_){
_start:
{
uint8_t v_fmt_boxed_105_; lean_object* v_res_106_; 
v_fmt_boxed_105_ = lean_unbox(v_fmt_103_);
v_res_106_ = l_Lake_formatQuery___at___00Lake_ExternLib_staticFacetConfig_spec__0(v_fmt_boxed_105_, v_a_104_);
return v_res_106_;
}
}
static lean_object* _init_l_Lake_ExternLib_staticFacetConfig___closed__2(void){
_start:
{
lean_object* v___f_109_; uint8_t v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; 
v___f_109_ = ((lean_object*)(l_Lake_ExternLib_staticFacetConfig___closed__0));
v___x_110_ = 1;
v___x_111_ = l_Lake_instDataKindFilePath;
v___x_112_ = ((lean_object*)(l_Lake_ExternLib_staticFacetConfig___closed__1));
v___x_113_ = l_Lake_ExternLib_keyword;
v___x_114_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_114_, 0, v___x_113_);
lean_ctor_set(v___x_114_, 1, v___x_112_);
lean_ctor_set(v___x_114_, 2, v___x_111_);
lean_ctor_set(v___x_114_, 3, v___f_109_);
lean_ctor_set_uint8(v___x_114_, sizeof(void*)*4, v___x_110_);
lean_ctor_set_uint8(v___x_114_, sizeof(void*)*4 + 1, v___x_110_);
return v___x_114_;
}
}
static lean_object* _init_l_Lake_ExternLib_staticFacetConfig(void){
_start:
{
lean_object* v___x_115_; 
v___x_115_ = lean_obj_once(&l_Lake_ExternLib_staticFacetConfig___closed__2, &l_Lake_ExternLib_staticFacetConfig___closed__2_once, _init_l_Lake_ExternLib_staticFacetConfig___closed__2);
return v___x_115_;
}
}
static lean_object* _init_l_Lake_buildLeanSharedLibOfStatic___lam__0___closed__1(void){
_start:
{
lean_object* v___x_117_; lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; 
v___x_117_ = ((lean_object*)(l_Lake_buildLeanSharedLibOfStatic___lam__0___closed__0));
v___x_118_ = lean_unsigned_to_nat(2u);
v___x_119_ = lean_mk_empty_array_with_capacity(v___x_118_);
v___x_120_ = lean_array_push(v___x_119_, v___x_117_);
return v___x_120_;
}
}
static lean_object* _init_l_Lake_buildLeanSharedLibOfStatic___lam__0___closed__4(void){
_start:
{
lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; 
v___x_123_ = ((lean_object*)(l_Lake_buildLeanSharedLibOfStatic___lam__0___closed__2));
v___x_124_ = lean_unsigned_to_nat(3u);
v___x_125_ = lean_mk_empty_array_with_capacity(v___x_124_);
v___x_126_ = lean_array_push(v___x_125_, v___x_123_);
return v___x_126_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildLeanSharedLibOfStatic___lam__0(lean_object* v_weakArgs_128_, lean_object* v_traceArgs_129_, lean_object* v___x_130_, lean_object* v_staticLib_131_, lean_object* v___y_132_, lean_object* v___y_133_, lean_object* v___y_134_, lean_object* v___y_135_, lean_object* v___y_136_, lean_object* v___y_137_){
_start:
{
lean_object* v_toContext_139_; lean_object* v_lakeEnv_140_; lean_object* v_log_141_; uint8_t v_action_142_; uint8_t v_wantsRebuild_143_; uint8_t v_canceled_144_; lean_object* v_trace_145_; lean_object* v_buildTime_146_; lean_object* v___x_148_; uint8_t v_isShared_149_; uint8_t v_isSharedCheck_198_; 
v_toContext_139_ = lean_ctor_get(v___y_136_, 1);
v_lakeEnv_140_ = lean_ctor_get(v_toContext_139_, 0);
v_log_141_ = lean_ctor_get(v___y_137_, 0);
v_action_142_ = lean_ctor_get_uint8(v___y_137_, sizeof(void*)*3);
v_wantsRebuild_143_ = lean_ctor_get_uint8(v___y_137_, sizeof(void*)*3 + 1);
v_canceled_144_ = lean_ctor_get_uint8(v___y_137_, sizeof(void*)*3 + 2);
v_trace_145_ = lean_ctor_get(v___y_137_, 1);
v_buildTime_146_ = lean_ctor_get(v___y_137_, 2);
v_isSharedCheck_198_ = !lean_is_exclusive(v___y_137_);
if (v_isSharedCheck_198_ == 0)
{
v___x_148_ = v___y_137_;
v_isShared_149_ = v_isSharedCheck_198_;
goto v_resetjp_147_;
}
else
{
lean_inc(v_buildTime_146_);
lean_inc(v_trace_145_);
lean_inc(v_log_141_);
lean_dec(v___y_137_);
v___x_148_ = lean_box(0);
v_isShared_149_ = v_isSharedCheck_198_;
goto v_resetjp_147_;
}
v_resetjp_147_:
{
lean_object* v_lean_150_; lean_object* v___y_152_; uint8_t v___x_188_; 
v_lean_150_ = lean_ctor_get(v_lakeEnv_140_, 1);
v___x_188_ = l_System_Platform_isOSX;
if (v___x_188_ == 0)
{
lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_192_; 
v___x_189_ = ((lean_object*)(l_Lake_buildLeanSharedLibOfStatic___lam__0___closed__3));
v___x_190_ = lean_obj_once(&l_Lake_buildLeanSharedLibOfStatic___lam__0___closed__4, &l_Lake_buildLeanSharedLibOfStatic___lam__0___closed__4_once, _init_l_Lake_buildLeanSharedLibOfStatic___lam__0___closed__4);
v___x_191_ = lean_array_push(v___x_190_, v_staticLib_131_);
v___x_192_ = lean_array_push(v___x_191_, v___x_189_);
v___y_152_ = v___x_192_;
goto v___jp_151_;
}
else
{
lean_object* v___x_193_; lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___x_196_; lean_object* v___x_197_; 
v___x_193_ = ((lean_object*)(l_Lake_buildLeanSharedLibOfStatic___lam__0___closed__5));
v___x_194_ = lean_string_append(v___x_193_, v_staticLib_131_);
lean_dec_ref(v_staticLib_131_);
v___x_195_ = lean_unsigned_to_nat(1u);
v___x_196_ = lean_mk_empty_array_with_capacity(v___x_195_);
v___x_197_ = lean_array_push(v___x_196_, v___x_194_);
v___y_152_ = v___x_197_;
goto v___jp_151_;
}
v___jp_151_:
{
lean_object* v_leanLibDir_153_; lean_object* v_cc_154_; lean_object* v_ccLinkSharedFlags_155_; lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; 
v_leanLibDir_153_ = lean_ctor_get(v_lean_150_, 3);
v_cc_154_ = lean_ctor_get(v_lean_150_, 14);
v_ccLinkSharedFlags_155_ = lean_ctor_get(v_lean_150_, 20);
v___x_156_ = l_Array_append___redArg(v___y_152_, v_weakArgs_128_);
v___x_157_ = l_Array_append___redArg(v___x_156_, v_traceArgs_129_);
v___x_158_ = lean_obj_once(&l_Lake_buildLeanSharedLibOfStatic___lam__0___closed__1, &l_Lake_buildLeanSharedLibOfStatic___lam__0___closed__1_once, _init_l_Lake_buildLeanSharedLibOfStatic___lam__0___closed__1);
lean_inc_ref(v_leanLibDir_153_);
v___x_159_ = lean_array_push(v___x_158_, v_leanLibDir_153_);
v___x_160_ = l_Array_append___redArg(v___x_157_, v___x_159_);
lean_dec_ref(v___x_159_);
v___x_161_ = l_Array_append___redArg(v___x_160_, v_ccLinkSharedFlags_155_);
v___x_162_ = lean_box(0);
lean_inc_ref(v_cc_154_);
v___x_163_ = l_Lake_compileSharedLib(v___x_130_, v___x_161_, v_cc_154_, v___x_162_, v_log_141_);
lean_dec_ref(v___x_161_);
if (lean_ptr_tag(v___x_163_) == 0)
{
lean_object* v_a_164_; lean_object* v_a_165_; lean_object* v___x_167_; uint8_t v_isShared_168_; uint8_t v_isSharedCheck_175_; 
v_a_164_ = lean_ctor_get(v___x_163_, 0);
v_a_165_ = lean_ctor_get(v___x_163_, 1);
v_isSharedCheck_175_ = !lean_is_exclusive(v___x_163_);
if (v_isSharedCheck_175_ == 0)
{
v___x_167_ = v___x_163_;
v_isShared_168_ = v_isSharedCheck_175_;
goto v_resetjp_166_;
}
else
{
lean_inc(v_a_165_);
lean_inc(v_a_164_);
lean_dec(v___x_163_);
v___x_167_ = lean_box(0);
v_isShared_168_ = v_isSharedCheck_175_;
goto v_resetjp_166_;
}
v_resetjp_166_:
{
lean_object* v___x_170_; 
if (v_isShared_149_ == 0)
{
lean_ctor_set(v___x_148_, 0, v_a_165_);
v___x_170_ = v___x_148_;
goto v_reusejp_169_;
}
else
{
lean_object* v_reuseFailAlloc_174_; 
v_reuseFailAlloc_174_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_174_, 0, v_a_165_);
lean_ctor_set(v_reuseFailAlloc_174_, 1, v_trace_145_);
lean_ctor_set(v_reuseFailAlloc_174_, 2, v_buildTime_146_);
lean_ctor_set_uint8(v_reuseFailAlloc_174_, sizeof(void*)*3, v_action_142_);
lean_ctor_set_uint8(v_reuseFailAlloc_174_, sizeof(void*)*3 + 1, v_wantsRebuild_143_);
lean_ctor_set_uint8(v_reuseFailAlloc_174_, sizeof(void*)*3 + 2, v_canceled_144_);
v___x_170_ = v_reuseFailAlloc_174_;
goto v_reusejp_169_;
}
v_reusejp_169_:
{
lean_object* v___x_172_; 
if (v_isShared_168_ == 0)
{
lean_ctor_set(v___x_167_, 1, v___x_170_);
v___x_172_ = v___x_167_;
goto v_reusejp_171_;
}
else
{
lean_object* v_reuseFailAlloc_173_; 
v_reuseFailAlloc_173_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_173_, 0, v_a_164_);
lean_ctor_set(v_reuseFailAlloc_173_, 1, v___x_170_);
v___x_172_ = v_reuseFailAlloc_173_;
goto v_reusejp_171_;
}
v_reusejp_171_:
{
return v___x_172_;
}
}
}
}
else
{
lean_object* v_a_176_; lean_object* v_a_177_; lean_object* v___x_179_; uint8_t v_isShared_180_; uint8_t v_isSharedCheck_187_; 
v_a_176_ = lean_ctor_get(v___x_163_, 0);
v_a_177_ = lean_ctor_get(v___x_163_, 1);
v_isSharedCheck_187_ = !lean_is_exclusive(v___x_163_);
if (v_isSharedCheck_187_ == 0)
{
v___x_179_ = v___x_163_;
v_isShared_180_ = v_isSharedCheck_187_;
goto v_resetjp_178_;
}
else
{
lean_inc(v_a_177_);
lean_inc(v_a_176_);
lean_dec(v___x_163_);
v___x_179_ = lean_box(0);
v_isShared_180_ = v_isSharedCheck_187_;
goto v_resetjp_178_;
}
v_resetjp_178_:
{
lean_object* v___x_182_; 
if (v_isShared_149_ == 0)
{
lean_ctor_set(v___x_148_, 0, v_a_177_);
v___x_182_ = v___x_148_;
goto v_reusejp_181_;
}
else
{
lean_object* v_reuseFailAlloc_186_; 
v_reuseFailAlloc_186_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_186_, 0, v_a_177_);
lean_ctor_set(v_reuseFailAlloc_186_, 1, v_trace_145_);
lean_ctor_set(v_reuseFailAlloc_186_, 2, v_buildTime_146_);
lean_ctor_set_uint8(v_reuseFailAlloc_186_, sizeof(void*)*3, v_action_142_);
lean_ctor_set_uint8(v_reuseFailAlloc_186_, sizeof(void*)*3 + 1, v_wantsRebuild_143_);
lean_ctor_set_uint8(v_reuseFailAlloc_186_, sizeof(void*)*3 + 2, v_canceled_144_);
v___x_182_ = v_reuseFailAlloc_186_;
goto v_reusejp_181_;
}
v_reusejp_181_:
{
lean_object* v___x_184_; 
if (v_isShared_180_ == 0)
{
lean_ctor_set(v___x_179_, 1, v___x_182_);
v___x_184_ = v___x_179_;
goto v_reusejp_183_;
}
else
{
lean_object* v_reuseFailAlloc_185_; 
v_reuseFailAlloc_185_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_185_, 0, v_a_176_);
lean_ctor_set(v_reuseFailAlloc_185_, 1, v___x_182_);
v___x_184_ = v_reuseFailAlloc_185_;
goto v_reusejp_183_;
}
v_reusejp_183_:
{
return v___x_184_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_buildLeanSharedLibOfStatic___lam__0___boxed(lean_object* v_weakArgs_199_, lean_object* v_traceArgs_200_, lean_object* v___x_201_, lean_object* v_staticLib_202_, lean_object* v___y_203_, lean_object* v___y_204_, lean_object* v___y_205_, lean_object* v___y_206_, lean_object* v___y_207_, lean_object* v___y_208_, lean_object* v___y_209_){
_start:
{
lean_object* v_res_210_; 
v_res_210_ = l_Lake_buildLeanSharedLibOfStatic___lam__0(v_weakArgs_199_, v_traceArgs_200_, v___x_201_, v_staticLib_202_, v___y_203_, v___y_204_, v___y_205_, v___y_206_, v___y_207_, v___y_208_);
lean_dec_ref(v___y_207_);
lean_dec_ref(v___y_206_);
lean_dec(v___y_205_);
lean_dec(v___y_204_);
lean_dec_ref(v___y_203_);
lean_dec_ref(v_traceArgs_200_);
lean_dec_ref(v_weakArgs_199_);
return v_res_210_;
}
}
LEAN_EXPORT uint64_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_buildLeanSharedLibOfStatic_spec__1(lean_object* v_as_211_, size_t v_i_212_, size_t v_stop_213_, uint64_t v_b_214_){
_start:
{
uint8_t v___x_215_; 
v___x_215_ = lean_usize_dec_eq(v_i_212_, v_stop_213_);
if (v___x_215_ == 0)
{
lean_object* v___x_216_; uint64_t v___x_217_; uint64_t v___x_218_; uint64_t v___x_219_; uint64_t v___x_220_; size_t v___x_221_; size_t v___x_222_; 
v___x_216_ = lean_array_uget_borrowed(v_as_211_, v_i_212_);
v___x_217_ = l_Lake_Hash_nil;
v___x_218_ = lean_string_hash(v___x_216_);
v___x_219_ = lean_uint64_mix_hash(v___x_217_, v___x_218_);
v___x_220_ = lean_uint64_mix_hash(v_b_214_, v___x_219_);
v___x_221_ = ((size_t)1ULL);
v___x_222_ = lean_usize_add(v_i_212_, v___x_221_);
v_i_212_ = v___x_222_;
v_b_214_ = v___x_220_;
goto _start;
}
else
{
return v_b_214_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_buildLeanSharedLibOfStatic_spec__1___boxed(lean_object* v_as_224_, lean_object* v_i_225_, lean_object* v_stop_226_, lean_object* v_b_227_){
_start:
{
size_t v_i_boxed_228_; size_t v_stop_boxed_229_; uint64_t v_b_boxed_230_; uint64_t v_res_231_; lean_object* v_r_232_; 
v_i_boxed_228_ = lean_unbox_usize(v_i_225_);
lean_dec(v_i_225_);
v_stop_boxed_229_ = lean_unbox_usize(v_stop_226_);
lean_dec(v_stop_226_);
v_b_boxed_230_ = lean_unbox_uint64(v_b_227_);
lean_dec_ref(v_b_227_);
v_res_231_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_buildLeanSharedLibOfStatic_spec__1(v_as_224_, v_i_boxed_228_, v_stop_boxed_229_, v_b_boxed_230_);
lean_dec_ref(v_as_224_);
v_r_232_ = lean_box_uint64(v_res_231_);
return v_r_232_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00Lake_buildLeanSharedLibOfStatic_spec__0_spec__0(lean_object* v_x_234_, lean_object* v_x_235_){
_start:
{
if (!lean_is_scalar(v_x_235_))
{
lean_object* v_head_236_; lean_object* v_tail_237_; lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; 
v_head_236_ = lean_ctor_get(v_x_235_, 0);
v_tail_237_ = lean_ctor_get(v_x_235_, 1);
v___x_238_ = ((lean_object*)(l_List_foldl___at___00List_toString___at___00Lake_buildLeanSharedLibOfStatic_spec__0_spec__0___closed__0));
v___x_239_ = lean_string_append(v_x_234_, v___x_238_);
v___x_240_ = lean_string_append(v___x_239_, v_head_236_);
v_x_234_ = v___x_240_;
v_x_235_ = v_tail_237_;
goto _start;
}
else
{
return v_x_234_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00Lake_buildLeanSharedLibOfStatic_spec__0_spec__0___boxed(lean_object* v_x_242_, lean_object* v_x_243_){
_start:
{
lean_object* v_res_244_; 
v_res_244_ = l_List_foldl___at___00List_toString___at___00Lake_buildLeanSharedLibOfStatic_spec__0_spec__0(v_x_242_, v_x_243_);
lean_dec(v_x_243_);
return v_res_244_;
}
}
LEAN_EXPORT lean_object* l_List_toString___at___00Lake_buildLeanSharedLibOfStatic_spec__0(lean_object* v_x_248_){
_start:
{
if (!lean_is_scalar(v_x_248_))
{
lean_object* v_tail_250_; 
v_tail_250_ = lean_ctor_get(v_x_248_, 1);
if (!lean_is_scalar(v_tail_250_))
{
lean_object* v_head_256_; lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; uint32_t v___x_260_; lean_object* v___x_261_; 
v_head_256_ = lean_ctor_get(v_x_248_, 0);
v___x_257_ = ((lean_object*)(l_List_toString___at___00Lake_buildLeanSharedLibOfStatic_spec__0___closed__1));
v___x_258_ = lean_string_append(v___x_257_, v_head_256_);
v___x_259_ = l_List_foldl___at___00List_toString___at___00Lake_buildLeanSharedLibOfStatic_spec__0_spec__0(v___x_258_, v_tail_250_);
v___x_260_ = 93;
v___x_261_ = lean_string_push(v___x_259_, v___x_260_);
return v___x_261_;
}
else
{
lean_object* v_head_251_; lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; lean_object* v___x_255_; 
v_head_251_ = lean_ctor_get(v_x_248_, 0);
v___x_252_ = ((lean_object*)(l_List_toString___at___00Lake_buildLeanSharedLibOfStatic_spec__0___closed__1));
v___x_253_ = lean_string_append(v___x_252_, v_head_251_);
v___x_254_ = ((lean_object*)(l_List_toString___at___00Lake_buildLeanSharedLibOfStatic_spec__0___closed__2));
v___x_255_ = lean_string_append(v___x_253_, v___x_254_);
return v___x_255_;
}
}
else
{
lean_object* v___x_249_; 
v___x_249_ = ((lean_object*)(l_List_toString___at___00Lake_buildLeanSharedLibOfStatic_spec__0___closed__0));
return v___x_249_;
}
}
}
LEAN_EXPORT lean_object* l_List_toString___at___00Lake_buildLeanSharedLibOfStatic_spec__0___boxed(lean_object* v_x_262_){
_start:
{
lean_object* v_res_263_; 
v_res_263_ = l_List_toString___at___00Lake_buildLeanSharedLibOfStatic_spec__0(v_x_262_);
lean_dec(v_x_262_);
return v_res_263_;
}
}
static lean_object* _init_l_Lake_buildLeanSharedLibOfStatic___lam__1___closed__2(void){
_start:
{
lean_object* v___x_266_; lean_object* v___x_267_; 
v___x_266_ = lean_unsigned_to_nat(0u);
v___x_267_ = lean_nat_to_int(v___x_266_);
return v___x_267_;
}
}
static lean_object* _init_l_Lake_buildLeanSharedLibOfStatic___lam__1___closed__3(void){
_start:
{
uint32_t v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; 
v___x_268_ = 0;
v___x_269_ = lean_obj_once(&l_Lake_buildLeanSharedLibOfStatic___lam__1___closed__2, &l_Lake_buildLeanSharedLibOfStatic___lam__1___closed__2_once, _init_l_Lake_buildLeanSharedLibOfStatic___lam__1___closed__2);
v___x_270_ = lean_alloc_ctor(0, 1, 4);
lean_ctor_set(v___x_270_, 0, v___x_269_);
lean_ctor_set_uint32(v___x_270_, sizeof(void*)*1, v___x_268_);
return v___x_270_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildLeanSharedLibOfStatic___lam__1(lean_object* v_traceArgs_271_, lean_object* v_weakArgs_272_, lean_object* v_staticLib_273_, lean_object* v___y_274_, lean_object* v___y_275_, lean_object* v___y_276_, lean_object* v___y_277_, lean_object* v___y_278_, lean_object* v___y_279_){
_start:
{
lean_object* v_log_281_; uint8_t v_action_282_; uint8_t v_wantsRebuild_283_; uint8_t v_canceled_284_; lean_object* v_trace_285_; lean_object* v_buildTime_286_; lean_object* v___x_288_; uint8_t v_isShared_289_; uint8_t v_isSharedCheck_339_; 
v_log_281_ = lean_ctor_get(v___y_279_, 0);
v_action_282_ = lean_ctor_get_uint8(v___y_279_, sizeof(void*)*3);
v_wantsRebuild_283_ = lean_ctor_get_uint8(v___y_279_, sizeof(void*)*3 + 1);
v_canceled_284_ = lean_ctor_get_uint8(v___y_279_, sizeof(void*)*3 + 2);
v_trace_285_ = lean_ctor_get(v___y_279_, 1);
v_buildTime_286_ = lean_ctor_get(v___y_279_, 2);
v_isSharedCheck_339_ = !lean_is_exclusive(v___y_279_);
if (v_isSharedCheck_339_ == 0)
{
v___x_288_ = v___y_279_;
v_isShared_289_ = v_isSharedCheck_339_;
goto v_resetjp_287_;
}
else
{
lean_inc(v_buildTime_286_);
lean_inc(v_trace_285_);
lean_inc(v_log_281_);
lean_dec(v___y_279_);
v___x_288_ = lean_box(0);
v_isShared_289_ = v_isSharedCheck_339_;
goto v_resetjp_287_;
}
v_resetjp_287_:
{
lean_object* v_leanTrace_290_; lean_object* v___x_291_; uint64_t v___y_293_; uint64_t v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; uint8_t v___x_335_; 
v_leanTrace_290_ = lean_ctor_get(v___y_278_, 2);
lean_inc_ref(v_leanTrace_290_);
v___x_291_ = l_Lake_BuildTrace_mix(v_trace_285_, v_leanTrace_290_);
v___x_332_ = l_Lake_Hash_nil;
v___x_333_ = lean_unsigned_to_nat(0u);
v___x_334_ = lean_array_get_size(v_traceArgs_271_);
v___x_335_ = lean_nat_dec_lt(v___x_333_, v___x_334_);
if (v___x_335_ == 0)
{
v___y_293_ = v___x_332_;
goto v___jp_292_;
}
else
{
size_t v___x_336_; size_t v___x_337_; uint64_t v___x_338_; 
v___x_336_ = ((size_t)0ULL);
v___x_337_ = lean_usize_of_nat(v___x_334_);
v___x_338_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_buildLeanSharedLibOfStatic_spec__1(v_traceArgs_271_, v___x_336_, v___x_337_, v___x_332_);
v___y_293_ = v___x_338_;
goto v___jp_292_;
}
v___jp_292_:
{
lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_307_; 
v___x_294_ = ((lean_object*)(l_Lake_buildLeanSharedLibOfStatic___lam__1___closed__0));
v___x_295_ = ((lean_object*)(l_Lake_buildLeanSharedLibOfStatic___lam__1___closed__1));
lean_inc_ref(v_traceArgs_271_);
v___x_296_ = lean_array_to_list(v_traceArgs_271_);
v___x_297_ = l_List_toString___at___00Lake_buildLeanSharedLibOfStatic_spec__0(v___x_296_);
lean_dec(v___x_296_);
v___x_298_ = lean_string_append(v___x_295_, v___x_297_);
lean_dec_ref(v___x_297_);
v___x_299_ = lean_string_append(v___x_294_, v___x_298_);
lean_dec_ref(v___x_298_);
v___x_300_ = lean_box(0);
v___x_301_ = lean_obj_once(&l_Lake_buildLeanSharedLibOfStatic___lam__1___closed__3, &l_Lake_buildLeanSharedLibOfStatic___lam__1___closed__3_once, _init_l_Lake_buildLeanSharedLibOfStatic___lam__1___closed__3);
v___x_302_ = lean_alloc_ctor(0, 3, 8);
lean_ctor_set(v___x_302_, 0, v___x_299_);
lean_ctor_set(v___x_302_, 1, v___x_300_);
lean_ctor_set(v___x_302_, 2, v___x_301_);
lean_ctor_set_uint64(v___x_302_, sizeof(void*)*3, v___y_293_);
v___x_303_ = l_Lake_BuildTrace_mix(v___x_291_, v___x_302_);
v___x_304_ = l_Lake_platformTrace;
v___x_305_ = l_Lake_BuildTrace_mix(v___x_303_, v___x_304_);
if (v_isShared_289_ == 0)
{
lean_ctor_set(v___x_288_, 1, v___x_305_);
v___x_307_ = v___x_288_;
goto v_reusejp_306_;
}
else
{
lean_object* v_reuseFailAlloc_331_; 
v_reuseFailAlloc_331_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_331_, 0, v_log_281_);
lean_ctor_set(v_reuseFailAlloc_331_, 1, v___x_305_);
lean_ctor_set(v_reuseFailAlloc_331_, 2, v_buildTime_286_);
lean_ctor_set_uint8(v_reuseFailAlloc_331_, sizeof(void*)*3, v_action_282_);
lean_ctor_set_uint8(v_reuseFailAlloc_331_, sizeof(void*)*3 + 1, v_wantsRebuild_283_);
lean_ctor_set_uint8(v_reuseFailAlloc_331_, sizeof(void*)*3 + 2, v_canceled_284_);
v___x_307_ = v_reuseFailAlloc_331_;
goto v_reusejp_306_;
}
v_reusejp_306_:
{
lean_object* v___x_308_; lean_object* v___x_309_; lean_object* v___f_310_; uint8_t v___x_311_; lean_object* v___x_312_; 
v___x_308_ = l_Lake_sharedLibExt;
lean_inc_ref(v_staticLib_273_);
v___x_309_ = l_System_FilePath_withExtension(v_staticLib_273_, v___x_308_);
lean_inc_ref_n(v___x_309_, 2);
v___f_310_ = lean_alloc_closure((void*)(l_Lake_buildLeanSharedLibOfStatic___lam__0___boxed), 11, 4);
lean_closure_set(v___f_310_, 0, v_weakArgs_272_);
lean_closure_set(v___f_310_, 1, v_traceArgs_271_);
lean_closure_set(v___f_310_, 2, v___x_309_);
lean_closure_set(v___f_310_, 3, v_staticLib_273_);
v___x_311_ = 0;
v___x_312_ = l_Lake_buildFileUnlessUpToDate_x27(v___x_309_, v___f_310_, v___x_311_, v___y_274_, v___y_275_, v___y_276_, v___y_277_, v___y_278_, v___x_307_);
if (lean_ptr_tag(v___x_312_) == 0)
{
lean_object* v_a_313_; lean_object* v___x_315_; uint8_t v_isShared_316_; uint8_t v_isSharedCheck_320_; 
v_a_313_ = lean_ctor_get(v___x_312_, 1);
v_isSharedCheck_320_ = !lean_is_exclusive(v___x_312_);
if (v_isSharedCheck_320_ == 0)
{
lean_object* v_unused_321_; 
v_unused_321_ = lean_ctor_get(v___x_312_, 0);
lean_dec(v_unused_321_);
v___x_315_ = v___x_312_;
v_isShared_316_ = v_isSharedCheck_320_;
goto v_resetjp_314_;
}
else
{
lean_inc(v_a_313_);
lean_dec(v___x_312_);
v___x_315_ = lean_box(0);
v_isShared_316_ = v_isSharedCheck_320_;
goto v_resetjp_314_;
}
v_resetjp_314_:
{
lean_object* v___x_318_; 
if (v_isShared_316_ == 0)
{
lean_ctor_set(v___x_315_, 0, v___x_309_);
v___x_318_ = v___x_315_;
goto v_reusejp_317_;
}
else
{
lean_object* v_reuseFailAlloc_319_; 
v_reuseFailAlloc_319_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_319_, 0, v___x_309_);
lean_ctor_set(v_reuseFailAlloc_319_, 1, v_a_313_);
v___x_318_ = v_reuseFailAlloc_319_;
goto v_reusejp_317_;
}
v_reusejp_317_:
{
return v___x_318_;
}
}
}
else
{
lean_object* v_a_322_; lean_object* v_a_323_; lean_object* v___x_325_; uint8_t v_isShared_326_; uint8_t v_isSharedCheck_330_; 
lean_dec_ref(v___x_309_);
v_a_322_ = lean_ctor_get(v___x_312_, 0);
v_a_323_ = lean_ctor_get(v___x_312_, 1);
v_isSharedCheck_330_ = !lean_is_exclusive(v___x_312_);
if (v_isSharedCheck_330_ == 0)
{
v___x_325_ = v___x_312_;
v_isShared_326_ = v_isSharedCheck_330_;
goto v_resetjp_324_;
}
else
{
lean_inc(v_a_323_);
lean_inc(v_a_322_);
lean_dec(v___x_312_);
v___x_325_ = lean_box(0);
v_isShared_326_ = v_isSharedCheck_330_;
goto v_resetjp_324_;
}
v_resetjp_324_:
{
lean_object* v___x_328_; 
if (v_isShared_326_ == 0)
{
v___x_328_ = v___x_325_;
goto v_reusejp_327_;
}
else
{
lean_object* v_reuseFailAlloc_329_; 
v_reuseFailAlloc_329_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_329_, 0, v_a_322_);
lean_ctor_set(v_reuseFailAlloc_329_, 1, v_a_323_);
v___x_328_ = v_reuseFailAlloc_329_;
goto v_reusejp_327_;
}
v_reusejp_327_:
{
return v___x_328_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_buildLeanSharedLibOfStatic___lam__1___boxed(lean_object* v_traceArgs_340_, lean_object* v_weakArgs_341_, lean_object* v_staticLib_342_, lean_object* v___y_343_, lean_object* v___y_344_, lean_object* v___y_345_, lean_object* v___y_346_, lean_object* v___y_347_, lean_object* v___y_348_, lean_object* v___y_349_){
_start:
{
lean_object* v_res_350_; 
v_res_350_ = l_Lake_buildLeanSharedLibOfStatic___lam__1(v_traceArgs_340_, v_weakArgs_341_, v_staticLib_342_, v___y_343_, v___y_344_, v___y_345_, v___y_346_, v___y_347_, v___y_348_);
lean_dec_ref(v___y_347_);
lean_dec_ref(v___y_346_);
lean_dec(v___y_345_);
lean_dec(v___y_344_);
return v_res_350_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildLeanSharedLibOfStatic(lean_object* v_staticLibJob_351_, lean_object* v_weakArgs_352_, lean_object* v_traceArgs_353_, lean_object* v_a_354_, lean_object* v_a_355_, lean_object* v_a_356_, lean_object* v_a_357_, lean_object* v_a_358_, lean_object* v_a_359_){
_start:
{
lean_object* v___f_361_; lean_object* v___x_362_; lean_object* v___x_363_; uint8_t v___x_364_; lean_object* v___x_365_; 
v___f_361_ = lean_alloc_closure((void*)(l_Lake_buildLeanSharedLibOfStatic___lam__1___boxed), 10, 2);
lean_closure_set(v___f_361_, 0, v_traceArgs_353_);
lean_closure_set(v___f_361_, 1, v_weakArgs_352_);
v___x_362_ = l_Lake_instDataKindFilePath;
v___x_363_ = lean_unsigned_to_nat(0u);
v___x_364_ = 0;
v___x_365_ = l_Lake_Job_mapM___redArg(v___x_362_, v_staticLibJob_351_, v___f_361_, v___x_363_, v___x_364_, v_a_354_, v_a_355_, v_a_356_, v_a_357_, v_a_358_, v_a_359_);
return v___x_365_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildLeanSharedLibOfStatic___boxed(lean_object* v_staticLibJob_366_, lean_object* v_weakArgs_367_, lean_object* v_traceArgs_368_, lean_object* v_a_369_, lean_object* v_a_370_, lean_object* v_a_371_, lean_object* v_a_372_, lean_object* v_a_373_, lean_object* v_a_374_, lean_object* v_a_375_){
_start:
{
lean_object* v_res_376_; 
v_res_376_ = l_Lake_buildLeanSharedLibOfStatic(v_staticLibJob_366_, v_weakArgs_367_, v_traceArgs_368_, v_a_369_, v_a_370_, v_a_371_, v_a_372_, v_a_373_, v_a_374_);
lean_dec_ref(v_a_374_);
lean_dec_ref(v_a_373_);
lean_dec_ref(v_a_372_);
lean_dec(v_a_371_);
lean_dec(v_a_370_);
return v_res_376_;
}
}
static lean_object* _init_l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildShared___lam__0___closed__2(void){
_start:
{
lean_object* v___x_380_; lean_object* v___x_381_; 
v___x_380_ = ((lean_object*)(l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildShared___lam__0___closed__1));
v___x_381_ = l_Lake_BuildTrace_nil(v___x_380_);
return v___x_381_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildShared___lam__0(lean_object* v___x_382_, lean_object* v_config_383_, lean_object* v___y_384_, lean_object* v___y_385_, lean_object* v___y_386_, lean_object* v___y_387_, lean_object* v___y_388_, lean_object* v___y_389_){
_start:
{
lean_object* v___x_391_; 
lean_inc_ref(v___y_384_);
lean_inc_ref(v___y_388_);
lean_inc_ref(v___y_387_);
lean_inc(v___y_386_);
lean_inc(v___y_385_);
v___x_391_ = lean_apply_7(v___y_384_, v___x_382_, v___y_385_, v___y_386_, v___y_387_, v___y_388_, v___y_389_, lean_box(0));
if (lean_ptr_tag(v___x_391_) == 0)
{
lean_object* v_toLeanConfig_392_; lean_object* v_a_393_; lean_object* v_a_394_; lean_object* v___x_396_; uint8_t v_isShared_397_; uint8_t v_isSharedCheck_405_; 
v_toLeanConfig_392_ = lean_ctor_get(v_config_383_, 1);
lean_inc_ref(v_toLeanConfig_392_);
lean_dec_ref(v_config_383_);
v_a_393_ = lean_ctor_get(v___x_391_, 0);
v_a_394_ = lean_ctor_get(v___x_391_, 1);
v_isSharedCheck_405_ = !lean_is_exclusive(v___x_391_);
if (v_isSharedCheck_405_ == 0)
{
v___x_396_ = v___x_391_;
v_isShared_397_ = v_isSharedCheck_405_;
goto v_resetjp_395_;
}
else
{
lean_inc(v_a_394_);
lean_inc(v_a_393_);
lean_dec(v___x_391_);
v___x_396_ = lean_box(0);
v_isShared_397_ = v_isSharedCheck_405_;
goto v_resetjp_395_;
}
v_resetjp_395_:
{
lean_object* v_moreLinkArgs_398_; lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_403_; 
v_moreLinkArgs_398_ = lean_ctor_get(v_toLeanConfig_392_, 8);
lean_inc_ref(v_moreLinkArgs_398_);
lean_dec_ref(v_toLeanConfig_392_);
v___x_399_ = ((lean_object*)(l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildShared___lam__0___closed__0));
v___x_400_ = lean_obj_once(&l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildShared___lam__0___closed__2, &l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildShared___lam__0___closed__2_once, _init_l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildShared___lam__0___closed__2);
v___x_401_ = l_Lake_buildLeanSharedLibOfStatic(v_a_393_, v_moreLinkArgs_398_, v___x_399_, v___y_384_, v___y_385_, v___y_386_, v___y_387_, v___y_388_, v___x_400_);
if (v_isShared_397_ == 0)
{
lean_ctor_set(v___x_396_, 0, v___x_401_);
v___x_403_ = v___x_396_;
goto v_reusejp_402_;
}
else
{
lean_object* v_reuseFailAlloc_404_; 
v_reuseFailAlloc_404_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_404_, 0, v___x_401_);
lean_ctor_set(v_reuseFailAlloc_404_, 1, v_a_394_);
v___x_403_ = v_reuseFailAlloc_404_;
goto v_reusejp_402_;
}
v_reusejp_402_:
{
return v___x_403_;
}
}
}
else
{
lean_dec_ref(v___y_384_);
lean_dec_ref(v_config_383_);
return v___x_391_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildShared___lam__0___boxed(lean_object* v___x_406_, lean_object* v_config_407_, lean_object* v___y_408_, lean_object* v___y_409_, lean_object* v___y_410_, lean_object* v___y_411_, lean_object* v___y_412_, lean_object* v___y_413_, lean_object* v___y_414_){
_start:
{
lean_object* v_res_415_; 
v_res_415_ = l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildShared___lam__0(v___x_406_, v_config_407_, v___y_408_, v___y_409_, v___y_410_, v___y_411_, v___y_412_, v___y_413_);
lean_dec_ref(v___y_412_);
lean_dec_ref(v___y_411_);
lean_dec(v___y_410_);
lean_dec(v___y_409_);
return v_res_415_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildShared(lean_object* v_lib_417_, lean_object* v_a_418_, lean_object* v_a_419_, lean_object* v_a_420_, lean_object* v_a_421_, lean_object* v_a_422_, lean_object* v_a_423_){
_start:
{
lean_object* v_pkg_425_; lean_object* v_name_426_; lean_object* v_keyName_427_; lean_object* v_config_428_; lean_object* v___x_429_; lean_object* v___x_430_; lean_object* v___x_431_; uint8_t v___x_432_; lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___f_440_; uint8_t v___x_441_; lean_object* v___x_442_; 
v_pkg_425_ = lean_ctor_get(v_lib_417_, 0);
v_name_426_ = lean_ctor_get(v_lib_417_, 1);
v_keyName_427_ = lean_ctor_get(v_pkg_425_, 2);
v_config_428_ = lean_ctor_get(v_pkg_425_, 6);
lean_inc_ref(v_config_428_);
v___x_429_ = l_Lake_instDataKindFilePath;
v___x_430_ = ((lean_object*)(l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildStatic___closed__0));
lean_inc_n(v_name_426_, 2);
v___x_431_ = l_Lean_Name_str___override(v_name_426_, v___x_430_);
v___x_432_ = 1;
v___x_433_ = l_Lean_Name_toString(v___x_431_, v___x_432_);
v___x_434_ = ((lean_object*)(l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildShared___closed__0));
v___x_435_ = lean_string_append(v___x_433_, v___x_434_);
v___x_436_ = l_Lake_ExternLib_staticFacet;
lean_inc(v_keyName_427_);
v___x_437_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_437_, 0, v_keyName_427_);
lean_ctor_set(v___x_437_, 1, v_name_426_);
v___x_438_ = l_Lake_ExternLib_keyword;
v___x_439_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_439_, 0, v___x_437_);
lean_ctor_set(v___x_439_, 1, v___x_438_);
lean_ctor_set(v___x_439_, 2, v_lib_417_);
lean_ctor_set(v___x_439_, 3, v___x_436_);
v___f_440_ = lean_alloc_closure((void*)(l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildShared___lam__0___boxed), 9, 2);
lean_closure_set(v___f_440_, 0, v___x_439_);
lean_closure_set(v___f_440_, 1, v_config_428_);
v___x_441_ = 0;
v___x_442_ = l_Lake_ensureJob___redArg(v___x_429_, v___f_440_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_);
if (lean_ptr_tag(v___x_442_) == 0)
{
lean_object* v_a_443_; lean_object* v_a_444_; lean_object* v___x_446_; uint8_t v_isShared_447_; uint8_t v_isSharedCheck_467_; 
v_a_443_ = lean_ctor_get(v___x_442_, 0);
v_a_444_ = lean_ctor_get(v___x_442_, 1);
v_isSharedCheck_467_ = !lean_is_exclusive(v___x_442_);
if (v_isSharedCheck_467_ == 0)
{
v___x_446_ = v___x_442_;
v_isShared_447_ = v_isSharedCheck_467_;
goto v_resetjp_445_;
}
else
{
lean_inc(v_a_444_);
lean_inc(v_a_443_);
lean_dec(v___x_442_);
v___x_446_ = lean_box(0);
v_isShared_447_ = v_isSharedCheck_467_;
goto v_resetjp_445_;
}
v_resetjp_445_:
{
lean_object* v_task_448_; lean_object* v_kind_449_; lean_object* v___x_451_; uint8_t v_isShared_452_; uint8_t v_isSharedCheck_465_; 
v_task_448_ = lean_ctor_get(v_a_443_, 0);
v_kind_449_ = lean_ctor_get(v_a_443_, 1);
v_isSharedCheck_465_ = !lean_is_exclusive(v_a_443_);
if (v_isSharedCheck_465_ == 0)
{
lean_object* v_unused_466_; 
v_unused_466_ = lean_ctor_get(v_a_443_, 2);
lean_dec(v_unused_466_);
v___x_451_ = v_a_443_;
v_isShared_452_ = v_isSharedCheck_465_;
goto v_resetjp_450_;
}
else
{
lean_inc(v_kind_449_);
lean_inc(v_task_448_);
lean_dec(v_a_443_);
v___x_451_ = lean_box(0);
v_isShared_452_ = v_isSharedCheck_465_;
goto v_resetjp_450_;
}
v_resetjp_450_:
{
lean_object* v_registeredJobs_453_; lean_object* v_job_455_; 
v_registeredJobs_453_ = lean_ctor_get(v_a_422_, 4);
if (v_isShared_452_ == 0)
{
lean_ctor_set(v___x_451_, 2, v___x_435_);
v_job_455_ = v___x_451_;
goto v_reusejp_454_;
}
else
{
lean_object* v_reuseFailAlloc_464_; 
v_reuseFailAlloc_464_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_464_, 0, v_task_448_);
lean_ctor_set(v_reuseFailAlloc_464_, 1, v_kind_449_);
lean_ctor_set(v_reuseFailAlloc_464_, 2, v___x_435_);
v_job_455_ = v_reuseFailAlloc_464_;
goto v_reusejp_454_;
}
v_reusejp_454_:
{
lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_462_; 
lean_ctor_set_uint8(v_job_455_, sizeof(void*)*3, v___x_441_);
v___x_456_ = lean_st_ref_take(v_registeredJobs_453_);
lean_inc_ref(v_job_455_);
v___x_457_ = l_Lake_Job_toOpaque___redArg(v_job_455_);
v___x_458_ = lean_array_push(v___x_456_, v___x_457_);
v___x_459_ = lean_st_ref_put(v_registeredJobs_453_, v___x_458_);
v___x_460_ = l_Lake_Job_renew___redArg(v_job_455_);
if (v_isShared_447_ == 0)
{
lean_ctor_set(v___x_446_, 0, v___x_460_);
v___x_462_ = v___x_446_;
goto v_reusejp_461_;
}
else
{
lean_object* v_reuseFailAlloc_463_; 
v_reuseFailAlloc_463_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_463_, 0, v___x_460_);
lean_ctor_set(v_reuseFailAlloc_463_, 1, v_a_444_);
v___x_462_ = v_reuseFailAlloc_463_;
goto v_reusejp_461_;
}
v_reusejp_461_:
{
return v___x_462_;
}
}
}
}
}
else
{
lean_dec_ref(v___x_435_);
return v___x_442_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildShared___boxed(lean_object* v_lib_468_, lean_object* v_a_469_, lean_object* v_a_470_, lean_object* v_a_471_, lean_object* v_a_472_, lean_object* v_a_473_, lean_object* v_a_474_, lean_object* v_a_475_){
_start:
{
lean_object* v_res_476_; 
v_res_476_ = l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildShared(v_lib_468_, v_a_469_, v_a_470_, v_a_471_, v_a_472_, v_a_473_, v_a_474_);
lean_dec_ref(v_a_473_);
lean_dec_ref(v_a_472_);
lean_dec(v_a_471_);
lean_dec(v_a_470_);
return v_res_476_;
}
}
static lean_object* _init_l_Lake_ExternLib_sharedFacetConfig___closed__1(void){
_start:
{
lean_object* v___f_478_; uint8_t v___x_479_; lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v___x_483_; 
v___f_478_ = ((lean_object*)(l_Lake_ExternLib_staticFacetConfig___closed__0));
v___x_479_ = 1;
v___x_480_ = l_Lake_instDataKindFilePath;
v___x_481_ = ((lean_object*)(l_Lake_ExternLib_sharedFacetConfig___closed__0));
v___x_482_ = l_Lake_ExternLib_keyword;
v___x_483_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_483_, 0, v___x_482_);
lean_ctor_set(v___x_483_, 1, v___x_481_);
lean_ctor_set(v___x_483_, 2, v___x_480_);
lean_ctor_set(v___x_483_, 3, v___f_478_);
lean_ctor_set_uint8(v___x_483_, sizeof(void*)*4, v___x_479_);
lean_ctor_set_uint8(v___x_483_, sizeof(void*)*4 + 1, v___x_479_);
return v___x_483_;
}
}
static lean_object* _init_l_Lake_ExternLib_sharedFacetConfig(void){
_start:
{
lean_object* v___x_484_; 
v___x_484_ = lean_obj_once(&l_Lake_ExternLib_sharedFacetConfig___closed__1, &l_Lake_ExternLib_sharedFacetConfig___closed__1_once, _init_l_Lake_ExternLib_sharedFacetConfig___closed__1);
return v___x_484_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_ExternLib_0__Lake_computeDynlibOfShared___lam__0(lean_object* v_sharedLib_491_, lean_object* v___y_492_, lean_object* v___y_493_, lean_object* v___y_494_, lean_object* v___y_495_, lean_object* v___y_496_, lean_object* v___y_497_){
_start:
{
lean_object* v___x_522_; 
lean_inc_ref(v_sharedLib_491_);
v___x_522_ = l_System_FilePath_fileStem(v_sharedLib_491_);
if (lean_obj_tag(v___x_522_) == 1)
{
lean_object* v_val_523_; uint8_t v___x_524_; 
v_val_523_ = lean_ctor_get(v___x_522_, 0);
lean_inc(v_val_523_);
lean_dec_ref_known(v___x_522_, 1);
v___x_524_ = l_System_Platform_isWindows;
if (v___x_524_ == 0)
{
lean_object* v___x_525_; lean_object* v___x_526_; uint8_t v___x_527_; 
v___x_525_ = lean_string_utf8_byte_size(v_val_523_);
v___x_526_ = lean_unsigned_to_nat(3u);
v___x_527_ = lean_nat_dec_le(v___x_526_, v___x_525_);
if (v___x_527_ == 0)
{
lean_dec(v_val_523_);
goto v___jp_499_;
}
else
{
lean_object* v___x_528_; lean_object* v___x_529_; uint8_t v___x_530_; 
v___x_528_ = ((lean_object*)(l___private_Lake_Build_ExternLib_0__Lake_computeDynlibOfShared___lam__0___closed__2));
v___x_529_ = lean_unsigned_to_nat(0u);
v___x_530_ = lean_string_memcmp(v_val_523_, v___x_528_, v___x_529_, v___x_529_, v___x_526_);
if (v___x_530_ == 0)
{
lean_dec(v_val_523_);
goto v___jp_499_;
}
else
{
lean_object* v___x_531_; lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v___x_535_; lean_object* v___x_536_; 
lean_inc(v_val_523_);
v___x_531_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_531_, 0, v_val_523_);
lean_ctor_set(v___x_531_, 1, v___x_529_);
lean_ctor_set(v___x_531_, 2, v___x_525_);
v___x_532_ = l_String_Slice_Pos_nextn(v___x_531_, v___x_529_, v___x_526_);
lean_dec_ref_known(v___x_531_, 3);
v___x_533_ = lean_string_utf8_extract_fast(v_val_523_, v___x_532_, v___x_525_);
lean_dec(v___x_532_);
lean_dec(v_val_523_);
v___x_534_ = ((lean_object*)(l___private_Lake_Build_ExternLib_0__Lake_computeDynlibOfShared___lam__0___closed__3));
v___x_535_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_535_, 0, v_sharedLib_491_);
lean_ctor_set(v___x_535_, 1, v___x_533_);
lean_ctor_set(v___x_535_, 2, v___x_534_);
lean_ctor_set(v___x_535_, 3, v___x_534_);
lean_ctor_set_uint8(v___x_535_, sizeof(void*)*4, v___x_524_);
v___x_536_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_536_, 0, v___x_535_);
lean_ctor_set(v___x_536_, 1, v___y_497_);
return v___x_536_;
}
}
}
else
{
uint8_t v___x_537_; lean_object* v___x_538_; lean_object* v___x_539_; lean_object* v___x_540_; 
v___x_537_ = 0;
v___x_538_ = ((lean_object*)(l___private_Lake_Build_ExternLib_0__Lake_computeDynlibOfShared___lam__0___closed__3));
v___x_539_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_539_, 0, v_sharedLib_491_);
lean_ctor_set(v___x_539_, 1, v_val_523_);
lean_ctor_set(v___x_539_, 2, v___x_538_);
lean_ctor_set(v___x_539_, 3, v___x_538_);
lean_ctor_set_uint8(v___x_539_, sizeof(void*)*4, v___x_537_);
v___x_540_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_540_, 0, v___x_539_);
lean_ctor_set(v___x_540_, 1, v___y_497_);
return v___x_540_;
}
}
else
{
lean_object* v_log_541_; uint8_t v_action_542_; uint8_t v_wantsRebuild_543_; uint8_t v_canceled_544_; lean_object* v_trace_545_; lean_object* v_buildTime_546_; lean_object* v___x_548_; uint8_t v_isShared_549_; uint8_t v_isSharedCheck_562_; 
lean_dec(v___x_522_);
v_log_541_ = lean_ctor_get(v___y_497_, 0);
v_action_542_ = lean_ctor_get_uint8(v___y_497_, sizeof(void*)*3);
v_wantsRebuild_543_ = lean_ctor_get_uint8(v___y_497_, sizeof(void*)*3 + 1);
v_canceled_544_ = lean_ctor_get_uint8(v___y_497_, sizeof(void*)*3 + 2);
v_trace_545_ = lean_ctor_get(v___y_497_, 1);
v_buildTime_546_ = lean_ctor_get(v___y_497_, 2);
v_isSharedCheck_562_ = !lean_is_exclusive(v___y_497_);
if (v_isSharedCheck_562_ == 0)
{
v___x_548_ = v___y_497_;
v_isShared_549_ = v_isSharedCheck_562_;
goto v_resetjp_547_;
}
else
{
lean_inc(v_buildTime_546_);
lean_inc(v_trace_545_);
lean_inc(v_log_541_);
lean_dec(v___y_497_);
v___x_548_ = lean_box(0);
v_isShared_549_ = v_isSharedCheck_562_;
goto v_resetjp_547_;
}
v_resetjp_547_:
{
lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; uint8_t v___x_554_; lean_object* v___x_555_; lean_object* v___x_556_; lean_object* v___x_557_; lean_object* v___x_559_; 
v___x_550_ = ((lean_object*)(l___private_Lake_Build_ExternLib_0__Lake_computeDynlibOfShared___lam__0___closed__0));
v___x_551_ = lean_string_append(v___x_550_, v_sharedLib_491_);
lean_dec_ref(v_sharedLib_491_);
v___x_552_ = ((lean_object*)(l___private_Lake_Build_ExternLib_0__Lake_computeDynlibOfShared___lam__0___closed__4));
v___x_553_ = lean_string_append(v___x_551_, v___x_552_);
v___x_554_ = 3;
v___x_555_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_555_, 0, v___x_553_);
lean_ctor_set_uint8(v___x_555_, sizeof(void*)*1, v___x_554_);
v___x_556_ = lean_array_get_size(v_log_541_);
v___x_557_ = lean_array_push(v_log_541_, v___x_555_);
if (v_isShared_549_ == 0)
{
lean_ctor_set(v___x_548_, 0, v___x_557_);
v___x_559_ = v___x_548_;
goto v_reusejp_558_;
}
else
{
lean_object* v_reuseFailAlloc_561_; 
v_reuseFailAlloc_561_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_561_, 0, v___x_557_);
lean_ctor_set(v_reuseFailAlloc_561_, 1, v_trace_545_);
lean_ctor_set(v_reuseFailAlloc_561_, 2, v_buildTime_546_);
lean_ctor_set_uint8(v_reuseFailAlloc_561_, sizeof(void*)*3, v_action_542_);
lean_ctor_set_uint8(v_reuseFailAlloc_561_, sizeof(void*)*3 + 1, v_wantsRebuild_543_);
lean_ctor_set_uint8(v_reuseFailAlloc_561_, sizeof(void*)*3 + 2, v_canceled_544_);
v___x_559_ = v_reuseFailAlloc_561_;
goto v_reusejp_558_;
}
v_reusejp_558_:
{
lean_object* v___x_560_; 
v___x_560_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_560_, 0, v___x_556_);
lean_ctor_set(v___x_560_, 1, v___x_559_);
return v___x_560_;
}
}
}
v___jp_499_:
{
lean_object* v_log_500_; uint8_t v_action_501_; uint8_t v_wantsRebuild_502_; uint8_t v_canceled_503_; lean_object* v_trace_504_; lean_object* v_buildTime_505_; lean_object* v___x_507_; uint8_t v_isShared_508_; uint8_t v_isSharedCheck_521_; 
v_log_500_ = lean_ctor_get(v___y_497_, 0);
v_action_501_ = lean_ctor_get_uint8(v___y_497_, sizeof(void*)*3);
v_wantsRebuild_502_ = lean_ctor_get_uint8(v___y_497_, sizeof(void*)*3 + 1);
v_canceled_503_ = lean_ctor_get_uint8(v___y_497_, sizeof(void*)*3 + 2);
v_trace_504_ = lean_ctor_get(v___y_497_, 1);
v_buildTime_505_ = lean_ctor_get(v___y_497_, 2);
v_isSharedCheck_521_ = !lean_is_exclusive(v___y_497_);
if (v_isSharedCheck_521_ == 0)
{
v___x_507_ = v___y_497_;
v_isShared_508_ = v_isSharedCheck_521_;
goto v_resetjp_506_;
}
else
{
lean_inc(v_buildTime_505_);
lean_inc(v_trace_504_);
lean_inc(v_log_500_);
lean_dec(v___y_497_);
v___x_507_ = lean_box(0);
v_isShared_508_ = v_isSharedCheck_521_;
goto v_resetjp_506_;
}
v_resetjp_506_:
{
lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; uint8_t v___x_513_; lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___x_518_; 
v___x_509_ = ((lean_object*)(l___private_Lake_Build_ExternLib_0__Lake_computeDynlibOfShared___lam__0___closed__0));
v___x_510_ = lean_string_append(v___x_509_, v_sharedLib_491_);
lean_dec_ref(v_sharedLib_491_);
v___x_511_ = ((lean_object*)(l___private_Lake_Build_ExternLib_0__Lake_computeDynlibOfShared___lam__0___closed__1));
v___x_512_ = lean_string_append(v___x_510_, v___x_511_);
v___x_513_ = 3;
v___x_514_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_514_, 0, v___x_512_);
lean_ctor_set_uint8(v___x_514_, sizeof(void*)*1, v___x_513_);
v___x_515_ = lean_array_get_size(v_log_500_);
v___x_516_ = lean_array_push(v_log_500_, v___x_514_);
if (v_isShared_508_ == 0)
{
lean_ctor_set(v___x_507_, 0, v___x_516_);
v___x_518_ = v___x_507_;
goto v_reusejp_517_;
}
else
{
lean_object* v_reuseFailAlloc_520_; 
v_reuseFailAlloc_520_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_520_, 0, v___x_516_);
lean_ctor_set(v_reuseFailAlloc_520_, 1, v_trace_504_);
lean_ctor_set(v_reuseFailAlloc_520_, 2, v_buildTime_505_);
lean_ctor_set_uint8(v_reuseFailAlloc_520_, sizeof(void*)*3, v_action_501_);
lean_ctor_set_uint8(v_reuseFailAlloc_520_, sizeof(void*)*3 + 1, v_wantsRebuild_502_);
lean_ctor_set_uint8(v_reuseFailAlloc_520_, sizeof(void*)*3 + 2, v_canceled_503_);
v___x_518_ = v_reuseFailAlloc_520_;
goto v_reusejp_517_;
}
v_reusejp_517_:
{
lean_object* v___x_519_; 
v___x_519_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_519_, 0, v___x_515_);
lean_ctor_set(v___x_519_, 1, v___x_518_);
return v___x_519_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_ExternLib_0__Lake_computeDynlibOfShared___lam__0___boxed(lean_object* v_sharedLib_563_, lean_object* v___y_564_, lean_object* v___y_565_, lean_object* v___y_566_, lean_object* v___y_567_, lean_object* v___y_568_, lean_object* v___y_569_, lean_object* v___y_570_){
_start:
{
lean_object* v_res_571_; 
v_res_571_ = l___private_Lake_Build_ExternLib_0__Lake_computeDynlibOfShared___lam__0(v_sharedLib_563_, v___y_564_, v___y_565_, v___y_566_, v___y_567_, v___y_568_, v___y_569_);
lean_dec_ref(v___y_568_);
lean_dec_ref(v___y_567_);
lean_dec(v___y_566_);
lean_dec(v___y_565_);
lean_dec_ref(v___y_564_);
return v_res_571_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_ExternLib_0__Lake_computeDynlibOfShared(lean_object* v_sharedLibTarget_573_, lean_object* v_a_574_, lean_object* v_a_575_, lean_object* v_a_576_, lean_object* v_a_577_, lean_object* v_a_578_, lean_object* v_a_579_){
_start:
{
lean_object* v___f_581_; lean_object* v___x_582_; lean_object* v___x_583_; uint8_t v___x_584_; lean_object* v___x_585_; 
v___f_581_ = ((lean_object*)(l___private_Lake_Build_ExternLib_0__Lake_computeDynlibOfShared___closed__0));
v___x_582_ = l_Lake_instDataKindDynlib;
v___x_583_ = lean_unsigned_to_nat(0u);
v___x_584_ = 0;
v___x_585_ = l_Lake_Job_mapM___redArg(v___x_582_, v_sharedLibTarget_573_, v___f_581_, v___x_583_, v___x_584_, v_a_574_, v_a_575_, v_a_576_, v_a_577_, v_a_578_, v_a_579_);
return v___x_585_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_ExternLib_0__Lake_computeDynlibOfShared___boxed(lean_object* v_sharedLibTarget_586_, lean_object* v_a_587_, lean_object* v_a_588_, lean_object* v_a_589_, lean_object* v_a_590_, lean_object* v_a_591_, lean_object* v_a_592_, lean_object* v_a_593_){
_start:
{
lean_object* v_res_594_; 
v_res_594_ = l___private_Lake_Build_ExternLib_0__Lake_computeDynlibOfShared(v_sharedLibTarget_586_, v_a_587_, v_a_588_, v_a_589_, v_a_590_, v_a_591_, v_a_592_);
lean_dec_ref(v_a_592_);
lean_dec_ref(v_a_591_);
lean_dec_ref(v_a_590_);
lean_dec(v_a_589_);
lean_dec(v_a_588_);
return v_res_594_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recComputeDynlib___lam__0(lean_object* v___x_595_, lean_object* v___y_596_, lean_object* v___y_597_, lean_object* v___y_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_){
_start:
{
lean_object* v___x_603_; 
lean_inc_ref(v___y_596_);
lean_inc_ref(v___y_600_);
lean_inc_ref(v___y_599_);
lean_inc(v___y_598_);
lean_inc(v___y_597_);
v___x_603_ = lean_apply_7(v___y_596_, v___x_595_, v___y_597_, v___y_598_, v___y_599_, v___y_600_, v___y_601_, lean_box(0));
if (lean_ptr_tag(v___x_603_) == 0)
{
lean_object* v_a_604_; lean_object* v_a_605_; lean_object* v___x_607_; uint8_t v_isShared_608_; uint8_t v_isSharedCheck_614_; 
v_a_604_ = lean_ctor_get(v___x_603_, 0);
v_a_605_ = lean_ctor_get(v___x_603_, 1);
v_isSharedCheck_614_ = !lean_is_exclusive(v___x_603_);
if (v_isSharedCheck_614_ == 0)
{
v___x_607_ = v___x_603_;
v_isShared_608_ = v_isSharedCheck_614_;
goto v_resetjp_606_;
}
else
{
lean_inc(v_a_605_);
lean_inc(v_a_604_);
lean_dec(v___x_603_);
v___x_607_ = lean_box(0);
v_isShared_608_ = v_isSharedCheck_614_;
goto v_resetjp_606_;
}
v_resetjp_606_:
{
lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___x_612_; 
v___x_609_ = lean_obj_once(&l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildShared___lam__0___closed__2, &l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildShared___lam__0___closed__2_once, _init_l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildShared___lam__0___closed__2);
v___x_610_ = l___private_Lake_Build_ExternLib_0__Lake_computeDynlibOfShared(v_a_604_, v___y_596_, v___y_597_, v___y_598_, v___y_599_, v___y_600_, v___x_609_);
if (v_isShared_608_ == 0)
{
lean_ctor_set(v___x_607_, 0, v___x_610_);
v___x_612_ = v___x_607_;
goto v_reusejp_611_;
}
else
{
lean_object* v_reuseFailAlloc_613_; 
v_reuseFailAlloc_613_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_613_, 0, v___x_610_);
lean_ctor_set(v_reuseFailAlloc_613_, 1, v_a_605_);
v___x_612_ = v_reuseFailAlloc_613_;
goto v_reusejp_611_;
}
v_reusejp_611_:
{
return v___x_612_;
}
}
}
else
{
lean_object* v_a_615_; lean_object* v_a_616_; lean_object* v___x_618_; uint8_t v_isShared_619_; uint8_t v_isSharedCheck_623_; 
lean_dec_ref(v___y_596_);
v_a_615_ = lean_ctor_get(v___x_603_, 0);
v_a_616_ = lean_ctor_get(v___x_603_, 1);
v_isSharedCheck_623_ = !lean_is_exclusive(v___x_603_);
if (v_isSharedCheck_623_ == 0)
{
v___x_618_ = v___x_603_;
v_isShared_619_ = v_isSharedCheck_623_;
goto v_resetjp_617_;
}
else
{
lean_inc(v_a_616_);
lean_inc(v_a_615_);
lean_dec(v___x_603_);
v___x_618_ = lean_box(0);
v_isShared_619_ = v_isSharedCheck_623_;
goto v_resetjp_617_;
}
v_resetjp_617_:
{
lean_object* v___x_621_; 
if (v_isShared_619_ == 0)
{
v___x_621_ = v___x_618_;
goto v_reusejp_620_;
}
else
{
lean_object* v_reuseFailAlloc_622_; 
v_reuseFailAlloc_622_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_622_, 0, v_a_615_);
lean_ctor_set(v_reuseFailAlloc_622_, 1, v_a_616_);
v___x_621_ = v_reuseFailAlloc_622_;
goto v_reusejp_620_;
}
v_reusejp_620_:
{
return v___x_621_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recComputeDynlib___lam__0___boxed(lean_object* v___x_624_, lean_object* v___y_625_, lean_object* v___y_626_, lean_object* v___y_627_, lean_object* v___y_628_, lean_object* v___y_629_, lean_object* v___y_630_, lean_object* v___y_631_){
_start:
{
lean_object* v_res_632_; 
v_res_632_ = l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recComputeDynlib___lam__0(v___x_624_, v___y_625_, v___y_626_, v___y_627_, v___y_628_, v___y_629_, v___y_630_);
lean_dec_ref(v___y_629_);
lean_dec_ref(v___y_628_);
lean_dec(v___y_627_);
lean_dec(v___y_626_);
return v_res_632_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recComputeDynlib(lean_object* v_lib_634_, lean_object* v_a_635_, lean_object* v_a_636_, lean_object* v_a_637_, lean_object* v_a_638_, lean_object* v_a_639_, lean_object* v_a_640_){
_start:
{
lean_object* v_pkg_642_; lean_object* v_name_643_; lean_object* v_keyName_644_; lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_647_; uint8_t v___x_648_; lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___x_652_; lean_object* v___x_653_; lean_object* v___x_654_; lean_object* v___x_655_; lean_object* v___f_656_; uint8_t v___x_657_; lean_object* v___x_658_; 
v_pkg_642_ = lean_ctor_get(v_lib_634_, 0);
v_name_643_ = lean_ctor_get(v_lib_634_, 1);
v_keyName_644_ = lean_ctor_get(v_pkg_642_, 2);
v___x_645_ = l_Lake_instDataKindDynlib;
v___x_646_ = ((lean_object*)(l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildStatic___closed__0));
lean_inc_n(v_name_643_, 2);
v___x_647_ = l_Lean_Name_str___override(v_name_643_, v___x_646_);
v___x_648_ = 1;
v___x_649_ = l_Lean_Name_toString(v___x_647_, v___x_648_);
v___x_650_ = ((lean_object*)(l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recComputeDynlib___closed__0));
v___x_651_ = lean_string_append(v___x_649_, v___x_650_);
v___x_652_ = l_Lake_ExternLib_sharedFacet;
lean_inc(v_keyName_644_);
v___x_653_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_653_, 0, v_keyName_644_);
lean_ctor_set(v___x_653_, 1, v_name_643_);
v___x_654_ = l_Lake_ExternLib_keyword;
v___x_655_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_655_, 0, v___x_653_);
lean_ctor_set(v___x_655_, 1, v___x_654_);
lean_ctor_set(v___x_655_, 2, v_lib_634_);
lean_ctor_set(v___x_655_, 3, v___x_652_);
v___f_656_ = lean_alloc_closure((void*)(l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recComputeDynlib___lam__0___boxed), 8, 1);
lean_closure_set(v___f_656_, 0, v___x_655_);
v___x_657_ = 0;
v___x_658_ = l_Lake_ensureJob___redArg(v___x_645_, v___f_656_, v_a_635_, v_a_636_, v_a_637_, v_a_638_, v_a_639_, v_a_640_);
if (lean_ptr_tag(v___x_658_) == 0)
{
lean_object* v_a_659_; lean_object* v_a_660_; lean_object* v___x_662_; uint8_t v_isShared_663_; uint8_t v_isSharedCheck_683_; 
v_a_659_ = lean_ctor_get(v___x_658_, 0);
v_a_660_ = lean_ctor_get(v___x_658_, 1);
v_isSharedCheck_683_ = !lean_is_exclusive(v___x_658_);
if (v_isSharedCheck_683_ == 0)
{
v___x_662_ = v___x_658_;
v_isShared_663_ = v_isSharedCheck_683_;
goto v_resetjp_661_;
}
else
{
lean_inc(v_a_660_);
lean_inc(v_a_659_);
lean_dec(v___x_658_);
v___x_662_ = lean_box(0);
v_isShared_663_ = v_isSharedCheck_683_;
goto v_resetjp_661_;
}
v_resetjp_661_:
{
lean_object* v_task_664_; lean_object* v_kind_665_; lean_object* v___x_667_; uint8_t v_isShared_668_; uint8_t v_isSharedCheck_681_; 
v_task_664_ = lean_ctor_get(v_a_659_, 0);
v_kind_665_ = lean_ctor_get(v_a_659_, 1);
v_isSharedCheck_681_ = !lean_is_exclusive(v_a_659_);
if (v_isSharedCheck_681_ == 0)
{
lean_object* v_unused_682_; 
v_unused_682_ = lean_ctor_get(v_a_659_, 2);
lean_dec(v_unused_682_);
v___x_667_ = v_a_659_;
v_isShared_668_ = v_isSharedCheck_681_;
goto v_resetjp_666_;
}
else
{
lean_inc(v_kind_665_);
lean_inc(v_task_664_);
lean_dec(v_a_659_);
v___x_667_ = lean_box(0);
v_isShared_668_ = v_isSharedCheck_681_;
goto v_resetjp_666_;
}
v_resetjp_666_:
{
lean_object* v_registeredJobs_669_; lean_object* v_job_671_; 
v_registeredJobs_669_ = lean_ctor_get(v_a_639_, 4);
if (v_isShared_668_ == 0)
{
lean_ctor_set(v___x_667_, 2, v___x_651_);
v_job_671_ = v___x_667_;
goto v_reusejp_670_;
}
else
{
lean_object* v_reuseFailAlloc_680_; 
v_reuseFailAlloc_680_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_680_, 0, v_task_664_);
lean_ctor_set(v_reuseFailAlloc_680_, 1, v_kind_665_);
lean_ctor_set(v_reuseFailAlloc_680_, 2, v___x_651_);
v_job_671_ = v_reuseFailAlloc_680_;
goto v_reusejp_670_;
}
v_reusejp_670_:
{
lean_object* v___x_672_; lean_object* v___x_673_; lean_object* v___x_674_; lean_object* v___x_675_; lean_object* v___x_676_; lean_object* v___x_678_; 
lean_ctor_set_uint8(v_job_671_, sizeof(void*)*3, v___x_657_);
v___x_672_ = lean_st_ref_take(v_registeredJobs_669_);
lean_inc_ref(v_job_671_);
v___x_673_ = l_Lake_Job_toOpaque___redArg(v_job_671_);
v___x_674_ = lean_array_push(v___x_672_, v___x_673_);
v___x_675_ = lean_st_ref_put(v_registeredJobs_669_, v___x_674_);
v___x_676_ = l_Lake_Job_renew___redArg(v_job_671_);
if (v_isShared_663_ == 0)
{
lean_ctor_set(v___x_662_, 0, v___x_676_);
v___x_678_ = v___x_662_;
goto v_reusejp_677_;
}
else
{
lean_object* v_reuseFailAlloc_679_; 
v_reuseFailAlloc_679_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_679_, 0, v___x_676_);
lean_ctor_set(v_reuseFailAlloc_679_, 1, v_a_660_);
v___x_678_ = v_reuseFailAlloc_679_;
goto v_reusejp_677_;
}
v_reusejp_677_:
{
return v___x_678_;
}
}
}
}
}
else
{
lean_dec_ref(v___x_651_);
return v___x_658_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recComputeDynlib___boxed(lean_object* v_lib_684_, lean_object* v_a_685_, lean_object* v_a_686_, lean_object* v_a_687_, lean_object* v_a_688_, lean_object* v_a_689_, lean_object* v_a_690_, lean_object* v_a_691_){
_start:
{
lean_object* v_res_692_; 
v_res_692_ = l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recComputeDynlib(v_lib_684_, v_a_685_, v_a_686_, v_a_687_, v_a_688_, v_a_689_, v_a_690_);
lean_dec_ref(v_a_689_);
lean_dec_ref(v_a_688_);
lean_dec(v_a_687_);
lean_dec(v_a_686_);
return v_res_692_;
}
}
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_ExternLib_dynlibFacetConfig_spec__0(uint8_t v_fmt_693_, lean_object* v_a_694_){
_start:
{
if (v_fmt_693_ == 0)
{
lean_object* v_path_695_; 
v_path_695_ = lean_ctor_get(v_a_694_, 0);
lean_inc_ref(v_path_695_);
return v_path_695_;
}
else
{
lean_object* v_path_696_; lean_object* v___x_697_; lean_object* v___x_698_; 
v_path_696_ = lean_ctor_get(v_a_694_, 0);
lean_inc_ref(v_path_696_);
v___x_697_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_697_, 0, v_path_696_);
v___x_698_ = l_Lean_Json_compress(v___x_697_);
return v___x_698_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_ExternLib_dynlibFacetConfig_spec__0___boxed(lean_object* v_fmt_699_, lean_object* v_a_700_){
_start:
{
uint8_t v_fmt_boxed_701_; lean_object* v_res_702_; 
v_fmt_boxed_701_ = lean_unbox(v_fmt_699_);
v_res_702_ = l_Lake_formatQuery___at___00Lake_ExternLib_dynlibFacetConfig_spec__0(v_fmt_boxed_701_, v_a_700_);
lean_dec_ref(v_a_700_);
return v_res_702_;
}
}
static lean_object* _init_l_Lake_ExternLib_dynlibFacetConfig___closed__2(void){
_start:
{
lean_object* v___f_705_; uint8_t v___x_706_; lean_object* v___x_707_; lean_object* v___x_708_; lean_object* v___x_709_; lean_object* v___x_710_; 
v___f_705_ = ((lean_object*)(l_Lake_ExternLib_dynlibFacetConfig___closed__0));
v___x_706_ = 1;
v___x_707_ = l_Lake_instDataKindDynlib;
v___x_708_ = ((lean_object*)(l_Lake_ExternLib_dynlibFacetConfig___closed__1));
v___x_709_ = l_Lake_ExternLib_keyword;
v___x_710_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_710_, 0, v___x_709_);
lean_ctor_set(v___x_710_, 1, v___x_708_);
lean_ctor_set(v___x_710_, 2, v___x_707_);
lean_ctor_set(v___x_710_, 3, v___f_705_);
lean_ctor_set_uint8(v___x_710_, sizeof(void*)*4, v___x_706_);
lean_ctor_set_uint8(v___x_710_, sizeof(void*)*4 + 1, v___x_706_);
return v___x_710_;
}
}
static lean_object* _init_l_Lake_ExternLib_dynlibFacetConfig(void){
_start:
{
lean_object* v___x_711_; 
v___x_711_ = lean_obj_once(&l_Lake_ExternLib_dynlibFacetConfig___closed__2, &l_Lake_ExternLib_dynlibFacetConfig___closed__2_once, _init_l_Lake_ExternLib_dynlibFacetConfig___closed__2);
return v___x_711_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildDefault(lean_object* v_lib_712_, lean_object* v_a_713_, lean_object* v_a_714_, lean_object* v_a_715_, lean_object* v_a_716_, lean_object* v_a_717_, lean_object* v_a_718_){
_start:
{
lean_object* v_pkg_720_; lean_object* v_name_721_; lean_object* v_keyName_722_; lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; 
v_pkg_720_ = lean_ctor_get(v_lib_712_, 0);
v_name_721_ = lean_ctor_get(v_lib_712_, 1);
v_keyName_722_ = lean_ctor_get(v_pkg_720_, 2);
v___x_723_ = l_Lake_ExternLib_staticFacet;
lean_inc(v_name_721_);
lean_inc(v_keyName_722_);
v___x_724_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_724_, 0, v_keyName_722_);
lean_ctor_set(v___x_724_, 1, v_name_721_);
v___x_725_ = l_Lake_ExternLib_keyword;
v___x_726_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_726_, 0, v___x_724_);
lean_ctor_set(v___x_726_, 1, v___x_725_);
lean_ctor_set(v___x_726_, 2, v_lib_712_);
lean_ctor_set(v___x_726_, 3, v___x_723_);
lean_inc_ref(v_a_717_);
lean_inc_ref(v_a_716_);
lean_inc(v_a_715_);
lean_inc(v_a_714_);
v___x_727_ = lean_apply_7(v_a_713_, v___x_726_, v_a_714_, v_a_715_, v_a_716_, v_a_717_, v_a_718_, lean_box(0));
return v___x_727_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildDefault___boxed(lean_object* v_lib_728_, lean_object* v_a_729_, lean_object* v_a_730_, lean_object* v_a_731_, lean_object* v_a_732_, lean_object* v_a_733_, lean_object* v_a_734_, lean_object* v_a_735_){
_start:
{
lean_object* v_res_736_; 
v_res_736_ = l___private_Lake_Build_ExternLib_0__Lake_ExternLib_recBuildDefault(v_lib_728_, v_a_729_, v_a_730_, v_a_731_, v_a_732_, v_a_733_, v_a_734_);
lean_dec_ref(v_a_733_);
lean_dec_ref(v_a_732_);
lean_dec(v_a_731_);
lean_dec(v_a_730_);
return v_res_736_;
}
}
static lean_object* _init_l_Lake_ExternLib_defaultFacetConfig___closed__1(void){
_start:
{
uint8_t v___x_738_; lean_object* v___f_739_; uint8_t v___x_740_; lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_744_; 
v___x_738_ = 0;
v___f_739_ = ((lean_object*)(l_Lake_ExternLib_staticFacetConfig___closed__0));
v___x_740_ = 1;
v___x_741_ = l_Lake_instDataKindFilePath;
v___x_742_ = ((lean_object*)(l_Lake_ExternLib_defaultFacetConfig___closed__0));
v___x_743_ = l_Lake_ExternLib_keyword;
v___x_744_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_744_, 0, v___x_743_);
lean_ctor_set(v___x_744_, 1, v___x_742_);
lean_ctor_set(v___x_744_, 2, v___x_741_);
lean_ctor_set(v___x_744_, 3, v___f_739_);
lean_ctor_set_uint8(v___x_744_, sizeof(void*)*4, v___x_740_);
lean_ctor_set_uint8(v___x_744_, sizeof(void*)*4 + 1, v___x_738_);
return v___x_744_;
}
}
static lean_object* _init_l_Lake_ExternLib_defaultFacetConfig(void){
_start:
{
lean_object* v___x_745_; 
v___x_745_ = lean_obj_once(&l_Lake_ExternLib_defaultFacetConfig___closed__1, &l_Lake_ExternLib_defaultFacetConfig___closed__1_once, _init_l_Lake_ExternLib_defaultFacetConfig___closed__1);
return v___x_745_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_ExternLib_initFacetConfigs_spec__0___redArg(lean_object* v_k_746_, lean_object* v_v_747_, lean_object* v_t_748_){
_start:
{
if (!lean_is_scalar(v_t_748_))
{
lean_object* v_size_749_; lean_object* v_k_750_; lean_object* v_v_751_; lean_object* v_l_752_; lean_object* v_r_753_; lean_object* v___x_755_; uint8_t v_isShared_756_; uint8_t v_isSharedCheck_1015_; 
v_size_749_ = lean_ctor_get(v_t_748_, 0);
v_k_750_ = lean_ctor_get(v_t_748_, 1);
v_v_751_ = lean_ctor_get(v_t_748_, 2);
v_l_752_ = lean_ctor_get(v_t_748_, 3);
v_r_753_ = lean_ctor_get(v_t_748_, 4);
v_isSharedCheck_1015_ = !lean_is_exclusive(v_t_748_);
if (v_isSharedCheck_1015_ == 0)
{
v___x_755_ = v_t_748_;
v_isShared_756_ = v_isSharedCheck_1015_;
goto v_resetjp_754_;
}
else
{
lean_inc(v_r_753_);
lean_inc(v_l_752_);
lean_inc(v_v_751_);
lean_inc(v_k_750_);
lean_inc(v_size_749_);
lean_dec(v_t_748_);
v___x_755_ = lean_box(0);
v_isShared_756_ = v_isSharedCheck_1015_;
goto v_resetjp_754_;
}
v_resetjp_754_:
{
uint8_t v___x_757_; 
v___x_757_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_746_, v_k_750_);
switch(v___x_757_)
{
case 0:
{
lean_object* v_impl_758_; lean_object* v___x_759_; 
lean_dec(v_size_749_);
v_impl_758_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_ExternLib_initFacetConfigs_spec__0___redArg(v_k_746_, v_v_747_, v_l_752_);
v___x_759_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_753_))
{
lean_object* v_size_760_; lean_object* v_size_761_; lean_object* v_k_762_; lean_object* v_v_763_; lean_object* v_l_764_; lean_object* v_r_765_; lean_object* v___x_766_; lean_object* v___x_767_; uint8_t v___x_768_; 
v_size_760_ = lean_ctor_get(v_r_753_, 0);
v_size_761_ = lean_ctor_get(v_impl_758_, 0);
v_k_762_ = lean_ctor_get(v_impl_758_, 1);
v_v_763_ = lean_ctor_get(v_impl_758_, 2);
v_l_764_ = lean_ctor_get(v_impl_758_, 3);
v_r_765_ = lean_ctor_get(v_impl_758_, 4);
lean_inc(v_r_765_);
v___x_766_ = lean_unsigned_to_nat(3u);
v___x_767_ = lean_nat_mul(v___x_766_, v_size_760_);
v___x_768_ = lean_nat_dec_lt(v___x_767_, v_size_761_);
lean_dec(v___x_767_);
if (v___x_768_ == 0)
{
lean_object* v___x_769_; lean_object* v___x_770_; lean_object* v___x_772_; 
lean_dec(v_r_765_);
v___x_769_ = lean_nat_add(v___x_759_, v_size_761_);
v___x_770_ = lean_nat_add(v___x_769_, v_size_760_);
lean_dec(v___x_769_);
if (v_isShared_756_ == 0)
{
lean_ctor_set(v___x_755_, 3, v_impl_758_);
lean_ctor_set(v___x_755_, 0, v___x_770_);
v___x_772_ = v___x_755_;
goto v_reusejp_771_;
}
else
{
lean_object* v_reuseFailAlloc_773_; 
v_reuseFailAlloc_773_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_773_, 0, v___x_770_);
lean_ctor_set(v_reuseFailAlloc_773_, 1, v_k_750_);
lean_ctor_set(v_reuseFailAlloc_773_, 2, v_v_751_);
lean_ctor_set(v_reuseFailAlloc_773_, 3, v_impl_758_);
lean_ctor_set(v_reuseFailAlloc_773_, 4, v_r_753_);
v___x_772_ = v_reuseFailAlloc_773_;
goto v_reusejp_771_;
}
v_reusejp_771_:
{
return v___x_772_;
}
}
else
{
lean_object* v___x_775_; uint8_t v_isShared_776_; uint8_t v_isSharedCheck_830_; 
lean_inc(v_l_764_);
lean_inc(v_v_763_);
lean_inc(v_k_762_);
lean_inc(v_size_761_);
v_isSharedCheck_830_ = !lean_is_exclusive(v_impl_758_);
if (v_isSharedCheck_830_ == 0)
{
lean_object* v_unused_831_; lean_object* v_unused_832_; lean_object* v_unused_833_; lean_object* v_unused_834_; lean_object* v_unused_835_; 
v_unused_831_ = lean_ctor_get(v_impl_758_, 4);
lean_dec(v_unused_831_);
v_unused_832_ = lean_ctor_get(v_impl_758_, 3);
lean_dec(v_unused_832_);
v_unused_833_ = lean_ctor_get(v_impl_758_, 2);
lean_dec(v_unused_833_);
v_unused_834_ = lean_ctor_get(v_impl_758_, 1);
lean_dec(v_unused_834_);
v_unused_835_ = lean_ctor_get(v_impl_758_, 0);
lean_dec(v_unused_835_);
v___x_775_ = v_impl_758_;
v_isShared_776_ = v_isSharedCheck_830_;
goto v_resetjp_774_;
}
else
{
lean_dec(v_impl_758_);
v___x_775_ = lean_box(0);
v_isShared_776_ = v_isSharedCheck_830_;
goto v_resetjp_774_;
}
v_resetjp_774_:
{
lean_object* v_size_777_; lean_object* v_size_778_; lean_object* v_k_779_; lean_object* v_v_780_; lean_object* v_l_781_; lean_object* v_r_782_; lean_object* v___x_783_; lean_object* v___x_784_; uint8_t v___x_785_; 
v_size_777_ = lean_ctor_get(v_l_764_, 0);
v_size_778_ = lean_ctor_get(v_r_765_, 0);
v_k_779_ = lean_ctor_get(v_r_765_, 1);
v_v_780_ = lean_ctor_get(v_r_765_, 2);
v_l_781_ = lean_ctor_get(v_r_765_, 3);
v_r_782_ = lean_ctor_get(v_r_765_, 4);
v___x_783_ = lean_unsigned_to_nat(2u);
v___x_784_ = lean_nat_mul(v___x_783_, v_size_777_);
v___x_785_ = lean_nat_dec_lt(v_size_778_, v___x_784_);
lean_dec(v___x_784_);
if (v___x_785_ == 0)
{
lean_object* v___x_787_; uint8_t v_isShared_788_; uint8_t v_isSharedCheck_814_; 
lean_inc(v_r_782_);
lean_inc(v_l_781_);
lean_inc(v_v_780_);
lean_inc(v_k_779_);
v_isSharedCheck_814_ = !lean_is_exclusive(v_r_765_);
if (v_isSharedCheck_814_ == 0)
{
lean_object* v_unused_815_; lean_object* v_unused_816_; lean_object* v_unused_817_; lean_object* v_unused_818_; lean_object* v_unused_819_; 
v_unused_815_ = lean_ctor_get(v_r_765_, 4);
lean_dec(v_unused_815_);
v_unused_816_ = lean_ctor_get(v_r_765_, 3);
lean_dec(v_unused_816_);
v_unused_817_ = lean_ctor_get(v_r_765_, 2);
lean_dec(v_unused_817_);
v_unused_818_ = lean_ctor_get(v_r_765_, 1);
lean_dec(v_unused_818_);
v_unused_819_ = lean_ctor_get(v_r_765_, 0);
lean_dec(v_unused_819_);
v___x_787_ = v_r_765_;
v_isShared_788_ = v_isSharedCheck_814_;
goto v_resetjp_786_;
}
else
{
lean_dec(v_r_765_);
v___x_787_ = lean_box(0);
v_isShared_788_ = v_isSharedCheck_814_;
goto v_resetjp_786_;
}
v_resetjp_786_:
{
lean_object* v___x_789_; lean_object* v___x_790_; lean_object* v___y_792_; lean_object* v___y_793_; lean_object* v___y_794_; lean_object* v___x_802_; lean_object* v___y_804_; 
v___x_789_ = lean_nat_add(v___x_759_, v_size_761_);
lean_dec(v_size_761_);
v___x_790_ = lean_nat_add(v___x_789_, v_size_760_);
lean_dec(v___x_789_);
v___x_802_ = lean_nat_add(v___x_759_, v_size_777_);
if (!lean_is_scalar(v_l_781_))
{
lean_object* v_size_812_; 
v_size_812_ = lean_ctor_get(v_l_781_, 0);
lean_inc(v_size_812_);
v___y_804_ = v_size_812_;
goto v___jp_803_;
}
else
{
lean_object* v___x_813_; 
v___x_813_ = lean_unsigned_to_nat(0u);
v___y_804_ = v___x_813_;
goto v___jp_803_;
}
v___jp_791_:
{
lean_object* v___x_795_; lean_object* v___x_797_; 
v___x_795_ = lean_nat_add(v___y_792_, v___y_794_);
lean_dec(v___y_794_);
lean_dec(v___y_792_);
if (v_isShared_788_ == 0)
{
lean_ctor_set(v___x_787_, 4, v_r_753_);
lean_ctor_set(v___x_787_, 3, v_r_782_);
lean_ctor_set(v___x_787_, 2, v_v_751_);
lean_ctor_set(v___x_787_, 1, v_k_750_);
lean_ctor_set(v___x_787_, 0, v___x_795_);
v___x_797_ = v___x_787_;
goto v_reusejp_796_;
}
else
{
lean_object* v_reuseFailAlloc_801_; 
v_reuseFailAlloc_801_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_801_, 0, v___x_795_);
lean_ctor_set(v_reuseFailAlloc_801_, 1, v_k_750_);
lean_ctor_set(v_reuseFailAlloc_801_, 2, v_v_751_);
lean_ctor_set(v_reuseFailAlloc_801_, 3, v_r_782_);
lean_ctor_set(v_reuseFailAlloc_801_, 4, v_r_753_);
v___x_797_ = v_reuseFailAlloc_801_;
goto v_reusejp_796_;
}
v_reusejp_796_:
{
lean_object* v___x_799_; 
if (v_isShared_776_ == 0)
{
lean_ctor_set(v___x_775_, 4, v___x_797_);
lean_ctor_set(v___x_775_, 3, v___y_793_);
lean_ctor_set(v___x_775_, 2, v_v_780_);
lean_ctor_set(v___x_775_, 1, v_k_779_);
lean_ctor_set(v___x_775_, 0, v___x_790_);
v___x_799_ = v___x_775_;
goto v_reusejp_798_;
}
else
{
lean_object* v_reuseFailAlloc_800_; 
v_reuseFailAlloc_800_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_800_, 0, v___x_790_);
lean_ctor_set(v_reuseFailAlloc_800_, 1, v_k_779_);
lean_ctor_set(v_reuseFailAlloc_800_, 2, v_v_780_);
lean_ctor_set(v_reuseFailAlloc_800_, 3, v___y_793_);
lean_ctor_set(v_reuseFailAlloc_800_, 4, v___x_797_);
v___x_799_ = v_reuseFailAlloc_800_;
goto v_reusejp_798_;
}
v_reusejp_798_:
{
return v___x_799_;
}
}
}
v___jp_803_:
{
lean_object* v___x_805_; lean_object* v___x_807_; 
v___x_805_ = lean_nat_add(v___x_802_, v___y_804_);
lean_dec(v___y_804_);
lean_dec(v___x_802_);
if (v_isShared_756_ == 0)
{
lean_ctor_set(v___x_755_, 4, v_l_781_);
lean_ctor_set(v___x_755_, 3, v_l_764_);
lean_ctor_set(v___x_755_, 2, v_v_763_);
lean_ctor_set(v___x_755_, 1, v_k_762_);
lean_ctor_set(v___x_755_, 0, v___x_805_);
v___x_807_ = v___x_755_;
goto v_reusejp_806_;
}
else
{
lean_object* v_reuseFailAlloc_811_; 
v_reuseFailAlloc_811_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_811_, 0, v___x_805_);
lean_ctor_set(v_reuseFailAlloc_811_, 1, v_k_762_);
lean_ctor_set(v_reuseFailAlloc_811_, 2, v_v_763_);
lean_ctor_set(v_reuseFailAlloc_811_, 3, v_l_764_);
lean_ctor_set(v_reuseFailAlloc_811_, 4, v_l_781_);
v___x_807_ = v_reuseFailAlloc_811_;
goto v_reusejp_806_;
}
v_reusejp_806_:
{
lean_object* v___x_808_; 
v___x_808_ = lean_nat_add(v___x_759_, v_size_760_);
if (!lean_is_scalar(v_r_782_))
{
lean_object* v_size_809_; 
v_size_809_ = lean_ctor_get(v_r_782_, 0);
lean_inc(v_size_809_);
v___y_792_ = v___x_808_;
v___y_793_ = v___x_807_;
v___y_794_ = v_size_809_;
goto v___jp_791_;
}
else
{
lean_object* v___x_810_; 
v___x_810_ = lean_unsigned_to_nat(0u);
v___y_792_ = v___x_808_;
v___y_793_ = v___x_807_;
v___y_794_ = v___x_810_;
goto v___jp_791_;
}
}
}
}
}
else
{
lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v___x_825_; 
v___x_820_ = lean_nat_add(v___x_759_, v_size_761_);
lean_dec(v_size_761_);
v___x_821_ = lean_nat_add(v___x_820_, v_size_760_);
lean_dec(v___x_820_);
v___x_822_ = lean_nat_add(v___x_759_, v_size_760_);
v___x_823_ = lean_nat_add(v___x_822_, v_size_778_);
lean_dec(v___x_822_);
if (v_isShared_776_ == 0)
{
lean_ctor_set(v___x_775_, 4, v_r_753_);
lean_ctor_set(v___x_775_, 3, v_r_765_);
lean_ctor_set(v___x_775_, 2, v_v_751_);
lean_ctor_set(v___x_775_, 1, v_k_750_);
lean_ctor_set(v___x_775_, 0, v___x_823_);
v___x_825_ = v___x_775_;
goto v_reusejp_824_;
}
else
{
lean_object* v_reuseFailAlloc_829_; 
v_reuseFailAlloc_829_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_829_, 0, v___x_823_);
lean_ctor_set(v_reuseFailAlloc_829_, 1, v_k_750_);
lean_ctor_set(v_reuseFailAlloc_829_, 2, v_v_751_);
lean_ctor_set(v_reuseFailAlloc_829_, 3, v_r_765_);
lean_ctor_set(v_reuseFailAlloc_829_, 4, v_r_753_);
v___x_825_ = v_reuseFailAlloc_829_;
goto v_reusejp_824_;
}
v_reusejp_824_:
{
lean_object* v___x_827_; 
if (v_isShared_756_ == 0)
{
lean_ctor_set(v___x_755_, 4, v___x_825_);
lean_ctor_set(v___x_755_, 3, v_l_764_);
lean_ctor_set(v___x_755_, 2, v_v_763_);
lean_ctor_set(v___x_755_, 1, v_k_762_);
lean_ctor_set(v___x_755_, 0, v___x_821_);
v___x_827_ = v___x_755_;
goto v_reusejp_826_;
}
else
{
lean_object* v_reuseFailAlloc_828_; 
v_reuseFailAlloc_828_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_828_, 0, v___x_821_);
lean_ctor_set(v_reuseFailAlloc_828_, 1, v_k_762_);
lean_ctor_set(v_reuseFailAlloc_828_, 2, v_v_763_);
lean_ctor_set(v_reuseFailAlloc_828_, 3, v_l_764_);
lean_ctor_set(v_reuseFailAlloc_828_, 4, v___x_825_);
v___x_827_ = v_reuseFailAlloc_828_;
goto v_reusejp_826_;
}
v_reusejp_826_:
{
return v___x_827_;
}
}
}
}
}
}
else
{
lean_object* v_l_836_; 
v_l_836_ = lean_ctor_get(v_impl_758_, 3);
if (!lean_is_scalar(v_l_836_))
{
lean_object* v_r_837_; lean_object* v_k_838_; lean_object* v_v_839_; lean_object* v___x_841_; uint8_t v_isShared_842_; uint8_t v_isSharedCheck_850_; 
lean_inc_ref(v_l_836_);
v_r_837_ = lean_ctor_get(v_impl_758_, 4);
v_k_838_ = lean_ctor_get(v_impl_758_, 1);
v_v_839_ = lean_ctor_get(v_impl_758_, 2);
v_isSharedCheck_850_ = !lean_is_exclusive(v_impl_758_);
if (v_isSharedCheck_850_ == 0)
{
lean_object* v_unused_851_; lean_object* v_unused_852_; 
v_unused_851_ = lean_ctor_get(v_impl_758_, 3);
lean_dec(v_unused_851_);
v_unused_852_ = lean_ctor_get(v_impl_758_, 0);
lean_dec(v_unused_852_);
v___x_841_ = v_impl_758_;
v_isShared_842_ = v_isSharedCheck_850_;
goto v_resetjp_840_;
}
else
{
lean_inc(v_r_837_);
lean_inc(v_v_839_);
lean_inc(v_k_838_);
lean_dec(v_impl_758_);
v___x_841_ = lean_box(0);
v_isShared_842_ = v_isSharedCheck_850_;
goto v_resetjp_840_;
}
v_resetjp_840_:
{
lean_object* v___x_843_; lean_object* v___x_845_; 
v___x_843_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_837_);
if (v_isShared_842_ == 0)
{
lean_ctor_set(v___x_841_, 3, v_r_837_);
lean_ctor_set(v___x_841_, 2, v_v_751_);
lean_ctor_set(v___x_841_, 1, v_k_750_);
lean_ctor_set(v___x_841_, 0, v___x_759_);
v___x_845_ = v___x_841_;
goto v_reusejp_844_;
}
else
{
lean_object* v_reuseFailAlloc_849_; 
v_reuseFailAlloc_849_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_849_, 0, v___x_759_);
lean_ctor_set(v_reuseFailAlloc_849_, 1, v_k_750_);
lean_ctor_set(v_reuseFailAlloc_849_, 2, v_v_751_);
lean_ctor_set(v_reuseFailAlloc_849_, 3, v_r_837_);
lean_ctor_set(v_reuseFailAlloc_849_, 4, v_r_837_);
v___x_845_ = v_reuseFailAlloc_849_;
goto v_reusejp_844_;
}
v_reusejp_844_:
{
lean_object* v___x_847_; 
if (v_isShared_756_ == 0)
{
lean_ctor_set(v___x_755_, 4, v___x_845_);
lean_ctor_set(v___x_755_, 3, v_l_836_);
lean_ctor_set(v___x_755_, 2, v_v_839_);
lean_ctor_set(v___x_755_, 1, v_k_838_);
lean_ctor_set(v___x_755_, 0, v___x_843_);
v___x_847_ = v___x_755_;
goto v_reusejp_846_;
}
else
{
lean_object* v_reuseFailAlloc_848_; 
v_reuseFailAlloc_848_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_848_, 0, v___x_843_);
lean_ctor_set(v_reuseFailAlloc_848_, 1, v_k_838_);
lean_ctor_set(v_reuseFailAlloc_848_, 2, v_v_839_);
lean_ctor_set(v_reuseFailAlloc_848_, 3, v_l_836_);
lean_ctor_set(v_reuseFailAlloc_848_, 4, v___x_845_);
v___x_847_ = v_reuseFailAlloc_848_;
goto v_reusejp_846_;
}
v_reusejp_846_:
{
return v___x_847_;
}
}
}
}
else
{
lean_object* v_r_853_; 
v_r_853_ = lean_ctor_get(v_impl_758_, 4);
lean_inc(v_r_853_);
if (!lean_is_scalar(v_r_853_))
{
lean_object* v_k_854_; lean_object* v_v_855_; lean_object* v___x_857_; uint8_t v_isShared_858_; uint8_t v_isSharedCheck_878_; 
lean_inc(v_l_836_);
v_k_854_ = lean_ctor_get(v_impl_758_, 1);
v_v_855_ = lean_ctor_get(v_impl_758_, 2);
v_isSharedCheck_878_ = !lean_is_exclusive(v_impl_758_);
if (v_isSharedCheck_878_ == 0)
{
lean_object* v_unused_879_; lean_object* v_unused_880_; lean_object* v_unused_881_; 
v_unused_879_ = lean_ctor_get(v_impl_758_, 4);
lean_dec(v_unused_879_);
v_unused_880_ = lean_ctor_get(v_impl_758_, 3);
lean_dec(v_unused_880_);
v_unused_881_ = lean_ctor_get(v_impl_758_, 0);
lean_dec(v_unused_881_);
v___x_857_ = v_impl_758_;
v_isShared_858_ = v_isSharedCheck_878_;
goto v_resetjp_856_;
}
else
{
lean_inc(v_v_855_);
lean_inc(v_k_854_);
lean_dec(v_impl_758_);
v___x_857_ = lean_box(0);
v_isShared_858_ = v_isSharedCheck_878_;
goto v_resetjp_856_;
}
v_resetjp_856_:
{
lean_object* v_k_859_; lean_object* v_v_860_; lean_object* v___x_862_; uint8_t v_isShared_863_; uint8_t v_isSharedCheck_874_; 
v_k_859_ = lean_ctor_get(v_r_853_, 1);
v_v_860_ = lean_ctor_get(v_r_853_, 2);
v_isSharedCheck_874_ = !lean_is_exclusive(v_r_853_);
if (v_isSharedCheck_874_ == 0)
{
lean_object* v_unused_875_; lean_object* v_unused_876_; lean_object* v_unused_877_; 
v_unused_875_ = lean_ctor_get(v_r_853_, 4);
lean_dec(v_unused_875_);
v_unused_876_ = lean_ctor_get(v_r_853_, 3);
lean_dec(v_unused_876_);
v_unused_877_ = lean_ctor_get(v_r_853_, 0);
lean_dec(v_unused_877_);
v___x_862_ = v_r_853_;
v_isShared_863_ = v_isSharedCheck_874_;
goto v_resetjp_861_;
}
else
{
lean_inc(v_v_860_);
lean_inc(v_k_859_);
lean_dec(v_r_853_);
v___x_862_ = lean_box(0);
v_isShared_863_ = v_isSharedCheck_874_;
goto v_resetjp_861_;
}
v_resetjp_861_:
{
lean_object* v___x_864_; lean_object* v___x_866_; 
v___x_864_ = lean_unsigned_to_nat(3u);
if (v_isShared_863_ == 0)
{
lean_ctor_set(v___x_862_, 4, v_l_836_);
lean_ctor_set(v___x_862_, 3, v_l_836_);
lean_ctor_set(v___x_862_, 2, v_v_855_);
lean_ctor_set(v___x_862_, 1, v_k_854_);
lean_ctor_set(v___x_862_, 0, v___x_759_);
v___x_866_ = v___x_862_;
goto v_reusejp_865_;
}
else
{
lean_object* v_reuseFailAlloc_873_; 
v_reuseFailAlloc_873_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_873_, 0, v___x_759_);
lean_ctor_set(v_reuseFailAlloc_873_, 1, v_k_854_);
lean_ctor_set(v_reuseFailAlloc_873_, 2, v_v_855_);
lean_ctor_set(v_reuseFailAlloc_873_, 3, v_l_836_);
lean_ctor_set(v_reuseFailAlloc_873_, 4, v_l_836_);
v___x_866_ = v_reuseFailAlloc_873_;
goto v_reusejp_865_;
}
v_reusejp_865_:
{
lean_object* v___x_868_; 
if (v_isShared_858_ == 0)
{
lean_ctor_set(v___x_857_, 4, v_l_836_);
lean_ctor_set(v___x_857_, 2, v_v_751_);
lean_ctor_set(v___x_857_, 1, v_k_750_);
lean_ctor_set(v___x_857_, 0, v___x_759_);
v___x_868_ = v___x_857_;
goto v_reusejp_867_;
}
else
{
lean_object* v_reuseFailAlloc_872_; 
v_reuseFailAlloc_872_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_872_, 0, v___x_759_);
lean_ctor_set(v_reuseFailAlloc_872_, 1, v_k_750_);
lean_ctor_set(v_reuseFailAlloc_872_, 2, v_v_751_);
lean_ctor_set(v_reuseFailAlloc_872_, 3, v_l_836_);
lean_ctor_set(v_reuseFailAlloc_872_, 4, v_l_836_);
v___x_868_ = v_reuseFailAlloc_872_;
goto v_reusejp_867_;
}
v_reusejp_867_:
{
lean_object* v___x_870_; 
if (v_isShared_756_ == 0)
{
lean_ctor_set(v___x_755_, 4, v___x_868_);
lean_ctor_set(v___x_755_, 3, v___x_866_);
lean_ctor_set(v___x_755_, 2, v_v_860_);
lean_ctor_set(v___x_755_, 1, v_k_859_);
lean_ctor_set(v___x_755_, 0, v___x_864_);
v___x_870_ = v___x_755_;
goto v_reusejp_869_;
}
else
{
lean_object* v_reuseFailAlloc_871_; 
v_reuseFailAlloc_871_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_871_, 0, v___x_864_);
lean_ctor_set(v_reuseFailAlloc_871_, 1, v_k_859_);
lean_ctor_set(v_reuseFailAlloc_871_, 2, v_v_860_);
lean_ctor_set(v_reuseFailAlloc_871_, 3, v___x_866_);
lean_ctor_set(v_reuseFailAlloc_871_, 4, v___x_868_);
v___x_870_ = v_reuseFailAlloc_871_;
goto v_reusejp_869_;
}
v_reusejp_869_:
{
return v___x_870_;
}
}
}
}
}
}
else
{
lean_object* v___x_882_; lean_object* v___x_884_; 
v___x_882_ = lean_unsigned_to_nat(2u);
if (v_isShared_756_ == 0)
{
lean_ctor_set(v___x_755_, 4, v_r_853_);
lean_ctor_set(v___x_755_, 3, v_impl_758_);
lean_ctor_set(v___x_755_, 0, v___x_882_);
v___x_884_ = v___x_755_;
goto v_reusejp_883_;
}
else
{
lean_object* v_reuseFailAlloc_885_; 
v_reuseFailAlloc_885_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_885_, 0, v___x_882_);
lean_ctor_set(v_reuseFailAlloc_885_, 1, v_k_750_);
lean_ctor_set(v_reuseFailAlloc_885_, 2, v_v_751_);
lean_ctor_set(v_reuseFailAlloc_885_, 3, v_impl_758_);
lean_ctor_set(v_reuseFailAlloc_885_, 4, v_r_853_);
v___x_884_ = v_reuseFailAlloc_885_;
goto v_reusejp_883_;
}
v_reusejp_883_:
{
return v___x_884_;
}
}
}
}
}
case 1:
{
lean_object* v___x_887_; 
lean_dec(v_v_751_);
lean_dec(v_k_750_);
if (v_isShared_756_ == 0)
{
lean_ctor_set(v___x_755_, 2, v_v_747_);
lean_ctor_set(v___x_755_, 1, v_k_746_);
v___x_887_ = v___x_755_;
goto v_reusejp_886_;
}
else
{
lean_object* v_reuseFailAlloc_888_; 
v_reuseFailAlloc_888_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_888_, 0, v_size_749_);
lean_ctor_set(v_reuseFailAlloc_888_, 1, v_k_746_);
lean_ctor_set(v_reuseFailAlloc_888_, 2, v_v_747_);
lean_ctor_set(v_reuseFailAlloc_888_, 3, v_l_752_);
lean_ctor_set(v_reuseFailAlloc_888_, 4, v_r_753_);
v___x_887_ = v_reuseFailAlloc_888_;
goto v_reusejp_886_;
}
v_reusejp_886_:
{
return v___x_887_;
}
}
case 2:
{
lean_object* v_impl_889_; lean_object* v___x_890_; 
lean_dec(v_size_749_);
v_impl_889_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_ExternLib_initFacetConfigs_spec__0___redArg(v_k_746_, v_v_747_, v_r_753_);
v___x_890_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_752_))
{
lean_object* v_size_891_; lean_object* v_size_892_; lean_object* v_k_893_; lean_object* v_v_894_; lean_object* v_l_895_; lean_object* v_r_896_; lean_object* v___x_897_; lean_object* v___x_898_; uint8_t v___x_899_; 
v_size_891_ = lean_ctor_get(v_l_752_, 0);
v_size_892_ = lean_ctor_get(v_impl_889_, 0);
v_k_893_ = lean_ctor_get(v_impl_889_, 1);
v_v_894_ = lean_ctor_get(v_impl_889_, 2);
v_l_895_ = lean_ctor_get(v_impl_889_, 3);
lean_inc(v_l_895_);
v_r_896_ = lean_ctor_get(v_impl_889_, 4);
v___x_897_ = lean_unsigned_to_nat(3u);
v___x_898_ = lean_nat_mul(v___x_897_, v_size_891_);
v___x_899_ = lean_nat_dec_lt(v___x_898_, v_size_892_);
lean_dec(v___x_898_);
if (v___x_899_ == 0)
{
lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v___x_903_; 
lean_dec(v_l_895_);
v___x_900_ = lean_nat_add(v___x_890_, v_size_891_);
v___x_901_ = lean_nat_add(v___x_900_, v_size_892_);
lean_dec(v___x_900_);
if (v_isShared_756_ == 0)
{
lean_ctor_set(v___x_755_, 4, v_impl_889_);
lean_ctor_set(v___x_755_, 0, v___x_901_);
v___x_903_ = v___x_755_;
goto v_reusejp_902_;
}
else
{
lean_object* v_reuseFailAlloc_904_; 
v_reuseFailAlloc_904_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_904_, 0, v___x_901_);
lean_ctor_set(v_reuseFailAlloc_904_, 1, v_k_750_);
lean_ctor_set(v_reuseFailAlloc_904_, 2, v_v_751_);
lean_ctor_set(v_reuseFailAlloc_904_, 3, v_l_752_);
lean_ctor_set(v_reuseFailAlloc_904_, 4, v_impl_889_);
v___x_903_ = v_reuseFailAlloc_904_;
goto v_reusejp_902_;
}
v_reusejp_902_:
{
return v___x_903_;
}
}
else
{
lean_object* v___x_906_; uint8_t v_isShared_907_; uint8_t v_isSharedCheck_959_; 
lean_inc(v_r_896_);
lean_inc(v_v_894_);
lean_inc(v_k_893_);
lean_inc(v_size_892_);
v_isSharedCheck_959_ = !lean_is_exclusive(v_impl_889_);
if (v_isSharedCheck_959_ == 0)
{
lean_object* v_unused_960_; lean_object* v_unused_961_; lean_object* v_unused_962_; lean_object* v_unused_963_; lean_object* v_unused_964_; 
v_unused_960_ = lean_ctor_get(v_impl_889_, 4);
lean_dec(v_unused_960_);
v_unused_961_ = lean_ctor_get(v_impl_889_, 3);
lean_dec(v_unused_961_);
v_unused_962_ = lean_ctor_get(v_impl_889_, 2);
lean_dec(v_unused_962_);
v_unused_963_ = lean_ctor_get(v_impl_889_, 1);
lean_dec(v_unused_963_);
v_unused_964_ = lean_ctor_get(v_impl_889_, 0);
lean_dec(v_unused_964_);
v___x_906_ = v_impl_889_;
v_isShared_907_ = v_isSharedCheck_959_;
goto v_resetjp_905_;
}
else
{
lean_dec(v_impl_889_);
v___x_906_ = lean_box(0);
v_isShared_907_ = v_isSharedCheck_959_;
goto v_resetjp_905_;
}
v_resetjp_905_:
{
lean_object* v_size_908_; lean_object* v_k_909_; lean_object* v_v_910_; lean_object* v_l_911_; lean_object* v_r_912_; lean_object* v_size_913_; lean_object* v___x_914_; lean_object* v___x_915_; uint8_t v___x_916_; 
v_size_908_ = lean_ctor_get(v_l_895_, 0);
v_k_909_ = lean_ctor_get(v_l_895_, 1);
v_v_910_ = lean_ctor_get(v_l_895_, 2);
v_l_911_ = lean_ctor_get(v_l_895_, 3);
v_r_912_ = lean_ctor_get(v_l_895_, 4);
v_size_913_ = lean_ctor_get(v_r_896_, 0);
v___x_914_ = lean_unsigned_to_nat(2u);
v___x_915_ = lean_nat_mul(v___x_914_, v_size_913_);
v___x_916_ = lean_nat_dec_lt(v_size_908_, v___x_915_);
lean_dec(v___x_915_);
if (v___x_916_ == 0)
{
lean_object* v___x_918_; uint8_t v_isShared_919_; uint8_t v_isSharedCheck_944_; 
lean_inc(v_r_912_);
lean_inc(v_l_911_);
lean_inc(v_v_910_);
lean_inc(v_k_909_);
v_isSharedCheck_944_ = !lean_is_exclusive(v_l_895_);
if (v_isSharedCheck_944_ == 0)
{
lean_object* v_unused_945_; lean_object* v_unused_946_; lean_object* v_unused_947_; lean_object* v_unused_948_; lean_object* v_unused_949_; 
v_unused_945_ = lean_ctor_get(v_l_895_, 4);
lean_dec(v_unused_945_);
v_unused_946_ = lean_ctor_get(v_l_895_, 3);
lean_dec(v_unused_946_);
v_unused_947_ = lean_ctor_get(v_l_895_, 2);
lean_dec(v_unused_947_);
v_unused_948_ = lean_ctor_get(v_l_895_, 1);
lean_dec(v_unused_948_);
v_unused_949_ = lean_ctor_get(v_l_895_, 0);
lean_dec(v_unused_949_);
v___x_918_ = v_l_895_;
v_isShared_919_ = v_isSharedCheck_944_;
goto v_resetjp_917_;
}
else
{
lean_dec(v_l_895_);
v___x_918_ = lean_box(0);
v_isShared_919_ = v_isSharedCheck_944_;
goto v_resetjp_917_;
}
v_resetjp_917_:
{
lean_object* v___x_920_; lean_object* v___x_921_; lean_object* v___y_923_; lean_object* v___y_924_; lean_object* v___y_925_; lean_object* v___y_934_; 
v___x_920_ = lean_nat_add(v___x_890_, v_size_891_);
v___x_921_ = lean_nat_add(v___x_920_, v_size_892_);
lean_dec(v_size_892_);
if (!lean_is_scalar(v_l_911_))
{
lean_object* v_size_942_; 
v_size_942_ = lean_ctor_get(v_l_911_, 0);
lean_inc(v_size_942_);
v___y_934_ = v_size_942_;
goto v___jp_933_;
}
else
{
lean_object* v___x_943_; 
v___x_943_ = lean_unsigned_to_nat(0u);
v___y_934_ = v___x_943_;
goto v___jp_933_;
}
v___jp_922_:
{
lean_object* v___x_926_; lean_object* v___x_928_; 
v___x_926_ = lean_nat_add(v___y_923_, v___y_925_);
lean_dec(v___y_925_);
lean_dec(v___y_923_);
if (v_isShared_919_ == 0)
{
lean_ctor_set(v___x_918_, 4, v_r_896_);
lean_ctor_set(v___x_918_, 3, v_r_912_);
lean_ctor_set(v___x_918_, 2, v_v_894_);
lean_ctor_set(v___x_918_, 1, v_k_893_);
lean_ctor_set(v___x_918_, 0, v___x_926_);
v___x_928_ = v___x_918_;
goto v_reusejp_927_;
}
else
{
lean_object* v_reuseFailAlloc_932_; 
v_reuseFailAlloc_932_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_932_, 0, v___x_926_);
lean_ctor_set(v_reuseFailAlloc_932_, 1, v_k_893_);
lean_ctor_set(v_reuseFailAlloc_932_, 2, v_v_894_);
lean_ctor_set(v_reuseFailAlloc_932_, 3, v_r_912_);
lean_ctor_set(v_reuseFailAlloc_932_, 4, v_r_896_);
v___x_928_ = v_reuseFailAlloc_932_;
goto v_reusejp_927_;
}
v_reusejp_927_:
{
lean_object* v___x_930_; 
if (v_isShared_907_ == 0)
{
lean_ctor_set(v___x_906_, 4, v___x_928_);
lean_ctor_set(v___x_906_, 3, v___y_924_);
lean_ctor_set(v___x_906_, 2, v_v_910_);
lean_ctor_set(v___x_906_, 1, v_k_909_);
lean_ctor_set(v___x_906_, 0, v___x_921_);
v___x_930_ = v___x_906_;
goto v_reusejp_929_;
}
else
{
lean_object* v_reuseFailAlloc_931_; 
v_reuseFailAlloc_931_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_931_, 0, v___x_921_);
lean_ctor_set(v_reuseFailAlloc_931_, 1, v_k_909_);
lean_ctor_set(v_reuseFailAlloc_931_, 2, v_v_910_);
lean_ctor_set(v_reuseFailAlloc_931_, 3, v___y_924_);
lean_ctor_set(v_reuseFailAlloc_931_, 4, v___x_928_);
v___x_930_ = v_reuseFailAlloc_931_;
goto v_reusejp_929_;
}
v_reusejp_929_:
{
return v___x_930_;
}
}
}
v___jp_933_:
{
lean_object* v___x_935_; lean_object* v___x_937_; 
v___x_935_ = lean_nat_add(v___x_920_, v___y_934_);
lean_dec(v___y_934_);
lean_dec(v___x_920_);
if (v_isShared_756_ == 0)
{
lean_ctor_set(v___x_755_, 4, v_l_911_);
lean_ctor_set(v___x_755_, 0, v___x_935_);
v___x_937_ = v___x_755_;
goto v_reusejp_936_;
}
else
{
lean_object* v_reuseFailAlloc_941_; 
v_reuseFailAlloc_941_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_941_, 0, v___x_935_);
lean_ctor_set(v_reuseFailAlloc_941_, 1, v_k_750_);
lean_ctor_set(v_reuseFailAlloc_941_, 2, v_v_751_);
lean_ctor_set(v_reuseFailAlloc_941_, 3, v_l_752_);
lean_ctor_set(v_reuseFailAlloc_941_, 4, v_l_911_);
v___x_937_ = v_reuseFailAlloc_941_;
goto v_reusejp_936_;
}
v_reusejp_936_:
{
lean_object* v___x_938_; 
v___x_938_ = lean_nat_add(v___x_890_, v_size_913_);
if (!lean_is_scalar(v_r_912_))
{
lean_object* v_size_939_; 
v_size_939_ = lean_ctor_get(v_r_912_, 0);
lean_inc(v_size_939_);
v___y_923_ = v___x_938_;
v___y_924_ = v___x_937_;
v___y_925_ = v_size_939_;
goto v___jp_922_;
}
else
{
lean_object* v___x_940_; 
v___x_940_ = lean_unsigned_to_nat(0u);
v___y_923_ = v___x_938_;
v___y_924_ = v___x_937_;
v___y_925_ = v___x_940_;
goto v___jp_922_;
}
}
}
}
}
else
{
lean_object* v___x_950_; lean_object* v___x_951_; lean_object* v___x_952_; lean_object* v___x_954_; 
v___x_950_ = lean_nat_add(v___x_890_, v_size_891_);
v___x_951_ = lean_nat_add(v___x_950_, v_size_892_);
lean_dec(v_size_892_);
v___x_952_ = lean_nat_add(v___x_950_, v_size_908_);
lean_dec(v___x_950_);
if (v_isShared_907_ == 0)
{
lean_ctor_set(v___x_906_, 4, v_l_895_);
lean_ctor_set(v___x_906_, 3, v_l_752_);
lean_ctor_set(v___x_906_, 2, v_v_751_);
lean_ctor_set(v___x_906_, 1, v_k_750_);
lean_ctor_set(v___x_906_, 0, v___x_952_);
v___x_954_ = v___x_906_;
goto v_reusejp_953_;
}
else
{
lean_object* v_reuseFailAlloc_958_; 
v_reuseFailAlloc_958_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_958_, 0, v___x_952_);
lean_ctor_set(v_reuseFailAlloc_958_, 1, v_k_750_);
lean_ctor_set(v_reuseFailAlloc_958_, 2, v_v_751_);
lean_ctor_set(v_reuseFailAlloc_958_, 3, v_l_752_);
lean_ctor_set(v_reuseFailAlloc_958_, 4, v_l_895_);
v___x_954_ = v_reuseFailAlloc_958_;
goto v_reusejp_953_;
}
v_reusejp_953_:
{
lean_object* v___x_956_; 
if (v_isShared_756_ == 0)
{
lean_ctor_set(v___x_755_, 4, v_r_896_);
lean_ctor_set(v___x_755_, 3, v___x_954_);
lean_ctor_set(v___x_755_, 2, v_v_894_);
lean_ctor_set(v___x_755_, 1, v_k_893_);
lean_ctor_set(v___x_755_, 0, v___x_951_);
v___x_956_ = v___x_755_;
goto v_reusejp_955_;
}
else
{
lean_object* v_reuseFailAlloc_957_; 
v_reuseFailAlloc_957_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_957_, 0, v___x_951_);
lean_ctor_set(v_reuseFailAlloc_957_, 1, v_k_893_);
lean_ctor_set(v_reuseFailAlloc_957_, 2, v_v_894_);
lean_ctor_set(v_reuseFailAlloc_957_, 3, v___x_954_);
lean_ctor_set(v_reuseFailAlloc_957_, 4, v_r_896_);
v___x_956_ = v_reuseFailAlloc_957_;
goto v_reusejp_955_;
}
v_reusejp_955_:
{
return v___x_956_;
}
}
}
}
}
}
else
{
lean_object* v_l_965_; 
v_l_965_ = lean_ctor_get(v_impl_889_, 3);
lean_inc(v_l_965_);
if (!lean_is_scalar(v_l_965_))
{
lean_object* v_r_966_; lean_object* v_k_967_; lean_object* v_v_968_; lean_object* v___x_970_; uint8_t v_isShared_971_; uint8_t v_isSharedCheck_991_; 
v_r_966_ = lean_ctor_get(v_impl_889_, 4);
v_k_967_ = lean_ctor_get(v_impl_889_, 1);
v_v_968_ = lean_ctor_get(v_impl_889_, 2);
v_isSharedCheck_991_ = !lean_is_exclusive(v_impl_889_);
if (v_isSharedCheck_991_ == 0)
{
lean_object* v_unused_992_; lean_object* v_unused_993_; 
v_unused_992_ = lean_ctor_get(v_impl_889_, 3);
lean_dec(v_unused_992_);
v_unused_993_ = lean_ctor_get(v_impl_889_, 0);
lean_dec(v_unused_993_);
v___x_970_ = v_impl_889_;
v_isShared_971_ = v_isSharedCheck_991_;
goto v_resetjp_969_;
}
else
{
lean_inc(v_r_966_);
lean_inc(v_v_968_);
lean_inc(v_k_967_);
lean_dec(v_impl_889_);
v___x_970_ = lean_box(0);
v_isShared_971_ = v_isSharedCheck_991_;
goto v_resetjp_969_;
}
v_resetjp_969_:
{
lean_object* v_k_972_; lean_object* v_v_973_; lean_object* v___x_975_; uint8_t v_isShared_976_; uint8_t v_isSharedCheck_987_; 
v_k_972_ = lean_ctor_get(v_l_965_, 1);
v_v_973_ = lean_ctor_get(v_l_965_, 2);
v_isSharedCheck_987_ = !lean_is_exclusive(v_l_965_);
if (v_isSharedCheck_987_ == 0)
{
lean_object* v_unused_988_; lean_object* v_unused_989_; lean_object* v_unused_990_; 
v_unused_988_ = lean_ctor_get(v_l_965_, 4);
lean_dec(v_unused_988_);
v_unused_989_ = lean_ctor_get(v_l_965_, 3);
lean_dec(v_unused_989_);
v_unused_990_ = lean_ctor_get(v_l_965_, 0);
lean_dec(v_unused_990_);
v___x_975_ = v_l_965_;
v_isShared_976_ = v_isSharedCheck_987_;
goto v_resetjp_974_;
}
else
{
lean_inc(v_v_973_);
lean_inc(v_k_972_);
lean_dec(v_l_965_);
v___x_975_ = lean_box(0);
v_isShared_976_ = v_isSharedCheck_987_;
goto v_resetjp_974_;
}
v_resetjp_974_:
{
lean_object* v___x_977_; lean_object* v___x_979_; 
v___x_977_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_966_, 2);
if (v_isShared_976_ == 0)
{
lean_ctor_set(v___x_975_, 4, v_r_966_);
lean_ctor_set(v___x_975_, 3, v_r_966_);
lean_ctor_set(v___x_975_, 2, v_v_751_);
lean_ctor_set(v___x_975_, 1, v_k_750_);
lean_ctor_set(v___x_975_, 0, v___x_890_);
v___x_979_ = v___x_975_;
goto v_reusejp_978_;
}
else
{
lean_object* v_reuseFailAlloc_986_; 
v_reuseFailAlloc_986_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_986_, 0, v___x_890_);
lean_ctor_set(v_reuseFailAlloc_986_, 1, v_k_750_);
lean_ctor_set(v_reuseFailAlloc_986_, 2, v_v_751_);
lean_ctor_set(v_reuseFailAlloc_986_, 3, v_r_966_);
lean_ctor_set(v_reuseFailAlloc_986_, 4, v_r_966_);
v___x_979_ = v_reuseFailAlloc_986_;
goto v_reusejp_978_;
}
v_reusejp_978_:
{
lean_object* v___x_981_; 
lean_inc(v_r_966_);
if (v_isShared_971_ == 0)
{
lean_ctor_set(v___x_970_, 3, v_r_966_);
lean_ctor_set(v___x_970_, 0, v___x_890_);
v___x_981_ = v___x_970_;
goto v_reusejp_980_;
}
else
{
lean_object* v_reuseFailAlloc_985_; 
v_reuseFailAlloc_985_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_985_, 0, v___x_890_);
lean_ctor_set(v_reuseFailAlloc_985_, 1, v_k_967_);
lean_ctor_set(v_reuseFailAlloc_985_, 2, v_v_968_);
lean_ctor_set(v_reuseFailAlloc_985_, 3, v_r_966_);
lean_ctor_set(v_reuseFailAlloc_985_, 4, v_r_966_);
v___x_981_ = v_reuseFailAlloc_985_;
goto v_reusejp_980_;
}
v_reusejp_980_:
{
lean_object* v___x_983_; 
if (v_isShared_756_ == 0)
{
lean_ctor_set(v___x_755_, 4, v___x_981_);
lean_ctor_set(v___x_755_, 3, v___x_979_);
lean_ctor_set(v___x_755_, 2, v_v_973_);
lean_ctor_set(v___x_755_, 1, v_k_972_);
lean_ctor_set(v___x_755_, 0, v___x_977_);
v___x_983_ = v___x_755_;
goto v_reusejp_982_;
}
else
{
lean_object* v_reuseFailAlloc_984_; 
v_reuseFailAlloc_984_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_984_, 0, v___x_977_);
lean_ctor_set(v_reuseFailAlloc_984_, 1, v_k_972_);
lean_ctor_set(v_reuseFailAlloc_984_, 2, v_v_973_);
lean_ctor_set(v_reuseFailAlloc_984_, 3, v___x_979_);
lean_ctor_set(v_reuseFailAlloc_984_, 4, v___x_981_);
v___x_983_ = v_reuseFailAlloc_984_;
goto v_reusejp_982_;
}
v_reusejp_982_:
{
return v___x_983_;
}
}
}
}
}
}
else
{
lean_object* v_r_994_; 
v_r_994_ = lean_ctor_get(v_impl_889_, 4);
lean_inc(v_r_994_);
if (!lean_is_scalar(v_r_994_))
{
lean_object* v_k_995_; lean_object* v_v_996_; lean_object* v___x_998_; uint8_t v_isShared_999_; uint8_t v_isSharedCheck_1007_; 
v_k_995_ = lean_ctor_get(v_impl_889_, 1);
v_v_996_ = lean_ctor_get(v_impl_889_, 2);
v_isSharedCheck_1007_ = !lean_is_exclusive(v_impl_889_);
if (v_isSharedCheck_1007_ == 0)
{
lean_object* v_unused_1008_; lean_object* v_unused_1009_; lean_object* v_unused_1010_; 
v_unused_1008_ = lean_ctor_get(v_impl_889_, 4);
lean_dec(v_unused_1008_);
v_unused_1009_ = lean_ctor_get(v_impl_889_, 3);
lean_dec(v_unused_1009_);
v_unused_1010_ = lean_ctor_get(v_impl_889_, 0);
lean_dec(v_unused_1010_);
v___x_998_ = v_impl_889_;
v_isShared_999_ = v_isSharedCheck_1007_;
goto v_resetjp_997_;
}
else
{
lean_inc(v_v_996_);
lean_inc(v_k_995_);
lean_dec(v_impl_889_);
v___x_998_ = lean_box(0);
v_isShared_999_ = v_isSharedCheck_1007_;
goto v_resetjp_997_;
}
v_resetjp_997_:
{
lean_object* v___x_1000_; lean_object* v___x_1002_; 
v___x_1000_ = lean_unsigned_to_nat(3u);
if (v_isShared_999_ == 0)
{
lean_ctor_set(v___x_998_, 4, v_l_965_);
lean_ctor_set(v___x_998_, 2, v_v_751_);
lean_ctor_set(v___x_998_, 1, v_k_750_);
lean_ctor_set(v___x_998_, 0, v___x_890_);
v___x_1002_ = v___x_998_;
goto v_reusejp_1001_;
}
else
{
lean_object* v_reuseFailAlloc_1006_; 
v_reuseFailAlloc_1006_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1006_, 0, v___x_890_);
lean_ctor_set(v_reuseFailAlloc_1006_, 1, v_k_750_);
lean_ctor_set(v_reuseFailAlloc_1006_, 2, v_v_751_);
lean_ctor_set(v_reuseFailAlloc_1006_, 3, v_l_965_);
lean_ctor_set(v_reuseFailAlloc_1006_, 4, v_l_965_);
v___x_1002_ = v_reuseFailAlloc_1006_;
goto v_reusejp_1001_;
}
v_reusejp_1001_:
{
lean_object* v___x_1004_; 
if (v_isShared_756_ == 0)
{
lean_ctor_set(v___x_755_, 4, v_r_994_);
lean_ctor_set(v___x_755_, 3, v___x_1002_);
lean_ctor_set(v___x_755_, 2, v_v_996_);
lean_ctor_set(v___x_755_, 1, v_k_995_);
lean_ctor_set(v___x_755_, 0, v___x_1000_);
v___x_1004_ = v___x_755_;
goto v_reusejp_1003_;
}
else
{
lean_object* v_reuseFailAlloc_1005_; 
v_reuseFailAlloc_1005_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1005_, 0, v___x_1000_);
lean_ctor_set(v_reuseFailAlloc_1005_, 1, v_k_995_);
lean_ctor_set(v_reuseFailAlloc_1005_, 2, v_v_996_);
lean_ctor_set(v_reuseFailAlloc_1005_, 3, v___x_1002_);
lean_ctor_set(v_reuseFailAlloc_1005_, 4, v_r_994_);
v___x_1004_ = v_reuseFailAlloc_1005_;
goto v_reusejp_1003_;
}
v_reusejp_1003_:
{
return v___x_1004_;
}
}
}
}
else
{
lean_object* v___x_1011_; lean_object* v___x_1013_; 
v___x_1011_ = lean_unsigned_to_nat(2u);
if (v_isShared_756_ == 0)
{
lean_ctor_set(v___x_755_, 4, v_impl_889_);
lean_ctor_set(v___x_755_, 3, v_r_994_);
lean_ctor_set(v___x_755_, 0, v___x_1011_);
v___x_1013_ = v___x_755_;
goto v_reusejp_1012_;
}
else
{
lean_object* v_reuseFailAlloc_1014_; 
v_reuseFailAlloc_1014_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1014_, 0, v___x_1011_);
lean_ctor_set(v_reuseFailAlloc_1014_, 1, v_k_750_);
lean_ctor_set(v_reuseFailAlloc_1014_, 2, v_v_751_);
lean_ctor_set(v_reuseFailAlloc_1014_, 3, v_r_994_);
lean_ctor_set(v_reuseFailAlloc_1014_, 4, v_impl_889_);
v___x_1013_ = v_reuseFailAlloc_1014_;
goto v_reusejp_1012_;
}
v_reusejp_1012_:
{
return v___x_1013_;
}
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
lean_object* v___x_1016_; lean_object* v___x_1017_; 
v___x_1016_ = lean_unsigned_to_nat(1u);
v___x_1017_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1017_, 0, v___x_1016_);
lean_ctor_set(v___x_1017_, 1, v_k_746_);
lean_ctor_set(v___x_1017_, 2, v_v_747_);
lean_ctor_set(v___x_1017_, 3, v_t_748_);
lean_ctor_set(v___x_1017_, 4, v_t_748_);
return v___x_1017_;
}
}
}
static lean_object* _init_l_Lake_ExternLib_initFacetConfigs___closed__0(void){
_start:
{
lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; 
v___x_1018_ = lean_box(1);
v___x_1019_ = l_Lake_ExternLib_defaultFacetConfig;
v___x_1020_ = l_Lake_ExternLib_defaultFacet;
v___x_1021_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_ExternLib_initFacetConfigs_spec__0___redArg(v___x_1020_, v___x_1019_, v___x_1018_);
return v___x_1021_;
}
}
static lean_object* _init_l_Lake_ExternLib_initFacetConfigs___closed__1(void){
_start:
{
lean_object* v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; 
v___x_1022_ = lean_obj_once(&l_Lake_ExternLib_initFacetConfigs___closed__0, &l_Lake_ExternLib_initFacetConfigs___closed__0_once, _init_l_Lake_ExternLib_initFacetConfigs___closed__0);
v___x_1023_ = l_Lake_ExternLib_staticFacetConfig;
v___x_1024_ = l_Lake_ExternLib_staticFacet;
v___x_1025_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_ExternLib_initFacetConfigs_spec__0___redArg(v___x_1024_, v___x_1023_, v___x_1022_);
return v___x_1025_;
}
}
static lean_object* _init_l_Lake_ExternLib_initFacetConfigs___closed__2(void){
_start:
{
lean_object* v___x_1026_; lean_object* v___x_1027_; lean_object* v___x_1028_; lean_object* v___x_1029_; 
v___x_1026_ = lean_obj_once(&l_Lake_ExternLib_initFacetConfigs___closed__1, &l_Lake_ExternLib_initFacetConfigs___closed__1_once, _init_l_Lake_ExternLib_initFacetConfigs___closed__1);
v___x_1027_ = l_Lake_ExternLib_sharedFacetConfig;
v___x_1028_ = l_Lake_ExternLib_sharedFacet;
v___x_1029_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_ExternLib_initFacetConfigs_spec__0___redArg(v___x_1028_, v___x_1027_, v___x_1026_);
return v___x_1029_;
}
}
static lean_object* _init_l_Lake_ExternLib_initFacetConfigs___closed__3(void){
_start:
{
lean_object* v___x_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; 
v___x_1030_ = lean_obj_once(&l_Lake_ExternLib_initFacetConfigs___closed__2, &l_Lake_ExternLib_initFacetConfigs___closed__2_once, _init_l_Lake_ExternLib_initFacetConfigs___closed__2);
v___x_1031_ = l_Lake_ExternLib_dynlibFacetConfig;
v___x_1032_ = l_Lake_ExternLib_dynlibFacet;
v___x_1033_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_ExternLib_initFacetConfigs_spec__0___redArg(v___x_1032_, v___x_1031_, v___x_1030_);
return v___x_1033_;
}
}
static lean_object* _init_l_Lake_ExternLib_initFacetConfigs(void){
_start:
{
lean_object* v___x_1034_; 
v___x_1034_ = lean_obj_once(&l_Lake_ExternLib_initFacetConfigs___closed__3, &l_Lake_ExternLib_initFacetConfigs___closed__3_once, _init_l_Lake_ExternLib_initFacetConfigs___closed__3);
return v___x_1034_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_ExternLib_initFacetConfigs_spec__0(lean_object* v_00_u03b2_1035_, lean_object* v_k_1036_, lean_object* v_v_1037_, lean_object* v_t_1038_, lean_object* v_hl_1039_){
_start:
{
lean_object* v___x_1040_; 
v___x_1040_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_ExternLib_initFacetConfigs_spec__0___redArg(v_k_1036_, v_v_1037_, v_t_1038_);
return v___x_1040_;
}
}
lean_object* runtime_initialize_Lake_Config_FacetConfig(uint8_t builtin);
lean_object* runtime_initialize_Lake_Build_Job_Monad(uint8_t builtin);
lean_object* runtime_initialize_Lake_Build_Job_Register(uint8_t builtin);
lean_object* runtime_initialize_Lake_Build_Common(uint8_t builtin);
lean_object* runtime_initialize_Lake_Build_Infos(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Build_ExternLib(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Lake_Config_FacetConfig(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_Job_Monad(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_Job_Register(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_Common(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_Infos(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lake_ExternLib_staticFacetConfig = _init_l_Lake_ExternLib_staticFacetConfig();
lean_mark_persistent(l_Lake_ExternLib_staticFacetConfig);
l_Lake_ExternLib_sharedFacetConfig = _init_l_Lake_ExternLib_sharedFacetConfig();
lean_mark_persistent(l_Lake_ExternLib_sharedFacetConfig);
l_Lake_ExternLib_dynlibFacetConfig = _init_l_Lake_ExternLib_dynlibFacetConfig();
lean_mark_persistent(l_Lake_ExternLib_dynlibFacetConfig);
l_Lake_ExternLib_defaultFacetConfig = _init_l_Lake_ExternLib_defaultFacetConfig();
lean_mark_persistent(l_Lake_ExternLib_defaultFacetConfig);
l_Lake_ExternLib_initFacetConfigs = _init_l_Lake_ExternLib_initFacetConfigs();
lean_mark_persistent(l_Lake_ExternLib_initFacetConfigs);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Build_ExternLib(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lake_Config_FacetConfig(uint8_t builtin);
lean_object* initialize_Lake_Build_Job_Monad(uint8_t builtin);
lean_object* initialize_Lake_Build_Job_Register(uint8_t builtin);
lean_object* initialize_Lake_Build_Common(uint8_t builtin);
lean_object* initialize_Lake_Build_Infos(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Build_ExternLib(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lake_Config_FacetConfig(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Build_Job_Monad(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Build_Job_Register(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Build_Common(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Build_Infos(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_ExternLib(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Build_ExternLib(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Build_ExternLib(builtin);
}
#ifdef __cplusplus
}
#endif
