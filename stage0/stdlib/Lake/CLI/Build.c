// Lean compiler output
// Module: Lake.CLI.Build
// Imports: public import Lake.CLI.Error public import Lake.Config.Workspace import Lake.Build.Infos import Lake.Build.Job.Monad public import Lake.Build.Job.Register import Lake.Util.IO import Init.Data.Iterators.Consumers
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
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lake_Package_findTargetDecl_x3f(lean_object*, lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
lean_object* l_Lake_FacetConfigMap_get_x3f(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lake_Package_findTargetModule_x3f(lean_object*, lean_object*);
extern lean_object* l_Lake_Module_keyword;
lean_object* l_Lake_Workspace_findModuleFacetConfig_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Json_compress(lean_object*);
extern lean_object* l_Lake_Module_irArtsFacet;
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_String_Slice_subslice_x21(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lake_BuildInfo_key(lean_object*);
lean_object* l_Lake_BuildKey_toSimpleString(lean_object*);
lean_object* lean_task_map(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lake_Job_toOpaque___redArg(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lake_Job_renew___redArg(lean_object*);
lean_object* l_Lake_Job_collectArray___redArg(lean_object*, lean_object*);
lean_object* l_String_Slice_toString(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lake_resolvePath(lean_object*);
uint8_t l_System_FilePath_isDir(lean_object*);
lean_object* l_Lake_Workspace_findModuleBySrc_x3f(lean_object*, lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_stringToLegalOrSimpleName(lean_object*);
lean_object* l_Lake_Workspace_findTargetModule_x3f(lean_object*, lean_object*);
lean_object* l_Lake_Workspace_findTargetDecl_x3f(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
extern lean_object* l_Lake_Package_keyword;
lean_object* l_Lake_Workspace_findPackageFacetConfig_x3f(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_string_memcmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_Pos_nextn(lean_object*, lean_object*, lean_object*);
lean_object* l_String_toName(lean_object*);
lean_object* l_String_Slice_toName(lean_object*);
lean_object* l_Lake_formatQuery___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_Job_mixArray___redArg(lean_object*, lean_object*);
lean_object* l_Lake_Workspace_findLeanExe_x3f(lean_object*, lean_object*);
extern lean_object* l_Lake_LeanExe_keyword;
LEAN_EXPORT lean_object* l___private_Lake_CLI_Build_0__Lake_mkBuildSpec___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Build_0__Lake_mkBuildSpec(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_mkConfigBuildSpec___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_mkConfigBuildSpec___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_mkConfigBuildSpec(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_mkConfigBuildSpec___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildSpec_fetch(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildSpec_fetch___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildSpec_build(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildSpec_build___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildSpec_query___lam__0(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildSpec_query___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildSpec_query(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildSpec_query___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_buildSpecs_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_buildSpecs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_buildSpecs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "<collection>"};
static const lean_object* l_Lake_buildSpecs___closed__0 = (const lean_object*)&l_Lake_buildSpecs___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_buildSpecs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildSpecs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_querySpecs_spec__0___lam__0(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_querySpecs_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_querySpecs_spec__0(uint8_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_querySpecs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_querySpecs(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_querySpecs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_parsePackageSpec_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_parsePackageSpec_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_parsePackageSpec_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_parsePackageSpec_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_parsePackageSpec_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
LEAN_EXPORT struct lean_results_1 l_Lake_parsePackageSpec(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_parsePackageSpec___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lake_formatQuery___at___00__private_Lake_CLI_Build_0__Lake_resolveModuleTarget_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lake_formatQuery___at___00__private_Lake_CLI_Build_0__Lake_resolveModuleTarget_spec__0___redArg___closed__0 = (const lean_object*)&l_Lake_formatQuery___at___00__private_Lake_CLI_Build_0__Lake_resolveModuleTarget_spec__0___redArg___closed__0_value;
static lean_once_cell_t l_Lake_formatQuery___at___00__private_Lake_CLI_Build_0__Lake_resolveModuleTarget_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_formatQuery___at___00__private_Lake_CLI_Build_0__Lake_resolveModuleTarget_spec__0___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00__private_Lake_CLI_Build_0__Lake_resolveModuleTarget_spec__0___redArg(uint8_t);
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00__private_Lake_CLI_Build_0__Lake_resolveModuleTarget_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00__private_Lake_CLI_Build_0__Lake_resolveModuleTarget_spec__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00__private_Lake_CLI_Build_0__Lake_resolveModuleTarget_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Build_0__Lake_resolveModuleTarget___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Build_0__Lake_resolveModuleTarget___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lake_CLI_Build_0__Lake_resolveModuleTarget___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "module"};
static const lean_object* l___private_Lake_CLI_Build_0__Lake_resolveModuleTarget___closed__0 = (const lean_object*)&l___private_Lake_CLI_Build_0__Lake_resolveModuleTarget___closed__0_value;
static const lean_closure_object l___private_Lake_CLI_Build_0__Lake_resolveModuleTarget___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lake_CLI_Build_0__Lake_resolveModuleTarget___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lake_CLI_Build_0__Lake_resolveModuleTarget___closed__1 = (const lean_object*)&l___private_Lake_CLI_Build_0__Lake_resolveModuleTarget___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Build_0__Lake_resolveModuleTarget(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Build_0__Lake_resolveModuleTarget___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Build_0__Lake_resolveCustomTarget(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Build_0__Lake_resolveCustomTarget___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_CLI_Build_0__Lake_resolveConfigDeclTarget___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "default"};
static const lean_object* l___private_Lake_CLI_Build_0__Lake_resolveConfigDeclTarget___closed__0 = (const lean_object*)&l___private_Lake_CLI_Build_0__Lake_resolveConfigDeclTarget___closed__0_value;
static const lean_ctor_object l___private_Lake_CLI_Build_0__Lake_resolveConfigDeclTarget___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_CLI_Build_0__Lake_resolveConfigDeclTarget___closed__0_value),LEAN_SCALAR_PTR_LITERAL(29, 214, 131, 210, 10, 90, 37, 134)}};
static const lean_object* l___private_Lake_CLI_Build_0__Lake_resolveConfigDeclTarget___closed__1 = (const lean_object*)&l___private_Lake_CLI_Build_0__Lake_resolveConfigDeclTarget___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Build_0__Lake_resolveConfigDeclTarget(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Build_0__Lake_resolveConfigDeclTarget___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Build_0__Lake_resolveTargetInPackage(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Build_0__Lake_resolveTargetInPackage___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_Build_0__Lake_resolveDefaultPackageTarget_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_Build_0__Lake_resolveDefaultPackageTarget_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lake_CLI_Build_0__Lake_resolveDefaultPackageTarget___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lake_CLI_Build_0__Lake_resolveDefaultPackageTarget___closed__0 = (const lean_object*)&l___private_Lake_CLI_Build_0__Lake_resolveDefaultPackageTarget___closed__0_value;
static const lean_ctor_object l___private_Lake_CLI_Build_0__Lake_resolveDefaultPackageTarget___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_CLI_Build_0__Lake_resolveDefaultPackageTarget___closed__0_value)}};
static const lean_object* l___private_Lake_CLI_Build_0__Lake_resolveDefaultPackageTarget___closed__1 = (const lean_object*)&l___private_Lake_CLI_Build_0__Lake_resolveDefaultPackageTarget___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Build_0__Lake_resolveDefaultPackageTarget(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Build_0__Lake_resolveDefaultPackageTarget___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lake_CLI_Build_0__Lake_resolvePackageTarget___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "package"};
static const lean_object* l___private_Lake_CLI_Build_0__Lake_resolvePackageTarget___closed__0 = (const lean_object*)&l___private_Lake_CLI_Build_0__Lake_resolvePackageTarget___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Build_0__Lake_resolvePackageTarget(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Build_0__Lake_resolvePackageTarget___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Build_0__Lake_resolveTargetInWorkspace(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Build_0__Lake_resolveTargetInWorkspace___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec_spec__0___redArg___closed__0 = (const lean_object*)&l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec_spec__0___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec_spec__0___redArg();
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec_spec__0___redArg___boxed(lean_object*);
static lean_once_cell_t l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec_spec__0___closed__0;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec_spec__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec___closed__0 = (const lean_object*)&l___private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "+"};
static const lean_object* l___private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec___closed__1 = (const lean_object*)&l___private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_CLI_Build_0__Lake_resolveTargetBaseSpec___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "@"};
static const lean_object* l___private_Lake_CLI_Build_0__Lake_resolveTargetBaseSpec___closed__0 = (const lean_object*)&l___private_Lake_CLI_Build_0__Lake_resolveTargetBaseSpec___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Build_0__Lake_resolveTargetBaseSpec(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Build_0__Lake_resolveTargetBaseSpec___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_parseExeTargetSpec(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_parseExeTargetSpec___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_parseTargetSpec_spec__0___redArg();
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_parseTargetSpec_spec__0___redArg___boxed(lean_object*);
static lean_once_cell_t l_String_Slice_splitToSubslice___at___00Lake_parseTargetSpec_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_splitToSubslice___at___00Lake_parseTargetSpec_spec__0___closed__0;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_parseTargetSpec_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_parseTargetSpec_spec__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_parseTargetSpec_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_parseTargetSpec_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lake_parseTargetSpec___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_parseTargetSpec___closed__0 = (const lean_object*)&l_Lake_parseTargetSpec___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lake_parseTargetSpec(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_parseTargetSpec___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_parseTargetSpec_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_parseTargetSpec_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lake_parseTargetSpecs_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lake_parseTargetSpecs_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lake_parseTargetSpecs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_parseTargetSpecs___closed__0 = (const lean_object*)&l_Lake_parseTargetSpecs___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lake_parseTargetSpecs(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_parseTargetSpecs___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lake_parseTargetSpecs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lake_parseTargetSpecs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Build_0__Lake_mkBuildSpec___redArg(lean_object* v_info_1_, lean_object* v_inst_2_){
_start:
{
uint8_t v___x_3_; lean_object* v___x_4_; lean_object* v___x_5_; 
v___x_3_ = 1;
v___x_4_ = lean_alloc_closure((void*)(l_Lake_formatQuery___boxed), 4, 2);
lean_closure_set(v___x_4_, 0, lean_box(0));
lean_closure_set(v___x_4_, 1, v_inst_2_);
v___x_5_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_5_, 0, v_info_1_);
lean_ctor_set(v___x_5_, 1, v___x_4_);
lean_ctor_set_uint8(v___x_5_, sizeof(void*)*2, v___x_3_);
return v___x_5_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Build_0__Lake_mkBuildSpec(lean_object* v_00_u03b1_6_, lean_object* v_info_7_, lean_object* v_inst_8_, lean_object* v_h_9_){
_start:
{
uint8_t v___x_10_; lean_object* v___x_11_; lean_object* v___x_12_; 
v___x_10_ = 1;
v___x_11_ = lean_alloc_closure((void*)(l_Lake_formatQuery___boxed), 4, 2);
lean_closure_set(v___x_11_, 0, lean_box(0));
lean_closure_set(v___x_11_, 1, v_inst_8_);
v___x_12_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_12_, 0, v_info_7_);
lean_ctor_set(v___x_12_, 1, v___x_11_);
lean_ctor_set_uint8(v___x_12_, sizeof(void*)*2, v___x_10_);
return v___x_12_;
}
}
LEAN_EXPORT lean_object* l_Lake_mkConfigBuildSpec___redArg(lean_object* v_info_13_, lean_object* v_config_14_){
_start:
{
uint8_t v_buildable_15_; lean_object* v_format_16_; lean_object* v___x_17_; 
v_buildable_15_ = lean_ctor_get_uint8(v_config_14_, sizeof(void*)*4);
v_format_16_ = lean_ctor_get(v_config_14_, 3);
lean_inc_ref(v_format_16_);
v___x_17_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_17_, 0, v_info_13_);
lean_ctor_set(v___x_17_, 1, v_format_16_);
lean_ctor_set_uint8(v___x_17_, sizeof(void*)*2, v_buildable_15_);
return v___x_17_;
}
}
LEAN_EXPORT lean_object* l_Lake_mkConfigBuildSpec___redArg___boxed(lean_object* v_info_18_, lean_object* v_config_19_){
_start:
{
lean_object* v_res_20_; 
v_res_20_ = l_Lake_mkConfigBuildSpec___redArg(v_info_18_, v_config_19_);
lean_dec_ref(v_config_19_);
return v_res_20_;
}
}
LEAN_EXPORT lean_object* l_Lake_mkConfigBuildSpec(lean_object* v_facet_21_, lean_object* v_info_22_, lean_object* v_config_23_, lean_object* v_h_24_){
_start:
{
uint8_t v_buildable_25_; lean_object* v_format_26_; lean_object* v___x_27_; 
v_buildable_25_ = lean_ctor_get_uint8(v_config_23_, sizeof(void*)*4);
v_format_26_ = lean_ctor_get(v_config_23_, 3);
lean_inc_ref(v_format_26_);
v___x_27_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_27_, 0, v_info_22_);
lean_ctor_set(v___x_27_, 1, v_format_26_);
lean_ctor_set_uint8(v___x_27_, sizeof(void*)*2, v_buildable_25_);
return v___x_27_;
}
}
LEAN_EXPORT lean_object* l_Lake_mkConfigBuildSpec___boxed(lean_object* v_facet_28_, lean_object* v_info_29_, lean_object* v_config_30_, lean_object* v_h_31_){
_start:
{
lean_object* v_res_32_; 
v_res_32_ = l_Lake_mkConfigBuildSpec(v_facet_28_, v_info_29_, v_config_30_, v_h_31_);
lean_dec_ref(v_config_30_);
lean_dec(v_facet_28_);
return v_res_32_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuildSpec_fetch(lean_object* v_self_33_, lean_object* v_a_34_, lean_object* v_a_35_, lean_object* v_a_36_, lean_object* v_a_37_, lean_object* v_a_38_, lean_object* v_a_39_){
_start:
{
lean_object* v_info_41_; lean_object* v___x_42_; 
v_info_41_ = lean_ctor_get(v_self_33_, 0);
lean_inc_ref_n(v_info_41_, 2);
lean_dec_ref(v_self_33_);
lean_inc_ref(v_a_38_);
lean_inc_ref(v_a_37_);
lean_inc(v_a_36_);
lean_inc(v_a_35_);
v___x_42_ = lean_apply_7(v_a_34_, v_info_41_, v_a_35_, v_a_36_, v_a_37_, v_a_38_, v_a_39_, lean_box(0));
if (lean_ptr_tag(v___x_42_) == 0)
{
lean_object* v_a_43_; lean_object* v_a_44_; lean_object* v_task_45_; lean_object* v_kind_46_; lean_object* v_caption_47_; lean_object* v___x_49_; uint8_t v_isShared_50_; uint8_t v_isSharedCheck_75_; 
v_a_43_ = lean_ctor_get(v___x_42_, 0);
lean_inc(v_a_43_);
v_a_44_ = lean_ctor_get(v___x_42_, 1);
lean_inc(v_a_44_);
v_task_45_ = lean_ctor_get(v_a_43_, 0);
v_kind_46_ = lean_ctor_get(v_a_43_, 1);
v_caption_47_ = lean_ctor_get(v_a_43_, 2);
v_isSharedCheck_75_ = !lean_is_exclusive(v_a_43_);
if (v_isSharedCheck_75_ == 0)
{
v___x_49_ = v_a_43_;
v_isShared_50_ = v_isSharedCheck_75_;
goto v_resetjp_48_;
}
else
{
lean_inc(v_caption_47_);
lean_inc(v_kind_46_);
lean_inc(v_task_45_);
lean_dec(v_a_43_);
v___x_49_ = lean_box(0);
v_isShared_50_ = v_isSharedCheck_75_;
goto v_resetjp_48_;
}
v_resetjp_48_:
{
lean_object* v___x_51_; lean_object* v___x_52_; uint8_t v___x_53_; 
v___x_51_ = lean_string_utf8_byte_size(v_caption_47_);
lean_dec_ref(v_caption_47_);
v___x_52_ = lean_unsigned_to_nat(0u);
v___x_53_ = lean_nat_dec_eq(v___x_51_, v___x_52_);
if (v___x_53_ == 0)
{
lean_del_object(v___x_49_);
lean_dec(v_kind_46_);
lean_dec_ref(v_task_45_);
lean_dec(v_a_44_);
lean_dec_ref(v_info_41_);
return v___x_42_;
}
else
{
lean_object* v___x_55_; uint8_t v_isShared_56_; uint8_t v_isSharedCheck_72_; 
v_isSharedCheck_72_ = !lean_is_exclusive(v___x_42_);
if (v_isSharedCheck_72_ == 0)
{
lean_object* v_unused_73_; lean_object* v_unused_74_; 
v_unused_73_ = lean_ctor_get(v___x_42_, 1);
lean_dec(v_unused_73_);
v_unused_74_ = lean_ctor_get(v___x_42_, 0);
lean_dec(v_unused_74_);
v___x_55_ = v___x_42_;
v_isShared_56_ = v_isSharedCheck_72_;
goto v_resetjp_54_;
}
else
{
lean_dec(v___x_42_);
v___x_55_ = lean_box(0);
v_isShared_56_ = v_isSharedCheck_72_;
goto v_resetjp_54_;
}
v_resetjp_54_:
{
lean_object* v_registeredJobs_57_; lean_object* v___x_58_; lean_object* v___x_59_; uint8_t v___x_60_; lean_object* v_job_62_; 
v_registeredJobs_57_ = lean_ctor_get(v_a_38_, 4);
v___x_58_ = l_Lake_BuildInfo_key(v_info_41_);
v___x_59_ = l_Lake_BuildKey_toSimpleString(v___x_58_);
v___x_60_ = 0;
if (v_isShared_50_ == 0)
{
lean_ctor_set(v___x_49_, 2, v___x_59_);
v_job_62_ = v___x_49_;
goto v_reusejp_61_;
}
else
{
lean_object* v_reuseFailAlloc_71_; 
v_reuseFailAlloc_71_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_71_, 0, v_task_45_);
lean_ctor_set(v_reuseFailAlloc_71_, 1, v_kind_46_);
lean_ctor_set(v_reuseFailAlloc_71_, 2, v___x_59_);
v_job_62_ = v_reuseFailAlloc_71_;
goto v_reusejp_61_;
}
v_reusejp_61_:
{
lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_69_; 
lean_ctor_set_uint8(v_job_62_, sizeof(void*)*3, v___x_60_);
v___x_63_ = lean_st_ref_take(v_registeredJobs_57_);
lean_inc_ref(v_job_62_);
v___x_64_ = l_Lake_Job_toOpaque___redArg(v_job_62_);
v___x_65_ = lean_array_push(v___x_63_, v___x_64_);
v___x_66_ = lean_st_ref_put(v_registeredJobs_57_, v___x_65_);
v___x_67_ = l_Lake_Job_renew___redArg(v_job_62_);
if (v_isShared_56_ == 0)
{
lean_ctor_set(v___x_55_, 0, v___x_67_);
v___x_69_ = v___x_55_;
goto v_reusejp_68_;
}
else
{
lean_object* v_reuseFailAlloc_70_; 
v_reuseFailAlloc_70_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_70_, 0, v___x_67_);
lean_ctor_set(v_reuseFailAlloc_70_, 1, v_a_44_);
v___x_69_ = v_reuseFailAlloc_70_;
goto v_reusejp_68_;
}
v_reusejp_68_:
{
return v___x_69_;
}
}
}
}
}
}
else
{
lean_dec_ref(v_info_41_);
return v___x_42_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_BuildSpec_fetch___boxed(lean_object* v_self_76_, lean_object* v_a_77_, lean_object* v_a_78_, lean_object* v_a_79_, lean_object* v_a_80_, lean_object* v_a_81_, lean_object* v_a_82_, lean_object* v_a_83_){
_start:
{
lean_object* v_res_84_; 
v_res_84_ = l_Lake_BuildSpec_fetch(v_self_76_, v_a_77_, v_a_78_, v_a_79_, v_a_80_, v_a_81_, v_a_82_);
lean_dec_ref(v_a_81_);
lean_dec_ref(v_a_80_);
lean_dec(v_a_79_);
lean_dec(v_a_78_);
return v_res_84_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuildSpec_build(lean_object* v_self_85_, lean_object* v_a_86_, lean_object* v_a_87_, lean_object* v_a_88_, lean_object* v_a_89_, lean_object* v_a_90_, lean_object* v_a_91_){
_start:
{
lean_object* v_a_94_; lean_object* v_a_95_; lean_object* v_info_98_; lean_object* v___x_99_; 
v_info_98_ = lean_ctor_get(v_self_85_, 0);
lean_inc_ref_n(v_info_98_, 2);
lean_dec_ref(v_self_85_);
lean_inc_ref(v_a_90_);
lean_inc_ref(v_a_89_);
lean_inc(v_a_88_);
lean_inc(v_a_87_);
v___x_99_ = lean_apply_7(v_a_86_, v_info_98_, v_a_87_, v_a_88_, v_a_89_, v_a_90_, v_a_91_, lean_box(0));
if (lean_ptr_tag(v___x_99_) == 0)
{
lean_object* v_a_100_; lean_object* v_a_101_; lean_object* v_task_102_; lean_object* v_kind_103_; lean_object* v_caption_104_; lean_object* v___x_105_; lean_object* v___x_106_; uint8_t v___x_107_; 
v_a_100_ = lean_ctor_get(v___x_99_, 0);
lean_inc(v_a_100_);
v_a_101_ = lean_ctor_get(v___x_99_, 1);
lean_inc(v_a_101_);
lean_dec_ref_known(v___x_99_, 2);
v_task_102_ = lean_ctor_get(v_a_100_, 0);
v_kind_103_ = lean_ctor_get(v_a_100_, 1);
v_caption_104_ = lean_ctor_get(v_a_100_, 2);
v___x_105_ = lean_string_utf8_byte_size(v_caption_104_);
v___x_106_ = lean_unsigned_to_nat(0u);
v___x_107_ = lean_nat_dec_eq(v___x_105_, v___x_106_);
if (v___x_107_ == 0)
{
lean_dec_ref(v_info_98_);
v_a_94_ = v_a_100_;
v_a_95_ = v_a_101_;
goto v___jp_93_;
}
else
{
lean_object* v___x_109_; uint8_t v_isShared_110_; uint8_t v_isSharedCheck_123_; 
lean_inc(v_kind_103_);
lean_inc_ref(v_task_102_);
v_isSharedCheck_123_ = !lean_is_exclusive(v_a_100_);
if (v_isSharedCheck_123_ == 0)
{
lean_object* v_unused_124_; lean_object* v_unused_125_; lean_object* v_unused_126_; 
v_unused_124_ = lean_ctor_get(v_a_100_, 2);
lean_dec(v_unused_124_);
v_unused_125_ = lean_ctor_get(v_a_100_, 1);
lean_dec(v_unused_125_);
v_unused_126_ = lean_ctor_get(v_a_100_, 0);
lean_dec(v_unused_126_);
v___x_109_ = v_a_100_;
v_isShared_110_ = v_isSharedCheck_123_;
goto v_resetjp_108_;
}
else
{
lean_dec(v_a_100_);
v___x_109_ = lean_box(0);
v_isShared_110_ = v_isSharedCheck_123_;
goto v_resetjp_108_;
}
v_resetjp_108_:
{
lean_object* v_registeredJobs_111_; lean_object* v___x_112_; lean_object* v___x_113_; uint8_t v___x_114_; lean_object* v_job_116_; 
v_registeredJobs_111_ = lean_ctor_get(v_a_90_, 4);
v___x_112_ = l_Lake_BuildInfo_key(v_info_98_);
v___x_113_ = l_Lake_BuildKey_toSimpleString(v___x_112_);
v___x_114_ = 0;
if (v_isShared_110_ == 0)
{
lean_ctor_set(v___x_109_, 2, v___x_113_);
v_job_116_ = v___x_109_;
goto v_reusejp_115_;
}
else
{
lean_object* v_reuseFailAlloc_122_; 
v_reuseFailAlloc_122_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_122_, 0, v_task_102_);
lean_ctor_set(v_reuseFailAlloc_122_, 1, v_kind_103_);
lean_ctor_set(v_reuseFailAlloc_122_, 2, v___x_113_);
v_job_116_ = v_reuseFailAlloc_122_;
goto v_reusejp_115_;
}
v_reusejp_115_:
{
lean_object* v___x_117_; lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; 
lean_ctor_set_uint8(v_job_116_, sizeof(void*)*3, v___x_114_);
v___x_117_ = lean_st_ref_take(v_registeredJobs_111_);
lean_inc_ref(v_job_116_);
v___x_118_ = l_Lake_Job_toOpaque___redArg(v_job_116_);
v___x_119_ = lean_array_push(v___x_117_, v___x_118_);
v___x_120_ = lean_st_ref_put(v_registeredJobs_111_, v___x_119_);
v___x_121_ = l_Lake_Job_renew___redArg(v_job_116_);
v_a_94_ = v___x_121_;
v_a_95_ = v_a_101_;
goto v___jp_93_;
}
}
}
}
else
{
lean_dec_ref(v_info_98_);
return v___x_99_;
}
v___jp_93_:
{
lean_object* v___x_96_; lean_object* v___x_97_; 
v___x_96_ = l_Lake_Job_toOpaque___redArg(v_a_94_);
v___x_97_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_97_, 0, v___x_96_);
lean_ctor_set(v___x_97_, 1, v_a_95_);
return v___x_97_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_BuildSpec_build___boxed(lean_object* v_self_127_, lean_object* v_a_128_, lean_object* v_a_129_, lean_object* v_a_130_, lean_object* v_a_131_, lean_object* v_a_132_, lean_object* v_a_133_, lean_object* v_a_134_){
_start:
{
lean_object* v_res_135_; 
v_res_135_ = l_Lake_BuildSpec_build(v_self_127_, v_a_128_, v_a_129_, v_a_130_, v_a_131_, v_a_132_, v_a_133_);
lean_dec_ref(v_a_132_);
lean_dec_ref(v_a_131_);
lean_dec(v_a_130_);
lean_dec(v_a_129_);
return v_res_135_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuildSpec_query___lam__0(lean_object* v_format_136_, uint8_t v_fmt_137_, lean_object* v_x_138_){
_start:
{
if (lean_ptr_tag(v_x_138_) == 0)
{
lean_object* v_a_139_; lean_object* v_a_140_; lean_object* v___x_142_; uint8_t v_isShared_143_; uint8_t v_isSharedCheck_149_; 
v_a_139_ = lean_ctor_get(v_x_138_, 0);
v_a_140_ = lean_ctor_get(v_x_138_, 1);
v_isSharedCheck_149_ = !lean_is_exclusive(v_x_138_);
if (v_isSharedCheck_149_ == 0)
{
v___x_142_ = v_x_138_;
v_isShared_143_ = v_isSharedCheck_149_;
goto v_resetjp_141_;
}
else
{
lean_inc(v_a_140_);
lean_inc(v_a_139_);
lean_dec(v_x_138_);
v___x_142_ = lean_box(0);
v_isShared_143_ = v_isSharedCheck_149_;
goto v_resetjp_141_;
}
v_resetjp_141_:
{
lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_147_; 
v___x_144_ = lean_box(v_fmt_137_);
v___x_145_ = lean_apply_2(v_format_136_, v___x_144_, v_a_139_);
if (v_isShared_143_ == 0)
{
lean_ctor_set(v___x_142_, 0, v___x_145_);
v___x_147_ = v___x_142_;
goto v_reusejp_146_;
}
else
{
lean_object* v_reuseFailAlloc_148_; 
v_reuseFailAlloc_148_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_148_, 0, v___x_145_);
lean_ctor_set(v_reuseFailAlloc_148_, 1, v_a_140_);
v___x_147_ = v_reuseFailAlloc_148_;
goto v_reusejp_146_;
}
v_reusejp_146_:
{
return v___x_147_;
}
}
}
else
{
lean_object* v_a_150_; lean_object* v_a_151_; lean_object* v___x_153_; uint8_t v_isShared_154_; uint8_t v_isSharedCheck_158_; 
lean_dec_ref(v_format_136_);
v_a_150_ = lean_ctor_get(v_x_138_, 0);
v_a_151_ = lean_ctor_get(v_x_138_, 1);
v_isSharedCheck_158_ = !lean_is_exclusive(v_x_138_);
if (v_isSharedCheck_158_ == 0)
{
v___x_153_ = v_x_138_;
v_isShared_154_ = v_isSharedCheck_158_;
goto v_resetjp_152_;
}
else
{
lean_inc(v_a_151_);
lean_inc(v_a_150_);
lean_dec(v_x_138_);
v___x_153_ = lean_box(0);
v_isShared_154_ = v_isSharedCheck_158_;
goto v_resetjp_152_;
}
v_resetjp_152_:
{
lean_object* v___x_156_; 
if (v_isShared_154_ == 0)
{
v___x_156_ = v___x_153_;
goto v_reusejp_155_;
}
else
{
lean_object* v_reuseFailAlloc_157_; 
v_reuseFailAlloc_157_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_157_, 0, v_a_150_);
lean_ctor_set(v_reuseFailAlloc_157_, 1, v_a_151_);
v___x_156_ = v_reuseFailAlloc_157_;
goto v_reusejp_155_;
}
v_reusejp_155_:
{
return v___x_156_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_BuildSpec_query___lam__0___boxed(lean_object* v_format_159_, lean_object* v_fmt_160_, lean_object* v_x_161_){
_start:
{
uint8_t v_fmt_boxed_162_; lean_object* v_res_163_; 
v_fmt_boxed_162_ = lean_unbox(v_fmt_160_);
v_res_163_ = l_Lake_BuildSpec_query___lam__0(v_format_159_, v_fmt_boxed_162_, v_x_161_);
return v_res_163_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuildSpec_query(lean_object* v_self_164_, uint8_t v_fmt_165_, lean_object* v_a_166_, lean_object* v_a_167_, lean_object* v_a_168_, lean_object* v_a_169_, lean_object* v_a_170_, lean_object* v_a_171_){
_start:
{
lean_object* v_info_173_; lean_object* v_format_174_; lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___f_177_; lean_object* v___x_178_; lean_object* v___x_179_; lean_object* v___x_180_; 
v_info_173_ = lean_ctor_get(v_self_164_, 0);
lean_inc_ref_n(v_info_173_, 2);
v_format_174_ = lean_ctor_get(v_self_164_, 1);
lean_inc_ref(v_format_174_);
lean_dec_ref(v_self_164_);
v___x_175_ = lean_box(0);
v___x_176_ = lean_box(v_fmt_165_);
v___f_177_ = lean_alloc_closure((void*)(l_Lake_BuildSpec_query___lam__0___boxed), 3, 2);
lean_closure_set(v___f_177_, 0, v_format_174_);
lean_closure_set(v___f_177_, 1, v___x_176_);
v___x_178_ = l_Lake_BuildInfo_key(v_info_173_);
v___x_179_ = l_Lake_BuildKey_toSimpleString(v___x_178_);
lean_inc_ref(v_a_170_);
lean_inc_ref(v_a_169_);
lean_inc(v_a_168_);
lean_inc(v_a_167_);
v___x_180_ = lean_apply_7(v_a_166_, v_info_173_, v_a_167_, v_a_168_, v_a_169_, v_a_170_, v_a_171_, lean_box(0));
if (lean_ptr_tag(v___x_180_) == 0)
{
lean_object* v_a_181_; lean_object* v_a_182_; lean_object* v___x_184_; uint8_t v_isShared_185_; uint8_t v_isSharedCheck_217_; 
v_a_181_ = lean_ctor_get(v___x_180_, 0);
v_a_182_ = lean_ctor_get(v___x_180_, 1);
v_isSharedCheck_217_ = !lean_is_exclusive(v___x_180_);
if (v_isSharedCheck_217_ == 0)
{
v___x_184_ = v___x_180_;
v_isShared_185_ = v_isSharedCheck_217_;
goto v_resetjp_183_;
}
else
{
lean_inc(v_a_182_);
lean_inc(v_a_181_);
lean_dec(v___x_180_);
v___x_184_ = lean_box(0);
v_isShared_185_ = v_isSharedCheck_217_;
goto v_resetjp_183_;
}
v_resetjp_183_:
{
lean_object* v_task_186_; lean_object* v_caption_187_; uint8_t v_optional_188_; lean_object* v___x_190_; uint8_t v_isShared_191_; uint8_t v_isSharedCheck_215_; 
v_task_186_ = lean_ctor_get(v_a_181_, 0);
v_caption_187_ = lean_ctor_get(v_a_181_, 2);
v_optional_188_ = lean_ctor_get_uint8(v_a_181_, sizeof(void*)*3);
v_isSharedCheck_215_ = !lean_is_exclusive(v_a_181_);
if (v_isSharedCheck_215_ == 0)
{
lean_object* v_unused_216_; 
v_unused_216_ = lean_ctor_get(v_a_181_, 1);
lean_dec(v_unused_216_);
v___x_190_ = v_a_181_;
v_isShared_191_ = v_isSharedCheck_215_;
goto v_resetjp_189_;
}
else
{
lean_inc(v_caption_187_);
lean_inc(v_task_186_);
lean_dec(v_a_181_);
v___x_190_ = lean_box(0);
v_isShared_191_ = v_isSharedCheck_215_;
goto v_resetjp_189_;
}
v_resetjp_189_:
{
lean_object* v___x_192_; uint8_t v___x_193_; lean_object* v___x_194_; lean_object* v___x_195_; uint8_t v___x_196_; 
v___x_192_ = lean_unsigned_to_nat(0u);
v___x_193_ = 0;
v___x_194_ = lean_task_map(v___f_177_, v_task_186_, v___x_192_, v___x_193_);
v___x_195_ = lean_string_utf8_byte_size(v_caption_187_);
v___x_196_ = lean_nat_dec_eq(v___x_195_, v___x_192_);
if (v___x_196_ == 0)
{
lean_object* v___x_198_; 
lean_dec_ref(v___x_179_);
if (v_isShared_191_ == 0)
{
lean_ctor_set(v___x_190_, 1, v___x_175_);
lean_ctor_set(v___x_190_, 0, v___x_194_);
v___x_198_ = v___x_190_;
goto v_reusejp_197_;
}
else
{
lean_object* v_reuseFailAlloc_202_; 
v_reuseFailAlloc_202_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_202_, 0, v___x_194_);
lean_ctor_set(v_reuseFailAlloc_202_, 1, v___x_175_);
lean_ctor_set(v_reuseFailAlloc_202_, 2, v_caption_187_);
lean_ctor_set_uint8(v_reuseFailAlloc_202_, sizeof(void*)*3, v_optional_188_);
v___x_198_ = v_reuseFailAlloc_202_;
goto v_reusejp_197_;
}
v_reusejp_197_:
{
lean_object* v___x_200_; 
if (v_isShared_185_ == 0)
{
lean_ctor_set(v___x_184_, 0, v___x_198_);
v___x_200_ = v___x_184_;
goto v_reusejp_199_;
}
else
{
lean_object* v_reuseFailAlloc_201_; 
v_reuseFailAlloc_201_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_201_, 0, v___x_198_);
lean_ctor_set(v_reuseFailAlloc_201_, 1, v_a_182_);
v___x_200_ = v_reuseFailAlloc_201_;
goto v_reusejp_199_;
}
v_reusejp_199_:
{
return v___x_200_;
}
}
}
else
{
lean_object* v_registeredJobs_203_; lean_object* v_job_205_; 
lean_dec_ref(v_caption_187_);
v_registeredJobs_203_ = lean_ctor_get(v_a_170_, 4);
if (v_isShared_191_ == 0)
{
lean_ctor_set(v___x_190_, 2, v___x_179_);
lean_ctor_set(v___x_190_, 1, v___x_175_);
lean_ctor_set(v___x_190_, 0, v___x_194_);
v_job_205_ = v___x_190_;
goto v_reusejp_204_;
}
else
{
lean_object* v_reuseFailAlloc_214_; 
v_reuseFailAlloc_214_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_214_, 0, v___x_194_);
lean_ctor_set(v_reuseFailAlloc_214_, 1, v___x_175_);
lean_ctor_set(v_reuseFailAlloc_214_, 2, v___x_179_);
v_job_205_ = v_reuseFailAlloc_214_;
goto v_reusejp_204_;
}
v_reusejp_204_:
{
lean_object* v___x_206_; lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___x_212_; 
lean_ctor_set_uint8(v_job_205_, sizeof(void*)*3, v___x_193_);
v___x_206_ = lean_st_ref_take(v_registeredJobs_203_);
lean_inc_ref(v_job_205_);
v___x_207_ = l_Lake_Job_toOpaque___redArg(v_job_205_);
v___x_208_ = lean_array_push(v___x_206_, v___x_207_);
v___x_209_ = lean_st_ref_put(v_registeredJobs_203_, v___x_208_);
v___x_210_ = l_Lake_Job_renew___redArg(v_job_205_);
if (v_isShared_185_ == 0)
{
lean_ctor_set(v___x_184_, 0, v___x_210_);
v___x_212_ = v___x_184_;
goto v_reusejp_211_;
}
else
{
lean_object* v_reuseFailAlloc_213_; 
v_reuseFailAlloc_213_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_213_, 0, v___x_210_);
lean_ctor_set(v_reuseFailAlloc_213_, 1, v_a_182_);
v___x_212_ = v_reuseFailAlloc_213_;
goto v_reusejp_211_;
}
v_reusejp_211_:
{
return v___x_212_;
}
}
}
}
}
}
else
{
lean_object* v_a_218_; lean_object* v_a_219_; lean_object* v___x_221_; uint8_t v_isShared_222_; uint8_t v_isSharedCheck_226_; 
lean_dec_ref(v___x_179_);
lean_dec_ref(v___f_177_);
v_a_218_ = lean_ctor_get(v___x_180_, 0);
v_a_219_ = lean_ctor_get(v___x_180_, 1);
v_isSharedCheck_226_ = !lean_is_exclusive(v___x_180_);
if (v_isSharedCheck_226_ == 0)
{
v___x_221_ = v___x_180_;
v_isShared_222_ = v_isSharedCheck_226_;
goto v_resetjp_220_;
}
else
{
lean_inc(v_a_219_);
lean_inc(v_a_218_);
lean_dec(v___x_180_);
v___x_221_ = lean_box(0);
v_isShared_222_ = v_isSharedCheck_226_;
goto v_resetjp_220_;
}
v_resetjp_220_:
{
lean_object* v___x_224_; 
if (v_isShared_222_ == 0)
{
v___x_224_ = v___x_221_;
goto v_reusejp_223_;
}
else
{
lean_object* v_reuseFailAlloc_225_; 
v_reuseFailAlloc_225_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_225_, 0, v_a_218_);
lean_ctor_set(v_reuseFailAlloc_225_, 1, v_a_219_);
v___x_224_ = v_reuseFailAlloc_225_;
goto v_reusejp_223_;
}
v_reusejp_223_:
{
return v___x_224_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_BuildSpec_query___boxed(lean_object* v_self_227_, lean_object* v_fmt_228_, lean_object* v_a_229_, lean_object* v_a_230_, lean_object* v_a_231_, lean_object* v_a_232_, lean_object* v_a_233_, lean_object* v_a_234_, lean_object* v_a_235_){
_start:
{
uint8_t v_fmt_boxed_236_; lean_object* v_res_237_; 
v_fmt_boxed_236_ = lean_unbox(v_fmt_228_);
v_res_237_ = l_Lake_BuildSpec_query(v_self_227_, v_fmt_boxed_236_, v_a_229_, v_a_230_, v_a_231_, v_a_232_, v_a_233_, v_a_234_);
lean_dec_ref(v_a_233_);
lean_dec_ref(v_a_232_);
lean_dec(v_a_231_);
lean_dec(v_a_230_);
return v_res_237_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_buildSpecs_spec__0(size_t v_sz_238_, size_t v_i_239_, lean_object* v_bs_240_, lean_object* v___y_241_, lean_object* v___y_242_, lean_object* v___y_243_, lean_object* v___y_244_, lean_object* v___y_245_, lean_object* v___y_246_){
_start:
{
uint8_t v___x_248_; 
v___x_248_ = lean_usize_dec_lt(v_i_239_, v_sz_238_);
if (v___x_248_ == 0)
{
lean_object* v___x_249_; 
lean_dec_ref(v___y_241_);
v___x_249_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_249_, 0, v_bs_240_);
lean_ctor_set(v___x_249_, 1, v___y_246_);
return v___x_249_;
}
else
{
lean_object* v_v_250_; lean_object* v_info_251_; lean_object* v___x_252_; lean_object* v_bs_x27_253_; lean_object* v_a_255_; lean_object* v_a_256_; lean_object* v___x_262_; 
v_v_250_ = lean_array_uget_borrowed(v_bs_240_, v_i_239_);
v_info_251_ = lean_ctor_get(v_v_250_, 0);
lean_inc_ref_n(v_info_251_, 2);
v___x_252_ = lean_unsigned_to_nat(0u);
v_bs_x27_253_ = lean_array_uset(v_bs_240_, v_i_239_, v___x_252_);
lean_inc_ref(v___y_241_);
lean_inc_ref(v___y_245_);
lean_inc_ref(v___y_244_);
lean_inc(v___y_243_);
lean_inc(v___y_242_);
v___x_262_ = lean_apply_7(v___y_241_, v_info_251_, v___y_242_, v___y_243_, v___y_244_, v___y_245_, v___y_246_, lean_box(0));
if (lean_ptr_tag(v___x_262_) == 0)
{
lean_object* v_a_263_; lean_object* v_a_264_; lean_object* v_task_265_; lean_object* v_kind_266_; lean_object* v_caption_267_; lean_object* v___x_268_; uint8_t v___x_269_; 
v_a_263_ = lean_ctor_get(v___x_262_, 0);
lean_inc(v_a_263_);
v_a_264_ = lean_ctor_get(v___x_262_, 1);
lean_inc(v_a_264_);
lean_dec_ref_known(v___x_262_, 2);
v_task_265_ = lean_ctor_get(v_a_263_, 0);
v_kind_266_ = lean_ctor_get(v_a_263_, 1);
v_caption_267_ = lean_ctor_get(v_a_263_, 2);
v___x_268_ = lean_string_utf8_byte_size(v_caption_267_);
v___x_269_ = lean_nat_dec_eq(v___x_268_, v___x_252_);
if (v___x_269_ == 0)
{
lean_dec_ref(v_info_251_);
v_a_255_ = v_a_263_;
v_a_256_ = v_a_264_;
goto v___jp_254_;
}
else
{
lean_object* v___x_271_; uint8_t v_isShared_272_; uint8_t v_isSharedCheck_285_; 
lean_inc(v_kind_266_);
lean_inc_ref(v_task_265_);
v_isSharedCheck_285_ = !lean_is_exclusive(v_a_263_);
if (v_isSharedCheck_285_ == 0)
{
lean_object* v_unused_286_; lean_object* v_unused_287_; lean_object* v_unused_288_; 
v_unused_286_ = lean_ctor_get(v_a_263_, 2);
lean_dec(v_unused_286_);
v_unused_287_ = lean_ctor_get(v_a_263_, 1);
lean_dec(v_unused_287_);
v_unused_288_ = lean_ctor_get(v_a_263_, 0);
lean_dec(v_unused_288_);
v___x_271_ = v_a_263_;
v_isShared_272_ = v_isSharedCheck_285_;
goto v_resetjp_270_;
}
else
{
lean_dec(v_a_263_);
v___x_271_ = lean_box(0);
v_isShared_272_ = v_isSharedCheck_285_;
goto v_resetjp_270_;
}
v_resetjp_270_:
{
lean_object* v_registeredJobs_273_; lean_object* v___x_274_; lean_object* v___x_275_; uint8_t v___x_276_; lean_object* v_job_278_; 
v_registeredJobs_273_ = lean_ctor_get(v___y_245_, 4);
v___x_274_ = l_Lake_BuildInfo_key(v_info_251_);
v___x_275_ = l_Lake_BuildKey_toSimpleString(v___x_274_);
v___x_276_ = 0;
if (v_isShared_272_ == 0)
{
lean_ctor_set(v___x_271_, 2, v___x_275_);
v_job_278_ = v___x_271_;
goto v_reusejp_277_;
}
else
{
lean_object* v_reuseFailAlloc_284_; 
v_reuseFailAlloc_284_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_284_, 0, v_task_265_);
lean_ctor_set(v_reuseFailAlloc_284_, 1, v_kind_266_);
lean_ctor_set(v_reuseFailAlloc_284_, 2, v___x_275_);
v_job_278_ = v_reuseFailAlloc_284_;
goto v_reusejp_277_;
}
v_reusejp_277_:
{
lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; 
lean_ctor_set_uint8(v_job_278_, sizeof(void*)*3, v___x_276_);
v___x_279_ = lean_st_ref_take(v_registeredJobs_273_);
lean_inc_ref(v_job_278_);
v___x_280_ = l_Lake_Job_toOpaque___redArg(v_job_278_);
v___x_281_ = lean_array_push(v___x_279_, v___x_280_);
v___x_282_ = lean_st_ref_put(v_registeredJobs_273_, v___x_281_);
v___x_283_ = l_Lake_Job_renew___redArg(v_job_278_);
v_a_255_ = v___x_283_;
v_a_256_ = v_a_264_;
goto v___jp_254_;
}
}
}
}
else
{
lean_object* v_a_289_; lean_object* v_a_290_; lean_object* v___x_292_; uint8_t v_isShared_293_; uint8_t v_isSharedCheck_297_; 
lean_dec_ref(v_bs_x27_253_);
lean_dec_ref(v_info_251_);
lean_dec_ref(v___y_241_);
v_a_289_ = lean_ctor_get(v___x_262_, 0);
v_a_290_ = lean_ctor_get(v___x_262_, 1);
v_isSharedCheck_297_ = !lean_is_exclusive(v___x_262_);
if (v_isSharedCheck_297_ == 0)
{
v___x_292_ = v___x_262_;
v_isShared_293_ = v_isSharedCheck_297_;
goto v_resetjp_291_;
}
else
{
lean_inc(v_a_290_);
lean_inc(v_a_289_);
lean_dec(v___x_262_);
v___x_292_ = lean_box(0);
v_isShared_293_ = v_isSharedCheck_297_;
goto v_resetjp_291_;
}
v_resetjp_291_:
{
lean_object* v___x_295_; 
if (v_isShared_293_ == 0)
{
v___x_295_ = v___x_292_;
goto v_reusejp_294_;
}
else
{
lean_object* v_reuseFailAlloc_296_; 
v_reuseFailAlloc_296_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_296_, 0, v_a_289_);
lean_ctor_set(v_reuseFailAlloc_296_, 1, v_a_290_);
v___x_295_ = v_reuseFailAlloc_296_;
goto v_reusejp_294_;
}
v_reusejp_294_:
{
return v___x_295_;
}
}
}
v___jp_254_:
{
lean_object* v___x_257_; size_t v___x_258_; size_t v___x_259_; lean_object* v___x_260_; 
v___x_257_ = l_Lake_Job_toOpaque___redArg(v_a_255_);
v___x_258_ = ((size_t)1ULL);
v___x_259_ = lean_usize_add(v_i_239_, v___x_258_);
v___x_260_ = lean_array_uset(v_bs_x27_253_, v_i_239_, v___x_257_);
v_i_239_ = v___x_259_;
v_bs_240_ = v___x_260_;
v___y_246_ = v_a_256_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_buildSpecs_spec__0___boxed(lean_object* v_sz_298_, lean_object* v_i_299_, lean_object* v_bs_300_, lean_object* v___y_301_, lean_object* v___y_302_, lean_object* v___y_303_, lean_object* v___y_304_, lean_object* v___y_305_, lean_object* v___y_306_, lean_object* v___y_307_){
_start:
{
size_t v_sz_boxed_308_; size_t v_i_boxed_309_; lean_object* v_res_310_; 
v_sz_boxed_308_ = lean_unbox_usize(v_sz_298_);
lean_dec(v_sz_298_);
v_i_boxed_309_ = lean_unbox_usize(v_i_299_);
lean_dec(v_i_299_);
v_res_310_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_buildSpecs_spec__0(v_sz_boxed_308_, v_i_boxed_309_, v_bs_300_, v___y_301_, v___y_302_, v___y_303_, v___y_304_, v___y_305_, v___y_306_);
lean_dec_ref(v___y_305_);
lean_dec_ref(v___y_304_);
lean_dec(v___y_303_);
lean_dec(v___y_302_);
return v_res_310_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildSpecs(lean_object* v_specs_312_, lean_object* v_a_313_, lean_object* v_a_314_, lean_object* v_a_315_, lean_object* v_a_316_, lean_object* v_a_317_, lean_object* v_a_318_){
_start:
{
size_t v_sz_320_; size_t v___x_321_; lean_object* v___x_322_; 
v_sz_320_ = lean_array_size(v_specs_312_);
v___x_321_ = ((size_t)0ULL);
v___x_322_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_buildSpecs_spec__0(v_sz_320_, v___x_321_, v_specs_312_, v_a_313_, v_a_314_, v_a_315_, v_a_316_, v_a_317_, v_a_318_);
if (lean_ptr_tag(v___x_322_) == 0)
{
lean_object* v_a_323_; lean_object* v_a_324_; lean_object* v___x_326_; uint8_t v_isShared_327_; uint8_t v_isSharedCheck_333_; 
v_a_323_ = lean_ctor_get(v___x_322_, 0);
v_a_324_ = lean_ctor_get(v___x_322_, 1);
v_isSharedCheck_333_ = !lean_is_exclusive(v___x_322_);
if (v_isSharedCheck_333_ == 0)
{
v___x_326_ = v___x_322_;
v_isShared_327_ = v_isSharedCheck_333_;
goto v_resetjp_325_;
}
else
{
lean_inc(v_a_324_);
lean_inc(v_a_323_);
lean_dec(v___x_322_);
v___x_326_ = lean_box(0);
v_isShared_327_ = v_isSharedCheck_333_;
goto v_resetjp_325_;
}
v_resetjp_325_:
{
lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_331_; 
v___x_328_ = ((lean_object*)(l_Lake_buildSpecs___closed__0));
v___x_329_ = l_Lake_Job_mixArray___redArg(v_a_323_, v___x_328_);
lean_dec(v_a_323_);
if (v_isShared_327_ == 0)
{
lean_ctor_set(v___x_326_, 0, v___x_329_);
v___x_331_ = v___x_326_;
goto v_reusejp_330_;
}
else
{
lean_object* v_reuseFailAlloc_332_; 
v_reuseFailAlloc_332_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_332_, 0, v___x_329_);
lean_ctor_set(v_reuseFailAlloc_332_, 1, v_a_324_);
v___x_331_ = v_reuseFailAlloc_332_;
goto v_reusejp_330_;
}
v_reusejp_330_:
{
return v___x_331_;
}
}
}
else
{
lean_object* v_a_334_; lean_object* v_a_335_; lean_object* v___x_337_; uint8_t v_isShared_338_; uint8_t v_isSharedCheck_342_; 
v_a_334_ = lean_ctor_get(v___x_322_, 0);
v_a_335_ = lean_ctor_get(v___x_322_, 1);
v_isSharedCheck_342_ = !lean_is_exclusive(v___x_322_);
if (v_isSharedCheck_342_ == 0)
{
v___x_337_ = v___x_322_;
v_isShared_338_ = v_isSharedCheck_342_;
goto v_resetjp_336_;
}
else
{
lean_inc(v_a_335_);
lean_inc(v_a_334_);
lean_dec(v___x_322_);
v___x_337_ = lean_box(0);
v_isShared_338_ = v_isSharedCheck_342_;
goto v_resetjp_336_;
}
v_resetjp_336_:
{
lean_object* v___x_340_; 
if (v_isShared_338_ == 0)
{
v___x_340_ = v___x_337_;
goto v_reusejp_339_;
}
else
{
lean_object* v_reuseFailAlloc_341_; 
v_reuseFailAlloc_341_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_341_, 0, v_a_334_);
lean_ctor_set(v_reuseFailAlloc_341_, 1, v_a_335_);
v___x_340_ = v_reuseFailAlloc_341_;
goto v_reusejp_339_;
}
v_reusejp_339_:
{
return v___x_340_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_buildSpecs___boxed(lean_object* v_specs_343_, lean_object* v_a_344_, lean_object* v_a_345_, lean_object* v_a_346_, lean_object* v_a_347_, lean_object* v_a_348_, lean_object* v_a_349_, lean_object* v_a_350_){
_start:
{
lean_object* v_res_351_; 
v_res_351_ = l_Lake_buildSpecs(v_specs_343_, v_a_344_, v_a_345_, v_a_346_, v_a_347_, v_a_348_, v_a_349_);
lean_dec_ref(v_a_348_);
lean_dec_ref(v_a_347_);
lean_dec(v_a_346_);
lean_dec(v_a_345_);
return v_res_351_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_querySpecs_spec__0___lam__0(lean_object* v_format_352_, uint8_t v_fmt_353_, lean_object* v_x_354_){
_start:
{
if (lean_ptr_tag(v_x_354_) == 0)
{
lean_object* v_a_355_; lean_object* v_a_356_; lean_object* v___x_358_; uint8_t v_isShared_359_; uint8_t v_isSharedCheck_365_; 
v_a_355_ = lean_ctor_get(v_x_354_, 0);
v_a_356_ = lean_ctor_get(v_x_354_, 1);
v_isSharedCheck_365_ = !lean_is_exclusive(v_x_354_);
if (v_isSharedCheck_365_ == 0)
{
v___x_358_ = v_x_354_;
v_isShared_359_ = v_isSharedCheck_365_;
goto v_resetjp_357_;
}
else
{
lean_inc(v_a_356_);
lean_inc(v_a_355_);
lean_dec(v_x_354_);
v___x_358_ = lean_box(0);
v_isShared_359_ = v_isSharedCheck_365_;
goto v_resetjp_357_;
}
v_resetjp_357_:
{
lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_363_; 
v___x_360_ = lean_box(v_fmt_353_);
v___x_361_ = lean_apply_2(v_format_352_, v___x_360_, v_a_355_);
if (v_isShared_359_ == 0)
{
lean_ctor_set(v___x_358_, 0, v___x_361_);
v___x_363_ = v___x_358_;
goto v_reusejp_362_;
}
else
{
lean_object* v_reuseFailAlloc_364_; 
v_reuseFailAlloc_364_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_364_, 0, v___x_361_);
lean_ctor_set(v_reuseFailAlloc_364_, 1, v_a_356_);
v___x_363_ = v_reuseFailAlloc_364_;
goto v_reusejp_362_;
}
v_reusejp_362_:
{
return v___x_363_;
}
}
}
else
{
lean_object* v_a_366_; lean_object* v_a_367_; lean_object* v___x_369_; uint8_t v_isShared_370_; uint8_t v_isSharedCheck_374_; 
lean_dec_ref(v_format_352_);
v_a_366_ = lean_ctor_get(v_x_354_, 0);
v_a_367_ = lean_ctor_get(v_x_354_, 1);
v_isSharedCheck_374_ = !lean_is_exclusive(v_x_354_);
if (v_isSharedCheck_374_ == 0)
{
v___x_369_ = v_x_354_;
v_isShared_370_ = v_isSharedCheck_374_;
goto v_resetjp_368_;
}
else
{
lean_inc(v_a_367_);
lean_inc(v_a_366_);
lean_dec(v_x_354_);
v___x_369_ = lean_box(0);
v_isShared_370_ = v_isSharedCheck_374_;
goto v_resetjp_368_;
}
v_resetjp_368_:
{
lean_object* v___x_372_; 
if (v_isShared_370_ == 0)
{
v___x_372_ = v___x_369_;
goto v_reusejp_371_;
}
else
{
lean_object* v_reuseFailAlloc_373_; 
v_reuseFailAlloc_373_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_373_, 0, v_a_366_);
lean_ctor_set(v_reuseFailAlloc_373_, 1, v_a_367_);
v___x_372_ = v_reuseFailAlloc_373_;
goto v_reusejp_371_;
}
v_reusejp_371_:
{
return v___x_372_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_querySpecs_spec__0___lam__0___boxed(lean_object* v_format_375_, lean_object* v_fmt_376_, lean_object* v_x_377_){
_start:
{
uint8_t v_fmt_boxed_378_; lean_object* v_res_379_; 
v_fmt_boxed_378_ = lean_unbox(v_fmt_376_);
v_res_379_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_querySpecs_spec__0___lam__0(v_format_375_, v_fmt_boxed_378_, v_x_377_);
return v_res_379_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_querySpecs_spec__0(uint8_t v_fmt_380_, size_t v_sz_381_, size_t v_i_382_, lean_object* v_bs_383_, lean_object* v___y_384_, lean_object* v___y_385_, lean_object* v___y_386_, lean_object* v___y_387_, lean_object* v___y_388_, lean_object* v___y_389_){
_start:
{
uint8_t v___x_391_; 
v___x_391_ = lean_usize_dec_lt(v_i_382_, v_sz_381_);
if (v___x_391_ == 0)
{
lean_object* v___x_392_; 
lean_dec_ref(v___y_384_);
v___x_392_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_392_, 0, v_bs_383_);
lean_ctor_set(v___x_392_, 1, v___y_389_);
return v___x_392_;
}
else
{
lean_object* v_v_393_; lean_object* v_info_394_; lean_object* v_format_395_; lean_object* v___x_396_; lean_object* v_bs_x27_397_; lean_object* v_a_399_; lean_object* v_a_400_; lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___f_407_; lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; 
v_v_393_ = lean_array_uget_borrowed(v_bs_383_, v_i_382_);
v_info_394_ = lean_ctor_get(v_v_393_, 0);
lean_inc_ref_n(v_info_394_, 2);
v_format_395_ = lean_ctor_get(v_v_393_, 1);
lean_inc_ref(v_format_395_);
v___x_396_ = lean_unsigned_to_nat(0u);
v_bs_x27_397_ = lean_array_uset(v_bs_383_, v_i_382_, v___x_396_);
v___x_405_ = lean_box(0);
v___x_406_ = lean_box(v_fmt_380_);
v___f_407_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_querySpecs_spec__0___lam__0___boxed), 3, 2);
lean_closure_set(v___f_407_, 0, v_format_395_);
lean_closure_set(v___f_407_, 1, v___x_406_);
v___x_408_ = l_Lake_BuildInfo_key(v_info_394_);
v___x_409_ = l_Lake_BuildKey_toSimpleString(v___x_408_);
lean_inc_ref(v___y_384_);
lean_inc_ref(v___y_388_);
lean_inc_ref(v___y_387_);
lean_inc(v___y_386_);
lean_inc(v___y_385_);
v___x_410_ = lean_apply_7(v___y_384_, v_info_394_, v___y_385_, v___y_386_, v___y_387_, v___y_388_, v___y_389_, lean_box(0));
if (lean_ptr_tag(v___x_410_) == 0)
{
lean_object* v_a_411_; lean_object* v_a_412_; lean_object* v_task_413_; lean_object* v_caption_414_; uint8_t v_optional_415_; lean_object* v___x_417_; uint8_t v_isShared_418_; uint8_t v_isSharedCheck_435_; 
v_a_411_ = lean_ctor_get(v___x_410_, 0);
lean_inc(v_a_411_);
v_a_412_ = lean_ctor_get(v___x_410_, 1);
lean_inc(v_a_412_);
lean_dec_ref_known(v___x_410_, 2);
v_task_413_ = lean_ctor_get(v_a_411_, 0);
v_caption_414_ = lean_ctor_get(v_a_411_, 2);
v_optional_415_ = lean_ctor_get_uint8(v_a_411_, sizeof(void*)*3);
v_isSharedCheck_435_ = !lean_is_exclusive(v_a_411_);
if (v_isSharedCheck_435_ == 0)
{
lean_object* v_unused_436_; 
v_unused_436_ = lean_ctor_get(v_a_411_, 1);
lean_dec(v_unused_436_);
v___x_417_ = v_a_411_;
v_isShared_418_ = v_isSharedCheck_435_;
goto v_resetjp_416_;
}
else
{
lean_inc(v_caption_414_);
lean_inc(v_task_413_);
lean_dec(v_a_411_);
v___x_417_ = lean_box(0);
v_isShared_418_ = v_isSharedCheck_435_;
goto v_resetjp_416_;
}
v_resetjp_416_:
{
uint8_t v___x_419_; lean_object* v___x_420_; lean_object* v___x_421_; uint8_t v___x_422_; 
v___x_419_ = 0;
v___x_420_ = lean_task_map(v___f_407_, v_task_413_, v___x_396_, v___x_419_);
v___x_421_ = lean_string_utf8_byte_size(v_caption_414_);
v___x_422_ = lean_nat_dec_eq(v___x_421_, v___x_396_);
if (v___x_422_ == 0)
{
lean_object* v___x_424_; 
lean_dec_ref(v___x_409_);
if (v_isShared_418_ == 0)
{
lean_ctor_set(v___x_417_, 1, v___x_405_);
lean_ctor_set(v___x_417_, 0, v___x_420_);
v___x_424_ = v___x_417_;
goto v_reusejp_423_;
}
else
{
lean_object* v_reuseFailAlloc_425_; 
v_reuseFailAlloc_425_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_425_, 0, v___x_420_);
lean_ctor_set(v_reuseFailAlloc_425_, 1, v___x_405_);
lean_ctor_set(v_reuseFailAlloc_425_, 2, v_caption_414_);
lean_ctor_set_uint8(v_reuseFailAlloc_425_, sizeof(void*)*3, v_optional_415_);
v___x_424_ = v_reuseFailAlloc_425_;
goto v_reusejp_423_;
}
v_reusejp_423_:
{
v_a_399_ = v___x_424_;
v_a_400_ = v_a_412_;
goto v___jp_398_;
}
}
else
{
lean_object* v_registeredJobs_426_; lean_object* v_job_428_; 
lean_dec_ref(v_caption_414_);
v_registeredJobs_426_ = lean_ctor_get(v___y_388_, 4);
if (v_isShared_418_ == 0)
{
lean_ctor_set(v___x_417_, 2, v___x_409_);
lean_ctor_set(v___x_417_, 1, v___x_405_);
lean_ctor_set(v___x_417_, 0, v___x_420_);
v_job_428_ = v___x_417_;
goto v_reusejp_427_;
}
else
{
lean_object* v_reuseFailAlloc_434_; 
v_reuseFailAlloc_434_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_434_, 0, v___x_420_);
lean_ctor_set(v_reuseFailAlloc_434_, 1, v___x_405_);
lean_ctor_set(v_reuseFailAlloc_434_, 2, v___x_409_);
v_job_428_ = v_reuseFailAlloc_434_;
goto v_reusejp_427_;
}
v_reusejp_427_:
{
lean_object* v___x_429_; lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_432_; lean_object* v___x_433_; 
lean_ctor_set_uint8(v_job_428_, sizeof(void*)*3, v___x_419_);
v___x_429_ = lean_st_ref_take(v_registeredJobs_426_);
lean_inc_ref(v_job_428_);
v___x_430_ = l_Lake_Job_toOpaque___redArg(v_job_428_);
v___x_431_ = lean_array_push(v___x_429_, v___x_430_);
v___x_432_ = lean_st_ref_put(v_registeredJobs_426_, v___x_431_);
v___x_433_ = l_Lake_Job_renew___redArg(v_job_428_);
v_a_399_ = v___x_433_;
v_a_400_ = v_a_412_;
goto v___jp_398_;
}
}
}
}
else
{
lean_object* v_a_437_; lean_object* v_a_438_; lean_object* v___x_440_; uint8_t v_isShared_441_; uint8_t v_isSharedCheck_445_; 
lean_dec_ref(v___x_409_);
lean_dec_ref(v___f_407_);
lean_dec_ref(v_bs_x27_397_);
lean_dec_ref(v___y_384_);
v_a_437_ = lean_ctor_get(v___x_410_, 0);
v_a_438_ = lean_ctor_get(v___x_410_, 1);
v_isSharedCheck_445_ = !lean_is_exclusive(v___x_410_);
if (v_isSharedCheck_445_ == 0)
{
v___x_440_ = v___x_410_;
v_isShared_441_ = v_isSharedCheck_445_;
goto v_resetjp_439_;
}
else
{
lean_inc(v_a_438_);
lean_inc(v_a_437_);
lean_dec(v___x_410_);
v___x_440_ = lean_box(0);
v_isShared_441_ = v_isSharedCheck_445_;
goto v_resetjp_439_;
}
v_resetjp_439_:
{
lean_object* v___x_443_; 
if (v_isShared_441_ == 0)
{
v___x_443_ = v___x_440_;
goto v_reusejp_442_;
}
else
{
lean_object* v_reuseFailAlloc_444_; 
v_reuseFailAlloc_444_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_444_, 0, v_a_437_);
lean_ctor_set(v_reuseFailAlloc_444_, 1, v_a_438_);
v___x_443_ = v_reuseFailAlloc_444_;
goto v_reusejp_442_;
}
v_reusejp_442_:
{
return v___x_443_;
}
}
}
v___jp_398_:
{
size_t v___x_401_; size_t v___x_402_; lean_object* v___x_403_; 
v___x_401_ = ((size_t)1ULL);
v___x_402_ = lean_usize_add(v_i_382_, v___x_401_);
v___x_403_ = lean_array_uset(v_bs_x27_397_, v_i_382_, v_a_399_);
v_i_382_ = v___x_402_;
v_bs_383_ = v___x_403_;
v___y_389_ = v_a_400_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_querySpecs_spec__0___boxed(lean_object* v_fmt_446_, lean_object* v_sz_447_, lean_object* v_i_448_, lean_object* v_bs_449_, lean_object* v___y_450_, lean_object* v___y_451_, lean_object* v___y_452_, lean_object* v___y_453_, lean_object* v___y_454_, lean_object* v___y_455_, lean_object* v___y_456_){
_start:
{
uint8_t v_fmt_boxed_457_; size_t v_sz_boxed_458_; size_t v_i_boxed_459_; lean_object* v_res_460_; 
v_fmt_boxed_457_ = lean_unbox(v_fmt_446_);
v_sz_boxed_458_ = lean_unbox_usize(v_sz_447_);
lean_dec(v_sz_447_);
v_i_boxed_459_ = lean_unbox_usize(v_i_448_);
lean_dec(v_i_448_);
v_res_460_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_querySpecs_spec__0(v_fmt_boxed_457_, v_sz_boxed_458_, v_i_boxed_459_, v_bs_449_, v___y_450_, v___y_451_, v___y_452_, v___y_453_, v___y_454_, v___y_455_);
lean_dec_ref(v___y_454_);
lean_dec_ref(v___y_453_);
lean_dec(v___y_452_);
lean_dec(v___y_451_);
return v_res_460_;
}
}
LEAN_EXPORT lean_object* l_Lake_querySpecs(lean_object* v_specs_461_, uint8_t v_fmt_462_, lean_object* v_a_463_, lean_object* v_a_464_, lean_object* v_a_465_, lean_object* v_a_466_, lean_object* v_a_467_, lean_object* v_a_468_){
_start:
{
size_t v_sz_470_; size_t v___x_471_; lean_object* v___x_472_; 
v_sz_470_ = lean_array_size(v_specs_461_);
v___x_471_ = ((size_t)0ULL);
v___x_472_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_querySpecs_spec__0(v_fmt_462_, v_sz_470_, v___x_471_, v_specs_461_, v_a_463_, v_a_464_, v_a_465_, v_a_466_, v_a_467_, v_a_468_);
if (lean_ptr_tag(v___x_472_) == 0)
{
lean_object* v_a_473_; lean_object* v_a_474_; lean_object* v___x_476_; uint8_t v_isShared_477_; uint8_t v_isSharedCheck_483_; 
v_a_473_ = lean_ctor_get(v___x_472_, 0);
v_a_474_ = lean_ctor_get(v___x_472_, 1);
v_isSharedCheck_483_ = !lean_is_exclusive(v___x_472_);
if (v_isSharedCheck_483_ == 0)
{
v___x_476_ = v___x_472_;
v_isShared_477_ = v_isSharedCheck_483_;
goto v_resetjp_475_;
}
else
{
lean_inc(v_a_474_);
lean_inc(v_a_473_);
lean_dec(v___x_472_);
v___x_476_ = lean_box(0);
v_isShared_477_ = v_isSharedCheck_483_;
goto v_resetjp_475_;
}
v_resetjp_475_:
{
lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v___x_481_; 
v___x_478_ = ((lean_object*)(l_Lake_buildSpecs___closed__0));
v___x_479_ = l_Lake_Job_collectArray___redArg(v_a_473_, v___x_478_);
lean_dec(v_a_473_);
if (v_isShared_477_ == 0)
{
lean_ctor_set(v___x_476_, 0, v___x_479_);
v___x_481_ = v___x_476_;
goto v_reusejp_480_;
}
else
{
lean_object* v_reuseFailAlloc_482_; 
v_reuseFailAlloc_482_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_482_, 0, v___x_479_);
lean_ctor_set(v_reuseFailAlloc_482_, 1, v_a_474_);
v___x_481_ = v_reuseFailAlloc_482_;
goto v_reusejp_480_;
}
v_reusejp_480_:
{
return v___x_481_;
}
}
}
else
{
lean_object* v_a_484_; lean_object* v_a_485_; lean_object* v___x_487_; uint8_t v_isShared_488_; uint8_t v_isSharedCheck_492_; 
v_a_484_ = lean_ctor_get(v___x_472_, 0);
v_a_485_ = lean_ctor_get(v___x_472_, 1);
v_isSharedCheck_492_ = !lean_is_exclusive(v___x_472_);
if (v_isSharedCheck_492_ == 0)
{
v___x_487_ = v___x_472_;
v_isShared_488_ = v_isSharedCheck_492_;
goto v_resetjp_486_;
}
else
{
lean_inc(v_a_485_);
lean_inc(v_a_484_);
lean_dec(v___x_472_);
v___x_487_ = lean_box(0);
v_isShared_488_ = v_isSharedCheck_492_;
goto v_resetjp_486_;
}
v_resetjp_486_:
{
lean_object* v___x_490_; 
if (v_isShared_488_ == 0)
{
v___x_490_ = v___x_487_;
goto v_reusejp_489_;
}
else
{
lean_object* v_reuseFailAlloc_491_; 
v_reuseFailAlloc_491_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_491_, 0, v_a_484_);
lean_ctor_set(v_reuseFailAlloc_491_, 1, v_a_485_);
v___x_490_ = v_reuseFailAlloc_491_;
goto v_reusejp_489_;
}
v_reusejp_489_:
{
return v___x_490_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_querySpecs___boxed(lean_object* v_specs_493_, lean_object* v_fmt_494_, lean_object* v_a_495_, lean_object* v_a_496_, lean_object* v_a_497_, lean_object* v_a_498_, lean_object* v_a_499_, lean_object* v_a_500_, lean_object* v_a_501_){
_start:
{
uint8_t v_fmt_boxed_502_; lean_object* v_res_503_; 
v_fmt_boxed_502_ = lean_unbox(v_fmt_494_);
v_res_503_ = l_Lake_querySpecs(v_specs_493_, v_fmt_boxed_502_, v_a_495_, v_a_496_, v_a_497_, v_a_498_, v_a_499_, v_a_500_);
lean_dec_ref(v_a_499_);
lean_dec_ref(v_a_498_);
lean_dec(v_a_497_);
lean_dec(v_a_496_);
return v_res_503_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_parsePackageSpec_spec__0(lean_object* v___x_507_, lean_object* v_as_508_, size_t v_sz_509_, size_t v_i_510_, lean_object* v_b_511_){
_start:
{
uint8_t v___x_512_; 
v___x_512_ = lean_usize_dec_lt(v_i_510_, v_sz_509_);
if (v___x_512_ == 0)
{
lean_inc_ref(v_b_511_);
return v_b_511_;
}
else
{
lean_object* v_a_513_; lean_object* v_baseName_514_; lean_object* v___x_515_; uint8_t v___x_516_; 
v_a_513_ = lean_array_uget_borrowed(v_as_508_, v_i_510_);
v_baseName_514_ = lean_ctor_get(v_a_513_, 1);
v___x_515_ = lean_box(0);
v___x_516_ = lean_name_eq(v_baseName_514_, v___x_507_);
if (v___x_516_ == 0)
{
lean_object* v___x_517_; size_t v___x_518_; size_t v___x_519_; 
v___x_517_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_parsePackageSpec_spec__0___closed__0));
v___x_518_ = ((size_t)1ULL);
v___x_519_ = lean_usize_add(v_i_510_, v___x_518_);
v_i_510_ = v___x_519_;
v_b_511_ = v___x_517_;
goto _start;
}
else
{
lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; 
lean_inc(v_a_513_);
v___x_521_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_521_, 0, v_a_513_);
v___x_522_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_522_, 0, v___x_521_);
v___x_523_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_523_, 0, v___x_522_);
lean_ctor_set(v___x_523_, 1, v___x_515_);
return v___x_523_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_parsePackageSpec_spec__0___boxed(lean_object* v___x_524_, lean_object* v_as_525_, lean_object* v_sz_526_, lean_object* v_i_527_, lean_object* v_b_528_){
_start:
{
size_t v_sz_boxed_529_; size_t v_i_boxed_530_; lean_object* v_res_531_; 
v_sz_boxed_529_ = lean_unbox_usize(v_sz_526_);
lean_dec(v_sz_526_);
v_i_boxed_530_ = lean_unbox_usize(v_i_527_);
lean_dec(v_i_527_);
v_res_531_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_parsePackageSpec_spec__0(v___x_524_, v_as_525_, v_sz_boxed_529_, v_i_boxed_530_, v_b_528_);
lean_dec_ref(v_b_528_);
lean_dec_ref(v_as_525_);
lean_dec(v___x_524_);
return v_res_531_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_parsePackageSpec(lean_object* v_ws_532_, lean_object* v_spec_533_){
_start:
{
lean_object* v___x_537_; lean_object* v___x_538_; uint8_t v___x_539_; 
v___x_537_ = lean_string_utf8_byte_size(v_spec_533_);
v___x_538_ = lean_unsigned_to_nat(0u);
v___x_539_ = lean_nat_dec_eq(v___x_537_, v___x_538_);
if (v___x_539_ == 0)
{
lean_object* v_packages_540_; lean_object* v___x_541_; lean_object* v___x_542_; size_t v_sz_543_; size_t v___x_544_; lean_object* v___x_545_; lean_object* v_fst_546_; 
v_packages_540_ = lean_ctor_get(v_ws_532_, 4);
lean_inc_ref(v_spec_533_);
v___x_541_ = l_Lake_stringToLegalOrSimpleName(v_spec_533_);
v___x_542_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_parsePackageSpec_spec__0___closed__0));
v_sz_543_ = lean_array_size(v_packages_540_);
v___x_544_ = ((size_t)0ULL);
v___x_545_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_parsePackageSpec_spec__0(v___x_541_, v_packages_540_, v_sz_543_, v___x_544_, v___x_542_);
lean_dec(v___x_541_);
v_fst_546_ = lean_ctor_get(v___x_545_, 0);
lean_inc(v_fst_546_);
lean_dec_ref(v___x_545_);
if (!lean_is_scalar(v_fst_546_))
{
lean_object* v_val_547_; 
v_val_547_ = lean_ctor_get(v_fst_546_, 0);
lean_inc(v_val_547_);
lean_dec_ref_known(v_fst_546_, 1);
if (!lean_is_scalar(v_val_547_))
{
lean_object* v_val_548_; uint8_t v_tag_549_; 
lean_dec_ref(v_spec_533_);
v_val_548_ = lean_ctor_get(v_val_547_, 0);
lean_inc(v_val_548_);
lean_dec_ref_known(v_val_547_, 1);
v_tag_549_ = 1;
struct lean_results_1 _res = {v_val_548_, v_tag_549_};
return _res;
}
else
{
goto v___jp_534_;
}
}
else
{
goto v___jp_534_;
}
}
else
{
lean_object* v_packages_550_; lean_object* v___x_551_; uint8_t v_tag_552_; 
lean_dec_ref(v_spec_533_);
v_packages_550_ = lean_ctor_get(v_ws_532_, 4);
v___x_551_ = lean_array_fget_borrowed(v_packages_550_, v___x_538_);
v_tag_552_ = 1;
lean_inc(v___x_551_);
struct lean_results_1 _res = {v___x_551_, v_tag_552_};
return _res;
}
v___jp_534_:
{
lean_object* v___x_535_; uint8_t v_tag_536_; 
v___x_535_ = lean_alloc_ctor(13, 1, 0);
lean_ctor_set(v___x_535_, 0, v_spec_533_);
v_tag_536_ = 0;
struct lean_results_1 _res = {v___x_535_, v_tag_536_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_parsePackageSpec___boxed(lean_object* v_ws_553_, lean_object* v_spec_554_){
_start:
{
lean_object* v_res_555_; 
{
struct lean_results_1 _res = l_Lake_parsePackageSpec(v_ws_553_, v_spec_554_);
v_res_555_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_555_, 0, _res.v0);
}
lean_dec_ref(v_ws_553_);
return v_res_555_;
}
}
static lean_object* _init_l_Lake_formatQuery___at___00__private_Lake_CLI_Build_0__Lake_resolveModuleTarget_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_557_; lean_object* v___x_558_; 
v___x_557_ = lean_box(0);
v___x_558_ = l_Lean_Json_compress(v___x_557_);
return v___x_558_;
}
}
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00__private_Lake_CLI_Build_0__Lake_resolveModuleTarget_spec__0___redArg(uint8_t v_fmt_559_){
_start:
{
if (v_fmt_559_ == 0)
{
lean_object* v___x_560_; 
v___x_560_ = ((lean_object*)(l_Lake_formatQuery___at___00__private_Lake_CLI_Build_0__Lake_resolveModuleTarget_spec__0___redArg___closed__0));
return v___x_560_;
}
else
{
lean_object* v___x_561_; 
v___x_561_ = lean_obj_once(&l_Lake_formatQuery___at___00__private_Lake_CLI_Build_0__Lake_resolveModuleTarget_spec__0___redArg___closed__1, &l_Lake_formatQuery___at___00__private_Lake_CLI_Build_0__Lake_resolveModuleTarget_spec__0___redArg___closed__1_once, _init_l_Lake_formatQuery___at___00__private_Lake_CLI_Build_0__Lake_resolveModuleTarget_spec__0___redArg___closed__1);
return v___x_561_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00__private_Lake_CLI_Build_0__Lake_resolveModuleTarget_spec__0___redArg___boxed(lean_object* v_fmt_562_){
_start:
{
uint8_t v_fmt_boxed_563_; lean_object* v_res_564_; 
v_fmt_boxed_563_ = lean_unbox(v_fmt_562_);
v_res_564_ = l_Lake_formatQuery___at___00__private_Lake_CLI_Build_0__Lake_resolveModuleTarget_spec__0___redArg(v_fmt_boxed_563_);
return v_res_564_;
}
}
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00__private_Lake_CLI_Build_0__Lake_resolveModuleTarget_spec__0(uint8_t v_fmt_565_, lean_object* v_a_566_){
_start:
{
lean_object* v___x_567_; 
v___x_567_ = l_Lake_formatQuery___at___00__private_Lake_CLI_Build_0__Lake_resolveModuleTarget_spec__0___redArg(v_fmt_565_);
return v___x_567_;
}
}
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00__private_Lake_CLI_Build_0__Lake_resolveModuleTarget_spec__0___boxed(lean_object* v_fmt_568_, lean_object* v_a_569_){
_start:
{
uint8_t v_fmt_boxed_570_; lean_object* v_res_571_; 
v_fmt_boxed_570_ = lean_unbox(v_fmt_568_);
v_res_571_ = l_Lake_formatQuery___at___00__private_Lake_CLI_Build_0__Lake_resolveModuleTarget_spec__0(v_fmt_boxed_570_, v_a_569_);
lean_dec_ref(v_a_569_);
return v_res_571_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Build_0__Lake_resolveModuleTarget___lam__0(uint8_t v___y_572_, lean_object* v___y_573_){
_start:
{
lean_object* v___x_574_; 
v___x_574_ = l_Lake_formatQuery___at___00__private_Lake_CLI_Build_0__Lake_resolveModuleTarget_spec__0___redArg(v___y_572_);
return v___x_574_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Build_0__Lake_resolveModuleTarget___lam__0___boxed(lean_object* v___y_575_, lean_object* v___y_576_){
_start:
{
uint8_t v___y_186__boxed_577_; lean_object* v_res_578_; 
v___y_186__boxed_577_ = lean_unbox(v___y_575_);
v_res_578_ = l___private_Lake_CLI_Build_0__Lake_resolveModuleTarget___lam__0(v___y_186__boxed_577_, v___y_576_);
lean_dec_ref(v___y_576_);
return v_res_578_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Build_0__Lake_resolveModuleTarget(lean_object* v_ws_581_, lean_object* v_mod_582_, lean_object* v_facet_583_){
_start:
{
uint8_t v___x_584_; 
v___x_584_ = l_Lean_Name_isAnonymous(v_facet_583_);
if (v___x_584_ == 0)
{
lean_object* v___x_585_; lean_object* v___x_586_; lean_object* v___x_587_; 
v___x_585_ = l_Lake_Module_keyword;
lean_inc(v_facet_583_);
v___x_586_ = l_Lean_Name_append(v___x_585_, v_facet_583_);
v___x_587_ = l_Lake_Workspace_findModuleFacetConfig_x3f(v___x_586_, v_ws_581_);
if (lean_obj_tag(v___x_587_) == 1)
{
lean_object* v_lib_588_; lean_object* v_pkg_589_; lean_object* v_val_590_; lean_object* v_name_591_; lean_object* v_keyName_592_; uint8_t v_buildable_593_; lean_object* v_format_594_; lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; uint8_t v_tag_598_; 
lean_dec(v_facet_583_);
v_lib_588_ = lean_ctor_get(v_mod_582_, 0);
v_pkg_589_ = lean_ctor_get(v_lib_588_, 0);
v_val_590_ = lean_ctor_get(v___x_587_, 0);
lean_inc(v_val_590_);
lean_dec_ref_known(v___x_587_, 1);
v_name_591_ = lean_ctor_get(v_mod_582_, 1);
v_keyName_592_ = lean_ctor_get(v_pkg_589_, 2);
v_buildable_593_ = lean_ctor_get_uint8(v_val_590_, sizeof(void*)*4);
v_format_594_ = lean_ctor_get(v_val_590_, 3);
lean_inc_ref(v_format_594_);
lean_dec(v_val_590_);
lean_inc(v_name_591_);
lean_inc(v_keyName_592_);
v___x_595_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_595_, 0, v_keyName_592_);
lean_ctor_set(v___x_595_, 1, v_name_591_);
v___x_596_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_596_, 0, v___x_595_);
lean_ctor_set(v___x_596_, 1, v___x_585_);
lean_ctor_set(v___x_596_, 2, v_mod_582_);
lean_ctor_set(v___x_596_, 3, v___x_586_);
v___x_597_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_597_, 0, v___x_596_);
lean_ctor_set(v___x_597_, 1, v_format_594_);
lean_ctor_set_uint8(v___x_597_, sizeof(void*)*2, v_buildable_593_);
v_tag_598_ = 1;
struct lean_results_1 _res = {v___x_597_, v_tag_598_};
return _res;
}
else
{
lean_object* v___x_599_; lean_object* v___x_600_; uint8_t v_tag_601_; 
lean_dec(v___x_587_);
lean_dec(v___x_586_);
lean_dec_ref(v_mod_582_);
v___x_599_ = ((lean_object*)(l___private_Lake_CLI_Build_0__Lake_resolveModuleTarget___closed__0));
v___x_600_ = lean_alloc_ctor(14, 2, 0);
lean_ctor_set(v___x_600_, 0, v___x_599_);
lean_ctor_set(v___x_600_, 1, v_facet_583_);
v_tag_601_ = 0;
struct lean_results_1 _res = {v___x_600_, v_tag_601_};
return _res;
}
}
else
{
lean_object* v_lib_602_; lean_object* v_pkg_603_; lean_object* v_name_604_; lean_object* v_keyName_605_; lean_object* v___f_606_; lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; uint8_t v_tag_612_; 
lean_dec(v_facet_583_);
v_lib_602_ = lean_ctor_get(v_mod_582_, 0);
v_pkg_603_ = lean_ctor_get(v_lib_602_, 0);
v_name_604_ = lean_ctor_get(v_mod_582_, 1);
v_keyName_605_ = lean_ctor_get(v_pkg_603_, 2);
v___f_606_ = ((lean_object*)(l___private_Lake_CLI_Build_0__Lake_resolveModuleTarget___closed__1));
v___x_607_ = l_Lake_Module_irArtsFacet;
lean_inc(v_name_604_);
lean_inc(v_keyName_605_);
v___x_608_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_608_, 0, v_keyName_605_);
lean_ctor_set(v___x_608_, 1, v_name_604_);
v___x_609_ = l_Lake_Module_keyword;
v___x_610_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_610_, 0, v___x_608_);
lean_ctor_set(v___x_610_, 1, v___x_609_);
lean_ctor_set(v___x_610_, 2, v_mod_582_);
lean_ctor_set(v___x_610_, 3, v___x_607_);
v___x_611_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_611_, 0, v___x_610_);
lean_ctor_set(v___x_611_, 1, v___f_606_);
lean_ctor_set_uint8(v___x_611_, sizeof(void*)*2, v___x_584_);
v_tag_612_ = 1;
struct lean_results_1 _res = {v___x_611_, v_tag_612_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Build_0__Lake_resolveModuleTarget___boxed(lean_object* v_ws_613_, lean_object* v_mod_614_, lean_object* v_facet_615_){
_start:
{
lean_object* v_res_616_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_Build_0__Lake_resolveModuleTarget(v_ws_613_, v_mod_614_, v_facet_615_);
v_res_616_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_616_, 0, _res.v0);
}
lean_dec_ref(v_ws_613_);
return v_res_616_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Build_0__Lake_resolveCustomTarget(lean_object* v_pkg_617_, lean_object* v_name_618_, lean_object* v_facet_619_, lean_object* v_config_620_){
_start:
{
uint8_t v___x_621_; 
v___x_621_ = l_Lean_Name_isAnonymous(v_facet_619_);
if (v___x_621_ == 0)
{
lean_object* v___x_622_; uint8_t v_tag_623_; 
lean_dec_ref(v_config_620_);
lean_dec_ref(v_pkg_617_);
v___x_622_ = lean_alloc_ctor(20, 2, 0);
lean_ctor_set(v___x_622_, 0, v_name_618_);
lean_ctor_set(v___x_622_, 1, v_facet_619_);
v_tag_623_ = 0;
struct lean_results_1 _res = {v___x_622_, v_tag_623_};
return _res;
}
else
{
lean_object* v_format_624_; lean_object* v___x_626_; uint8_t v_isShared_627_; uint8_t v_isSharedCheck_633_; 
lean_dec(v_facet_619_);
v_format_624_ = lean_ctor_get(v_config_620_, 1);
v_isSharedCheck_633_ = !lean_is_exclusive(v_config_620_);
if (v_isSharedCheck_633_ == 0)
{
lean_object* v_unused_634_; 
v_unused_634_ = lean_ctor_get(v_config_620_, 0);
lean_dec(v_unused_634_);
v___x_626_ = v_config_620_;
v_isShared_627_ = v_isSharedCheck_633_;
goto v_resetjp_625_;
}
else
{
lean_inc(v_format_624_);
lean_dec(v_config_620_);
v___x_626_ = lean_box(0);
v_isShared_627_ = v_isSharedCheck_633_;
goto v_resetjp_625_;
}
v_resetjp_625_:
{
lean_object* v___x_629_; 
if (v_isShared_627_ == 0)
{
lean_ctor_set(v___x_626_, 1, v_name_618_);
lean_ctor_set(v___x_626_, 0, v_pkg_617_);
v___x_629_ = v___x_626_;
goto v_reusejp_628_;
}
else
{
lean_object* v_reuseFailAlloc_632_; 
v_reuseFailAlloc_632_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_632_, 0, v_pkg_617_);
lean_ctor_set(v_reuseFailAlloc_632_, 1, v_name_618_);
v___x_629_ = v_reuseFailAlloc_632_;
goto v_reusejp_628_;
}
v_reusejp_628_:
{
lean_object* v___x_630_; uint8_t v_tag_631_; 
v___x_630_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_630_, 0, v___x_629_);
lean_ctor_set(v___x_630_, 1, v_format_624_);
lean_ctor_set_uint8(v___x_630_, sizeof(void*)*2, v___x_621_);
v_tag_631_ = 1;
struct lean_results_1 _res = {v___x_630_, v_tag_631_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Build_0__Lake_resolveCustomTarget___boxed(lean_object* v_pkg_635_, lean_object* v_name_636_, lean_object* v_facet_637_, lean_object* v_config_638_){
_start:
{
lean_object* v_res_639_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_Build_0__Lake_resolveCustomTarget(v_pkg_635_, v_name_636_, v_facet_637_, v_config_638_);
v_res_639_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_639_, 0, _res.v0);
}
return v_res_639_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Build_0__Lake_resolveConfigDeclTarget(lean_object* v_ws_643_, lean_object* v_pkg_644_, lean_object* v_target_645_, lean_object* v_decl_646_, lean_object* v_facet_647_){
_start:
{
lean_object* v_name_648_; lean_object* v_kind_649_; lean_object* v_config_650_; lean_object* v___x_652_; uint8_t v_isShared_653_; uint8_t v_isSharedCheck_687_; 
v_name_648_ = lean_ctor_get(v_decl_646_, 1);
v_kind_649_ = lean_ctor_get(v_decl_646_, 2);
v_config_650_ = lean_ctor_get(v_decl_646_, 3);
v_isSharedCheck_687_ = !lean_is_exclusive(v_decl_646_);
if (v_isSharedCheck_687_ == 0)
{
lean_object* v_unused_688_; 
v_unused_688_ = lean_ctor_get(v_decl_646_, 0);
lean_dec(v_unused_688_);
v___x_652_ = v_decl_646_;
v_isShared_653_ = v_isSharedCheck_687_;
goto v_resetjp_651_;
}
else
{
lean_inc(v_config_650_);
lean_inc(v_kind_649_);
lean_inc(v_name_648_);
lean_dec(v_decl_646_);
v___x_652_ = lean_box(0);
v_isShared_653_ = v_isSharedCheck_687_;
goto v_resetjp_651_;
}
v_resetjp_651_:
{
uint8_t v___x_654_; 
v___x_654_ = l_Lean_Name_isAnonymous(v_kind_649_);
if (v___x_654_ == 0)
{
uint8_t v___x_655_; lean_object* v___y_657_; uint8_t v___x_678_; 
lean_dec(v_target_645_);
v___x_655_ = 1;
v___x_678_ = l_Lean_Name_isAnonymous(v_facet_647_);
if (v___x_678_ == 0)
{
v___y_657_ = v_facet_647_;
goto v___jp_656_;
}
else
{
lean_object* v___x_679_; 
lean_dec(v_facet_647_);
v___x_679_ = ((lean_object*)(l___private_Lake_CLI_Build_0__Lake_resolveConfigDeclTarget___closed__1));
v___y_657_ = v___x_679_;
goto v___jp_656_;
}
v___jp_656_:
{
lean_object* v_facetConfigs_658_; lean_object* v___x_659_; lean_object* v___x_660_; 
v_facetConfigs_658_ = lean_ctor_get(v_ws_643_, 6);
lean_inc(v___y_657_);
lean_inc(v_kind_649_);
v___x_659_ = l_Lean_Name_append(v_kind_649_, v___y_657_);
v___x_660_ = l_Lake_FacetConfigMap_get_x3f(v___x_659_, v_facetConfigs_658_);
if (lean_obj_tag(v___x_660_) == 1)
{
lean_object* v_val_661_; lean_object* v_keyName_662_; uint8_t v_buildable_663_; lean_object* v_format_664_; lean_object* v_tgt_665_; lean_object* v___x_666_; lean_object* v_info_668_; 
lean_dec(v___y_657_);
v_val_661_ = lean_ctor_get(v___x_660_, 0);
lean_inc(v_val_661_);
lean_dec_ref_known(v___x_660_, 1);
v_keyName_662_ = lean_ctor_get(v_pkg_644_, 2);
lean_inc(v_keyName_662_);
v_buildable_663_ = lean_ctor_get_uint8(v_val_661_, sizeof(void*)*4);
v_format_664_ = lean_ctor_get(v_val_661_, 3);
lean_inc_ref(v_format_664_);
lean_dec(v_val_661_);
lean_inc(v_name_648_);
v_tgt_665_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_tgt_665_, 0, v_pkg_644_);
lean_ctor_set(v_tgt_665_, 1, v_name_648_);
lean_ctor_set(v_tgt_665_, 2, v_config_650_);
v___x_666_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_666_, 0, v_keyName_662_);
lean_ctor_set(v___x_666_, 1, v_name_648_);
if (v_isShared_653_ == 0)
{
lean_ctor_set_tag(v___x_652_, 1);
lean_ctor_set(v___x_652_, 3, v___x_659_);
lean_ctor_set(v___x_652_, 2, v_tgt_665_);
lean_ctor_set(v___x_652_, 1, v_kind_649_);
lean_ctor_set(v___x_652_, 0, v___x_666_);
v_info_668_ = v___x_652_;
goto v_reusejp_667_;
}
else
{
lean_object* v_reuseFailAlloc_674_; 
v_reuseFailAlloc_674_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_reuseFailAlloc_674_, 0, v___x_666_);
lean_ctor_set(v_reuseFailAlloc_674_, 1, v_kind_649_);
lean_ctor_set(v_reuseFailAlloc_674_, 2, v_tgt_665_);
lean_ctor_set(v_reuseFailAlloc_674_, 3, v___x_659_);
v_info_668_ = v_reuseFailAlloc_674_;
goto v_reusejp_667_;
}
v_reusejp_667_:
{
lean_object* v___x_669_; lean_object* v___x_670_; lean_object* v___x_671_; lean_object* v___x_672_; uint8_t v_tag_673_; 
v___x_669_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_669_, 0, v_info_668_);
lean_ctor_set(v___x_669_, 1, v_format_664_);
lean_ctor_set_uint8(v___x_669_, sizeof(void*)*2, v_buildable_663_);
v___x_670_ = lean_unsigned_to_nat(1u);
v___x_671_ = lean_mk_empty_array_with_capacity(v___x_670_);
v___x_672_ = lean_array_push(v___x_671_, v___x_669_);
v_tag_673_ = 1;
struct lean_results_1 _res = {v___x_672_, v_tag_673_};
return _res;
}
}
else
{
lean_object* v___x_675_; lean_object* v___x_676_; uint8_t v_tag_677_; 
lean_dec(v___x_660_);
lean_dec(v___x_659_);
lean_del_object(v___x_652_);
lean_dec(v_config_650_);
lean_dec(v_name_648_);
lean_dec_ref(v_pkg_644_);
v___x_675_ = l_Lean_Name_toString(v_kind_649_, v___x_655_);
v___x_676_ = lean_alloc_ctor(14, 2, 0);
lean_ctor_set(v___x_676_, 0, v___x_675_);
lean_ctor_set(v___x_676_, 1, v___y_657_);
v_tag_677_ = 0;
struct lean_results_1 _res = {v___x_676_, v_tag_677_};
return _res;
}
}
}
else
{
lean_object* v___y_680_; uint8_t v___y_681_; 
lean_del_object(v___x_652_);
lean_dec(v_kind_649_);
lean_dec(v_name_648_);
{
struct lean_results_1 _res = l___private_Lake_CLI_Build_0__Lake_resolveCustomTarget(v_pkg_644_, v_target_645_, v_facet_647_, v_config_650_);
v___y_680_ = _res.v0;
v___y_681_ = _res.v1;
}
if (v___y_681_ == 0)
{
uint8_t v_tag_682_; 
v_tag_682_ = 0;
struct lean_results_1 _res = {v___y_680_, v_tag_682_};
return _res;
}
else
{
lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; uint8_t v_tag_686_; 
v___x_683_ = lean_unsigned_to_nat(1u);
v___x_684_ = lean_mk_empty_array_with_capacity(v___x_683_);
v___x_685_ = lean_array_push(v___x_684_, v___y_680_);
v_tag_686_ = 1;
struct lean_results_1 _res = {v___x_685_, v_tag_686_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Build_0__Lake_resolveConfigDeclTarget___boxed(lean_object* v_ws_689_, lean_object* v_pkg_690_, lean_object* v_target_691_, lean_object* v_decl_692_, lean_object* v_facet_693_){
_start:
{
lean_object* v_res_694_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_Build_0__Lake_resolveConfigDeclTarget(v_ws_689_, v_pkg_690_, v_target_691_, v_decl_692_, v_facet_693_);
v_res_694_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_694_, 0, _res.v0);
}
lean_dec_ref(v_ws_689_);
return v_res_694_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Build_0__Lake_resolveTargetInPackage(lean_object* v_ws_695_, lean_object* v_pkg_696_, lean_object* v_target_697_, lean_object* v_facet_698_){
_start:
{
lean_object* v___x_699_; 
v___x_699_ = l_Lake_Package_findTargetDecl_x3f(v_target_697_, v_pkg_696_);
if (lean_obj_tag(v___x_699_) == 1)
{
lean_object* v_val_700_; 
v_val_700_ = lean_ctor_get(v___x_699_, 0);
lean_inc(v_val_700_);
lean_dec_ref_known(v___x_699_, 1);
return l___private_Lake_CLI_Build_0__Lake_resolveConfigDeclTarget(v_ws_695_, v_pkg_696_, v_target_697_, v_val_700_, v_facet_698_);
}
else
{
lean_object* v___x_703_; 
lean_dec(v___x_699_);
lean_inc_ref(v_pkg_696_);
lean_inc(v_target_697_);
v___x_703_ = l_Lake_Package_findTargetModule_x3f(v_target_697_, v_pkg_696_);
if (lean_obj_tag(v___x_703_) == 1)
{
lean_object* v_val_704_; lean_object* v___y_705_; uint8_t v___y_706_; 
lean_dec(v_target_697_);
lean_dec_ref(v_pkg_696_);
v_val_704_ = lean_ctor_get(v___x_703_, 0);
lean_inc(v_val_704_);
lean_dec_ref_known(v___x_703_, 1);
{
struct lean_results_1 _res = l___private_Lake_CLI_Build_0__Lake_resolveModuleTarget(v_ws_695_, v_val_704_, v_facet_698_);
v___y_705_ = _res.v0;
v___y_706_ = _res.v1;
}
if (v___y_706_ == 0)
{
uint8_t v_tag_707_; 
v_tag_707_ = 0;
struct lean_results_1 _res = {v___y_705_, v_tag_707_};
return _res;
}
else
{
lean_object* v___x_708_; lean_object* v___x_709_; lean_object* v___x_710_; uint8_t v_tag_711_; 
v___x_708_ = lean_unsigned_to_nat(1u);
v___x_709_ = lean_mk_empty_array_with_capacity(v___x_708_);
v___x_710_ = lean_array_push(v___x_709_, v___y_705_);
v_tag_711_ = 1;
struct lean_results_1 _res = {v___x_710_, v_tag_711_};
return _res;
}
}
else
{
lean_object* v_baseName_712_; uint8_t v___x_713_; lean_object* v___x_714_; lean_object* v___x_715_; uint8_t v_tag_716_; 
lean_dec(v___x_703_);
lean_dec(v_facet_698_);
v_baseName_712_ = lean_ctor_get(v_pkg_696_, 1);
lean_inc(v_baseName_712_);
lean_dec_ref(v_pkg_696_);
v___x_713_ = 0;
v___x_714_ = l_Lean_Name_toString(v_target_697_, v___x_713_);
v___x_715_ = lean_alloc_ctor(17, 2, 0);
lean_ctor_set(v___x_715_, 0, v_baseName_712_);
lean_ctor_set(v___x_715_, 1, v___x_714_);
v_tag_716_ = 0;
struct lean_results_1 _res = {v___x_715_, v_tag_716_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Build_0__Lake_resolveTargetInPackage___boxed(lean_object* v_ws_717_, lean_object* v_pkg_718_, lean_object* v_target_719_, lean_object* v_facet_720_){
_start:
{
lean_object* v_res_721_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_Build_0__Lake_resolveTargetInPackage(v_ws_717_, v_pkg_718_, v_target_719_, v_facet_720_);
v_res_721_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_721_, 0, _res.v0);
}
lean_dec_ref(v_ws_717_);
return v_res_721_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_Build_0__Lake_resolveDefaultPackageTarget_spec__0(lean_object* v_ws_722_, lean_object* v_pkg_723_, lean_object* v_as_724_, size_t v_i_725_, size_t v_stop_726_, lean_object* v_b_727_){
_start:
{
uint8_t v___x_728_; 
v___x_728_ = lean_usize_dec_eq(v_i_725_, v_stop_726_);
if (v___x_728_ == 0)
{
lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___y_731_; uint8_t v___y_732_; 
v___x_729_ = lean_array_uget_borrowed(v_as_724_, v_i_725_);
v___x_730_ = lean_box(0);
lean_inc(v___x_729_);
lean_inc_ref(v_pkg_723_);
{
struct lean_results_1 _res = l___private_Lake_CLI_Build_0__Lake_resolveTargetInPackage(v_ws_722_, v_pkg_723_, v___x_729_, v___x_730_);
v___y_731_ = _res.v0;
v___y_732_ = _res.v1;
}
if (v___y_732_ == 0)
{
lean_dec_ref(v_b_727_);
lean_dec_ref(v_pkg_723_);
struct lean_results_1 _res = {v___y_731_, v___y_732_};
return _res;
}
else
{
lean_object* v___x_733_; size_t v___x_734_; size_t v___x_735_; 
v___x_733_ = l_Array_append___redArg(v_b_727_, v___y_731_);
lean_dec(v___y_731_);
v___x_734_ = ((size_t)1ULL);
v___x_735_ = lean_usize_add(v_i_725_, v___x_734_);
v_i_725_ = v___x_735_;
v_b_727_ = v___x_733_;
goto _start;
}
}
else
{
uint8_t v_tag_738_; 
lean_dec_ref(v_pkg_723_);
v_tag_738_ = 1;
struct lean_results_1 _res = {v_b_727_, v_tag_738_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_Build_0__Lake_resolveDefaultPackageTarget_spec__0___boxed(lean_object* v_ws_739_, lean_object* v_pkg_740_, lean_object* v_as_741_, lean_object* v_i_742_, lean_object* v_stop_743_, lean_object* v_b_744_){
_start:
{
size_t v_i_boxed_745_; size_t v_stop_boxed_746_; lean_object* v_res_747_; 
v_i_boxed_745_ = lean_unbox_usize(v_i_742_);
lean_dec(v_i_742_);
v_stop_boxed_746_ = lean_unbox_usize(v_stop_743_);
lean_dec(v_stop_743_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_Build_0__Lake_resolveDefaultPackageTarget_spec__0(v_ws_739_, v_pkg_740_, v_as_741_, v_i_boxed_745_, v_stop_boxed_746_, v_b_744_);
v_res_747_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_747_, 0, _res.v0);
}
lean_dec_ref(v_as_741_);
lean_dec_ref(v_ws_739_);
return v_res_747_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Build_0__Lake_resolveDefaultPackageTarget(lean_object* v_ws_752_, lean_object* v_pkg_753_){
_start:
{
lean_object* v_defaultTargets_754_; lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; uint8_t v___x_758_; 
v_defaultTargets_754_ = lean_ctor_get(v_pkg_753_, 17);
lean_inc_ref(v_defaultTargets_754_);
v___x_755_ = lean_unsigned_to_nat(0u);
v___x_756_ = ((lean_object*)(l___private_Lake_CLI_Build_0__Lake_resolveDefaultPackageTarget___closed__0));
v___x_757_ = lean_array_get_size(v_defaultTargets_754_);
v___x_758_ = lean_nat_dec_lt(v___x_755_, v___x_757_);
if (v___x_758_ == 0)
{
lean_object* v___x_759_; 
lean_dec_ref(v_defaultTargets_754_);
lean_dec_ref(v_pkg_753_);
v___x_759_ = ((lean_object*)(l___private_Lake_CLI_Build_0__Lake_resolveDefaultPackageTarget___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_759_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_759_);
lean_dec_ref(v___x_759_);
return _res;
}
else
{
size_t v___x_760_; size_t v___x_761_; lean_object* v___y_762_; uint8_t v___y_763_; 
v___x_760_ = ((size_t)0ULL);
v___x_761_ = lean_usize_of_nat(v___x_757_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_Build_0__Lake_resolveDefaultPackageTarget_spec__0(v_ws_752_, v_pkg_753_, v_defaultTargets_754_, v___x_760_, v___x_761_, v___x_756_);
v___y_762_ = _res.v0;
v___y_763_ = _res.v1;
}
lean_dec_ref(v_defaultTargets_754_);
struct lean_results_1 _res = {v___y_762_, v___y_763_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Build_0__Lake_resolveDefaultPackageTarget___boxed(lean_object* v_ws_764_, lean_object* v_pkg_765_){
_start:
{
lean_object* v_res_766_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_Build_0__Lake_resolveDefaultPackageTarget(v_ws_764_, v_pkg_765_);
v_res_766_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_766_, 0, _res.v0);
}
lean_dec_ref(v_ws_764_);
return v_res_766_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Build_0__Lake_resolvePackageTarget(lean_object* v_ws_768_, lean_object* v_pkg_769_, lean_object* v_facet_770_){
_start:
{
uint8_t v___x_771_; 
v___x_771_ = l_Lean_Name_isAnonymous(v_facet_770_);
if (v___x_771_ == 0)
{
lean_object* v___x_772_; lean_object* v___x_773_; lean_object* v___x_774_; 
v___x_772_ = l_Lake_Package_keyword;
lean_inc(v_facet_770_);
v___x_773_ = l_Lean_Name_append(v___x_772_, v_facet_770_);
v___x_774_ = l_Lake_Workspace_findPackageFacetConfig_x3f(v___x_773_, v_ws_768_);
if (lean_obj_tag(v___x_774_) == 1)
{
lean_object* v_val_775_; lean_object* v___x_777_; uint8_t v_isShared_778_; uint8_t v_isSharedCheck_791_; 
lean_dec(v_facet_770_);
v_val_775_ = lean_ctor_get(v___x_774_, 0);
v_isSharedCheck_791_ = !lean_is_exclusive(v___x_774_);
if (v_isSharedCheck_791_ == 0)
{
v___x_777_ = v___x_774_;
v_isShared_778_ = v_isSharedCheck_791_;
goto v_resetjp_776_;
}
else
{
lean_inc(v_val_775_);
lean_dec(v___x_774_);
v___x_777_ = lean_box(0);
v_isShared_778_ = v_isSharedCheck_791_;
goto v_resetjp_776_;
}
v_resetjp_776_:
{
lean_object* v_keyName_779_; uint8_t v_buildable_780_; lean_object* v_format_781_; lean_object* v___x_783_; 
v_keyName_779_ = lean_ctor_get(v_pkg_769_, 2);
v_buildable_780_ = lean_ctor_get_uint8(v_val_775_, sizeof(void*)*4);
v_format_781_ = lean_ctor_get(v_val_775_, 3);
lean_inc_ref(v_format_781_);
lean_dec(v_val_775_);
lean_inc(v_keyName_779_);
if (v_isShared_778_ == 0)
{
lean_ctor_set(v___x_777_, 0, v_keyName_779_);
v___x_783_ = v___x_777_;
goto v_reusejp_782_;
}
else
{
lean_object* v_reuseFailAlloc_790_; 
v_reuseFailAlloc_790_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_790_, 0, v_keyName_779_);
v___x_783_ = v_reuseFailAlloc_790_;
goto v_reusejp_782_;
}
v_reusejp_782_:
{
lean_object* v___x_784_; lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v___x_787_; lean_object* v___x_788_; uint8_t v_tag_789_; 
v___x_784_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_784_, 0, v___x_783_);
lean_ctor_set(v___x_784_, 1, v___x_772_);
lean_ctor_set(v___x_784_, 2, v_pkg_769_);
lean_ctor_set(v___x_784_, 3, v___x_773_);
v___x_785_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_785_, 0, v___x_784_);
lean_ctor_set(v___x_785_, 1, v_format_781_);
lean_ctor_set_uint8(v___x_785_, sizeof(void*)*2, v_buildable_780_);
v___x_786_ = lean_unsigned_to_nat(1u);
v___x_787_ = lean_mk_empty_array_with_capacity(v___x_786_);
v___x_788_ = lean_array_push(v___x_787_, v___x_785_);
v_tag_789_ = 1;
struct lean_results_1 _res = {v___x_788_, v_tag_789_};
return _res;
}
}
}
else
{
lean_object* v___x_792_; lean_object* v___x_793_; uint8_t v_tag_794_; 
lean_dec(v___x_774_);
lean_dec(v___x_773_);
lean_dec_ref(v_pkg_769_);
v___x_792_ = ((lean_object*)(l___private_Lake_CLI_Build_0__Lake_resolvePackageTarget___closed__0));
v___x_793_ = lean_alloc_ctor(14, 2, 0);
lean_ctor_set(v___x_793_, 0, v___x_792_);
lean_ctor_set(v___x_793_, 1, v_facet_770_);
v_tag_794_ = 0;
struct lean_results_1 _res = {v___x_793_, v_tag_794_};
return _res;
}
}
else
{
lean_dec(v_facet_770_);
return l___private_Lake_CLI_Build_0__Lake_resolveDefaultPackageTarget(v_ws_768_, v_pkg_769_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Build_0__Lake_resolvePackageTarget___boxed(lean_object* v_ws_797_, lean_object* v_pkg_798_, lean_object* v_facet_799_){
_start:
{
lean_object* v_res_800_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_Build_0__Lake_resolvePackageTarget(v_ws_797_, v_pkg_798_, v_facet_799_);
v_res_800_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_800_, 0, _res.v0);
}
lean_dec_ref(v_ws_797_);
return v_res_800_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Build_0__Lake_resolveTargetInWorkspace(lean_object* v_ws_801_, lean_object* v_target_802_, lean_object* v_facet_803_){
_start:
{
lean_object* v___x_816_; 
v___x_816_ = l_Lake_Workspace_findTargetDecl_x3f(v_target_802_, v_ws_801_);
if (lean_obj_tag(v___x_816_) == 1)
{
lean_object* v_val_817_; lean_object* v_fst_818_; lean_object* v_snd_819_; 
v_val_817_ = lean_ctor_get(v___x_816_, 0);
lean_inc(v_val_817_);
lean_dec_ref_known(v___x_816_, 1);
v_fst_818_ = lean_ctor_get(v_val_817_, 0);
lean_inc(v_fst_818_);
v_snd_819_ = lean_ctor_get(v_val_817_, 1);
lean_inc(v_snd_819_);
lean_dec(v_val_817_);
return l___private_Lake_CLI_Build_0__Lake_resolveConfigDeclTarget(v_ws_801_, v_fst_818_, v_target_802_, v_snd_819_, v_facet_803_);
}
else
{
lean_object* v_packages_822_; lean_object* v___x_823_; size_t v_sz_824_; size_t v___x_825_; lean_object* v___x_826_; lean_object* v_fst_827_; 
lean_dec(v___x_816_);
v_packages_822_ = lean_ctor_get(v_ws_801_, 4);
v___x_823_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_parsePackageSpec_spec__0___closed__0));
v_sz_824_ = lean_array_size(v_packages_822_);
v___x_825_ = ((size_t)0ULL);
v___x_826_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_parsePackageSpec_spec__0(v_target_802_, v_packages_822_, v_sz_824_, v___x_825_, v___x_823_);
v_fst_827_ = lean_ctor_get(v___x_826_, 0);
lean_inc(v_fst_827_);
lean_dec_ref(v___x_826_);
if (!lean_is_scalar(v_fst_827_))
{
lean_object* v_val_828_; 
v_val_828_ = lean_ctor_get(v_fst_827_, 0);
lean_inc(v_val_828_);
lean_dec_ref_known(v_fst_827_, 1);
if (lean_obj_tag(v_val_828_) == 1)
{
lean_object* v_val_829_; 
lean_dec(v_target_802_);
v_val_829_ = lean_ctor_get(v_val_828_, 0);
lean_inc(v_val_829_);
lean_dec_ref_known(v_val_828_, 1);
return l___private_Lake_CLI_Build_0__Lake_resolvePackageTarget(v_ws_801_, v_val_829_, v_facet_803_);
}
else
{
lean_dec(v_val_828_);
goto v___jp_804_;
}
}
else
{
goto v___jp_804_;
}
}
v___jp_804_:
{
lean_object* v___x_805_; 
lean_inc(v_target_802_);
v___x_805_ = l_Lake_Workspace_findTargetModule_x3f(v_target_802_, v_ws_801_);
if (lean_obj_tag(v___x_805_) == 1)
{
lean_object* v_val_806_; lean_object* v___y_807_; uint8_t v___y_808_; 
lean_dec(v_target_802_);
v_val_806_ = lean_ctor_get(v___x_805_, 0);
lean_inc(v_val_806_);
lean_dec_ref_known(v___x_805_, 1);
{
struct lean_results_1 _res = l___private_Lake_CLI_Build_0__Lake_resolveModuleTarget(v_ws_801_, v_val_806_, v_facet_803_);
v___y_807_ = _res.v0;
v___y_808_ = _res.v1;
}
if (v___y_808_ == 0)
{
uint8_t v_tag_809_; 
v_tag_809_ = 0;
struct lean_results_1 _res = {v___y_807_, v_tag_809_};
return _res;
}
else
{
lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v___x_812_; uint8_t v_tag_813_; 
v___x_810_ = lean_unsigned_to_nat(1u);
v___x_811_ = lean_mk_empty_array_with_capacity(v___x_810_);
v___x_812_ = lean_array_push(v___x_811_, v___y_807_);
v_tag_813_ = 1;
struct lean_results_1 _res = {v___x_812_, v_tag_813_};
return _res;
}
}
else
{
lean_object* v___x_814_; uint8_t v_tag_815_; 
lean_dec(v___x_805_);
lean_dec(v_facet_803_);
v___x_814_ = lean_alloc_ctor(15, 1, 0);
lean_ctor_set(v___x_814_, 0, v_target_802_);
v_tag_815_ = 0;
struct lean_results_1 _res = {v___x_814_, v_tag_815_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Build_0__Lake_resolveTargetInWorkspace___boxed(lean_object* v_ws_832_, lean_object* v_target_833_, lean_object* v_facet_834_){
_start:
{
lean_object* v_res_835_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_Build_0__Lake_resolveTargetInWorkspace(v_ws_832_, v_target_833_, v_facet_834_);
v_res_835_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_835_, 0, _res.v0);
}
lean_dec_ref(v_ws_832_);
return v_res_835_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec_spec__0___redArg(){
_start:
{
lean_object* v___x_839_; 
v___x_839_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec_spec__0___redArg___closed__0));
return v___x_839_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec_spec__0___redArg___boxed(lean_object* v___dummy_840_){
_start:
{
lean_object* v_res_841_; 
v_res_841_ = l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec_spec__0___redArg();
return v_res_841_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec_spec__0___closed__0(void){
_start:
{
lean_object* v___x_842_; 
v___x_842_ = l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec_spec__0___redArg();
return v___x_842_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec_spec__0(lean_object* v_s_843_){
_start:
{
lean_object* v___x_844_; 
v___x_844_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec_spec__0___closed__0);
return v___x_844_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec_spec__0___boxed(lean_object* v_s_845_){
_start:
{
lean_object* v_res_846_; 
v_res_846_ = l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec_spec__0(v_s_845_);
lean_dec_ref(v_s_845_);
return v_res_846_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec_spec__1___redArg(lean_object* v_spec_847_, lean_object* v___x_848_, lean_object* v___x_849_, lean_object* v_a_850_, lean_object* v_b_851_){
_start:
{
lean_object* v_it_853_; lean_object* v_startInclusive_854_; lean_object* v_endExclusive_855_; 
if (!lean_is_scalar(v_a_850_))
{
lean_object* v_currPos_859_; lean_object* v_searcher_860_; lean_object* v___x_862_; uint8_t v_isShared_863_; uint8_t v_isSharedCheck_883_; 
v_currPos_859_ = lean_ctor_get(v_a_850_, 0);
v_searcher_860_ = lean_ctor_get(v_a_850_, 1);
v_isSharedCheck_883_ = !lean_is_exclusive(v_a_850_);
if (v_isSharedCheck_883_ == 0)
{
v___x_862_ = v_a_850_;
v_isShared_863_ = v_isSharedCheck_883_;
goto v_resetjp_861_;
}
else
{
lean_inc(v_searcher_860_);
lean_inc(v_currPos_859_);
lean_dec(v_a_850_);
v___x_862_ = lean_box(0);
v_isShared_863_ = v_isSharedCheck_883_;
goto v_resetjp_861_;
}
v_resetjp_861_:
{
uint8_t v_decide_864_; 
v_decide_864_ = lean_nat_dec_eq(v_searcher_860_, v___x_849_);
if (v_decide_864_ == 0)
{
uint32_t v___x_865_; uint32_t v___x_866_; uint8_t v___x_867_; 
v___x_865_ = 47;
v___x_866_ = lean_string_utf8_get_fast(v_spec_847_, v_searcher_860_);
v___x_867_ = lean_uint32_dec_eq(v___x_866_, v___x_865_);
if (v___x_867_ == 0)
{
lean_object* v___x_868_; lean_object* v___x_870_; 
v___x_868_ = lean_string_utf8_next_fast(v_spec_847_, v_searcher_860_);
lean_dec(v_searcher_860_);
if (v_isShared_863_ == 0)
{
lean_ctor_set(v___x_862_, 1, v___x_868_);
v___x_870_ = v___x_862_;
goto v_reusejp_869_;
}
else
{
lean_object* v_reuseFailAlloc_872_; 
v_reuseFailAlloc_872_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_872_, 0, v_currPos_859_);
lean_ctor_set(v_reuseFailAlloc_872_, 1, v___x_868_);
v___x_870_ = v_reuseFailAlloc_872_;
goto v_reusejp_869_;
}
v_reusejp_869_:
{
v_a_850_ = v___x_870_;
goto _start;
}
}
else
{
lean_object* v___x_873_; lean_object* v___x_874_; lean_object* v___x_875_; lean_object* v_slice_876_; lean_object* v_nextIt_878_; 
v___x_873_ = lean_string_utf8_next_fast(v_spec_847_, v_searcher_860_);
v___x_874_ = lean_nat_sub(v___x_873_, v_searcher_860_);
v___x_875_ = lean_nat_add(v_searcher_860_, v___x_874_);
lean_dec(v___x_874_);
v_slice_876_ = l_String_Slice_subslice_x21(v___x_848_, v_currPos_859_, v_searcher_860_);
lean_inc(v___x_875_);
if (v_isShared_863_ == 0)
{
lean_ctor_set(v___x_862_, 1, v___x_875_);
lean_ctor_set(v___x_862_, 0, v___x_875_);
v_nextIt_878_ = v___x_862_;
goto v_reusejp_877_;
}
else
{
lean_object* v_reuseFailAlloc_881_; 
v_reuseFailAlloc_881_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_881_, 0, v___x_875_);
lean_ctor_set(v_reuseFailAlloc_881_, 1, v___x_875_);
v_nextIt_878_ = v_reuseFailAlloc_881_;
goto v_reusejp_877_;
}
v_reusejp_877_:
{
lean_object* v_startInclusive_879_; lean_object* v_endExclusive_880_; 
v_startInclusive_879_ = lean_ctor_get(v_slice_876_, 0);
lean_inc(v_startInclusive_879_);
v_endExclusive_880_ = lean_ctor_get(v_slice_876_, 1);
lean_inc(v_endExclusive_880_);
lean_dec_ref(v_slice_876_);
v_it_853_ = v_nextIt_878_;
v_startInclusive_854_ = v_startInclusive_879_;
v_endExclusive_855_ = v_endExclusive_880_;
goto v___jp_852_;
}
}
}
else
{
lean_object* v___x_882_; 
lean_del_object(v___x_862_);
lean_dec(v_searcher_860_);
v___x_882_ = lean_box(1);
lean_inc(v___x_849_);
v_it_853_ = v___x_882_;
v_startInclusive_854_ = v_currPos_859_;
v_endExclusive_855_ = v___x_849_;
goto v___jp_852_;
}
}
}
else
{
lean_dec(v___x_849_);
lean_dec_ref(v_spec_847_);
return v_b_851_;
}
v___jp_852_:
{
lean_object* v___x_856_; lean_object* v___x_857_; 
lean_inc_ref(v_spec_847_);
v___x_856_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_856_, 0, v_spec_847_);
lean_ctor_set(v___x_856_, 1, v_startInclusive_854_);
lean_ctor_set(v___x_856_, 2, v_endExclusive_855_);
v___x_857_ = lean_array_push(v_b_851_, v___x_856_);
v_a_850_ = v_it_853_;
v_b_851_ = v___x_857_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec_spec__1___redArg___boxed(lean_object* v_spec_884_, lean_object* v___x_885_, lean_object* v___x_886_, lean_object* v_a_887_, lean_object* v_b_888_){
_start:
{
lean_object* v_res_889_; 
v_res_889_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec_spec__1___redArg(v_spec_884_, v___x_885_, v___x_886_, v_a_887_, v_b_888_);
lean_dec_ref(v___x_885_);
return v_res_889_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec(lean_object* v_ws_893_, lean_object* v_spec_894_, lean_object* v_facet_895_, uint8_t v_isMaybePath_896_, uint8_t v_explicit_897_){
_start:
{
lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; 
v___x_904_ = lean_unsigned_to_nat(0u);
v___x_905_ = lean_string_utf8_byte_size(v_spec_894_);
lean_inc_ref_n(v_spec_894_, 2);
v___x_906_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_906_, 0, v_spec_894_);
lean_ctor_set(v___x_906_, 1, v___x_904_);
lean_ctor_set(v___x_906_, 2, v___x_905_);
v___x_907_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec_spec__0___closed__0);
v___x_908_ = ((lean_object*)(l___private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec___closed__0));
v___x_909_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec_spec__1___redArg(v_spec_894_, v___x_906_, v___x_905_, v___x_907_, v___x_908_);
lean_dec_ref_known(v___x_906_, 3);
v___x_910_ = lean_array_to_list(v___x_909_);
if (lean_obj_tag(v___x_910_) == 1)
{
lean_object* v_tail_911_; 
v_tail_911_ = lean_ctor_get(v___x_910_, 1);
if (!lean_is_scalar(v_tail_911_))
{
lean_object* v_tail_932_; 
lean_inc_ref(v_tail_911_);
v_tail_932_ = lean_ctor_get(v_tail_911_, 1);
if (lean_obj_tag(v_tail_932_) == 0)
{
lean_object* v_head_933_; lean_object* v_head_934_; lean_object* v_str_935_; lean_object* v_startInclusive_936_; lean_object* v_endExclusive_937_; lean_object* v___x_938_; lean_object* v___y_939_; uint8_t v___y_940_; 
lean_dec_ref(v_spec_894_);
v_head_933_ = lean_ctor_get(v___x_910_, 0);
lean_inc(v_head_933_);
lean_dec_ref_known(v___x_910_, 2);
v_head_934_ = lean_ctor_get(v_tail_911_, 0);
lean_inc(v_head_934_);
lean_dec_ref_known(v_tail_911_, 2);
v_str_935_ = lean_ctor_get(v_head_933_, 0);
lean_inc_ref(v_str_935_);
v_startInclusive_936_ = lean_ctor_get(v_head_933_, 1);
lean_inc(v_startInclusive_936_);
v_endExclusive_937_ = lean_ctor_get(v_head_933_, 2);
lean_inc(v_endExclusive_937_);
lean_dec(v_head_933_);
v___x_938_ = lean_string_utf8_extract_fast(v_str_935_, v_startInclusive_936_, v_endExclusive_937_);
lean_dec(v_endExclusive_937_);
lean_dec(v_startInclusive_936_);
lean_dec_ref(v_str_935_);
{
struct lean_results_1 _res = l_Lake_parsePackageSpec(v_ws_893_, v___x_938_);
v___y_939_ = _res.v0;
v___y_940_ = _res.v1;
}
if (v___y_940_ == 0)
{
uint8_t v_tag_941_; 
lean_dec(v_head_934_);
lean_dec(v_facet_895_);
v_tag_941_ = 0;
struct lean_results_1 _res = {v___y_939_, v_tag_941_};
return _res;
}
else
{
lean_object* v_str_942_; lean_object* v_startInclusive_943_; lean_object* v_endExclusive_944_; lean_object* v___x_950_; uint8_t v___x_951_; 
v_str_942_ = lean_ctor_get(v_head_934_, 0);
lean_inc_ref(v_str_942_);
v_startInclusive_943_ = lean_ctor_get(v_head_934_, 1);
lean_inc(v_startInclusive_943_);
v_endExclusive_944_ = lean_ctor_get(v_head_934_, 2);
lean_inc(v_endExclusive_944_);
v___x_950_ = lean_nat_sub(v_endExclusive_944_, v_startInclusive_943_);
v___x_951_ = lean_nat_dec_eq(v___x_950_, v___x_904_);
if (v___x_951_ == 0)
{
lean_object* v___x_952_; uint8_t v___x_953_; 
v___x_952_ = lean_unsigned_to_nat(1u);
v___x_953_ = lean_nat_dec_le(v___x_952_, v___x_950_);
lean_dec(v___x_950_);
if (v___x_953_ == 0)
{
lean_dec(v_head_934_);
goto v___jp_945_;
}
else
{
lean_object* v___x_954_; uint8_t v___x_955_; 
v___x_954_ = ((lean_object*)(l___private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec___closed__1));
v___x_955_ = lean_string_memcmp(v_str_942_, v___x_954_, v_startInclusive_943_, v___x_904_, v___x_952_);
if (v___x_955_ == 0)
{
lean_dec(v_head_934_);
goto v___jp_945_;
}
else
{
lean_object* v___x_956_; lean_object* v___x_957_; lean_object* v___x_958_; lean_object* v___x_959_; lean_object* v___x_960_; 
v___x_956_ = l_String_Slice_Pos_nextn(v_head_934_, v___x_904_, v___x_952_);
lean_dec(v_head_934_);
v___x_957_ = lean_nat_add(v_startInclusive_943_, v___x_956_);
lean_dec(v___x_956_);
lean_dec(v_startInclusive_943_);
v___x_958_ = lean_string_utf8_extract_fast(v_str_942_, v___x_957_, v_endExclusive_944_);
lean_dec(v_endExclusive_944_);
lean_dec(v___x_957_);
lean_dec_ref(v_str_942_);
v___x_959_ = l_String_toName(v___x_958_);
lean_inc(v___x_959_);
v___x_960_ = l_Lake_Package_findTargetModule_x3f(v___x_959_, v___y_939_);
if (lean_obj_tag(v___x_960_) == 1)
{
lean_object* v_val_961_; lean_object* v___y_962_; uint8_t v___y_963_; 
lean_dec(v___x_959_);
v_val_961_ = lean_ctor_get(v___x_960_, 0);
lean_inc(v_val_961_);
lean_dec_ref_known(v___x_960_, 1);
{
struct lean_results_1 _res = l___private_Lake_CLI_Build_0__Lake_resolveModuleTarget(v_ws_893_, v_val_961_, v_facet_895_);
v___y_962_ = _res.v0;
v___y_963_ = _res.v1;
}
if (v___y_963_ == 0)
{
uint8_t v_tag_964_; 
v_tag_964_ = 0;
struct lean_results_1 _res = {v___y_962_, v_tag_964_};
return _res;
}
else
{
lean_object* v___x_965_; lean_object* v___x_966_; uint8_t v_tag_967_; 
v___x_965_ = lean_mk_empty_array_with_capacity(v___x_952_);
v___x_966_ = lean_array_push(v___x_965_, v___y_962_);
v_tag_967_ = 1;
struct lean_results_1 _res = {v___x_966_, v_tag_967_};
return _res;
}
}
else
{
lean_object* v___x_968_; uint8_t v_tag_969_; 
lean_dec(v___x_960_);
lean_dec(v_facet_895_);
v___x_968_ = lean_alloc_ctor(11, 1, 0);
lean_ctor_set(v___x_968_, 0, v___x_959_);
v_tag_969_ = 0;
struct lean_results_1 _res = {v___x_968_, v_tag_969_};
return _res;
}
}
}
}
else
{
lean_dec(v___x_950_);
lean_dec(v_endExclusive_944_);
lean_dec(v_startInclusive_943_);
lean_dec_ref(v_str_942_);
lean_dec(v_head_934_);
return l___private_Lake_CLI_Build_0__Lake_resolvePackageTarget(v_ws_893_, v___y_939_, v_facet_895_);
}
v___jp_945_:
{
lean_object* v___x_946_; lean_object* v___x_947_; 
v___x_946_ = lean_string_utf8_extract_fast(v_str_942_, v_startInclusive_943_, v_endExclusive_944_);
lean_dec(v_endExclusive_944_);
lean_dec(v_startInclusive_943_);
lean_dec_ref(v_str_942_);
v___x_947_ = l_Lake_stringToLegalOrSimpleName(v___x_946_);
return l___private_Lake_CLI_Build_0__Lake_resolveTargetInPackage(v_ws_893_, v___y_939_, v___x_947_, v_facet_895_);
}
}
}
else
{
lean_dec_ref_known(v_tail_911_, 2);
lean_dec_ref_known(v___x_910_, 2);
lean_dec(v_facet_895_);
goto v___jp_898_;
}
}
else
{
lean_object* v_head_912_; lean_object* v_str_913_; lean_object* v_startInclusive_914_; lean_object* v_endExclusive_915_; lean_object* v___x_916_; uint8_t v___x_917_; 
lean_dec_ref(v_spec_894_);
v_head_912_ = lean_ctor_get(v___x_910_, 0);
lean_inc(v_head_912_);
lean_dec_ref_known(v___x_910_, 2);
v_str_913_ = lean_ctor_get(v_head_912_, 0);
lean_inc_ref(v_str_913_);
v_startInclusive_914_ = lean_ctor_get(v_head_912_, 1);
lean_inc(v_startInclusive_914_);
v_endExclusive_915_ = lean_ctor_get(v_head_912_, 2);
lean_inc(v_endExclusive_915_);
lean_dec(v_head_912_);
v___x_916_ = lean_nat_sub(v_endExclusive_915_, v_startInclusive_914_);
v___x_917_ = lean_nat_dec_eq(v___x_916_, v___x_904_);
lean_dec(v___x_916_);
if (v___x_917_ == 0)
{
if (v_explicit_897_ == 0)
{
lean_object* v___x_918_; lean_object* v___x_919_; 
v___x_918_ = lean_string_utf8_extract_fast(v_str_913_, v_startInclusive_914_, v_endExclusive_915_);
lean_dec(v_endExclusive_915_);
lean_dec(v_startInclusive_914_);
lean_dec_ref(v_str_913_);
v___x_919_ = l_Lake_stringToLegalOrSimpleName(v___x_918_);
return l___private_Lake_CLI_Build_0__Lake_resolveTargetInWorkspace(v_ws_893_, v___x_919_, v_facet_895_);
}
else
{
lean_object* v___x_922_; lean_object* v___y_923_; uint8_t v___y_924_; 
v___x_922_ = lean_string_utf8_extract_fast(v_str_913_, v_startInclusive_914_, v_endExclusive_915_);
lean_dec(v_endExclusive_915_);
lean_dec(v_startInclusive_914_);
lean_dec_ref(v_str_913_);
{
struct lean_results_1 _res = l_Lake_parsePackageSpec(v_ws_893_, v___x_922_);
v___y_923_ = _res.v0;
v___y_924_ = _res.v1;
}
if (v___y_924_ == 0)
{
uint8_t v_tag_925_; 
lean_dec(v_facet_895_);
v_tag_925_ = 0;
struct lean_results_1 _res = {v___y_923_, v_tag_925_};
return _res;
}
else
{
return l___private_Lake_CLI_Build_0__Lake_resolvePackageTarget(v_ws_893_, v___y_923_, v_facet_895_);
}
}
}
else
{
lean_object* v_packages_928_; lean_object* v___x_929_; 
lean_dec(v_endExclusive_915_);
lean_dec(v_startInclusive_914_);
lean_dec_ref(v_str_913_);
v_packages_928_ = lean_ctor_get(v_ws_893_, 4);
v___x_929_ = lean_array_fget_borrowed(v_packages_928_, v___x_904_);
lean_inc(v___x_929_);
return l___private_Lake_CLI_Build_0__Lake_resolvePackageTarget(v_ws_893_, v___x_929_, v_facet_895_);
}
}
}
else
{
lean_dec(v___x_910_);
lean_dec(v_facet_895_);
goto v___jp_898_;
}
v___jp_898_:
{
if (v_isMaybePath_896_ == 0)
{
uint32_t v___x_899_; lean_object* v___x_900_; uint8_t v_tag_901_; 
v___x_899_ = 47;
v___x_900_ = lean_alloc_ctor(19, 1, 4);
lean_ctor_set(v___x_900_, 0, v_spec_894_);
lean_ctor_set_uint32(v___x_900_, sizeof(void*)*1, v___x_899_);
v_tag_901_ = 0;
struct lean_results_1 _res = {v___x_900_, v_tag_901_};
return _res;
}
else
{
lean_object* v___x_902_; uint8_t v_tag_903_; 
v___x_902_ = lean_alloc_ctor(12, 1, 0);
lean_ctor_set(v___x_902_, 0, v_spec_894_);
v_tag_903_ = 0;
struct lean_results_1 _res = {v___x_902_, v_tag_903_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec___boxed(lean_object* v_ws_972_, lean_object* v_spec_973_, lean_object* v_facet_974_, lean_object* v_isMaybePath_975_, lean_object* v_explicit_976_){
_start:
{
uint8_t v_isMaybePath_boxed_977_; uint8_t v_explicit_boxed_978_; lean_object* v_res_979_; 
v_isMaybePath_boxed_977_ = lean_unbox(v_isMaybePath_975_);
v_explicit_boxed_978_ = lean_unbox(v_explicit_976_);
{
struct lean_results_1 _res = l___private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec(v_ws_972_, v_spec_973_, v_facet_974_, v_isMaybePath_boxed_977_, v_explicit_boxed_978_);
v_res_979_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_979_, 0, _res.v0);
}
lean_dec_ref(v_ws_972_);
return v_res_979_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec_spec__1(lean_object* v_spec_980_, lean_object* v___x_981_, lean_object* v___x_982_, lean_object* v_inst_983_, lean_object* v_R_984_, lean_object* v_a_985_, lean_object* v_b_986_){
_start:
{
lean_object* v___x_987_; 
v___x_987_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec_spec__1___redArg(v_spec_980_, v___x_981_, v___x_982_, v_a_985_, v_b_986_);
return v___x_987_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec_spec__1___boxed(lean_object* v_spec_988_, lean_object* v___x_989_, lean_object* v___x_990_, lean_object* v_inst_991_, lean_object* v_R_992_, lean_object* v_a_993_, lean_object* v_b_994_){
_start:
{
lean_object* v_res_995_; 
v_res_995_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec_spec__1(v_spec_988_, v___x_989_, v___x_990_, v_inst_991_, v_R_992_, v_a_993_, v_b_994_);
lean_dec_ref(v___x_989_);
return v_res_995_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Build_0__Lake_resolveTargetBaseSpec(lean_object* v_ws_997_, lean_object* v_spec_998_, lean_object* v_facet_999_){
_start:
{
uint8_t v___y_1002_; uint8_t v___y_1003_; lean_object* v___x_1052_; lean_object* v___x_1053_; uint8_t v___x_1054_; 
v___x_1052_ = lean_string_utf8_byte_size(v_spec_998_);
v___x_1053_ = lean_unsigned_to_nat(1u);
v___x_1054_ = lean_nat_dec_le(v___x_1053_, v___x_1052_);
if (v___x_1054_ == 0)
{
goto v___jp_1030_;
}
else
{
lean_object* v___x_1055_; lean_object* v___x_1056_; uint8_t v___x_1057_; 
v___x_1055_ = ((lean_object*)(l___private_Lake_CLI_Build_0__Lake_resolveTargetBaseSpec___closed__0));
v___x_1056_ = lean_unsigned_to_nat(0u);
v___x_1057_ = lean_string_memcmp(v_spec_998_, v___x_1055_, v___x_1056_, v___x_1056_, v___x_1053_);
if (v___x_1057_ == 0)
{
goto v___jp_1030_;
}
else
{
lean_object* v___x_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; uint8_t v___x_1061_; lean_object* v___y_1062_; uint8_t v___y_1063_; 
lean_inc_ref(v_spec_998_);
v___x_1058_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1058_, 0, v_spec_998_);
lean_ctor_set(v___x_1058_, 1, v___x_1056_);
lean_ctor_set(v___x_1058_, 2, v___x_1052_);
v___x_1059_ = l_String_Slice_Pos_nextn(v___x_1058_, v___x_1056_, v___x_1053_);
lean_dec_ref_known(v___x_1058_, 3);
v___x_1060_ = lean_string_utf8_extract_fast(v_spec_998_, v___x_1059_, v___x_1052_);
lean_dec(v___x_1059_);
lean_dec_ref(v_spec_998_);
v___x_1061_ = 0;
{
struct lean_results_1 _res = l___private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec(v_ws_997_, v___x_1060_, v_facet_999_, v___x_1061_, v___x_1054_);
v___y_1062_ = _res.v0;
v___y_1063_ = _res.v1;
}
if (v___y_1063_ == 0)
{
uint8_t v_tag_1064_; 
v_tag_1064_ = 1;
struct lean_results_1 _res = {v___y_1062_, v_tag_1064_};
return _res;
}
else
{
uint8_t v_tag_1065_; 
v_tag_1065_ = 0;
struct lean_results_1 _res = {v___y_1062_, v_tag_1065_};
return _res;
}
}
}
v___jp_1001_:
{
lean_object* v___x_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; uint8_t v___x_1007_; 
lean_inc_ref(v_spec_998_);
v___x_1004_ = l_Lake_resolvePath(v_spec_998_);
v___x_1005_ = lean_string_utf8_byte_size(v___x_1004_);
v___x_1006_ = lean_unsigned_to_nat(0u);
v___x_1007_ = lean_nat_dec_eq(v___x_1005_, v___x_1006_);
if (v___x_1007_ == 0)
{
uint8_t v___x_1008_; 
v___x_1008_ = l_System_FilePath_isDir(v___x_1004_);
if (v___x_1008_ == 0)
{
lean_object* v___x_1009_; 
v___x_1009_ = l_Lake_Workspace_findModuleBySrc_x3f(v___x_1004_, v_ws_997_);
if (lean_obj_tag(v___x_1009_) == 1)
{
lean_object* v_val_1010_; lean_object* v___y_1011_; uint8_t v___y_1012_; 
lean_dec_ref(v_spec_998_);
v_val_1010_ = lean_ctor_get(v___x_1009_, 0);
lean_inc(v_val_1010_);
lean_dec_ref_known(v___x_1009_, 1);
{
struct lean_results_1 _res = l___private_Lake_CLI_Build_0__Lake_resolveModuleTarget(v_ws_997_, v_val_1010_, v_facet_999_);
v___y_1011_ = _res.v0;
v___y_1012_ = _res.v1;
}
if (v___y_1012_ == 0)
{
uint8_t v_tag_1013_; 
v_tag_1013_ = 1;
struct lean_results_1 _res = {v___y_1011_, v_tag_1013_};
return _res;
}
else
{
lean_object* v___x_1014_; lean_object* v___x_1015_; lean_object* v___x_1016_; uint8_t v_tag_1017_; 
v___x_1014_ = lean_unsigned_to_nat(1u);
v___x_1015_ = lean_mk_empty_array_with_capacity(v___x_1014_);
v___x_1016_ = lean_array_push(v___x_1015_, v___y_1011_);
v_tag_1017_ = 0;
struct lean_results_1 _res = {v___x_1016_, v_tag_1017_};
return _res;
}
}
else
{
lean_object* v___y_1018_; uint8_t v___y_1019_; 
lean_dec(v___x_1009_);
{
struct lean_results_1 _res = l___private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec(v_ws_997_, v_spec_998_, v_facet_999_, v___y_1002_, v___x_1008_);
v___y_1018_ = _res.v0;
v___y_1019_ = _res.v1;
}
if (v___y_1019_ == 0)
{
uint8_t v_tag_1020_; 
v_tag_1020_ = 1;
struct lean_results_1 _res = {v___y_1018_, v_tag_1020_};
return _res;
}
else
{
uint8_t v_tag_1021_; 
v_tag_1021_ = 0;
struct lean_results_1 _res = {v___y_1018_, v_tag_1021_};
return _res;
}
}
}
else
{
lean_object* v___y_1022_; uint8_t v___y_1023_; 
lean_dec_ref(v___x_1004_);
{
struct lean_results_1 _res = l___private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec(v_ws_997_, v_spec_998_, v_facet_999_, v___y_1003_, v___y_1003_);
v___y_1022_ = _res.v0;
v___y_1023_ = _res.v1;
}
if (v___y_1023_ == 0)
{
uint8_t v_tag_1024_; 
v_tag_1024_ = 1;
struct lean_results_1 _res = {v___y_1022_, v_tag_1024_};
return _res;
}
else
{
uint8_t v_tag_1025_; 
v_tag_1025_ = 0;
struct lean_results_1 _res = {v___y_1022_, v_tag_1025_};
return _res;
}
}
}
else
{
lean_object* v___y_1026_; uint8_t v___y_1027_; 
lean_dec_ref(v___x_1004_);
{
struct lean_results_1 _res = l___private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec(v_ws_997_, v_spec_998_, v_facet_999_, v___y_1002_, v___y_1003_);
v___y_1026_ = _res.v0;
v___y_1027_ = _res.v1;
}
if (v___y_1027_ == 0)
{
uint8_t v_tag_1028_; 
v_tag_1028_ = 1;
struct lean_results_1 _res = {v___y_1026_, v_tag_1028_};
return _res;
}
else
{
uint8_t v_tag_1029_; 
v_tag_1029_ = 0;
struct lean_results_1 _res = {v___y_1026_, v_tag_1029_};
return _res;
}
}
}
v___jp_1030_:
{
uint8_t v___x_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; uint8_t v___x_1034_; 
v___x_1031_ = 1;
v___x_1032_ = lean_string_utf8_byte_size(v_spec_998_);
v___x_1033_ = lean_unsigned_to_nat(1u);
v___x_1034_ = lean_nat_dec_le(v___x_1033_, v___x_1032_);
if (v___x_1034_ == 0)
{
v___y_1002_ = v___x_1031_;
v___y_1003_ = v___x_1034_;
goto v___jp_1001_;
}
else
{
lean_object* v___x_1035_; lean_object* v___x_1036_; uint8_t v___x_1037_; 
v___x_1035_ = ((lean_object*)(l___private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec___closed__1));
v___x_1036_ = lean_unsigned_to_nat(0u);
v___x_1037_ = lean_string_memcmp(v_spec_998_, v___x_1035_, v___x_1036_, v___x_1036_, v___x_1033_);
if (v___x_1037_ == 0)
{
v___y_1002_ = v___x_1031_;
v___y_1003_ = v___x_1037_;
goto v___jp_1001_;
}
else
{
lean_object* v___x_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v_mod_1041_; lean_object* v___x_1042_; 
lean_inc_ref(v_spec_998_);
v___x_1038_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1038_, 0, v_spec_998_);
lean_ctor_set(v___x_1038_, 1, v___x_1036_);
lean_ctor_set(v___x_1038_, 2, v___x_1032_);
v___x_1039_ = l_String_Slice_Pos_nextn(v___x_1038_, v___x_1036_, v___x_1033_);
lean_dec_ref_known(v___x_1038_, 3);
v___x_1040_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1040_, 0, v_spec_998_);
lean_ctor_set(v___x_1040_, 1, v___x_1039_);
lean_ctor_set(v___x_1040_, 2, v___x_1032_);
v_mod_1041_ = l_String_Slice_toName(v___x_1040_);
lean_dec_ref_known(v___x_1040_, 3);
lean_inc(v_mod_1041_);
v___x_1042_ = l_Lake_Workspace_findTargetModule_x3f(v_mod_1041_, v_ws_997_);
if (lean_obj_tag(v___x_1042_) == 1)
{
lean_object* v_val_1043_; lean_object* v___y_1044_; uint8_t v___y_1045_; 
lean_dec(v_mod_1041_);
v_val_1043_ = lean_ctor_get(v___x_1042_, 0);
lean_inc(v_val_1043_);
lean_dec_ref_known(v___x_1042_, 1);
{
struct lean_results_1 _res = l___private_Lake_CLI_Build_0__Lake_resolveModuleTarget(v_ws_997_, v_val_1043_, v_facet_999_);
v___y_1044_ = _res.v0;
v___y_1045_ = _res.v1;
}
if (v___y_1045_ == 0)
{
uint8_t v_tag_1046_; 
v_tag_1046_ = 1;
struct lean_results_1 _res = {v___y_1044_, v_tag_1046_};
return _res;
}
else
{
lean_object* v___x_1047_; lean_object* v___x_1048_; uint8_t v_tag_1049_; 
v___x_1047_ = lean_mk_empty_array_with_capacity(v___x_1033_);
v___x_1048_ = lean_array_push(v___x_1047_, v___y_1044_);
v_tag_1049_ = 0;
struct lean_results_1 _res = {v___x_1048_, v_tag_1049_};
return _res;
}
}
else
{
lean_object* v___x_1050_; uint8_t v_tag_1051_; 
lean_dec(v___x_1042_);
lean_dec(v_facet_999_);
v___x_1050_ = lean_alloc_ctor(11, 1, 0);
lean_ctor_set(v___x_1050_, 0, v_mod_1041_);
v_tag_1051_ = 1;
struct lean_results_1 _res = {v___x_1050_, v_tag_1051_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Build_0__Lake_resolveTargetBaseSpec___boxed(lean_object* v_ws_1066_, lean_object* v_spec_1067_, lean_object* v_facet_1068_, lean_object* v_a_1069_){
_start:
{
lean_object* v_res_1070_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_Build_0__Lake_resolveTargetBaseSpec(v_ws_1066_, v_spec_1067_, v_facet_1068_);
v_res_1070_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1070_, 0, _res.v0);
}
lean_dec_ref(v_ws_1066_);
return v_res_1070_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_parseExeTargetSpec(lean_object* v_ws_1071_, lean_object* v_spec_1072_){
_start:
{
lean_object* v___x_1080_; lean_object* v___x_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; 
v___x_1080_ = lean_unsigned_to_nat(0u);
v___x_1081_ = lean_string_utf8_byte_size(v_spec_1072_);
lean_inc_ref_n(v_spec_1072_, 2);
v___x_1082_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1082_, 0, v_spec_1072_);
lean_ctor_set(v___x_1082_, 1, v___x_1080_);
lean_ctor_set(v___x_1082_, 2, v___x_1081_);
v___x_1083_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec_spec__0___closed__0);
v___x_1084_ = ((lean_object*)(l___private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec___closed__0));
v___x_1085_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec_spec__1___redArg(v_spec_1072_, v___x_1082_, v___x_1081_, v___x_1083_, v___x_1084_);
lean_dec_ref_known(v___x_1082_, 3);
v___x_1086_ = lean_array_to_list(v___x_1085_);
if (lean_obj_tag(v___x_1086_) == 1)
{
lean_object* v_tail_1087_; 
v_tail_1087_ = lean_ctor_get(v___x_1086_, 1);
if (!lean_is_scalar(v_tail_1087_))
{
lean_object* v_head_1099_; lean_object* v_head_1100_; lean_object* v_tail_1101_; lean_object* v_str_1103_; lean_object* v_startInclusive_1104_; lean_object* v_endExclusive_1105_; 
lean_inc_ref(v_tail_1087_);
v_head_1099_ = lean_ctor_get(v___x_1086_, 0);
lean_inc(v_head_1099_);
lean_dec_ref_known(v___x_1086_, 2);
v_head_1100_ = lean_ctor_get(v_tail_1087_, 0);
lean_inc(v_head_1100_);
v_tail_1101_ = lean_ctor_get(v_tail_1087_, 1);
lean_inc(v_tail_1101_);
lean_dec_ref_known(v_tail_1087_, 2);
if (lean_obj_tag(v_tail_1101_) == 0)
{
lean_object* v_str_1130_; lean_object* v_startInclusive_1131_; lean_object* v_endExclusive_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; uint8_t v___x_1135_; 
v_str_1130_ = lean_ctor_get(v_head_1099_, 0);
lean_inc_ref(v_str_1130_);
v_startInclusive_1131_ = lean_ctor_get(v_head_1099_, 1);
lean_inc(v_startInclusive_1131_);
v_endExclusive_1132_ = lean_ctor_get(v_head_1099_, 2);
lean_inc(v_endExclusive_1132_);
v___x_1133_ = lean_unsigned_to_nat(1u);
v___x_1134_ = lean_nat_sub(v_endExclusive_1132_, v_startInclusive_1131_);
v___x_1135_ = lean_nat_dec_le(v___x_1133_, v___x_1134_);
lean_dec(v___x_1134_);
if (v___x_1135_ == 0)
{
lean_dec(v_head_1099_);
v_str_1103_ = v_str_1130_;
v_startInclusive_1104_ = v_startInclusive_1131_;
v_endExclusive_1105_ = v_endExclusive_1132_;
goto v___jp_1102_;
}
else
{
lean_object* v___x_1136_; uint8_t v___x_1137_; 
v___x_1136_ = ((lean_object*)(l___private_Lake_CLI_Build_0__Lake_resolveTargetBaseSpec___closed__0));
v___x_1137_ = lean_string_memcmp(v_str_1130_, v___x_1136_, v_startInclusive_1131_, v___x_1080_, v___x_1133_);
if (v___x_1137_ == 0)
{
lean_dec(v_head_1099_);
v_str_1103_ = v_str_1130_;
v_startInclusive_1104_ = v_startInclusive_1131_;
v_endExclusive_1105_ = v_endExclusive_1132_;
goto v___jp_1102_;
}
else
{
lean_object* v___x_1138_; lean_object* v___x_1139_; 
v___x_1138_ = l_String_Slice_Pos_nextn(v_head_1099_, v___x_1080_, v___x_1133_);
lean_dec(v_head_1099_);
v___x_1139_ = lean_nat_add(v_startInclusive_1131_, v___x_1138_);
lean_dec(v___x_1138_);
lean_dec(v_startInclusive_1131_);
v_str_1103_ = v_str_1130_;
v_startInclusive_1104_ = v___x_1139_;
v_endExclusive_1105_ = v_endExclusive_1132_;
goto v___jp_1102_;
}
}
}
else
{
lean_dec(v_tail_1101_);
lean_dec(v_head_1100_);
lean_dec(v_head_1099_);
goto v___jp_1076_;
}
v___jp_1102_:
{
lean_object* v___x_1106_; lean_object* v___y_1107_; uint8_t v___y_1108_; 
v___x_1106_ = lean_string_utf8_extract_fast(v_str_1103_, v_startInclusive_1104_, v_endExclusive_1105_);
lean_dec(v_endExclusive_1105_);
lean_dec(v_startInclusive_1104_);
lean_dec_ref(v_str_1103_);
{
struct lean_results_1 _res = l_Lake_parsePackageSpec(v_ws_1071_, v___x_1106_);
v___y_1107_ = _res.v0;
v___y_1108_ = _res.v1;
}
if (v___y_1108_ == 0)
{
uint8_t v_tag_1109_; 
lean_dec(v_head_1100_);
lean_dec_ref(v_spec_1072_);
v_tag_1109_ = 0;
struct lean_results_1 _res = {v___y_1107_, v_tag_1109_};
return _res;
}
else
{
lean_object* v_str_1110_; lean_object* v_startInclusive_1111_; lean_object* v_endExclusive_1112_; lean_object* v___x_1114_; uint8_t v_isShared_1115_; uint8_t v_isSharedCheck_1129_; 
v_str_1110_ = lean_ctor_get(v_head_1100_, 0);
v_startInclusive_1111_ = lean_ctor_get(v_head_1100_, 1);
v_endExclusive_1112_ = lean_ctor_get(v_head_1100_, 2);
v_isSharedCheck_1129_ = !lean_is_exclusive(v_head_1100_);
if (v_isSharedCheck_1129_ == 0)
{
v___x_1114_ = v_head_1100_;
v_isShared_1115_ = v_isSharedCheck_1129_;
goto v_resetjp_1113_;
}
else
{
lean_inc(v_endExclusive_1112_);
lean_inc(v_startInclusive_1111_);
lean_inc(v_str_1110_);
lean_dec(v_head_1100_);
v___x_1114_ = lean_box(0);
v_isShared_1115_ = v_isSharedCheck_1129_;
goto v_resetjp_1113_;
}
v_resetjp_1113_:
{
lean_object* v___x_1116_; lean_object* v___x_1117_; lean_object* v___x_1118_; 
v___x_1116_ = lean_string_utf8_extract_fast(v_str_1110_, v_startInclusive_1111_, v_endExclusive_1112_);
lean_dec(v_endExclusive_1112_);
lean_dec(v_startInclusive_1111_);
lean_dec_ref(v_str_1110_);
v___x_1117_ = l_Lake_stringToLegalOrSimpleName(v___x_1116_);
v___x_1118_ = l_Lake_Package_findTargetDecl_x3f(v___x_1117_, v___y_1107_);
lean_dec(v___x_1117_);
if (!lean_is_scalar(v___x_1118_))
{
lean_object* v_val_1119_; lean_object* v_name_1120_; lean_object* v_kind_1121_; lean_object* v_config_1122_; lean_object* v___x_1123_; uint8_t v___x_1124_; 
v_val_1119_ = lean_ctor_get(v___x_1118_, 0);
lean_inc(v_val_1119_);
lean_dec_ref_known(v___x_1118_, 1);
v_name_1120_ = lean_ctor_get(v_val_1119_, 1);
lean_inc(v_name_1120_);
v_kind_1121_ = lean_ctor_get(v_val_1119_, 2);
lean_inc(v_kind_1121_);
v_config_1122_ = lean_ctor_get(v_val_1119_, 3);
lean_inc(v_config_1122_);
lean_dec(v_val_1119_);
v___x_1123_ = l_Lake_LeanExe_keyword;
v___x_1124_ = lean_name_eq(v_kind_1121_, v___x_1123_);
lean_dec(v_kind_1121_);
if (v___x_1124_ == 0)
{
lean_dec(v_config_1122_);
lean_dec(v_name_1120_);
lean_del_object(v___x_1114_);
lean_dec(v___y_1107_);
goto v___jp_1073_;
}
else
{
lean_object* v___x_1126_; 
lean_dec_ref(v_spec_1072_);
if (v_isShared_1115_ == 0)
{
lean_ctor_set(v___x_1114_, 2, v_config_1122_);
lean_ctor_set(v___x_1114_, 1, v_name_1120_);
lean_ctor_set(v___x_1114_, 0, v___y_1107_);
v___x_1126_ = v___x_1114_;
goto v_reusejp_1125_;
}
else
{
lean_object* v_reuseFailAlloc_1128_; 
v_reuseFailAlloc_1128_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1128_, 0, v___y_1107_);
lean_ctor_set(v_reuseFailAlloc_1128_, 1, v_name_1120_);
lean_ctor_set(v_reuseFailAlloc_1128_, 2, v_config_1122_);
v___x_1126_ = v_reuseFailAlloc_1128_;
goto v_reusejp_1125_;
}
v_reusejp_1125_:
{
uint8_t v_tag_1127_; 
v_tag_1127_ = 1;
struct lean_results_1 _res = {v___x_1126_, v_tag_1127_};
return _res;
}
}
}
else
{
lean_del_object(v___x_1114_);
lean_dec(v___y_1107_);
goto v___jp_1073_;
}
}
}
}
}
else
{
lean_object* v_head_1088_; lean_object* v_str_1089_; lean_object* v_startInclusive_1090_; lean_object* v_endExclusive_1091_; lean_object* v___x_1092_; lean_object* v_targetName_1093_; lean_object* v___x_1094_; 
v_head_1088_ = lean_ctor_get(v___x_1086_, 0);
lean_inc(v_head_1088_);
lean_dec_ref_known(v___x_1086_, 2);
v_str_1089_ = lean_ctor_get(v_head_1088_, 0);
lean_inc_ref(v_str_1089_);
v_startInclusive_1090_ = lean_ctor_get(v_head_1088_, 1);
lean_inc(v_startInclusive_1090_);
v_endExclusive_1091_ = lean_ctor_get(v_head_1088_, 2);
lean_inc(v_endExclusive_1091_);
lean_dec(v_head_1088_);
v___x_1092_ = lean_string_utf8_extract_fast(v_str_1089_, v_startInclusive_1090_, v_endExclusive_1091_);
lean_dec(v_endExclusive_1091_);
lean_dec(v_startInclusive_1090_);
lean_dec_ref(v_str_1089_);
v_targetName_1093_ = l_Lake_stringToLegalOrSimpleName(v___x_1092_);
v___x_1094_ = l_Lake_Workspace_findLeanExe_x3f(v_targetName_1093_, v_ws_1071_);
lean_dec(v_targetName_1093_);
if (!lean_is_scalar(v___x_1094_))
{
lean_object* v_val_1097_; uint8_t v_tag_1098_; 
lean_dec_ref(v_spec_1072_);
v_val_1097_ = lean_ctor_get(v___x_1094_, 0);
lean_inc(v_val_1097_);
lean_dec_ref_known(v___x_1094_, 1);
v_tag_1098_ = 1;
struct lean_results_1 _res = {v_val_1097_, v_tag_1098_};
return _res;
}
else
{
lean_object* v___x_1095_; uint8_t v_tag_1096_; 
v___x_1095_ = lean_alloc_ctor(21, 1, 0);
lean_ctor_set(v___x_1095_, 0, v_spec_1072_);
v_tag_1096_ = 0;
struct lean_results_1 _res = {v___x_1095_, v_tag_1096_};
return _res;
}
}
}
else
{
lean_dec(v___x_1086_);
goto v___jp_1076_;
}
v___jp_1073_:
{
lean_object* v___x_1074_; uint8_t v_tag_1075_; 
v___x_1074_ = lean_alloc_ctor(21, 1, 0);
lean_ctor_set(v___x_1074_, 0, v_spec_1072_);
v_tag_1075_ = 0;
struct lean_results_1 _res = {v___x_1074_, v_tag_1075_};
return _res;
}
v___jp_1076_:
{
uint32_t v___x_1077_; lean_object* v___x_1078_; uint8_t v_tag_1079_; 
v___x_1077_ = 47;
v___x_1078_ = lean_alloc_ctor(19, 1, 4);
lean_ctor_set(v___x_1078_, 0, v_spec_1072_);
lean_ctor_set_uint32(v___x_1078_, sizeof(void*)*1, v___x_1077_);
v_tag_1079_ = 0;
struct lean_results_1 _res = {v___x_1078_, v_tag_1079_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_parseExeTargetSpec___boxed(lean_object* v_ws_1140_, lean_object* v_spec_1141_){
_start:
{
lean_object* v_res_1142_; 
{
struct lean_results_1 _res = l_Lake_parseExeTargetSpec(v_ws_1140_, v_spec_1141_);
v_res_1142_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1142_, 0, _res.v0);
}
lean_dec_ref(v_ws_1140_);
return v_res_1142_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_parseTargetSpec_spec__0___redArg(){
_start:
{
lean_object* v___x_1144_; 
v___x_1144_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_Build_0__Lake_resolveTargetLikeSpec_spec__0___redArg___closed__0));
return v___x_1144_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_parseTargetSpec_spec__0___redArg___boxed(lean_object* v___dummy_1145_){
_start:
{
lean_object* v_res_1146_; 
v_res_1146_ = l_String_Slice_splitToSubslice___at___00Lake_parseTargetSpec_spec__0___redArg();
return v_res_1146_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00Lake_parseTargetSpec_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1147_; 
v___x_1147_ = l_String_Slice_splitToSubslice___at___00Lake_parseTargetSpec_spec__0___redArg();
return v___x_1147_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_parseTargetSpec_spec__0(lean_object* v_s_1148_){
_start:
{
lean_object* v___x_1149_; 
v___x_1149_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00Lake_parseTargetSpec_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00Lake_parseTargetSpec_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00Lake_parseTargetSpec_spec__0___closed__0);
return v___x_1149_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_parseTargetSpec_spec__0___boxed(lean_object* v_s_1150_){
_start:
{
lean_object* v_res_1151_; 
v_res_1151_ = l_String_Slice_splitToSubslice___at___00Lake_parseTargetSpec_spec__0(v_s_1150_);
lean_dec_ref(v_s_1150_);
return v_res_1151_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_parseTargetSpec_spec__1___redArg(lean_object* v_spec_1152_, lean_object* v___x_1153_, lean_object* v___x_1154_, lean_object* v_a_1155_, lean_object* v_b_1156_){
_start:
{
lean_object* v_it_1158_; lean_object* v_startInclusive_1159_; lean_object* v_endExclusive_1160_; 
if (!lean_is_scalar(v_a_1155_))
{
lean_object* v_currPos_1165_; lean_object* v_searcher_1166_; lean_object* v___x_1168_; uint8_t v_isShared_1169_; uint8_t v_isSharedCheck_1189_; 
v_currPos_1165_ = lean_ctor_get(v_a_1155_, 0);
v_searcher_1166_ = lean_ctor_get(v_a_1155_, 1);
v_isSharedCheck_1189_ = !lean_is_exclusive(v_a_1155_);
if (v_isSharedCheck_1189_ == 0)
{
v___x_1168_ = v_a_1155_;
v_isShared_1169_ = v_isSharedCheck_1189_;
goto v_resetjp_1167_;
}
else
{
lean_inc(v_searcher_1166_);
lean_inc(v_currPos_1165_);
lean_dec(v_a_1155_);
v___x_1168_ = lean_box(0);
v_isShared_1169_ = v_isSharedCheck_1189_;
goto v_resetjp_1167_;
}
v_resetjp_1167_:
{
uint8_t v_decide_1170_; 
v_decide_1170_ = lean_nat_dec_eq(v_searcher_1166_, v___x_1154_);
if (v_decide_1170_ == 0)
{
uint32_t v___x_1171_; uint32_t v___x_1172_; uint8_t v___x_1173_; 
v___x_1171_ = 58;
v___x_1172_ = lean_string_utf8_get_fast(v_spec_1152_, v_searcher_1166_);
v___x_1173_ = lean_uint32_dec_eq(v___x_1172_, v___x_1171_);
if (v___x_1173_ == 0)
{
lean_object* v___x_1174_; lean_object* v___x_1176_; 
v___x_1174_ = lean_string_utf8_next_fast(v_spec_1152_, v_searcher_1166_);
lean_dec(v_searcher_1166_);
if (v_isShared_1169_ == 0)
{
lean_ctor_set(v___x_1168_, 1, v___x_1174_);
v___x_1176_ = v___x_1168_;
goto v_reusejp_1175_;
}
else
{
lean_object* v_reuseFailAlloc_1178_; 
v_reuseFailAlloc_1178_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1178_, 0, v_currPos_1165_);
lean_ctor_set(v_reuseFailAlloc_1178_, 1, v___x_1174_);
v___x_1176_ = v_reuseFailAlloc_1178_;
goto v_reusejp_1175_;
}
v_reusejp_1175_:
{
v_a_1155_ = v___x_1176_;
goto _start;
}
}
else
{
lean_object* v___x_1179_; lean_object* v___x_1180_; lean_object* v___x_1181_; lean_object* v_slice_1182_; lean_object* v_nextIt_1184_; 
v___x_1179_ = lean_string_utf8_next_fast(v_spec_1152_, v_searcher_1166_);
v___x_1180_ = lean_nat_sub(v___x_1179_, v_searcher_1166_);
v___x_1181_ = lean_nat_add(v_searcher_1166_, v___x_1180_);
lean_dec(v___x_1180_);
v_slice_1182_ = l_String_Slice_subslice_x21(v___x_1153_, v_currPos_1165_, v_searcher_1166_);
lean_inc(v___x_1181_);
if (v_isShared_1169_ == 0)
{
lean_ctor_set(v___x_1168_, 1, v___x_1181_);
lean_ctor_set(v___x_1168_, 0, v___x_1181_);
v_nextIt_1184_ = v___x_1168_;
goto v_reusejp_1183_;
}
else
{
lean_object* v_reuseFailAlloc_1187_; 
v_reuseFailAlloc_1187_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1187_, 0, v___x_1181_);
lean_ctor_set(v_reuseFailAlloc_1187_, 1, v___x_1181_);
v_nextIt_1184_ = v_reuseFailAlloc_1187_;
goto v_reusejp_1183_;
}
v_reusejp_1183_:
{
lean_object* v_startInclusive_1185_; lean_object* v_endExclusive_1186_; 
v_startInclusive_1185_ = lean_ctor_get(v_slice_1182_, 0);
lean_inc(v_startInclusive_1185_);
v_endExclusive_1186_ = lean_ctor_get(v_slice_1182_, 1);
lean_inc(v_endExclusive_1186_);
lean_dec_ref(v_slice_1182_);
v_it_1158_ = v_nextIt_1184_;
v_startInclusive_1159_ = v_startInclusive_1185_;
v_endExclusive_1160_ = v_endExclusive_1186_;
goto v___jp_1157_;
}
}
}
else
{
lean_object* v___x_1188_; 
lean_del_object(v___x_1168_);
lean_dec(v_searcher_1166_);
v___x_1188_ = lean_box(1);
lean_inc(v___x_1154_);
v_it_1158_ = v___x_1188_;
v_startInclusive_1159_ = v_currPos_1165_;
v_endExclusive_1160_ = v___x_1154_;
goto v___jp_1157_;
}
}
}
else
{
lean_dec(v___x_1154_);
lean_dec_ref(v_spec_1152_);
return v_b_1156_;
}
v___jp_1157_:
{
lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; 
lean_inc_ref(v_spec_1152_);
v___x_1161_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1161_, 0, v_spec_1152_);
lean_ctor_set(v___x_1161_, 1, v_startInclusive_1159_);
lean_ctor_set(v___x_1161_, 2, v_endExclusive_1160_);
v___x_1162_ = l_String_Slice_toString(v___x_1161_);
lean_dec_ref_known(v___x_1161_, 3);
v___x_1163_ = lean_array_push(v_b_1156_, v___x_1162_);
v_a_1155_ = v_it_1158_;
v_b_1156_ = v___x_1163_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_parseTargetSpec_spec__1___redArg___boxed(lean_object* v_spec_1190_, lean_object* v___x_1191_, lean_object* v___x_1192_, lean_object* v_a_1193_, lean_object* v_b_1194_){
_start:
{
lean_object* v_res_1195_; 
v_res_1195_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_parseTargetSpec_spec__1___redArg(v_spec_1190_, v___x_1191_, v___x_1192_, v_a_1193_, v_b_1194_);
lean_dec_ref(v___x_1191_);
return v_res_1195_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_parseTargetSpec(lean_object* v_ws_1198_, lean_object* v_spec_1199_){
_start:
{
lean_object* v___x_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; lean_object* v___x_1211_; 
v___x_1205_ = lean_unsigned_to_nat(0u);
v___x_1206_ = lean_string_utf8_byte_size(v_spec_1199_);
lean_inc_ref_n(v_spec_1199_, 2);
v___x_1207_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1207_, 0, v_spec_1199_);
lean_ctor_set(v___x_1207_, 1, v___x_1205_);
lean_ctor_set(v___x_1207_, 2, v___x_1206_);
v___x_1208_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00Lake_parseTargetSpec_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00Lake_parseTargetSpec_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00Lake_parseTargetSpec_spec__0___closed__0);
v___x_1209_ = ((lean_object*)(l_Lake_parseTargetSpec___closed__0));
v___x_1210_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_parseTargetSpec_spec__1___redArg(v_spec_1199_, v___x_1207_, v___x_1206_, v___x_1208_, v___x_1209_);
lean_dec_ref_known(v___x_1207_, 3);
v___x_1211_ = lean_array_to_list(v___x_1210_);
if (lean_obj_tag(v___x_1211_) == 1)
{
lean_object* v_tail_1212_; 
v_tail_1212_ = lean_ctor_get(v___x_1211_, 1);
if (!lean_is_scalar(v_tail_1212_))
{
lean_object* v_tail_1217_; 
lean_inc_ref(v_tail_1212_);
v_tail_1217_ = lean_ctor_get(v_tail_1212_, 1);
if (lean_obj_tag(v_tail_1217_) == 0)
{
lean_object* v_head_1218_; lean_object* v_head_1219_; lean_object* v___x_1220_; 
lean_dec_ref(v_spec_1199_);
v_head_1218_ = lean_ctor_get(v___x_1211_, 0);
lean_inc(v_head_1218_);
lean_dec_ref_known(v___x_1211_, 2);
v_head_1219_ = lean_ctor_get(v_tail_1212_, 0);
lean_inc(v_head_1219_);
lean_dec_ref_known(v_tail_1212_, 2);
v___x_1220_ = l_String_toName(v_head_1219_);
return l___private_Lake_CLI_Build_0__Lake_resolveTargetBaseSpec(v_ws_1198_, v_head_1218_, v___x_1220_);
}
else
{
lean_dec_ref_known(v_tail_1212_, 2);
lean_dec_ref_known(v___x_1211_, 2);
goto v___jp_1201_;
}
}
else
{
lean_object* v_head_1213_; lean_object* v___x_1214_; 
lean_dec_ref(v_spec_1199_);
v_head_1213_ = lean_ctor_get(v___x_1211_, 0);
lean_inc(v_head_1213_);
lean_dec_ref_known(v___x_1211_, 2);
v___x_1214_ = lean_box(0);
return l___private_Lake_CLI_Build_0__Lake_resolveTargetBaseSpec(v_ws_1198_, v_head_1213_, v___x_1214_);
}
}
else
{
lean_dec(v___x_1211_);
goto v___jp_1201_;
}
v___jp_1201_:
{
uint32_t v___x_1202_; lean_object* v___x_1203_; uint8_t v_tag_1204_; 
v___x_1202_ = 58;
v___x_1203_ = lean_alloc_ctor(19, 1, 4);
lean_ctor_set(v___x_1203_, 0, v_spec_1199_);
lean_ctor_set_uint32(v___x_1203_, sizeof(void*)*1, v___x_1202_);
v_tag_1204_ = 1;
struct lean_results_1 _res = {v___x_1203_, v_tag_1204_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_parseTargetSpec___boxed(lean_object* v_ws_1223_, lean_object* v_spec_1224_, lean_object* v_a_1225_){
_start:
{
lean_object* v_res_1226_; 
{
struct lean_results_1 _res = l_Lake_parseTargetSpec(v_ws_1223_, v_spec_1224_);
v_res_1226_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1226_, 0, _res.v0);
}
lean_dec_ref(v_ws_1223_);
return v_res_1226_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_parseTargetSpec_spec__1(lean_object* v_spec_1227_, lean_object* v___x_1228_, lean_object* v___x_1229_, lean_object* v_inst_1230_, lean_object* v_R_1231_, lean_object* v_a_1232_, lean_object* v_b_1233_){
_start:
{
lean_object* v___x_1234_; 
v___x_1234_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_parseTargetSpec_spec__1___redArg(v_spec_1227_, v___x_1228_, v___x_1229_, v_a_1232_, v_b_1233_);
return v___x_1234_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_parseTargetSpec_spec__1___boxed(lean_object* v_spec_1235_, lean_object* v___x_1236_, lean_object* v___x_1237_, lean_object* v_inst_1238_, lean_object* v_R_1239_, lean_object* v_a_1240_, lean_object* v_b_1241_){
_start:
{
lean_object* v_res_1242_; 
v_res_1242_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_parseTargetSpec_spec__1(v_spec_1235_, v___x_1236_, v___x_1237_, v_inst_1238_, v_R_1239_, v_a_1240_, v_b_1241_);
lean_dec_ref(v___x_1236_);
return v_res_1242_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lake_parseTargetSpecs_spec__0___redArg(lean_object* v_ws_1243_, lean_object* v_as_x27_1244_, lean_object* v_b_1245_){
_start:
{
if (!lean_is_scalar(v_as_x27_1244_))
{
lean_object* v_head_1248_; lean_object* v_tail_1249_; lean_object* v___y_1250_; uint8_t v___y_1251_; 
v_head_1248_ = lean_ctor_get(v_as_x27_1244_, 0);
v_tail_1249_ = lean_ctor_get(v_as_x27_1244_, 1);
lean_inc(v_head_1248_);
{
struct lean_results_1 _res = l_Lake_parseTargetSpec(v_ws_1243_, v_head_1248_);
v___y_1250_ = _res.v0;
v___y_1251_ = _res.v1;
}
if (v___y_1251_ == 0)
{
lean_object* v___x_1252_; 
v___x_1252_ = l_Array_append___redArg(v_b_1245_, v___y_1250_);
lean_dec(v___y_1250_);
v_as_x27_1244_ = v_tail_1249_;
v_b_1245_ = v___x_1252_;
goto _start;
}
else
{
lean_dec_ref(v_b_1245_);
struct lean_results_1 _res = {v___y_1250_, v___y_1251_};
return _res;
}
}
else
{
uint8_t v_tag_1247_; 
v_tag_1247_ = 0;
struct lean_results_1 _res = {v_b_1245_, v_tag_1247_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lake_parseTargetSpecs_spec__0___redArg___boxed(lean_object* v_ws_1255_, lean_object* v_as_x27_1256_, lean_object* v_b_1257_, lean_object* v___y_1258_){
_start:
{
lean_object* v_res_1259_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lake_parseTargetSpecs_spec__0___redArg(v_ws_1255_, v_as_x27_1256_, v_b_1257_);
v_res_1259_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1259_, 0, _res.v0);
}
lean_dec(v_as_x27_1256_);
lean_dec_ref(v_ws_1255_);
return v_res_1259_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_parseTargetSpecs(lean_object* v_ws_1262_, lean_object* v_specs_1263_){
_start:
{
lean_object* v___x_1265_; lean_object* v_results_1266_; lean_object* v___y_1267_; uint8_t v___y_1268_; 
v___x_1265_ = lean_unsigned_to_nat(0u);
v_results_1266_ = ((lean_object*)(l_Lake_parseTargetSpecs___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lake_parseTargetSpecs_spec__0___redArg(v_ws_1262_, v_specs_1263_, v_results_1266_);
v___y_1267_ = _res.v0;
v___y_1268_ = _res.v1;
}
if (v___y_1268_ == 0)
{
lean_object* v___x_1269_; uint8_t v___x_1270_; 
v___x_1269_ = lean_array_get_size(v___y_1267_);
v___x_1270_ = lean_nat_dec_eq(v___x_1269_, v___x_1265_);
if (v___x_1270_ == 0)
{
struct lean_results_1 _res = {v___y_1267_, v___y_1268_};
return _res;
}
else
{
lean_object* v_packages_1271_; lean_object* v___x_1272_; lean_object* v___y_1273_; uint8_t v___y_1274_; 
lean_dec(v___y_1267_);
v_packages_1271_ = lean_ctor_get(v_ws_1262_, 4);
v___x_1272_ = lean_array_fget_borrowed(v_packages_1271_, v___x_1265_);
lean_inc(v___x_1272_);
{
struct lean_results_1 _res = l___private_Lake_CLI_Build_0__Lake_resolveDefaultPackageTarget(v_ws_1262_, v___x_1272_);
v___y_1273_ = _res.v0;
v___y_1274_ = _res.v1;
}
if (v___y_1274_ == 0)
{
uint8_t v_tag_1275_; 
v_tag_1275_ = 1;
struct lean_results_1 _res = {v___y_1273_, v_tag_1275_};
return _res;
}
else
{
uint8_t v_tag_1276_; 
v_tag_1276_ = 0;
struct lean_results_1 _res = {v___y_1273_, v_tag_1276_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_1267_, v___y_1268_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_parseTargetSpecs___boxed(lean_object* v_ws_1277_, lean_object* v_specs_1278_, lean_object* v_a_1279_){
_start:
{
lean_object* v_res_1280_; 
{
struct lean_results_1 _res = l_Lake_parseTargetSpecs(v_ws_1277_, v_specs_1278_);
v_res_1280_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1280_, 0, _res.v0);
}
lean_dec(v_specs_1278_);
lean_dec_ref(v_ws_1277_);
return v_res_1280_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lake_parseTargetSpecs_spec__0(lean_object* v_ws_1281_, lean_object* v_as_1282_, lean_object* v_as_x27_1283_, lean_object* v_b_1284_, lean_object* v_a_1285_){
_start:
{
return l_List_forIn_x27_loop___at___00Lake_parseTargetSpecs_spec__0___redArg(v_ws_1281_, v_as_x27_1283_, v_b_1284_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lake_parseTargetSpecs_spec__0___boxed(lean_object* v_ws_1289_, lean_object* v_as_1290_, lean_object* v_as_x27_1291_, lean_object* v_b_1292_, lean_object* v_a_1293_, lean_object* v___y_1294_){
_start:
{
lean_object* v_res_1295_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lake_parseTargetSpecs_spec__0(v_ws_1289_, v_as_1290_, v_as_x27_1291_, v_b_1292_, v_a_1293_);
v_res_1295_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1295_, 0, _res.v0);
}
lean_dec(v_as_x27_1291_);
lean_dec(v_as_1290_);
lean_dec_ref(v_ws_1289_);
return v_res_1295_;
}
}
lean_object* runtime_initialize_Lake_CLI_Error(uint8_t builtin);
lean_object* runtime_initialize_Lake_Config_Workspace(uint8_t builtin);
lean_object* runtime_initialize_Lake_Build_Infos(uint8_t builtin);
lean_object* runtime_initialize_Lake_Build_Job_Monad(uint8_t builtin);
lean_object* runtime_initialize_Lake_Build_Job_Register(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_IO(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Consumers(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_CLI_Build(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Lake_CLI_Error(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Config_Workspace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_Infos(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_Job_Monad(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_Job_Register(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Consumers(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_CLI_Build(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lake_CLI_Error(uint8_t builtin);
lean_object* initialize_Lake_Config_Workspace(uint8_t builtin);
lean_object* initialize_Lake_Build_Infos(uint8_t builtin);
lean_object* initialize_Lake_Build_Job_Monad(uint8_t builtin);
lean_object* initialize_Lake_Build_Job_Register(uint8_t builtin);
lean_object* initialize_Lake_Util_IO(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Consumers(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_CLI_Build(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lake_CLI_Error(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Config_Workspace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Build_Infos(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Build_Job_Monad(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Build_Job_Register(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Consumers(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_CLI_Build(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_CLI_Build(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_CLI_Build(builtin);
}
#ifdef __cplusplus
}
#endif
