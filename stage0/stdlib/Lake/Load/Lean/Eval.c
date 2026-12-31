// Lean compiler output
// Module: Lake.Load.Lean.Eval
// Imports: public import Lake.Config.Workspace public import Lake.Config.LakefileConfig import Lean.DocString import Lake.DSL.AttributesCore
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
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
extern lean_object* l_Lake_instImpl_00___x40_Lake_Config_Package_1275829001____hygCtx___hyg_12_;
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_ConstantInfo_type(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Environment_evalConst___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl___boxed(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lake_instTypeNamePackageFacetDecl;
lean_object* l_Lake_OrderedTagAttribute_getAllEntries(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_RBArray_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_io_user_error(lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Lake_RBArray_mkEmpty___redArg(lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
extern lean_object* l_Lake_instImpl_00___x40_Lake_Config_Dependency_35947708____hygCtx___hyg_20_;
extern lean_object* l_Lake_LeanExe_keyword;
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
extern lean_object* l_Lake_instImpl_00___x40_Lake_Config_ConfigDecl_1050678479____hygCtx___hyg_41_;
extern lean_object* l_Lake_instTypeNameScriptFn;
extern lean_object* l_Lake_packageAttr;
lean_object* lean_array_to_list(lean_object*);
extern lean_object* l_Lake_instImpl_00___x40_Lake_Config_PackageConfig_1370621153____hygCtx___hyg_16_;
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
extern lean_object* l_Lean_Options_empty;
struct lean_results_1 l_Lean_findDocString_x3f(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
extern lean_object* l_Lake_targetAttr;
size_t lean_array_size(lean_object*);
extern lean_object* l_Lake_moduleFacetAttr;
extern lean_object* l_Lake_instTypeNameModuleFacetDecl;
extern lean_object* l_Lake_packageFacetAttr;
extern lean_object* l_Lake_libraryFacetAttr;
extern lean_object* l_Lake_instTypeNameLibraryFacetDecl;
extern lean_object* l_Lake_lintDriverAttr;
uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
extern lean_object* l_Lake_scriptAttr;
extern lean_object* l_Lake_defaultScriptAttr;
extern lean_object* l_Lake_postUpdateAttr;
extern lean_object* l_Lake_packageDepAttr;
extern lean_object* l_Lake_testDriverAttr;
extern lean_object* l_Lake_defaultTargetAttr;
extern lean_object* l_Lake_cacheServiceAttr;
extern lean_object* l_Lake_instImpl_00___x40_Lake_Config_Cache_3424128028____hygCtx___hyg_18_;
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck_throwUnexpectedType___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "unexpected type at '"};
static const lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck_throwUnexpectedType___redArg___closed__0 = (const lean_object*)&l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck_throwUnexpectedType___redArg___closed__0_value;
static const lean_string_object l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck_throwUnexpectedType___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "', `"};
static const lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck_throwUnexpectedType___redArg___closed__1 = (const lean_object*)&l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck_throwUnexpectedType___redArg___closed__1_value;
static const lean_string_object l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck_throwUnexpectedType___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "` expected"};
static const lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck_throwUnexpectedType___redArg___closed__2 = (const lean_object*)&l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck_throwUnexpectedType___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck_throwUnexpectedType___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck_throwUnexpectedType___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck_throwUnexpectedType(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck_throwUnexpectedType___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "unknown constant '"};
static const lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck___redArg___closed__0 = (const lean_object*)&l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck___redArg___closed__0_value;
static const lean_string_object l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck___redArg___closed__1 = (const lean_object*)&l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lake_Load_Lean_Eval_0__Lake_mkDTagMap___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkDTagMap___redArg___lam__0___closed__0 = (const lean_object*)&l___private_Lake_Load_Lean_Eval_0__Lake_mkDTagMap___redArg___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkDTagMap___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkDTagMap___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkDTagMap___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkDTagMap___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkDTagMap(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkDTagMap___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkTagMap___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkTagMap___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkTagMap___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkTagMap___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkTagMap(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkTagMap___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkOrdTagMap___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkOrdTagMap___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkOrdTagMap___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkOrdTagMap___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkOrdTagMap(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkOrdTagMap___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Load_Lean_Eval_0__Lake_PackageDecl_loadFromEnv___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "configuration file is missing a `package` declaration"};
static const lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_PackageDecl_loadFromEnv___closed__0 = (const lean_object*)&l___private_Lake_Load_Lean_Eval_0__Lake_PackageDecl_loadFromEnv___closed__0_value;
static const lean_ctor_object l___private_Lake_Load_Lean_Eval_0__Lake_PackageDecl_loadFromEnv___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_Load_Lean_Eval_0__Lake_PackageDecl_loadFromEnv___closed__0_value)}};
static const lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_PackageDecl_loadFromEnv___closed__1 = (const lean_object*)&l___private_Lake_Load_Lean_Eval_0__Lake_PackageDecl_loadFromEnv___closed__1_value;
static const lean_string_object l___private_Lake_Load_Lean_Eval_0__Lake_PackageDecl_loadFromEnv___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 55, .m_capacity = 55, .m_length = 54, .m_data = "configuration file has multiple `package` declarations"};
static const lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_PackageDecl_loadFromEnv___closed__2 = (const lean_object*)&l___private_Lake_Load_Lean_Eval_0__Lake_PackageDecl_loadFromEnv___closed__2_value;
static const lean_ctor_object l___private_Lake_Load_Lean_Eval_0__Lake_PackageDecl_loadFromEnv___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_Load_Lean_Eval_0__Lake_PackageDecl_loadFromEnv___closed__2_value)}};
static const lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_PackageDecl_loadFromEnv___closed__3 = (const lean_object*)&l___private_Lake_Load_Lean_Eval_0__Lake_PackageDecl_loadFromEnv___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Lean_Eval_0__Lake_PackageDecl_loadFromEnv(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_PackageDecl_loadFromEnv___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00Lake_LakefileConfig_loadFromEnv_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lake_LakefileConfig_loadFromEnv_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00Lake_LakefileConfig_loadFromEnv_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lake_LakefileConfig_loadFromEnv_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_LakefileConfig_loadFromEnv___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LakefileConfig_loadFromEnv___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_LakefileConfig_loadFromEnv___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "/"};
static const lean_object* l_Lake_LakefileConfig_loadFromEnv___lam__1___closed__0 = (const lean_object*)&l_Lake_LakefileConfig_loadFromEnv___lam__1___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_LakefileConfig_loadFromEnv___lam__1(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LakefileConfig_loadFromEnv___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lake_LakefileConfig_loadFromEnv_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lake_LakefileConfig_loadFromEnv_spec__5___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__17___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = ": executable '"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__17___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__17___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__17___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "' has the same root module '"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__17___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__17___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__17___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "' as executable '"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__17___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__17___closed__2_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__17(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__9___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "post-update hook was defined in '"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__9___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__9___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__9___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "', but was registered in '"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__9___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__9___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__9(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x3f___at___00Lake_LakefileConfig_loadFromEnv_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x3f___at___00Lake_LakefileConfig_loadFromEnv_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_LakefileConfig_loadFromEnv_spec__2___redArg(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__18___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = ": target '"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__18___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__18___redArg___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__18___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "' was already defined as a '"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__18___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__18___redArg___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__18___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "', but then redefined as a '"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__18___redArg___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__18___redArg___closed__2_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__18___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__18___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = ": package is missing target '"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__6___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__6___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__6___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "' marked as a default"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__6___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__6___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__6(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Eval_0__Lake_mkOrdTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__3_spec__3___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Eval_0__Lake_mkOrdTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__3_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Lean_Eval_0__Lake_mkOrdTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkOrdTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Eval_0__Lake_mkTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__7_spec__8___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Eval_0__Lake_mkTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__7_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "target '"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__4___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__4___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "' was defined in package '"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__4___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__4___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "', but registered under '"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__4___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__4___closed__2_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_LakefileConfig_loadFromEnv_spec__12(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_LakefileConfig_loadFromEnv_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__16___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = ": invalid cache service "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__16___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__16___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__16___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = ": missing name"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__16___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__16___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__16(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__11___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = ": package is missing script or target '"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__11___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__11___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__11___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "' marked as a test driver"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__11___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__11___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__11(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__15___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "' marked as a lint driver"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__15___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__15___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__15(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__8___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = ": package is missing script '"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__8___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__8___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__8(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_LakefileConfig_loadFromEnv_spec__13(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_LakefileConfig_loadFromEnv_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__10(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_LakefileConfig_loadFromEnv_spec__14(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_LakefileConfig_loadFromEnv_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lake_LakefileConfig_loadFromEnv___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_LakefileConfig_loadFromEnv___closed__0 = (const lean_object*)&l_Lake_LakefileConfig_loadFromEnv___closed__0_value;
static const lean_string_object l_Lake_LakefileConfig_loadFromEnv___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 52, .m_capacity = 52, .m_length = 51, .m_data = ": cannot both set lintDriver and use @[lint_driver]"};
static const lean_object* l_Lake_LakefileConfig_loadFromEnv___closed__1 = (const lean_object*)&l_Lake_LakefileConfig_loadFromEnv___closed__1_value;
static const lean_string_object l_Lake_LakefileConfig_loadFromEnv___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 61, .m_capacity = 61, .m_length = 60, .m_data = ": only one script or executable can be tagged @[lint_driver]"};
static const lean_object* l_Lake_LakefileConfig_loadFromEnv___closed__2 = (const lean_object*)&l_Lake_LakefileConfig_loadFromEnv___closed__2_value;
static const lean_string_object l_Lake_LakefileConfig_loadFromEnv___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 52, .m_capacity = 52, .m_length = 51, .m_data = ": cannot both set testDriver and use @[test_driver]"};
static const lean_object* l_Lake_LakefileConfig_loadFromEnv___closed__3 = (const lean_object*)&l_Lake_LakefileConfig_loadFromEnv___closed__3_value;
static const lean_string_object l_Lake_LakefileConfig_loadFromEnv___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 71, .m_capacity = 71, .m_length = 70, .m_data = ": only one script, executable, or library can be tagged @[test_driver]"};
static const lean_object* l_Lake_LakefileConfig_loadFromEnv___closed__4 = (const lean_object*)&l_Lake_LakefileConfig_loadFromEnv___closed__4_value;
LEAN_EXPORT lean_object* l_Lake_LakefileConfig_loadFromEnv(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LakefileConfig_loadFromEnv___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x3f___at___00Lake_LakefileConfig_loadFromEnv_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x3f___at___00Lake_LakefileConfig_loadFromEnv_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_LakefileConfig_loadFromEnv_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Lean_Eval_0__Lake_mkOrdTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkOrdTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lake_LakefileConfig_loadFromEnv_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lake_LakefileConfig_loadFromEnv_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__18(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Eval_0__Lake_mkOrdTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__3_spec__3(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Eval_0__Lake_mkOrdTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__3_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Eval_0__Lake_mkTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__7_spec__8(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Eval_0__Lake_mkTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__7_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck_throwUnexpectedType___redArg(lean_object* v_inst_4_, lean_object* v_const_5_){
_start:
{
lean_object* v___x_6_; uint8_t v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; lean_object* v___x_12_; lean_object* v___x_13_; lean_object* v___x_14_; lean_object* v___x_15_; uint8_t v_tag_16_; 
v___x_6_ = ((lean_object*)(l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck_throwUnexpectedType___redArg___closed__0));
v___x_7_ = 1;
v___x_8_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_const_5_, v___x_7_);
v___x_9_ = lean_string_append(v___x_6_, v___x_8_);
lean_dec_ref(v___x_8_);
v___x_10_ = ((lean_object*)(l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck_throwUnexpectedType___redArg___closed__1));
v___x_11_ = lean_string_append(v___x_9_, v___x_10_);
v___x_12_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_inst_4_, v___x_7_);
v___x_13_ = lean_string_append(v___x_11_, v___x_12_);
lean_dec_ref(v___x_12_);
v___x_14_ = ((lean_object*)(l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck_throwUnexpectedType___redArg___closed__2));
v___x_15_ = lean_string_append(v___x_13_, v___x_14_);
v_tag_16_ = 0;
struct lean_results_1 _res = {v___x_15_, v_tag_16_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck_throwUnexpectedType___redArg___boxed(lean_object* v_inst_17_, lean_object* v_const_18_){
_start:
{
lean_object* v_res_19_; 
{
struct lean_results_1 _res = l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck_throwUnexpectedType___redArg(v_inst_17_, v_const_18_);
v_res_19_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_19_, 0, _res.v0);
}
return v_res_19_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck_throwUnexpectedType(lean_object* v_00_u03b1_20_, lean_object* v_inst_21_, lean_object* v_const_22_){
_start:
{
return l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck_throwUnexpectedType___redArg(v_inst_21_, v_const_22_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck_throwUnexpectedType___boxed(lean_object* v_00_u03b1_25_, lean_object* v_inst_26_, lean_object* v_const_27_){
_start:
{
lean_object* v_res_28_; 
{
struct lean_results_1 _res = l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck_throwUnexpectedType(v_00_u03b1_25_, v_inst_26_, v_const_27_);
v_res_28_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_28_, 0, _res.v0);
}
return v_res_28_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck___redArg(lean_object* v_env_31_, lean_object* v_opts_32_, lean_object* v_inst_33_, lean_object* v_const_34_){
_start:
{
uint8_t v___x_35_; lean_object* v___x_36_; 
v___x_35_ = 0;
v___x_36_ = l_Lean_Environment_find_x3f(v_env_31_, v_const_34_, v___x_35_);
if (!lean_is_scalar(v___x_36_))
{
lean_object* v_val_44_; lean_object* v___x_45_; 
v_val_44_ = lean_ctor_get(v___x_36_, 0);
lean_inc(v_val_44_);
lean_dec_ref_known(v___x_36_, 1);
v___x_45_ = l_Lean_ConstantInfo_type(v_val_44_);
lean_dec(v_val_44_);
if (lean_ptr_tag(v___x_45_) == 4)
{
lean_object* v_declName_46_; uint8_t v___x_47_; 
v_declName_46_ = lean_ctor_get(v___x_45_, 0);
lean_inc(v_declName_46_);
lean_dec_ref_known(v___x_45_, 2);
v___x_47_ = lean_name_eq(v_declName_46_, v_inst_33_);
lean_dec(v_declName_46_);
if (v___x_47_ == 0)
{
return l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck_throwUnexpectedType___redArg(v_inst_33_, v_const_34_);
}
else
{
lean_object* v___y_50_; uint8_t v___y_51_; 
lean_dec(v_inst_33_);
{
struct lean_results_1 _res = l_Lean_Environment_evalConst___redArg(v_env_31_, v_opts_32_, v_const_34_, v___x_47_);
v___y_50_ = _res.v0;
v___y_51_ = _res.v1;
}
lean_dec(v_const_34_);
struct lean_results_1 _res = {v___y_50_, v___y_51_};
return _res;
}
}
else
{
lean_dec_ref(v___x_45_);
return l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck_throwUnexpectedType___redArg(v_inst_33_, v_const_34_);
}
}
else
{
lean_object* v___x_37_; uint8_t v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; uint8_t v_tag_43_; 
lean_dec(v_inst_33_);
v___x_37_ = ((lean_object*)(l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck___redArg___closed__0));
v___x_38_ = 1;
v___x_39_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_const_34_, v___x_38_);
v___x_40_ = lean_string_append(v___x_37_, v___x_39_);
lean_dec_ref(v___x_39_);
v___x_41_ = ((lean_object*)(l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck___redArg___closed__1));
v___x_42_ = lean_string_append(v___x_40_, v___x_41_);
v_tag_43_ = 0;
struct lean_results_1 _res = {v___x_42_, v_tag_43_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck___redArg___boxed(lean_object* v_env_54_, lean_object* v_opts_55_, lean_object* v_inst_56_, lean_object* v_const_57_){
_start:
{
lean_object* v_res_58_; 
{
struct lean_results_1 _res = l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck___redArg(v_env_54_, v_opts_55_, v_inst_56_, v_const_57_);
v_res_58_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_58_, 0, _res.v0);
}
lean_dec_ref(v_opts_55_);
lean_dec_ref(v_env_54_);
return v_res_58_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck(lean_object* v_env_59_, lean_object* v_opts_60_, lean_object* v_00_u03b1_61_, lean_object* v_inst_62_, lean_object* v_const_63_){
_start:
{
return l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck___redArg(v_env_59_, v_opts_60_, v_inst_62_, v_const_63_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck___boxed(lean_object* v_env_66_, lean_object* v_opts_67_, lean_object* v_00_u03b1_68_, lean_object* v_inst_69_, lean_object* v_const_70_){
_start:
{
lean_object* v_res_71_; 
{
struct lean_results_1 _res = l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck(v_env_66_, v_opts_67_, v_00_u03b1_68_, v_inst_69_, v_const_70_);
v_res_71_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_71_, 0, _res.v0);
}
lean_dec_ref(v_opts_67_);
lean_dec_ref(v_env_66_);
return v_res_71_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkDTagMap___redArg___lam__0(lean_object* v_declName_73_, lean_object* v_map_74_, lean_object* v_toPure_75_, lean_object* v_____do__lift_76_){
_start:
{
lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; 
v___x_77_ = ((lean_object*)(l___private_Lake_Load_Lean_Eval_0__Lake_mkDTagMap___redArg___lam__0___closed__0));
v___x_78_ = l_Std_DTreeMap_Internal_Impl_insert___redArg(v___x_77_, v_declName_73_, v_____do__lift_76_, v_map_74_);
v___x_79_ = lean_apply_2(v_toPure_75_, lean_box(0), v___x_78_);
return v___x_79_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkDTagMap___redArg___lam__1(lean_object* v_toPure_80_, lean_object* v_f_81_, lean_object* v_toBind_82_, lean_object* v_map_83_, lean_object* v_declName_84_){
_start:
{
lean_object* v___f_85_; lean_object* v___x_86_; lean_object* v___x_87_; 
lean_inc(v_declName_84_);
v___f_85_ = lean_alloc_closure((void*)(l___private_Lake_Load_Lean_Eval_0__Lake_mkDTagMap___redArg___lam__0), 4, 3);
lean_closure_set(v___f_85_, 0, v_declName_84_);
lean_closure_set(v___f_85_, 1, v_map_83_);
lean_closure_set(v___f_85_, 2, v_toPure_80_);
v___x_86_ = lean_apply_1(v_f_81_, v_declName_84_);
v___x_87_ = lean_apply_4(v_toBind_82_, lean_box(0), lean_box(0), v___x_86_, v___f_85_);
return v___x_87_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkDTagMap___redArg(lean_object* v_env_88_, lean_object* v_attr_89_, lean_object* v_inst_90_, lean_object* v_f_91_){
_start:
{
lean_object* v_toApplicative_92_; lean_object* v_toBind_93_; lean_object* v_toPure_94_; lean_object* v_entries_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; uint8_t v___x_99_; 
v_toApplicative_92_ = lean_ctor_get(v_inst_90_, 0);
v_toBind_93_ = lean_ctor_get(v_inst_90_, 1);
v_toPure_94_ = lean_ctor_get(v_toApplicative_92_, 1);
v_entries_95_ = l_Lake_OrderedTagAttribute_getAllEntries(v_attr_89_, v_env_88_);
v___x_96_ = lean_box(1);
v___x_97_ = lean_unsigned_to_nat(0u);
v___x_98_ = lean_array_get_size(v_entries_95_);
v___x_99_ = lean_nat_dec_lt(v___x_97_, v___x_98_);
if (v___x_99_ == 0)
{
lean_object* v___x_100_; 
lean_inc(v_toPure_94_);
lean_dec_ref(v_entries_95_);
lean_dec(v_f_91_);
lean_dec_ref(v_inst_90_);
v___x_100_ = lean_apply_2(v_toPure_94_, lean_box(0), v___x_96_);
return v___x_100_;
}
else
{
lean_object* v___f_101_; size_t v___x_102_; size_t v___x_103_; lean_object* v___x_104_; 
lean_inc(v_toBind_93_);
lean_inc(v_toPure_94_);
v___f_101_ = lean_alloc_closure((void*)(l___private_Lake_Load_Lean_Eval_0__Lake_mkDTagMap___redArg___lam__1), 5, 3);
lean_closure_set(v___f_101_, 0, v_toPure_94_);
lean_closure_set(v___f_101_, 1, v_f_91_);
lean_closure_set(v___f_101_, 2, v_toBind_93_);
v___x_102_ = ((size_t)0ULL);
v___x_103_ = lean_usize_of_nat(v___x_98_);
v___x_104_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_90_, v___f_101_, v_entries_95_, v___x_102_, v___x_103_, v___x_96_);
return v___x_104_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkDTagMap___redArg___boxed(lean_object* v_env_105_, lean_object* v_attr_106_, lean_object* v_inst_107_, lean_object* v_f_108_){
_start:
{
lean_object* v_res_109_; 
v_res_109_ = l___private_Lake_Load_Lean_Eval_0__Lake_mkDTagMap___redArg(v_env_105_, v_attr_106_, v_inst_107_, v_f_108_);
lean_dec_ref(v_attr_106_);
lean_dec_ref(v_env_105_);
return v_res_109_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkDTagMap(lean_object* v_m_110_, lean_object* v_00_u03b2_111_, lean_object* v_env_112_, lean_object* v_attr_113_, lean_object* v_inst_114_, lean_object* v_f_115_){
_start:
{
lean_object* v___x_116_; 
v___x_116_ = l___private_Lake_Load_Lean_Eval_0__Lake_mkDTagMap___redArg(v_env_112_, v_attr_113_, v_inst_114_, v_f_115_);
return v___x_116_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkDTagMap___boxed(lean_object* v_m_117_, lean_object* v_00_u03b2_118_, lean_object* v_env_119_, lean_object* v_attr_120_, lean_object* v_inst_121_, lean_object* v_f_122_){
_start:
{
lean_object* v_res_123_; 
v_res_123_ = l___private_Lake_Load_Lean_Eval_0__Lake_mkDTagMap(v_m_117_, v_00_u03b2_118_, v_env_119_, v_attr_120_, v_inst_121_, v_f_122_);
lean_dec_ref(v_attr_120_);
lean_dec_ref(v_env_119_);
return v_res_123_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkTagMap___redArg___lam__0(lean_object* v_declName_124_, lean_object* v_map_125_, lean_object* v_toPure_126_, lean_object* v_____do__lift_127_){
_start:
{
lean_object* v___x_128_; lean_object* v___x_129_; 
v___x_128_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_declName_124_, v_____do__lift_127_, v_map_125_);
v___x_129_ = lean_apply_2(v_toPure_126_, lean_box(0), v___x_128_);
return v___x_129_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkTagMap___redArg___lam__1(lean_object* v_toPure_130_, lean_object* v_f_131_, lean_object* v_toBind_132_, lean_object* v_map_133_, lean_object* v_declName_134_){
_start:
{
lean_object* v___f_135_; lean_object* v___x_136_; lean_object* v___x_137_; 
lean_inc(v_declName_134_);
v___f_135_ = lean_alloc_closure((void*)(l___private_Lake_Load_Lean_Eval_0__Lake_mkTagMap___redArg___lam__0), 4, 3);
lean_closure_set(v___f_135_, 0, v_declName_134_);
lean_closure_set(v___f_135_, 1, v_map_133_);
lean_closure_set(v___f_135_, 2, v_toPure_130_);
v___x_136_ = lean_apply_1(v_f_131_, v_declName_134_);
v___x_137_ = lean_apply_4(v_toBind_132_, lean_box(0), lean_box(0), v___x_136_, v___f_135_);
return v___x_137_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkTagMap___redArg(lean_object* v_env_138_, lean_object* v_attr_139_, lean_object* v_inst_140_, lean_object* v_f_141_){
_start:
{
lean_object* v_toApplicative_142_; lean_object* v_toBind_143_; lean_object* v_toPure_144_; lean_object* v_entries_145_; lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; uint8_t v___x_149_; 
v_toApplicative_142_ = lean_ctor_get(v_inst_140_, 0);
v_toBind_143_ = lean_ctor_get(v_inst_140_, 1);
v_toPure_144_ = lean_ctor_get(v_toApplicative_142_, 1);
v_entries_145_ = l_Lake_OrderedTagAttribute_getAllEntries(v_attr_139_, v_env_138_);
v___x_146_ = lean_box(1);
v___x_147_ = lean_unsigned_to_nat(0u);
v___x_148_ = lean_array_get_size(v_entries_145_);
v___x_149_ = lean_nat_dec_lt(v___x_147_, v___x_148_);
if (v___x_149_ == 0)
{
lean_object* v___x_150_; 
lean_inc(v_toPure_144_);
lean_dec_ref(v_entries_145_);
lean_dec(v_f_141_);
lean_dec_ref(v_inst_140_);
v___x_150_ = lean_apply_2(v_toPure_144_, lean_box(0), v___x_146_);
return v___x_150_;
}
else
{
lean_object* v___f_151_; size_t v___x_152_; size_t v___x_153_; lean_object* v___x_154_; 
lean_inc(v_toBind_143_);
lean_inc(v_toPure_144_);
v___f_151_ = lean_alloc_closure((void*)(l___private_Lake_Load_Lean_Eval_0__Lake_mkTagMap___redArg___lam__1), 5, 3);
lean_closure_set(v___f_151_, 0, v_toPure_144_);
lean_closure_set(v___f_151_, 1, v_f_141_);
lean_closure_set(v___f_151_, 2, v_toBind_143_);
v___x_152_ = ((size_t)0ULL);
v___x_153_ = lean_usize_of_nat(v___x_148_);
v___x_154_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_140_, v___f_151_, v_entries_145_, v___x_152_, v___x_153_, v___x_146_);
return v___x_154_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkTagMap___redArg___boxed(lean_object* v_env_155_, lean_object* v_attr_156_, lean_object* v_inst_157_, lean_object* v_f_158_){
_start:
{
lean_object* v_res_159_; 
v_res_159_ = l___private_Lake_Load_Lean_Eval_0__Lake_mkTagMap___redArg(v_env_155_, v_attr_156_, v_inst_157_, v_f_158_);
lean_dec_ref(v_attr_156_);
lean_dec_ref(v_env_155_);
return v_res_159_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkTagMap(lean_object* v_m_160_, lean_object* v_00_u03b2_161_, lean_object* v_env_162_, lean_object* v_attr_163_, lean_object* v_inst_164_, lean_object* v_f_165_){
_start:
{
lean_object* v___x_166_; 
v___x_166_ = l___private_Lake_Load_Lean_Eval_0__Lake_mkTagMap___redArg(v_env_162_, v_attr_163_, v_inst_164_, v_f_165_);
return v___x_166_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkTagMap___boxed(lean_object* v_m_167_, lean_object* v_00_u03b2_168_, lean_object* v_env_169_, lean_object* v_attr_170_, lean_object* v_inst_171_, lean_object* v_f_172_){
_start:
{
lean_object* v_res_173_; 
v_res_173_ = l___private_Lake_Load_Lean_Eval_0__Lake_mkTagMap(v_m_167_, v_00_u03b2_168_, v_env_169_, v_attr_170_, v_inst_171_, v_f_172_);
lean_dec_ref(v_attr_170_);
lean_dec_ref(v_env_169_);
return v_res_173_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkOrdTagMap___redArg___lam__0(lean_object* v_map_174_, lean_object* v_declName_175_, lean_object* v_toPure_176_, lean_object* v_____do__lift_177_){
_start:
{
lean_object* v___x_178_; lean_object* v___x_179_; lean_object* v___x_180_; 
v___x_178_ = ((lean_object*)(l___private_Lake_Load_Lean_Eval_0__Lake_mkDTagMap___redArg___lam__0___closed__0));
v___x_179_ = l_Lake_RBArray_insert___redArg(v___x_178_, v_map_174_, v_declName_175_, v_____do__lift_177_);
v___x_180_ = lean_apply_2(v_toPure_176_, lean_box(0), v___x_179_);
return v___x_180_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkOrdTagMap___redArg___lam__1(lean_object* v_toPure_181_, lean_object* v_f_182_, lean_object* v_toBind_183_, lean_object* v_map_184_, lean_object* v_declName_185_){
_start:
{
lean_object* v___f_186_; lean_object* v___x_187_; lean_object* v___x_188_; 
lean_inc(v_declName_185_);
v___f_186_ = lean_alloc_closure((void*)(l___private_Lake_Load_Lean_Eval_0__Lake_mkOrdTagMap___redArg___lam__0), 4, 3);
lean_closure_set(v___f_186_, 0, v_map_184_);
lean_closure_set(v___f_186_, 1, v_declName_185_);
lean_closure_set(v___f_186_, 2, v_toPure_181_);
v___x_187_ = lean_apply_1(v_f_182_, v_declName_185_);
v___x_188_ = lean_apply_4(v_toBind_183_, lean_box(0), lean_box(0), v___x_187_, v___f_186_);
return v___x_188_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkOrdTagMap___redArg(lean_object* v_env_189_, lean_object* v_attr_190_, lean_object* v_inst_191_, lean_object* v_f_192_){
_start:
{
lean_object* v_toApplicative_193_; lean_object* v_toBind_194_; lean_object* v_toPure_195_; lean_object* v_entries_196_; lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v___x_199_; uint8_t v___x_200_; 
v_toApplicative_193_ = lean_ctor_get(v_inst_191_, 0);
v_toBind_194_ = lean_ctor_get(v_inst_191_, 1);
v_toPure_195_ = lean_ctor_get(v_toApplicative_193_, 1);
v_entries_196_ = l_Lake_OrderedTagAttribute_getAllEntries(v_attr_190_, v_env_189_);
v___x_197_ = lean_array_get_size(v_entries_196_);
v___x_198_ = l_Lake_RBArray_mkEmpty___redArg(v___x_197_);
v___x_199_ = lean_unsigned_to_nat(0u);
v___x_200_ = lean_nat_dec_lt(v___x_199_, v___x_197_);
if (v___x_200_ == 0)
{
lean_object* v___x_201_; 
lean_inc(v_toPure_195_);
lean_dec_ref(v_entries_196_);
lean_dec(v_f_192_);
lean_dec_ref(v_inst_191_);
v___x_201_ = lean_apply_2(v_toPure_195_, lean_box(0), v___x_198_);
return v___x_201_;
}
else
{
lean_object* v___f_202_; size_t v___x_203_; size_t v___x_204_; lean_object* v___x_205_; 
lean_inc(v_toBind_194_);
lean_inc(v_toPure_195_);
v___f_202_ = lean_alloc_closure((void*)(l___private_Lake_Load_Lean_Eval_0__Lake_mkOrdTagMap___redArg___lam__1), 5, 3);
lean_closure_set(v___f_202_, 0, v_toPure_195_);
lean_closure_set(v___f_202_, 1, v_f_192_);
lean_closure_set(v___f_202_, 2, v_toBind_194_);
v___x_203_ = ((size_t)0ULL);
v___x_204_ = lean_usize_of_nat(v___x_197_);
v___x_205_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_191_, v___f_202_, v_entries_196_, v___x_203_, v___x_204_, v___x_198_);
return v___x_205_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkOrdTagMap___redArg___boxed(lean_object* v_env_206_, lean_object* v_attr_207_, lean_object* v_inst_208_, lean_object* v_f_209_){
_start:
{
lean_object* v_res_210_; 
v_res_210_ = l___private_Lake_Load_Lean_Eval_0__Lake_mkOrdTagMap___redArg(v_env_206_, v_attr_207_, v_inst_208_, v_f_209_);
lean_dec_ref(v_attr_207_);
lean_dec_ref(v_env_206_);
return v_res_210_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkOrdTagMap(lean_object* v_m_211_, lean_object* v_00_u03b2_212_, lean_object* v_env_213_, lean_object* v_attr_214_, lean_object* v_inst_215_, lean_object* v_f_216_){
_start:
{
lean_object* v___x_217_; 
v___x_217_ = l___private_Lake_Load_Lean_Eval_0__Lake_mkOrdTagMap___redArg(v_env_213_, v_attr_214_, v_inst_215_, v_f_216_);
return v___x_217_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkOrdTagMap___boxed(lean_object* v_m_218_, lean_object* v_00_u03b2_219_, lean_object* v_env_220_, lean_object* v_attr_221_, lean_object* v_inst_222_, lean_object* v_f_223_){
_start:
{
lean_object* v_res_224_; 
v_res_224_ = l___private_Lake_Load_Lean_Eval_0__Lake_mkOrdTagMap(v_m_218_, v_00_u03b2_219_, v_env_220_, v_attr_221_, v_inst_222_, v_f_223_);
lean_dec_ref(v_attr_221_);
lean_dec_ref(v_env_220_);
return v_res_224_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Lean_Eval_0__Lake_PackageDecl_loadFromEnv(lean_object* v_env_231_, lean_object* v_opts_232_){
_start:
{
lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; 
v___x_233_ = l_Lake_packageAttr;
v___x_234_ = l_Lake_OrderedTagAttribute_getAllEntries(v___x_233_, v_env_231_);
v___x_235_ = lean_array_to_list(v___x_234_);
if (!lean_is_scalar(v___x_235_))
{
lean_object* v_tail_237_; 
v_tail_237_ = lean_ctor_get(v___x_235_, 1);
if (lean_obj_tag(v_tail_237_) == 0)
{
lean_object* v_head_238_; lean_object* v___x_239_; 
v_head_238_ = lean_ctor_get(v___x_235_, 0);
lean_inc(v_head_238_);
lean_dec_ref_known(v___x_235_, 2);
v___x_239_ = l_Lake_instImpl_00___x40_Lake_Config_PackageConfig_1370621153____hygCtx___hyg_16_;
return l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck___redArg(v_env_231_, v_opts_232_, v___x_239_, v_head_238_);
}
else
{
lean_object* v___x_242_; 
lean_dec_ref_known(v___x_235_, 2);
v___x_242_ = ((lean_object*)(l___private_Lake_Load_Lean_Eval_0__Lake_PackageDecl_loadFromEnv___closed__3));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_242_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_242_);
lean_dec_ref(v___x_242_);
return _res;
}
}
else
{
lean_object* v___x_236_; 
v___x_236_ = ((lean_object*)(l___private_Lake_Load_Lean_Eval_0__Lake_PackageDecl_loadFromEnv___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_236_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_236_);
lean_dec_ref(v___x_236_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_PackageDecl_loadFromEnv___boxed(lean_object* v_env_243_, lean_object* v_opts_244_){
_start:
{
lean_object* v_res_245_; 
{
struct lean_results_1 _res = l___private_Lake_Load_Lean_Eval_0__Lake_PackageDecl_loadFromEnv(v_env_243_, v_opts_244_);
v_res_245_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_245_, 0, _res.v0);
}
lean_dec_ref(v_opts_244_);
lean_dec_ref(v_env_243_);
return v_res_245_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00Lake_LakefileConfig_loadFromEnv_spec__0___redArg(lean_object* v_e_246_){
_start:
{
if (lean_ptr_tag(v_e_246_) == 0)
{
lean_object* v_a_248_; lean_object* v___x_249_; uint8_t v_tag_250_; 
v_a_248_ = lean_ctor_get(v_e_246_, 0);
lean_inc(v_a_248_);
lean_dec_ref_known(v_e_246_, 1);
v___x_249_ = lean_mk_io_user_error(v_a_248_);
v_tag_250_ = 1;
struct lean_results_1 _res = {v___x_249_, v_tag_250_};
return _res;
}
else
{
lean_object* v_a_251_; uint8_t v_tag_252_; 
v_a_251_ = lean_ctor_get(v_e_246_, 0);
lean_inc(v_a_251_);
lean_dec_ref_known(v_e_246_, 1);
v_tag_252_ = 0;
struct lean_results_1 _res = {v_a_251_, v_tag_252_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lake_LakefileConfig_loadFromEnv_spec__0___redArg___boxed(lean_object* v_e_253_, lean_object* v_a_254_){
_start:
{
lean_object* v_res_255_; 
{
struct lean_results_1 _res = l_IO_ofExcept___at___00Lake_LakefileConfig_loadFromEnv_spec__0___redArg(v_e_253_);
v_res_255_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_255_, 0, _res.v0);
}
return v_res_255_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00Lake_LakefileConfig_loadFromEnv_spec__0(lean_object* v_00_u03b1_256_, lean_object* v_e_257_){
_start:
{
return l_IO_ofExcept___at___00Lake_LakefileConfig_loadFromEnv_spec__0___redArg(v_e_257_);
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lake_LakefileConfig_loadFromEnv_spec__0___boxed(lean_object* v_00_u03b1_261_, lean_object* v_e_262_, lean_object* v_a_263_){
_start:
{
lean_object* v_res_264_; 
{
struct lean_results_1 _res = l_IO_ofExcept___at___00Lake_LakefileConfig_loadFromEnv_spec__0(v_00_u03b1_261_, v_e_262_);
v_res_264_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_264_, 0, _res.v0);
}
return v_res_264_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_LakefileConfig_loadFromEnv___lam__0(lean_object* v_env_265_, lean_object* v_opts_266_, lean_object* v___x_267_, lean_object* v_name_268_){
_start:
{
return l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck___redArg(v_env_265_, v_opts_266_, v___x_267_, v_name_268_);
}
}
LEAN_EXPORT lean_object* l_Lake_LakefileConfig_loadFromEnv___lam__0___boxed(lean_object* v_env_271_, lean_object* v_opts_272_, lean_object* v___x_273_, lean_object* v_name_274_){
_start:
{
lean_object* v_res_275_; 
{
struct lean_results_1 _res = l_Lake_LakefileConfig_loadFromEnv___lam__0(v_env_271_, v_opts_272_, v___x_273_, v_name_274_);
v_res_275_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_275_, 0, _res.v0);
}
lean_dec_ref(v_opts_272_);
lean_dec_ref(v_env_271_);
return v_res_275_;
}
}
LEAN_EXPORT lean_object* l_Lake_LakefileConfig_loadFromEnv___lam__1(lean_object* v___x_277_, uint8_t v___x_278_, lean_object* v_env_279_, lean_object* v_opts_280_, lean_object* v___x_281_, lean_object* v_scriptName_282_, lean_object* v___y_283_){
_start:
{
lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___y_290_; uint8_t v___y_291_; 
v___x_285_ = ((lean_object*)(l_Lake_LakefileConfig_loadFromEnv___lam__1___closed__0));
v___x_286_ = lean_string_append(v___x_277_, v___x_285_);
lean_inc_n(v_scriptName_282_, 2);
v___x_287_ = l_Lean_Name_toString(v_scriptName_282_, v___x_278_);
v___x_288_ = lean_string_append(v___x_286_, v___x_287_);
lean_dec_ref(v___x_287_);
{
struct lean_results_1 _res = l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck___redArg(v_env_279_, v_opts_280_, v___x_281_, v_scriptName_282_);
v___x_289_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_289_, 0, _res.v0);
}
{
struct lean_results_1 _res = l_IO_ofExcept___at___00Lake_LakefileConfig_loadFromEnv_spec__0___redArg(v___x_289_);
v___y_290_ = _res.v0;
v___y_291_ = _res.v1;
}
if (v___y_291_ == 0)
{
uint8_t v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___y_296_; uint8_t v___y_297_; 
v___x_292_ = 1;
v___x_293_ = l_Lean_Options_empty;
v___x_294_ = lean_box(0);
v___x_295_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_findDocString_x3f(v_env_279_, v_scriptName_282_, v___x_292_, v___x_293_, v___x_294_, v___x_295_);
v___y_296_ = _res.v0;
v___y_297_ = _res.v1;
}
if (v___y_297_ == 0)
{
lean_object* v___x_298_; lean_object* v___x_299_; 
v___x_298_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_298_, 0, v___x_288_);
lean_ctor_set(v___x_298_, 1, v___y_290_);
lean_ctor_set(v___x_298_, 2, v___y_296_);
v___x_299_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_299_, 0, v___x_298_);
lean_ctor_set(v___x_299_, 1, v___y_283_);
return v___x_299_;
}
else
{
lean_object* v___x_300_; uint8_t v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; 
lean_dec(v___y_290_);
lean_dec_ref(v___x_288_);
v___x_300_ = lean_io_error_to_string(v___y_296_);
v___x_301_ = 3;
v___x_302_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_302_, 0, v___x_300_);
lean_ctor_set_uint8(v___x_302_, sizeof(void*)*1, v___x_301_);
v___x_303_ = lean_array_get_size(v___y_283_);
v___x_304_ = lean_array_push(v___y_283_, v___x_302_);
v___x_305_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_305_, 0, v___x_303_);
lean_ctor_set(v___x_305_, 1, v___x_304_);
return v___x_305_;
}
}
else
{
lean_object* v___x_306_; uint8_t v___x_307_; lean_object* v___x_308_; lean_object* v___x_309_; lean_object* v___x_310_; lean_object* v___x_311_; 
lean_dec_ref(v___x_288_);
lean_dec(v_scriptName_282_);
lean_dec_ref(v_env_279_);
v___x_306_ = lean_io_error_to_string(v___y_290_);
v___x_307_ = 3;
v___x_308_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_308_, 0, v___x_306_);
lean_ctor_set_uint8(v___x_308_, sizeof(void*)*1, v___x_307_);
v___x_309_ = lean_array_get_size(v___y_283_);
v___x_310_ = lean_array_push(v___y_283_, v___x_308_);
v___x_311_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_311_, 0, v___x_309_);
lean_ctor_set(v___x_311_, 1, v___x_310_);
return v___x_311_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_LakefileConfig_loadFromEnv___lam__1___boxed(lean_object* v___x_312_, lean_object* v___x_313_, lean_object* v_env_314_, lean_object* v_opts_315_, lean_object* v___x_316_, lean_object* v_scriptName_317_, lean_object* v___y_318_, lean_object* v___y_319_){
_start:
{
uint8_t v___x_50061__boxed_320_; lean_object* v_res_321_; 
v___x_50061__boxed_320_ = lean_unbox(v___x_313_);
v_res_321_ = l_Lake_LakefileConfig_loadFromEnv___lam__1(v___x_312_, v___x_50061__boxed_320_, v_env_314_, v_opts_315_, v___x_316_, v_scriptName_317_, v___y_318_);
lean_dec_ref(v_opts_315_);
return v_res_321_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lake_LakefileConfig_loadFromEnv_spec__5___redArg(lean_object* v_t_322_, lean_object* v_k_323_){
_start:
{
if (!lean_is_scalar(v_t_322_))
{
lean_object* v_k_324_; lean_object* v_v_325_; lean_object* v_l_326_; lean_object* v_r_327_; uint8_t v___x_328_; 
v_k_324_ = lean_ctor_get(v_t_322_, 1);
v_v_325_ = lean_ctor_get(v_t_322_, 2);
v_l_326_ = lean_ctor_get(v_t_322_, 3);
v_r_327_ = lean_ctor_get(v_t_322_, 4);
v___x_328_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_323_, v_k_324_);
switch(v___x_328_)
{
case 0:
{
v_t_322_ = v_l_326_;
goto _start;
}
case 1:
{
lean_object* v___x_330_; 
lean_inc(v_v_325_);
v___x_330_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_330_, 0, v_v_325_);
return v___x_330_;
}
case 2:
{
v_t_322_ = v_r_327_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_332_; 
v___x_332_ = lean_box(0);
return v___x_332_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lake_LakefileConfig_loadFromEnv_spec__5___redArg___boxed(lean_object* v_t_333_, lean_object* v_k_334_){
_start:
{
lean_object* v_res_335_; 
v_res_335_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lake_LakefileConfig_loadFromEnv_spec__5___redArg(v_t_333_, v_k_334_);
lean_dec(v_k_334_);
lean_dec(v_t_333_);
return v_res_335_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__17(lean_object* v___x_339_, lean_object* v_as_340_, size_t v_i_341_, size_t v_stop_342_, lean_object* v_b_343_, lean_object* v___y_344_){
_start:
{
lean_object* v_a_347_; lean_object* v_a_348_; uint8_t v___x_352_; 
v___x_352_ = lean_usize_dec_eq(v_i_341_, v_stop_342_);
if (v___x_352_ == 0)
{
lean_object* v___x_353_; lean_object* v_name_354_; lean_object* v_kind_355_; lean_object* v_config_356_; lean_object* v___x_357_; uint8_t v___x_358_; 
v___x_353_ = lean_array_uget_borrowed(v_as_340_, v_i_341_);
v_name_354_ = lean_ctor_get(v___x_353_, 1);
v_kind_355_ = lean_ctor_get(v___x_353_, 2);
v_config_356_ = lean_ctor_get(v___x_353_, 3);
v___x_357_ = l_Lake_LeanExe_keyword;
v___x_358_ = lean_name_eq(v_kind_355_, v___x_357_);
if (v___x_358_ == 0)
{
v_a_347_ = v_b_343_;
v_a_348_ = v___y_344_;
goto v___jp_346_;
}
else
{
lean_object* v_root_359_; lean_object* v___x_360_; 
v_root_359_ = lean_ctor_get(v_config_356_, 2);
v___x_360_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lake_LakefileConfig_loadFromEnv_spec__5___redArg(v_b_343_, v_root_359_);
if (lean_obj_tag(v___x_360_) == 1)
{
lean_object* v_val_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_375_; uint8_t v___x_376_; lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; 
lean_dec(v_b_343_);
v_val_361_ = lean_ctor_get(v___x_360_, 0);
lean_inc(v_val_361_);
lean_dec_ref_known(v___x_360_, 1);
v___x_362_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__17___closed__0));
v___x_363_ = lean_string_append(v___x_339_, v___x_362_);
lean_inc(v_name_354_);
v___x_364_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_354_, v___x_358_);
v___x_365_ = lean_string_append(v___x_363_, v___x_364_);
lean_dec_ref(v___x_364_);
v___x_366_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__17___closed__1));
v___x_367_ = lean_string_append(v___x_365_, v___x_366_);
lean_inc(v_root_359_);
v___x_368_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_root_359_, v___x_358_);
v___x_369_ = lean_string_append(v___x_367_, v___x_368_);
lean_dec_ref(v___x_368_);
v___x_370_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__17___closed__2));
v___x_371_ = lean_string_append(v___x_369_, v___x_370_);
v___x_372_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_val_361_, v___x_358_);
v___x_373_ = lean_string_append(v___x_371_, v___x_372_);
lean_dec_ref(v___x_372_);
v___x_374_ = ((lean_object*)(l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck___redArg___closed__1));
v___x_375_ = lean_string_append(v___x_373_, v___x_374_);
v___x_376_ = 3;
v___x_377_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_377_, 0, v___x_375_);
lean_ctor_set_uint8(v___x_377_, sizeof(void*)*1, v___x_376_);
v___x_378_ = lean_array_get_size(v___y_344_);
v___x_379_ = lean_array_push(v___y_344_, v___x_377_);
v___x_380_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_380_, 0, v___x_378_);
lean_ctor_set(v___x_380_, 1, v___x_379_);
return v___x_380_;
}
else
{
lean_object* v___x_381_; 
lean_dec(v___x_360_);
lean_inc(v_name_354_);
lean_inc(v_root_359_);
v___x_381_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_root_359_, v_name_354_, v_b_343_);
v_a_347_ = v___x_381_;
v_a_348_ = v___y_344_;
goto v___jp_346_;
}
}
}
else
{
lean_object* v___x_382_; 
lean_dec_ref(v___x_339_);
v___x_382_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_382_, 0, v_b_343_);
lean_ctor_set(v___x_382_, 1, v___y_344_);
return v___x_382_;
}
v___jp_346_:
{
size_t v___x_349_; size_t v___x_350_; 
v___x_349_ = ((size_t)1ULL);
v___x_350_ = lean_usize_add(v_i_341_, v___x_349_);
v_i_341_ = v___x_350_;
v_b_343_ = v_a_347_;
v___y_344_ = v_a_348_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__17___boxed(lean_object* v___x_383_, lean_object* v_as_384_, lean_object* v_i_385_, lean_object* v_stop_386_, lean_object* v_b_387_, lean_object* v___y_388_, lean_object* v___y_389_){
_start:
{
size_t v_i_boxed_390_; size_t v_stop_boxed_391_; lean_object* v_res_392_; 
v_i_boxed_390_ = lean_unbox_usize(v_i_385_);
lean_dec(v_i_385_);
v_stop_boxed_391_ = lean_unbox_usize(v_stop_386_);
lean_dec(v_stop_386_);
v_res_392_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__17(v___x_383_, v_as_384_, v_i_boxed_390_, v_stop_boxed_391_, v_b_387_, v___y_388_);
lean_dec_ref(v_as_384_);
return v_res_392_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__9(lean_object* v_env_395_, lean_object* v_opts_396_, lean_object* v___x_397_, size_t v_sz_398_, size_t v_i_399_, lean_object* v_bs_400_, lean_object* v___y_401_){
_start:
{
lean_object* v_a_404_; lean_object* v_a_405_; uint8_t v___x_407_; 
v___x_407_ = lean_usize_dec_lt(v_i_399_, v_sz_398_);
if (v___x_407_ == 0)
{
lean_object* v___x_408_; 
lean_dec(v___x_397_);
v___x_408_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_408_, 0, v_bs_400_);
lean_ctor_set(v___x_408_, 1, v___y_401_);
return v___x_408_;
}
else
{
lean_object* v___x_409_; lean_object* v_v_410_; lean_object* v___y_411_; uint8_t v___y_412_; 
v___x_409_ = l_Lake_instImpl_00___x40_Lake_Config_Package_1275829001____hygCtx___hyg_12_;
v_v_410_ = lean_array_uget_borrowed(v_bs_400_, v_i_399_);
lean_inc(v_v_410_);
{
struct lean_results_1 _res = l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck___redArg(v_env_395_, v_opts_396_, v___x_409_, v_v_410_);
v___y_411_ = _res.v0;
v___y_412_ = _res.v1;
}
if (v___y_412_ == 0)
{
uint8_t v___x_413_; lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; 
lean_dec_ref(v_bs_400_);
lean_dec(v___x_397_);
v___x_413_ = 3;
v___x_414_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_414_, 0, v___y_411_);
lean_ctor_set_uint8(v___x_414_, sizeof(void*)*1, v___x_413_);
v___x_415_ = lean_array_get_size(v___y_401_);
v___x_416_ = lean_array_push(v___y_401_, v___x_414_);
v_a_404_ = v___x_415_;
v_a_405_ = v___x_416_;
goto v___jp_403_;
}
else
{
lean_object* v_pkg_417_; lean_object* v_fn_418_; uint8_t v___x_419_; 
v_pkg_417_ = lean_ctor_get(v___y_411_, 0);
lean_inc(v_pkg_417_);
v_fn_418_ = lean_ctor_get(v___y_411_, 1);
lean_inc_ref(v_fn_418_);
lean_dec(v___y_411_);
v___x_419_ = lean_name_eq(v_pkg_417_, v___x_397_);
if (v___x_419_ == 0)
{
lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___x_426_; lean_object* v___x_427_; lean_object* v___x_428_; uint8_t v___x_429_; lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_432_; 
lean_dec_ref(v_fn_418_);
lean_dec_ref(v_bs_400_);
v___x_420_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__9___closed__0));
v___x_421_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_pkg_417_, v___x_407_);
v___x_422_ = lean_string_append(v___x_420_, v___x_421_);
lean_dec_ref(v___x_421_);
v___x_423_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__9___closed__1));
v___x_424_ = lean_string_append(v___x_422_, v___x_423_);
v___x_425_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_397_, v___x_407_);
v___x_426_ = lean_string_append(v___x_424_, v___x_425_);
lean_dec_ref(v___x_425_);
v___x_427_ = ((lean_object*)(l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck___redArg___closed__1));
v___x_428_ = lean_string_append(v___x_426_, v___x_427_);
v___x_429_ = 3;
v___x_430_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_430_, 0, v___x_428_);
lean_ctor_set_uint8(v___x_430_, sizeof(void*)*1, v___x_429_);
v___x_431_ = lean_array_get_size(v___y_401_);
v___x_432_ = lean_array_push(v___y_401_, v___x_430_);
v_a_404_ = v___x_431_;
v_a_405_ = v___x_432_;
goto v___jp_403_;
}
else
{
lean_object* v___x_433_; lean_object* v_bs_x27_434_; size_t v___x_435_; size_t v___x_436_; lean_object* v___x_437_; 
lean_dec(v_pkg_417_);
v___x_433_ = lean_unsigned_to_nat(0u);
v_bs_x27_434_ = lean_array_uset(v_bs_400_, v_i_399_, v___x_433_);
v___x_435_ = ((size_t)1ULL);
v___x_436_ = lean_usize_add(v_i_399_, v___x_435_);
v___x_437_ = lean_array_uset(v_bs_x27_434_, v_i_399_, v_fn_418_);
v_i_399_ = v___x_436_;
v_bs_400_ = v___x_437_;
goto _start;
}
}
}
v___jp_403_:
{
lean_object* v___x_406_; 
v___x_406_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_406_, 0, v_a_404_);
lean_ctor_set(v___x_406_, 1, v_a_405_);
return v___x_406_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__9___boxed(lean_object* v_env_439_, lean_object* v_opts_440_, lean_object* v___x_441_, lean_object* v_sz_442_, lean_object* v_i_443_, lean_object* v_bs_444_, lean_object* v___y_445_, lean_object* v___y_446_){
_start:
{
size_t v_sz_boxed_447_; size_t v_i_boxed_448_; lean_object* v_res_449_; 
v_sz_boxed_447_ = lean_unbox_usize(v_sz_442_);
lean_dec(v_sz_442_);
v_i_boxed_448_ = lean_unbox_usize(v_i_443_);
lean_dec(v_i_443_);
v_res_449_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__9(v_env_439_, v_opts_440_, v___x_441_, v_sz_boxed_447_, v_i_boxed_448_, v_bs_444_, v___y_445_);
lean_dec_ref(v_opts_440_);
lean_dec_ref(v_env_439_);
return v_res_449_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x3f___at___00Lake_LakefileConfig_loadFromEnv_spec__1___redArg(lean_object* v_t_450_, lean_object* v_k_451_){
_start:
{
if (!lean_is_scalar(v_t_450_))
{
lean_object* v_k_452_; lean_object* v_v_453_; lean_object* v_l_454_; lean_object* v_r_455_; uint8_t v___x_456_; 
v_k_452_ = lean_ctor_get(v_t_450_, 1);
v_v_453_ = lean_ctor_get(v_t_450_, 2);
v_l_454_ = lean_ctor_get(v_t_450_, 3);
v_r_455_ = lean_ctor_get(v_t_450_, 4);
v___x_456_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_451_, v_k_452_);
switch(v___x_456_)
{
case 0:
{
v_t_450_ = v_l_454_;
goto _start;
}
case 1:
{
lean_object* v___x_458_; 
lean_inc(v_v_453_);
v___x_458_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_458_, 0, v_v_453_);
return v___x_458_;
}
case 2:
{
v_t_450_ = v_r_455_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_460_; 
v___x_460_ = lean_box(0);
return v___x_460_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x3f___at___00Lake_LakefileConfig_loadFromEnv_spec__1___redArg___boxed(lean_object* v_t_461_, lean_object* v_k_462_){
_start:
{
lean_object* v_res_463_; 
v_res_463_ = l_Std_DTreeMap_Internal_Impl_get_x3f___at___00Lake_LakefileConfig_loadFromEnv_spec__1___redArg(v_t_461_, v_k_462_);
lean_dec(v_k_462_);
lean_dec(v_t_461_);
return v_res_463_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_LakefileConfig_loadFromEnv_spec__2___redArg(lean_object* v_k_464_, lean_object* v_v_465_, lean_object* v_t_466_){
_start:
{
if (!lean_is_scalar(v_t_466_))
{
lean_object* v_size_467_; lean_object* v_k_468_; lean_object* v_v_469_; lean_object* v_l_470_; lean_object* v_r_471_; lean_object* v___x_473_; uint8_t v_isShared_474_; uint8_t v_isSharedCheck_733_; 
v_size_467_ = lean_ctor_get(v_t_466_, 0);
v_k_468_ = lean_ctor_get(v_t_466_, 1);
v_v_469_ = lean_ctor_get(v_t_466_, 2);
v_l_470_ = lean_ctor_get(v_t_466_, 3);
v_r_471_ = lean_ctor_get(v_t_466_, 4);
v_isSharedCheck_733_ = !lean_is_exclusive(v_t_466_);
if (v_isSharedCheck_733_ == 0)
{
v___x_473_ = v_t_466_;
v_isShared_474_ = v_isSharedCheck_733_;
goto v_resetjp_472_;
}
else
{
lean_inc(v_r_471_);
lean_inc(v_l_470_);
lean_inc(v_v_469_);
lean_inc(v_k_468_);
lean_inc(v_size_467_);
lean_dec(v_t_466_);
v___x_473_ = lean_box(0);
v_isShared_474_ = v_isSharedCheck_733_;
goto v_resetjp_472_;
}
v_resetjp_472_:
{
uint8_t v___x_475_; 
v___x_475_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_464_, v_k_468_);
switch(v___x_475_)
{
case 0:
{
lean_object* v_impl_476_; lean_object* v___x_477_; 
lean_dec(v_size_467_);
v_impl_476_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_LakefileConfig_loadFromEnv_spec__2___redArg(v_k_464_, v_v_465_, v_l_470_);
v___x_477_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_471_))
{
lean_object* v_size_478_; lean_object* v_size_479_; lean_object* v_k_480_; lean_object* v_v_481_; lean_object* v_l_482_; lean_object* v_r_483_; lean_object* v___x_484_; lean_object* v___x_485_; uint8_t v___x_486_; 
v_size_478_ = lean_ctor_get(v_r_471_, 0);
v_size_479_ = lean_ctor_get(v_impl_476_, 0);
v_k_480_ = lean_ctor_get(v_impl_476_, 1);
v_v_481_ = lean_ctor_get(v_impl_476_, 2);
v_l_482_ = lean_ctor_get(v_impl_476_, 3);
v_r_483_ = lean_ctor_get(v_impl_476_, 4);
lean_inc(v_r_483_);
v___x_484_ = lean_unsigned_to_nat(3u);
v___x_485_ = lean_nat_mul(v___x_484_, v_size_478_);
v___x_486_ = lean_nat_dec_lt(v___x_485_, v_size_479_);
lean_dec(v___x_485_);
if (v___x_486_ == 0)
{
lean_object* v___x_487_; lean_object* v___x_488_; lean_object* v___x_490_; 
lean_dec(v_r_483_);
v___x_487_ = lean_nat_add(v___x_477_, v_size_479_);
v___x_488_ = lean_nat_add(v___x_487_, v_size_478_);
lean_dec(v___x_487_);
if (v_isShared_474_ == 0)
{
lean_ctor_set(v___x_473_, 3, v_impl_476_);
lean_ctor_set(v___x_473_, 0, v___x_488_);
v___x_490_ = v___x_473_;
goto v_reusejp_489_;
}
else
{
lean_object* v_reuseFailAlloc_491_; 
v_reuseFailAlloc_491_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_491_, 0, v___x_488_);
lean_ctor_set(v_reuseFailAlloc_491_, 1, v_k_468_);
lean_ctor_set(v_reuseFailAlloc_491_, 2, v_v_469_);
lean_ctor_set(v_reuseFailAlloc_491_, 3, v_impl_476_);
lean_ctor_set(v_reuseFailAlloc_491_, 4, v_r_471_);
v___x_490_ = v_reuseFailAlloc_491_;
goto v_reusejp_489_;
}
v_reusejp_489_:
{
return v___x_490_;
}
}
else
{
lean_object* v___x_493_; uint8_t v_isShared_494_; uint8_t v_isSharedCheck_548_; 
lean_inc(v_l_482_);
lean_inc(v_v_481_);
lean_inc(v_k_480_);
lean_inc(v_size_479_);
v_isSharedCheck_548_ = !lean_is_exclusive(v_impl_476_);
if (v_isSharedCheck_548_ == 0)
{
lean_object* v_unused_549_; lean_object* v_unused_550_; lean_object* v_unused_551_; lean_object* v_unused_552_; lean_object* v_unused_553_; 
v_unused_549_ = lean_ctor_get(v_impl_476_, 4);
lean_dec(v_unused_549_);
v_unused_550_ = lean_ctor_get(v_impl_476_, 3);
lean_dec(v_unused_550_);
v_unused_551_ = lean_ctor_get(v_impl_476_, 2);
lean_dec(v_unused_551_);
v_unused_552_ = lean_ctor_get(v_impl_476_, 1);
lean_dec(v_unused_552_);
v_unused_553_ = lean_ctor_get(v_impl_476_, 0);
lean_dec(v_unused_553_);
v___x_493_ = v_impl_476_;
v_isShared_494_ = v_isSharedCheck_548_;
goto v_resetjp_492_;
}
else
{
lean_dec(v_impl_476_);
v___x_493_ = lean_box(0);
v_isShared_494_ = v_isSharedCheck_548_;
goto v_resetjp_492_;
}
v_resetjp_492_:
{
lean_object* v_size_495_; lean_object* v_size_496_; lean_object* v_k_497_; lean_object* v_v_498_; lean_object* v_l_499_; lean_object* v_r_500_; lean_object* v___x_501_; lean_object* v___x_502_; uint8_t v___x_503_; 
v_size_495_ = lean_ctor_get(v_l_482_, 0);
v_size_496_ = lean_ctor_get(v_r_483_, 0);
v_k_497_ = lean_ctor_get(v_r_483_, 1);
v_v_498_ = lean_ctor_get(v_r_483_, 2);
v_l_499_ = lean_ctor_get(v_r_483_, 3);
v_r_500_ = lean_ctor_get(v_r_483_, 4);
v___x_501_ = lean_unsigned_to_nat(2u);
v___x_502_ = lean_nat_mul(v___x_501_, v_size_495_);
v___x_503_ = lean_nat_dec_lt(v_size_496_, v___x_502_);
lean_dec(v___x_502_);
if (v___x_503_ == 0)
{
lean_object* v___x_505_; uint8_t v_isShared_506_; uint8_t v_isSharedCheck_532_; 
lean_inc(v_r_500_);
lean_inc(v_l_499_);
lean_inc(v_v_498_);
lean_inc(v_k_497_);
v_isSharedCheck_532_ = !lean_is_exclusive(v_r_483_);
if (v_isSharedCheck_532_ == 0)
{
lean_object* v_unused_533_; lean_object* v_unused_534_; lean_object* v_unused_535_; lean_object* v_unused_536_; lean_object* v_unused_537_; 
v_unused_533_ = lean_ctor_get(v_r_483_, 4);
lean_dec(v_unused_533_);
v_unused_534_ = lean_ctor_get(v_r_483_, 3);
lean_dec(v_unused_534_);
v_unused_535_ = lean_ctor_get(v_r_483_, 2);
lean_dec(v_unused_535_);
v_unused_536_ = lean_ctor_get(v_r_483_, 1);
lean_dec(v_unused_536_);
v_unused_537_ = lean_ctor_get(v_r_483_, 0);
lean_dec(v_unused_537_);
v___x_505_ = v_r_483_;
v_isShared_506_ = v_isSharedCheck_532_;
goto v_resetjp_504_;
}
else
{
lean_dec(v_r_483_);
v___x_505_ = lean_box(0);
v_isShared_506_ = v_isSharedCheck_532_;
goto v_resetjp_504_;
}
v_resetjp_504_:
{
lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___y_510_; lean_object* v___y_511_; lean_object* v___y_512_; lean_object* v___x_520_; lean_object* v___y_522_; 
v___x_507_ = lean_nat_add(v___x_477_, v_size_479_);
lean_dec(v_size_479_);
v___x_508_ = lean_nat_add(v___x_507_, v_size_478_);
lean_dec(v___x_507_);
v___x_520_ = lean_nat_add(v___x_477_, v_size_495_);
if (!lean_is_scalar(v_l_499_))
{
lean_object* v_size_530_; 
v_size_530_ = lean_ctor_get(v_l_499_, 0);
lean_inc(v_size_530_);
v___y_522_ = v_size_530_;
goto v___jp_521_;
}
else
{
lean_object* v___x_531_; 
v___x_531_ = lean_unsigned_to_nat(0u);
v___y_522_ = v___x_531_;
goto v___jp_521_;
}
v___jp_509_:
{
lean_object* v___x_513_; lean_object* v___x_515_; 
v___x_513_ = lean_nat_add(v___y_511_, v___y_512_);
lean_dec(v___y_512_);
lean_dec(v___y_511_);
if (v_isShared_506_ == 0)
{
lean_ctor_set(v___x_505_, 4, v_r_471_);
lean_ctor_set(v___x_505_, 3, v_r_500_);
lean_ctor_set(v___x_505_, 2, v_v_469_);
lean_ctor_set(v___x_505_, 1, v_k_468_);
lean_ctor_set(v___x_505_, 0, v___x_513_);
v___x_515_ = v___x_505_;
goto v_reusejp_514_;
}
else
{
lean_object* v_reuseFailAlloc_519_; 
v_reuseFailAlloc_519_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_519_, 0, v___x_513_);
lean_ctor_set(v_reuseFailAlloc_519_, 1, v_k_468_);
lean_ctor_set(v_reuseFailAlloc_519_, 2, v_v_469_);
lean_ctor_set(v_reuseFailAlloc_519_, 3, v_r_500_);
lean_ctor_set(v_reuseFailAlloc_519_, 4, v_r_471_);
v___x_515_ = v_reuseFailAlloc_519_;
goto v_reusejp_514_;
}
v_reusejp_514_:
{
lean_object* v___x_517_; 
if (v_isShared_494_ == 0)
{
lean_ctor_set(v___x_493_, 4, v___x_515_);
lean_ctor_set(v___x_493_, 3, v___y_510_);
lean_ctor_set(v___x_493_, 2, v_v_498_);
lean_ctor_set(v___x_493_, 1, v_k_497_);
lean_ctor_set(v___x_493_, 0, v___x_508_);
v___x_517_ = v___x_493_;
goto v_reusejp_516_;
}
else
{
lean_object* v_reuseFailAlloc_518_; 
v_reuseFailAlloc_518_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_518_, 0, v___x_508_);
lean_ctor_set(v_reuseFailAlloc_518_, 1, v_k_497_);
lean_ctor_set(v_reuseFailAlloc_518_, 2, v_v_498_);
lean_ctor_set(v_reuseFailAlloc_518_, 3, v___y_510_);
lean_ctor_set(v_reuseFailAlloc_518_, 4, v___x_515_);
v___x_517_ = v_reuseFailAlloc_518_;
goto v_reusejp_516_;
}
v_reusejp_516_:
{
return v___x_517_;
}
}
}
v___jp_521_:
{
lean_object* v___x_523_; lean_object* v___x_525_; 
v___x_523_ = lean_nat_add(v___x_520_, v___y_522_);
lean_dec(v___y_522_);
lean_dec(v___x_520_);
if (v_isShared_474_ == 0)
{
lean_ctor_set(v___x_473_, 4, v_l_499_);
lean_ctor_set(v___x_473_, 3, v_l_482_);
lean_ctor_set(v___x_473_, 2, v_v_481_);
lean_ctor_set(v___x_473_, 1, v_k_480_);
lean_ctor_set(v___x_473_, 0, v___x_523_);
v___x_525_ = v___x_473_;
goto v_reusejp_524_;
}
else
{
lean_object* v_reuseFailAlloc_529_; 
v_reuseFailAlloc_529_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_529_, 0, v___x_523_);
lean_ctor_set(v_reuseFailAlloc_529_, 1, v_k_480_);
lean_ctor_set(v_reuseFailAlloc_529_, 2, v_v_481_);
lean_ctor_set(v_reuseFailAlloc_529_, 3, v_l_482_);
lean_ctor_set(v_reuseFailAlloc_529_, 4, v_l_499_);
v___x_525_ = v_reuseFailAlloc_529_;
goto v_reusejp_524_;
}
v_reusejp_524_:
{
lean_object* v___x_526_; 
v___x_526_ = lean_nat_add(v___x_477_, v_size_478_);
if (!lean_is_scalar(v_r_500_))
{
lean_object* v_size_527_; 
v_size_527_ = lean_ctor_get(v_r_500_, 0);
lean_inc(v_size_527_);
v___y_510_ = v___x_525_;
v___y_511_ = v___x_526_;
v___y_512_ = v_size_527_;
goto v___jp_509_;
}
else
{
lean_object* v___x_528_; 
v___x_528_ = lean_unsigned_to_nat(0u);
v___y_510_ = v___x_525_;
v___y_511_ = v___x_526_;
v___y_512_ = v___x_528_;
goto v___jp_509_;
}
}
}
}
}
else
{
lean_object* v___x_538_; lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_543_; 
v___x_538_ = lean_nat_add(v___x_477_, v_size_479_);
lean_dec(v_size_479_);
v___x_539_ = lean_nat_add(v___x_538_, v_size_478_);
lean_dec(v___x_538_);
v___x_540_ = lean_nat_add(v___x_477_, v_size_478_);
v___x_541_ = lean_nat_add(v___x_540_, v_size_496_);
lean_dec(v___x_540_);
if (v_isShared_494_ == 0)
{
lean_ctor_set(v___x_493_, 4, v_r_471_);
lean_ctor_set(v___x_493_, 3, v_r_483_);
lean_ctor_set(v___x_493_, 2, v_v_469_);
lean_ctor_set(v___x_493_, 1, v_k_468_);
lean_ctor_set(v___x_493_, 0, v___x_541_);
v___x_543_ = v___x_493_;
goto v_reusejp_542_;
}
else
{
lean_object* v_reuseFailAlloc_547_; 
v_reuseFailAlloc_547_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_547_, 0, v___x_541_);
lean_ctor_set(v_reuseFailAlloc_547_, 1, v_k_468_);
lean_ctor_set(v_reuseFailAlloc_547_, 2, v_v_469_);
lean_ctor_set(v_reuseFailAlloc_547_, 3, v_r_483_);
lean_ctor_set(v_reuseFailAlloc_547_, 4, v_r_471_);
v___x_543_ = v_reuseFailAlloc_547_;
goto v_reusejp_542_;
}
v_reusejp_542_:
{
lean_object* v___x_545_; 
if (v_isShared_474_ == 0)
{
lean_ctor_set(v___x_473_, 4, v___x_543_);
lean_ctor_set(v___x_473_, 3, v_l_482_);
lean_ctor_set(v___x_473_, 2, v_v_481_);
lean_ctor_set(v___x_473_, 1, v_k_480_);
lean_ctor_set(v___x_473_, 0, v___x_539_);
v___x_545_ = v___x_473_;
goto v_reusejp_544_;
}
else
{
lean_object* v_reuseFailAlloc_546_; 
v_reuseFailAlloc_546_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_546_, 0, v___x_539_);
lean_ctor_set(v_reuseFailAlloc_546_, 1, v_k_480_);
lean_ctor_set(v_reuseFailAlloc_546_, 2, v_v_481_);
lean_ctor_set(v_reuseFailAlloc_546_, 3, v_l_482_);
lean_ctor_set(v_reuseFailAlloc_546_, 4, v___x_543_);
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
else
{
lean_object* v_l_554_; 
v_l_554_ = lean_ctor_get(v_impl_476_, 3);
if (!lean_is_scalar(v_l_554_))
{
lean_object* v_r_555_; lean_object* v_k_556_; lean_object* v_v_557_; lean_object* v___x_559_; uint8_t v_isShared_560_; uint8_t v_isSharedCheck_568_; 
lean_inc_ref(v_l_554_);
v_r_555_ = lean_ctor_get(v_impl_476_, 4);
v_k_556_ = lean_ctor_get(v_impl_476_, 1);
v_v_557_ = lean_ctor_get(v_impl_476_, 2);
v_isSharedCheck_568_ = !lean_is_exclusive(v_impl_476_);
if (v_isSharedCheck_568_ == 0)
{
lean_object* v_unused_569_; lean_object* v_unused_570_; 
v_unused_569_ = lean_ctor_get(v_impl_476_, 3);
lean_dec(v_unused_569_);
v_unused_570_ = lean_ctor_get(v_impl_476_, 0);
lean_dec(v_unused_570_);
v___x_559_ = v_impl_476_;
v_isShared_560_ = v_isSharedCheck_568_;
goto v_resetjp_558_;
}
else
{
lean_inc(v_r_555_);
lean_inc(v_v_557_);
lean_inc(v_k_556_);
lean_dec(v_impl_476_);
v___x_559_ = lean_box(0);
v_isShared_560_ = v_isSharedCheck_568_;
goto v_resetjp_558_;
}
v_resetjp_558_:
{
lean_object* v___x_561_; lean_object* v___x_563_; 
v___x_561_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_555_);
if (v_isShared_560_ == 0)
{
lean_ctor_set(v___x_559_, 3, v_r_555_);
lean_ctor_set(v___x_559_, 2, v_v_469_);
lean_ctor_set(v___x_559_, 1, v_k_468_);
lean_ctor_set(v___x_559_, 0, v___x_477_);
v___x_563_ = v___x_559_;
goto v_reusejp_562_;
}
else
{
lean_object* v_reuseFailAlloc_567_; 
v_reuseFailAlloc_567_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_567_, 0, v___x_477_);
lean_ctor_set(v_reuseFailAlloc_567_, 1, v_k_468_);
lean_ctor_set(v_reuseFailAlloc_567_, 2, v_v_469_);
lean_ctor_set(v_reuseFailAlloc_567_, 3, v_r_555_);
lean_ctor_set(v_reuseFailAlloc_567_, 4, v_r_555_);
v___x_563_ = v_reuseFailAlloc_567_;
goto v_reusejp_562_;
}
v_reusejp_562_:
{
lean_object* v___x_565_; 
if (v_isShared_474_ == 0)
{
lean_ctor_set(v___x_473_, 4, v___x_563_);
lean_ctor_set(v___x_473_, 3, v_l_554_);
lean_ctor_set(v___x_473_, 2, v_v_557_);
lean_ctor_set(v___x_473_, 1, v_k_556_);
lean_ctor_set(v___x_473_, 0, v___x_561_);
v___x_565_ = v___x_473_;
goto v_reusejp_564_;
}
else
{
lean_object* v_reuseFailAlloc_566_; 
v_reuseFailAlloc_566_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_566_, 0, v___x_561_);
lean_ctor_set(v_reuseFailAlloc_566_, 1, v_k_556_);
lean_ctor_set(v_reuseFailAlloc_566_, 2, v_v_557_);
lean_ctor_set(v_reuseFailAlloc_566_, 3, v_l_554_);
lean_ctor_set(v_reuseFailAlloc_566_, 4, v___x_563_);
v___x_565_ = v_reuseFailAlloc_566_;
goto v_reusejp_564_;
}
v_reusejp_564_:
{
return v___x_565_;
}
}
}
}
else
{
lean_object* v_r_571_; 
v_r_571_ = lean_ctor_get(v_impl_476_, 4);
lean_inc(v_r_571_);
if (!lean_is_scalar(v_r_571_))
{
lean_object* v_k_572_; lean_object* v_v_573_; lean_object* v___x_575_; uint8_t v_isShared_576_; uint8_t v_isSharedCheck_596_; 
lean_inc(v_l_554_);
v_k_572_ = lean_ctor_get(v_impl_476_, 1);
v_v_573_ = lean_ctor_get(v_impl_476_, 2);
v_isSharedCheck_596_ = !lean_is_exclusive(v_impl_476_);
if (v_isSharedCheck_596_ == 0)
{
lean_object* v_unused_597_; lean_object* v_unused_598_; lean_object* v_unused_599_; 
v_unused_597_ = lean_ctor_get(v_impl_476_, 4);
lean_dec(v_unused_597_);
v_unused_598_ = lean_ctor_get(v_impl_476_, 3);
lean_dec(v_unused_598_);
v_unused_599_ = lean_ctor_get(v_impl_476_, 0);
lean_dec(v_unused_599_);
v___x_575_ = v_impl_476_;
v_isShared_576_ = v_isSharedCheck_596_;
goto v_resetjp_574_;
}
else
{
lean_inc(v_v_573_);
lean_inc(v_k_572_);
lean_dec(v_impl_476_);
v___x_575_ = lean_box(0);
v_isShared_576_ = v_isSharedCheck_596_;
goto v_resetjp_574_;
}
v_resetjp_574_:
{
lean_object* v_k_577_; lean_object* v_v_578_; lean_object* v___x_580_; uint8_t v_isShared_581_; uint8_t v_isSharedCheck_592_; 
v_k_577_ = lean_ctor_get(v_r_571_, 1);
v_v_578_ = lean_ctor_get(v_r_571_, 2);
v_isSharedCheck_592_ = !lean_is_exclusive(v_r_571_);
if (v_isSharedCheck_592_ == 0)
{
lean_object* v_unused_593_; lean_object* v_unused_594_; lean_object* v_unused_595_; 
v_unused_593_ = lean_ctor_get(v_r_571_, 4);
lean_dec(v_unused_593_);
v_unused_594_ = lean_ctor_get(v_r_571_, 3);
lean_dec(v_unused_594_);
v_unused_595_ = lean_ctor_get(v_r_571_, 0);
lean_dec(v_unused_595_);
v___x_580_ = v_r_571_;
v_isShared_581_ = v_isSharedCheck_592_;
goto v_resetjp_579_;
}
else
{
lean_inc(v_v_578_);
lean_inc(v_k_577_);
lean_dec(v_r_571_);
v___x_580_ = lean_box(0);
v_isShared_581_ = v_isSharedCheck_592_;
goto v_resetjp_579_;
}
v_resetjp_579_:
{
lean_object* v___x_582_; lean_object* v___x_584_; 
v___x_582_ = lean_unsigned_to_nat(3u);
if (v_isShared_581_ == 0)
{
lean_ctor_set(v___x_580_, 4, v_l_554_);
lean_ctor_set(v___x_580_, 3, v_l_554_);
lean_ctor_set(v___x_580_, 2, v_v_573_);
lean_ctor_set(v___x_580_, 1, v_k_572_);
lean_ctor_set(v___x_580_, 0, v___x_477_);
v___x_584_ = v___x_580_;
goto v_reusejp_583_;
}
else
{
lean_object* v_reuseFailAlloc_591_; 
v_reuseFailAlloc_591_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_591_, 0, v___x_477_);
lean_ctor_set(v_reuseFailAlloc_591_, 1, v_k_572_);
lean_ctor_set(v_reuseFailAlloc_591_, 2, v_v_573_);
lean_ctor_set(v_reuseFailAlloc_591_, 3, v_l_554_);
lean_ctor_set(v_reuseFailAlloc_591_, 4, v_l_554_);
v___x_584_ = v_reuseFailAlloc_591_;
goto v_reusejp_583_;
}
v_reusejp_583_:
{
lean_object* v___x_586_; 
if (v_isShared_576_ == 0)
{
lean_ctor_set(v___x_575_, 4, v_l_554_);
lean_ctor_set(v___x_575_, 2, v_v_469_);
lean_ctor_set(v___x_575_, 1, v_k_468_);
lean_ctor_set(v___x_575_, 0, v___x_477_);
v___x_586_ = v___x_575_;
goto v_reusejp_585_;
}
else
{
lean_object* v_reuseFailAlloc_590_; 
v_reuseFailAlloc_590_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_590_, 0, v___x_477_);
lean_ctor_set(v_reuseFailAlloc_590_, 1, v_k_468_);
lean_ctor_set(v_reuseFailAlloc_590_, 2, v_v_469_);
lean_ctor_set(v_reuseFailAlloc_590_, 3, v_l_554_);
lean_ctor_set(v_reuseFailAlloc_590_, 4, v_l_554_);
v___x_586_ = v_reuseFailAlloc_590_;
goto v_reusejp_585_;
}
v_reusejp_585_:
{
lean_object* v___x_588_; 
if (v_isShared_474_ == 0)
{
lean_ctor_set(v___x_473_, 4, v___x_586_);
lean_ctor_set(v___x_473_, 3, v___x_584_);
lean_ctor_set(v___x_473_, 2, v_v_578_);
lean_ctor_set(v___x_473_, 1, v_k_577_);
lean_ctor_set(v___x_473_, 0, v___x_582_);
v___x_588_ = v___x_473_;
goto v_reusejp_587_;
}
else
{
lean_object* v_reuseFailAlloc_589_; 
v_reuseFailAlloc_589_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_589_, 0, v___x_582_);
lean_ctor_set(v_reuseFailAlloc_589_, 1, v_k_577_);
lean_ctor_set(v_reuseFailAlloc_589_, 2, v_v_578_);
lean_ctor_set(v_reuseFailAlloc_589_, 3, v___x_584_);
lean_ctor_set(v_reuseFailAlloc_589_, 4, v___x_586_);
v___x_588_ = v_reuseFailAlloc_589_;
goto v_reusejp_587_;
}
v_reusejp_587_:
{
return v___x_588_;
}
}
}
}
}
}
else
{
lean_object* v___x_600_; lean_object* v___x_602_; 
v___x_600_ = lean_unsigned_to_nat(2u);
if (v_isShared_474_ == 0)
{
lean_ctor_set(v___x_473_, 4, v_r_571_);
lean_ctor_set(v___x_473_, 3, v_impl_476_);
lean_ctor_set(v___x_473_, 0, v___x_600_);
v___x_602_ = v___x_473_;
goto v_reusejp_601_;
}
else
{
lean_object* v_reuseFailAlloc_603_; 
v_reuseFailAlloc_603_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_603_, 0, v___x_600_);
lean_ctor_set(v_reuseFailAlloc_603_, 1, v_k_468_);
lean_ctor_set(v_reuseFailAlloc_603_, 2, v_v_469_);
lean_ctor_set(v_reuseFailAlloc_603_, 3, v_impl_476_);
lean_ctor_set(v_reuseFailAlloc_603_, 4, v_r_571_);
v___x_602_ = v_reuseFailAlloc_603_;
goto v_reusejp_601_;
}
v_reusejp_601_:
{
return v___x_602_;
}
}
}
}
}
case 1:
{
lean_object* v___x_605_; 
lean_dec(v_v_469_);
lean_dec(v_k_468_);
if (v_isShared_474_ == 0)
{
lean_ctor_set(v___x_473_, 2, v_v_465_);
lean_ctor_set(v___x_473_, 1, v_k_464_);
v___x_605_ = v___x_473_;
goto v_reusejp_604_;
}
else
{
lean_object* v_reuseFailAlloc_606_; 
v_reuseFailAlloc_606_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_606_, 0, v_size_467_);
lean_ctor_set(v_reuseFailAlloc_606_, 1, v_k_464_);
lean_ctor_set(v_reuseFailAlloc_606_, 2, v_v_465_);
lean_ctor_set(v_reuseFailAlloc_606_, 3, v_l_470_);
lean_ctor_set(v_reuseFailAlloc_606_, 4, v_r_471_);
v___x_605_ = v_reuseFailAlloc_606_;
goto v_reusejp_604_;
}
v_reusejp_604_:
{
return v___x_605_;
}
}
case 2:
{
lean_object* v_impl_607_; lean_object* v___x_608_; 
lean_dec(v_size_467_);
v_impl_607_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_LakefileConfig_loadFromEnv_spec__2___redArg(v_k_464_, v_v_465_, v_r_471_);
v___x_608_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_470_))
{
lean_object* v_size_609_; lean_object* v_size_610_; lean_object* v_k_611_; lean_object* v_v_612_; lean_object* v_l_613_; lean_object* v_r_614_; lean_object* v___x_615_; lean_object* v___x_616_; uint8_t v___x_617_; 
v_size_609_ = lean_ctor_get(v_l_470_, 0);
v_size_610_ = lean_ctor_get(v_impl_607_, 0);
v_k_611_ = lean_ctor_get(v_impl_607_, 1);
v_v_612_ = lean_ctor_get(v_impl_607_, 2);
v_l_613_ = lean_ctor_get(v_impl_607_, 3);
lean_inc(v_l_613_);
v_r_614_ = lean_ctor_get(v_impl_607_, 4);
v___x_615_ = lean_unsigned_to_nat(3u);
v___x_616_ = lean_nat_mul(v___x_615_, v_size_609_);
v___x_617_ = lean_nat_dec_lt(v___x_616_, v_size_610_);
lean_dec(v___x_616_);
if (v___x_617_ == 0)
{
lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_621_; 
lean_dec(v_l_613_);
v___x_618_ = lean_nat_add(v___x_608_, v_size_609_);
v___x_619_ = lean_nat_add(v___x_618_, v_size_610_);
lean_dec(v___x_618_);
if (v_isShared_474_ == 0)
{
lean_ctor_set(v___x_473_, 4, v_impl_607_);
lean_ctor_set(v___x_473_, 0, v___x_619_);
v___x_621_ = v___x_473_;
goto v_reusejp_620_;
}
else
{
lean_object* v_reuseFailAlloc_622_; 
v_reuseFailAlloc_622_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_622_, 0, v___x_619_);
lean_ctor_set(v_reuseFailAlloc_622_, 1, v_k_468_);
lean_ctor_set(v_reuseFailAlloc_622_, 2, v_v_469_);
lean_ctor_set(v_reuseFailAlloc_622_, 3, v_l_470_);
lean_ctor_set(v_reuseFailAlloc_622_, 4, v_impl_607_);
v___x_621_ = v_reuseFailAlloc_622_;
goto v_reusejp_620_;
}
v_reusejp_620_:
{
return v___x_621_;
}
}
else
{
lean_object* v___x_624_; uint8_t v_isShared_625_; uint8_t v_isSharedCheck_677_; 
lean_inc(v_r_614_);
lean_inc(v_v_612_);
lean_inc(v_k_611_);
lean_inc(v_size_610_);
v_isSharedCheck_677_ = !lean_is_exclusive(v_impl_607_);
if (v_isSharedCheck_677_ == 0)
{
lean_object* v_unused_678_; lean_object* v_unused_679_; lean_object* v_unused_680_; lean_object* v_unused_681_; lean_object* v_unused_682_; 
v_unused_678_ = lean_ctor_get(v_impl_607_, 4);
lean_dec(v_unused_678_);
v_unused_679_ = lean_ctor_get(v_impl_607_, 3);
lean_dec(v_unused_679_);
v_unused_680_ = lean_ctor_get(v_impl_607_, 2);
lean_dec(v_unused_680_);
v_unused_681_ = lean_ctor_get(v_impl_607_, 1);
lean_dec(v_unused_681_);
v_unused_682_ = lean_ctor_get(v_impl_607_, 0);
lean_dec(v_unused_682_);
v___x_624_ = v_impl_607_;
v_isShared_625_ = v_isSharedCheck_677_;
goto v_resetjp_623_;
}
else
{
lean_dec(v_impl_607_);
v___x_624_ = lean_box(0);
v_isShared_625_ = v_isSharedCheck_677_;
goto v_resetjp_623_;
}
v_resetjp_623_:
{
lean_object* v_size_626_; lean_object* v_k_627_; lean_object* v_v_628_; lean_object* v_l_629_; lean_object* v_r_630_; lean_object* v_size_631_; lean_object* v___x_632_; lean_object* v___x_633_; uint8_t v___x_634_; 
v_size_626_ = lean_ctor_get(v_l_613_, 0);
v_k_627_ = lean_ctor_get(v_l_613_, 1);
v_v_628_ = lean_ctor_get(v_l_613_, 2);
v_l_629_ = lean_ctor_get(v_l_613_, 3);
v_r_630_ = lean_ctor_get(v_l_613_, 4);
v_size_631_ = lean_ctor_get(v_r_614_, 0);
v___x_632_ = lean_unsigned_to_nat(2u);
v___x_633_ = lean_nat_mul(v___x_632_, v_size_631_);
v___x_634_ = lean_nat_dec_lt(v_size_626_, v___x_633_);
lean_dec(v___x_633_);
if (v___x_634_ == 0)
{
lean_object* v___x_636_; uint8_t v_isShared_637_; uint8_t v_isSharedCheck_662_; 
lean_inc(v_r_630_);
lean_inc(v_l_629_);
lean_inc(v_v_628_);
lean_inc(v_k_627_);
v_isSharedCheck_662_ = !lean_is_exclusive(v_l_613_);
if (v_isSharedCheck_662_ == 0)
{
lean_object* v_unused_663_; lean_object* v_unused_664_; lean_object* v_unused_665_; lean_object* v_unused_666_; lean_object* v_unused_667_; 
v_unused_663_ = lean_ctor_get(v_l_613_, 4);
lean_dec(v_unused_663_);
v_unused_664_ = lean_ctor_get(v_l_613_, 3);
lean_dec(v_unused_664_);
v_unused_665_ = lean_ctor_get(v_l_613_, 2);
lean_dec(v_unused_665_);
v_unused_666_ = lean_ctor_get(v_l_613_, 1);
lean_dec(v_unused_666_);
v_unused_667_ = lean_ctor_get(v_l_613_, 0);
lean_dec(v_unused_667_);
v___x_636_ = v_l_613_;
v_isShared_637_ = v_isSharedCheck_662_;
goto v_resetjp_635_;
}
else
{
lean_dec(v_l_613_);
v___x_636_ = lean_box(0);
v_isShared_637_ = v_isSharedCheck_662_;
goto v_resetjp_635_;
}
v_resetjp_635_:
{
lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v___y_641_; lean_object* v___y_642_; lean_object* v___y_643_; lean_object* v___y_652_; 
v___x_638_ = lean_nat_add(v___x_608_, v_size_609_);
v___x_639_ = lean_nat_add(v___x_638_, v_size_610_);
lean_dec(v_size_610_);
if (!lean_is_scalar(v_l_629_))
{
lean_object* v_size_660_; 
v_size_660_ = lean_ctor_get(v_l_629_, 0);
lean_inc(v_size_660_);
v___y_652_ = v_size_660_;
goto v___jp_651_;
}
else
{
lean_object* v___x_661_; 
v___x_661_ = lean_unsigned_to_nat(0u);
v___y_652_ = v___x_661_;
goto v___jp_651_;
}
v___jp_640_:
{
lean_object* v___x_644_; lean_object* v___x_646_; 
v___x_644_ = lean_nat_add(v___y_642_, v___y_643_);
lean_dec(v___y_643_);
lean_dec(v___y_642_);
if (v_isShared_637_ == 0)
{
lean_ctor_set(v___x_636_, 4, v_r_614_);
lean_ctor_set(v___x_636_, 3, v_r_630_);
lean_ctor_set(v___x_636_, 2, v_v_612_);
lean_ctor_set(v___x_636_, 1, v_k_611_);
lean_ctor_set(v___x_636_, 0, v___x_644_);
v___x_646_ = v___x_636_;
goto v_reusejp_645_;
}
else
{
lean_object* v_reuseFailAlloc_650_; 
v_reuseFailAlloc_650_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_650_, 0, v___x_644_);
lean_ctor_set(v_reuseFailAlloc_650_, 1, v_k_611_);
lean_ctor_set(v_reuseFailAlloc_650_, 2, v_v_612_);
lean_ctor_set(v_reuseFailAlloc_650_, 3, v_r_630_);
lean_ctor_set(v_reuseFailAlloc_650_, 4, v_r_614_);
v___x_646_ = v_reuseFailAlloc_650_;
goto v_reusejp_645_;
}
v_reusejp_645_:
{
lean_object* v___x_648_; 
if (v_isShared_625_ == 0)
{
lean_ctor_set(v___x_624_, 4, v___x_646_);
lean_ctor_set(v___x_624_, 3, v___y_641_);
lean_ctor_set(v___x_624_, 2, v_v_628_);
lean_ctor_set(v___x_624_, 1, v_k_627_);
lean_ctor_set(v___x_624_, 0, v___x_639_);
v___x_648_ = v___x_624_;
goto v_reusejp_647_;
}
else
{
lean_object* v_reuseFailAlloc_649_; 
v_reuseFailAlloc_649_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_649_, 0, v___x_639_);
lean_ctor_set(v_reuseFailAlloc_649_, 1, v_k_627_);
lean_ctor_set(v_reuseFailAlloc_649_, 2, v_v_628_);
lean_ctor_set(v_reuseFailAlloc_649_, 3, v___y_641_);
lean_ctor_set(v_reuseFailAlloc_649_, 4, v___x_646_);
v___x_648_ = v_reuseFailAlloc_649_;
goto v_reusejp_647_;
}
v_reusejp_647_:
{
return v___x_648_;
}
}
}
v___jp_651_:
{
lean_object* v___x_653_; lean_object* v___x_655_; 
v___x_653_ = lean_nat_add(v___x_638_, v___y_652_);
lean_dec(v___y_652_);
lean_dec(v___x_638_);
if (v_isShared_474_ == 0)
{
lean_ctor_set(v___x_473_, 4, v_l_629_);
lean_ctor_set(v___x_473_, 0, v___x_653_);
v___x_655_ = v___x_473_;
goto v_reusejp_654_;
}
else
{
lean_object* v_reuseFailAlloc_659_; 
v_reuseFailAlloc_659_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_659_, 0, v___x_653_);
lean_ctor_set(v_reuseFailAlloc_659_, 1, v_k_468_);
lean_ctor_set(v_reuseFailAlloc_659_, 2, v_v_469_);
lean_ctor_set(v_reuseFailAlloc_659_, 3, v_l_470_);
lean_ctor_set(v_reuseFailAlloc_659_, 4, v_l_629_);
v___x_655_ = v_reuseFailAlloc_659_;
goto v_reusejp_654_;
}
v_reusejp_654_:
{
lean_object* v___x_656_; 
v___x_656_ = lean_nat_add(v___x_608_, v_size_631_);
if (!lean_is_scalar(v_r_630_))
{
lean_object* v_size_657_; 
v_size_657_ = lean_ctor_get(v_r_630_, 0);
lean_inc(v_size_657_);
v___y_641_ = v___x_655_;
v___y_642_ = v___x_656_;
v___y_643_ = v_size_657_;
goto v___jp_640_;
}
else
{
lean_object* v___x_658_; 
v___x_658_ = lean_unsigned_to_nat(0u);
v___y_641_ = v___x_655_;
v___y_642_ = v___x_656_;
v___y_643_ = v___x_658_;
goto v___jp_640_;
}
}
}
}
}
else
{
lean_object* v___x_668_; lean_object* v___x_669_; lean_object* v___x_670_; lean_object* v___x_672_; 
v___x_668_ = lean_nat_add(v___x_608_, v_size_609_);
v___x_669_ = lean_nat_add(v___x_668_, v_size_610_);
lean_dec(v_size_610_);
v___x_670_ = lean_nat_add(v___x_668_, v_size_626_);
lean_dec(v___x_668_);
if (v_isShared_625_ == 0)
{
lean_ctor_set(v___x_624_, 4, v_l_613_);
lean_ctor_set(v___x_624_, 3, v_l_470_);
lean_ctor_set(v___x_624_, 2, v_v_469_);
lean_ctor_set(v___x_624_, 1, v_k_468_);
lean_ctor_set(v___x_624_, 0, v___x_670_);
v___x_672_ = v___x_624_;
goto v_reusejp_671_;
}
else
{
lean_object* v_reuseFailAlloc_676_; 
v_reuseFailAlloc_676_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_676_, 0, v___x_670_);
lean_ctor_set(v_reuseFailAlloc_676_, 1, v_k_468_);
lean_ctor_set(v_reuseFailAlloc_676_, 2, v_v_469_);
lean_ctor_set(v_reuseFailAlloc_676_, 3, v_l_470_);
lean_ctor_set(v_reuseFailAlloc_676_, 4, v_l_613_);
v___x_672_ = v_reuseFailAlloc_676_;
goto v_reusejp_671_;
}
v_reusejp_671_:
{
lean_object* v___x_674_; 
if (v_isShared_474_ == 0)
{
lean_ctor_set(v___x_473_, 4, v_r_614_);
lean_ctor_set(v___x_473_, 3, v___x_672_);
lean_ctor_set(v___x_473_, 2, v_v_612_);
lean_ctor_set(v___x_473_, 1, v_k_611_);
lean_ctor_set(v___x_473_, 0, v___x_669_);
v___x_674_ = v___x_473_;
goto v_reusejp_673_;
}
else
{
lean_object* v_reuseFailAlloc_675_; 
v_reuseFailAlloc_675_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_675_, 0, v___x_669_);
lean_ctor_set(v_reuseFailAlloc_675_, 1, v_k_611_);
lean_ctor_set(v_reuseFailAlloc_675_, 2, v_v_612_);
lean_ctor_set(v_reuseFailAlloc_675_, 3, v___x_672_);
lean_ctor_set(v_reuseFailAlloc_675_, 4, v_r_614_);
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
}
}
else
{
lean_object* v_l_683_; 
v_l_683_ = lean_ctor_get(v_impl_607_, 3);
lean_inc(v_l_683_);
if (!lean_is_scalar(v_l_683_))
{
lean_object* v_r_684_; lean_object* v_k_685_; lean_object* v_v_686_; lean_object* v___x_688_; uint8_t v_isShared_689_; uint8_t v_isSharedCheck_709_; 
v_r_684_ = lean_ctor_get(v_impl_607_, 4);
v_k_685_ = lean_ctor_get(v_impl_607_, 1);
v_v_686_ = lean_ctor_get(v_impl_607_, 2);
v_isSharedCheck_709_ = !lean_is_exclusive(v_impl_607_);
if (v_isSharedCheck_709_ == 0)
{
lean_object* v_unused_710_; lean_object* v_unused_711_; 
v_unused_710_ = lean_ctor_get(v_impl_607_, 3);
lean_dec(v_unused_710_);
v_unused_711_ = lean_ctor_get(v_impl_607_, 0);
lean_dec(v_unused_711_);
v___x_688_ = v_impl_607_;
v_isShared_689_ = v_isSharedCheck_709_;
goto v_resetjp_687_;
}
else
{
lean_inc(v_r_684_);
lean_inc(v_v_686_);
lean_inc(v_k_685_);
lean_dec(v_impl_607_);
v___x_688_ = lean_box(0);
v_isShared_689_ = v_isSharedCheck_709_;
goto v_resetjp_687_;
}
v_resetjp_687_:
{
lean_object* v_k_690_; lean_object* v_v_691_; lean_object* v___x_693_; uint8_t v_isShared_694_; uint8_t v_isSharedCheck_705_; 
v_k_690_ = lean_ctor_get(v_l_683_, 1);
v_v_691_ = lean_ctor_get(v_l_683_, 2);
v_isSharedCheck_705_ = !lean_is_exclusive(v_l_683_);
if (v_isSharedCheck_705_ == 0)
{
lean_object* v_unused_706_; lean_object* v_unused_707_; lean_object* v_unused_708_; 
v_unused_706_ = lean_ctor_get(v_l_683_, 4);
lean_dec(v_unused_706_);
v_unused_707_ = lean_ctor_get(v_l_683_, 3);
lean_dec(v_unused_707_);
v_unused_708_ = lean_ctor_get(v_l_683_, 0);
lean_dec(v_unused_708_);
v___x_693_ = v_l_683_;
v_isShared_694_ = v_isSharedCheck_705_;
goto v_resetjp_692_;
}
else
{
lean_inc(v_v_691_);
lean_inc(v_k_690_);
lean_dec(v_l_683_);
v___x_693_ = lean_box(0);
v_isShared_694_ = v_isSharedCheck_705_;
goto v_resetjp_692_;
}
v_resetjp_692_:
{
lean_object* v___x_695_; lean_object* v___x_697_; 
v___x_695_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_684_, 2);
if (v_isShared_694_ == 0)
{
lean_ctor_set(v___x_693_, 4, v_r_684_);
lean_ctor_set(v___x_693_, 3, v_r_684_);
lean_ctor_set(v___x_693_, 2, v_v_469_);
lean_ctor_set(v___x_693_, 1, v_k_468_);
lean_ctor_set(v___x_693_, 0, v___x_608_);
v___x_697_ = v___x_693_;
goto v_reusejp_696_;
}
else
{
lean_object* v_reuseFailAlloc_704_; 
v_reuseFailAlloc_704_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_704_, 0, v___x_608_);
lean_ctor_set(v_reuseFailAlloc_704_, 1, v_k_468_);
lean_ctor_set(v_reuseFailAlloc_704_, 2, v_v_469_);
lean_ctor_set(v_reuseFailAlloc_704_, 3, v_r_684_);
lean_ctor_set(v_reuseFailAlloc_704_, 4, v_r_684_);
v___x_697_ = v_reuseFailAlloc_704_;
goto v_reusejp_696_;
}
v_reusejp_696_:
{
lean_object* v___x_699_; 
lean_inc(v_r_684_);
if (v_isShared_689_ == 0)
{
lean_ctor_set(v___x_688_, 3, v_r_684_);
lean_ctor_set(v___x_688_, 0, v___x_608_);
v___x_699_ = v___x_688_;
goto v_reusejp_698_;
}
else
{
lean_object* v_reuseFailAlloc_703_; 
v_reuseFailAlloc_703_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_703_, 0, v___x_608_);
lean_ctor_set(v_reuseFailAlloc_703_, 1, v_k_685_);
lean_ctor_set(v_reuseFailAlloc_703_, 2, v_v_686_);
lean_ctor_set(v_reuseFailAlloc_703_, 3, v_r_684_);
lean_ctor_set(v_reuseFailAlloc_703_, 4, v_r_684_);
v___x_699_ = v_reuseFailAlloc_703_;
goto v_reusejp_698_;
}
v_reusejp_698_:
{
lean_object* v___x_701_; 
if (v_isShared_474_ == 0)
{
lean_ctor_set(v___x_473_, 4, v___x_699_);
lean_ctor_set(v___x_473_, 3, v___x_697_);
lean_ctor_set(v___x_473_, 2, v_v_691_);
lean_ctor_set(v___x_473_, 1, v_k_690_);
lean_ctor_set(v___x_473_, 0, v___x_695_);
v___x_701_ = v___x_473_;
goto v_reusejp_700_;
}
else
{
lean_object* v_reuseFailAlloc_702_; 
v_reuseFailAlloc_702_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_702_, 0, v___x_695_);
lean_ctor_set(v_reuseFailAlloc_702_, 1, v_k_690_);
lean_ctor_set(v_reuseFailAlloc_702_, 2, v_v_691_);
lean_ctor_set(v_reuseFailAlloc_702_, 3, v___x_697_);
lean_ctor_set(v_reuseFailAlloc_702_, 4, v___x_699_);
v___x_701_ = v_reuseFailAlloc_702_;
goto v_reusejp_700_;
}
v_reusejp_700_:
{
return v___x_701_;
}
}
}
}
}
}
else
{
lean_object* v_r_712_; 
v_r_712_ = lean_ctor_get(v_impl_607_, 4);
lean_inc(v_r_712_);
if (!lean_is_scalar(v_r_712_))
{
lean_object* v_k_713_; lean_object* v_v_714_; lean_object* v___x_716_; uint8_t v_isShared_717_; uint8_t v_isSharedCheck_725_; 
v_k_713_ = lean_ctor_get(v_impl_607_, 1);
v_v_714_ = lean_ctor_get(v_impl_607_, 2);
v_isSharedCheck_725_ = !lean_is_exclusive(v_impl_607_);
if (v_isSharedCheck_725_ == 0)
{
lean_object* v_unused_726_; lean_object* v_unused_727_; lean_object* v_unused_728_; 
v_unused_726_ = lean_ctor_get(v_impl_607_, 4);
lean_dec(v_unused_726_);
v_unused_727_ = lean_ctor_get(v_impl_607_, 3);
lean_dec(v_unused_727_);
v_unused_728_ = lean_ctor_get(v_impl_607_, 0);
lean_dec(v_unused_728_);
v___x_716_ = v_impl_607_;
v_isShared_717_ = v_isSharedCheck_725_;
goto v_resetjp_715_;
}
else
{
lean_inc(v_v_714_);
lean_inc(v_k_713_);
lean_dec(v_impl_607_);
v___x_716_ = lean_box(0);
v_isShared_717_ = v_isSharedCheck_725_;
goto v_resetjp_715_;
}
v_resetjp_715_:
{
lean_object* v___x_718_; lean_object* v___x_720_; 
v___x_718_ = lean_unsigned_to_nat(3u);
if (v_isShared_717_ == 0)
{
lean_ctor_set(v___x_716_, 4, v_l_683_);
lean_ctor_set(v___x_716_, 2, v_v_469_);
lean_ctor_set(v___x_716_, 1, v_k_468_);
lean_ctor_set(v___x_716_, 0, v___x_608_);
v___x_720_ = v___x_716_;
goto v_reusejp_719_;
}
else
{
lean_object* v_reuseFailAlloc_724_; 
v_reuseFailAlloc_724_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_724_, 0, v___x_608_);
lean_ctor_set(v_reuseFailAlloc_724_, 1, v_k_468_);
lean_ctor_set(v_reuseFailAlloc_724_, 2, v_v_469_);
lean_ctor_set(v_reuseFailAlloc_724_, 3, v_l_683_);
lean_ctor_set(v_reuseFailAlloc_724_, 4, v_l_683_);
v___x_720_ = v_reuseFailAlloc_724_;
goto v_reusejp_719_;
}
v_reusejp_719_:
{
lean_object* v___x_722_; 
if (v_isShared_474_ == 0)
{
lean_ctor_set(v___x_473_, 4, v_r_712_);
lean_ctor_set(v___x_473_, 3, v___x_720_);
lean_ctor_set(v___x_473_, 2, v_v_714_);
lean_ctor_set(v___x_473_, 1, v_k_713_);
lean_ctor_set(v___x_473_, 0, v___x_718_);
v___x_722_ = v___x_473_;
goto v_reusejp_721_;
}
else
{
lean_object* v_reuseFailAlloc_723_; 
v_reuseFailAlloc_723_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_723_, 0, v___x_718_);
lean_ctor_set(v_reuseFailAlloc_723_, 1, v_k_713_);
lean_ctor_set(v_reuseFailAlloc_723_, 2, v_v_714_);
lean_ctor_set(v_reuseFailAlloc_723_, 3, v___x_720_);
lean_ctor_set(v_reuseFailAlloc_723_, 4, v_r_712_);
v___x_722_ = v_reuseFailAlloc_723_;
goto v_reusejp_721_;
}
v_reusejp_721_:
{
return v___x_722_;
}
}
}
}
else
{
lean_object* v___x_729_; lean_object* v___x_731_; 
v___x_729_ = lean_unsigned_to_nat(2u);
if (v_isShared_474_ == 0)
{
lean_ctor_set(v___x_473_, 4, v_impl_607_);
lean_ctor_set(v___x_473_, 3, v_r_712_);
lean_ctor_set(v___x_473_, 0, v___x_729_);
v___x_731_ = v___x_473_;
goto v_reusejp_730_;
}
else
{
lean_object* v_reuseFailAlloc_732_; 
v_reuseFailAlloc_732_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_732_, 0, v___x_729_);
lean_ctor_set(v_reuseFailAlloc_732_, 1, v_k_468_);
lean_ctor_set(v_reuseFailAlloc_732_, 2, v_v_469_);
lean_ctor_set(v_reuseFailAlloc_732_, 3, v_r_712_);
lean_ctor_set(v_reuseFailAlloc_732_, 4, v_impl_607_);
v___x_731_ = v_reuseFailAlloc_732_;
goto v_reusejp_730_;
}
v_reusejp_730_:
{
return v___x_731_;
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
lean_object* v___x_734_; lean_object* v___x_735_; 
v___x_734_ = lean_unsigned_to_nat(1u);
v___x_735_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_735_, 0, v___x_734_);
lean_ctor_set(v___x_735_, 1, v_k_464_);
lean_ctor_set(v___x_735_, 2, v_v_465_);
lean_ctor_set(v___x_735_, 3, v_t_466_);
lean_ctor_set(v___x_735_, 4, v_t_466_);
return v___x_735_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__18___redArg(lean_object* v___x_739_, lean_object* v_as_740_, size_t v_i_741_, size_t v_stop_742_, lean_object* v_b_743_, lean_object* v___y_744_){
_start:
{
uint8_t v___x_746_; 
v___x_746_ = lean_usize_dec_eq(v_i_741_, v_stop_742_);
if (v___x_746_ == 0)
{
lean_object* v___x_747_; lean_object* v_name_748_; lean_object* v_kind_749_; lean_object* v___x_750_; 
v___x_747_ = lean_array_uget_borrowed(v_as_740_, v_i_741_);
v_name_748_ = lean_ctor_get(v___x_747_, 1);
v_kind_749_ = lean_ctor_get(v___x_747_, 2);
v___x_750_ = l_Std_DTreeMap_Internal_Impl_get_x3f___at___00Lake_LakefileConfig_loadFromEnv_spec__1___redArg(v_b_743_, v_name_748_);
if (lean_obj_tag(v___x_750_) == 1)
{
lean_object* v_val_751_; lean_object* v_kind_752_; lean_object* v___x_753_; lean_object* v___x_754_; uint8_t v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v___x_758_; lean_object* v___x_759_; lean_object* v___x_760_; lean_object* v___x_761_; lean_object* v___x_762_; lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v___x_766_; lean_object* v___x_767_; uint8_t v___x_768_; lean_object* v___x_769_; lean_object* v___x_770_; lean_object* v___x_771_; lean_object* v___x_772_; 
lean_dec(v_b_743_);
v_val_751_ = lean_ctor_get(v___x_750_, 0);
lean_inc(v_val_751_);
lean_dec_ref_known(v___x_750_, 1);
v_kind_752_ = lean_ctor_get(v_val_751_, 2);
lean_inc(v_kind_752_);
lean_dec(v_val_751_);
v___x_753_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__18___redArg___closed__0));
v___x_754_ = lean_string_append(v___x_739_, v___x_753_);
v___x_755_ = 1;
lean_inc(v_name_748_);
v___x_756_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_748_, v___x_755_);
v___x_757_ = lean_string_append(v___x_754_, v___x_756_);
lean_dec_ref(v___x_756_);
v___x_758_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__18___redArg___closed__1));
v___x_759_ = lean_string_append(v___x_757_, v___x_758_);
v___x_760_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_kind_752_, v___x_755_);
v___x_761_ = lean_string_append(v___x_759_, v___x_760_);
lean_dec_ref(v___x_760_);
v___x_762_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__18___redArg___closed__2));
v___x_763_ = lean_string_append(v___x_761_, v___x_762_);
lean_inc(v_kind_749_);
v___x_764_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_kind_749_, v___x_755_);
v___x_765_ = lean_string_append(v___x_763_, v___x_764_);
lean_dec_ref(v___x_764_);
v___x_766_ = ((lean_object*)(l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck___redArg___closed__1));
v___x_767_ = lean_string_append(v___x_765_, v___x_766_);
v___x_768_ = 3;
v___x_769_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_769_, 0, v___x_767_);
lean_ctor_set_uint8(v___x_769_, sizeof(void*)*1, v___x_768_);
v___x_770_ = lean_array_get_size(v___y_744_);
v___x_771_ = lean_array_push(v___y_744_, v___x_769_);
v___x_772_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_772_, 0, v___x_770_);
lean_ctor_set(v___x_772_, 1, v___x_771_);
return v___x_772_;
}
else
{
lean_object* v___x_773_; size_t v___x_774_; size_t v___x_775_; 
lean_dec(v___x_750_);
lean_inc(v___x_747_);
lean_inc(v_name_748_);
v___x_773_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_LakefileConfig_loadFromEnv_spec__2___redArg(v_name_748_, v___x_747_, v_b_743_);
v___x_774_ = ((size_t)1ULL);
v___x_775_ = lean_usize_add(v_i_741_, v___x_774_);
v_i_741_ = v___x_775_;
v_b_743_ = v___x_773_;
goto _start;
}
}
else
{
lean_object* v___x_777_; 
lean_dec_ref(v___x_739_);
v___x_777_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_777_, 0, v_b_743_);
lean_ctor_set(v___x_777_, 1, v___y_744_);
return v___x_777_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__18___redArg___boxed(lean_object* v___x_778_, lean_object* v_as_779_, lean_object* v_i_780_, lean_object* v_stop_781_, lean_object* v_b_782_, lean_object* v___y_783_, lean_object* v___y_784_){
_start:
{
size_t v_i_boxed_785_; size_t v_stop_boxed_786_; lean_object* v_res_787_; 
v_i_boxed_785_ = lean_unbox_usize(v_i_780_);
lean_dec(v_i_780_);
v_stop_boxed_786_ = lean_unbox_usize(v_stop_781_);
lean_dec(v_stop_781_);
v_res_787_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__18___redArg(v___x_778_, v_as_779_, v_i_boxed_785_, v_stop_boxed_786_, v_b_782_, v___y_783_);
lean_dec_ref(v_as_779_);
return v_res_787_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__6(lean_object* v_a_790_, lean_object* v___x_791_, size_t v_sz_792_, size_t v_i_793_, lean_object* v_bs_794_, lean_object* v___y_795_){
_start:
{
uint8_t v___x_797_; 
v___x_797_ = lean_usize_dec_lt(v_i_793_, v_sz_792_);
if (v___x_797_ == 0)
{
lean_object* v___x_798_; 
lean_dec_ref(v___x_791_);
lean_dec_ref(v_a_790_);
v___x_798_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_798_, 0, v_bs_794_);
lean_ctor_set(v___x_798_, 1, v___y_795_);
return v___x_798_;
}
else
{
lean_object* v_toTreeMap_799_; lean_object* v_v_800_; lean_object* v___x_801_; 
v_toTreeMap_799_ = lean_ctor_get(v_a_790_, 0);
v_v_800_ = lean_array_uget_borrowed(v_bs_794_, v_i_793_);
v___x_801_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lake_LakefileConfig_loadFromEnv_spec__5___redArg(v_toTreeMap_799_, v_v_800_);
if (lean_obj_tag(v___x_801_) == 1)
{
lean_object* v_val_802_; lean_object* v_name_803_; lean_object* v___x_804_; lean_object* v_bs_x27_805_; size_t v___x_806_; size_t v___x_807_; lean_object* v___x_808_; 
v_val_802_ = lean_ctor_get(v___x_801_, 0);
lean_inc(v_val_802_);
lean_dec_ref_known(v___x_801_, 1);
v_name_803_ = lean_ctor_get(v_val_802_, 1);
lean_inc(v_name_803_);
lean_dec(v_val_802_);
v___x_804_ = lean_unsigned_to_nat(0u);
v_bs_x27_805_ = lean_array_uset(v_bs_794_, v_i_793_, v___x_804_);
v___x_806_ = ((size_t)1ULL);
v___x_807_ = lean_usize_add(v_i_793_, v___x_806_);
v___x_808_ = lean_array_uset(v_bs_x27_805_, v_i_793_, v_name_803_);
v_i_793_ = v___x_807_;
v_bs_794_ = v___x_808_;
goto _start;
}
else
{
lean_object* v___x_811_; uint8_t v_isShared_812_; uint8_t v_isSharedCheck_826_; 
lean_inc(v_v_800_);
lean_dec(v___x_801_);
lean_dec_ref(v_bs_794_);
v_isSharedCheck_826_ = !lean_is_exclusive(v_a_790_);
if (v_isSharedCheck_826_ == 0)
{
lean_object* v_unused_827_; lean_object* v_unused_828_; 
v_unused_827_ = lean_ctor_get(v_a_790_, 1);
lean_dec(v_unused_827_);
v_unused_828_ = lean_ctor_get(v_a_790_, 0);
lean_dec(v_unused_828_);
v___x_811_ = v_a_790_;
v_isShared_812_ = v_isSharedCheck_826_;
goto v_resetjp_810_;
}
else
{
lean_dec(v_a_790_);
v___x_811_ = lean_box(0);
v_isShared_812_ = v_isSharedCheck_826_;
goto v_resetjp_810_;
}
v_resetjp_810_:
{
lean_object* v___x_813_; lean_object* v___x_814_; lean_object* v___x_815_; lean_object* v___x_816_; lean_object* v___x_817_; lean_object* v___x_818_; uint8_t v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_824_; 
v___x_813_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__6___closed__0));
v___x_814_ = lean_string_append(v___x_791_, v___x_813_);
v___x_815_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_v_800_, v___x_797_);
v___x_816_ = lean_string_append(v___x_814_, v___x_815_);
lean_dec_ref(v___x_815_);
v___x_817_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__6___closed__1));
v___x_818_ = lean_string_append(v___x_816_, v___x_817_);
v___x_819_ = 3;
v___x_820_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_820_, 0, v___x_818_);
lean_ctor_set_uint8(v___x_820_, sizeof(void*)*1, v___x_819_);
v___x_821_ = lean_array_get_size(v___y_795_);
v___x_822_ = lean_array_push(v___y_795_, v___x_820_);
if (v_isShared_812_ == 0)
{
lean_ctor_set_tag(v___x_811_, 1);
lean_ctor_set(v___x_811_, 1, v___x_822_);
lean_ctor_set(v___x_811_, 0, v___x_821_);
v___x_824_ = v___x_811_;
goto v_reusejp_823_;
}
else
{
lean_object* v_reuseFailAlloc_825_; 
v_reuseFailAlloc_825_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_825_, 0, v___x_821_);
lean_ctor_set(v_reuseFailAlloc_825_, 1, v___x_822_);
v___x_824_ = v_reuseFailAlloc_825_;
goto v_reusejp_823_;
}
v_reusejp_823_:
{
return v___x_824_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__6___boxed(lean_object* v_a_829_, lean_object* v___x_830_, lean_object* v_sz_831_, lean_object* v_i_832_, lean_object* v_bs_833_, lean_object* v___y_834_, lean_object* v___y_835_){
_start:
{
size_t v_sz_boxed_836_; size_t v_i_boxed_837_; lean_object* v_res_838_; 
v_sz_boxed_836_ = lean_unbox_usize(v_sz_831_);
lean_dec(v_sz_831_);
v_i_boxed_837_ = lean_unbox_usize(v_i_832_);
lean_dec(v_i_832_);
v_res_838_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__6(v_a_829_, v___x_830_, v_sz_boxed_836_, v_i_boxed_837_, v_bs_833_, v___y_834_);
return v_res_838_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Eval_0__Lake_mkOrdTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__3_spec__3___redArg(lean_object* v_f_839_, lean_object* v_as_840_, size_t v_i_841_, size_t v_stop_842_, lean_object* v_b_843_){
_start:
{
uint8_t v___x_844_; 
v___x_844_ = lean_usize_dec_eq(v_i_841_, v_stop_842_);
if (v___x_844_ == 0)
{
lean_object* v___x_845_; lean_object* v___x_846_; 
v___x_845_ = lean_array_uget_borrowed(v_as_840_, v_i_841_);
lean_inc_ref(v_f_839_);
lean_inc(v___x_845_);
v___x_846_ = lean_apply_1(v_f_839_, v___x_845_);
if (lean_ptr_tag(v___x_846_) == 0)
{
lean_object* v_a_847_; uint8_t v_tag_848_; 
lean_dec_ref(v_b_843_);
lean_dec_ref(v_f_839_);
v_a_847_ = lean_ctor_get(v___x_846_, 0);
lean_inc(v_a_847_);
lean_dec_ref_known(v___x_846_, 1);
v_tag_848_ = 0;
struct lean_results_1 _res = {v_a_847_, v_tag_848_};
return _res;
}
else
{
lean_object* v_a_849_; lean_object* v___x_850_; lean_object* v___x_851_; size_t v___x_852_; size_t v___x_853_; 
v_a_849_ = lean_ctor_get(v___x_846_, 0);
lean_inc(v_a_849_);
lean_dec_ref_known(v___x_846_, 1);
v___x_850_ = ((lean_object*)(l___private_Lake_Load_Lean_Eval_0__Lake_mkDTagMap___redArg___lam__0___closed__0));
lean_inc(v___x_845_);
v___x_851_ = l_Lake_RBArray_insert___redArg(v___x_850_, v_b_843_, v___x_845_, v_a_849_);
v___x_852_ = ((size_t)1ULL);
v___x_853_ = lean_usize_add(v_i_841_, v___x_852_);
v_i_841_ = v___x_853_;
v_b_843_ = v___x_851_;
goto _start;
}
}
else
{
uint8_t v_tag_856_; 
lean_dec_ref(v_f_839_);
v_tag_856_ = 1;
struct lean_results_1 _res = {v_b_843_, v_tag_856_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Eval_0__Lake_mkOrdTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__3_spec__3___redArg___boxed(lean_object* v_f_857_, lean_object* v_as_858_, lean_object* v_i_859_, lean_object* v_stop_860_, lean_object* v_b_861_){
_start:
{
size_t v_i_boxed_862_; size_t v_stop_boxed_863_; lean_object* v_res_864_; 
v_i_boxed_862_ = lean_unbox_usize(v_i_859_);
lean_dec(v_i_859_);
v_stop_boxed_863_ = lean_unbox_usize(v_stop_860_);
lean_dec(v_stop_860_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Eval_0__Lake_mkOrdTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__3_spec__3___redArg(v_f_857_, v_as_858_, v_i_boxed_862_, v_stop_boxed_863_, v_b_861_);
v_res_864_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_864_, 0, _res.v0);
}
lean_dec_ref(v_as_858_);
return v_res_864_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Lean_Eval_0__Lake_mkOrdTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__3___redArg(lean_object* v_env_865_, lean_object* v_attr_866_, lean_object* v_f_867_){
_start:
{
lean_object* v_entries_868_; lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___x_871_; uint8_t v___x_872_; 
v_entries_868_ = l_Lake_OrderedTagAttribute_getAllEntries(v_attr_866_, v_env_865_);
v___x_869_ = lean_array_get_size(v_entries_868_);
v___x_870_ = l_Lake_RBArray_mkEmpty___redArg(v___x_869_);
v___x_871_ = lean_unsigned_to_nat(0u);
v___x_872_ = lean_nat_dec_lt(v___x_871_, v___x_869_);
if (v___x_872_ == 0)
{
uint8_t v_tag_873_; 
lean_dec_ref(v_entries_868_);
lean_dec_ref(v_f_867_);
v_tag_873_ = 1;
struct lean_results_1 _res = {v___x_870_, v_tag_873_};
return _res;
}
else
{
size_t v___x_874_; size_t v___x_875_; lean_object* v___y_876_; uint8_t v___y_877_; 
v___x_874_ = ((size_t)0ULL);
v___x_875_ = lean_usize_of_nat(v___x_869_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Eval_0__Lake_mkOrdTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__3_spec__3___redArg(v_f_867_, v_entries_868_, v___x_874_, v___x_875_, v___x_870_);
v___y_876_ = _res.v0;
v___y_877_ = _res.v1;
}
lean_dec_ref(v_entries_868_);
struct lean_results_1 _res = {v___y_876_, v___y_877_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkOrdTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__3___redArg___boxed(lean_object* v_env_878_, lean_object* v_attr_879_, lean_object* v_f_880_){
_start:
{
lean_object* v_res_881_; 
{
struct lean_results_1 _res = l___private_Lake_Load_Lean_Eval_0__Lake_mkOrdTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__3___redArg(v_env_878_, v_attr_879_, v_f_880_);
v_res_881_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_881_, 0, _res.v0);
}
lean_dec_ref(v_attr_879_);
lean_dec_ref(v_env_878_);
return v_res_881_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Eval_0__Lake_mkTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__7_spec__8___redArg(lean_object* v_f_882_, lean_object* v_as_883_, size_t v_i_884_, size_t v_stop_885_, lean_object* v_b_886_, lean_object* v___y_887_){
_start:
{
uint8_t v___x_889_; 
v___x_889_ = lean_usize_dec_eq(v_i_884_, v_stop_885_);
if (v___x_889_ == 0)
{
lean_object* v___x_890_; lean_object* v___x_891_; 
v___x_890_ = lean_array_uget_borrowed(v_as_883_, v_i_884_);
lean_inc_ref(v_f_882_);
lean_inc(v___x_890_);
v___x_891_ = lean_apply_3(v_f_882_, v___x_890_, v___y_887_, lean_box(0));
if (lean_ptr_tag(v___x_891_) == 0)
{
lean_object* v_a_892_; lean_object* v_a_893_; lean_object* v___x_894_; size_t v___x_895_; size_t v___x_896_; 
v_a_892_ = lean_ctor_get(v___x_891_, 0);
lean_inc(v_a_892_);
v_a_893_ = lean_ctor_get(v___x_891_, 1);
lean_inc(v_a_893_);
lean_dec_ref_known(v___x_891_, 2);
lean_inc(v___x_890_);
v___x_894_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v___x_890_, v_a_892_, v_b_886_);
v___x_895_ = ((size_t)1ULL);
v___x_896_ = lean_usize_add(v_i_884_, v___x_895_);
v_i_884_ = v___x_896_;
v_b_886_ = v___x_894_;
v___y_887_ = v_a_893_;
goto _start;
}
else
{
lean_object* v_a_898_; lean_object* v_a_899_; lean_object* v___x_901_; uint8_t v_isShared_902_; uint8_t v_isSharedCheck_906_; 
lean_dec(v_b_886_);
lean_dec_ref(v_f_882_);
v_a_898_ = lean_ctor_get(v___x_891_, 0);
v_a_899_ = lean_ctor_get(v___x_891_, 1);
v_isSharedCheck_906_ = !lean_is_exclusive(v___x_891_);
if (v_isSharedCheck_906_ == 0)
{
v___x_901_ = v___x_891_;
v_isShared_902_ = v_isSharedCheck_906_;
goto v_resetjp_900_;
}
else
{
lean_inc(v_a_899_);
lean_inc(v_a_898_);
lean_dec(v___x_891_);
v___x_901_ = lean_box(0);
v_isShared_902_ = v_isSharedCheck_906_;
goto v_resetjp_900_;
}
v_resetjp_900_:
{
lean_object* v___x_904_; 
if (v_isShared_902_ == 0)
{
v___x_904_ = v___x_901_;
goto v_reusejp_903_;
}
else
{
lean_object* v_reuseFailAlloc_905_; 
v_reuseFailAlloc_905_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_905_, 0, v_a_898_);
lean_ctor_set(v_reuseFailAlloc_905_, 1, v_a_899_);
v___x_904_ = v_reuseFailAlloc_905_;
goto v_reusejp_903_;
}
v_reusejp_903_:
{
return v___x_904_;
}
}
}
}
else
{
lean_object* v___x_907_; 
lean_dec_ref(v_f_882_);
v___x_907_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_907_, 0, v_b_886_);
lean_ctor_set(v___x_907_, 1, v___y_887_);
return v___x_907_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Eval_0__Lake_mkTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__7_spec__8___redArg___boxed(lean_object* v_f_908_, lean_object* v_as_909_, lean_object* v_i_910_, lean_object* v_stop_911_, lean_object* v_b_912_, lean_object* v___y_913_, lean_object* v___y_914_){
_start:
{
size_t v_i_boxed_915_; size_t v_stop_boxed_916_; lean_object* v_res_917_; 
v_i_boxed_915_ = lean_unbox_usize(v_i_910_);
lean_dec(v_i_910_);
v_stop_boxed_916_ = lean_unbox_usize(v_stop_911_);
lean_dec(v_stop_911_);
v_res_917_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Eval_0__Lake_mkTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__7_spec__8___redArg(v_f_908_, v_as_909_, v_i_boxed_915_, v_stop_boxed_916_, v_b_912_, v___y_913_);
lean_dec_ref(v_as_909_);
return v_res_917_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__7___redArg(lean_object* v_env_918_, lean_object* v_attr_919_, lean_object* v_f_920_, lean_object* v___y_921_){
_start:
{
lean_object* v_entries_923_; lean_object* v___x_924_; lean_object* v___x_925_; lean_object* v___x_926_; uint8_t v___x_927_; 
v_entries_923_ = l_Lake_OrderedTagAttribute_getAllEntries(v_attr_919_, v_env_918_);
v___x_924_ = lean_box(1);
v___x_925_ = lean_unsigned_to_nat(0u);
v___x_926_ = lean_array_get_size(v_entries_923_);
v___x_927_ = lean_nat_dec_lt(v___x_925_, v___x_926_);
if (v___x_927_ == 0)
{
lean_object* v___x_928_; 
lean_dec_ref(v_entries_923_);
lean_dec_ref(v_f_920_);
v___x_928_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_928_, 0, v___x_924_);
lean_ctor_set(v___x_928_, 1, v___y_921_);
return v___x_928_;
}
else
{
size_t v___x_929_; size_t v___x_930_; lean_object* v___x_931_; 
v___x_929_ = ((size_t)0ULL);
v___x_930_ = lean_usize_of_nat(v___x_926_);
v___x_931_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Eval_0__Lake_mkTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__7_spec__8___redArg(v_f_920_, v_entries_923_, v___x_929_, v___x_930_, v___x_924_, v___y_921_);
lean_dec_ref(v_entries_923_);
return v___x_931_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__7___redArg___boxed(lean_object* v_env_932_, lean_object* v_attr_933_, lean_object* v_f_934_, lean_object* v___y_935_, lean_object* v___y_936_){
_start:
{
lean_object* v_res_937_; 
v_res_937_ = l___private_Lake_Load_Lean_Eval_0__Lake_mkTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__7___redArg(v_env_932_, v_attr_933_, v_f_934_, v___y_935_);
lean_dec_ref(v_attr_933_);
lean_dec_ref(v_env_932_);
return v_res_937_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__4(lean_object* v___x_941_, size_t v_sz_942_, size_t v_i_943_, lean_object* v_bs_944_, lean_object* v___y_945_){
_start:
{
uint8_t v___x_947_; 
v___x_947_ = lean_usize_dec_lt(v_i_943_, v_sz_942_);
if (v___x_947_ == 0)
{
lean_object* v___x_948_; 
lean_dec(v___x_941_);
v___x_948_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_948_, 0, v_bs_944_);
lean_ctor_set(v___x_948_, 1, v___y_945_);
return v___x_948_;
}
else
{
lean_object* v_v_949_; lean_object* v_pkg_950_; lean_object* v_name_951_; uint8_t v___x_952_; 
v_v_949_ = lean_array_uget(v_bs_944_, v_i_943_);
v_pkg_950_ = lean_ctor_get(v_v_949_, 0);
v_name_951_ = lean_ctor_get(v_v_949_, 1);
v___x_952_ = lean_name_eq(v_pkg_950_, v___x_941_);
if (v___x_952_ == 0)
{
lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v___x_957_; lean_object* v___x_958_; lean_object* v___x_959_; lean_object* v___x_960_; lean_object* v___x_961_; lean_object* v___x_962_; lean_object* v___x_963_; lean_object* v___x_964_; lean_object* v___x_965_; uint8_t v___x_966_; lean_object* v___x_967_; lean_object* v___x_968_; lean_object* v___x_969_; lean_object* v___x_970_; 
lean_inc(v_name_951_);
lean_inc(v_pkg_950_);
lean_dec(v_v_949_);
lean_dec_ref(v_bs_944_);
v___x_953_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__4___closed__0));
v___x_954_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_951_, v___x_947_);
v___x_955_ = lean_string_append(v___x_953_, v___x_954_);
lean_dec_ref(v___x_954_);
v___x_956_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__4___closed__1));
v___x_957_ = lean_string_append(v___x_955_, v___x_956_);
v___x_958_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_pkg_950_, v___x_947_);
v___x_959_ = lean_string_append(v___x_957_, v___x_958_);
lean_dec_ref(v___x_958_);
v___x_960_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__4___closed__2));
v___x_961_ = lean_string_append(v___x_959_, v___x_960_);
v___x_962_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_941_, v___x_947_);
v___x_963_ = lean_string_append(v___x_961_, v___x_962_);
lean_dec_ref(v___x_962_);
v___x_964_ = ((lean_object*)(l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck___redArg___closed__1));
v___x_965_ = lean_string_append(v___x_963_, v___x_964_);
v___x_966_ = 3;
v___x_967_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_967_, 0, v___x_965_);
lean_ctor_set_uint8(v___x_967_, sizeof(void*)*1, v___x_966_);
v___x_968_ = lean_array_get_size(v___y_945_);
v___x_969_ = lean_array_push(v___y_945_, v___x_967_);
v___x_970_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_970_, 0, v___x_968_);
lean_ctor_set(v___x_970_, 1, v___x_969_);
return v___x_970_;
}
else
{
lean_object* v___x_971_; lean_object* v_bs_x27_972_; size_t v___x_973_; size_t v___x_974_; lean_object* v___x_975_; 
v___x_971_ = lean_unsigned_to_nat(0u);
v_bs_x27_972_ = lean_array_uset(v_bs_944_, v_i_943_, v___x_971_);
v___x_973_ = ((size_t)1ULL);
v___x_974_ = lean_usize_add(v_i_943_, v___x_973_);
v___x_975_ = lean_array_uset(v_bs_x27_972_, v_i_943_, v_v_949_);
v_i_943_ = v___x_974_;
v_bs_944_ = v___x_975_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__4___boxed(lean_object* v___x_977_, lean_object* v_sz_978_, lean_object* v_i_979_, lean_object* v_bs_980_, lean_object* v___y_981_, lean_object* v___y_982_){
_start:
{
size_t v_sz_boxed_983_; size_t v_i_boxed_984_; lean_object* v_res_985_; 
v_sz_boxed_983_ = lean_unbox_usize(v_sz_978_);
lean_dec(v_sz_978_);
v_i_boxed_984_ = lean_unbox_usize(v_i_979_);
lean_dec(v_i_979_);
v_res_985_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__4(v___x_977_, v_sz_boxed_983_, v_i_boxed_984_, v_bs_980_, v___y_981_);
return v_res_985_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_LakefileConfig_loadFromEnv_spec__12(lean_object* v_env_986_, lean_object* v_opts_987_, lean_object* v_as_988_, size_t v_sz_989_, size_t v_i_990_, lean_object* v_b_991_){
_start:
{
uint8_t v___x_992_; 
v___x_992_ = lean_usize_dec_lt(v_i_990_, v_sz_989_);
if (v___x_992_ == 0)
{
uint8_t v_tag_993_; 
v_tag_993_ = 1;
struct lean_results_1 _res = {v_b_991_, v_tag_993_};
return _res;
}
else
{
lean_object* v___x_994_; lean_object* v_a_995_; lean_object* v___y_996_; uint8_t v___y_997_; 
v___x_994_ = l_Lake_instTypeNameModuleFacetDecl;
v_a_995_ = lean_array_uget_borrowed(v_as_988_, v_i_990_);
lean_inc(v_a_995_);
{
struct lean_results_1 _res = l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck___redArg(v_env_986_, v_opts_987_, v___x_994_, v_a_995_);
v___y_996_ = _res.v0;
v___y_997_ = _res.v1;
}
if (v___y_997_ == 0)
{
uint8_t v_tag_998_; 
lean_dec_ref(v_b_991_);
v_tag_998_ = 0;
struct lean_results_1 _res = {v___y_996_, v_tag_998_};
return _res;
}
else
{
lean_object* v_name_999_; lean_object* v_config_1000_; lean_object* v___x_1002_; uint8_t v_isShared_1003_; uint8_t v_isSharedCheck_1012_; 
v_name_999_ = lean_ctor_get(v___y_996_, 0);
v_config_1000_ = lean_ctor_get(v___y_996_, 1);
v_isSharedCheck_1012_ = !lean_is_exclusive(v___y_996_);
if (v_isSharedCheck_1012_ == 0)
{
v___x_1002_ = v___y_996_;
v_isShared_1003_ = v_isSharedCheck_1012_;
goto v_resetjp_1001_;
}
else
{
lean_inc(v_config_1000_);
lean_inc(v_name_999_);
lean_dec(v___y_996_);
v___x_1002_ = lean_box(0);
v_isShared_1003_ = v_isSharedCheck_1012_;
goto v_resetjp_1001_;
}
v_resetjp_1001_:
{
lean_object* v___x_1005_; 
if (v_isShared_1003_ == 0)
{
v___x_1005_ = v___x_1002_;
goto v_reusejp_1004_;
}
else
{
lean_object* v_reuseFailAlloc_1011_; 
v_reuseFailAlloc_1011_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1011_, 0, v_name_999_);
lean_ctor_set(v_reuseFailAlloc_1011_, 1, v_config_1000_);
v___x_1005_ = v_reuseFailAlloc_1011_;
goto v_reusejp_1004_;
}
v_reusejp_1004_:
{
lean_object* v___x_1006_; size_t v___x_1007_; size_t v___x_1008_; 
v___x_1006_ = lean_array_push(v_b_991_, v___x_1005_);
v___x_1007_ = ((size_t)1ULL);
v___x_1008_ = lean_usize_add(v_i_990_, v___x_1007_);
v_i_990_ = v___x_1008_;
v_b_991_ = v___x_1006_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_LakefileConfig_loadFromEnv_spec__12___boxed(lean_object* v_env_1013_, lean_object* v_opts_1014_, lean_object* v_as_1015_, lean_object* v_sz_1016_, lean_object* v_i_1017_, lean_object* v_b_1018_){
_start:
{
size_t v_sz_boxed_1019_; size_t v_i_boxed_1020_; lean_object* v_res_1021_; 
v_sz_boxed_1019_ = lean_unbox_usize(v_sz_1016_);
lean_dec(v_sz_1016_);
v_i_boxed_1020_ = lean_unbox_usize(v_i_1017_);
lean_dec(v_i_1017_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_LakefileConfig_loadFromEnv_spec__12(v_env_1013_, v_opts_1014_, v_as_1015_, v_sz_boxed_1019_, v_i_boxed_1020_, v_b_1018_);
v_res_1021_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1021_, 0, _res.v0);
}
lean_dec_ref(v_as_1015_);
lean_dec_ref(v_opts_1014_);
lean_dec_ref(v_env_1013_);
return v_res_1021_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__16(lean_object* v_env_1024_, lean_object* v_opts_1025_, lean_object* v___x_1026_, lean_object* v_as_1027_, size_t v_i_1028_, size_t v_stop_1029_, lean_object* v_b_1030_, lean_object* v___y_1031_){
_start:
{
uint8_t v___x_1033_; 
v___x_1033_ = lean_usize_dec_eq(v_i_1028_, v_stop_1029_);
if (v___x_1033_ == 0)
{
lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; lean_object* v___y_1037_; uint8_t v___y_1038_; 
v___x_1034_ = l_Lake_instImpl_00___x40_Lake_Config_Cache_3424128028____hygCtx___hyg_18_;
v___x_1035_ = lean_array_uget_borrowed(v_as_1027_, v_i_1028_);
lean_inc(v___x_1035_);
{
struct lean_results_1 _res = l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck___redArg(v_env_1024_, v_opts_1025_, v___x_1034_, v___x_1035_);
v___x_1036_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1036_, 0, _res.v0);
}
{
struct lean_results_1 _res = l_IO_ofExcept___at___00Lake_LakefileConfig_loadFromEnv_spec__0___redArg(v___x_1036_);
v___y_1037_ = _res.v0;
v___y_1038_ = _res.v1;
}
if (v___y_1038_ == 0)
{
lean_object* v_name_x3f_1039_; 
v_name_x3f_1039_ = lean_ctor_get(v___y_1037_, 0);
if (lean_obj_tag(v_name_x3f_1039_) == 1)
{
lean_object* v_val_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; size_t v___x_1044_; size_t v___x_1045_; 
v_val_1040_ = lean_ctor_get(v_name_x3f_1039_, 0);
v___x_1041_ = lean_box(0);
lean_inc(v_val_1040_);
v___x_1042_ = l_Lean_Name_str___override(v___x_1041_, v_val_1040_);
v___x_1043_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v___x_1042_, v___y_1037_, v_b_1030_);
v___x_1044_ = ((size_t)1ULL);
v___x_1045_ = lean_usize_add(v_i_1028_, v___x_1044_);
v_i_1028_ = v___x_1045_;
v_b_1030_ = v___x_1043_;
goto _start;
}
else
{
lean_object* v___x_1047_; lean_object* v___x_1048_; uint8_t v___x_1049_; lean_object* v___x_1050_; lean_object* v___x_1051_; lean_object* v___x_1052_; lean_object* v___x_1053_; uint8_t v___x_1054_; lean_object* v___x_1055_; lean_object* v___x_1056_; lean_object* v___x_1057_; lean_object* v___x_1058_; 
lean_dec(v___y_1037_);
lean_dec(v_b_1030_);
v___x_1047_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__16___closed__0));
v___x_1048_ = lean_string_append(v___x_1026_, v___x_1047_);
v___x_1049_ = 1;
lean_inc(v___x_1035_);
v___x_1050_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1035_, v___x_1049_);
v___x_1051_ = lean_string_append(v___x_1048_, v___x_1050_);
lean_dec_ref(v___x_1050_);
v___x_1052_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__16___closed__1));
v___x_1053_ = lean_string_append(v___x_1051_, v___x_1052_);
v___x_1054_ = 3;
v___x_1055_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1055_, 0, v___x_1053_);
lean_ctor_set_uint8(v___x_1055_, sizeof(void*)*1, v___x_1054_);
v___x_1056_ = lean_array_get_size(v___y_1031_);
v___x_1057_ = lean_array_push(v___y_1031_, v___x_1055_);
v___x_1058_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1058_, 0, v___x_1056_);
lean_ctor_set(v___x_1058_, 1, v___x_1057_);
return v___x_1058_;
}
}
else
{
lean_object* v___x_1059_; uint8_t v___x_1060_; lean_object* v___x_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; lean_object* v___x_1064_; 
lean_dec(v_b_1030_);
lean_dec_ref(v___x_1026_);
v___x_1059_ = lean_io_error_to_string(v___y_1037_);
v___x_1060_ = 3;
v___x_1061_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1061_, 0, v___x_1059_);
lean_ctor_set_uint8(v___x_1061_, sizeof(void*)*1, v___x_1060_);
v___x_1062_ = lean_array_get_size(v___y_1031_);
v___x_1063_ = lean_array_push(v___y_1031_, v___x_1061_);
v___x_1064_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1064_, 0, v___x_1062_);
lean_ctor_set(v___x_1064_, 1, v___x_1063_);
return v___x_1064_;
}
}
else
{
lean_object* v___x_1065_; 
lean_dec_ref(v___x_1026_);
v___x_1065_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1065_, 0, v_b_1030_);
lean_ctor_set(v___x_1065_, 1, v___y_1031_);
return v___x_1065_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__16___boxed(lean_object* v_env_1066_, lean_object* v_opts_1067_, lean_object* v___x_1068_, lean_object* v_as_1069_, lean_object* v_i_1070_, lean_object* v_stop_1071_, lean_object* v_b_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_){
_start:
{
size_t v_i_boxed_1075_; size_t v_stop_boxed_1076_; lean_object* v_res_1077_; 
v_i_boxed_1075_ = lean_unbox_usize(v_i_1070_);
lean_dec(v_i_1070_);
v_stop_boxed_1076_ = lean_unbox_usize(v_stop_1071_);
lean_dec(v_stop_1071_);
v_res_1077_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__16(v_env_1066_, v_opts_1067_, v___x_1068_, v_as_1069_, v_i_boxed_1075_, v_stop_boxed_1076_, v_b_1072_, v___y_1073_);
lean_dec_ref(v_as_1069_);
lean_dec_ref(v_opts_1067_);
lean_dec_ref(v_env_1066_);
return v_res_1077_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__11(lean_object* v_a_1080_, lean_object* v_a_1081_, lean_object* v___x_1082_, size_t v_sz_1083_, size_t v_i_1084_, lean_object* v_bs_1085_, lean_object* v___y_1086_){
_start:
{
uint8_t v___x_1088_; 
v___x_1088_ = lean_usize_dec_lt(v_i_1084_, v_sz_1083_);
if (v___x_1088_ == 0)
{
lean_object* v___x_1089_; 
lean_dec_ref(v___x_1082_);
lean_dec_ref(v_a_1080_);
v___x_1089_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1089_, 0, v_bs_1085_);
lean_ctor_set(v___x_1089_, 1, v___y_1086_);
return v___x_1089_;
}
else
{
lean_object* v_toTreeMap_1090_; lean_object* v_v_1091_; lean_object* v___x_1092_; lean_object* v_bs_x27_1093_; lean_object* v_a_1095_; lean_object* v_a_1096_; lean_object* v___x_1101_; 
v_toTreeMap_1090_ = lean_ctor_get(v_a_1080_, 0);
v_v_1091_ = lean_array_uget(v_bs_1085_, v_i_1084_);
v___x_1092_ = lean_unsigned_to_nat(0u);
v_bs_x27_1093_ = lean_array_uset(v_bs_1085_, v_i_1084_, v___x_1092_);
v___x_1101_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lake_LakefileConfig_loadFromEnv_spec__5___redArg(v_toTreeMap_1090_, v_v_1091_);
if (lean_obj_tag(v___x_1101_) == 1)
{
lean_object* v_val_1102_; lean_object* v_name_1103_; 
lean_dec(v_v_1091_);
v_val_1102_ = lean_ctor_get(v___x_1101_, 0);
lean_inc(v_val_1102_);
lean_dec_ref_known(v___x_1101_, 1);
v_name_1103_ = lean_ctor_get(v_val_1102_, 1);
lean_inc(v_name_1103_);
lean_dec(v_val_1102_);
v_a_1095_ = v_name_1103_;
v_a_1096_ = v___y_1086_;
goto v___jp_1094_;
}
else
{
uint8_t v___x_1104_; 
lean_dec(v___x_1101_);
v___x_1104_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_v_1091_, v_a_1081_);
if (v___x_1104_ == 0)
{
lean_object* v___x_1106_; uint8_t v_isShared_1107_; uint8_t v_isSharedCheck_1121_; 
lean_dec_ref(v_bs_x27_1093_);
v_isSharedCheck_1121_ = !lean_is_exclusive(v_a_1080_);
if (v_isSharedCheck_1121_ == 0)
{
lean_object* v_unused_1122_; lean_object* v_unused_1123_; 
v_unused_1122_ = lean_ctor_get(v_a_1080_, 1);
lean_dec(v_unused_1122_);
v_unused_1123_ = lean_ctor_get(v_a_1080_, 0);
lean_dec(v_unused_1123_);
v___x_1106_ = v_a_1080_;
v_isShared_1107_ = v_isSharedCheck_1121_;
goto v_resetjp_1105_;
}
else
{
lean_dec(v_a_1080_);
v___x_1106_ = lean_box(0);
v_isShared_1107_ = v_isSharedCheck_1121_;
goto v_resetjp_1105_;
}
v_resetjp_1105_:
{
lean_object* v___x_1108_; lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; uint8_t v___x_1114_; lean_object* v___x_1115_; lean_object* v___x_1116_; lean_object* v___x_1117_; lean_object* v___x_1119_; 
v___x_1108_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__11___closed__0));
v___x_1109_ = lean_string_append(v___x_1082_, v___x_1108_);
v___x_1110_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_v_1091_, v___x_1088_);
v___x_1111_ = lean_string_append(v___x_1109_, v___x_1110_);
lean_dec_ref(v___x_1110_);
v___x_1112_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__11___closed__1));
v___x_1113_ = lean_string_append(v___x_1111_, v___x_1112_);
v___x_1114_ = 3;
v___x_1115_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1115_, 0, v___x_1113_);
lean_ctor_set_uint8(v___x_1115_, sizeof(void*)*1, v___x_1114_);
v___x_1116_ = lean_array_get_size(v___y_1086_);
v___x_1117_ = lean_array_push(v___y_1086_, v___x_1115_);
if (v_isShared_1107_ == 0)
{
lean_ctor_set_tag(v___x_1106_, 1);
lean_ctor_set(v___x_1106_, 1, v___x_1117_);
lean_ctor_set(v___x_1106_, 0, v___x_1116_);
v___x_1119_ = v___x_1106_;
goto v_reusejp_1118_;
}
else
{
lean_object* v_reuseFailAlloc_1120_; 
v_reuseFailAlloc_1120_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1120_, 0, v___x_1116_);
lean_ctor_set(v_reuseFailAlloc_1120_, 1, v___x_1117_);
v___x_1119_ = v_reuseFailAlloc_1120_;
goto v_reusejp_1118_;
}
v_reusejp_1118_:
{
return v___x_1119_;
}
}
}
else
{
v_a_1095_ = v_v_1091_;
v_a_1096_ = v___y_1086_;
goto v___jp_1094_;
}
}
v___jp_1094_:
{
size_t v___x_1097_; size_t v___x_1098_; lean_object* v___x_1099_; 
v___x_1097_ = ((size_t)1ULL);
v___x_1098_ = lean_usize_add(v_i_1084_, v___x_1097_);
v___x_1099_ = lean_array_uset(v_bs_x27_1093_, v_i_1084_, v_a_1095_);
v_i_1084_ = v___x_1098_;
v_bs_1085_ = v___x_1099_;
v___y_1086_ = v_a_1096_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__11___boxed(lean_object* v_a_1124_, lean_object* v_a_1125_, lean_object* v___x_1126_, lean_object* v_sz_1127_, lean_object* v_i_1128_, lean_object* v_bs_1129_, lean_object* v___y_1130_, lean_object* v___y_1131_){
_start:
{
size_t v_sz_boxed_1132_; size_t v_i_boxed_1133_; lean_object* v_res_1134_; 
v_sz_boxed_1132_ = lean_unbox_usize(v_sz_1127_);
lean_dec(v_sz_1127_);
v_i_boxed_1133_ = lean_unbox_usize(v_i_1128_);
lean_dec(v_i_1128_);
v_res_1134_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__11(v_a_1124_, v_a_1125_, v___x_1126_, v_sz_boxed_1132_, v_i_boxed_1133_, v_bs_1129_, v___y_1130_);
lean_dec(v_a_1125_);
return v_res_1134_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__15(lean_object* v_a_1136_, lean_object* v_a_1137_, lean_object* v___x_1138_, size_t v_sz_1139_, size_t v_i_1140_, lean_object* v_bs_1141_, lean_object* v___y_1142_){
_start:
{
uint8_t v___x_1144_; 
v___x_1144_ = lean_usize_dec_lt(v_i_1140_, v_sz_1139_);
if (v___x_1144_ == 0)
{
lean_object* v___x_1145_; 
lean_dec_ref(v___x_1138_);
lean_dec_ref(v_a_1136_);
v___x_1145_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1145_, 0, v_bs_1141_);
lean_ctor_set(v___x_1145_, 1, v___y_1142_);
return v___x_1145_;
}
else
{
lean_object* v_toTreeMap_1146_; lean_object* v_v_1147_; lean_object* v___x_1148_; lean_object* v_bs_x27_1149_; lean_object* v_a_1151_; lean_object* v_a_1152_; lean_object* v___x_1157_; 
v_toTreeMap_1146_ = lean_ctor_get(v_a_1136_, 0);
v_v_1147_ = lean_array_uget(v_bs_1141_, v_i_1140_);
v___x_1148_ = lean_unsigned_to_nat(0u);
v_bs_x27_1149_ = lean_array_uset(v_bs_1141_, v_i_1140_, v___x_1148_);
v___x_1157_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lake_LakefileConfig_loadFromEnv_spec__5___redArg(v_toTreeMap_1146_, v_v_1147_);
if (lean_obj_tag(v___x_1157_) == 1)
{
lean_object* v_val_1158_; lean_object* v_name_1159_; 
lean_dec(v_v_1147_);
v_val_1158_ = lean_ctor_get(v___x_1157_, 0);
lean_inc(v_val_1158_);
lean_dec_ref_known(v___x_1157_, 1);
v_name_1159_ = lean_ctor_get(v_val_1158_, 1);
lean_inc(v_name_1159_);
lean_dec(v_val_1158_);
v_a_1151_ = v_name_1159_;
v_a_1152_ = v___y_1142_;
goto v___jp_1150_;
}
else
{
uint8_t v___x_1160_; 
lean_dec(v___x_1157_);
v___x_1160_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_v_1147_, v_a_1137_);
if (v___x_1160_ == 0)
{
lean_object* v___x_1162_; uint8_t v_isShared_1163_; uint8_t v_isSharedCheck_1177_; 
lean_dec_ref(v_bs_x27_1149_);
v_isSharedCheck_1177_ = !lean_is_exclusive(v_a_1136_);
if (v_isSharedCheck_1177_ == 0)
{
lean_object* v_unused_1178_; lean_object* v_unused_1179_; 
v_unused_1178_ = lean_ctor_get(v_a_1136_, 1);
lean_dec(v_unused_1178_);
v_unused_1179_ = lean_ctor_get(v_a_1136_, 0);
lean_dec(v_unused_1179_);
v___x_1162_ = v_a_1136_;
v_isShared_1163_ = v_isSharedCheck_1177_;
goto v_resetjp_1161_;
}
else
{
lean_dec(v_a_1136_);
v___x_1162_ = lean_box(0);
v_isShared_1163_ = v_isSharedCheck_1177_;
goto v_resetjp_1161_;
}
v_resetjp_1161_:
{
lean_object* v___x_1164_; lean_object* v___x_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; lean_object* v___x_1169_; uint8_t v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1175_; 
v___x_1164_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__11___closed__0));
v___x_1165_ = lean_string_append(v___x_1138_, v___x_1164_);
v___x_1166_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_v_1147_, v___x_1144_);
v___x_1167_ = lean_string_append(v___x_1165_, v___x_1166_);
lean_dec_ref(v___x_1166_);
v___x_1168_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__15___closed__0));
v___x_1169_ = lean_string_append(v___x_1167_, v___x_1168_);
v___x_1170_ = 3;
v___x_1171_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1171_, 0, v___x_1169_);
lean_ctor_set_uint8(v___x_1171_, sizeof(void*)*1, v___x_1170_);
v___x_1172_ = lean_array_get_size(v___y_1142_);
v___x_1173_ = lean_array_push(v___y_1142_, v___x_1171_);
if (v_isShared_1163_ == 0)
{
lean_ctor_set_tag(v___x_1162_, 1);
lean_ctor_set(v___x_1162_, 1, v___x_1173_);
lean_ctor_set(v___x_1162_, 0, v___x_1172_);
v___x_1175_ = v___x_1162_;
goto v_reusejp_1174_;
}
else
{
lean_object* v_reuseFailAlloc_1176_; 
v_reuseFailAlloc_1176_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1176_, 0, v___x_1172_);
lean_ctor_set(v_reuseFailAlloc_1176_, 1, v___x_1173_);
v___x_1175_ = v_reuseFailAlloc_1176_;
goto v_reusejp_1174_;
}
v_reusejp_1174_:
{
return v___x_1175_;
}
}
}
else
{
v_a_1151_ = v_v_1147_;
v_a_1152_ = v___y_1142_;
goto v___jp_1150_;
}
}
v___jp_1150_:
{
size_t v___x_1153_; size_t v___x_1154_; lean_object* v___x_1155_; 
v___x_1153_ = ((size_t)1ULL);
v___x_1154_ = lean_usize_add(v_i_1140_, v___x_1153_);
v___x_1155_ = lean_array_uset(v_bs_x27_1149_, v_i_1140_, v_a_1151_);
v_i_1140_ = v___x_1154_;
v_bs_1141_ = v___x_1155_;
v___y_1142_ = v_a_1152_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__15___boxed(lean_object* v_a_1180_, lean_object* v_a_1181_, lean_object* v___x_1182_, lean_object* v_sz_1183_, lean_object* v_i_1184_, lean_object* v_bs_1185_, lean_object* v___y_1186_, lean_object* v___y_1187_){
_start:
{
size_t v_sz_boxed_1188_; size_t v_i_boxed_1189_; lean_object* v_res_1190_; 
v_sz_boxed_1188_ = lean_unbox_usize(v_sz_1183_);
lean_dec(v_sz_1183_);
v_i_boxed_1189_ = lean_unbox_usize(v_i_1184_);
lean_dec(v_i_1184_);
v_res_1190_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__15(v_a_1180_, v_a_1181_, v___x_1182_, v_sz_boxed_1188_, v_i_boxed_1189_, v_bs_1185_, v___y_1186_);
lean_dec(v_a_1181_);
return v_res_1190_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__8(lean_object* v_a_1192_, lean_object* v___x_1193_, size_t v_sz_1194_, size_t v_i_1195_, lean_object* v_bs_1196_, lean_object* v___y_1197_){
_start:
{
uint8_t v___x_1199_; 
v___x_1199_ = lean_usize_dec_lt(v_i_1195_, v_sz_1194_);
if (v___x_1199_ == 0)
{
lean_object* v___x_1200_; 
lean_dec_ref(v___x_1193_);
v___x_1200_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1200_, 0, v_bs_1196_);
lean_ctor_set(v___x_1200_, 1, v___y_1197_);
return v___x_1200_;
}
else
{
lean_object* v_v_1201_; lean_object* v___x_1202_; 
v_v_1201_ = lean_array_uget_borrowed(v_bs_1196_, v_i_1195_);
v___x_1202_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lake_LakefileConfig_loadFromEnv_spec__5___redArg(v_a_1192_, v_v_1201_);
if (lean_obj_tag(v___x_1202_) == 1)
{
lean_object* v_val_1203_; lean_object* v___x_1204_; lean_object* v_bs_x27_1205_; size_t v___x_1206_; size_t v___x_1207_; lean_object* v___x_1208_; 
v_val_1203_ = lean_ctor_get(v___x_1202_, 0);
lean_inc(v_val_1203_);
lean_dec_ref_known(v___x_1202_, 1);
v___x_1204_ = lean_unsigned_to_nat(0u);
v_bs_x27_1205_ = lean_array_uset(v_bs_1196_, v_i_1195_, v___x_1204_);
v___x_1206_ = ((size_t)1ULL);
v___x_1207_ = lean_usize_add(v_i_1195_, v___x_1206_);
v___x_1208_ = lean_array_uset(v_bs_x27_1205_, v_i_1195_, v_val_1203_);
v_i_1195_ = v___x_1207_;
v_bs_1196_ = v___x_1208_;
goto _start;
}
else
{
lean_object* v___x_1210_; lean_object* v___x_1211_; lean_object* v___x_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; uint8_t v___x_1216_; lean_object* v___x_1217_; lean_object* v___x_1218_; lean_object* v___x_1219_; lean_object* v___x_1220_; 
lean_inc(v_v_1201_);
lean_dec(v___x_1202_);
lean_dec_ref(v_bs_1196_);
v___x_1210_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__8___closed__0));
v___x_1211_ = lean_string_append(v___x_1193_, v___x_1210_);
v___x_1212_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_v_1201_, v___x_1199_);
v___x_1213_ = lean_string_append(v___x_1211_, v___x_1212_);
lean_dec_ref(v___x_1212_);
v___x_1214_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__6___closed__1));
v___x_1215_ = lean_string_append(v___x_1213_, v___x_1214_);
v___x_1216_ = 3;
v___x_1217_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1217_, 0, v___x_1215_);
lean_ctor_set_uint8(v___x_1217_, sizeof(void*)*1, v___x_1216_);
v___x_1218_ = lean_array_get_size(v___y_1197_);
v___x_1219_ = lean_array_push(v___y_1197_, v___x_1217_);
v___x_1220_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1220_, 0, v___x_1218_);
lean_ctor_set(v___x_1220_, 1, v___x_1219_);
return v___x_1220_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__8___boxed(lean_object* v_a_1221_, lean_object* v___x_1222_, lean_object* v_sz_1223_, lean_object* v_i_1224_, lean_object* v_bs_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_){
_start:
{
size_t v_sz_boxed_1228_; size_t v_i_boxed_1229_; lean_object* v_res_1230_; 
v_sz_boxed_1228_ = lean_unbox_usize(v_sz_1223_);
lean_dec(v_sz_1223_);
v_i_boxed_1229_ = lean_unbox_usize(v_i_1224_);
lean_dec(v_i_1224_);
v_res_1230_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__8(v_a_1221_, v___x_1222_, v_sz_boxed_1228_, v_i_boxed_1229_, v_bs_1225_, v___y_1226_);
lean_dec(v_a_1221_);
return v_res_1230_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_LakefileConfig_loadFromEnv_spec__13(lean_object* v_env_1231_, lean_object* v_opts_1232_, lean_object* v_as_1233_, size_t v_sz_1234_, size_t v_i_1235_, lean_object* v_b_1236_){
_start:
{
uint8_t v___x_1237_; 
v___x_1237_ = lean_usize_dec_lt(v_i_1235_, v_sz_1234_);
if (v___x_1237_ == 0)
{
uint8_t v_tag_1238_; 
v_tag_1238_ = 1;
struct lean_results_1 _res = {v_b_1236_, v_tag_1238_};
return _res;
}
else
{
lean_object* v___x_1239_; lean_object* v_a_1240_; lean_object* v___y_1241_; uint8_t v___y_1242_; 
v___x_1239_ = l_Lake_instTypeNamePackageFacetDecl;
v_a_1240_ = lean_array_uget_borrowed(v_as_1233_, v_i_1235_);
lean_inc(v_a_1240_);
{
struct lean_results_1 _res = l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck___redArg(v_env_1231_, v_opts_1232_, v___x_1239_, v_a_1240_);
v___y_1241_ = _res.v0;
v___y_1242_ = _res.v1;
}
if (v___y_1242_ == 0)
{
uint8_t v_tag_1243_; 
lean_dec_ref(v_b_1236_);
v_tag_1243_ = 0;
struct lean_results_1 _res = {v___y_1241_, v_tag_1243_};
return _res;
}
else
{
lean_object* v_name_1244_; lean_object* v_config_1245_; lean_object* v___x_1247_; uint8_t v_isShared_1248_; uint8_t v_isSharedCheck_1257_; 
v_name_1244_ = lean_ctor_get(v___y_1241_, 0);
v_config_1245_ = lean_ctor_get(v___y_1241_, 1);
v_isSharedCheck_1257_ = !lean_is_exclusive(v___y_1241_);
if (v_isSharedCheck_1257_ == 0)
{
v___x_1247_ = v___y_1241_;
v_isShared_1248_ = v_isSharedCheck_1257_;
goto v_resetjp_1246_;
}
else
{
lean_inc(v_config_1245_);
lean_inc(v_name_1244_);
lean_dec(v___y_1241_);
v___x_1247_ = lean_box(0);
v_isShared_1248_ = v_isSharedCheck_1257_;
goto v_resetjp_1246_;
}
v_resetjp_1246_:
{
lean_object* v___x_1250_; 
if (v_isShared_1248_ == 0)
{
v___x_1250_ = v___x_1247_;
goto v_reusejp_1249_;
}
else
{
lean_object* v_reuseFailAlloc_1256_; 
v_reuseFailAlloc_1256_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1256_, 0, v_name_1244_);
lean_ctor_set(v_reuseFailAlloc_1256_, 1, v_config_1245_);
v___x_1250_ = v_reuseFailAlloc_1256_;
goto v_reusejp_1249_;
}
v_reusejp_1249_:
{
lean_object* v___x_1251_; size_t v___x_1252_; size_t v___x_1253_; 
v___x_1251_ = lean_array_push(v_b_1236_, v___x_1250_);
v___x_1252_ = ((size_t)1ULL);
v___x_1253_ = lean_usize_add(v_i_1235_, v___x_1252_);
v_i_1235_ = v___x_1253_;
v_b_1236_ = v___x_1251_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_LakefileConfig_loadFromEnv_spec__13___boxed(lean_object* v_env_1258_, lean_object* v_opts_1259_, lean_object* v_as_1260_, lean_object* v_sz_1261_, lean_object* v_i_1262_, lean_object* v_b_1263_){
_start:
{
size_t v_sz_boxed_1264_; size_t v_i_boxed_1265_; lean_object* v_res_1266_; 
v_sz_boxed_1264_ = lean_unbox_usize(v_sz_1261_);
lean_dec(v_sz_1261_);
v_i_boxed_1265_ = lean_unbox_usize(v_i_1262_);
lean_dec(v_i_1262_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_LakefileConfig_loadFromEnv_spec__13(v_env_1258_, v_opts_1259_, v_as_1260_, v_sz_boxed_1264_, v_i_boxed_1265_, v_b_1263_);
v_res_1266_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1266_, 0, _res.v0);
}
lean_dec_ref(v_as_1260_);
lean_dec_ref(v_opts_1259_);
lean_dec_ref(v_env_1258_);
return v_res_1266_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__10(lean_object* v_env_1267_, lean_object* v_opts_1268_, size_t v_sz_1269_, size_t v_i_1270_, lean_object* v_bs_1271_){
_start:
{
uint8_t v___x_1272_; 
v___x_1272_ = lean_usize_dec_lt(v_i_1270_, v_sz_1269_);
if (v___x_1272_ == 0)
{
uint8_t v_tag_1273_; 
v_tag_1273_ = 1;
struct lean_results_1 _res = {v_bs_1271_, v_tag_1273_};
return _res;
}
else
{
lean_object* v___x_1274_; lean_object* v_v_1275_; lean_object* v___y_1276_; uint8_t v___y_1277_; 
v___x_1274_ = l_Lake_instImpl_00___x40_Lake_Config_Dependency_35947708____hygCtx___hyg_20_;
v_v_1275_ = lean_array_uget_borrowed(v_bs_1271_, v_i_1270_);
lean_inc(v_v_1275_);
{
struct lean_results_1 _res = l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck___redArg(v_env_1267_, v_opts_1268_, v___x_1274_, v_v_1275_);
v___y_1276_ = _res.v0;
v___y_1277_ = _res.v1;
}
if (v___y_1277_ == 0)
{
uint8_t v_tag_1278_; 
lean_dec_ref(v_bs_1271_);
v_tag_1278_ = 0;
struct lean_results_1 _res = {v___y_1276_, v_tag_1278_};
return _res;
}
else
{
lean_object* v___x_1279_; lean_object* v_bs_x27_1280_; size_t v___x_1281_; size_t v___x_1282_; lean_object* v___x_1283_; 
v___x_1279_ = lean_unsigned_to_nat(0u);
v_bs_x27_1280_ = lean_array_uset(v_bs_1271_, v_i_1270_, v___x_1279_);
v___x_1281_ = ((size_t)1ULL);
v___x_1282_ = lean_usize_add(v_i_1270_, v___x_1281_);
v___x_1283_ = lean_array_uset(v_bs_x27_1280_, v_i_1270_, v___y_1276_);
v_i_1270_ = v___x_1282_;
v_bs_1271_ = v___x_1283_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__10___boxed(lean_object* v_env_1286_, lean_object* v_opts_1287_, lean_object* v_sz_1288_, lean_object* v_i_1289_, lean_object* v_bs_1290_){
_start:
{
size_t v_sz_boxed_1291_; size_t v_i_boxed_1292_; lean_object* v_res_1293_; 
v_sz_boxed_1291_ = lean_unbox_usize(v_sz_1288_);
lean_dec(v_sz_1288_);
v_i_boxed_1292_ = lean_unbox_usize(v_i_1289_);
lean_dec(v_i_1289_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__10(v_env_1286_, v_opts_1287_, v_sz_boxed_1291_, v_i_boxed_1292_, v_bs_1290_);
v_res_1293_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1293_, 0, _res.v0);
}
lean_dec_ref(v_opts_1287_);
lean_dec_ref(v_env_1286_);
return v_res_1293_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_LakefileConfig_loadFromEnv_spec__14(lean_object* v_env_1294_, lean_object* v_opts_1295_, lean_object* v_as_1296_, size_t v_sz_1297_, size_t v_i_1298_, lean_object* v_b_1299_){
_start:
{
uint8_t v___x_1300_; 
v___x_1300_ = lean_usize_dec_lt(v_i_1298_, v_sz_1297_);
if (v___x_1300_ == 0)
{
uint8_t v_tag_1301_; 
v_tag_1301_ = 1;
struct lean_results_1 _res = {v_b_1299_, v_tag_1301_};
return _res;
}
else
{
lean_object* v___x_1302_; lean_object* v_a_1303_; lean_object* v___y_1304_; uint8_t v___y_1305_; 
v___x_1302_ = l_Lake_instTypeNameLibraryFacetDecl;
v_a_1303_ = lean_array_uget_borrowed(v_as_1296_, v_i_1298_);
lean_inc(v_a_1303_);
{
struct lean_results_1 _res = l___private_Lake_Load_Lean_Eval_0__Lake_unsafeEvalConstCheck___redArg(v_env_1294_, v_opts_1295_, v___x_1302_, v_a_1303_);
v___y_1304_ = _res.v0;
v___y_1305_ = _res.v1;
}
if (v___y_1305_ == 0)
{
uint8_t v_tag_1306_; 
lean_dec_ref(v_b_1299_);
v_tag_1306_ = 0;
struct lean_results_1 _res = {v___y_1304_, v_tag_1306_};
return _res;
}
else
{
lean_object* v_name_1307_; lean_object* v_config_1308_; lean_object* v___x_1310_; uint8_t v_isShared_1311_; uint8_t v_isSharedCheck_1320_; 
v_name_1307_ = lean_ctor_get(v___y_1304_, 0);
v_config_1308_ = lean_ctor_get(v___y_1304_, 1);
v_isSharedCheck_1320_ = !lean_is_exclusive(v___y_1304_);
if (v_isSharedCheck_1320_ == 0)
{
v___x_1310_ = v___y_1304_;
v_isShared_1311_ = v_isSharedCheck_1320_;
goto v_resetjp_1309_;
}
else
{
lean_inc(v_config_1308_);
lean_inc(v_name_1307_);
lean_dec(v___y_1304_);
v___x_1310_ = lean_box(0);
v_isShared_1311_ = v_isSharedCheck_1320_;
goto v_resetjp_1309_;
}
v_resetjp_1309_:
{
lean_object* v___x_1313_; 
if (v_isShared_1311_ == 0)
{
v___x_1313_ = v___x_1310_;
goto v_reusejp_1312_;
}
else
{
lean_object* v_reuseFailAlloc_1319_; 
v_reuseFailAlloc_1319_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1319_, 0, v_name_1307_);
lean_ctor_set(v_reuseFailAlloc_1319_, 1, v_config_1308_);
v___x_1313_ = v_reuseFailAlloc_1319_;
goto v_reusejp_1312_;
}
v_reusejp_1312_:
{
lean_object* v___x_1314_; size_t v___x_1315_; size_t v___x_1316_; 
v___x_1314_ = lean_array_push(v_b_1299_, v___x_1313_);
v___x_1315_ = ((size_t)1ULL);
v___x_1316_ = lean_usize_add(v_i_1298_, v___x_1315_);
v_i_1298_ = v___x_1316_;
v_b_1299_ = v___x_1314_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_LakefileConfig_loadFromEnv_spec__14___boxed(lean_object* v_env_1321_, lean_object* v_opts_1322_, lean_object* v_as_1323_, lean_object* v_sz_1324_, lean_object* v_i_1325_, lean_object* v_b_1326_){
_start:
{
size_t v_sz_boxed_1327_; size_t v_i_boxed_1328_; lean_object* v_res_1329_; 
v_sz_boxed_1327_ = lean_unbox_usize(v_sz_1324_);
lean_dec(v_sz_1324_);
v_i_boxed_1328_ = lean_unbox_usize(v_i_1325_);
lean_dec(v_i_1325_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_LakefileConfig_loadFromEnv_spec__14(v_env_1321_, v_opts_1322_, v_as_1323_, v_sz_boxed_1327_, v_i_boxed_1328_, v_b_1326_);
v_res_1329_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1329_, 0, _res.v0);
}
lean_dec_ref(v_as_1323_);
lean_dec_ref(v_opts_1322_);
lean_dec_ref(v_env_1321_);
return v_res_1329_;
}
}
LEAN_EXPORT lean_object* l_Lake_LakefileConfig_loadFromEnv(lean_object* v_env_1336_, lean_object* v_opts_1337_, lean_object* v_a_1338_){
_start:
{
lean_object* v_a_1341_; lean_object* v_a_1342_; lean_object* v_a_1345_; lean_object* v_a_1346_; lean_object* v___x_1348_; lean_object* v___f_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; lean_object* v___y_1352_; uint8_t v___y_1353_; 
v___x_1348_ = l_Lake_instImpl_00___x40_Lake_Config_ConfigDecl_1050678479____hygCtx___hyg_41_;
lean_inc_ref(v_opts_1337_);
lean_inc_ref(v_env_1336_);
v___f_1349_ = lean_alloc_closure((void*)(l_Lake_LakefileConfig_loadFromEnv___lam__0___boxed), 4, 3);
lean_closure_set(v___f_1349_, 0, v_env_1336_);
lean_closure_set(v___f_1349_, 1, v_opts_1337_);
lean_closure_set(v___f_1349_, 2, v___x_1348_);
v___x_1350_ = l_Lake_instTypeNameScriptFn;
{
struct lean_results_1 _res = l___private_Lake_Load_Lean_Eval_0__Lake_PackageDecl_loadFromEnv(v_env_1336_, v_opts_1337_);
v___x_1351_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1351_, 0, _res.v0);
}
{
struct lean_results_1 _res = l_IO_ofExcept___at___00Lake_LakefileConfig_loadFromEnv_spec__0___redArg(v___x_1351_);
v___y_1352_ = _res.v0;
v___y_1353_ = _res.v1;
}
if (v___y_1353_ == 0)
{
lean_object* v_baseName_1354_; lean_object* v_keyName_1355_; lean_object* v_config_1356_; uint8_t v___x_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v___f_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; lean_object* v___y_1363_; uint8_t v___y_1364_; 
v_baseName_1354_ = lean_ctor_get(v___y_1352_, 0);
v_keyName_1355_ = lean_ctor_get(v___y_1352_, 1);
v_config_1356_ = lean_ctor_get(v___y_1352_, 3);
v___x_1357_ = 0;
lean_inc(v_baseName_1354_);
v___x_1358_ = l_Lean_Name_toString(v_baseName_1354_, v___x_1357_);
v___x_1359_ = lean_box(v___x_1357_);
lean_inc_ref(v_opts_1337_);
lean_inc_ref(v_env_1336_);
lean_inc_ref(v___x_1358_);
v___f_1360_ = lean_alloc_closure((void*)(l_Lake_LakefileConfig_loadFromEnv___lam__1___boxed), 8, 5);
lean_closure_set(v___f_1360_, 0, v___x_1358_);
lean_closure_set(v___f_1360_, 1, v___x_1359_);
lean_closure_set(v___f_1360_, 2, v_env_1336_);
lean_closure_set(v___f_1360_, 3, v_opts_1337_);
lean_closure_set(v___f_1360_, 4, v___x_1350_);
v___x_1361_ = l_Lake_targetAttr;
{
struct lean_results_1 _res = l___private_Lake_Load_Lean_Eval_0__Lake_mkOrdTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__3___redArg(v_env_1336_, v___x_1361_, v___f_1349_);
v___x_1362_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1362_, 0, _res.v0);
}
{
struct lean_results_1 _res = l_IO_ofExcept___at___00Lake_LakefileConfig_loadFromEnv_spec__0___redArg(v___x_1362_);
v___y_1363_ = _res.v0;
v___y_1364_ = _res.v1;
}
if (v___y_1364_ == 0)
{
lean_object* v_toArray_1365_; size_t v_sz_1366_; size_t v___x_1367_; lean_object* v___x_1368_; 
v_toArray_1365_ = lean_ctor_get(v___y_1363_, 1);
v_sz_1366_ = lean_array_size(v_toArray_1365_);
v___x_1367_ = ((size_t)0ULL);
lean_inc_ref(v_toArray_1365_);
lean_inc(v_keyName_1355_);
v___x_1368_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__4(v_keyName_1355_, v_sz_1366_, v___x_1367_, v_toArray_1365_, v_a_1338_);
if (lean_ptr_tag(v___x_1368_) == 0)
{
lean_object* v_a_1369_; lean_object* v_a_1370_; lean_object* v___x_1372_; uint8_t v_isShared_1373_; uint8_t v_isSharedCheck_1644_; 
v_a_1369_ = lean_ctor_get(v___x_1368_, 0);
v_a_1370_ = lean_ctor_get(v___x_1368_, 1);
v_isSharedCheck_1644_ = !lean_is_exclusive(v___x_1368_);
if (v_isSharedCheck_1644_ == 0)
{
v___x_1372_ = v___x_1368_;
v_isShared_1373_ = v_isSharedCheck_1644_;
goto v_resetjp_1371_;
}
else
{
lean_inc(v_a_1370_);
lean_inc(v_a_1369_);
lean_dec(v___x_1368_);
v___x_1372_ = lean_box(0);
v_isShared_1373_ = v_isSharedCheck_1644_;
goto v_resetjp_1371_;
}
v_resetjp_1371_:
{
lean_object* v___y_1375_; lean_object* v___y_1376_; lean_object* v___y_1377_; lean_object* v___y_1378_; lean_object* v___y_1379_; lean_object* v___y_1380_; lean_object* v___y_1381_; lean_object* v___y_1382_; lean_object* v___y_1383_; lean_object* v___y_1384_; lean_object* v___y_1385_; lean_object* v___x_1400_; lean_object* v___x_1401_; lean_object* v___y_1403_; lean_object* v___y_1404_; lean_object* v___y_1405_; lean_object* v___y_1406_; lean_object* v___y_1407_; lean_object* v___y_1408_; lean_object* v___y_1409_; lean_object* v___y_1410_; lean_object* v_a_1411_; lean_object* v_a_1412_; lean_object* v___y_1429_; lean_object* v___y_1430_; lean_object* v___y_1431_; lean_object* v___y_1432_; lean_object* v___y_1433_; lean_object* v___y_1434_; lean_object* v___y_1435_; lean_object* v___y_1436_; lean_object* v_a_1437_; lean_object* v_a_1438_; lean_object* v___y_1476_; lean_object* v___y_1477_; lean_object* v_a_1478_; lean_object* v_a_1479_; lean_object* v___y_1579_; lean_object* v_a_1580_; lean_object* v___x_1613_; lean_object* v_a_1615_; lean_object* v_a_1616_; uint8_t v___x_1630_; 
v___x_1400_ = lean_box(1);
v___x_1401_ = lean_unsigned_to_nat(0u);
v___x_1613_ = lean_array_get_size(v_a_1369_);
v___x_1630_ = lean_nat_dec_lt(v___x_1401_, v___x_1613_);
if (v___x_1630_ == 0)
{
v_a_1615_ = v___x_1400_;
v_a_1616_ = v_a_1370_;
goto v___jp_1614_;
}
else
{
size_t v___x_1631_; lean_object* v___x_1632_; 
v___x_1631_ = lean_usize_of_nat(v___x_1613_);
lean_inc_ref(v___x_1358_);
v___x_1632_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__18___redArg(v___x_1358_, v_a_1369_, v___x_1367_, v___x_1631_, v___x_1400_, v_a_1370_);
if (lean_ptr_tag(v___x_1632_) == 0)
{
lean_object* v_a_1633_; lean_object* v_a_1634_; 
v_a_1633_ = lean_ctor_get(v___x_1632_, 0);
lean_inc(v_a_1633_);
v_a_1634_ = lean_ctor_get(v___x_1632_, 1);
lean_inc(v_a_1634_);
lean_dec_ref_known(v___x_1632_, 2);
v_a_1615_ = v_a_1633_;
v_a_1616_ = v_a_1634_;
goto v___jp_1614_;
}
else
{
lean_object* v_a_1635_; lean_object* v_a_1636_; lean_object* v___x_1638_; uint8_t v_isShared_1639_; uint8_t v_isSharedCheck_1643_; 
lean_del_object(v___x_1372_);
lean_dec(v_a_1369_);
lean_dec(v___y_1363_);
lean_dec_ref(v___f_1360_);
lean_dec_ref(v___x_1358_);
lean_dec(v___y_1352_);
lean_dec_ref(v_opts_1337_);
lean_dec_ref(v_env_1336_);
v_a_1635_ = lean_ctor_get(v___x_1632_, 0);
v_a_1636_ = lean_ctor_get(v___x_1632_, 1);
v_isSharedCheck_1643_ = !lean_is_exclusive(v___x_1632_);
if (v_isSharedCheck_1643_ == 0)
{
v___x_1638_ = v___x_1632_;
v_isShared_1639_ = v_isSharedCheck_1643_;
goto v_resetjp_1637_;
}
else
{
lean_inc(v_a_1636_);
lean_inc(v_a_1635_);
lean_dec(v___x_1632_);
v___x_1638_ = lean_box(0);
v_isShared_1639_ = v_isSharedCheck_1643_;
goto v_resetjp_1637_;
}
v_resetjp_1637_:
{
lean_object* v___x_1641_; 
if (v_isShared_1639_ == 0)
{
v___x_1641_ = v___x_1638_;
goto v_reusejp_1640_;
}
else
{
lean_object* v_reuseFailAlloc_1642_; 
v_reuseFailAlloc_1642_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1642_, 0, v_a_1635_);
lean_ctor_set(v_reuseFailAlloc_1642_, 1, v_a_1636_);
v___x_1641_ = v_reuseFailAlloc_1642_;
goto v_reusejp_1640_;
}
v_reusejp_1640_:
{
return v___x_1641_;
}
}
}
}
v___jp_1374_:
{
lean_object* v___y_1386_; uint8_t v___y_1387_; 
{
struct lean_results_1 _res = l_IO_ofExcept___at___00Lake_LakefileConfig_loadFromEnv_spec__0___redArg(v___y_1385_);
v___y_1386_ = _res.v0;
v___y_1387_ = _res.v1;
}
if (v___y_1387_ == 0)
{
lean_object* v___x_1388_; lean_object* v___x_1390_; 
v___x_1388_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_1388_, 0, v___y_1352_);
lean_ctor_set(v___x_1388_, 1, v___y_1380_);
lean_ctor_set(v___x_1388_, 2, v___y_1386_);
lean_ctor_set(v___x_1388_, 3, v_a_1369_);
lean_ctor_set(v___x_1388_, 4, v___y_1381_);
lean_ctor_set(v___x_1388_, 5, v___y_1382_);
lean_ctor_set(v___x_1388_, 6, v___y_1379_);
lean_ctor_set(v___x_1388_, 7, v___y_1378_);
lean_ctor_set(v___x_1388_, 8, v___y_1377_);
lean_ctor_set(v___x_1388_, 9, v___y_1383_);
lean_ctor_set(v___x_1388_, 10, v___y_1375_);
lean_ctor_set(v___x_1388_, 11, v___y_1376_);
if (v_isShared_1373_ == 0)
{
lean_ctor_set(v___x_1372_, 1, v___y_1384_);
lean_ctor_set(v___x_1372_, 0, v___x_1388_);
v___x_1390_ = v___x_1372_;
goto v_reusejp_1389_;
}
else
{
lean_object* v_reuseFailAlloc_1391_; 
v_reuseFailAlloc_1391_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1391_, 0, v___x_1388_);
lean_ctor_set(v_reuseFailAlloc_1391_, 1, v___y_1384_);
v___x_1390_ = v_reuseFailAlloc_1391_;
goto v_reusejp_1389_;
}
v_reusejp_1389_:
{
return v___x_1390_;
}
}
else
{
lean_object* v___x_1392_; uint8_t v___x_1393_; lean_object* v___x_1394_; lean_object* v___x_1395_; lean_object* v___x_1396_; lean_object* v___x_1398_; 
lean_dec_ref(v___y_1383_);
lean_dec_ref(v___y_1382_);
lean_dec(v___y_1381_);
lean_dec_ref(v___y_1380_);
lean_dec(v___y_1379_);
lean_dec(v___y_1378_);
lean_dec_ref(v___y_1377_);
lean_dec_ref(v___y_1376_);
lean_dec_ref(v___y_1375_);
lean_dec(v_a_1369_);
lean_dec(v___y_1352_);
v___x_1392_ = lean_io_error_to_string(v___y_1386_);
v___x_1393_ = 3;
v___x_1394_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1394_, 0, v___x_1392_);
lean_ctor_set_uint8(v___x_1394_, sizeof(void*)*1, v___x_1393_);
v___x_1395_ = lean_array_get_size(v___y_1384_);
v___x_1396_ = lean_array_push(v___y_1384_, v___x_1394_);
if (v_isShared_1373_ == 0)
{
lean_ctor_set_tag(v___x_1372_, 1);
lean_ctor_set(v___x_1372_, 1, v___x_1396_);
lean_ctor_set(v___x_1372_, 0, v___x_1395_);
v___x_1398_ = v___x_1372_;
goto v_reusejp_1397_;
}
else
{
lean_object* v_reuseFailAlloc_1399_; 
v_reuseFailAlloc_1399_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1399_, 0, v___x_1395_);
lean_ctor_set(v_reuseFailAlloc_1399_, 1, v___x_1396_);
v___x_1398_ = v_reuseFailAlloc_1399_;
goto v_reusejp_1397_;
}
v_reusejp_1397_:
{
return v___x_1398_;
}
}
}
v___jp_1402_:
{
lean_object* v___x_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; size_t v_sz_1416_; lean_object* v___x_1417_; 
v___x_1413_ = ((lean_object*)(l_Lake_LakefileConfig_loadFromEnv___closed__0));
v___x_1414_ = l_Lake_moduleFacetAttr;
v___x_1415_ = l_Lake_OrderedTagAttribute_getAllEntries(v___x_1414_, v_env_1336_);
v_sz_1416_ = lean_array_size(v___x_1415_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_LakefileConfig_loadFromEnv_spec__12(v_env_1336_, v_opts_1337_, v___x_1415_, v_sz_1416_, v___x_1367_, v___x_1413_);
v___x_1417_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1417_, 0, _res.v0);
}
lean_dec_ref(v___x_1415_);
if (lean_ptr_tag(v___x_1417_) == 0)
{
lean_dec_ref(v_opts_1337_);
lean_dec_ref(v_env_1336_);
v___y_1375_ = v___y_1403_;
v___y_1376_ = v_a_1411_;
v___y_1377_ = v___y_1404_;
v___y_1378_ = v___y_1405_;
v___y_1379_ = v___y_1406_;
v___y_1380_ = v___y_1407_;
v___y_1381_ = v___y_1408_;
v___y_1382_ = v___y_1409_;
v___y_1383_ = v___y_1410_;
v___y_1384_ = v_a_1412_;
v___y_1385_ = v___x_1417_;
goto v___jp_1374_;
}
else
{
lean_object* v_a_1418_; lean_object* v___x_1419_; lean_object* v___x_1420_; size_t v_sz_1421_; lean_object* v___x_1422_; 
v_a_1418_ = lean_ctor_get(v___x_1417_, 0);
lean_inc(v_a_1418_);
lean_dec_ref_known(v___x_1417_, 1);
v___x_1419_ = l_Lake_packageFacetAttr;
v___x_1420_ = l_Lake_OrderedTagAttribute_getAllEntries(v___x_1419_, v_env_1336_);
v_sz_1421_ = lean_array_size(v___x_1420_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_LakefileConfig_loadFromEnv_spec__13(v_env_1336_, v_opts_1337_, v___x_1420_, v_sz_1421_, v___x_1367_, v_a_1418_);
v___x_1422_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1422_, 0, _res.v0);
}
lean_dec_ref(v___x_1420_);
if (lean_ptr_tag(v___x_1422_) == 0)
{
lean_dec_ref(v_opts_1337_);
lean_dec_ref(v_env_1336_);
v___y_1375_ = v___y_1403_;
v___y_1376_ = v_a_1411_;
v___y_1377_ = v___y_1404_;
v___y_1378_ = v___y_1405_;
v___y_1379_ = v___y_1406_;
v___y_1380_ = v___y_1407_;
v___y_1381_ = v___y_1408_;
v___y_1382_ = v___y_1409_;
v___y_1383_ = v___y_1410_;
v___y_1384_ = v_a_1412_;
v___y_1385_ = v___x_1422_;
goto v___jp_1374_;
}
else
{
lean_object* v_a_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; size_t v_sz_1426_; lean_object* v___x_1427_; 
v_a_1423_ = lean_ctor_get(v___x_1422_, 0);
lean_inc(v_a_1423_);
lean_dec_ref_known(v___x_1422_, 1);
v___x_1424_ = l_Lake_libraryFacetAttr;
v___x_1425_ = l_Lake_OrderedTagAttribute_getAllEntries(v___x_1424_, v_env_1336_);
v_sz_1426_ = lean_array_size(v___x_1425_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_LakefileConfig_loadFromEnv_spec__14(v_env_1336_, v_opts_1337_, v___x_1425_, v_sz_1426_, v___x_1367_, v_a_1423_);
v___x_1427_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1427_, 0, _res.v0);
}
lean_dec_ref(v___x_1425_);
lean_dec_ref(v_opts_1337_);
lean_dec_ref(v_env_1336_);
v___y_1375_ = v___y_1403_;
v___y_1376_ = v_a_1411_;
v___y_1377_ = v___y_1404_;
v___y_1378_ = v___y_1405_;
v___y_1379_ = v___y_1406_;
v___y_1380_ = v___y_1407_;
v___y_1381_ = v___y_1408_;
v___y_1382_ = v___y_1409_;
v___y_1383_ = v___y_1410_;
v___y_1384_ = v_a_1412_;
v___y_1385_ = v___x_1427_;
goto v___jp_1374_;
}
}
}
v___jp_1428_:
{
lean_object* v___x_1439_; lean_object* v___x_1440_; size_t v_sz_1441_; lean_object* v___x_1442_; 
v___x_1439_ = l_Lake_lintDriverAttr;
v___x_1440_ = l_Lake_OrderedTagAttribute_getAllEntries(v___x_1439_, v_env_1336_);
v_sz_1441_ = lean_array_size(v___x_1440_);
lean_inc_ref(v___x_1358_);
v___x_1442_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__15(v___y_1363_, v___y_1430_, v___x_1358_, v_sz_1441_, v___x_1367_, v___x_1440_, v_a_1438_);
if (lean_ptr_tag(v___x_1442_) == 0)
{
lean_object* v_a_1443_; lean_object* v_a_1444_; lean_object* v___x_1445_; uint8_t v___x_1446_; 
v_a_1443_ = lean_ctor_get(v___x_1442_, 0);
lean_inc(v_a_1443_);
v_a_1444_ = lean_ctor_get(v___x_1442_, 1);
lean_inc(v_a_1444_);
lean_dec_ref_known(v___x_1442_, 2);
v___x_1445_ = lean_array_get_size(v_a_1443_);
v___x_1446_ = lean_nat_dec_lt(v___y_1431_, v___x_1445_);
if (v___x_1446_ == 0)
{
uint8_t v___x_1447_; 
v___x_1447_ = lean_nat_dec_lt(v___x_1401_, v___x_1445_);
if (v___x_1447_ == 0)
{
lean_object* v_lintDriver_1448_; 
lean_dec(v_a_1443_);
lean_dec_ref(v___x_1358_);
v_lintDriver_1448_ = lean_ctor_get(v_config_1356_, 15);
lean_inc_ref(v_lintDriver_1448_);
v___y_1403_ = v_a_1437_;
v___y_1404_ = v___y_1429_;
v___y_1405_ = v___y_1430_;
v___y_1406_ = v___y_1432_;
v___y_1407_ = v___y_1433_;
v___y_1408_ = v___y_1434_;
v___y_1409_ = v___y_1435_;
v___y_1410_ = v___y_1436_;
v_a_1411_ = v_lintDriver_1448_;
v_a_1412_ = v_a_1444_;
goto v___jp_1402_;
}
else
{
lean_object* v_lintDriver_1449_; lean_object* v___x_1450_; uint8_t v___x_1451_; 
v_lintDriver_1449_ = lean_ctor_get(v_config_1356_, 15);
v___x_1450_ = lean_string_utf8_byte_size(v_lintDriver_1449_);
v___x_1451_ = lean_nat_dec_eq(v___x_1450_, v___x_1401_);
if (v___x_1451_ == 0)
{
lean_object* v___x_1452_; lean_object* v___x_1453_; uint8_t v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; 
lean_dec(v_a_1443_);
lean_dec_ref(v_a_1437_);
lean_dec_ref(v___y_1436_);
lean_dec_ref(v___y_1435_);
lean_dec(v___y_1434_);
lean_dec_ref(v___y_1433_);
lean_dec(v___y_1432_);
lean_dec(v___y_1430_);
lean_dec_ref(v___y_1429_);
lean_del_object(v___x_1372_);
lean_dec(v_a_1369_);
lean_dec(v___y_1352_);
lean_dec_ref(v_opts_1337_);
lean_dec_ref(v_env_1336_);
v___x_1452_ = ((lean_object*)(l_Lake_LakefileConfig_loadFromEnv___closed__1));
v___x_1453_ = lean_string_append(v___x_1358_, v___x_1452_);
v___x_1454_ = 3;
v___x_1455_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1455_, 0, v___x_1453_);
lean_ctor_set_uint8(v___x_1455_, sizeof(void*)*1, v___x_1454_);
v___x_1456_ = lean_array_get_size(v_a_1444_);
v___x_1457_ = lean_array_push(v_a_1444_, v___x_1455_);
v_a_1345_ = v___x_1456_;
v_a_1346_ = v___x_1457_;
goto v___jp_1344_;
}
else
{
lean_object* v___x_1458_; lean_object* v___x_1459_; 
lean_dec_ref(v___x_1358_);
v___x_1458_ = lean_array_fget(v_a_1443_, v___x_1401_);
lean_dec(v_a_1443_);
v___x_1459_ = l_Lean_Name_toString(v___x_1458_, v___x_1447_);
v___y_1403_ = v_a_1437_;
v___y_1404_ = v___y_1429_;
v___y_1405_ = v___y_1430_;
v___y_1406_ = v___y_1432_;
v___y_1407_ = v___y_1433_;
v___y_1408_ = v___y_1434_;
v___y_1409_ = v___y_1435_;
v___y_1410_ = v___y_1436_;
v_a_1411_ = v___x_1459_;
v_a_1412_ = v_a_1444_;
goto v___jp_1402_;
}
}
}
else
{
lean_object* v___x_1460_; lean_object* v___x_1461_; uint8_t v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; 
lean_dec(v_a_1443_);
lean_dec_ref(v_a_1437_);
lean_dec_ref(v___y_1436_);
lean_dec_ref(v___y_1435_);
lean_dec(v___y_1434_);
lean_dec_ref(v___y_1433_);
lean_dec(v___y_1432_);
lean_dec(v___y_1430_);
lean_dec_ref(v___y_1429_);
lean_del_object(v___x_1372_);
lean_dec(v_a_1369_);
lean_dec(v___y_1352_);
lean_dec_ref(v_opts_1337_);
lean_dec_ref(v_env_1336_);
v___x_1460_ = ((lean_object*)(l_Lake_LakefileConfig_loadFromEnv___closed__2));
v___x_1461_ = lean_string_append(v___x_1358_, v___x_1460_);
v___x_1462_ = 3;
v___x_1463_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1463_, 0, v___x_1461_);
lean_ctor_set_uint8(v___x_1463_, sizeof(void*)*1, v___x_1462_);
v___x_1464_ = lean_array_get_size(v_a_1444_);
v___x_1465_ = lean_array_push(v_a_1444_, v___x_1463_);
v_a_1345_ = v___x_1464_;
v_a_1346_ = v___x_1465_;
goto v___jp_1344_;
}
}
else
{
lean_object* v_a_1466_; lean_object* v_a_1467_; lean_object* v___x_1469_; uint8_t v_isShared_1470_; uint8_t v_isSharedCheck_1474_; 
lean_dec_ref(v_a_1437_);
lean_dec_ref(v___y_1436_);
lean_dec_ref(v___y_1435_);
lean_dec(v___y_1434_);
lean_dec_ref(v___y_1433_);
lean_dec(v___y_1432_);
lean_dec(v___y_1430_);
lean_dec_ref(v___y_1429_);
lean_del_object(v___x_1372_);
lean_dec(v_a_1369_);
lean_dec_ref(v___x_1358_);
lean_dec(v___y_1352_);
lean_dec_ref(v_opts_1337_);
lean_dec_ref(v_env_1336_);
v_a_1466_ = lean_ctor_get(v___x_1442_, 0);
v_a_1467_ = lean_ctor_get(v___x_1442_, 1);
v_isSharedCheck_1474_ = !lean_is_exclusive(v___x_1442_);
if (v_isSharedCheck_1474_ == 0)
{
v___x_1469_ = v___x_1442_;
v_isShared_1470_ = v_isSharedCheck_1474_;
goto v_resetjp_1468_;
}
else
{
lean_inc(v_a_1467_);
lean_inc(v_a_1466_);
lean_dec(v___x_1442_);
v___x_1469_ = lean_box(0);
v_isShared_1470_ = v_isSharedCheck_1474_;
goto v_resetjp_1468_;
}
v_resetjp_1468_:
{
lean_object* v___x_1472_; 
if (v_isShared_1470_ == 0)
{
v___x_1472_ = v___x_1469_;
goto v_reusejp_1471_;
}
else
{
lean_object* v_reuseFailAlloc_1473_; 
v_reuseFailAlloc_1473_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1473_, 0, v_a_1466_);
lean_ctor_set(v_reuseFailAlloc_1473_, 1, v_a_1467_);
v___x_1472_ = v_reuseFailAlloc_1473_;
goto v_reusejp_1471_;
}
v_reusejp_1471_:
{
return v___x_1472_;
}
}
}
}
v___jp_1475_:
{
lean_object* v___x_1480_; lean_object* v___x_1481_; 
v___x_1480_ = l_Lake_scriptAttr;
v___x_1481_ = l___private_Lake_Load_Lean_Eval_0__Lake_mkTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__7___redArg(v_env_1336_, v___x_1480_, v___f_1360_, v_a_1479_);
if (lean_ptr_tag(v___x_1481_) == 0)
{
lean_object* v_a_1482_; lean_object* v_a_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; size_t v_sz_1486_; lean_object* v___x_1487_; 
v_a_1482_ = lean_ctor_get(v___x_1481_, 0);
lean_inc(v_a_1482_);
v_a_1483_ = lean_ctor_get(v___x_1481_, 1);
lean_inc(v_a_1483_);
lean_dec_ref_known(v___x_1481_, 2);
v___x_1484_ = l_Lake_defaultScriptAttr;
v___x_1485_ = l_Lake_OrderedTagAttribute_getAllEntries(v___x_1484_, v_env_1336_);
v_sz_1486_ = lean_array_size(v___x_1485_);
lean_inc_ref(v___x_1358_);
v___x_1487_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__8(v_a_1482_, v___x_1358_, v_sz_1486_, v___x_1367_, v___x_1485_, v_a_1483_);
if (lean_ptr_tag(v___x_1487_) == 0)
{
lean_object* v_a_1488_; lean_object* v_a_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; size_t v_sz_1492_; lean_object* v___x_1493_; 
v_a_1488_ = lean_ctor_get(v___x_1487_, 0);
lean_inc(v_a_1488_);
v_a_1489_ = lean_ctor_get(v___x_1487_, 1);
lean_inc(v_a_1489_);
lean_dec_ref_known(v___x_1487_, 2);
v___x_1490_ = l_Lake_postUpdateAttr;
v___x_1491_ = l_Lake_OrderedTagAttribute_getAllEntries(v___x_1490_, v_env_1336_);
v_sz_1492_ = lean_array_size(v___x_1491_);
lean_inc(v_keyName_1355_);
v___x_1493_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__9(v_env_1336_, v_opts_1337_, v_keyName_1355_, v_sz_1492_, v___x_1367_, v___x_1491_, v_a_1489_);
if (lean_ptr_tag(v___x_1493_) == 0)
{
lean_object* v_a_1494_; lean_object* v_a_1495_; lean_object* v___x_1497_; uint8_t v_isShared_1498_; uint8_t v_isSharedCheck_1550_; 
v_a_1494_ = lean_ctor_get(v___x_1493_, 0);
v_a_1495_ = lean_ctor_get(v___x_1493_, 1);
v_isSharedCheck_1550_ = !lean_is_exclusive(v___x_1493_);
if (v_isSharedCheck_1550_ == 0)
{
v___x_1497_ = v___x_1493_;
v_isShared_1498_ = v_isSharedCheck_1550_;
goto v_resetjp_1496_;
}
else
{
lean_inc(v_a_1495_);
lean_inc(v_a_1494_);
lean_dec(v___x_1493_);
v___x_1497_ = lean_box(0);
v_isShared_1498_ = v_isSharedCheck_1550_;
goto v_resetjp_1496_;
}
v_resetjp_1496_:
{
lean_object* v___x_1499_; lean_object* v___x_1500_; size_t v_sz_1501_; lean_object* v___x_1502_; lean_object* v___y_1503_; uint8_t v___y_1504_; 
v___x_1499_ = l_Lake_packageDepAttr;
v___x_1500_ = l_Lake_OrderedTagAttribute_getAllEntries(v___x_1499_, v_env_1336_);
v_sz_1501_ = lean_array_size(v___x_1500_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__10(v_env_1336_, v_opts_1337_, v_sz_1501_, v___x_1367_, v___x_1500_);
v___x_1502_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1502_, 0, _res.v0);
}
{
struct lean_results_1 _res = l_IO_ofExcept___at___00Lake_LakefileConfig_loadFromEnv_spec__0___redArg(v___x_1502_);
v___y_1503_ = _res.v0;
v___y_1504_ = _res.v1;
}
if (v___y_1504_ == 0)
{
lean_object* v___x_1505_; lean_object* v___x_1506_; size_t v_sz_1507_; lean_object* v___x_1508_; 
lean_del_object(v___x_1497_);
v___x_1505_ = l_Lake_testDriverAttr;
v___x_1506_ = l_Lake_OrderedTagAttribute_getAllEntries(v___x_1505_, v_env_1336_);
v_sz_1507_ = lean_array_size(v___x_1506_);
lean_inc_ref(v___x_1358_);
lean_inc(v___y_1363_);
v___x_1508_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__11(v___y_1363_, v_a_1482_, v___x_1358_, v_sz_1507_, v___x_1367_, v___x_1506_, v_a_1495_);
if (lean_ptr_tag(v___x_1508_) == 0)
{
lean_object* v_a_1509_; lean_object* v_a_1510_; lean_object* v___x_1511_; lean_object* v___x_1512_; uint8_t v___x_1513_; 
v_a_1509_ = lean_ctor_get(v___x_1508_, 0);
lean_inc(v_a_1509_);
v_a_1510_ = lean_ctor_get(v___x_1508_, 1);
lean_inc(v_a_1510_);
lean_dec_ref_known(v___x_1508_, 2);
v___x_1511_ = lean_unsigned_to_nat(1u);
v___x_1512_ = lean_array_get_size(v_a_1509_);
v___x_1513_ = lean_nat_dec_lt(v___x_1511_, v___x_1512_);
if (v___x_1513_ == 0)
{
uint8_t v___x_1514_; 
v___x_1514_ = lean_nat_dec_lt(v___x_1401_, v___x_1512_);
if (v___x_1514_ == 0)
{
lean_object* v_testDriver_1515_; 
lean_dec(v_a_1509_);
v_testDriver_1515_ = lean_ctor_get(v_config_1356_, 13);
lean_inc_ref(v_testDriver_1515_);
v___y_1429_ = v_a_1488_;
v___y_1430_ = v_a_1482_;
v___y_1431_ = v___x_1511_;
v___y_1432_ = v_a_1478_;
v___y_1433_ = v___y_1503_;
v___y_1434_ = v___y_1476_;
v___y_1435_ = v___y_1477_;
v___y_1436_ = v_a_1494_;
v_a_1437_ = v_testDriver_1515_;
v_a_1438_ = v_a_1510_;
goto v___jp_1428_;
}
else
{
lean_object* v_testDriver_1516_; lean_object* v___x_1517_; uint8_t v___x_1518_; 
v_testDriver_1516_ = lean_ctor_get(v_config_1356_, 13);
v___x_1517_ = lean_string_utf8_byte_size(v_testDriver_1516_);
v___x_1518_ = lean_nat_dec_eq(v___x_1517_, v___x_1401_);
if (v___x_1518_ == 0)
{
lean_object* v___x_1519_; lean_object* v___x_1520_; uint8_t v___x_1521_; lean_object* v___x_1522_; lean_object* v___x_1523_; lean_object* v___x_1524_; 
lean_dec(v_a_1509_);
lean_dec(v___y_1503_);
lean_dec(v_a_1494_);
lean_dec(v_a_1488_);
lean_dec(v_a_1482_);
lean_dec(v_a_1478_);
lean_dec_ref(v___y_1477_);
lean_dec(v___y_1476_);
lean_del_object(v___x_1372_);
lean_dec(v_a_1369_);
lean_dec(v___y_1363_);
lean_dec(v___y_1352_);
lean_dec_ref(v_opts_1337_);
lean_dec_ref(v_env_1336_);
v___x_1519_ = ((lean_object*)(l_Lake_LakefileConfig_loadFromEnv___closed__3));
v___x_1520_ = lean_string_append(v___x_1358_, v___x_1519_);
v___x_1521_ = 3;
v___x_1522_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1522_, 0, v___x_1520_);
lean_ctor_set_uint8(v___x_1522_, sizeof(void*)*1, v___x_1521_);
v___x_1523_ = lean_array_get_size(v_a_1510_);
v___x_1524_ = lean_array_push(v_a_1510_, v___x_1522_);
v_a_1341_ = v___x_1523_;
v_a_1342_ = v___x_1524_;
goto v___jp_1340_;
}
else
{
lean_object* v___x_1525_; lean_object* v___x_1526_; 
v___x_1525_ = lean_array_fget(v_a_1509_, v___x_1401_);
lean_dec(v_a_1509_);
v___x_1526_ = l_Lean_Name_toString(v___x_1525_, v___x_1514_);
v___y_1429_ = v_a_1488_;
v___y_1430_ = v_a_1482_;
v___y_1431_ = v___x_1511_;
v___y_1432_ = v_a_1478_;
v___y_1433_ = v___y_1503_;
v___y_1434_ = v___y_1476_;
v___y_1435_ = v___y_1477_;
v___y_1436_ = v_a_1494_;
v_a_1437_ = v___x_1526_;
v_a_1438_ = v_a_1510_;
goto v___jp_1428_;
}
}
}
else
{
lean_object* v___x_1527_; lean_object* v___x_1528_; uint8_t v___x_1529_; lean_object* v___x_1530_; lean_object* v___x_1531_; lean_object* v___x_1532_; 
lean_dec(v_a_1509_);
lean_dec(v___y_1503_);
lean_dec(v_a_1494_);
lean_dec(v_a_1488_);
lean_dec(v_a_1482_);
lean_dec(v_a_1478_);
lean_dec_ref(v___y_1477_);
lean_dec(v___y_1476_);
lean_del_object(v___x_1372_);
lean_dec(v_a_1369_);
lean_dec(v___y_1363_);
lean_dec(v___y_1352_);
lean_dec_ref(v_opts_1337_);
lean_dec_ref(v_env_1336_);
v___x_1527_ = ((lean_object*)(l_Lake_LakefileConfig_loadFromEnv___closed__4));
v___x_1528_ = lean_string_append(v___x_1358_, v___x_1527_);
v___x_1529_ = 3;
v___x_1530_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1530_, 0, v___x_1528_);
lean_ctor_set_uint8(v___x_1530_, sizeof(void*)*1, v___x_1529_);
v___x_1531_ = lean_array_get_size(v_a_1510_);
v___x_1532_ = lean_array_push(v_a_1510_, v___x_1530_);
v_a_1341_ = v___x_1531_;
v_a_1342_ = v___x_1532_;
goto v___jp_1340_;
}
}
else
{
lean_object* v_a_1533_; lean_object* v_a_1534_; lean_object* v___x_1536_; uint8_t v_isShared_1537_; uint8_t v_isSharedCheck_1541_; 
lean_dec(v___y_1503_);
lean_dec(v_a_1494_);
lean_dec(v_a_1488_);
lean_dec(v_a_1482_);
lean_dec(v_a_1478_);
lean_dec_ref(v___y_1477_);
lean_dec(v___y_1476_);
lean_del_object(v___x_1372_);
lean_dec(v_a_1369_);
lean_dec(v___y_1363_);
lean_dec_ref(v___x_1358_);
lean_dec(v___y_1352_);
lean_dec_ref(v_opts_1337_);
lean_dec_ref(v_env_1336_);
v_a_1533_ = lean_ctor_get(v___x_1508_, 0);
v_a_1534_ = lean_ctor_get(v___x_1508_, 1);
v_isSharedCheck_1541_ = !lean_is_exclusive(v___x_1508_);
if (v_isSharedCheck_1541_ == 0)
{
v___x_1536_ = v___x_1508_;
v_isShared_1537_ = v_isSharedCheck_1541_;
goto v_resetjp_1535_;
}
else
{
lean_inc(v_a_1534_);
lean_inc(v_a_1533_);
lean_dec(v___x_1508_);
v___x_1536_ = lean_box(0);
v_isShared_1537_ = v_isSharedCheck_1541_;
goto v_resetjp_1535_;
}
v_resetjp_1535_:
{
lean_object* v___x_1539_; 
if (v_isShared_1537_ == 0)
{
v___x_1539_ = v___x_1536_;
goto v_reusejp_1538_;
}
else
{
lean_object* v_reuseFailAlloc_1540_; 
v_reuseFailAlloc_1540_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1540_, 0, v_a_1533_);
lean_ctor_set(v_reuseFailAlloc_1540_, 1, v_a_1534_);
v___x_1539_ = v_reuseFailAlloc_1540_;
goto v_reusejp_1538_;
}
v_reusejp_1538_:
{
return v___x_1539_;
}
}
}
}
else
{
lean_object* v___x_1542_; uint8_t v___x_1543_; lean_object* v___x_1544_; lean_object* v___x_1545_; lean_object* v___x_1546_; lean_object* v___x_1548_; 
lean_dec(v_a_1494_);
lean_dec(v_a_1488_);
lean_dec(v_a_1482_);
lean_dec(v_a_1478_);
lean_dec_ref(v___y_1477_);
lean_dec(v___y_1476_);
lean_del_object(v___x_1372_);
lean_dec(v_a_1369_);
lean_dec(v___y_1363_);
lean_dec_ref(v___x_1358_);
lean_dec(v___y_1352_);
lean_dec_ref(v_opts_1337_);
lean_dec_ref(v_env_1336_);
v___x_1542_ = lean_io_error_to_string(v___y_1503_);
v___x_1543_ = 3;
v___x_1544_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1544_, 0, v___x_1542_);
lean_ctor_set_uint8(v___x_1544_, sizeof(void*)*1, v___x_1543_);
v___x_1545_ = lean_array_get_size(v_a_1495_);
v___x_1546_ = lean_array_push(v_a_1495_, v___x_1544_);
if (v_isShared_1498_ == 0)
{
lean_ctor_set_tag(v___x_1497_, 1);
lean_ctor_set(v___x_1497_, 1, v___x_1546_);
lean_ctor_set(v___x_1497_, 0, v___x_1545_);
v___x_1548_ = v___x_1497_;
goto v_reusejp_1547_;
}
else
{
lean_object* v_reuseFailAlloc_1549_; 
v_reuseFailAlloc_1549_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1549_, 0, v___x_1545_);
lean_ctor_set(v_reuseFailAlloc_1549_, 1, v___x_1546_);
v___x_1548_ = v_reuseFailAlloc_1549_;
goto v_reusejp_1547_;
}
v_reusejp_1547_:
{
return v___x_1548_;
}
}
}
}
else
{
lean_object* v_a_1551_; lean_object* v_a_1552_; lean_object* v___x_1554_; uint8_t v_isShared_1555_; uint8_t v_isSharedCheck_1559_; 
lean_dec(v_a_1488_);
lean_dec(v_a_1482_);
lean_dec(v_a_1478_);
lean_dec_ref(v___y_1477_);
lean_dec(v___y_1476_);
lean_del_object(v___x_1372_);
lean_dec(v_a_1369_);
lean_dec(v___y_1363_);
lean_dec_ref(v___x_1358_);
lean_dec(v___y_1352_);
lean_dec_ref(v_opts_1337_);
lean_dec_ref(v_env_1336_);
v_a_1551_ = lean_ctor_get(v___x_1493_, 0);
v_a_1552_ = lean_ctor_get(v___x_1493_, 1);
v_isSharedCheck_1559_ = !lean_is_exclusive(v___x_1493_);
if (v_isSharedCheck_1559_ == 0)
{
v___x_1554_ = v___x_1493_;
v_isShared_1555_ = v_isSharedCheck_1559_;
goto v_resetjp_1553_;
}
else
{
lean_inc(v_a_1552_);
lean_inc(v_a_1551_);
lean_dec(v___x_1493_);
v___x_1554_ = lean_box(0);
v_isShared_1555_ = v_isSharedCheck_1559_;
goto v_resetjp_1553_;
}
v_resetjp_1553_:
{
lean_object* v___x_1557_; 
if (v_isShared_1555_ == 0)
{
v___x_1557_ = v___x_1554_;
goto v_reusejp_1556_;
}
else
{
lean_object* v_reuseFailAlloc_1558_; 
v_reuseFailAlloc_1558_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1558_, 0, v_a_1551_);
lean_ctor_set(v_reuseFailAlloc_1558_, 1, v_a_1552_);
v___x_1557_ = v_reuseFailAlloc_1558_;
goto v_reusejp_1556_;
}
v_reusejp_1556_:
{
return v___x_1557_;
}
}
}
}
else
{
lean_object* v_a_1560_; lean_object* v_a_1561_; lean_object* v___x_1563_; uint8_t v_isShared_1564_; uint8_t v_isSharedCheck_1568_; 
lean_dec(v_a_1482_);
lean_dec(v_a_1478_);
lean_dec_ref(v___y_1477_);
lean_dec(v___y_1476_);
lean_del_object(v___x_1372_);
lean_dec(v_a_1369_);
lean_dec(v___y_1363_);
lean_dec_ref(v___x_1358_);
lean_dec(v___y_1352_);
lean_dec_ref(v_opts_1337_);
lean_dec_ref(v_env_1336_);
v_a_1560_ = lean_ctor_get(v___x_1487_, 0);
v_a_1561_ = lean_ctor_get(v___x_1487_, 1);
v_isSharedCheck_1568_ = !lean_is_exclusive(v___x_1487_);
if (v_isSharedCheck_1568_ == 0)
{
v___x_1563_ = v___x_1487_;
v_isShared_1564_ = v_isSharedCheck_1568_;
goto v_resetjp_1562_;
}
else
{
lean_inc(v_a_1561_);
lean_inc(v_a_1560_);
lean_dec(v___x_1487_);
v___x_1563_ = lean_box(0);
v_isShared_1564_ = v_isSharedCheck_1568_;
goto v_resetjp_1562_;
}
v_resetjp_1562_:
{
lean_object* v___x_1566_; 
if (v_isShared_1564_ == 0)
{
v___x_1566_ = v___x_1563_;
goto v_reusejp_1565_;
}
else
{
lean_object* v_reuseFailAlloc_1567_; 
v_reuseFailAlloc_1567_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1567_, 0, v_a_1560_);
lean_ctor_set(v_reuseFailAlloc_1567_, 1, v_a_1561_);
v___x_1566_ = v_reuseFailAlloc_1567_;
goto v_reusejp_1565_;
}
v_reusejp_1565_:
{
return v___x_1566_;
}
}
}
}
else
{
lean_object* v_a_1569_; lean_object* v_a_1570_; lean_object* v___x_1572_; uint8_t v_isShared_1573_; uint8_t v_isSharedCheck_1577_; 
lean_dec(v_a_1478_);
lean_dec_ref(v___y_1477_);
lean_dec(v___y_1476_);
lean_del_object(v___x_1372_);
lean_dec(v_a_1369_);
lean_dec(v___y_1363_);
lean_dec_ref(v___x_1358_);
lean_dec(v___y_1352_);
lean_dec_ref(v_opts_1337_);
lean_dec_ref(v_env_1336_);
v_a_1569_ = lean_ctor_get(v___x_1481_, 0);
v_a_1570_ = lean_ctor_get(v___x_1481_, 1);
v_isSharedCheck_1577_ = !lean_is_exclusive(v___x_1481_);
if (v_isSharedCheck_1577_ == 0)
{
v___x_1572_ = v___x_1481_;
v_isShared_1573_ = v_isSharedCheck_1577_;
goto v_resetjp_1571_;
}
else
{
lean_inc(v_a_1570_);
lean_inc(v_a_1569_);
lean_dec(v___x_1481_);
v___x_1572_ = lean_box(0);
v_isShared_1573_ = v_isSharedCheck_1577_;
goto v_resetjp_1571_;
}
v_resetjp_1571_:
{
lean_object* v___x_1575_; 
if (v_isShared_1573_ == 0)
{
v___x_1575_ = v___x_1572_;
goto v_reusejp_1574_;
}
else
{
lean_object* v_reuseFailAlloc_1576_; 
v_reuseFailAlloc_1576_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1576_, 0, v_a_1569_);
lean_ctor_set(v_reuseFailAlloc_1576_, 1, v_a_1570_);
v___x_1575_ = v_reuseFailAlloc_1576_;
goto v_reusejp_1574_;
}
v_reusejp_1574_:
{
return v___x_1575_;
}
}
}
}
v___jp_1578_:
{
lean_object* v___x_1581_; lean_object* v___x_1582_; size_t v_sz_1583_; lean_object* v___x_1584_; 
v___x_1581_ = l_Lake_defaultTargetAttr;
v___x_1582_ = l_Lake_OrderedTagAttribute_getAllEntries(v___x_1581_, v_env_1336_);
v_sz_1583_ = lean_array_size(v___x_1582_);
lean_inc_ref(v___x_1358_);
lean_inc(v___y_1363_);
v___x_1584_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_LakefileConfig_loadFromEnv_spec__6(v___y_1363_, v___x_1358_, v_sz_1583_, v___x_1367_, v___x_1582_, v_a_1580_);
if (lean_ptr_tag(v___x_1584_) == 0)
{
lean_object* v_a_1585_; lean_object* v_a_1586_; lean_object* v___x_1587_; lean_object* v___x_1588_; lean_object* v___x_1589_; uint8_t v___x_1590_; 
v_a_1585_ = lean_ctor_get(v___x_1584_, 0);
lean_inc(v_a_1585_);
v_a_1586_ = lean_ctor_get(v___x_1584_, 1);
lean_inc(v_a_1586_);
lean_dec_ref_known(v___x_1584_, 2);
v___x_1587_ = l_Lake_cacheServiceAttr;
v___x_1588_ = l_Lake_OrderedTagAttribute_getAllEntries(v___x_1587_, v_env_1336_);
v___x_1589_ = lean_array_get_size(v___x_1588_);
v___x_1590_ = lean_nat_dec_lt(v___x_1401_, v___x_1589_);
if (v___x_1590_ == 0)
{
lean_dec_ref(v___x_1588_);
v___y_1476_ = v___y_1579_;
v___y_1477_ = v_a_1585_;
v_a_1478_ = v___x_1400_;
v_a_1479_ = v_a_1586_;
goto v___jp_1475_;
}
else
{
size_t v___x_1591_; lean_object* v___x_1592_; 
v___x_1591_ = lean_usize_of_nat(v___x_1589_);
lean_inc_ref(v___x_1358_);
v___x_1592_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__16(v_env_1336_, v_opts_1337_, v___x_1358_, v___x_1588_, v___x_1367_, v___x_1591_, v___x_1400_, v_a_1586_);
lean_dec_ref(v___x_1588_);
if (lean_ptr_tag(v___x_1592_) == 0)
{
lean_object* v_a_1593_; lean_object* v_a_1594_; 
v_a_1593_ = lean_ctor_get(v___x_1592_, 0);
lean_inc(v_a_1593_);
v_a_1594_ = lean_ctor_get(v___x_1592_, 1);
lean_inc(v_a_1594_);
lean_dec_ref_known(v___x_1592_, 2);
v___y_1476_ = v___y_1579_;
v___y_1477_ = v_a_1585_;
v_a_1478_ = v_a_1593_;
v_a_1479_ = v_a_1594_;
goto v___jp_1475_;
}
else
{
lean_object* v_a_1595_; lean_object* v_a_1596_; lean_object* v___x_1598_; uint8_t v_isShared_1599_; uint8_t v_isSharedCheck_1603_; 
lean_dec(v_a_1585_);
lean_dec(v___y_1579_);
lean_del_object(v___x_1372_);
lean_dec(v_a_1369_);
lean_dec(v___y_1363_);
lean_dec_ref(v___f_1360_);
lean_dec_ref(v___x_1358_);
lean_dec(v___y_1352_);
lean_dec_ref(v_opts_1337_);
lean_dec_ref(v_env_1336_);
v_a_1595_ = lean_ctor_get(v___x_1592_, 0);
v_a_1596_ = lean_ctor_get(v___x_1592_, 1);
v_isSharedCheck_1603_ = !lean_is_exclusive(v___x_1592_);
if (v_isSharedCheck_1603_ == 0)
{
v___x_1598_ = v___x_1592_;
v_isShared_1599_ = v_isSharedCheck_1603_;
goto v_resetjp_1597_;
}
else
{
lean_inc(v_a_1596_);
lean_inc(v_a_1595_);
lean_dec(v___x_1592_);
v___x_1598_ = lean_box(0);
v_isShared_1599_ = v_isSharedCheck_1603_;
goto v_resetjp_1597_;
}
v_resetjp_1597_:
{
lean_object* v___x_1601_; 
if (v_isShared_1599_ == 0)
{
v___x_1601_ = v___x_1598_;
goto v_reusejp_1600_;
}
else
{
lean_object* v_reuseFailAlloc_1602_; 
v_reuseFailAlloc_1602_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1602_, 0, v_a_1595_);
lean_ctor_set(v_reuseFailAlloc_1602_, 1, v_a_1596_);
v___x_1601_ = v_reuseFailAlloc_1602_;
goto v_reusejp_1600_;
}
v_reusejp_1600_:
{
return v___x_1601_;
}
}
}
}
}
else
{
lean_object* v_a_1604_; lean_object* v_a_1605_; lean_object* v___x_1607_; uint8_t v_isShared_1608_; uint8_t v_isSharedCheck_1612_; 
lean_dec(v___y_1579_);
lean_del_object(v___x_1372_);
lean_dec(v_a_1369_);
lean_dec(v___y_1363_);
lean_dec_ref(v___f_1360_);
lean_dec_ref(v___x_1358_);
lean_dec(v___y_1352_);
lean_dec_ref(v_opts_1337_);
lean_dec_ref(v_env_1336_);
v_a_1604_ = lean_ctor_get(v___x_1584_, 0);
v_a_1605_ = lean_ctor_get(v___x_1584_, 1);
v_isSharedCheck_1612_ = !lean_is_exclusive(v___x_1584_);
if (v_isSharedCheck_1612_ == 0)
{
v___x_1607_ = v___x_1584_;
v_isShared_1608_ = v_isSharedCheck_1612_;
goto v_resetjp_1606_;
}
else
{
lean_inc(v_a_1605_);
lean_inc(v_a_1604_);
lean_dec(v___x_1584_);
v___x_1607_ = lean_box(0);
v_isShared_1608_ = v_isSharedCheck_1612_;
goto v_resetjp_1606_;
}
v_resetjp_1606_:
{
lean_object* v___x_1610_; 
if (v_isShared_1608_ == 0)
{
v___x_1610_ = v___x_1607_;
goto v_reusejp_1609_;
}
else
{
lean_object* v_reuseFailAlloc_1611_; 
v_reuseFailAlloc_1611_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1611_, 0, v_a_1604_);
lean_ctor_set(v_reuseFailAlloc_1611_, 1, v_a_1605_);
v___x_1610_ = v_reuseFailAlloc_1611_;
goto v_reusejp_1609_;
}
v_reusejp_1609_:
{
return v___x_1610_;
}
}
}
}
v___jp_1614_:
{
uint8_t v___x_1617_; 
v___x_1617_ = lean_nat_dec_lt(v___x_1401_, v___x_1613_);
if (v___x_1617_ == 0)
{
v___y_1579_ = v_a_1615_;
v_a_1580_ = v_a_1616_;
goto v___jp_1578_;
}
else
{
size_t v___x_1618_; lean_object* v___x_1619_; 
v___x_1618_ = lean_usize_of_nat(v___x_1613_);
lean_inc_ref(v___x_1358_);
v___x_1619_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__17(v___x_1358_, v_a_1369_, v___x_1367_, v___x_1618_, v___x_1400_, v_a_1616_);
if (lean_ptr_tag(v___x_1619_) == 0)
{
lean_object* v_a_1620_; 
v_a_1620_ = lean_ctor_get(v___x_1619_, 1);
lean_inc(v_a_1620_);
lean_dec_ref_known(v___x_1619_, 2);
v___y_1579_ = v_a_1615_;
v_a_1580_ = v_a_1620_;
goto v___jp_1578_;
}
else
{
lean_object* v_a_1621_; lean_object* v_a_1622_; lean_object* v___x_1624_; uint8_t v_isShared_1625_; uint8_t v_isSharedCheck_1629_; 
lean_dec(v_a_1615_);
lean_del_object(v___x_1372_);
lean_dec(v_a_1369_);
lean_dec(v___y_1363_);
lean_dec_ref(v___f_1360_);
lean_dec_ref(v___x_1358_);
lean_dec(v___y_1352_);
lean_dec_ref(v_opts_1337_);
lean_dec_ref(v_env_1336_);
v_a_1621_ = lean_ctor_get(v___x_1619_, 0);
v_a_1622_ = lean_ctor_get(v___x_1619_, 1);
v_isSharedCheck_1629_ = !lean_is_exclusive(v___x_1619_);
if (v_isSharedCheck_1629_ == 0)
{
v___x_1624_ = v___x_1619_;
v_isShared_1625_ = v_isSharedCheck_1629_;
goto v_resetjp_1623_;
}
else
{
lean_inc(v_a_1622_);
lean_inc(v_a_1621_);
lean_dec(v___x_1619_);
v___x_1624_ = lean_box(0);
v_isShared_1625_ = v_isSharedCheck_1629_;
goto v_resetjp_1623_;
}
v_resetjp_1623_:
{
lean_object* v___x_1627_; 
if (v_isShared_1625_ == 0)
{
v___x_1627_ = v___x_1624_;
goto v_reusejp_1626_;
}
else
{
lean_object* v_reuseFailAlloc_1628_; 
v_reuseFailAlloc_1628_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1628_, 0, v_a_1621_);
lean_ctor_set(v_reuseFailAlloc_1628_, 1, v_a_1622_);
v___x_1627_ = v_reuseFailAlloc_1628_;
goto v_reusejp_1626_;
}
v_reusejp_1626_:
{
return v___x_1627_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_1645_; lean_object* v_a_1646_; lean_object* v___x_1648_; uint8_t v_isShared_1649_; uint8_t v_isSharedCheck_1653_; 
lean_dec(v___y_1363_);
lean_dec_ref(v___f_1360_);
lean_dec_ref(v___x_1358_);
lean_dec(v___y_1352_);
lean_dec_ref(v_opts_1337_);
lean_dec_ref(v_env_1336_);
v_a_1645_ = lean_ctor_get(v___x_1368_, 0);
v_a_1646_ = lean_ctor_get(v___x_1368_, 1);
v_isSharedCheck_1653_ = !lean_is_exclusive(v___x_1368_);
if (v_isSharedCheck_1653_ == 0)
{
v___x_1648_ = v___x_1368_;
v_isShared_1649_ = v_isSharedCheck_1653_;
goto v_resetjp_1647_;
}
else
{
lean_inc(v_a_1646_);
lean_inc(v_a_1645_);
lean_dec(v___x_1368_);
v___x_1648_ = lean_box(0);
v_isShared_1649_ = v_isSharedCheck_1653_;
goto v_resetjp_1647_;
}
v_resetjp_1647_:
{
lean_object* v___x_1651_; 
if (v_isShared_1649_ == 0)
{
v___x_1651_ = v___x_1648_;
goto v_reusejp_1650_;
}
else
{
lean_object* v_reuseFailAlloc_1652_; 
v_reuseFailAlloc_1652_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1652_, 0, v_a_1645_);
lean_ctor_set(v_reuseFailAlloc_1652_, 1, v_a_1646_);
v___x_1651_ = v_reuseFailAlloc_1652_;
goto v_reusejp_1650_;
}
v_reusejp_1650_:
{
return v___x_1651_;
}
}
}
}
else
{
lean_object* v___x_1654_; uint8_t v___x_1655_; lean_object* v___x_1656_; lean_object* v___x_1657_; lean_object* v___x_1658_; lean_object* v___x_1659_; 
lean_dec_ref(v___f_1360_);
lean_dec_ref(v___x_1358_);
lean_dec(v___y_1352_);
lean_dec_ref(v_opts_1337_);
lean_dec_ref(v_env_1336_);
v___x_1654_ = lean_io_error_to_string(v___y_1363_);
v___x_1655_ = 3;
v___x_1656_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1656_, 0, v___x_1654_);
lean_ctor_set_uint8(v___x_1656_, sizeof(void*)*1, v___x_1655_);
v___x_1657_ = lean_array_get_size(v_a_1338_);
v___x_1658_ = lean_array_push(v_a_1338_, v___x_1656_);
v___x_1659_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1659_, 0, v___x_1657_);
lean_ctor_set(v___x_1659_, 1, v___x_1658_);
return v___x_1659_;
}
}
else
{
lean_object* v___x_1660_; uint8_t v___x_1661_; lean_object* v___x_1662_; lean_object* v___x_1663_; lean_object* v___x_1664_; lean_object* v___x_1665_; 
lean_dec_ref(v___f_1349_);
lean_dec_ref(v_opts_1337_);
lean_dec_ref(v_env_1336_);
v___x_1660_ = lean_io_error_to_string(v___y_1352_);
v___x_1661_ = 3;
v___x_1662_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1662_, 0, v___x_1660_);
lean_ctor_set_uint8(v___x_1662_, sizeof(void*)*1, v___x_1661_);
v___x_1663_ = lean_array_get_size(v_a_1338_);
v___x_1664_ = lean_array_push(v_a_1338_, v___x_1662_);
v___x_1665_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1665_, 0, v___x_1663_);
lean_ctor_set(v___x_1665_, 1, v___x_1664_);
return v___x_1665_;
}
v___jp_1340_:
{
lean_object* v___x_1343_; 
v___x_1343_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1343_, 0, v_a_1341_);
lean_ctor_set(v___x_1343_, 1, v_a_1342_);
return v___x_1343_;
}
v___jp_1344_:
{
lean_object* v___x_1347_; 
v___x_1347_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1347_, 0, v_a_1345_);
lean_ctor_set(v___x_1347_, 1, v_a_1346_);
return v___x_1347_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_LakefileConfig_loadFromEnv___boxed(lean_object* v_env_1666_, lean_object* v_opts_1667_, lean_object* v_a_1668_, lean_object* v_a_1669_){
_start:
{
lean_object* v_res_1670_; 
v_res_1670_ = l_Lake_LakefileConfig_loadFromEnv(v_env_1666_, v_opts_1667_, v_a_1668_);
return v_res_1670_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x3f___at___00Lake_LakefileConfig_loadFromEnv_spec__1(lean_object* v_00_u03b2_1671_, lean_object* v_inst_1672_, lean_object* v_t_1673_, lean_object* v_k_1674_){
_start:
{
lean_object* v___x_1675_; 
v___x_1675_ = l_Std_DTreeMap_Internal_Impl_get_x3f___at___00Lake_LakefileConfig_loadFromEnv_spec__1___redArg(v_t_1673_, v_k_1674_);
return v___x_1675_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x3f___at___00Lake_LakefileConfig_loadFromEnv_spec__1___boxed(lean_object* v_00_u03b2_1676_, lean_object* v_inst_1677_, lean_object* v_t_1678_, lean_object* v_k_1679_){
_start:
{
lean_object* v_res_1680_; 
v_res_1680_ = l_Std_DTreeMap_Internal_Impl_get_x3f___at___00Lake_LakefileConfig_loadFromEnv_spec__1(v_00_u03b2_1676_, v_inst_1677_, v_t_1678_, v_k_1679_);
lean_dec(v_k_1679_);
lean_dec(v_t_1678_);
return v_res_1680_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_LakefileConfig_loadFromEnv_spec__2(lean_object* v_00_u03b2_1681_, lean_object* v_k_1682_, lean_object* v_v_1683_, lean_object* v_t_1684_, lean_object* v_hl_1685_){
_start:
{
lean_object* v___x_1686_; 
v___x_1686_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_LakefileConfig_loadFromEnv_spec__2___redArg(v_k_1682_, v_v_1683_, v_t_1684_);
return v___x_1686_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Lean_Eval_0__Lake_mkOrdTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__3(lean_object* v_00_u03b2_1687_, lean_object* v_env_1688_, lean_object* v_attr_1689_, lean_object* v_f_1690_){
_start:
{
return l___private_Lake_Load_Lean_Eval_0__Lake_mkOrdTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__3___redArg(v_env_1688_, v_attr_1689_, v_f_1690_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkOrdTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__3___boxed(lean_object* v_00_u03b2_1693_, lean_object* v_env_1694_, lean_object* v_attr_1695_, lean_object* v_f_1696_){
_start:
{
lean_object* v_res_1697_; 
{
struct lean_results_1 _res = l___private_Lake_Load_Lean_Eval_0__Lake_mkOrdTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__3(v_00_u03b2_1693_, v_env_1694_, v_attr_1695_, v_f_1696_);
v_res_1697_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1697_, 0, _res.v0);
}
lean_dec_ref(v_attr_1695_);
lean_dec_ref(v_env_1694_);
return v_res_1697_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lake_LakefileConfig_loadFromEnv_spec__5(lean_object* v_00_u03b4_1698_, lean_object* v_t_1699_, lean_object* v_k_1700_){
_start:
{
lean_object* v___x_1701_; 
v___x_1701_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lake_LakefileConfig_loadFromEnv_spec__5___redArg(v_t_1699_, v_k_1700_);
return v___x_1701_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lake_LakefileConfig_loadFromEnv_spec__5___boxed(lean_object* v_00_u03b4_1702_, lean_object* v_t_1703_, lean_object* v_k_1704_){
_start:
{
lean_object* v_res_1705_; 
v_res_1705_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lake_LakefileConfig_loadFromEnv_spec__5(v_00_u03b4_1702_, v_t_1703_, v_k_1704_);
lean_dec(v_k_1704_);
lean_dec(v_t_1703_);
return v_res_1705_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__7(lean_object* v_00_u03b2_1706_, lean_object* v_env_1707_, lean_object* v_attr_1708_, lean_object* v_f_1709_, lean_object* v___y_1710_){
_start:
{
lean_object* v___x_1712_; 
v___x_1712_ = l___private_Lake_Load_Lean_Eval_0__Lake_mkTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__7___redArg(v_env_1707_, v_attr_1708_, v_f_1709_, v___y_1710_);
return v___x_1712_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Eval_0__Lake_mkTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__7___boxed(lean_object* v_00_u03b2_1713_, lean_object* v_env_1714_, lean_object* v_attr_1715_, lean_object* v_f_1716_, lean_object* v___y_1717_, lean_object* v___y_1718_){
_start:
{
lean_object* v_res_1719_; 
v_res_1719_ = l___private_Lake_Load_Lean_Eval_0__Lake_mkTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__7(v_00_u03b2_1713_, v_env_1714_, v_attr_1715_, v_f_1716_, v___y_1717_);
lean_dec_ref(v_attr_1715_);
lean_dec_ref(v_env_1714_);
return v_res_1719_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__18(lean_object* v___x_1720_, lean_object* v___x_1721_, lean_object* v_as_1722_, size_t v_i_1723_, size_t v_stop_1724_, lean_object* v_b_1725_, lean_object* v___y_1726_){
_start:
{
lean_object* v___x_1728_; 
v___x_1728_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__18___redArg(v___x_1720_, v_as_1722_, v_i_1723_, v_stop_1724_, v_b_1725_, v___y_1726_);
return v___x_1728_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__18___boxed(lean_object* v___x_1729_, lean_object* v___x_1730_, lean_object* v_as_1731_, lean_object* v_i_1732_, lean_object* v_stop_1733_, lean_object* v_b_1734_, lean_object* v___y_1735_, lean_object* v___y_1736_){
_start:
{
size_t v_i_boxed_1737_; size_t v_stop_boxed_1738_; lean_object* v_res_1739_; 
v_i_boxed_1737_ = lean_unbox_usize(v_i_1732_);
lean_dec(v_i_1732_);
v_stop_boxed_1738_ = lean_unbox_usize(v_stop_1733_);
lean_dec(v_stop_1733_);
v_res_1739_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LakefileConfig_loadFromEnv_spec__18(v___x_1729_, v___x_1730_, v_as_1731_, v_i_boxed_1737_, v_stop_boxed_1738_, v_b_1734_, v___y_1735_);
lean_dec_ref(v_as_1731_);
lean_dec(v___x_1730_);
return v_res_1739_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Eval_0__Lake_mkOrdTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__3_spec__3(lean_object* v_00_u03b2_1740_, lean_object* v_f_1741_, lean_object* v_as_1742_, size_t v_i_1743_, size_t v_stop_1744_, lean_object* v_b_1745_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Eval_0__Lake_mkOrdTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__3_spec__3___redArg(v_f_1741_, v_as_1742_, v_i_1743_, v_stop_1744_, v_b_1745_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Eval_0__Lake_mkOrdTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__3_spec__3___boxed(lean_object* v_00_u03b2_1748_, lean_object* v_f_1749_, lean_object* v_as_1750_, lean_object* v_i_1751_, lean_object* v_stop_1752_, lean_object* v_b_1753_){
_start:
{
size_t v_i_boxed_1754_; size_t v_stop_boxed_1755_; lean_object* v_res_1756_; 
v_i_boxed_1754_ = lean_unbox_usize(v_i_1751_);
lean_dec(v_i_1751_);
v_stop_boxed_1755_ = lean_unbox_usize(v_stop_1752_);
lean_dec(v_stop_1752_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Eval_0__Lake_mkOrdTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__3_spec__3(v_00_u03b2_1748_, v_f_1749_, v_as_1750_, v_i_boxed_1754_, v_stop_boxed_1755_, v_b_1753_);
v_res_1756_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1756_, 0, _res.v0);
}
lean_dec_ref(v_as_1750_);
return v_res_1756_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Eval_0__Lake_mkTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__7_spec__8(lean_object* v_00_u03b2_1757_, lean_object* v_f_1758_, lean_object* v_as_1759_, size_t v_i_1760_, size_t v_stop_1761_, lean_object* v_b_1762_, lean_object* v___y_1763_){
_start:
{
lean_object* v___x_1765_; 
v___x_1765_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Eval_0__Lake_mkTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__7_spec__8___redArg(v_f_1758_, v_as_1759_, v_i_1760_, v_stop_1761_, v_b_1762_, v___y_1763_);
return v___x_1765_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Eval_0__Lake_mkTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__7_spec__8___boxed(lean_object* v_00_u03b2_1766_, lean_object* v_f_1767_, lean_object* v_as_1768_, lean_object* v_i_1769_, lean_object* v_stop_1770_, lean_object* v_b_1771_, lean_object* v___y_1772_, lean_object* v___y_1773_){
_start:
{
size_t v_i_boxed_1774_; size_t v_stop_boxed_1775_; lean_object* v_res_1776_; 
v_i_boxed_1774_ = lean_unbox_usize(v_i_1769_);
lean_dec(v_i_1769_);
v_stop_boxed_1775_ = lean_unbox_usize(v_stop_1770_);
lean_dec(v_stop_1770_);
v_res_1776_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Eval_0__Lake_mkTagMap___at___00Lake_LakefileConfig_loadFromEnv_spec__7_spec__8(v_00_u03b2_1766_, v_f_1767_, v_as_1768_, v_i_boxed_1774_, v_stop_boxed_1775_, v_b_1771_, v___y_1772_);
lean_dec_ref(v_as_1768_);
return v_res_1776_;
}
}
lean_object* runtime_initialize_Lake_Config_Workspace(uint8_t builtin);
lean_object* runtime_initialize_Lake_Config_LakefileConfig(uint8_t builtin);
lean_object* runtime_initialize_Lean_DocString(uint8_t builtin);
lean_object* runtime_initialize_Lake_DSL_AttributesCore(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Load_Lean_Eval(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Lake_Config_Workspace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Config_LakefileConfig(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_DocString(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_DSL_AttributesCore(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Load_Lean_Eval(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lake_Config_Workspace(uint8_t builtin);
lean_object* initialize_Lake_Config_LakefileConfig(uint8_t builtin);
lean_object* initialize_Lean_DocString(uint8_t builtin);
lean_object* initialize_Lake_DSL_AttributesCore(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Load_Lean_Eval(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lake_Config_Workspace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Config_LakefileConfig(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_DocString(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_DSL_AttributesCore(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Load_Lean_Eval(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Load_Lean_Eval(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Load_Lean_Eval(builtin);
}
#ifdef __cplusplus
}
#endif
