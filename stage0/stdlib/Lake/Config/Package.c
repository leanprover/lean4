// Lean compiler output
// Module: Lake.Config.Package
// Imports: public import Lake.Config.Cache public import Lake.Config.Script public import Lake.Config.ConfigDecl public import Lake.Config.Dependency public import Lake.Config.PackageConfig public import Lake.Config.LakeConfig public import Lake.Util.FilePath public import Lake.Util.OrdHashSet public import Lake.Util.Name meta import all Lake.Util.OpaqueType import Lake.Util.OpaqueType import Lake.Util.IO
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
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
extern lean_object* l_Lake_LeanExe_keyword;
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lake_LeanLibConfig_isBuildableModule___redArg(lean_object*, lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
extern lean_object* l_Lake_CacheToolchain_none;
lean_object* l_Lean_LeanOptions_ofArray(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_System_FilePath_normalize(lean_object*);
lean_object* l_Lake_joinRelative(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Bool_decEq___boxed(lean_object*, lean_object*);
lean_object* l_instBEqOfDecidableEq___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
uint8_t l_instBEqOption_beq___redArg(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lake_CachePlatform_none;
lean_object* l_Lake_instInhabitedPackageConfig_default___redArg();
lean_object* l_Lake_OrdHashSet_empty___redArg();
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
extern lean_object* l_System_Platform_target;
lean_object* l_Lean_LeanOptions_appendArray(lean_object*, lean_object*);
uint8_t l_Lake_LeanLibConfig_isLocalModule___redArg(lean_object*, lean_object*);
extern lean_object* l_Lake_defaultLakeDir;
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lake_removeDirAllIfExists(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Config_Package_0__Lake_OpaquePostUpdateHook_nonemptyType___redArg();
LEAN_EXPORT lean_object* l___private_Lake_Config_Package_0__Lake_OpaquePostUpdateHook_nonemptyType___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Config_Package_0__Lake_OpaquePostUpdateHook_nonemptyType(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Config_Package_0__Lake_OpaquePostUpdateHook_nonemptyType___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_instInhabitedPackage_default_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_instInhabitedPackage_default_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_instInhabitedPackage_default_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lake_instInhabitedPackage_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(198, 19, 111, 34, 42, 151, 87, 37)}};
static const lean_object* l_Lake_instInhabitedPackage_default___closed__0 = (const lean_object*)&l_Lake_instInhabitedPackage_default___closed__0_value;
static const lean_string_object l_Lake_instInhabitedPackage_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lake_instInhabitedPackage_default___closed__1 = (const lean_object*)&l_Lake_instInhabitedPackage_default___closed__1_value;
static lean_once_cell_t l_Lake_instInhabitedPackage_default___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instInhabitedPackage_default___closed__2;
static const lean_array_object l_Lake_instInhabitedPackage_default___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_instInhabitedPackage_default___closed__3 = (const lean_object*)&l_Lake_instInhabitedPackage_default___closed__3_value;
static lean_once_cell_t l_Lake_instInhabitedPackage_default___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instInhabitedPackage_default___closed__4;
static const lean_string_object l_Lake_instInhabitedPackage_default___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "-"};
static const lean_object* l_Lake_instInhabitedPackage_default___closed__5 = (const lean_object*)&l_Lake_instInhabitedPackage_default___closed__5_value;
static lean_once_cell_t l_Lake_instInhabitedPackage_default___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instInhabitedPackage_default___closed__6;
static lean_once_cell_t l_Lake_instInhabitedPackage_default___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instInhabitedPackage_default___closed__7;
static const lean_string_object l_Lake_instInhabitedPackage_default___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = ".tar.gz"};
static const lean_object* l_Lake_instInhabitedPackage_default___closed__8 = (const lean_object*)&l_Lake_instInhabitedPackage_default___closed__8_value;
static lean_once_cell_t l_Lake_instInhabitedPackage_default___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instInhabitedPackage_default___closed__9;
static lean_once_cell_t l_Lake_instInhabitedPackage_default___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instInhabitedPackage_default___closed__10;
static lean_once_cell_t l_Lake_instInhabitedPackage_default___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l_Lake_instInhabitedPackage_default___closed__11;
static lean_once_cell_t l_Lake_instInhabitedPackage_default___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static size_t l_Lake_instInhabitedPackage_default___closed__12;
static lean_once_cell_t l_Lake_instInhabitedPackage_default___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instInhabitedPackage_default___closed__13;
LEAN_EXPORT lean_object* l_Lake_instInhabitedPackage_default;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_instInhabitedPackage_default_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instInhabitedPackage;
LEAN_EXPORT uint64_t l_Lake_Package_instHashable___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_instHashable___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lake_Package_instHashable___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_Package_instHashable___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Package_instHashable___closed__0 = (const lean_object*)&l_Lake_Package_instHashable___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_Package_instHashable = (const lean_object*)&l_Lake_Package_instHashable___closed__0_value;
LEAN_EXPORT uint8_t l_Lake_Package_instBEq___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_instBEq___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_Package_instBEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_Package_instBEq___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Package_instBEq___closed__0 = (const lean_object*)&l_Lake_Package_instBEq___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_Package_instBEq = (const lean_object*)&l_Lake_Package_instBEq___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Package_prettyName(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_instQueryJson___lam__0(lean_object*);
static const lean_closure_object l_Lake_Package_instQueryJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_Package_instQueryJson___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Package_instQueryJson___closed__0 = (const lean_object*)&l_Lake_Package_instQueryJson___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_Package_instQueryJson = (const lean_object*)&l_Lake_Package_instQueryJson___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Package_instQueryText___lam__0(lean_object*);
static const lean_closure_object l_Lake_Package_instQueryText___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_Package_instQueryText___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Package_instQueryText___closed__0 = (const lean_object*)&l_Lake_Package_instQueryText___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_Package_instQueryText = (const lean_object*)&l_Lake_Package_instQueryText___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Package_name(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_name___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_reservoirName(lean_object*);
static lean_once_cell_t l_Lake_PackageSet_empty___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_PackageSet_empty___closed__0;
static lean_once_cell_t l_Lake_PackageSet_empty___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_PackageSet_empty___closed__1;
LEAN_EXPORT lean_object* l_Lake_PackageSet_empty;
static lean_once_cell_t l_Lake_OrdPackageSet_empty___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_OrdPackageSet_empty___closed__0;
LEAN_EXPORT lean_object* l_Lake_OrdPackageSet_empty;
LEAN_EXPORT lean_object* l_Lake_NPackage_instCoeOutPackage___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lake_NPackage_instCoeOutPackage___redArg___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lake_NPackage_instCoeOutPackage___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_NPackage_instCoeOutPackage___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_NPackage_instCoeOutPackage___redArg___closed__0 = (const lean_object*)&l_Lake_NPackage_instCoeOutPackage___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_NPackage_instCoeOutPackage___redArg();
LEAN_EXPORT lean_object* l_Lake_NPackage_instCoeOutPackage___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_NPackage_instCoeOutPackage(lean_object*);
LEAN_EXPORT lean_object* l_Lake_NPackage_instCoeOutPackage___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_NPackage_instCoeDepPackageKeyName(lean_object*);
LEAN_EXPORT lean_object* l_Lake_NPackage_instCoeDepPackageKeyName___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_instInhabitedPostUpdateHook_default___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instInhabitedPostUpdateHook_default___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_instInhabitedPostUpdateHook_default___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instInhabitedPostUpdateHook_default___redArg___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instInhabitedPostUpdateHook_default___redArg___closed__0 = (const lean_object*)&l_Lake_instInhabitedPostUpdateHook_default___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_instInhabitedPostUpdateHook_default___redArg();
LEAN_EXPORT lean_object* l_Lake_instInhabitedPostUpdateHook_default___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_instInhabitedPostUpdateHook_default(lean_object*);
LEAN_EXPORT lean_object* l_Lake_instInhabitedPostUpdateHook_default___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_instInhabitedPostUpdateHook___redArg();
LEAN_EXPORT lean_object* l_Lake_instInhabitedPostUpdateHook___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_instInhabitedPostUpdateHook(lean_object*);
LEAN_EXPORT lean_object* l_Lake_instInhabitedPostUpdateHook___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Config_Package_0__Lake_OpaquePostUpdateHook_unsafeMk___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Config_Package_0__Lake_OpaquePostUpdateHook_unsafeMk___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Config_Package_0__Lake_OpaquePostUpdateHook_unsafeMk(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Config_Package_0__Lake_OpaquePostUpdateHook_unsafeMk___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_OpaquePostUpdateHook_instCoeMk(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Config_Package_0__Lake_OpaquePostUpdateHook_unsafeGet___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Config_Package_0__Lake_OpaquePostUpdateHook_unsafeGet___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Config_Package_0__Lake_OpaquePostUpdateHook_unsafeGet(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Config_Package_0__Lake_OpaquePostUpdateHook_unsafeGet___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_OpaquePostUpdateHook_instCoeGet(lean_object*);
LEAN_EXPORT lean_object* l_Lake_OpaquePostUpdateHook_instInhabitedOfPostUpdateHook___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_OpaquePostUpdateHook_instInhabitedOfPostUpdateHook___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_OpaquePostUpdateHook_instInhabitedOfPostUpdateHook(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_OpaquePostUpdateHook_instInhabitedOfPostUpdateHook___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lake_instImpl___closed__0_00___x40_Lake_Config_Package_1275829001____hygCtx___hyg_12__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lake"};
static const lean_object* l_Lake_instImpl___closed__0_00___x40_Lake_Config_Package_1275829001____hygCtx___hyg_12_ = (const lean_object*)&l_Lake_instImpl___closed__0_00___x40_Lake_Config_Package_1275829001____hygCtx___hyg_12__value;
static const lean_string_object l_Lake_instImpl___closed__1_00___x40_Lake_Config_Package_1275829001____hygCtx___hyg_12__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "PostUpdateHookDecl"};
static const lean_object* l_Lake_instImpl___closed__1_00___x40_Lake_Config_Package_1275829001____hygCtx___hyg_12_ = (const lean_object*)&l_Lake_instImpl___closed__1_00___x40_Lake_Config_Package_1275829001____hygCtx___hyg_12__value;
static const lean_ctor_object l_Lake_instImpl___closed__2_00___x40_Lake_Config_Package_1275829001____hygCtx___hyg_12__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_instImpl___closed__0_00___x40_Lake_Config_Package_1275829001____hygCtx___hyg_12__value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_instImpl___closed__2_00___x40_Lake_Config_Package_1275829001____hygCtx___hyg_12__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_instImpl___closed__2_00___x40_Lake_Config_Package_1275829001____hygCtx___hyg_12__value_aux_0),((lean_object*)&l_Lake_instImpl___closed__1_00___x40_Lake_Config_Package_1275829001____hygCtx___hyg_12__value),LEAN_SCALAR_PTR_LITERAL(197, 83, 199, 129, 62, 183, 64, 19)}};
static const lean_object* l_Lake_instImpl___closed__2_00___x40_Lake_Config_Package_1275829001____hygCtx___hyg_12_ = (const lean_object*)&l_Lake_instImpl___closed__2_00___x40_Lake_Config_Package_1275829001____hygCtx___hyg_12__value;
LEAN_EXPORT const lean_object* l_Lake_instImpl_00___x40_Lake_Config_Package_1275829001____hygCtx___hyg_12_ = (const lean_object*)&l_Lake_instImpl___closed__2_00___x40_Lake_Config_Package_1275829001____hygCtx___hyg_12__value;
LEAN_EXPORT const lean_object* l_Lake_instTypeNamePostUpdateHookDecl = (const lean_object*)&l_Lake_instImpl___closed__2_00___x40_Lake_Config_Package_1275829001____hygCtx___hyg_12__value;
LEAN_EXPORT uint8_t l_Lake_Package_isRoot(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_isRoot___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lake_Package_bootstrap(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_bootstrap___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_id_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_version(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_version___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_versionTags(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_versionTags___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_description(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_description___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_keywords(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_keywords___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_homepage(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_homepage___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lake_Package_reservoir(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_reservoir___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_license(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_license___boxed(lean_object*);
static const lean_closure_object l_Lake_Package_relLicenseFiles___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_System_FilePath_normalize, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Package_relLicenseFiles___closed__0 = (const lean_object*)&l_Lake_Package_relLicenseFiles___closed__0_value;
static const lean_closure_object l_Lake_Package_relLicenseFiles___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Package_relLicenseFiles___closed__1 = (const lean_object*)&l_Lake_Package_relLicenseFiles___closed__1_value;
static const lean_closure_object l_Lake_Package_relLicenseFiles___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Package_relLicenseFiles___closed__2 = (const lean_object*)&l_Lake_Package_relLicenseFiles___closed__2_value;
static const lean_closure_object l_Lake_Package_relLicenseFiles___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Package_relLicenseFiles___closed__3 = (const lean_object*)&l_Lake_Package_relLicenseFiles___closed__3_value;
static const lean_closure_object l_Lake_Package_relLicenseFiles___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Package_relLicenseFiles___closed__4 = (const lean_object*)&l_Lake_Package_relLicenseFiles___closed__4_value;
static const lean_closure_object l_Lake_Package_relLicenseFiles___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Package_relLicenseFiles___closed__5 = (const lean_object*)&l_Lake_Package_relLicenseFiles___closed__5_value;
static const lean_closure_object l_Lake_Package_relLicenseFiles___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Package_relLicenseFiles___closed__6 = (const lean_object*)&l_Lake_Package_relLicenseFiles___closed__6_value;
static const lean_closure_object l_Lake_Package_relLicenseFiles___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Package_relLicenseFiles___closed__7 = (const lean_object*)&l_Lake_Package_relLicenseFiles___closed__7_value;
static const lean_ctor_object l_Lake_Package_relLicenseFiles___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_Package_relLicenseFiles___closed__1_value),((lean_object*)&l_Lake_Package_relLicenseFiles___closed__2_value)}};
static const lean_object* l_Lake_Package_relLicenseFiles___closed__8 = (const lean_object*)&l_Lake_Package_relLicenseFiles___closed__8_value;
static const lean_ctor_object l_Lake_Package_relLicenseFiles___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_Package_relLicenseFiles___closed__8_value),((lean_object*)&l_Lake_Package_relLicenseFiles___closed__3_value),((lean_object*)&l_Lake_Package_relLicenseFiles___closed__4_value),((lean_object*)&l_Lake_Package_relLicenseFiles___closed__5_value),((lean_object*)&l_Lake_Package_relLicenseFiles___closed__6_value)}};
static const lean_object* l_Lake_Package_relLicenseFiles___closed__9 = (const lean_object*)&l_Lake_Package_relLicenseFiles___closed__9_value;
static const lean_ctor_object l_Lake_Package_relLicenseFiles___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_Package_relLicenseFiles___closed__9_value),((lean_object*)&l_Lake_Package_relLicenseFiles___closed__7_value)}};
static const lean_object* l_Lake_Package_relLicenseFiles___closed__10 = (const lean_object*)&l_Lake_Package_relLicenseFiles___closed__10_value;
LEAN_EXPORT lean_object* l_Lake_Package_relLicenseFiles(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_licenseFiles___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_licenseFiles(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_relReadmeFile(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_readmeFile(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_relLakeDir___redArg();
LEAN_EXPORT lean_object* l_Lake_Package_relLakeDir___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_relLakeDir(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_relLakeDir___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_lakeDir(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_relPkgsDir(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_pkgsDir(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_manifestFile(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_buildDir(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_testDriverArgs(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_testDriverArgs___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_lintDriverArgs(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_lintDriverArgs___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_extraDepTargets(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_extraDepTargets___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_platformIndependent(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_platformIndependent___boxed(lean_object*);
static const lean_closure_object l_Lake_Package_isPlatformIndependent___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Bool_decEq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Package_isPlatformIndependent___closed__0 = (const lean_object*)&l_Lake_Package_isPlatformIndependent___closed__0_value;
static const lean_closure_object l_Lake_Package_isPlatformIndependent___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instBEqOfDecidableEq___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lake_Package_isPlatformIndependent___closed__0_value)} };
static const lean_object* l_Lake_Package_isPlatformIndependent___closed__1 = (const lean_object*)&l_Lake_Package_isPlatformIndependent___closed__1_value;
static const lean_ctor_object l_Lake_Package_isPlatformIndependent___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lake_Package_isPlatformIndependent___closed__2 = (const lean_object*)&l_Lake_Package_isPlatformIndependent___closed__2_value;
LEAN_EXPORT uint8_t l_Lake_Package_isPlatformIndependent(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_isPlatformIndependent___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lake_Package_fixedToolchain(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_fixedToolchain___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_releaseRepo_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_releaseRepo_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_remoteUrl_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_remoteUrl_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_buildArchiveFile(lean_object*);
static const lean_string_object l_Lake_Package_barrelFile___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "build.barrel"};
static const lean_object* l_Lake_Package_barrelFile___closed__0 = (const lean_object*)&l_Lake_Package_barrelFile___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Package_barrelFile(lean_object*);
LEAN_EXPORT uint8_t l_Lake_Package_preferReleaseBuild(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_preferReleaseBuild___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_downloadCacheService_x3f(lean_object*);
LEAN_EXPORT uint8_t l_Lake_Package_precompileModules(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_precompileModules___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lake_Package_precompileImports(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_precompileImports___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_moreGlobalServerArgs(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_moreGlobalServerArgs___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_moreServerOptions(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_moreServerOptions___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lake_Package_buildType(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_buildType___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lake_Package_backend(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_backend___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lake_Package_allowImportAll(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_allowImportAll___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lake_Package_requiresModuleSystem(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_requiresModuleSystem___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lake_Package_allowNonModules(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_allowNonModules___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_dynlibs(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_dynlibs___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_plugins(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_plugins___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_leanOptions(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_leanOptions___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_moreLeanArgs(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_moreLeanArgs___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_weakLeanArgs(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_weakLeanArgs___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_moreLeancArgs(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_moreLeancArgs___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_weakLeancArgs(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_weakLeancArgs___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_moreLinkObjs(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_moreLinkObjs___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_moreLinkLibs(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_moreLinkLibs___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_moreLinkArgs(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_moreLinkArgs___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_weakLinkArgs(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_weakLinkArgs___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_srcDir(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_rootDir(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_leanLibDir(lean_object*);
static const lean_string_object l_Lake_Package_bootstrapIncludeDir___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "include"};
static const lean_object* l_Lake_Package_bootstrapIncludeDir___closed__0 = (const lean_object*)&l_Lake_Package_bootstrapIncludeDir___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Package_bootstrapIncludeDir(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_staticLibDir(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_sharedLibDir(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_binDir(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_irDir(lean_object*);
LEAN_EXPORT uint8_t l_Lake_Package_libPrefixOnWindows(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_libPrefixOnWindows___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_enableArtifactCache_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_enableArtifactCache_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_restoreAllArtifacts_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_restoreAllArtifacts_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_cacheScope(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Internal_cacheToolchain(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Internal_cacheToolchain___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Internal_cachePlatform(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Internal_cachePlatform___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Config_Package_0__Lake_Package_reservoirScope___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "/"};
static const lean_object* l___private_Lake_Config_Package_0__Lake_Package_reservoirScope___closed__0 = (const lean_object*)&l___private_Lake_Config_Package_0__Lake_Package_reservoirScope___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_Config_Package_0__Lake_Package_reservoirScope(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_reservoirScope_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x3f___at___00Lake_Package_findTargetDecl_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x3f___at___00Lake_Package_findTargetDecl_x3f_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_findTargetDecl_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_findTargetDecl_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x3f___at___00Lake_Package_findTargetDecl_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x3f___at___00Lake_Package_findTargetDecl_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_Package_isLocalModule_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "lean_lib"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_Package_isLocalModule_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_Package_isLocalModule_spec__0___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_Package_isLocalModule_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_Package_isLocalModule_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(99, 123, 8, 14, 20, 41, 164, 170)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_Package_isLocalModule_spec__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_Package_isLocalModule_spec__0___closed__1_value;
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_Package_isLocalModule_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_Package_isLocalModule_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_Package_isLocalModule(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_isLocalModule___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_Package_isBuildableModule_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_Package_isBuildableModule_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_Package_isBuildableModule(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_isBuildableModule___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_Package_clean(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_clean___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Config_Package_0__Lake_OpaquePostUpdateHook_nonemptyType___redArg(){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_box(0);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Package_0__Lake_OpaquePostUpdateHook_nonemptyType___redArg___boxed(lean_object* v___dummy_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l___private_Lake_Config_Package_0__Lake_OpaquePostUpdateHook_nonemptyType___redArg();
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Package_0__Lake_OpaquePostUpdateHook_nonemptyType(lean_object* v_pkg_5_){
_start:
{
lean_object* v___x_6_; 
v___x_6_ = lean_box(0);
return v___x_6_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Package_0__Lake_OpaquePostUpdateHook_nonemptyType___boxed(lean_object* v_pkg_7_){
_start:
{
lean_object* v_res_8_; 
v_res_8_ = l___private_Lake_Config_Package_0__Lake_OpaquePostUpdateHook_nonemptyType(v_pkg_7_);
lean_dec(v_pkg_7_);
return v_res_8_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_instInhabitedPackage_default_spec__0___redArg(lean_object* v_k_9_, lean_object* v_v_10_, lean_object* v_t_11_){
_start:
{
if (!lean_is_scalar(v_t_11_))
{
lean_object* v_size_12_; lean_object* v_k_13_; lean_object* v_v_14_; lean_object* v_l_15_; lean_object* v_r_16_; lean_object* v___x_18_; uint8_t v_isShared_19_; uint8_t v_isSharedCheck_278_; 
v_size_12_ = lean_ctor_get(v_t_11_, 0);
v_k_13_ = lean_ctor_get(v_t_11_, 1);
v_v_14_ = lean_ctor_get(v_t_11_, 2);
v_l_15_ = lean_ctor_get(v_t_11_, 3);
v_r_16_ = lean_ctor_get(v_t_11_, 4);
v_isSharedCheck_278_ = !lean_is_exclusive(v_t_11_);
if (v_isSharedCheck_278_ == 0)
{
v___x_18_ = v_t_11_;
v_isShared_19_ = v_isSharedCheck_278_;
goto v_resetjp_17_;
}
else
{
lean_inc(v_r_16_);
lean_inc(v_l_15_);
lean_inc(v_v_14_);
lean_inc(v_k_13_);
lean_inc(v_size_12_);
lean_dec(v_t_11_);
v___x_18_ = lean_box(0);
v_isShared_19_ = v_isSharedCheck_278_;
goto v_resetjp_17_;
}
v_resetjp_17_:
{
uint8_t v___x_20_; 
v___x_20_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_9_, v_k_13_);
switch(v___x_20_)
{
case 0:
{
lean_object* v_impl_21_; lean_object* v___x_22_; 
lean_dec(v_size_12_);
v_impl_21_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_instInhabitedPackage_default_spec__0___redArg(v_k_9_, v_v_10_, v_l_15_);
v___x_22_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_16_))
{
lean_object* v_size_23_; lean_object* v_size_24_; lean_object* v_k_25_; lean_object* v_v_26_; lean_object* v_l_27_; lean_object* v_r_28_; lean_object* v___x_29_; lean_object* v___x_30_; uint8_t v___x_31_; 
v_size_23_ = lean_ctor_get(v_r_16_, 0);
v_size_24_ = lean_ctor_get(v_impl_21_, 0);
v_k_25_ = lean_ctor_get(v_impl_21_, 1);
v_v_26_ = lean_ctor_get(v_impl_21_, 2);
v_l_27_ = lean_ctor_get(v_impl_21_, 3);
v_r_28_ = lean_ctor_get(v_impl_21_, 4);
lean_inc(v_r_28_);
v___x_29_ = lean_unsigned_to_nat(3u);
v___x_30_ = lean_nat_mul(v___x_29_, v_size_23_);
v___x_31_ = lean_nat_dec_lt(v___x_30_, v_size_24_);
lean_dec(v___x_30_);
if (v___x_31_ == 0)
{
lean_object* v___x_32_; lean_object* v___x_33_; lean_object* v___x_35_; 
lean_dec(v_r_28_);
v___x_32_ = lean_nat_add(v___x_22_, v_size_24_);
v___x_33_ = lean_nat_add(v___x_32_, v_size_23_);
lean_dec(v___x_32_);
if (v_isShared_19_ == 0)
{
lean_ctor_set(v___x_18_, 3, v_impl_21_);
lean_ctor_set(v___x_18_, 0, v___x_33_);
v___x_35_ = v___x_18_;
goto v_reusejp_34_;
}
else
{
lean_object* v_reuseFailAlloc_36_; 
v_reuseFailAlloc_36_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_36_, 0, v___x_33_);
lean_ctor_set(v_reuseFailAlloc_36_, 1, v_k_13_);
lean_ctor_set(v_reuseFailAlloc_36_, 2, v_v_14_);
lean_ctor_set(v_reuseFailAlloc_36_, 3, v_impl_21_);
lean_ctor_set(v_reuseFailAlloc_36_, 4, v_r_16_);
v___x_35_ = v_reuseFailAlloc_36_;
goto v_reusejp_34_;
}
v_reusejp_34_:
{
return v___x_35_;
}
}
else
{
lean_object* v___x_38_; uint8_t v_isShared_39_; uint8_t v_isSharedCheck_93_; 
lean_inc(v_l_27_);
lean_inc(v_v_26_);
lean_inc(v_k_25_);
lean_inc(v_size_24_);
v_isSharedCheck_93_ = !lean_is_exclusive(v_impl_21_);
if (v_isSharedCheck_93_ == 0)
{
lean_object* v_unused_94_; lean_object* v_unused_95_; lean_object* v_unused_96_; lean_object* v_unused_97_; lean_object* v_unused_98_; 
v_unused_94_ = lean_ctor_get(v_impl_21_, 4);
lean_dec(v_unused_94_);
v_unused_95_ = lean_ctor_get(v_impl_21_, 3);
lean_dec(v_unused_95_);
v_unused_96_ = lean_ctor_get(v_impl_21_, 2);
lean_dec(v_unused_96_);
v_unused_97_ = lean_ctor_get(v_impl_21_, 1);
lean_dec(v_unused_97_);
v_unused_98_ = lean_ctor_get(v_impl_21_, 0);
lean_dec(v_unused_98_);
v___x_38_ = v_impl_21_;
v_isShared_39_ = v_isSharedCheck_93_;
goto v_resetjp_37_;
}
else
{
lean_dec(v_impl_21_);
v___x_38_ = lean_box(0);
v_isShared_39_ = v_isSharedCheck_93_;
goto v_resetjp_37_;
}
v_resetjp_37_:
{
lean_object* v_size_40_; lean_object* v_size_41_; lean_object* v_k_42_; lean_object* v_v_43_; lean_object* v_l_44_; lean_object* v_r_45_; lean_object* v___x_46_; lean_object* v___x_47_; uint8_t v___x_48_; 
v_size_40_ = lean_ctor_get(v_l_27_, 0);
v_size_41_ = lean_ctor_get(v_r_28_, 0);
v_k_42_ = lean_ctor_get(v_r_28_, 1);
v_v_43_ = lean_ctor_get(v_r_28_, 2);
v_l_44_ = lean_ctor_get(v_r_28_, 3);
v_r_45_ = lean_ctor_get(v_r_28_, 4);
v___x_46_ = lean_unsigned_to_nat(2u);
v___x_47_ = lean_nat_mul(v___x_46_, v_size_40_);
v___x_48_ = lean_nat_dec_lt(v_size_41_, v___x_47_);
lean_dec(v___x_47_);
if (v___x_48_ == 0)
{
lean_object* v___x_50_; uint8_t v_isShared_51_; uint8_t v_isSharedCheck_77_; 
lean_inc(v_r_45_);
lean_inc(v_l_44_);
lean_inc(v_v_43_);
lean_inc(v_k_42_);
v_isSharedCheck_77_ = !lean_is_exclusive(v_r_28_);
if (v_isSharedCheck_77_ == 0)
{
lean_object* v_unused_78_; lean_object* v_unused_79_; lean_object* v_unused_80_; lean_object* v_unused_81_; lean_object* v_unused_82_; 
v_unused_78_ = lean_ctor_get(v_r_28_, 4);
lean_dec(v_unused_78_);
v_unused_79_ = lean_ctor_get(v_r_28_, 3);
lean_dec(v_unused_79_);
v_unused_80_ = lean_ctor_get(v_r_28_, 2);
lean_dec(v_unused_80_);
v_unused_81_ = lean_ctor_get(v_r_28_, 1);
lean_dec(v_unused_81_);
v_unused_82_ = lean_ctor_get(v_r_28_, 0);
lean_dec(v_unused_82_);
v___x_50_ = v_r_28_;
v_isShared_51_ = v_isSharedCheck_77_;
goto v_resetjp_49_;
}
else
{
lean_dec(v_r_28_);
v___x_50_ = lean_box(0);
v_isShared_51_ = v_isSharedCheck_77_;
goto v_resetjp_49_;
}
v_resetjp_49_:
{
lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___y_55_; lean_object* v___y_56_; lean_object* v___y_57_; lean_object* v___x_65_; lean_object* v___y_67_; 
v___x_52_ = lean_nat_add(v___x_22_, v_size_24_);
lean_dec(v_size_24_);
v___x_53_ = lean_nat_add(v___x_52_, v_size_23_);
lean_dec(v___x_52_);
v___x_65_ = lean_nat_add(v___x_22_, v_size_40_);
if (!lean_is_scalar(v_l_44_))
{
lean_object* v_size_75_; 
v_size_75_ = lean_ctor_get(v_l_44_, 0);
lean_inc(v_size_75_);
v___y_67_ = v_size_75_;
goto v___jp_66_;
}
else
{
lean_object* v___x_76_; 
v___x_76_ = lean_unsigned_to_nat(0u);
v___y_67_ = v___x_76_;
goto v___jp_66_;
}
v___jp_54_:
{
lean_object* v___x_58_; lean_object* v___x_60_; 
v___x_58_ = lean_nat_add(v___y_56_, v___y_57_);
lean_dec(v___y_57_);
lean_dec(v___y_56_);
if (v_isShared_51_ == 0)
{
lean_ctor_set(v___x_50_, 4, v_r_16_);
lean_ctor_set(v___x_50_, 3, v_r_45_);
lean_ctor_set(v___x_50_, 2, v_v_14_);
lean_ctor_set(v___x_50_, 1, v_k_13_);
lean_ctor_set(v___x_50_, 0, v___x_58_);
v___x_60_ = v___x_50_;
goto v_reusejp_59_;
}
else
{
lean_object* v_reuseFailAlloc_64_; 
v_reuseFailAlloc_64_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_64_, 0, v___x_58_);
lean_ctor_set(v_reuseFailAlloc_64_, 1, v_k_13_);
lean_ctor_set(v_reuseFailAlloc_64_, 2, v_v_14_);
lean_ctor_set(v_reuseFailAlloc_64_, 3, v_r_45_);
lean_ctor_set(v_reuseFailAlloc_64_, 4, v_r_16_);
v___x_60_ = v_reuseFailAlloc_64_;
goto v_reusejp_59_;
}
v_reusejp_59_:
{
lean_object* v___x_62_; 
if (v_isShared_39_ == 0)
{
lean_ctor_set(v___x_38_, 4, v___x_60_);
lean_ctor_set(v___x_38_, 3, v___y_55_);
lean_ctor_set(v___x_38_, 2, v_v_43_);
lean_ctor_set(v___x_38_, 1, v_k_42_);
lean_ctor_set(v___x_38_, 0, v___x_53_);
v___x_62_ = v___x_38_;
goto v_reusejp_61_;
}
else
{
lean_object* v_reuseFailAlloc_63_; 
v_reuseFailAlloc_63_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_63_, 0, v___x_53_);
lean_ctor_set(v_reuseFailAlloc_63_, 1, v_k_42_);
lean_ctor_set(v_reuseFailAlloc_63_, 2, v_v_43_);
lean_ctor_set(v_reuseFailAlloc_63_, 3, v___y_55_);
lean_ctor_set(v_reuseFailAlloc_63_, 4, v___x_60_);
v___x_62_ = v_reuseFailAlloc_63_;
goto v_reusejp_61_;
}
v_reusejp_61_:
{
return v___x_62_;
}
}
}
v___jp_66_:
{
lean_object* v___x_68_; lean_object* v___x_70_; 
v___x_68_ = lean_nat_add(v___x_65_, v___y_67_);
lean_dec(v___y_67_);
lean_dec(v___x_65_);
if (v_isShared_19_ == 0)
{
lean_ctor_set(v___x_18_, 4, v_l_44_);
lean_ctor_set(v___x_18_, 3, v_l_27_);
lean_ctor_set(v___x_18_, 2, v_v_26_);
lean_ctor_set(v___x_18_, 1, v_k_25_);
lean_ctor_set(v___x_18_, 0, v___x_68_);
v___x_70_ = v___x_18_;
goto v_reusejp_69_;
}
else
{
lean_object* v_reuseFailAlloc_74_; 
v_reuseFailAlloc_74_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_74_, 0, v___x_68_);
lean_ctor_set(v_reuseFailAlloc_74_, 1, v_k_25_);
lean_ctor_set(v_reuseFailAlloc_74_, 2, v_v_26_);
lean_ctor_set(v_reuseFailAlloc_74_, 3, v_l_27_);
lean_ctor_set(v_reuseFailAlloc_74_, 4, v_l_44_);
v___x_70_ = v_reuseFailAlloc_74_;
goto v_reusejp_69_;
}
v_reusejp_69_:
{
lean_object* v___x_71_; 
v___x_71_ = lean_nat_add(v___x_22_, v_size_23_);
if (!lean_is_scalar(v_r_45_))
{
lean_object* v_size_72_; 
v_size_72_ = lean_ctor_get(v_r_45_, 0);
lean_inc(v_size_72_);
v___y_55_ = v___x_70_;
v___y_56_ = v___x_71_;
v___y_57_ = v_size_72_;
goto v___jp_54_;
}
else
{
lean_object* v___x_73_; 
v___x_73_ = lean_unsigned_to_nat(0u);
v___y_55_ = v___x_70_;
v___y_56_ = v___x_71_;
v___y_57_ = v___x_73_;
goto v___jp_54_;
}
}
}
}
}
else
{
lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_88_; 
v___x_83_ = lean_nat_add(v___x_22_, v_size_24_);
lean_dec(v_size_24_);
v___x_84_ = lean_nat_add(v___x_83_, v_size_23_);
lean_dec(v___x_83_);
v___x_85_ = lean_nat_add(v___x_22_, v_size_23_);
v___x_86_ = lean_nat_add(v___x_85_, v_size_41_);
lean_dec(v___x_85_);
if (v_isShared_39_ == 0)
{
lean_ctor_set(v___x_38_, 4, v_r_16_);
lean_ctor_set(v___x_38_, 3, v_r_28_);
lean_ctor_set(v___x_38_, 2, v_v_14_);
lean_ctor_set(v___x_38_, 1, v_k_13_);
lean_ctor_set(v___x_38_, 0, v___x_86_);
v___x_88_ = v___x_38_;
goto v_reusejp_87_;
}
else
{
lean_object* v_reuseFailAlloc_92_; 
v_reuseFailAlloc_92_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_92_, 0, v___x_86_);
lean_ctor_set(v_reuseFailAlloc_92_, 1, v_k_13_);
lean_ctor_set(v_reuseFailAlloc_92_, 2, v_v_14_);
lean_ctor_set(v_reuseFailAlloc_92_, 3, v_r_28_);
lean_ctor_set(v_reuseFailAlloc_92_, 4, v_r_16_);
v___x_88_ = v_reuseFailAlloc_92_;
goto v_reusejp_87_;
}
v_reusejp_87_:
{
lean_object* v___x_90_; 
if (v_isShared_19_ == 0)
{
lean_ctor_set(v___x_18_, 4, v___x_88_);
lean_ctor_set(v___x_18_, 3, v_l_27_);
lean_ctor_set(v___x_18_, 2, v_v_26_);
lean_ctor_set(v___x_18_, 1, v_k_25_);
lean_ctor_set(v___x_18_, 0, v___x_84_);
v___x_90_ = v___x_18_;
goto v_reusejp_89_;
}
else
{
lean_object* v_reuseFailAlloc_91_; 
v_reuseFailAlloc_91_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_91_, 0, v___x_84_);
lean_ctor_set(v_reuseFailAlloc_91_, 1, v_k_25_);
lean_ctor_set(v_reuseFailAlloc_91_, 2, v_v_26_);
lean_ctor_set(v_reuseFailAlloc_91_, 3, v_l_27_);
lean_ctor_set(v_reuseFailAlloc_91_, 4, v___x_88_);
v___x_90_ = v_reuseFailAlloc_91_;
goto v_reusejp_89_;
}
v_reusejp_89_:
{
return v___x_90_;
}
}
}
}
}
}
else
{
lean_object* v_l_99_; 
v_l_99_ = lean_ctor_get(v_impl_21_, 3);
if (!lean_is_scalar(v_l_99_))
{
lean_object* v_r_100_; lean_object* v_k_101_; lean_object* v_v_102_; lean_object* v___x_104_; uint8_t v_isShared_105_; uint8_t v_isSharedCheck_113_; 
lean_inc_ref(v_l_99_);
v_r_100_ = lean_ctor_get(v_impl_21_, 4);
v_k_101_ = lean_ctor_get(v_impl_21_, 1);
v_v_102_ = lean_ctor_get(v_impl_21_, 2);
v_isSharedCheck_113_ = !lean_is_exclusive(v_impl_21_);
if (v_isSharedCheck_113_ == 0)
{
lean_object* v_unused_114_; lean_object* v_unused_115_; 
v_unused_114_ = lean_ctor_get(v_impl_21_, 3);
lean_dec(v_unused_114_);
v_unused_115_ = lean_ctor_get(v_impl_21_, 0);
lean_dec(v_unused_115_);
v___x_104_ = v_impl_21_;
v_isShared_105_ = v_isSharedCheck_113_;
goto v_resetjp_103_;
}
else
{
lean_inc(v_r_100_);
lean_inc(v_v_102_);
lean_inc(v_k_101_);
lean_dec(v_impl_21_);
v___x_104_ = lean_box(0);
v_isShared_105_ = v_isSharedCheck_113_;
goto v_resetjp_103_;
}
v_resetjp_103_:
{
lean_object* v___x_106_; lean_object* v___x_108_; 
v___x_106_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_100_);
if (v_isShared_105_ == 0)
{
lean_ctor_set(v___x_104_, 3, v_r_100_);
lean_ctor_set(v___x_104_, 2, v_v_14_);
lean_ctor_set(v___x_104_, 1, v_k_13_);
lean_ctor_set(v___x_104_, 0, v___x_22_);
v___x_108_ = v___x_104_;
goto v_reusejp_107_;
}
else
{
lean_object* v_reuseFailAlloc_112_; 
v_reuseFailAlloc_112_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_112_, 0, v___x_22_);
lean_ctor_set(v_reuseFailAlloc_112_, 1, v_k_13_);
lean_ctor_set(v_reuseFailAlloc_112_, 2, v_v_14_);
lean_ctor_set(v_reuseFailAlloc_112_, 3, v_r_100_);
lean_ctor_set(v_reuseFailAlloc_112_, 4, v_r_100_);
v___x_108_ = v_reuseFailAlloc_112_;
goto v_reusejp_107_;
}
v_reusejp_107_:
{
lean_object* v___x_110_; 
if (v_isShared_19_ == 0)
{
lean_ctor_set(v___x_18_, 4, v___x_108_);
lean_ctor_set(v___x_18_, 3, v_l_99_);
lean_ctor_set(v___x_18_, 2, v_v_102_);
lean_ctor_set(v___x_18_, 1, v_k_101_);
lean_ctor_set(v___x_18_, 0, v___x_106_);
v___x_110_ = v___x_18_;
goto v_reusejp_109_;
}
else
{
lean_object* v_reuseFailAlloc_111_; 
v_reuseFailAlloc_111_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_111_, 0, v___x_106_);
lean_ctor_set(v_reuseFailAlloc_111_, 1, v_k_101_);
lean_ctor_set(v_reuseFailAlloc_111_, 2, v_v_102_);
lean_ctor_set(v_reuseFailAlloc_111_, 3, v_l_99_);
lean_ctor_set(v_reuseFailAlloc_111_, 4, v___x_108_);
v___x_110_ = v_reuseFailAlloc_111_;
goto v_reusejp_109_;
}
v_reusejp_109_:
{
return v___x_110_;
}
}
}
}
else
{
lean_object* v_r_116_; 
v_r_116_ = lean_ctor_get(v_impl_21_, 4);
lean_inc(v_r_116_);
if (!lean_is_scalar(v_r_116_))
{
lean_object* v_k_117_; lean_object* v_v_118_; lean_object* v___x_120_; uint8_t v_isShared_121_; uint8_t v_isSharedCheck_141_; 
lean_inc(v_l_99_);
v_k_117_ = lean_ctor_get(v_impl_21_, 1);
v_v_118_ = lean_ctor_get(v_impl_21_, 2);
v_isSharedCheck_141_ = !lean_is_exclusive(v_impl_21_);
if (v_isSharedCheck_141_ == 0)
{
lean_object* v_unused_142_; lean_object* v_unused_143_; lean_object* v_unused_144_; 
v_unused_142_ = lean_ctor_get(v_impl_21_, 4);
lean_dec(v_unused_142_);
v_unused_143_ = lean_ctor_get(v_impl_21_, 3);
lean_dec(v_unused_143_);
v_unused_144_ = lean_ctor_get(v_impl_21_, 0);
lean_dec(v_unused_144_);
v___x_120_ = v_impl_21_;
v_isShared_121_ = v_isSharedCheck_141_;
goto v_resetjp_119_;
}
else
{
lean_inc(v_v_118_);
lean_inc(v_k_117_);
lean_dec(v_impl_21_);
v___x_120_ = lean_box(0);
v_isShared_121_ = v_isSharedCheck_141_;
goto v_resetjp_119_;
}
v_resetjp_119_:
{
lean_object* v_k_122_; lean_object* v_v_123_; lean_object* v___x_125_; uint8_t v_isShared_126_; uint8_t v_isSharedCheck_137_; 
v_k_122_ = lean_ctor_get(v_r_116_, 1);
v_v_123_ = lean_ctor_get(v_r_116_, 2);
v_isSharedCheck_137_ = !lean_is_exclusive(v_r_116_);
if (v_isSharedCheck_137_ == 0)
{
lean_object* v_unused_138_; lean_object* v_unused_139_; lean_object* v_unused_140_; 
v_unused_138_ = lean_ctor_get(v_r_116_, 4);
lean_dec(v_unused_138_);
v_unused_139_ = lean_ctor_get(v_r_116_, 3);
lean_dec(v_unused_139_);
v_unused_140_ = lean_ctor_get(v_r_116_, 0);
lean_dec(v_unused_140_);
v___x_125_ = v_r_116_;
v_isShared_126_ = v_isSharedCheck_137_;
goto v_resetjp_124_;
}
else
{
lean_inc(v_v_123_);
lean_inc(v_k_122_);
lean_dec(v_r_116_);
v___x_125_ = lean_box(0);
v_isShared_126_ = v_isSharedCheck_137_;
goto v_resetjp_124_;
}
v_resetjp_124_:
{
lean_object* v___x_127_; lean_object* v___x_129_; 
v___x_127_ = lean_unsigned_to_nat(3u);
if (v_isShared_126_ == 0)
{
lean_ctor_set(v___x_125_, 4, v_l_99_);
lean_ctor_set(v___x_125_, 3, v_l_99_);
lean_ctor_set(v___x_125_, 2, v_v_118_);
lean_ctor_set(v___x_125_, 1, v_k_117_);
lean_ctor_set(v___x_125_, 0, v___x_22_);
v___x_129_ = v___x_125_;
goto v_reusejp_128_;
}
else
{
lean_object* v_reuseFailAlloc_136_; 
v_reuseFailAlloc_136_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_136_, 0, v___x_22_);
lean_ctor_set(v_reuseFailAlloc_136_, 1, v_k_117_);
lean_ctor_set(v_reuseFailAlloc_136_, 2, v_v_118_);
lean_ctor_set(v_reuseFailAlloc_136_, 3, v_l_99_);
lean_ctor_set(v_reuseFailAlloc_136_, 4, v_l_99_);
v___x_129_ = v_reuseFailAlloc_136_;
goto v_reusejp_128_;
}
v_reusejp_128_:
{
lean_object* v___x_131_; 
if (v_isShared_121_ == 0)
{
lean_ctor_set(v___x_120_, 4, v_l_99_);
lean_ctor_set(v___x_120_, 2, v_v_14_);
lean_ctor_set(v___x_120_, 1, v_k_13_);
lean_ctor_set(v___x_120_, 0, v___x_22_);
v___x_131_ = v___x_120_;
goto v_reusejp_130_;
}
else
{
lean_object* v_reuseFailAlloc_135_; 
v_reuseFailAlloc_135_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_135_, 0, v___x_22_);
lean_ctor_set(v_reuseFailAlloc_135_, 1, v_k_13_);
lean_ctor_set(v_reuseFailAlloc_135_, 2, v_v_14_);
lean_ctor_set(v_reuseFailAlloc_135_, 3, v_l_99_);
lean_ctor_set(v_reuseFailAlloc_135_, 4, v_l_99_);
v___x_131_ = v_reuseFailAlloc_135_;
goto v_reusejp_130_;
}
v_reusejp_130_:
{
lean_object* v___x_133_; 
if (v_isShared_19_ == 0)
{
lean_ctor_set(v___x_18_, 4, v___x_131_);
lean_ctor_set(v___x_18_, 3, v___x_129_);
lean_ctor_set(v___x_18_, 2, v_v_123_);
lean_ctor_set(v___x_18_, 1, v_k_122_);
lean_ctor_set(v___x_18_, 0, v___x_127_);
v___x_133_ = v___x_18_;
goto v_reusejp_132_;
}
else
{
lean_object* v_reuseFailAlloc_134_; 
v_reuseFailAlloc_134_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_134_, 0, v___x_127_);
lean_ctor_set(v_reuseFailAlloc_134_, 1, v_k_122_);
lean_ctor_set(v_reuseFailAlloc_134_, 2, v_v_123_);
lean_ctor_set(v_reuseFailAlloc_134_, 3, v___x_129_);
lean_ctor_set(v_reuseFailAlloc_134_, 4, v___x_131_);
v___x_133_ = v_reuseFailAlloc_134_;
goto v_reusejp_132_;
}
v_reusejp_132_:
{
return v___x_133_;
}
}
}
}
}
}
else
{
lean_object* v___x_145_; lean_object* v___x_147_; 
v___x_145_ = lean_unsigned_to_nat(2u);
if (v_isShared_19_ == 0)
{
lean_ctor_set(v___x_18_, 4, v_r_116_);
lean_ctor_set(v___x_18_, 3, v_impl_21_);
lean_ctor_set(v___x_18_, 0, v___x_145_);
v___x_147_ = v___x_18_;
goto v_reusejp_146_;
}
else
{
lean_object* v_reuseFailAlloc_148_; 
v_reuseFailAlloc_148_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_148_, 0, v___x_145_);
lean_ctor_set(v_reuseFailAlloc_148_, 1, v_k_13_);
lean_ctor_set(v_reuseFailAlloc_148_, 2, v_v_14_);
lean_ctor_set(v_reuseFailAlloc_148_, 3, v_impl_21_);
lean_ctor_set(v_reuseFailAlloc_148_, 4, v_r_116_);
v___x_147_ = v_reuseFailAlloc_148_;
goto v_reusejp_146_;
}
v_reusejp_146_:
{
return v___x_147_;
}
}
}
}
}
case 1:
{
lean_object* v___x_150_; 
lean_dec(v_v_14_);
lean_dec(v_k_13_);
if (v_isShared_19_ == 0)
{
lean_ctor_set(v___x_18_, 2, v_v_10_);
lean_ctor_set(v___x_18_, 1, v_k_9_);
v___x_150_ = v___x_18_;
goto v_reusejp_149_;
}
else
{
lean_object* v_reuseFailAlloc_151_; 
v_reuseFailAlloc_151_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_151_, 0, v_size_12_);
lean_ctor_set(v_reuseFailAlloc_151_, 1, v_k_9_);
lean_ctor_set(v_reuseFailAlloc_151_, 2, v_v_10_);
lean_ctor_set(v_reuseFailAlloc_151_, 3, v_l_15_);
lean_ctor_set(v_reuseFailAlloc_151_, 4, v_r_16_);
v___x_150_ = v_reuseFailAlloc_151_;
goto v_reusejp_149_;
}
v_reusejp_149_:
{
return v___x_150_;
}
}
case 2:
{
lean_object* v_impl_152_; lean_object* v___x_153_; 
lean_dec(v_size_12_);
v_impl_152_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_instInhabitedPackage_default_spec__0___redArg(v_k_9_, v_v_10_, v_r_16_);
v___x_153_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_15_))
{
lean_object* v_size_154_; lean_object* v_size_155_; lean_object* v_k_156_; lean_object* v_v_157_; lean_object* v_l_158_; lean_object* v_r_159_; lean_object* v___x_160_; lean_object* v___x_161_; uint8_t v___x_162_; 
v_size_154_ = lean_ctor_get(v_l_15_, 0);
v_size_155_ = lean_ctor_get(v_impl_152_, 0);
v_k_156_ = lean_ctor_get(v_impl_152_, 1);
v_v_157_ = lean_ctor_get(v_impl_152_, 2);
v_l_158_ = lean_ctor_get(v_impl_152_, 3);
lean_inc(v_l_158_);
v_r_159_ = lean_ctor_get(v_impl_152_, 4);
v___x_160_ = lean_unsigned_to_nat(3u);
v___x_161_ = lean_nat_mul(v___x_160_, v_size_154_);
v___x_162_ = lean_nat_dec_lt(v___x_161_, v_size_155_);
lean_dec(v___x_161_);
if (v___x_162_ == 0)
{
lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_166_; 
lean_dec(v_l_158_);
v___x_163_ = lean_nat_add(v___x_153_, v_size_154_);
v___x_164_ = lean_nat_add(v___x_163_, v_size_155_);
lean_dec(v___x_163_);
if (v_isShared_19_ == 0)
{
lean_ctor_set(v___x_18_, 4, v_impl_152_);
lean_ctor_set(v___x_18_, 0, v___x_164_);
v___x_166_ = v___x_18_;
goto v_reusejp_165_;
}
else
{
lean_object* v_reuseFailAlloc_167_; 
v_reuseFailAlloc_167_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_167_, 0, v___x_164_);
lean_ctor_set(v_reuseFailAlloc_167_, 1, v_k_13_);
lean_ctor_set(v_reuseFailAlloc_167_, 2, v_v_14_);
lean_ctor_set(v_reuseFailAlloc_167_, 3, v_l_15_);
lean_ctor_set(v_reuseFailAlloc_167_, 4, v_impl_152_);
v___x_166_ = v_reuseFailAlloc_167_;
goto v_reusejp_165_;
}
v_reusejp_165_:
{
return v___x_166_;
}
}
else
{
lean_object* v___x_169_; uint8_t v_isShared_170_; uint8_t v_isSharedCheck_222_; 
lean_inc(v_r_159_);
lean_inc(v_v_157_);
lean_inc(v_k_156_);
lean_inc(v_size_155_);
v_isSharedCheck_222_ = !lean_is_exclusive(v_impl_152_);
if (v_isSharedCheck_222_ == 0)
{
lean_object* v_unused_223_; lean_object* v_unused_224_; lean_object* v_unused_225_; lean_object* v_unused_226_; lean_object* v_unused_227_; 
v_unused_223_ = lean_ctor_get(v_impl_152_, 4);
lean_dec(v_unused_223_);
v_unused_224_ = lean_ctor_get(v_impl_152_, 3);
lean_dec(v_unused_224_);
v_unused_225_ = lean_ctor_get(v_impl_152_, 2);
lean_dec(v_unused_225_);
v_unused_226_ = lean_ctor_get(v_impl_152_, 1);
lean_dec(v_unused_226_);
v_unused_227_ = lean_ctor_get(v_impl_152_, 0);
lean_dec(v_unused_227_);
v___x_169_ = v_impl_152_;
v_isShared_170_ = v_isSharedCheck_222_;
goto v_resetjp_168_;
}
else
{
lean_dec(v_impl_152_);
v___x_169_ = lean_box(0);
v_isShared_170_ = v_isSharedCheck_222_;
goto v_resetjp_168_;
}
v_resetjp_168_:
{
lean_object* v_size_171_; lean_object* v_k_172_; lean_object* v_v_173_; lean_object* v_l_174_; lean_object* v_r_175_; lean_object* v_size_176_; lean_object* v___x_177_; lean_object* v___x_178_; uint8_t v___x_179_; 
v_size_171_ = lean_ctor_get(v_l_158_, 0);
v_k_172_ = lean_ctor_get(v_l_158_, 1);
v_v_173_ = lean_ctor_get(v_l_158_, 2);
v_l_174_ = lean_ctor_get(v_l_158_, 3);
v_r_175_ = lean_ctor_get(v_l_158_, 4);
v_size_176_ = lean_ctor_get(v_r_159_, 0);
v___x_177_ = lean_unsigned_to_nat(2u);
v___x_178_ = lean_nat_mul(v___x_177_, v_size_176_);
v___x_179_ = lean_nat_dec_lt(v_size_171_, v___x_178_);
lean_dec(v___x_178_);
if (v___x_179_ == 0)
{
lean_object* v___x_181_; uint8_t v_isShared_182_; uint8_t v_isSharedCheck_207_; 
lean_inc(v_r_175_);
lean_inc(v_l_174_);
lean_inc(v_v_173_);
lean_inc(v_k_172_);
v_isSharedCheck_207_ = !lean_is_exclusive(v_l_158_);
if (v_isSharedCheck_207_ == 0)
{
lean_object* v_unused_208_; lean_object* v_unused_209_; lean_object* v_unused_210_; lean_object* v_unused_211_; lean_object* v_unused_212_; 
v_unused_208_ = lean_ctor_get(v_l_158_, 4);
lean_dec(v_unused_208_);
v_unused_209_ = lean_ctor_get(v_l_158_, 3);
lean_dec(v_unused_209_);
v_unused_210_ = lean_ctor_get(v_l_158_, 2);
lean_dec(v_unused_210_);
v_unused_211_ = lean_ctor_get(v_l_158_, 1);
lean_dec(v_unused_211_);
v_unused_212_ = lean_ctor_get(v_l_158_, 0);
lean_dec(v_unused_212_);
v___x_181_ = v_l_158_;
v_isShared_182_ = v_isSharedCheck_207_;
goto v_resetjp_180_;
}
else
{
lean_dec(v_l_158_);
v___x_181_ = lean_box(0);
v_isShared_182_ = v_isSharedCheck_207_;
goto v_resetjp_180_;
}
v_resetjp_180_:
{
lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___y_186_; lean_object* v___y_187_; lean_object* v___y_188_; lean_object* v___y_197_; 
v___x_183_ = lean_nat_add(v___x_153_, v_size_154_);
v___x_184_ = lean_nat_add(v___x_183_, v_size_155_);
lean_dec(v_size_155_);
if (!lean_is_scalar(v_l_174_))
{
lean_object* v_size_205_; 
v_size_205_ = lean_ctor_get(v_l_174_, 0);
lean_inc(v_size_205_);
v___y_197_ = v_size_205_;
goto v___jp_196_;
}
else
{
lean_object* v___x_206_; 
v___x_206_ = lean_unsigned_to_nat(0u);
v___y_197_ = v___x_206_;
goto v___jp_196_;
}
v___jp_185_:
{
lean_object* v___x_189_; lean_object* v___x_191_; 
v___x_189_ = lean_nat_add(v___y_186_, v___y_188_);
lean_dec(v___y_188_);
lean_dec(v___y_186_);
if (v_isShared_182_ == 0)
{
lean_ctor_set(v___x_181_, 4, v_r_159_);
lean_ctor_set(v___x_181_, 3, v_r_175_);
lean_ctor_set(v___x_181_, 2, v_v_157_);
lean_ctor_set(v___x_181_, 1, v_k_156_);
lean_ctor_set(v___x_181_, 0, v___x_189_);
v___x_191_ = v___x_181_;
goto v_reusejp_190_;
}
else
{
lean_object* v_reuseFailAlloc_195_; 
v_reuseFailAlloc_195_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_195_, 0, v___x_189_);
lean_ctor_set(v_reuseFailAlloc_195_, 1, v_k_156_);
lean_ctor_set(v_reuseFailAlloc_195_, 2, v_v_157_);
lean_ctor_set(v_reuseFailAlloc_195_, 3, v_r_175_);
lean_ctor_set(v_reuseFailAlloc_195_, 4, v_r_159_);
v___x_191_ = v_reuseFailAlloc_195_;
goto v_reusejp_190_;
}
v_reusejp_190_:
{
lean_object* v___x_193_; 
if (v_isShared_170_ == 0)
{
lean_ctor_set(v___x_169_, 4, v___x_191_);
lean_ctor_set(v___x_169_, 3, v___y_187_);
lean_ctor_set(v___x_169_, 2, v_v_173_);
lean_ctor_set(v___x_169_, 1, v_k_172_);
lean_ctor_set(v___x_169_, 0, v___x_184_);
v___x_193_ = v___x_169_;
goto v_reusejp_192_;
}
else
{
lean_object* v_reuseFailAlloc_194_; 
v_reuseFailAlloc_194_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_194_, 0, v___x_184_);
lean_ctor_set(v_reuseFailAlloc_194_, 1, v_k_172_);
lean_ctor_set(v_reuseFailAlloc_194_, 2, v_v_173_);
lean_ctor_set(v_reuseFailAlloc_194_, 3, v___y_187_);
lean_ctor_set(v_reuseFailAlloc_194_, 4, v___x_191_);
v___x_193_ = v_reuseFailAlloc_194_;
goto v_reusejp_192_;
}
v_reusejp_192_:
{
return v___x_193_;
}
}
}
v___jp_196_:
{
lean_object* v___x_198_; lean_object* v___x_200_; 
v___x_198_ = lean_nat_add(v___x_183_, v___y_197_);
lean_dec(v___y_197_);
lean_dec(v___x_183_);
if (v_isShared_19_ == 0)
{
lean_ctor_set(v___x_18_, 4, v_l_174_);
lean_ctor_set(v___x_18_, 0, v___x_198_);
v___x_200_ = v___x_18_;
goto v_reusejp_199_;
}
else
{
lean_object* v_reuseFailAlloc_204_; 
v_reuseFailAlloc_204_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_204_, 0, v___x_198_);
lean_ctor_set(v_reuseFailAlloc_204_, 1, v_k_13_);
lean_ctor_set(v_reuseFailAlloc_204_, 2, v_v_14_);
lean_ctor_set(v_reuseFailAlloc_204_, 3, v_l_15_);
lean_ctor_set(v_reuseFailAlloc_204_, 4, v_l_174_);
v___x_200_ = v_reuseFailAlloc_204_;
goto v_reusejp_199_;
}
v_reusejp_199_:
{
lean_object* v___x_201_; 
v___x_201_ = lean_nat_add(v___x_153_, v_size_176_);
if (!lean_is_scalar(v_r_175_))
{
lean_object* v_size_202_; 
v_size_202_ = lean_ctor_get(v_r_175_, 0);
lean_inc(v_size_202_);
v___y_186_ = v___x_201_;
v___y_187_ = v___x_200_;
v___y_188_ = v_size_202_;
goto v___jp_185_;
}
else
{
lean_object* v___x_203_; 
v___x_203_ = lean_unsigned_to_nat(0u);
v___y_186_ = v___x_201_;
v___y_187_ = v___x_200_;
v___y_188_ = v___x_203_;
goto v___jp_185_;
}
}
}
}
}
else
{
lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v___x_215_; lean_object* v___x_217_; 
v___x_213_ = lean_nat_add(v___x_153_, v_size_154_);
v___x_214_ = lean_nat_add(v___x_213_, v_size_155_);
lean_dec(v_size_155_);
v___x_215_ = lean_nat_add(v___x_213_, v_size_171_);
lean_dec(v___x_213_);
if (v_isShared_170_ == 0)
{
lean_ctor_set(v___x_169_, 4, v_l_158_);
lean_ctor_set(v___x_169_, 3, v_l_15_);
lean_ctor_set(v___x_169_, 2, v_v_14_);
lean_ctor_set(v___x_169_, 1, v_k_13_);
lean_ctor_set(v___x_169_, 0, v___x_215_);
v___x_217_ = v___x_169_;
goto v_reusejp_216_;
}
else
{
lean_object* v_reuseFailAlloc_221_; 
v_reuseFailAlloc_221_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_221_, 0, v___x_215_);
lean_ctor_set(v_reuseFailAlloc_221_, 1, v_k_13_);
lean_ctor_set(v_reuseFailAlloc_221_, 2, v_v_14_);
lean_ctor_set(v_reuseFailAlloc_221_, 3, v_l_15_);
lean_ctor_set(v_reuseFailAlloc_221_, 4, v_l_158_);
v___x_217_ = v_reuseFailAlloc_221_;
goto v_reusejp_216_;
}
v_reusejp_216_:
{
lean_object* v___x_219_; 
if (v_isShared_19_ == 0)
{
lean_ctor_set(v___x_18_, 4, v_r_159_);
lean_ctor_set(v___x_18_, 3, v___x_217_);
lean_ctor_set(v___x_18_, 2, v_v_157_);
lean_ctor_set(v___x_18_, 1, v_k_156_);
lean_ctor_set(v___x_18_, 0, v___x_214_);
v___x_219_ = v___x_18_;
goto v_reusejp_218_;
}
else
{
lean_object* v_reuseFailAlloc_220_; 
v_reuseFailAlloc_220_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_220_, 0, v___x_214_);
lean_ctor_set(v_reuseFailAlloc_220_, 1, v_k_156_);
lean_ctor_set(v_reuseFailAlloc_220_, 2, v_v_157_);
lean_ctor_set(v_reuseFailAlloc_220_, 3, v___x_217_);
lean_ctor_set(v_reuseFailAlloc_220_, 4, v_r_159_);
v___x_219_ = v_reuseFailAlloc_220_;
goto v_reusejp_218_;
}
v_reusejp_218_:
{
return v___x_219_;
}
}
}
}
}
}
else
{
lean_object* v_l_228_; 
v_l_228_ = lean_ctor_get(v_impl_152_, 3);
lean_inc(v_l_228_);
if (!lean_is_scalar(v_l_228_))
{
lean_object* v_r_229_; lean_object* v_k_230_; lean_object* v_v_231_; lean_object* v___x_233_; uint8_t v_isShared_234_; uint8_t v_isSharedCheck_254_; 
v_r_229_ = lean_ctor_get(v_impl_152_, 4);
v_k_230_ = lean_ctor_get(v_impl_152_, 1);
v_v_231_ = lean_ctor_get(v_impl_152_, 2);
v_isSharedCheck_254_ = !lean_is_exclusive(v_impl_152_);
if (v_isSharedCheck_254_ == 0)
{
lean_object* v_unused_255_; lean_object* v_unused_256_; 
v_unused_255_ = lean_ctor_get(v_impl_152_, 3);
lean_dec(v_unused_255_);
v_unused_256_ = lean_ctor_get(v_impl_152_, 0);
lean_dec(v_unused_256_);
v___x_233_ = v_impl_152_;
v_isShared_234_ = v_isSharedCheck_254_;
goto v_resetjp_232_;
}
else
{
lean_inc(v_r_229_);
lean_inc(v_v_231_);
lean_inc(v_k_230_);
lean_dec(v_impl_152_);
v___x_233_ = lean_box(0);
v_isShared_234_ = v_isSharedCheck_254_;
goto v_resetjp_232_;
}
v_resetjp_232_:
{
lean_object* v_k_235_; lean_object* v_v_236_; lean_object* v___x_238_; uint8_t v_isShared_239_; uint8_t v_isSharedCheck_250_; 
v_k_235_ = lean_ctor_get(v_l_228_, 1);
v_v_236_ = lean_ctor_get(v_l_228_, 2);
v_isSharedCheck_250_ = !lean_is_exclusive(v_l_228_);
if (v_isSharedCheck_250_ == 0)
{
lean_object* v_unused_251_; lean_object* v_unused_252_; lean_object* v_unused_253_; 
v_unused_251_ = lean_ctor_get(v_l_228_, 4);
lean_dec(v_unused_251_);
v_unused_252_ = lean_ctor_get(v_l_228_, 3);
lean_dec(v_unused_252_);
v_unused_253_ = lean_ctor_get(v_l_228_, 0);
lean_dec(v_unused_253_);
v___x_238_ = v_l_228_;
v_isShared_239_ = v_isSharedCheck_250_;
goto v_resetjp_237_;
}
else
{
lean_inc(v_v_236_);
lean_inc(v_k_235_);
lean_dec(v_l_228_);
v___x_238_ = lean_box(0);
v_isShared_239_ = v_isSharedCheck_250_;
goto v_resetjp_237_;
}
v_resetjp_237_:
{
lean_object* v___x_240_; lean_object* v___x_242_; 
v___x_240_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_229_, 2);
if (v_isShared_239_ == 0)
{
lean_ctor_set(v___x_238_, 4, v_r_229_);
lean_ctor_set(v___x_238_, 3, v_r_229_);
lean_ctor_set(v___x_238_, 2, v_v_14_);
lean_ctor_set(v___x_238_, 1, v_k_13_);
lean_ctor_set(v___x_238_, 0, v___x_153_);
v___x_242_ = v___x_238_;
goto v_reusejp_241_;
}
else
{
lean_object* v_reuseFailAlloc_249_; 
v_reuseFailAlloc_249_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_249_, 0, v___x_153_);
lean_ctor_set(v_reuseFailAlloc_249_, 1, v_k_13_);
lean_ctor_set(v_reuseFailAlloc_249_, 2, v_v_14_);
lean_ctor_set(v_reuseFailAlloc_249_, 3, v_r_229_);
lean_ctor_set(v_reuseFailAlloc_249_, 4, v_r_229_);
v___x_242_ = v_reuseFailAlloc_249_;
goto v_reusejp_241_;
}
v_reusejp_241_:
{
lean_object* v___x_244_; 
lean_inc(v_r_229_);
if (v_isShared_234_ == 0)
{
lean_ctor_set(v___x_233_, 3, v_r_229_);
lean_ctor_set(v___x_233_, 0, v___x_153_);
v___x_244_ = v___x_233_;
goto v_reusejp_243_;
}
else
{
lean_object* v_reuseFailAlloc_248_; 
v_reuseFailAlloc_248_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_248_, 0, v___x_153_);
lean_ctor_set(v_reuseFailAlloc_248_, 1, v_k_230_);
lean_ctor_set(v_reuseFailAlloc_248_, 2, v_v_231_);
lean_ctor_set(v_reuseFailAlloc_248_, 3, v_r_229_);
lean_ctor_set(v_reuseFailAlloc_248_, 4, v_r_229_);
v___x_244_ = v_reuseFailAlloc_248_;
goto v_reusejp_243_;
}
v_reusejp_243_:
{
lean_object* v___x_246_; 
if (v_isShared_19_ == 0)
{
lean_ctor_set(v___x_18_, 4, v___x_244_);
lean_ctor_set(v___x_18_, 3, v___x_242_);
lean_ctor_set(v___x_18_, 2, v_v_236_);
lean_ctor_set(v___x_18_, 1, v_k_235_);
lean_ctor_set(v___x_18_, 0, v___x_240_);
v___x_246_ = v___x_18_;
goto v_reusejp_245_;
}
else
{
lean_object* v_reuseFailAlloc_247_; 
v_reuseFailAlloc_247_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_247_, 0, v___x_240_);
lean_ctor_set(v_reuseFailAlloc_247_, 1, v_k_235_);
lean_ctor_set(v_reuseFailAlloc_247_, 2, v_v_236_);
lean_ctor_set(v_reuseFailAlloc_247_, 3, v___x_242_);
lean_ctor_set(v_reuseFailAlloc_247_, 4, v___x_244_);
v___x_246_ = v_reuseFailAlloc_247_;
goto v_reusejp_245_;
}
v_reusejp_245_:
{
return v___x_246_;
}
}
}
}
}
}
else
{
lean_object* v_r_257_; 
v_r_257_ = lean_ctor_get(v_impl_152_, 4);
lean_inc(v_r_257_);
if (!lean_is_scalar(v_r_257_))
{
lean_object* v_k_258_; lean_object* v_v_259_; lean_object* v___x_261_; uint8_t v_isShared_262_; uint8_t v_isSharedCheck_270_; 
v_k_258_ = lean_ctor_get(v_impl_152_, 1);
v_v_259_ = lean_ctor_get(v_impl_152_, 2);
v_isSharedCheck_270_ = !lean_is_exclusive(v_impl_152_);
if (v_isSharedCheck_270_ == 0)
{
lean_object* v_unused_271_; lean_object* v_unused_272_; lean_object* v_unused_273_; 
v_unused_271_ = lean_ctor_get(v_impl_152_, 4);
lean_dec(v_unused_271_);
v_unused_272_ = lean_ctor_get(v_impl_152_, 3);
lean_dec(v_unused_272_);
v_unused_273_ = lean_ctor_get(v_impl_152_, 0);
lean_dec(v_unused_273_);
v___x_261_ = v_impl_152_;
v_isShared_262_ = v_isSharedCheck_270_;
goto v_resetjp_260_;
}
else
{
lean_inc(v_v_259_);
lean_inc(v_k_258_);
lean_dec(v_impl_152_);
v___x_261_ = lean_box(0);
v_isShared_262_ = v_isSharedCheck_270_;
goto v_resetjp_260_;
}
v_resetjp_260_:
{
lean_object* v___x_263_; lean_object* v___x_265_; 
v___x_263_ = lean_unsigned_to_nat(3u);
if (v_isShared_262_ == 0)
{
lean_ctor_set(v___x_261_, 4, v_l_228_);
lean_ctor_set(v___x_261_, 2, v_v_14_);
lean_ctor_set(v___x_261_, 1, v_k_13_);
lean_ctor_set(v___x_261_, 0, v___x_153_);
v___x_265_ = v___x_261_;
goto v_reusejp_264_;
}
else
{
lean_object* v_reuseFailAlloc_269_; 
v_reuseFailAlloc_269_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_269_, 0, v___x_153_);
lean_ctor_set(v_reuseFailAlloc_269_, 1, v_k_13_);
lean_ctor_set(v_reuseFailAlloc_269_, 2, v_v_14_);
lean_ctor_set(v_reuseFailAlloc_269_, 3, v_l_228_);
lean_ctor_set(v_reuseFailAlloc_269_, 4, v_l_228_);
v___x_265_ = v_reuseFailAlloc_269_;
goto v_reusejp_264_;
}
v_reusejp_264_:
{
lean_object* v___x_267_; 
if (v_isShared_19_ == 0)
{
lean_ctor_set(v___x_18_, 4, v_r_257_);
lean_ctor_set(v___x_18_, 3, v___x_265_);
lean_ctor_set(v___x_18_, 2, v_v_259_);
lean_ctor_set(v___x_18_, 1, v_k_258_);
lean_ctor_set(v___x_18_, 0, v___x_263_);
v___x_267_ = v___x_18_;
goto v_reusejp_266_;
}
else
{
lean_object* v_reuseFailAlloc_268_; 
v_reuseFailAlloc_268_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_268_, 0, v___x_263_);
lean_ctor_set(v_reuseFailAlloc_268_, 1, v_k_258_);
lean_ctor_set(v_reuseFailAlloc_268_, 2, v_v_259_);
lean_ctor_set(v_reuseFailAlloc_268_, 3, v___x_265_);
lean_ctor_set(v_reuseFailAlloc_268_, 4, v_r_257_);
v___x_267_ = v_reuseFailAlloc_268_;
goto v_reusejp_266_;
}
v_reusejp_266_:
{
return v___x_267_;
}
}
}
}
else
{
lean_object* v___x_274_; lean_object* v___x_276_; 
v___x_274_ = lean_unsigned_to_nat(2u);
if (v_isShared_19_ == 0)
{
lean_ctor_set(v___x_18_, 4, v_impl_152_);
lean_ctor_set(v___x_18_, 3, v_r_257_);
lean_ctor_set(v___x_18_, 0, v___x_274_);
v___x_276_ = v___x_18_;
goto v_reusejp_275_;
}
else
{
lean_object* v_reuseFailAlloc_277_; 
v_reuseFailAlloc_277_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_277_, 0, v___x_274_);
lean_ctor_set(v_reuseFailAlloc_277_, 1, v_k_13_);
lean_ctor_set(v_reuseFailAlloc_277_, 2, v_v_14_);
lean_ctor_set(v_reuseFailAlloc_277_, 3, v_r_257_);
lean_ctor_set(v_reuseFailAlloc_277_, 4, v_impl_152_);
v___x_276_ = v_reuseFailAlloc_277_;
goto v_reusejp_275_;
}
v_reusejp_275_:
{
return v___x_276_;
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
lean_object* v___x_279_; lean_object* v___x_280_; 
v___x_279_ = lean_unsigned_to_nat(1u);
v___x_280_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_280_, 0, v___x_279_);
lean_ctor_set(v___x_280_, 1, v_k_9_);
lean_ctor_set(v___x_280_, 2, v_v_10_);
lean_ctor_set(v___x_280_, 3, v_t_11_);
lean_ctor_set(v___x_280_, 4, v_t_11_);
return v___x_280_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_instInhabitedPackage_default_spec__1(lean_object* v_as_281_, size_t v_i_282_, size_t v_stop_283_, lean_object* v_b_284_){
_start:
{
uint8_t v___x_285_; 
v___x_285_ = lean_usize_dec_eq(v_i_282_, v_stop_283_);
if (v___x_285_ == 0)
{
lean_object* v___x_286_; lean_object* v_name_287_; lean_object* v___x_288_; size_t v___x_289_; size_t v___x_290_; 
v___x_286_ = lean_array_uget_borrowed(v_as_281_, v_i_282_);
v_name_287_ = lean_ctor_get(v___x_286_, 1);
lean_inc(v___x_286_);
lean_inc(v_name_287_);
v___x_288_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_instInhabitedPackage_default_spec__0___redArg(v_name_287_, v___x_286_, v_b_284_);
v___x_289_ = ((size_t)1ULL);
v___x_290_ = lean_usize_add(v_i_282_, v___x_289_);
v_i_282_ = v___x_290_;
v_b_284_ = v___x_288_;
goto _start;
}
else
{
return v_b_284_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_instInhabitedPackage_default_spec__1___boxed(lean_object* v_as_292_, lean_object* v_i_293_, lean_object* v_stop_294_, lean_object* v_b_295_){
_start:
{
size_t v_i_boxed_296_; size_t v_stop_boxed_297_; lean_object* v_res_298_; 
v_i_boxed_296_ = lean_unbox_usize(v_i_293_);
lean_dec(v_i_293_);
v_stop_boxed_297_ = lean_unbox_usize(v_stop_294_);
lean_dec(v_stop_294_);
v_res_298_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_instInhabitedPackage_default_spec__1(v_as_292_, v_i_boxed_296_, v_stop_boxed_297_, v_b_295_);
lean_dec_ref(v_as_292_);
return v_res_298_;
}
}
static lean_object* _init_l_Lake_instInhabitedPackage_default___closed__2(void){
_start:
{
lean_object* v___x_303_; 
v___x_303_ = l_Lake_instInhabitedPackageConfig_default___redArg();
return v___x_303_;
}
}
static lean_object* _init_l_Lake_instInhabitedPackage_default___closed__4(void){
_start:
{
uint8_t v___x_306_; lean_object* v___x_307_; lean_object* v___x_308_; 
v___x_306_ = 0;
v___x_307_ = lean_box(0);
v___x_308_ = l_Lean_Name_toString(v___x_307_, v___x_306_);
return v___x_308_;
}
}
static lean_object* _init_l_Lake_instInhabitedPackage_default___closed__6(void){
_start:
{
lean_object* v___x_310_; lean_object* v___x_311_; lean_object* v___x_312_; 
v___x_310_ = ((lean_object*)(l_Lake_instInhabitedPackage_default___closed__5));
v___x_311_ = lean_obj_once(&l_Lake_instInhabitedPackage_default___closed__4, &l_Lake_instInhabitedPackage_default___closed__4_once, _init_l_Lake_instInhabitedPackage_default___closed__4);
v___x_312_ = lean_string_append(v___x_311_, v___x_310_);
return v___x_312_;
}
}
static lean_object* _init_l_Lake_instInhabitedPackage_default___closed__7(void){
_start:
{
lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; 
v___x_313_ = l_System_Platform_target;
v___x_314_ = lean_obj_once(&l_Lake_instInhabitedPackage_default___closed__6, &l_Lake_instInhabitedPackage_default___closed__6_once, _init_l_Lake_instInhabitedPackage_default___closed__6);
v___x_315_ = lean_string_append(v___x_314_, v___x_313_);
return v___x_315_;
}
}
static lean_object* _init_l_Lake_instInhabitedPackage_default___closed__9(void){
_start:
{
lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v___x_319_; 
v___x_317_ = ((lean_object*)(l_Lake_instInhabitedPackage_default___closed__8));
v___x_318_ = lean_obj_once(&l_Lake_instInhabitedPackage_default___closed__7, &l_Lake_instInhabitedPackage_default___closed__7_once, _init_l_Lake_instInhabitedPackage_default___closed__7);
v___x_319_ = lean_string_append(v___x_318_, v___x_317_);
return v___x_319_;
}
}
static lean_object* _init_l_Lake_instInhabitedPackage_default___closed__10(void){
_start:
{
lean_object* v___x_320_; lean_object* v___x_321_; 
v___x_320_ = ((lean_object*)(l_Lake_instInhabitedPackage_default___closed__3));
v___x_321_ = lean_array_get_size(v___x_320_);
return v___x_321_;
}
}
static uint8_t _init_l_Lake_instInhabitedPackage_default___closed__11(void){
_start:
{
lean_object* v___x_322_; lean_object* v___x_323_; uint8_t v___x_324_; 
v___x_322_ = lean_obj_once(&l_Lake_instInhabitedPackage_default___closed__10, &l_Lake_instInhabitedPackage_default___closed__10_once, _init_l_Lake_instInhabitedPackage_default___closed__10);
v___x_323_ = lean_unsigned_to_nat(0u);
v___x_324_ = lean_nat_dec_lt(v___x_323_, v___x_322_);
return v___x_324_;
}
}
static size_t _init_l_Lake_instInhabitedPackage_default___closed__12(void){
_start:
{
lean_object* v___x_325_; size_t v___x_326_; 
v___x_325_ = lean_obj_once(&l_Lake_instInhabitedPackage_default___closed__10, &l_Lake_instInhabitedPackage_default___closed__10_once, _init_l_Lake_instInhabitedPackage_default___closed__10);
v___x_326_ = lean_usize_of_nat(v___x_325_);
return v___x_326_;
}
}
static lean_object* _init_l_Lake_instInhabitedPackage_default___closed__13(void){
_start:
{
lean_object* v___x_327_; size_t v___x_328_; size_t v___x_329_; lean_object* v___x_330_; lean_object* v___x_331_; 
v___x_327_ = lean_box(1);
v___x_328_ = lean_usize_once(&l_Lake_instInhabitedPackage_default___closed__12, &l_Lake_instInhabitedPackage_default___closed__12_once, _init_l_Lake_instInhabitedPackage_default___closed__12);
v___x_329_ = ((size_t)0ULL);
v___x_330_ = ((lean_object*)(l_Lake_instInhabitedPackage_default___closed__3));
v___x_331_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_instInhabitedPackage_default_spec__1(v___x_330_, v___x_329_, v___x_328_, v___x_327_);
return v___x_331_;
}
}
static lean_object* _init_l_Lake_instInhabitedPackage_default(void){
_start:
{
lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___y_339_; lean_object* v___y_340_; lean_object* v___y_341_; lean_object* v___y_342_; lean_object* v___y_343_; lean_object* v___y_344_; lean_object* v___y_345_; lean_object* v___y_350_; lean_object* v___x_355_; uint8_t v___x_356_; 
v___x_332_ = lean_unsigned_to_nat(0u);
v___x_333_ = lean_box(0);
v___x_334_ = ((lean_object*)(l_Lake_instInhabitedPackage_default___closed__0));
v___x_335_ = ((lean_object*)(l_Lake_instInhabitedPackage_default___closed__1));
v___x_336_ = lean_obj_once(&l_Lake_instInhabitedPackage_default___closed__2, &l_Lake_instInhabitedPackage_default___closed__2_once, _init_l_Lake_instInhabitedPackage_default___closed__2);
v___x_337_ = ((lean_object*)(l_Lake_instInhabitedPackage_default___closed__3));
v___x_355_ = lean_box(1);
v___x_356_ = lean_uint8_once(&l_Lake_instInhabitedPackage_default___closed__11, &l_Lake_instInhabitedPackage_default___closed__11_once, _init_l_Lake_instInhabitedPackage_default___closed__11);
if (v___x_356_ == 0)
{
v___y_350_ = v___x_355_;
goto v___jp_349_;
}
else
{
lean_object* v___x_357_; 
v___x_357_ = lean_obj_once(&l_Lake_instInhabitedPackage_default___closed__13, &l_Lake_instInhabitedPackage_default___closed__13_once, _init_l_Lake_instInhabitedPackage_default___closed__13);
v___y_350_ = v___x_357_;
goto v___jp_349_;
}
v___jp_338_:
{
lean_object* v_testDriver_346_; lean_object* v_lintDriver_347_; lean_object* v___x_348_; 
v_testDriver_346_ = lean_ctor_get(v___x_336_, 13);
v_lintDriver_347_ = lean_ctor_get(v___x_336_, 15);
lean_inc_ref(v_lintDriver_347_);
lean_inc_ref(v_testDriver_346_);
lean_inc_ref(v___y_345_);
lean_inc_ref(v___y_344_);
lean_inc_ref(v___y_340_);
lean_inc(v___y_341_);
lean_inc(v___y_342_);
lean_inc_ref(v___y_343_);
lean_inc(v___y_339_);
v___x_348_ = lean_alloc_ctor(0, 25, 0);
lean_ctor_set(v___x_348_, 0, v___x_332_);
lean_ctor_set(v___x_348_, 1, v___x_333_);
lean_ctor_set(v___x_348_, 2, v___x_334_);
lean_ctor_set(v___x_348_, 3, v___x_333_);
lean_ctor_set(v___x_348_, 4, v___x_335_);
lean_ctor_set(v___x_348_, 5, v___x_335_);
lean_ctor_set(v___x_348_, 6, v___x_336_);
lean_ctor_set(v___x_348_, 7, v___x_335_);
lean_ctor_set(v___x_348_, 8, v___x_335_);
lean_ctor_set(v___x_348_, 9, v___x_335_);
lean_ctor_set(v___x_348_, 10, v___x_335_);
lean_ctor_set(v___x_348_, 11, v___x_335_);
lean_ctor_set(v___x_348_, 12, v___x_337_);
lean_ctor_set(v___x_348_, 13, v___x_337_);
lean_ctor_set(v___x_348_, 14, v___x_337_);
lean_ctor_set(v___x_348_, 15, v___x_337_);
lean_ctor_set(v___x_348_, 16, v___y_339_);
lean_ctor_set(v___x_348_, 17, v___y_343_);
lean_ctor_set(v___x_348_, 18, v___y_342_);
lean_ctor_set(v___x_348_, 19, v___y_341_);
lean_ctor_set(v___x_348_, 20, v___y_340_);
lean_ctor_set(v___x_348_, 21, v___y_344_);
lean_ctor_set(v___x_348_, 22, v___y_345_);
lean_ctor_set(v___x_348_, 23, v_testDriver_346_);
lean_ctor_set(v___x_348_, 24, v_lintDriver_347_);
return v___x_348_;
}
v___jp_349_:
{
lean_object* v_buildArchive_351_; lean_object* v___x_352_; 
v_buildArchive_351_ = lean_ctor_get(v___x_336_, 11);
v___x_352_ = lean_box(1);
if (lean_obj_tag(v_buildArchive_351_) == 1)
{
lean_object* v_val_353_; 
v_val_353_ = lean_ctor_get(v_buildArchive_351_, 0);
v___y_339_ = v___y_350_;
v___y_340_ = v___x_337_;
v___y_341_ = v___x_352_;
v___y_342_ = v___x_352_;
v___y_343_ = v___x_337_;
v___y_344_ = v___x_337_;
v___y_345_ = v_val_353_;
goto v___jp_338_;
}
else
{
lean_object* v___x_354_; 
v___x_354_ = lean_obj_once(&l_Lake_instInhabitedPackage_default___closed__9, &l_Lake_instInhabitedPackage_default___closed__9_once, _init_l_Lake_instInhabitedPackage_default___closed__9);
v___y_339_ = v___y_350_;
v___y_340_ = v___x_337_;
v___y_341_ = v___x_352_;
v___y_342_ = v___x_352_;
v___y_343_ = v___x_337_;
v___y_344_ = v___x_337_;
v___y_345_ = v___x_354_;
goto v___jp_338_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_instInhabitedPackage_default_spec__0(lean_object* v_00_u03b2_358_, lean_object* v_k_359_, lean_object* v_v_360_, lean_object* v_t_361_, lean_object* v_hl_362_){
_start:
{
lean_object* v___x_363_; 
v___x_363_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_instInhabitedPackage_default_spec__0___redArg(v_k_359_, v_v_360_, v_t_361_);
return v___x_363_;
}
}
static lean_object* _init_l_Lake_instInhabitedPackage(void){
_start:
{
lean_object* v___x_364_; 
v___x_364_ = l_Lake_instInhabitedPackage_default;
return v___x_364_;
}
}
LEAN_EXPORT uint64_t l_Lake_Package_instHashable___lam__0(lean_object* v_pkg_365_){
_start:
{
lean_object* v_keyName_366_; 
v_keyName_366_ = lean_ctor_get(v_pkg_365_, 2);
if (lean_obj_tag(v_keyName_366_) == 0)
{
uint64_t v___x_367_; 
v___x_367_ = 1723ULL;
return v___x_367_;
}
else
{
uint64_t v_hash_368_; 
v_hash_368_ = lean_ctor_get_uint64(v_keyName_366_, sizeof(void*)*2);
return v_hash_368_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_instHashable___lam__0___boxed(lean_object* v_pkg_369_){
_start:
{
uint64_t v_res_370_; lean_object* v_r_371_; 
v_res_370_ = l_Lake_Package_instHashable___lam__0(v_pkg_369_);
lean_dec_ref(v_pkg_369_);
v_r_371_ = lean_box_uint64(v_res_370_);
return v_r_371_;
}
}
LEAN_EXPORT uint8_t l_Lake_Package_instBEq___lam__0(lean_object* v_p1_374_, lean_object* v_p2_375_){
_start:
{
lean_object* v_wsIdx_376_; lean_object* v_wsIdx_377_; uint8_t v___x_378_; 
v_wsIdx_376_ = lean_ctor_get(v_p1_374_, 0);
v_wsIdx_377_ = lean_ctor_get(v_p2_375_, 0);
v___x_378_ = lean_nat_dec_eq(v_wsIdx_376_, v_wsIdx_377_);
return v___x_378_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_instBEq___lam__0___boxed(lean_object* v_p1_379_, lean_object* v_p2_380_){
_start:
{
uint8_t v_res_381_; lean_object* v_r_382_; 
v_res_381_ = l_Lake_Package_instBEq___lam__0(v_p1_379_, v_p2_380_);
lean_dec_ref(v_p2_380_);
lean_dec_ref(v_p1_379_);
v_r_382_ = lean_box(v_res_381_);
return v_r_382_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_prettyName(lean_object* v_self_385_){
_start:
{
lean_object* v_baseName_386_; uint8_t v___x_387_; lean_object* v___x_388_; 
v_baseName_386_ = lean_ctor_get(v_self_385_, 1);
lean_inc(v_baseName_386_);
lean_dec_ref(v_self_385_);
v___x_387_ = 0;
v___x_388_ = l_Lean_Name_toString(v_baseName_386_, v___x_387_);
return v___x_388_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_instQueryJson___lam__0(lean_object* v_x_389_){
_start:
{
lean_object* v_keyName_390_; uint8_t v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; 
v_keyName_390_ = lean_ctor_get(v_x_389_, 2);
lean_inc(v_keyName_390_);
lean_dec_ref(v_x_389_);
v___x_391_ = 1;
v___x_392_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_keyName_390_, v___x_391_);
v___x_393_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_393_, 0, v___x_392_);
return v___x_393_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_instQueryText___lam__0(lean_object* v_x_396_){
_start:
{
lean_object* v_baseName_397_; uint8_t v___x_398_; lean_object* v___x_399_; 
v_baseName_397_ = lean_ctor_get(v_x_396_, 1);
lean_inc(v_baseName_397_);
lean_dec_ref(v_x_396_);
v___x_398_ = 0;
v___x_399_ = l_Lean_Name_toString(v_baseName_397_, v___x_398_);
return v___x_399_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_name(lean_object* v_self_402_){
_start:
{
lean_object* v_baseName_403_; 
v_baseName_403_ = lean_ctor_get(v_self_402_, 1);
lean_inc(v_baseName_403_);
return v_baseName_403_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_name___boxed(lean_object* v_self_404_){
_start:
{
lean_object* v_res_405_; 
v_res_405_ = l_Lake_Package_name(v_self_404_);
lean_dec_ref(v_self_404_);
return v_res_405_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_reservoirName(lean_object* v_self_406_){
_start:
{
lean_object* v_origName_407_; uint8_t v___x_408_; lean_object* v___x_409_; 
v_origName_407_ = lean_ctor_get(v_self_406_, 3);
lean_inc(v_origName_407_);
lean_dec_ref(v_self_406_);
v___x_408_ = 0;
v___x_409_ = l_Lean_Name_toString(v_origName_407_, v___x_408_);
return v___x_409_;
}
}
static lean_object* _init_l_Lake_PackageSet_empty___closed__0(void){
_start:
{
lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___x_412_; 
v___x_410_ = lean_box(0);
v___x_411_ = lean_unsigned_to_nat(16u);
v___x_412_ = lean_mk_array(v___x_411_, v___x_410_);
return v___x_412_;
}
}
static lean_object* _init_l_Lake_PackageSet_empty___closed__1(void){
_start:
{
lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v___x_415_; 
v___x_413_ = lean_obj_once(&l_Lake_PackageSet_empty___closed__0, &l_Lake_PackageSet_empty___closed__0_once, _init_l_Lake_PackageSet_empty___closed__0);
v___x_414_ = lean_unsigned_to_nat(0u);
v___x_415_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_415_, 0, v___x_414_);
lean_ctor_set(v___x_415_, 1, v___x_413_);
return v___x_415_;
}
}
static lean_object* _init_l_Lake_PackageSet_empty(void){
_start:
{
lean_object* v___x_416_; 
v___x_416_ = lean_obj_once(&l_Lake_PackageSet_empty___closed__1, &l_Lake_PackageSet_empty___closed__1_once, _init_l_Lake_PackageSet_empty___closed__1);
return v___x_416_;
}
}
static lean_object* _init_l_Lake_OrdPackageSet_empty___closed__0(void){
_start:
{
lean_object* v___x_417_; 
v___x_417_ = l_Lake_OrdHashSet_empty___redArg();
return v___x_417_;
}
}
static lean_object* _init_l_Lake_OrdPackageSet_empty(void){
_start:
{
lean_object* v___x_418_; 
v___x_418_ = lean_obj_once(&l_Lake_OrdPackageSet_empty___closed__0, &l_Lake_OrdPackageSet_empty___closed__0_once, _init_l_Lake_OrdPackageSet_empty___closed__0);
return v___x_418_;
}
}
LEAN_EXPORT lean_object* l_Lake_NPackage_instCoeOutPackage___redArg___lam__0(lean_object* v_self_419_){
_start:
{
lean_inc_ref(v_self_419_);
return v_self_419_;
}
}
LEAN_EXPORT lean_object* l_Lake_NPackage_instCoeOutPackage___redArg___lam__0___boxed(lean_object* v_self_420_){
_start:
{
lean_object* v_res_421_; 
v_res_421_ = l_Lake_NPackage_instCoeOutPackage___redArg___lam__0(v_self_420_);
lean_dec_ref(v_self_420_);
return v_res_421_;
}
}
LEAN_EXPORT lean_object* l_Lake_NPackage_instCoeOutPackage___redArg(){
_start:
{
lean_object* v___f_424_; 
v___f_424_ = ((lean_object*)(l_Lake_NPackage_instCoeOutPackage___redArg___closed__0));
return v___f_424_;
}
}
LEAN_EXPORT lean_object* l_Lake_NPackage_instCoeOutPackage___redArg___boxed(lean_object* v___dummy_425_){
_start:
{
lean_object* v_res_426_; 
v_res_426_ = l_Lake_NPackage_instCoeOutPackage___redArg();
return v_res_426_;
}
}
LEAN_EXPORT lean_object* l_Lake_NPackage_instCoeOutPackage(lean_object* v_n_427_){
_start:
{
lean_object* v___f_428_; 
v___f_428_ = ((lean_object*)(l_Lake_NPackage_instCoeOutPackage___redArg___closed__0));
return v___f_428_;
}
}
LEAN_EXPORT lean_object* l_Lake_NPackage_instCoeOutPackage___boxed(lean_object* v_n_429_){
_start:
{
lean_object* v_res_430_; 
v_res_430_ = l_Lake_NPackage_instCoeOutPackage(v_n_429_);
lean_dec(v_n_429_);
return v_res_430_;
}
}
LEAN_EXPORT lean_object* l_Lake_NPackage_instCoeDepPackageKeyName(lean_object* v_pkg_431_){
_start:
{
lean_inc_ref(v_pkg_431_);
return v_pkg_431_;
}
}
LEAN_EXPORT lean_object* l_Lake_NPackage_instCoeDepPackageKeyName___boxed(lean_object* v_pkg_432_){
_start:
{
lean_object* v_res_433_; 
v_res_433_ = l_Lake_NPackage_instCoeDepPackageKeyName(v_pkg_432_);
lean_dec_ref(v_pkg_432_);
return v_res_433_;
}
}
LEAN_EXPORT lean_object* l_Lake_instInhabitedPostUpdateHook_default___redArg___lam__0(lean_object* v_x_434_, lean_object* v___y_435_, lean_object* v___y_436_){
_start:
{
lean_object* v___x_438_; lean_object* v___x_439_; 
v___x_438_ = lean_box(0);
v___x_439_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_439_, 0, v___x_438_);
lean_ctor_set(v___x_439_, 1, v___y_436_);
return v___x_439_;
}
}
LEAN_EXPORT lean_object* l_Lake_instInhabitedPostUpdateHook_default___redArg___lam__0___boxed(lean_object* v_x_440_, lean_object* v___y_441_, lean_object* v___y_442_, lean_object* v___y_443_){
_start:
{
lean_object* v_res_444_; 
v_res_444_ = l_Lake_instInhabitedPostUpdateHook_default___redArg___lam__0(v_x_440_, v___y_441_, v___y_442_);
lean_dec(v___y_441_);
lean_dec_ref(v_x_440_);
return v_res_444_;
}
}
LEAN_EXPORT lean_object* l_Lake_instInhabitedPostUpdateHook_default___redArg(){
_start:
{
lean_object* v___f_447_; 
v___f_447_ = ((lean_object*)(l_Lake_instInhabitedPostUpdateHook_default___redArg___closed__0));
return v___f_447_;
}
}
LEAN_EXPORT lean_object* l_Lake_instInhabitedPostUpdateHook_default___redArg___boxed(lean_object* v___dummy_448_){
_start:
{
lean_object* v_res_449_; 
v_res_449_ = l_Lake_instInhabitedPostUpdateHook_default___redArg();
return v_res_449_;
}
}
LEAN_EXPORT lean_object* l_Lake_instInhabitedPostUpdateHook_default(lean_object* v_pkgName_450_){
_start:
{
lean_object* v___f_451_; 
v___f_451_ = ((lean_object*)(l_Lake_instInhabitedPostUpdateHook_default___redArg___closed__0));
return v___f_451_;
}
}
LEAN_EXPORT lean_object* l_Lake_instInhabitedPostUpdateHook_default___boxed(lean_object* v_pkgName_452_){
_start:
{
lean_object* v_res_453_; 
v_res_453_ = l_Lake_instInhabitedPostUpdateHook_default(v_pkgName_452_);
lean_dec(v_pkgName_452_);
return v_res_453_;
}
}
LEAN_EXPORT lean_object* l_Lake_instInhabitedPostUpdateHook___redArg(){
_start:
{
lean_object* v___f_455_; 
v___f_455_ = ((lean_object*)(l_Lake_instInhabitedPostUpdateHook_default___redArg___closed__0));
return v___f_455_;
}
}
LEAN_EXPORT lean_object* l_Lake_instInhabitedPostUpdateHook___redArg___boxed(lean_object* v___dummy_456_){
_start:
{
lean_object* v_res_457_; 
v_res_457_ = l_Lake_instInhabitedPostUpdateHook___redArg();
return v_res_457_;
}
}
LEAN_EXPORT lean_object* l_Lake_instInhabitedPostUpdateHook(lean_object* v_a_458_){
_start:
{
lean_object* v___f_459_; 
v___f_459_ = ((lean_object*)(l_Lake_instInhabitedPostUpdateHook_default___redArg___closed__0));
return v___f_459_;
}
}
LEAN_EXPORT lean_object* l_Lake_instInhabitedPostUpdateHook___boxed(lean_object* v_a_460_){
_start:
{
lean_object* v_res_461_; 
v_res_461_ = l_Lake_instInhabitedPostUpdateHook(v_a_460_);
lean_dec(v_a_460_);
return v_res_461_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Package_0__Lake_OpaquePostUpdateHook_unsafeMk___redArg(lean_object* v_a_462_){
_start:
{
lean_inc_ref(v_a_462_);
return v_a_462_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Package_0__Lake_OpaquePostUpdateHook_unsafeMk___redArg___boxed(lean_object* v_a_463_){
_start:
{
lean_object* v_res_464_; 
v_res_464_ = l___private_Lake_Config_Package_0__Lake_OpaquePostUpdateHook_unsafeMk___redArg(v_a_463_);
lean_dec_ref(v_a_463_);
return v_res_464_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Package_0__Lake_OpaquePostUpdateHook_unsafeMk(lean_object* v_name_465_, lean_object* v_a_466_){
_start:
{
lean_inc_ref(v_a_466_);
return v_a_466_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Package_0__Lake_OpaquePostUpdateHook_unsafeMk___boxed(lean_object* v_name_467_, lean_object* v_a_468_){
_start:
{
lean_object* v_res_469_; 
v_res_469_ = l___private_Lake_Config_Package_0__Lake_OpaquePostUpdateHook_unsafeMk(v_name_467_, v_a_468_);
lean_dec_ref(v_a_468_);
lean_dec(v_name_467_);
return v_res_469_;
}
}
LEAN_EXPORT lean_object* l_Lake_OpaquePostUpdateHook_instCoeMk(lean_object* v_name_470_){
_start:
{
lean_object* v___x_471_; 
v___x_471_ = lean_alloc_closure((void*)(l___private_Lake_Config_Package_0__Lake_OpaquePostUpdateHook_unsafeMk___boxed), 2, 1);
lean_closure_set(v___x_471_, 0, v_name_470_);
return v___x_471_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Package_0__Lake_OpaquePostUpdateHook_unsafeGet___redArg(lean_object* v_a_472_){
_start:
{
lean_inc(v_a_472_);
return v_a_472_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Package_0__Lake_OpaquePostUpdateHook_unsafeGet___redArg___boxed(lean_object* v_a_473_){
_start:
{
lean_object* v_res_474_; 
v_res_474_ = l___private_Lake_Config_Package_0__Lake_OpaquePostUpdateHook_unsafeGet___redArg(v_a_473_);
lean_dec(v_a_473_);
return v_res_474_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Package_0__Lake_OpaquePostUpdateHook_unsafeGet(lean_object* v_name_475_, lean_object* v_a_476_){
_start:
{
lean_inc(v_a_476_);
return v_a_476_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Package_0__Lake_OpaquePostUpdateHook_unsafeGet___boxed(lean_object* v_name_477_, lean_object* v_a_478_){
_start:
{
lean_object* v_res_479_; 
v_res_479_ = l___private_Lake_Config_Package_0__Lake_OpaquePostUpdateHook_unsafeGet(v_name_477_, v_a_478_);
lean_dec(v_a_478_);
lean_dec(v_name_477_);
return v_res_479_;
}
}
LEAN_EXPORT lean_object* l_Lake_OpaquePostUpdateHook_instCoeGet(lean_object* v_name_480_){
_start:
{
lean_object* v___x_481_; 
v___x_481_ = lean_alloc_closure((void*)(l___private_Lake_Config_Package_0__Lake_OpaquePostUpdateHook_unsafeGet___boxed), 2, 1);
lean_closure_set(v___x_481_, 0, v_name_480_);
return v___x_481_;
}
}
LEAN_EXPORT lean_object* l_Lake_OpaquePostUpdateHook_instInhabitedOfPostUpdateHook___redArg(lean_object* v_inst_482_){
_start:
{
lean_inc_ref(v_inst_482_);
return v_inst_482_;
}
}
LEAN_EXPORT lean_object* l_Lake_OpaquePostUpdateHook_instInhabitedOfPostUpdateHook___redArg___boxed(lean_object* v_inst_483_){
_start:
{
lean_object* v_res_484_; 
v_res_484_ = l_Lake_OpaquePostUpdateHook_instInhabitedOfPostUpdateHook___redArg(v_inst_483_);
lean_dec_ref(v_inst_483_);
return v_res_484_;
}
}
LEAN_EXPORT lean_object* l_Lake_OpaquePostUpdateHook_instInhabitedOfPostUpdateHook(lean_object* v_name_485_, lean_object* v_inst_486_){
_start:
{
lean_inc_ref(v_inst_486_);
return v_inst_486_;
}
}
LEAN_EXPORT lean_object* l_Lake_OpaquePostUpdateHook_instInhabitedOfPostUpdateHook___boxed(lean_object* v_name_487_, lean_object* v_inst_488_){
_start:
{
lean_object* v_res_489_; 
v_res_489_ = l_Lake_OpaquePostUpdateHook_instInhabitedOfPostUpdateHook(v_name_487_, v_inst_488_);
lean_dec_ref(v_inst_488_);
lean_dec(v_name_487_);
return v_res_489_;
}
}
LEAN_EXPORT uint8_t l_Lake_Package_isRoot(lean_object* v_self_497_){
_start:
{
lean_object* v_wsIdx_498_; lean_object* v___x_499_; uint8_t v___x_500_; 
v_wsIdx_498_ = lean_ctor_get(v_self_497_, 0);
v___x_499_ = lean_unsigned_to_nat(0u);
v___x_500_ = lean_nat_dec_eq(v_wsIdx_498_, v___x_499_);
return v___x_500_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_isRoot___boxed(lean_object* v_self_501_){
_start:
{
uint8_t v_res_502_; lean_object* v_r_503_; 
v_res_502_ = l_Lake_Package_isRoot(v_self_501_);
lean_dec_ref(v_self_501_);
v_r_503_ = lean_box(v_res_502_);
return v_r_503_;
}
}
LEAN_EXPORT uint8_t l_Lake_Package_bootstrap(lean_object* v_self_504_){
_start:
{
lean_object* v_config_505_; uint8_t v_bootstrap_506_; 
v_config_505_ = lean_ctor_get(v_self_504_, 6);
v_bootstrap_506_ = lean_ctor_get_uint8(v_config_505_, sizeof(void*)*29);
return v_bootstrap_506_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_bootstrap___boxed(lean_object* v_self_507_){
_start:
{
uint8_t v_res_508_; lean_object* v_r_509_; 
v_res_508_ = l_Lake_Package_bootstrap(v_self_507_);
lean_dec_ref(v_self_507_);
v_r_509_ = lean_box(v_res_508_);
return v_r_509_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_id_x3f(lean_object* v_self_510_){
_start:
{
lean_object* v_config_511_; uint8_t v_bootstrap_512_; 
v_config_511_ = lean_ctor_get(v_self_510_, 6);
v_bootstrap_512_ = lean_ctor_get_uint8(v_config_511_, sizeof(void*)*29);
if (v_bootstrap_512_ == 0)
{
lean_object* v_origName_513_; lean_object* v___x_514_; lean_object* v___x_515_; 
v_origName_513_ = lean_ctor_get(v_self_510_, 3);
lean_inc(v_origName_513_);
lean_dec_ref(v_self_510_);
v___x_514_ = l_Lean_Name_toString(v_origName_513_, v_bootstrap_512_);
v___x_515_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_515_, 0, v___x_514_);
return v___x_515_;
}
else
{
lean_object* v___x_516_; 
lean_dec_ref(v_self_510_);
v___x_516_ = lean_box(0);
return v___x_516_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_version(lean_object* v_self_517_){
_start:
{
lean_object* v_config_518_; lean_object* v_version_519_; 
v_config_518_ = lean_ctor_get(v_self_517_, 6);
v_version_519_ = lean_ctor_get(v_config_518_, 17);
lean_inc_ref(v_version_519_);
return v_version_519_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_version___boxed(lean_object* v_self_520_){
_start:
{
lean_object* v_res_521_; 
v_res_521_ = l_Lake_Package_version(v_self_520_);
lean_dec_ref(v_self_520_);
return v_res_521_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_versionTags(lean_object* v_self_522_){
_start:
{
lean_object* v_config_523_; lean_object* v_versionTags_524_; 
v_config_523_ = lean_ctor_get(v_self_522_, 6);
v_versionTags_524_ = lean_ctor_get(v_config_523_, 18);
lean_inc_ref(v_versionTags_524_);
return v_versionTags_524_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_versionTags___boxed(lean_object* v_self_525_){
_start:
{
lean_object* v_res_526_; 
v_res_526_ = l_Lake_Package_versionTags(v_self_525_);
lean_dec_ref(v_self_525_);
return v_res_526_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_description(lean_object* v_self_527_){
_start:
{
lean_object* v_config_528_; lean_object* v_description_529_; 
v_config_528_ = lean_ctor_get(v_self_527_, 6);
v_description_529_ = lean_ctor_get(v_config_528_, 19);
lean_inc_ref(v_description_529_);
return v_description_529_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_description___boxed(lean_object* v_self_530_){
_start:
{
lean_object* v_res_531_; 
v_res_531_ = l_Lake_Package_description(v_self_530_);
lean_dec_ref(v_self_530_);
return v_res_531_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_keywords(lean_object* v_self_532_){
_start:
{
lean_object* v_config_533_; lean_object* v_keywords_534_; 
v_config_533_ = lean_ctor_get(v_self_532_, 6);
v_keywords_534_ = lean_ctor_get(v_config_533_, 20);
lean_inc_ref(v_keywords_534_);
return v_keywords_534_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_keywords___boxed(lean_object* v_self_535_){
_start:
{
lean_object* v_res_536_; 
v_res_536_ = l_Lake_Package_keywords(v_self_535_);
lean_dec_ref(v_self_535_);
return v_res_536_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_homepage(lean_object* v_self_537_){
_start:
{
lean_object* v_config_538_; lean_object* v_homepage_539_; 
v_config_538_ = lean_ctor_get(v_self_537_, 6);
v_homepage_539_ = lean_ctor_get(v_config_538_, 21);
lean_inc_ref(v_homepage_539_);
return v_homepage_539_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_homepage___boxed(lean_object* v_self_540_){
_start:
{
lean_object* v_res_541_; 
v_res_541_ = l_Lake_Package_homepage(v_self_540_);
lean_dec_ref(v_self_540_);
return v_res_541_;
}
}
LEAN_EXPORT uint8_t l_Lake_Package_reservoir(lean_object* v_self_542_){
_start:
{
lean_object* v_config_543_; uint8_t v_reservoir_544_; 
v_config_543_ = lean_ctor_get(v_self_542_, 6);
v_reservoir_544_ = lean_ctor_get_uint8(v_config_543_, sizeof(void*)*29 + 3);
return v_reservoir_544_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_reservoir___boxed(lean_object* v_self_545_){
_start:
{
uint8_t v_res_546_; lean_object* v_r_547_; 
v_res_546_ = l_Lake_Package_reservoir(v_self_545_);
lean_dec_ref(v_self_545_);
v_r_547_ = lean_box(v_res_546_);
return v_r_547_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_license(lean_object* v_self_548_){
_start:
{
lean_object* v_config_549_; lean_object* v_license_550_; 
v_config_549_ = lean_ctor_get(v_self_548_, 6);
v_license_550_ = lean_ctor_get(v_config_549_, 22);
lean_inc_ref(v_license_550_);
return v_license_550_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_license___boxed(lean_object* v_self_551_){
_start:
{
lean_object* v_res_552_; 
v_res_552_ = l_Lake_Package_license(v_self_551_);
lean_dec_ref(v_self_551_);
return v_res_552_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_relLicenseFiles(lean_object* v_self_573_){
_start:
{
lean_object* v_config_574_; lean_object* v_licenseFiles_575_; lean_object* v___f_576_; lean_object* v___x_577_; size_t v_sz_578_; size_t v___x_579_; lean_object* v___x_580_; 
v_config_574_ = lean_ctor_get(v_self_573_, 6);
lean_inc_ref(v_config_574_);
lean_dec_ref(v_self_573_);
v_licenseFiles_575_ = lean_ctor_get(v_config_574_, 23);
lean_inc_ref(v_licenseFiles_575_);
lean_dec_ref(v_config_574_);
v___f_576_ = ((lean_object*)(l_Lake_Package_relLicenseFiles___closed__0));
v___x_577_ = ((lean_object*)(l_Lake_Package_relLicenseFiles___closed__10));
v_sz_578_ = lean_array_size(v_licenseFiles_575_);
v___x_579_ = ((size_t)0ULL);
v___x_580_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_577_, v___f_576_, v_sz_578_, v___x_579_, v_licenseFiles_575_);
return v___x_580_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_licenseFiles___lam__0(lean_object* v_dir_581_, lean_object* v_x_582_){
_start:
{
lean_object* v___x_583_; lean_object* v___x_584_; 
v___x_583_ = l_System_FilePath_normalize(v_x_582_);
v___x_584_ = l_Lake_joinRelative(v_dir_581_, v___x_583_);
return v___x_584_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_licenseFiles(lean_object* v_self_585_){
_start:
{
lean_object* v_config_586_; lean_object* v_dir_587_; lean_object* v_licenseFiles_588_; lean_object* v___f_589_; lean_object* v___f_590_; lean_object* v___x_591_; size_t v_sz_592_; size_t v___x_593_; lean_object* v___x_594_; size_t v_sz_595_; lean_object* v___x_596_; 
v_config_586_ = lean_ctor_get(v_self_585_, 6);
lean_inc_ref(v_config_586_);
v_dir_587_ = lean_ctor_get(v_self_585_, 4);
lean_inc_ref(v_dir_587_);
lean_dec_ref(v_self_585_);
v_licenseFiles_588_ = lean_ctor_get(v_config_586_, 23);
lean_inc_ref(v_licenseFiles_588_);
lean_dec_ref(v_config_586_);
v___f_589_ = ((lean_object*)(l_Lake_Package_relLicenseFiles___closed__0));
v___f_590_ = lean_alloc_closure((void*)(l_Lake_Package_licenseFiles___lam__0), 2, 1);
lean_closure_set(v___f_590_, 0, v_dir_587_);
v___x_591_ = ((lean_object*)(l_Lake_Package_relLicenseFiles___closed__10));
v_sz_592_ = lean_array_size(v_licenseFiles_588_);
v___x_593_ = ((size_t)0ULL);
v___x_594_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_591_, v___f_589_, v_sz_592_, v___x_593_, v_licenseFiles_588_);
v_sz_595_ = lean_array_size(v___x_594_);
v___x_596_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_591_, v___f_590_, v_sz_595_, v___x_593_, v___x_594_);
return v___x_596_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_relReadmeFile(lean_object* v_self_597_){
_start:
{
lean_object* v_config_598_; lean_object* v_readmeFile_599_; lean_object* v___x_600_; 
v_config_598_ = lean_ctor_get(v_self_597_, 6);
lean_inc_ref(v_config_598_);
lean_dec_ref(v_self_597_);
v_readmeFile_599_ = lean_ctor_get(v_config_598_, 24);
lean_inc_ref(v_readmeFile_599_);
lean_dec_ref(v_config_598_);
v___x_600_ = l_System_FilePath_normalize(v_readmeFile_599_);
return v___x_600_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_readmeFile(lean_object* v_self_601_){
_start:
{
lean_object* v_config_602_; lean_object* v_dir_603_; lean_object* v_readmeFile_604_; lean_object* v___x_605_; lean_object* v___x_606_; 
v_config_602_ = lean_ctor_get(v_self_601_, 6);
lean_inc_ref(v_config_602_);
v_dir_603_ = lean_ctor_get(v_self_601_, 4);
lean_inc_ref(v_dir_603_);
lean_dec_ref(v_self_601_);
v_readmeFile_604_ = lean_ctor_get(v_config_602_, 24);
lean_inc_ref(v_readmeFile_604_);
lean_dec_ref(v_config_602_);
v___x_605_ = l_System_FilePath_normalize(v_readmeFile_604_);
v___x_606_ = l_Lake_joinRelative(v_dir_603_, v___x_605_);
return v___x_606_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_relLakeDir___redArg(){
_start:
{
lean_object* v___x_608_; 
v___x_608_ = l_Lake_defaultLakeDir;
return v___x_608_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_relLakeDir___redArg___boxed(lean_object* v___dummy_609_){
_start:
{
lean_object* v_res_610_; 
v_res_610_ = l_Lake_Package_relLakeDir___redArg();
return v_res_610_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_relLakeDir(lean_object* v_x_611_){
_start:
{
lean_object* v___x_612_; 
v___x_612_ = l_Lake_defaultLakeDir;
return v___x_612_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_relLakeDir___boxed(lean_object* v_x_613_){
_start:
{
lean_object* v_res_614_; 
v_res_614_ = l_Lake_Package_relLakeDir(v_x_613_);
lean_dec_ref(v_x_613_);
return v_res_614_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_lakeDir(lean_object* v_self_615_){
_start:
{
lean_object* v_dir_616_; lean_object* v___x_617_; lean_object* v___x_618_; 
v_dir_616_ = lean_ctor_get(v_self_615_, 4);
lean_inc_ref(v_dir_616_);
lean_dec_ref(v_self_615_);
v___x_617_ = l_Lake_defaultLakeDir;
v___x_618_ = l_Lake_joinRelative(v_dir_616_, v___x_617_);
return v___x_618_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_relPkgsDir(lean_object* v_self_619_){
_start:
{
lean_object* v_config_620_; lean_object* v_toWorkspaceConfig_621_; lean_object* v___x_622_; 
v_config_620_ = lean_ctor_get(v_self_619_, 6);
lean_inc_ref(v_config_620_);
lean_dec_ref(v_self_619_);
v_toWorkspaceConfig_621_ = lean_ctor_get(v_config_620_, 0);
lean_inc_ref(v_toWorkspaceConfig_621_);
lean_dec_ref(v_config_620_);
v___x_622_ = l_System_FilePath_normalize(v_toWorkspaceConfig_621_);
return v___x_622_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_pkgsDir(lean_object* v_self_623_){
_start:
{
lean_object* v_config_624_; lean_object* v_dir_625_; lean_object* v_toWorkspaceConfig_626_; lean_object* v___x_627_; lean_object* v___x_628_; 
v_config_624_ = lean_ctor_get(v_self_623_, 6);
lean_inc_ref(v_config_624_);
v_dir_625_ = lean_ctor_get(v_self_623_, 4);
lean_inc_ref(v_dir_625_);
lean_dec_ref(v_self_623_);
v_toWorkspaceConfig_626_ = lean_ctor_get(v_config_624_, 0);
lean_inc_ref(v_toWorkspaceConfig_626_);
lean_dec_ref(v_config_624_);
v___x_627_ = l_System_FilePath_normalize(v_toWorkspaceConfig_626_);
v___x_628_ = l_Lake_joinRelative(v_dir_625_, v___x_627_);
return v___x_628_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_manifestFile(lean_object* v_self_629_){
_start:
{
lean_object* v_dir_630_; lean_object* v_relManifestFile_631_; lean_object* v___x_632_; 
v_dir_630_ = lean_ctor_get(v_self_629_, 4);
lean_inc_ref(v_dir_630_);
v_relManifestFile_631_ = lean_ctor_get(v_self_629_, 9);
lean_inc_ref(v_relManifestFile_631_);
lean_dec_ref(v_self_629_);
v___x_632_ = l_Lake_joinRelative(v_dir_630_, v_relManifestFile_631_);
return v___x_632_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_buildDir(lean_object* v_self_633_){
_start:
{
lean_object* v_config_634_; lean_object* v_dir_635_; lean_object* v_buildDir_636_; lean_object* v___x_637_; lean_object* v___x_638_; 
v_config_634_ = lean_ctor_get(v_self_633_, 6);
lean_inc_ref(v_config_634_);
v_dir_635_ = lean_ctor_get(v_self_633_, 4);
lean_inc_ref(v_dir_635_);
lean_dec_ref(v_self_633_);
v_buildDir_636_ = lean_ctor_get(v_config_634_, 5);
lean_inc_ref(v_buildDir_636_);
lean_dec_ref(v_config_634_);
v___x_637_ = l_System_FilePath_normalize(v_buildDir_636_);
v___x_638_ = l_Lake_joinRelative(v_dir_635_, v___x_637_);
return v___x_638_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_testDriverArgs(lean_object* v_self_639_){
_start:
{
lean_object* v_config_640_; lean_object* v_testDriverArgs_641_; 
v_config_640_ = lean_ctor_get(v_self_639_, 6);
v_testDriverArgs_641_ = lean_ctor_get(v_config_640_, 14);
lean_inc_ref(v_testDriverArgs_641_);
return v_testDriverArgs_641_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_testDriverArgs___boxed(lean_object* v_self_642_){
_start:
{
lean_object* v_res_643_; 
v_res_643_ = l_Lake_Package_testDriverArgs(v_self_642_);
lean_dec_ref(v_self_642_);
return v_res_643_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_lintDriverArgs(lean_object* v_self_644_){
_start:
{
lean_object* v_config_645_; lean_object* v_lintDriverArgs_646_; 
v_config_645_ = lean_ctor_get(v_self_644_, 6);
v_lintDriverArgs_646_ = lean_ctor_get(v_config_645_, 16);
lean_inc_ref(v_lintDriverArgs_646_);
return v_lintDriverArgs_646_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_lintDriverArgs___boxed(lean_object* v_self_647_){
_start:
{
lean_object* v_res_648_; 
v_res_648_ = l_Lake_Package_lintDriverArgs(v_self_647_);
lean_dec_ref(v_self_647_);
return v_res_648_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_extraDepTargets(lean_object* v_self_649_){
_start:
{
lean_object* v_config_650_; lean_object* v_extraDepTargets_651_; 
v_config_650_ = lean_ctor_get(v_self_649_, 6);
v_extraDepTargets_651_ = lean_ctor_get(v_config_650_, 2);
lean_inc_ref(v_extraDepTargets_651_);
return v_extraDepTargets_651_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_extraDepTargets___boxed(lean_object* v_self_652_){
_start:
{
lean_object* v_res_653_; 
v_res_653_ = l_Lake_Package_extraDepTargets(v_self_652_);
lean_dec_ref(v_self_652_);
return v_res_653_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_platformIndependent(lean_object* v_self_654_){
_start:
{
lean_object* v_config_655_; lean_object* v_toLeanConfig_656_; lean_object* v_platformIndependent_657_; 
v_config_655_ = lean_ctor_get(v_self_654_, 6);
v_toLeanConfig_656_ = lean_ctor_get(v_config_655_, 1);
v_platformIndependent_657_ = lean_ctor_get(v_toLeanConfig_656_, 10);
lean_inc(v_platformIndependent_657_);
return v_platformIndependent_657_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_platformIndependent___boxed(lean_object* v_self_658_){
_start:
{
lean_object* v_res_659_; 
v_res_659_ = l_Lake_Package_platformIndependent(v_self_658_);
lean_dec_ref(v_self_658_);
return v_res_659_;
}
}
LEAN_EXPORT uint8_t l_Lake_Package_isPlatformIndependent(lean_object* v_self_666_){
_start:
{
lean_object* v_config_667_; lean_object* v_toLeanConfig_668_; lean_object* v_platformIndependent_669_; lean_object* v___f_670_; lean_object* v___x_671_; uint8_t v___x_672_; 
v_config_667_ = lean_ctor_get(v_self_666_, 6);
lean_inc_ref(v_config_667_);
lean_dec_ref(v_self_666_);
v_toLeanConfig_668_ = lean_ctor_get(v_config_667_, 1);
lean_inc_ref(v_toLeanConfig_668_);
lean_dec_ref(v_config_667_);
v_platformIndependent_669_ = lean_ctor_get(v_toLeanConfig_668_, 10);
lean_inc(v_platformIndependent_669_);
lean_dec_ref(v_toLeanConfig_668_);
v___f_670_ = ((lean_object*)(l_Lake_Package_isPlatformIndependent___closed__1));
v___x_671_ = ((lean_object*)(l_Lake_Package_isPlatformIndependent___closed__2));
v___x_672_ = l_instBEqOption_beq___redArg(v___f_670_, v_platformIndependent_669_, v___x_671_);
return v___x_672_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_isPlatformIndependent___boxed(lean_object* v_self_673_){
_start:
{
uint8_t v_res_674_; lean_object* v_r_675_; 
v_res_674_ = l_Lake_Package_isPlatformIndependent(v_self_673_);
v_r_675_ = lean_box(v_res_674_);
return v_r_675_;
}
}
LEAN_EXPORT uint8_t l_Lake_Package_fixedToolchain(lean_object* v_self_676_){
_start:
{
lean_object* v_config_677_; uint8_t v_fixedToolchain_678_; 
v_config_677_ = lean_ctor_get(v_self_676_, 6);
v_fixedToolchain_678_ = lean_ctor_get_uint8(v_config_677_, sizeof(void*)*29 + 6);
return v_fixedToolchain_678_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_fixedToolchain___boxed(lean_object* v_self_679_){
_start:
{
uint8_t v_res_680_; lean_object* v_r_681_; 
v_res_680_ = l_Lake_Package_fixedToolchain(v_self_679_);
lean_dec_ref(v_self_679_);
v_r_681_ = lean_box(v_res_680_);
return v_r_681_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_releaseRepo_x3f(lean_object* v_self_682_){
_start:
{
lean_object* v_config_683_; lean_object* v_releaseRepo_684_; 
v_config_683_ = lean_ctor_get(v_self_682_, 6);
v_releaseRepo_684_ = lean_ctor_get(v_config_683_, 10);
lean_inc(v_releaseRepo_684_);
return v_releaseRepo_684_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_releaseRepo_x3f___boxed(lean_object* v_self_685_){
_start:
{
lean_object* v_res_686_; 
v_res_686_ = l_Lake_Package_releaseRepo_x3f(v_self_685_);
lean_dec_ref(v_self_685_);
return v_res_686_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_remoteUrl_x3f(lean_object* v_self_687_){
_start:
{
lean_object* v_remoteUrl_688_; lean_object* v___x_689_; lean_object* v___x_690_; uint8_t v___x_691_; 
v_remoteUrl_688_ = lean_ctor_get(v_self_687_, 11);
v___x_689_ = lean_string_utf8_byte_size(v_remoteUrl_688_);
v___x_690_ = lean_unsigned_to_nat(0u);
v___x_691_ = lean_nat_dec_eq(v___x_689_, v___x_690_);
if (v___x_691_ == 0)
{
lean_object* v___x_692_; 
lean_inc_ref(v_remoteUrl_688_);
v___x_692_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_692_, 0, v_remoteUrl_688_);
return v___x_692_;
}
else
{
lean_object* v___x_693_; 
v___x_693_ = lean_box(0);
return v___x_693_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_remoteUrl_x3f___boxed(lean_object* v_self_694_){
_start:
{
lean_object* v_res_695_; 
v_res_695_ = l_Lake_Package_remoteUrl_x3f(v_self_694_);
lean_dec_ref(v_self_694_);
return v_res_695_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_buildArchiveFile(lean_object* v_self_696_){
_start:
{
lean_object* v_dir_697_; lean_object* v_buildArchive_698_; lean_object* v___x_699_; lean_object* v___x_700_; lean_object* v___x_701_; 
v_dir_697_ = lean_ctor_get(v_self_696_, 4);
lean_inc_ref(v_dir_697_);
v_buildArchive_698_ = lean_ctor_get(v_self_696_, 22);
lean_inc_ref(v_buildArchive_698_);
lean_dec_ref(v_self_696_);
v___x_699_ = l_Lake_defaultLakeDir;
v___x_700_ = l_Lake_joinRelative(v_dir_697_, v___x_699_);
v___x_701_ = l_Lake_joinRelative(v___x_700_, v_buildArchive_698_);
return v___x_701_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_barrelFile(lean_object* v_self_703_){
_start:
{
lean_object* v_dir_704_; lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___x_707_; lean_object* v___x_708_; 
v_dir_704_ = lean_ctor_get(v_self_703_, 4);
lean_inc_ref(v_dir_704_);
lean_dec_ref(v_self_703_);
v___x_705_ = l_Lake_defaultLakeDir;
v___x_706_ = l_Lake_joinRelative(v_dir_704_, v___x_705_);
v___x_707_ = ((lean_object*)(l_Lake_Package_barrelFile___closed__0));
v___x_708_ = l_Lake_joinRelative(v___x_706_, v___x_707_);
return v___x_708_;
}
}
LEAN_EXPORT uint8_t l_Lake_Package_preferReleaseBuild(lean_object* v_self_709_){
_start:
{
lean_object* v_config_710_; uint8_t v_preferReleaseBuild_711_; 
v_config_710_ = lean_ctor_get(v_self_709_, 6);
v_preferReleaseBuild_711_ = lean_ctor_get_uint8(v_config_710_, sizeof(void*)*29 + 2);
return v_preferReleaseBuild_711_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_preferReleaseBuild___boxed(lean_object* v_self_712_){
_start:
{
uint8_t v_res_713_; lean_object* v_r_714_; 
v_res_713_ = l_Lake_Package_preferReleaseBuild(v_self_712_);
lean_dec_ref(v_self_712_);
v_r_714_ = lean_box(v_res_713_);
return v_r_714_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_downloadCacheService_x3f(lean_object* v_self_715_){
_start:
{
lean_object* v_config_716_; lean_object* v_downloadCacheService_x3f_717_; 
v_config_716_ = lean_ctor_get(v_self_715_, 6);
lean_inc_ref(v_config_716_);
lean_dec_ref(v_self_715_);
v_downloadCacheService_x3f_717_ = lean_ctor_get(v_config_716_, 12);
lean_inc(v_downloadCacheService_x3f_717_);
lean_dec_ref(v_config_716_);
if (!lean_is_scalar(v_downloadCacheService_x3f_717_))
{
lean_object* v_val_719_; lean_object* v___x_721_; uint8_t v_isShared_722_; uint8_t v_isSharedCheck_726_; 
v_val_719_ = lean_ctor_get(v_downloadCacheService_x3f_717_, 0);
v_isSharedCheck_726_ = !lean_is_exclusive(v_downloadCacheService_x3f_717_);
if (v_isSharedCheck_726_ == 0)
{
v___x_721_ = v_downloadCacheService_x3f_717_;
v_isShared_722_ = v_isSharedCheck_726_;
goto v_resetjp_720_;
}
else
{
lean_inc(v_val_719_);
lean_dec(v_downloadCacheService_x3f_717_);
v___x_721_ = lean_box(0);
v_isShared_722_ = v_isSharedCheck_726_;
goto v_resetjp_720_;
}
v_resetjp_720_:
{
lean_object* v___x_724_; 
if (v_isShared_722_ == 0)
{
v___x_724_ = v___x_721_;
goto v_reusejp_723_;
}
else
{
lean_object* v_reuseFailAlloc_725_; 
v_reuseFailAlloc_725_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_725_, 0, v_val_719_);
v___x_724_ = v_reuseFailAlloc_725_;
goto v_reusejp_723_;
}
v_reusejp_723_:
{
return v___x_724_;
}
}
}
else
{
lean_object* v___x_718_; 
v___x_718_ = lean_box(0);
return v___x_718_;
}
}
}
LEAN_EXPORT uint8_t l_Lake_Package_precompileModules(lean_object* v_self_727_){
_start:
{
lean_object* v_config_728_; uint8_t v_precompileModules_729_; 
v_config_728_ = lean_ctor_get(v_self_727_, 6);
v_precompileModules_729_ = lean_ctor_get_uint8(v_config_728_, sizeof(void*)*29 + 1);
return v_precompileModules_729_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_precompileModules___boxed(lean_object* v_self_730_){
_start:
{
uint8_t v_res_731_; lean_object* v_r_732_; 
v_res_731_ = l_Lake_Package_precompileModules(v_self_730_);
lean_dec_ref(v_self_730_);
v_r_732_ = lean_box(v_res_731_);
return v_r_732_;
}
}
LEAN_EXPORT uint8_t l_Lake_Package_precompileImports(lean_object* v_self_733_){
_start:
{
lean_object* v_config_734_; lean_object* v_toLeanConfig_735_; uint8_t v_precompileImports_736_; 
v_config_734_ = lean_ctor_get(v_self_733_, 6);
v_toLeanConfig_735_ = lean_ctor_get(v_config_734_, 1);
v_precompileImports_736_ = lean_ctor_get_uint8(v_toLeanConfig_735_, sizeof(void*)*13 + 2);
return v_precompileImports_736_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_precompileImports___boxed(lean_object* v_self_737_){
_start:
{
uint8_t v_res_738_; lean_object* v_r_739_; 
v_res_738_ = l_Lake_Package_precompileImports(v_self_737_);
lean_dec_ref(v_self_737_);
v_r_739_ = lean_box(v_res_738_);
return v_r_739_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_moreGlobalServerArgs(lean_object* v_self_740_){
_start:
{
lean_object* v_config_741_; lean_object* v_moreGlobalServerArgs_742_; 
v_config_741_ = lean_ctor_get(v_self_740_, 6);
v_moreGlobalServerArgs_742_ = lean_ctor_get(v_config_741_, 3);
lean_inc_ref(v_moreGlobalServerArgs_742_);
return v_moreGlobalServerArgs_742_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_moreGlobalServerArgs___boxed(lean_object* v_self_743_){
_start:
{
lean_object* v_res_744_; 
v_res_744_ = l_Lake_Package_moreGlobalServerArgs(v_self_743_);
lean_dec_ref(v_self_743_);
return v_res_744_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_moreServerOptions(lean_object* v_self_745_){
_start:
{
lean_object* v_config_746_; lean_object* v_toLeanConfig_747_; lean_object* v_leanOptions_748_; lean_object* v_moreServerOptions_749_; lean_object* v___x_750_; lean_object* v___x_751_; 
v_config_746_ = lean_ctor_get(v_self_745_, 6);
v_toLeanConfig_747_ = lean_ctor_get(v_config_746_, 1);
v_leanOptions_748_ = lean_ctor_get(v_toLeanConfig_747_, 0);
v_moreServerOptions_749_ = lean_ctor_get(v_toLeanConfig_747_, 4);
v___x_750_ = l_Lean_LeanOptions_ofArray(v_leanOptions_748_);
v___x_751_ = l_Lean_LeanOptions_appendArray(v___x_750_, v_moreServerOptions_749_);
return v___x_751_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_moreServerOptions___boxed(lean_object* v_self_752_){
_start:
{
lean_object* v_res_753_; 
v_res_753_ = l_Lake_Package_moreServerOptions(v_self_752_);
lean_dec_ref(v_self_752_);
return v_res_753_;
}
}
LEAN_EXPORT uint8_t l_Lake_Package_buildType(lean_object* v_self_754_){
_start:
{
lean_object* v_config_755_; lean_object* v_toLeanConfig_756_; uint8_t v_buildType_757_; 
v_config_755_ = lean_ctor_get(v_self_754_, 6);
v_toLeanConfig_756_ = lean_ctor_get(v_config_755_, 1);
v_buildType_757_ = lean_ctor_get_uint8(v_toLeanConfig_756_, sizeof(void*)*13);
return v_buildType_757_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_buildType___boxed(lean_object* v_self_758_){
_start:
{
uint8_t v_res_759_; lean_object* v_r_760_; 
v_res_759_ = l_Lake_Package_buildType(v_self_758_);
lean_dec_ref(v_self_758_);
v_r_760_ = lean_box(v_res_759_);
return v_r_760_;
}
}
LEAN_EXPORT uint8_t l_Lake_Package_backend(lean_object* v_self_761_){
_start:
{
lean_object* v_config_762_; lean_object* v_toLeanConfig_763_; uint8_t v_backend_764_; 
v_config_762_ = lean_ctor_get(v_self_761_, 6);
v_toLeanConfig_763_ = lean_ctor_get(v_config_762_, 1);
v_backend_764_ = lean_ctor_get_uint8(v_toLeanConfig_763_, sizeof(void*)*13 + 1);
return v_backend_764_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_backend___boxed(lean_object* v_self_765_){
_start:
{
uint8_t v_res_766_; lean_object* v_r_767_; 
v_res_766_ = l_Lake_Package_backend(v_self_765_);
lean_dec_ref(v_self_765_);
v_r_767_ = lean_box(v_res_766_);
return v_r_767_;
}
}
LEAN_EXPORT uint8_t l_Lake_Package_allowImportAll(lean_object* v_self_768_){
_start:
{
lean_object* v_config_769_; uint8_t v_allowImportAll_770_; 
v_config_769_ = lean_ctor_get(v_self_768_, 6);
v_allowImportAll_770_ = lean_ctor_get_uint8(v_config_769_, sizeof(void*)*29 + 5);
return v_allowImportAll_770_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_allowImportAll___boxed(lean_object* v_self_771_){
_start:
{
uint8_t v_res_772_; lean_object* v_r_773_; 
v_res_772_ = l_Lake_Package_allowImportAll(v_self_771_);
lean_dec_ref(v_self_771_);
v_r_773_ = lean_box(v_res_772_);
return v_r_773_;
}
}
LEAN_EXPORT uint8_t l_Lake_Package_requiresModuleSystem(lean_object* v_self_774_){
_start:
{
lean_object* v_config_775_; lean_object* v_toLeanConfig_776_; uint8_t v_requiresModuleSystem_777_; 
v_config_775_ = lean_ctor_get(v_self_774_, 6);
v_toLeanConfig_776_ = lean_ctor_get(v_config_775_, 1);
v_requiresModuleSystem_777_ = lean_ctor_get_uint8(v_toLeanConfig_776_, sizeof(void*)*13 + 3);
return v_requiresModuleSystem_777_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_requiresModuleSystem___boxed(lean_object* v_self_778_){
_start:
{
uint8_t v_res_779_; lean_object* v_r_780_; 
v_res_779_ = l_Lake_Package_requiresModuleSystem(v_self_778_);
lean_dec_ref(v_self_778_);
v_r_780_ = lean_box(v_res_779_);
return v_r_780_;
}
}
LEAN_EXPORT uint8_t l_Lake_Package_allowNonModules(lean_object* v_self_781_){
_start:
{
lean_object* v_config_782_; lean_object* v_toLeanConfig_783_; uint8_t v_allowNonModules_784_; 
v_config_782_ = lean_ctor_get(v_self_781_, 6);
v_toLeanConfig_783_ = lean_ctor_get(v_config_782_, 1);
v_allowNonModules_784_ = lean_ctor_get_uint8(v_toLeanConfig_783_, sizeof(void*)*13 + 4);
return v_allowNonModules_784_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_allowNonModules___boxed(lean_object* v_self_785_){
_start:
{
uint8_t v_res_786_; lean_object* v_r_787_; 
v_res_786_ = l_Lake_Package_allowNonModules(v_self_785_);
lean_dec_ref(v_self_785_);
v_r_787_ = lean_box(v_res_786_);
return v_r_787_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_dynlibs(lean_object* v_self_788_){
_start:
{
lean_object* v_config_789_; lean_object* v_toLeanConfig_790_; lean_object* v_dynlibs_791_; 
v_config_789_ = lean_ctor_get(v_self_788_, 6);
v_toLeanConfig_790_ = lean_ctor_get(v_config_789_, 1);
v_dynlibs_791_ = lean_ctor_get(v_toLeanConfig_790_, 11);
lean_inc_ref(v_dynlibs_791_);
return v_dynlibs_791_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_dynlibs___boxed(lean_object* v_self_792_){
_start:
{
lean_object* v_res_793_; 
v_res_793_ = l_Lake_Package_dynlibs(v_self_792_);
lean_dec_ref(v_self_792_);
return v_res_793_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_plugins(lean_object* v_self_794_){
_start:
{
lean_object* v_config_795_; lean_object* v_toLeanConfig_796_; lean_object* v_plugins_797_; 
v_config_795_ = lean_ctor_get(v_self_794_, 6);
v_toLeanConfig_796_ = lean_ctor_get(v_config_795_, 1);
v_plugins_797_ = lean_ctor_get(v_toLeanConfig_796_, 12);
lean_inc_ref(v_plugins_797_);
return v_plugins_797_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_plugins___boxed(lean_object* v_self_798_){
_start:
{
lean_object* v_res_799_; 
v_res_799_ = l_Lake_Package_plugins(v_self_798_);
lean_dec_ref(v_self_798_);
return v_res_799_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_leanOptions(lean_object* v_self_800_){
_start:
{
lean_object* v_config_801_; lean_object* v_toLeanConfig_802_; lean_object* v_leanOptions_803_; lean_object* v___x_804_; 
v_config_801_ = lean_ctor_get(v_self_800_, 6);
v_toLeanConfig_802_ = lean_ctor_get(v_config_801_, 1);
v_leanOptions_803_ = lean_ctor_get(v_toLeanConfig_802_, 0);
v___x_804_ = l_Lean_LeanOptions_ofArray(v_leanOptions_803_);
return v___x_804_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_leanOptions___boxed(lean_object* v_self_805_){
_start:
{
lean_object* v_res_806_; 
v_res_806_ = l_Lake_Package_leanOptions(v_self_805_);
lean_dec_ref(v_self_805_);
return v_res_806_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_moreLeanArgs(lean_object* v_self_807_){
_start:
{
lean_object* v_config_808_; lean_object* v_toLeanConfig_809_; lean_object* v_moreLeanArgs_810_; 
v_config_808_ = lean_ctor_get(v_self_807_, 6);
v_toLeanConfig_809_ = lean_ctor_get(v_config_808_, 1);
v_moreLeanArgs_810_ = lean_ctor_get(v_toLeanConfig_809_, 1);
lean_inc_ref(v_moreLeanArgs_810_);
return v_moreLeanArgs_810_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_moreLeanArgs___boxed(lean_object* v_self_811_){
_start:
{
lean_object* v_res_812_; 
v_res_812_ = l_Lake_Package_moreLeanArgs(v_self_811_);
lean_dec_ref(v_self_811_);
return v_res_812_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_weakLeanArgs(lean_object* v_self_813_){
_start:
{
lean_object* v_config_814_; lean_object* v_toLeanConfig_815_; lean_object* v_weakLeanArgs_816_; 
v_config_814_ = lean_ctor_get(v_self_813_, 6);
v_toLeanConfig_815_ = lean_ctor_get(v_config_814_, 1);
v_weakLeanArgs_816_ = lean_ctor_get(v_toLeanConfig_815_, 2);
lean_inc_ref(v_weakLeanArgs_816_);
return v_weakLeanArgs_816_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_weakLeanArgs___boxed(lean_object* v_self_817_){
_start:
{
lean_object* v_res_818_; 
v_res_818_ = l_Lake_Package_weakLeanArgs(v_self_817_);
lean_dec_ref(v_self_817_);
return v_res_818_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_moreLeancArgs(lean_object* v_self_819_){
_start:
{
lean_object* v_config_820_; lean_object* v_toLeanConfig_821_; lean_object* v_moreLeancArgs_822_; 
v_config_820_ = lean_ctor_get(v_self_819_, 6);
v_toLeanConfig_821_ = lean_ctor_get(v_config_820_, 1);
v_moreLeancArgs_822_ = lean_ctor_get(v_toLeanConfig_821_, 3);
lean_inc_ref(v_moreLeancArgs_822_);
return v_moreLeancArgs_822_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_moreLeancArgs___boxed(lean_object* v_self_823_){
_start:
{
lean_object* v_res_824_; 
v_res_824_ = l_Lake_Package_moreLeancArgs(v_self_823_);
lean_dec_ref(v_self_823_);
return v_res_824_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_weakLeancArgs(lean_object* v_self_825_){
_start:
{
lean_object* v_config_826_; lean_object* v_toLeanConfig_827_; lean_object* v_weakLeancArgs_828_; 
v_config_826_ = lean_ctor_get(v_self_825_, 6);
v_toLeanConfig_827_ = lean_ctor_get(v_config_826_, 1);
v_weakLeancArgs_828_ = lean_ctor_get(v_toLeanConfig_827_, 5);
lean_inc_ref(v_weakLeancArgs_828_);
return v_weakLeancArgs_828_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_weakLeancArgs___boxed(lean_object* v_self_829_){
_start:
{
lean_object* v_res_830_; 
v_res_830_ = l_Lake_Package_weakLeancArgs(v_self_829_);
lean_dec_ref(v_self_829_);
return v_res_830_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_moreLinkObjs(lean_object* v_self_831_){
_start:
{
lean_object* v_config_832_; lean_object* v_toLeanConfig_833_; lean_object* v_moreLinkObjs_834_; 
v_config_832_ = lean_ctor_get(v_self_831_, 6);
v_toLeanConfig_833_ = lean_ctor_get(v_config_832_, 1);
v_moreLinkObjs_834_ = lean_ctor_get(v_toLeanConfig_833_, 6);
lean_inc_ref(v_moreLinkObjs_834_);
return v_moreLinkObjs_834_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_moreLinkObjs___boxed(lean_object* v_self_835_){
_start:
{
lean_object* v_res_836_; 
v_res_836_ = l_Lake_Package_moreLinkObjs(v_self_835_);
lean_dec_ref(v_self_835_);
return v_res_836_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_moreLinkLibs(lean_object* v_self_837_){
_start:
{
lean_object* v_config_838_; lean_object* v_toLeanConfig_839_; lean_object* v_moreLinkLibs_840_; 
v_config_838_ = lean_ctor_get(v_self_837_, 6);
v_toLeanConfig_839_ = lean_ctor_get(v_config_838_, 1);
v_moreLinkLibs_840_ = lean_ctor_get(v_toLeanConfig_839_, 7);
lean_inc_ref(v_moreLinkLibs_840_);
return v_moreLinkLibs_840_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_moreLinkLibs___boxed(lean_object* v_self_841_){
_start:
{
lean_object* v_res_842_; 
v_res_842_ = l_Lake_Package_moreLinkLibs(v_self_841_);
lean_dec_ref(v_self_841_);
return v_res_842_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_moreLinkArgs(lean_object* v_self_843_){
_start:
{
lean_object* v_config_844_; lean_object* v_toLeanConfig_845_; lean_object* v_moreLinkArgs_846_; 
v_config_844_ = lean_ctor_get(v_self_843_, 6);
v_toLeanConfig_845_ = lean_ctor_get(v_config_844_, 1);
v_moreLinkArgs_846_ = lean_ctor_get(v_toLeanConfig_845_, 8);
lean_inc_ref(v_moreLinkArgs_846_);
return v_moreLinkArgs_846_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_moreLinkArgs___boxed(lean_object* v_self_847_){
_start:
{
lean_object* v_res_848_; 
v_res_848_ = l_Lake_Package_moreLinkArgs(v_self_847_);
lean_dec_ref(v_self_847_);
return v_res_848_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_weakLinkArgs(lean_object* v_self_849_){
_start:
{
lean_object* v_config_850_; lean_object* v_toLeanConfig_851_; lean_object* v_weakLinkArgs_852_; 
v_config_850_ = lean_ctor_get(v_self_849_, 6);
v_toLeanConfig_851_ = lean_ctor_get(v_config_850_, 1);
v_weakLinkArgs_852_ = lean_ctor_get(v_toLeanConfig_851_, 9);
lean_inc_ref(v_weakLinkArgs_852_);
return v_weakLinkArgs_852_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_weakLinkArgs___boxed(lean_object* v_self_853_){
_start:
{
lean_object* v_res_854_; 
v_res_854_ = l_Lake_Package_weakLinkArgs(v_self_853_);
lean_dec_ref(v_self_853_);
return v_res_854_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_srcDir(lean_object* v_self_855_){
_start:
{
lean_object* v_config_856_; lean_object* v_dir_857_; lean_object* v_srcDir_858_; lean_object* v___x_859_; lean_object* v___x_860_; 
v_config_856_ = lean_ctor_get(v_self_855_, 6);
lean_inc_ref(v_config_856_);
v_dir_857_ = lean_ctor_get(v_self_855_, 4);
lean_inc_ref(v_dir_857_);
lean_dec_ref(v_self_855_);
v_srcDir_858_ = lean_ctor_get(v_config_856_, 4);
lean_inc_ref(v_srcDir_858_);
lean_dec_ref(v_config_856_);
v___x_859_ = l_System_FilePath_normalize(v_srcDir_858_);
v___x_860_ = l_Lake_joinRelative(v_dir_857_, v___x_859_);
return v___x_860_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_rootDir(lean_object* v_self_861_){
_start:
{
lean_object* v_config_862_; lean_object* v_dir_863_; lean_object* v_srcDir_864_; lean_object* v___x_865_; lean_object* v___x_866_; 
v_config_862_ = lean_ctor_get(v_self_861_, 6);
lean_inc_ref(v_config_862_);
v_dir_863_ = lean_ctor_get(v_self_861_, 4);
lean_inc_ref(v_dir_863_);
lean_dec_ref(v_self_861_);
v_srcDir_864_ = lean_ctor_get(v_config_862_, 4);
lean_inc_ref(v_srcDir_864_);
lean_dec_ref(v_config_862_);
v___x_865_ = l_System_FilePath_normalize(v_srcDir_864_);
v___x_866_ = l_Lake_joinRelative(v_dir_863_, v___x_865_);
return v___x_866_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_leanLibDir(lean_object* v_self_867_){
_start:
{
lean_object* v_config_868_; lean_object* v_dir_869_; lean_object* v_buildDir_870_; lean_object* v_leanLibDir_871_; lean_object* v___x_872_; lean_object* v___x_873_; lean_object* v___x_874_; lean_object* v___x_875_; 
v_config_868_ = lean_ctor_get(v_self_867_, 6);
lean_inc_ref(v_config_868_);
v_dir_869_ = lean_ctor_get(v_self_867_, 4);
lean_inc_ref(v_dir_869_);
lean_dec_ref(v_self_867_);
v_buildDir_870_ = lean_ctor_get(v_config_868_, 5);
lean_inc_ref(v_buildDir_870_);
v_leanLibDir_871_ = lean_ctor_get(v_config_868_, 6);
lean_inc_ref(v_leanLibDir_871_);
lean_dec_ref(v_config_868_);
v___x_872_ = l_System_FilePath_normalize(v_buildDir_870_);
v___x_873_ = l_Lake_joinRelative(v_dir_869_, v___x_872_);
v___x_874_ = l_System_FilePath_normalize(v_leanLibDir_871_);
v___x_875_ = l_Lake_joinRelative(v___x_873_, v___x_874_);
return v___x_875_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_bootstrapIncludeDir(lean_object* v_self_877_){
_start:
{
lean_object* v_config_878_; lean_object* v_dir_879_; lean_object* v_buildDir_880_; lean_object* v___x_881_; lean_object* v___x_882_; lean_object* v___x_883_; lean_object* v___x_884_; 
v_config_878_ = lean_ctor_get(v_self_877_, 6);
lean_inc_ref(v_config_878_);
v_dir_879_ = lean_ctor_get(v_self_877_, 4);
lean_inc_ref(v_dir_879_);
lean_dec_ref(v_self_877_);
v_buildDir_880_ = lean_ctor_get(v_config_878_, 5);
lean_inc_ref(v_buildDir_880_);
lean_dec_ref(v_config_878_);
v___x_881_ = l_System_FilePath_normalize(v_buildDir_880_);
v___x_882_ = l_Lake_joinRelative(v_dir_879_, v___x_881_);
v___x_883_ = ((lean_object*)(l_Lake_Package_bootstrapIncludeDir___closed__0));
v___x_884_ = l_Lake_joinRelative(v___x_882_, v___x_883_);
return v___x_884_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_staticLibDir(lean_object* v_self_885_){
_start:
{
lean_object* v_config_886_; lean_object* v_dir_887_; lean_object* v_buildDir_888_; lean_object* v_nativeLibDir_889_; lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___x_893_; 
v_config_886_ = lean_ctor_get(v_self_885_, 6);
lean_inc_ref(v_config_886_);
v_dir_887_ = lean_ctor_get(v_self_885_, 4);
lean_inc_ref(v_dir_887_);
lean_dec_ref(v_self_885_);
v_buildDir_888_ = lean_ctor_get(v_config_886_, 5);
lean_inc_ref(v_buildDir_888_);
v_nativeLibDir_889_ = lean_ctor_get(v_config_886_, 7);
lean_inc_ref(v_nativeLibDir_889_);
lean_dec_ref(v_config_886_);
v___x_890_ = l_System_FilePath_normalize(v_buildDir_888_);
v___x_891_ = l_Lake_joinRelative(v_dir_887_, v___x_890_);
v___x_892_ = l_System_FilePath_normalize(v_nativeLibDir_889_);
v___x_893_ = l_Lake_joinRelative(v___x_891_, v___x_892_);
return v___x_893_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_sharedLibDir(lean_object* v_self_894_){
_start:
{
lean_object* v_config_895_; lean_object* v_dir_896_; lean_object* v_buildDir_897_; lean_object* v_nativeLibDir_898_; lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v___x_902_; 
v_config_895_ = lean_ctor_get(v_self_894_, 6);
lean_inc_ref(v_config_895_);
v_dir_896_ = lean_ctor_get(v_self_894_, 4);
lean_inc_ref(v_dir_896_);
lean_dec_ref(v_self_894_);
v_buildDir_897_ = lean_ctor_get(v_config_895_, 5);
lean_inc_ref(v_buildDir_897_);
v_nativeLibDir_898_ = lean_ctor_get(v_config_895_, 7);
lean_inc_ref(v_nativeLibDir_898_);
lean_dec_ref(v_config_895_);
v___x_899_ = l_System_FilePath_normalize(v_buildDir_897_);
v___x_900_ = l_Lake_joinRelative(v_dir_896_, v___x_899_);
v___x_901_ = l_System_FilePath_normalize(v_nativeLibDir_898_);
v___x_902_ = l_Lake_joinRelative(v___x_900_, v___x_901_);
return v___x_902_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_binDir(lean_object* v_self_903_){
_start:
{
lean_object* v_config_904_; lean_object* v_dir_905_; lean_object* v_buildDir_906_; lean_object* v_binDir_907_; lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; lean_object* v___x_911_; 
v_config_904_ = lean_ctor_get(v_self_903_, 6);
lean_inc_ref(v_config_904_);
v_dir_905_ = lean_ctor_get(v_self_903_, 4);
lean_inc_ref(v_dir_905_);
lean_dec_ref(v_self_903_);
v_buildDir_906_ = lean_ctor_get(v_config_904_, 5);
lean_inc_ref(v_buildDir_906_);
v_binDir_907_ = lean_ctor_get(v_config_904_, 8);
lean_inc_ref(v_binDir_907_);
lean_dec_ref(v_config_904_);
v___x_908_ = l_System_FilePath_normalize(v_buildDir_906_);
v___x_909_ = l_Lake_joinRelative(v_dir_905_, v___x_908_);
v___x_910_ = l_System_FilePath_normalize(v_binDir_907_);
v___x_911_ = l_Lake_joinRelative(v___x_909_, v___x_910_);
return v___x_911_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_irDir(lean_object* v_self_912_){
_start:
{
lean_object* v_config_913_; lean_object* v_dir_914_; lean_object* v_buildDir_915_; lean_object* v_irDir_916_; lean_object* v___x_917_; lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v___x_920_; 
v_config_913_ = lean_ctor_get(v_self_912_, 6);
lean_inc_ref(v_config_913_);
v_dir_914_ = lean_ctor_get(v_self_912_, 4);
lean_inc_ref(v_dir_914_);
lean_dec_ref(v_self_912_);
v_buildDir_915_ = lean_ctor_get(v_config_913_, 5);
lean_inc_ref(v_buildDir_915_);
v_irDir_916_ = lean_ctor_get(v_config_913_, 9);
lean_inc_ref(v_irDir_916_);
lean_dec_ref(v_config_913_);
v___x_917_ = l_System_FilePath_normalize(v_buildDir_915_);
v___x_918_ = l_Lake_joinRelative(v_dir_914_, v___x_917_);
v___x_919_ = l_System_FilePath_normalize(v_irDir_916_);
v___x_920_ = l_Lake_joinRelative(v___x_918_, v___x_919_);
return v___x_920_;
}
}
LEAN_EXPORT uint8_t l_Lake_Package_libPrefixOnWindows(lean_object* v_self_921_){
_start:
{
lean_object* v_config_922_; uint8_t v_libPrefixOnWindows_923_; 
v_config_922_ = lean_ctor_get(v_self_921_, 6);
v_libPrefixOnWindows_923_ = lean_ctor_get_uint8(v_config_922_, sizeof(void*)*29 + 4);
return v_libPrefixOnWindows_923_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_libPrefixOnWindows___boxed(lean_object* v_self_924_){
_start:
{
uint8_t v_res_925_; lean_object* v_r_926_; 
v_res_925_ = l_Lake_Package_libPrefixOnWindows(v_self_924_);
lean_dec_ref(v_self_924_);
v_r_926_ = lean_box(v_res_925_);
return v_r_926_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_enableArtifactCache_x3f(lean_object* v_self_927_){
_start:
{
lean_object* v_config_928_; lean_object* v_enableArtifactCache_x3f_929_; 
v_config_928_ = lean_ctor_get(v_self_927_, 6);
v_enableArtifactCache_x3f_929_ = lean_ctor_get(v_config_928_, 25);
lean_inc(v_enableArtifactCache_x3f_929_);
return v_enableArtifactCache_x3f_929_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_enableArtifactCache_x3f___boxed(lean_object* v_self_930_){
_start:
{
lean_object* v_res_931_; 
v_res_931_ = l_Lake_Package_enableArtifactCache_x3f(v_self_930_);
lean_dec_ref(v_self_930_);
return v_res_931_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_restoreAllArtifacts_x3f(lean_object* v_self_932_){
_start:
{
lean_object* v_config_933_; lean_object* v_restoreAllArtifacts_x3f_934_; 
v_config_933_ = lean_ctor_get(v_self_932_, 6);
v_restoreAllArtifacts_x3f_934_ = lean_ctor_get(v_config_933_, 26);
lean_inc(v_restoreAllArtifacts_x3f_934_);
return v_restoreAllArtifacts_x3f_934_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_restoreAllArtifacts_x3f___boxed(lean_object* v_self_935_){
_start:
{
lean_object* v_res_936_; 
v_res_936_ = l_Lake_Package_restoreAllArtifacts_x3f(v_self_935_);
lean_dec_ref(v_self_935_);
return v_res_936_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_cacheScope(lean_object* v_self_937_){
_start:
{
lean_object* v_baseName_938_; uint8_t v___x_939_; lean_object* v___x_940_; 
v_baseName_938_ = lean_ctor_get(v_self_937_, 1);
lean_inc(v_baseName_938_);
lean_dec_ref(v_self_937_);
v___x_939_ = 0;
v___x_940_ = l_Lean_Name_toString(v_baseName_938_, v___x_939_);
return v___x_940_;
}
}
LEAN_EXPORT lean_object* l_Lake_Internal_cacheToolchain(lean_object* v_pkg_941_, lean_object* v_toolchain_942_){
_start:
{
lean_object* v_config_943_; uint8_t v_fixedToolchain_944_; 
v_config_943_ = lean_ctor_get(v_pkg_941_, 6);
v_fixedToolchain_944_ = lean_ctor_get_uint8(v_config_943_, sizeof(void*)*29 + 6);
if (v_fixedToolchain_944_ == 0)
{
uint8_t v_bootstrap_945_; 
v_bootstrap_945_ = lean_ctor_get_uint8(v_config_943_, sizeof(void*)*29);
if (v_bootstrap_945_ == 0)
{
lean_inc_ref(v_toolchain_942_);
return v_toolchain_942_;
}
else
{
lean_object* v___x_946_; 
v___x_946_ = l_Lake_CacheToolchain_none;
return v___x_946_;
}
}
else
{
lean_object* v___x_947_; 
v___x_947_ = l_Lake_CacheToolchain_none;
return v___x_947_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Internal_cacheToolchain___boxed(lean_object* v_pkg_948_, lean_object* v_toolchain_949_){
_start:
{
lean_object* v_res_950_; 
v_res_950_ = l_Lake_Internal_cacheToolchain(v_pkg_948_, v_toolchain_949_);
lean_dec_ref(v_toolchain_949_);
lean_dec_ref(v_pkg_948_);
return v_res_950_;
}
}
LEAN_EXPORT lean_object* l_Lake_Internal_cachePlatform(lean_object* v_pkg_951_, lean_object* v_platform_952_){
_start:
{
lean_object* v_config_953_; lean_object* v_toLeanConfig_954_; lean_object* v_platformIndependent_955_; lean_object* v___f_956_; lean_object* v___x_957_; uint8_t v___x_958_; 
v_config_953_ = lean_ctor_get(v_pkg_951_, 6);
lean_inc_ref(v_config_953_);
lean_dec_ref(v_pkg_951_);
v_toLeanConfig_954_ = lean_ctor_get(v_config_953_, 1);
lean_inc_ref(v_toLeanConfig_954_);
lean_dec_ref(v_config_953_);
v_platformIndependent_955_ = lean_ctor_get(v_toLeanConfig_954_, 10);
lean_inc(v_platformIndependent_955_);
lean_dec_ref(v_toLeanConfig_954_);
v___f_956_ = ((lean_object*)(l_Lake_Package_isPlatformIndependent___closed__1));
v___x_957_ = ((lean_object*)(l_Lake_Package_isPlatformIndependent___closed__2));
v___x_958_ = l_instBEqOption_beq___redArg(v___f_956_, v_platformIndependent_955_, v___x_957_);
if (v___x_958_ == 0)
{
lean_inc_ref(v_platform_952_);
return v_platform_952_;
}
else
{
lean_object* v___x_959_; 
v___x_959_ = l_Lake_CachePlatform_none;
return v___x_959_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Internal_cachePlatform___boxed(lean_object* v_pkg_960_, lean_object* v_platform_961_){
_start:
{
lean_object* v_res_962_; 
v_res_962_ = l_Lake_Internal_cachePlatform(v_pkg_960_, v_platform_961_);
lean_dec_ref(v_platform_961_);
return v_res_962_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Config_Package_0__Lake_Package_reservoirScope(lean_object* v_self_964_){
_start:
{
lean_object* v_origName_965_; lean_object* v_scope_966_; lean_object* v___x_967_; lean_object* v___x_968_; uint8_t v___x_969_; lean_object* v___x_970_; lean_object* v___x_971_; lean_object* v___x_972_; 
v_origName_965_ = lean_ctor_get(v_self_964_, 3);
lean_inc(v_origName_965_);
v_scope_966_ = lean_ctor_get(v_self_964_, 10);
lean_inc_ref(v_scope_966_);
lean_dec_ref(v_self_964_);
v___x_967_ = ((lean_object*)(l___private_Lake_Config_Package_0__Lake_Package_reservoirScope___closed__0));
v___x_968_ = lean_string_append(v_scope_966_, v___x_967_);
v___x_969_ = 0;
v___x_970_ = l_Lean_Name_toString(v_origName_965_, v___x_969_);
v___x_971_ = lean_string_append(v___x_968_, v___x_970_);
lean_dec_ref(v___x_970_);
v___x_972_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_972_, 0, v___x_971_);
return v___x_972_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_reservoirScope_x3f(lean_object* v_self_973_){
_start:
{
lean_object* v_scope_974_; lean_object* v___x_975_; lean_object* v___x_976_; uint8_t v___x_977_; 
v_scope_974_ = lean_ctor_get(v_self_973_, 10);
v___x_975_ = lean_string_utf8_byte_size(v_scope_974_);
v___x_976_ = lean_unsigned_to_nat(0u);
v___x_977_ = lean_nat_dec_eq(v___x_975_, v___x_976_);
if (v___x_977_ == 0)
{
lean_object* v___x_978_; lean_object* v___x_979_; 
v___x_978_ = l___private_Lake_Config_Package_0__Lake_Package_reservoirScope(v_self_973_);
v___x_979_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_979_, 0, v___x_978_);
return v___x_979_;
}
else
{
lean_object* v___x_980_; 
lean_dec_ref(v_self_973_);
v___x_980_ = lean_box(0);
return v___x_980_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x3f___at___00Lake_Package_findTargetDecl_x3f_spec__0___redArg(lean_object* v_t_981_, lean_object* v_k_982_){
_start:
{
if (!lean_is_scalar(v_t_981_))
{
lean_object* v_k_983_; lean_object* v_v_984_; lean_object* v_l_985_; lean_object* v_r_986_; uint8_t v___x_987_; 
v_k_983_ = lean_ctor_get(v_t_981_, 1);
v_v_984_ = lean_ctor_get(v_t_981_, 2);
v_l_985_ = lean_ctor_get(v_t_981_, 3);
v_r_986_ = lean_ctor_get(v_t_981_, 4);
v___x_987_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_982_, v_k_983_);
switch(v___x_987_)
{
case 0:
{
v_t_981_ = v_l_985_;
goto _start;
}
case 1:
{
lean_object* v___x_989_; 
lean_inc(v_v_984_);
v___x_989_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_989_, 0, v_v_984_);
return v___x_989_;
}
case 2:
{
v_t_981_ = v_r_986_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_991_; 
v___x_991_ = lean_box(0);
return v___x_991_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x3f___at___00Lake_Package_findTargetDecl_x3f_spec__0___redArg___boxed(lean_object* v_t_992_, lean_object* v_k_993_){
_start:
{
lean_object* v_res_994_; 
v_res_994_ = l_Std_DTreeMap_Internal_Impl_get_x3f___at___00Lake_Package_findTargetDecl_x3f_spec__0___redArg(v_t_992_, v_k_993_);
lean_dec(v_k_993_);
lean_dec(v_t_992_);
return v_res_994_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_findTargetDecl_x3f(lean_object* v_name_995_, lean_object* v_self_996_){
_start:
{
lean_object* v_targetDeclMap_997_; lean_object* v___x_998_; 
v_targetDeclMap_997_ = lean_ctor_get(v_self_996_, 16);
v___x_998_ = l_Std_DTreeMap_Internal_Impl_get_x3f___at___00Lake_Package_findTargetDecl_x3f_spec__0___redArg(v_targetDeclMap_997_, v_name_995_);
return v___x_998_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_findTargetDecl_x3f___boxed(lean_object* v_name_999_, lean_object* v_self_1000_){
_start:
{
lean_object* v_res_1001_; 
v_res_1001_ = l_Lake_Package_findTargetDecl_x3f(v_name_999_, v_self_1000_);
lean_dec_ref(v_self_1000_);
lean_dec(v_name_999_);
return v_res_1001_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x3f___at___00Lake_Package_findTargetDecl_x3f_spec__0(lean_object* v_00_u03b2_1002_, lean_object* v_inst_1003_, lean_object* v_t_1004_, lean_object* v_k_1005_){
_start:
{
lean_object* v___x_1006_; 
v___x_1006_ = l_Std_DTreeMap_Internal_Impl_get_x3f___at___00Lake_Package_findTargetDecl_x3f_spec__0___redArg(v_t_1004_, v_k_1005_);
return v___x_1006_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x3f___at___00Lake_Package_findTargetDecl_x3f_spec__0___boxed(lean_object* v_00_u03b2_1007_, lean_object* v_inst_1008_, lean_object* v_t_1009_, lean_object* v_k_1010_){
_start:
{
lean_object* v_res_1011_; 
v_res_1011_ = l_Std_DTreeMap_Internal_Impl_get_x3f___at___00Lake_Package_findTargetDecl_x3f_spec__0(v_00_u03b2_1007_, v_inst_1008_, v_t_1009_, v_k_1010_);
lean_dec(v_k_1010_);
lean_dec(v_t_1009_);
return v_res_1011_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_Package_isLocalModule_spec__0(lean_object* v_mod_1015_, lean_object* v_as_1016_, size_t v_i_1017_, size_t v_stop_1018_){
_start:
{
uint8_t v___x_1023_; 
v___x_1023_ = lean_usize_dec_eq(v_i_1017_, v_stop_1018_);
if (v___x_1023_ == 0)
{
lean_object* v___x_1024_; lean_object* v_kind_1025_; lean_object* v_config_1026_; lean_object* v___x_1027_; uint8_t v___x_1028_; 
v___x_1024_ = lean_array_uget_borrowed(v_as_1016_, v_i_1017_);
v_kind_1025_ = lean_ctor_get(v___x_1024_, 2);
v_config_1026_ = lean_ctor_get(v___x_1024_, 3);
v___x_1027_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_Package_isLocalModule_spec__0___closed__1));
v___x_1028_ = lean_name_eq(v_kind_1025_, v___x_1027_);
if (v___x_1028_ == 0)
{
goto v___jp_1019_;
}
else
{
uint8_t v___x_1029_; 
v___x_1029_ = l_Lake_LeanLibConfig_isLocalModule___redArg(v_mod_1015_, v_config_1026_);
if (v___x_1029_ == 0)
{
goto v___jp_1019_;
}
else
{
return v___x_1029_;
}
}
}
else
{
uint8_t v___x_1030_; 
v___x_1030_ = 0;
return v___x_1030_;
}
v___jp_1019_:
{
size_t v___x_1020_; size_t v___x_1021_; 
v___x_1020_ = ((size_t)1ULL);
v___x_1021_ = lean_usize_add(v_i_1017_, v___x_1020_);
v_i_1017_ = v___x_1021_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_Package_isLocalModule_spec__0___boxed(lean_object* v_mod_1031_, lean_object* v_as_1032_, lean_object* v_i_1033_, lean_object* v_stop_1034_){
_start:
{
size_t v_i_boxed_1035_; size_t v_stop_boxed_1036_; uint8_t v_res_1037_; lean_object* v_r_1038_; 
v_i_boxed_1035_ = lean_unbox_usize(v_i_1033_);
lean_dec(v_i_1033_);
v_stop_boxed_1036_ = lean_unbox_usize(v_stop_1034_);
lean_dec(v_stop_1034_);
v_res_1037_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_Package_isLocalModule_spec__0(v_mod_1031_, v_as_1032_, v_i_boxed_1035_, v_stop_boxed_1036_);
lean_dec_ref(v_as_1032_);
lean_dec(v_mod_1031_);
v_r_1038_ = lean_box(v_res_1037_);
return v_r_1038_;
}
}
LEAN_EXPORT uint8_t l_Lake_Package_isLocalModule(lean_object* v_mod_1039_, lean_object* v_self_1040_){
_start:
{
lean_object* v_targetDecls_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; uint8_t v___x_1044_; 
v_targetDecls_1041_ = lean_ctor_get(v_self_1040_, 15);
v___x_1042_ = lean_unsigned_to_nat(0u);
v___x_1043_ = lean_array_get_size(v_targetDecls_1041_);
v___x_1044_ = lean_nat_dec_lt(v___x_1042_, v___x_1043_);
if (v___x_1044_ == 0)
{
return v___x_1044_;
}
else
{
if (v___x_1044_ == 0)
{
return v___x_1044_;
}
else
{
size_t v___x_1045_; size_t v___x_1046_; uint8_t v___x_1047_; 
v___x_1045_ = ((size_t)0ULL);
v___x_1046_ = lean_usize_of_nat(v___x_1043_);
v___x_1047_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_Package_isLocalModule_spec__0(v_mod_1039_, v_targetDecls_1041_, v___x_1045_, v___x_1046_);
return v___x_1047_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_isLocalModule___boxed(lean_object* v_mod_1048_, lean_object* v_self_1049_){
_start:
{
uint8_t v_res_1050_; lean_object* v_r_1051_; 
v_res_1050_ = l_Lake_Package_isLocalModule(v_mod_1048_, v_self_1049_);
lean_dec_ref(v_self_1049_);
lean_dec(v_mod_1048_);
v_r_1051_ = lean_box(v_res_1050_);
return v_r_1051_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_Package_isBuildableModule_spec__0(lean_object* v_mod_1052_, lean_object* v_as_1053_, size_t v_i_1054_, size_t v_stop_1055_){
_start:
{
uint8_t v___x_1060_; 
v___x_1060_ = lean_usize_dec_eq(v_i_1054_, v_stop_1055_);
if (v___x_1060_ == 0)
{
lean_object* v___x_1061_; lean_object* v_kind_1062_; lean_object* v_config_1063_; uint8_t v___x_1064_; lean_object* v___x_1070_; uint8_t v___x_1071_; 
v___x_1061_ = lean_array_uget_borrowed(v_as_1053_, v_i_1054_);
v_kind_1062_ = lean_ctor_get(v___x_1061_, 2);
v_config_1063_ = lean_ctor_get(v___x_1061_, 3);
v___x_1064_ = 1;
v___x_1070_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_Package_isLocalModule_spec__0___closed__1));
v___x_1071_ = lean_name_eq(v_kind_1062_, v___x_1070_);
if (v___x_1071_ == 0)
{
goto v___jp_1065_;
}
else
{
uint8_t v___x_1072_; 
v___x_1072_ = l_Lake_LeanLibConfig_isBuildableModule___redArg(v_mod_1052_, v_config_1063_);
if (v___x_1072_ == 0)
{
goto v___jp_1065_;
}
else
{
return v___x_1064_;
}
}
v___jp_1065_:
{
lean_object* v___x_1066_; uint8_t v___x_1067_; 
v___x_1066_ = l_Lake_LeanExe_keyword;
v___x_1067_ = lean_name_eq(v_kind_1062_, v___x_1066_);
if (v___x_1067_ == 0)
{
goto v___jp_1056_;
}
else
{
lean_object* v_root_1068_; uint8_t v___x_1069_; 
v_root_1068_ = lean_ctor_get(v_config_1063_, 2);
v___x_1069_ = lean_name_eq(v_root_1068_, v_mod_1052_);
if (v___x_1069_ == 0)
{
goto v___jp_1056_;
}
else
{
return v___x_1064_;
}
}
}
}
else
{
uint8_t v___x_1073_; 
v___x_1073_ = 0;
return v___x_1073_;
}
v___jp_1056_:
{
size_t v___x_1057_; size_t v___x_1058_; 
v___x_1057_ = ((size_t)1ULL);
v___x_1058_ = lean_usize_add(v_i_1054_, v___x_1057_);
v_i_1054_ = v___x_1058_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_Package_isBuildableModule_spec__0___boxed(lean_object* v_mod_1074_, lean_object* v_as_1075_, lean_object* v_i_1076_, lean_object* v_stop_1077_){
_start:
{
size_t v_i_boxed_1078_; size_t v_stop_boxed_1079_; uint8_t v_res_1080_; lean_object* v_r_1081_; 
v_i_boxed_1078_ = lean_unbox_usize(v_i_1076_);
lean_dec(v_i_1076_);
v_stop_boxed_1079_ = lean_unbox_usize(v_stop_1077_);
lean_dec(v_stop_1077_);
v_res_1080_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_Package_isBuildableModule_spec__0(v_mod_1074_, v_as_1075_, v_i_boxed_1078_, v_stop_boxed_1079_);
lean_dec_ref(v_as_1075_);
lean_dec(v_mod_1074_);
v_r_1081_ = lean_box(v_res_1080_);
return v_r_1081_;
}
}
LEAN_EXPORT uint8_t l_Lake_Package_isBuildableModule(lean_object* v_mod_1082_, lean_object* v_self_1083_){
_start:
{
lean_object* v_targetDecls_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; uint8_t v___x_1087_; 
v_targetDecls_1084_ = lean_ctor_get(v_self_1083_, 15);
v___x_1085_ = lean_unsigned_to_nat(0u);
v___x_1086_ = lean_array_get_size(v_targetDecls_1084_);
v___x_1087_ = lean_nat_dec_lt(v___x_1085_, v___x_1086_);
if (v___x_1087_ == 0)
{
return v___x_1087_;
}
else
{
if (v___x_1087_ == 0)
{
return v___x_1087_;
}
else
{
size_t v___x_1088_; size_t v___x_1089_; uint8_t v___x_1090_; 
v___x_1088_ = ((size_t)0ULL);
v___x_1089_ = lean_usize_of_nat(v___x_1086_);
v___x_1090_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_Package_isBuildableModule_spec__0(v_mod_1082_, v_targetDecls_1084_, v___x_1088_, v___x_1089_);
return v___x_1090_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_isBuildableModule___boxed(lean_object* v_mod_1091_, lean_object* v_self_1092_){
_start:
{
uint8_t v_res_1093_; lean_object* v_r_1094_; 
v_res_1093_ = l_Lake_Package_isBuildableModule(v_mod_1091_, v_self_1092_);
lean_dec_ref(v_self_1092_);
lean_dec(v_mod_1091_);
v_r_1094_ = lean_box(v_res_1093_);
return v_r_1094_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_Package_clean(lean_object* v_self_1095_){
_start:
{
lean_object* v_config_1097_; lean_object* v_dir_1098_; lean_object* v_buildDir_1099_; lean_object* v___x_1100_; lean_object* v___x_1101_; lean_object* v___y_1102_; uint8_t v___y_1103_; 
v_config_1097_ = lean_ctor_get(v_self_1095_, 6);
lean_inc_ref(v_config_1097_);
v_dir_1098_ = lean_ctor_get(v_self_1095_, 4);
lean_inc_ref(v_dir_1098_);
lean_dec_ref(v_self_1095_);
v_buildDir_1099_ = lean_ctor_get(v_config_1097_, 5);
lean_inc_ref(v_buildDir_1099_);
lean_dec_ref(v_config_1097_);
v___x_1100_ = l_System_FilePath_normalize(v_buildDir_1099_);
v___x_1101_ = l_Lake_joinRelative(v_dir_1098_, v___x_1100_);
{
struct lean_results_1 _res = l_Lake_removeDirAllIfExists(v___x_1101_);
v___y_1102_ = _res.v0;
v___y_1103_ = _res.v1;
}
lean_dec_ref(v___x_1101_);
struct lean_results_1 _res = {v___y_1102_, v___y_1103_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_clean___boxed(lean_object* v_self_1104_, lean_object* v_a_1105_){
_start:
{
lean_object* v_res_1106_; 
{
struct lean_results_1 _res = l_Lake_Package_clean(v_self_1104_);
v_res_1106_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1106_, 0, _res.v0);
}
return v_res_1106_;
}
}
lean_object* runtime_initialize_Lake_Config_Cache(uint8_t builtin);
lean_object* runtime_initialize_Lake_Config_Script(uint8_t builtin);
lean_object* runtime_initialize_Lake_Config_ConfigDecl(uint8_t builtin);
lean_object* runtime_initialize_Lake_Config_Dependency(uint8_t builtin);
lean_object* runtime_initialize_Lake_Config_PackageConfig(uint8_t builtin);
lean_object* runtime_initialize_Lake_Config_LakeConfig(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_FilePath(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_OrdHashSet(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_Name(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_OpaqueType(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_IO(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Config_Package(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Lake_Config_Cache(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Config_Script(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Config_ConfigDecl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Config_Dependency(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Config_PackageConfig(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Config_LakeConfig(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_FilePath(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_OrdHashSet(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_Name(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_OpaqueType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lake_instInhabitedPackage_default = _init_l_Lake_instInhabitedPackage_default();
lean_mark_persistent(l_Lake_instInhabitedPackage_default);
l_Lake_instInhabitedPackage = _init_l_Lake_instInhabitedPackage();
lean_mark_persistent(l_Lake_instInhabitedPackage);
l_Lake_PackageSet_empty = _init_l_Lake_PackageSet_empty();
lean_mark_persistent(l_Lake_PackageSet_empty);
l_Lake_OrdPackageSet_empty = _init_l_Lake_OrdPackageSet_empty();
lean_mark_persistent(l_Lake_OrdPackageSet_empty);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Lake_Util_OpaqueType(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Config_Package(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Lake_Util_OpaqueType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lake_Config_Cache(uint8_t builtin);
lean_object* initialize_Lake_Config_Script(uint8_t builtin);
lean_object* initialize_Lake_Config_ConfigDecl(uint8_t builtin);
lean_object* initialize_Lake_Config_Dependency(uint8_t builtin);
lean_object* initialize_Lake_Config_PackageConfig(uint8_t builtin);
lean_object* initialize_Lake_Config_LakeConfig(uint8_t builtin);
lean_object* initialize_Lake_Util_FilePath(uint8_t builtin);
lean_object* initialize_Lake_Util_OrdHashSet(uint8_t builtin);
lean_object* initialize_Lake_Util_Name(uint8_t builtin);
lean_object* initialize_Lake_Util_OpaqueType(uint8_t builtin);
lean_object* initialize_Lake_Util_OpaqueType(uint8_t builtin);
lean_object* initialize_Lake_Util_IO(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Config_Package(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lake_Config_Cache(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Config_Script(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Config_ConfigDecl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Config_Dependency(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Config_PackageConfig(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Config_LakeConfig(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_FilePath(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_OrdHashSet(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_Name(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_OpaqueType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_OpaqueType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Config_Package(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Config_Package(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Config_Package(builtin);
}
#ifdef __cplusplus
}
#endif
