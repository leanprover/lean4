// Lean compiler output
// Module: Lake.Load.Lean.Elab
// Imports: public import Lake.Load.Config import Lean.Compiler.IR.CompilerM import Lean.Elab.Frontend import Lake.DSL.Extensions import Lake.Util.JsonObject import Init.System.Platform import Lake.DSL.AttributesCore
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
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t l_Lean_instBEqImport_beq(lean_object*, lean_object*);
lean_object* l_Lean_Json_getObjValD(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Json_getNat_x3f(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_instInhabitedPersistentEnvExtension___redArg();
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lake_LogEntry_ofMessage(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_instInhabitedPersistentArrayNode_default___redArg();
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
size_t lean_usize_shift_left(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Name_fromJson_x3f(lean_object*);
struct lean_results_1 l_Lean_Json_getStr_x3f(lean_object*);
struct lean_results_1 l_Lake_Hash_fromJson_x3f(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_String_toName(lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Json_pretty(lean_object*, lean_object*);
lean_object* l_Lean_JsonNumber_fromNat(lean_object*);
lean_object* l_Lake_lowerHexUInt64(uint64_t);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
uint8_t lean_string_compare(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Json_mkObj(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
extern lean_object* l_Lean_NameSet_empty;
lean_object* l_Lean_NameSet_insert(lean_object*, lean_object*);
struct lean_results_1 l_Lean_readModuleData(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
uint64_t l_Lean_instHashableImport_hash(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
lean_object* lean_enable_initializer_execution();
struct lean_results_1 l_Lean_importModules(lean_object*, lean_object*, uint32_t, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, uint8_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
extern lean_object* l_Lean_persistentEnvExtensionsRef;
struct lean_results_1 l_Lean_mkExtNameMap(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_NameSet_contains(lean_object*, lean_object*);
lean_object* lean_mk_io_user_error(lean_object*);
struct lean_results_1 l_IO_FS_readFile(lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* l_Lean_Parser_mkInputContext___redArg(lean_object*, lean_object*, uint8_t, lean_object*);
struct lean_results_1 l_Lean_Parser_parseHeader(lean_object*, lean_object*);
lean_object* l_Lean_Elab_HeaderSyntax_imports(lean_object*, uint8_t);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
struct lean_results_1 l_Lean_mkEmptyEnvironment(uint32_t);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
lean_object* l_Lean_Elab_Command_mkState(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_IO_processCommands(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_MessageLog_hasErrors(lean_object*);
extern lean_object* l_Lake_optsExt;
extern lean_object* l_Lake_dirExt;
extern lean_object* l_Lake_nameExt;
lean_object* l_Lean_Environment_setMainModule(lean_object*, lean_object*);
lean_object* lean_io_prim_handle_mk(lean_object*, uint8_t);
lean_object* lean_io_prim_handle_try_lock(lean_object*, uint8_t);
lean_object* lean_io_prim_handle_unlock(lean_object*);
lean_object* lean_io_prim_handle_lock(lean_object*, uint8_t);
lean_object* l_System_FilePath_fileName(lean_object*);
extern lean_object* l_Lake_defaultLakeDir;
lean_object* l_Lake_joinRelative(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
struct lean_results_1 l_IO_FS_createDirAll(lean_object*);
lean_object* l_System_FilePath_withExtension(lean_object*, lean_object*);
struct lean_results_1 l_Lake_computeTextFileHash(lean_object*);
lean_object* lean_io_remove_file(lean_object*);
extern lean_object* l_System_Platform_target;
lean_object* l_Lake_Env_leanGithash(lean_object*);
struct lean_results_1 l_IO_FS_Handle_putStrLn(lean_object*, lean_object*);
lean_object* lean_io_prim_handle_flush(lean_object*);
lean_object* lean_io_prim_handle_truncate(lean_object*);
struct lean_results_1 l_Lean_writeModule(lean_object*, lean_object*, uint8_t);
struct lean_results_1 l_IO_FS_Handle_readToEnd(lean_object*);
struct lean_results_1 l_Lean_Json_parse(lean_object*);
struct lean_results_1 l_Lean_Json_getObj_x3f(lean_object*);
lean_object* l_Lake_JsonObject_getJson_x3f(lean_object*, lean_object*);
uint8_t l_System_FilePath_pathExists(lean_object*);
uint8_t lean_uint64_dec_eq(uint64_t, uint64_t);
static lean_once_cell_t l___private_Lake_Load_Lean_Elab_0__Lake_initFn___closed__0_00___x40_Lake_Load_Lean_Elab_851604885____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_initFn___closed__0_00___x40_Lake_Load_Lean_Elab_851604885____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lake_Load_Lean_Elab_0__Lake_initFn___closed__1_00___x40_Lake_Load_Lean_Elab_851604885____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_initFn___closed__1_00___x40_Lake_Load_Lean_Elab_851604885____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Lean_Elab_0__Lake_initFn_00___x40_Lake_Load_Lean_Elab_851604885____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_initFn_00___x40_Lake_Load_Lean_Elab_851604885____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importEnvCache;
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importModulesUsingCache_unsafe__4();
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importModulesUsingCache_unsafe__4___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lake_importModulesUsingCache_spec__1_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lake_importModulesUsingCache_spec__1_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lake_importModulesUsingCache_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0_spec__1(lean_object*, size_t, size_t, uint64_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lake_importModulesUsingCache_spec__1_spec__4_spec__6_spec__7___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lake_importModulesUsingCache_spec__1_spec__4_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lake_importModulesUsingCache_spec__1_spec__4___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lake_importModulesUsingCache_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_array_object l_Lake_importModulesUsingCache___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_importModulesUsingCache___closed__0 = (const lean_object*)&l_Lake_importModulesUsingCache___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lake_importModulesUsingCache(lean_object*, lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Lake_importModulesUsingCache___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lake_importModulesUsingCache_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lake_importModulesUsingCache_spec__1_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lake_importModulesUsingCache_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lake_importModulesUsingCache_spec__1_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lake_importModulesUsingCache_spec__1_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lake_importModulesUsingCache_spec__1_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lake_importModulesUsingCache_spec__1_spec__4_spec__6_spec__7(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Load_Lean_Elab_0__Lake_processHeader___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_processHeader___closed__0 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_processHeader___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Lean_Elab_0__Lake_processHeader(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_processHeader___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_configModuleName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "lakefile"};
static const lean_object* l_Lake_configModuleName___closed__0 = (const lean_object*)&l_Lake_configModuleName___closed__0_value;
static const lean_ctor_object l_Lake_configModuleName___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_configModuleName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(249, 28, 93, 140, 254, 254, 56, 70)}};
static const lean_object* l_Lake_configModuleName___closed__1 = (const lean_object*)&l_Lake_configModuleName___closed__1_value;
LEAN_EXPORT const lean_object* l_Lake_configModuleName = (const lean_object*)&l_Lake_configModuleName___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile___lam__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile___lam__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0_spec__1___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile___closed__0 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile___closed__0_value;
static const lean_string_object l___private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = ": package configuration has errors"};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile___closed__1 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lake_environment_add(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_addToEnv___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lake"};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__0 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__0_value;
static const lean_string_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "packageAttr"};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__1 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__1_value;
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__2_value_aux_0),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__1_value),LEAN_SCALAR_PTR_LITERAL(246, 216, 234, 151, 184, 29, 39, 9)}};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__2 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__2_value;
static lean_once_cell_t l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__3;
static const lean_string_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "packageDepAttr"};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__4 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__4_value;
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__5_value_aux_0),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__4_value),LEAN_SCALAR_PTR_LITERAL(45, 68, 99, 181, 205, 9, 187, 35)}};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__5 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__5_value;
static lean_once_cell_t l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__6;
static const lean_string_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "postUpdateAttr"};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__7 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__7_value;
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__8_value_aux_0),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__7_value),LEAN_SCALAR_PTR_LITERAL(85, 79, 83, 54, 241, 232, 152, 172)}};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__8 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__8_value;
static lean_once_cell_t l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__9;
static const lean_string_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "cacheServiceAttr"};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__10 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__10_value;
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__11_value_aux_0),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__10_value),LEAN_SCALAR_PTR_LITERAL(13, 178, 58, 239, 111, 131, 38, 45)}};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__11 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__11_value;
static lean_once_cell_t l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__12;
static const lean_string_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "scriptAttr"};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__13 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__13_value;
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__14_value_aux_0),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__13_value),LEAN_SCALAR_PTR_LITERAL(26, 29, 82, 124, 109, 105, 242, 204)}};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__14 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__14_value;
static lean_once_cell_t l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__15;
static const lean_string_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "defaultScriptAttr"};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__16 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__16_value;
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__17_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__17_value_aux_0),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__16_value),LEAN_SCALAR_PTR_LITERAL(102, 220, 227, 87, 142, 243, 134, 10)}};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__17 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__17_value;
static lean_once_cell_t l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__18;
static const lean_string_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "leanLibAttr"};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__19 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__19_value;
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__20_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__20_value_aux_0),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__19_value),LEAN_SCALAR_PTR_LITERAL(32, 216, 106, 32, 231, 39, 130, 108)}};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__20 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__20_value;
static lean_once_cell_t l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__21;
static const lean_string_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "leanExeAttr"};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__22 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__22_value;
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__23_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__23_value_aux_0),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__22_value),LEAN_SCALAR_PTR_LITERAL(188, 182, 7, 15, 47, 104, 138, 158)}};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__23 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__23_value;
static lean_once_cell_t l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__24;
static const lean_string_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "externLibAttr"};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__25 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__25_value;
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__26_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__26_value_aux_0),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__25_value),LEAN_SCALAR_PTR_LITERAL(101, 0, 33, 72, 82, 211, 54, 104)}};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__26 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__26_value;
static lean_once_cell_t l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__27;
static const lean_string_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "targetAttr"};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__28 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__28_value;
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__29_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__29_value_aux_0),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__28_value),LEAN_SCALAR_PTR_LITERAL(230, 170, 78, 40, 161, 217, 169, 127)}};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__29 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__29_value;
static lean_once_cell_t l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__30;
static const lean_string_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "defaultTargetAttr"};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__31 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__31_value;
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__32_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__32_value_aux_0),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__31_value),LEAN_SCALAR_PTR_LITERAL(136, 50, 195, 92, 10, 179, 138, 115)}};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__32 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__32_value;
static lean_once_cell_t l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__33_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__33;
static const lean_string_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "testDriverAttr"};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__34 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__34_value;
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__35_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__35_value_aux_0),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__34_value),LEAN_SCALAR_PTR_LITERAL(145, 171, 145, 31, 167, 29, 89, 20)}};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__35 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__35_value;
static lean_once_cell_t l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__36_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__36;
static const lean_string_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "lintDriverAttr"};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__37 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__37_value;
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__38_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__38_value_aux_0),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__37_value),LEAN_SCALAR_PTR_LITERAL(162, 200, 112, 121, 111, 252, 78, 167)}};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__38 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__38_value;
static lean_once_cell_t l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__39_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__39;
static const lean_string_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "moduleFacetAttr"};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__40 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__40_value;
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__41_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__41_value_aux_0),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__40_value),LEAN_SCALAR_PTR_LITERAL(184, 177, 55, 179, 152, 236, 7, 155)}};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__41 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__41_value;
static lean_once_cell_t l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__42_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__42;
static const lean_string_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "packageFacetAttr"};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__43 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__43_value;
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__44_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__44_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__44_value_aux_0),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__43_value),LEAN_SCALAR_PTR_LITERAL(30, 214, 121, 146, 170, 223, 202, 251)}};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__44 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__44_value;
static lean_once_cell_t l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__45_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__45;
static const lean_string_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__46_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "libraryFacetAttr"};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__46 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__46_value;
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__47_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__47_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__47_value_aux_0),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__46_value),LEAN_SCALAR_PTR_LITERAL(68, 159, 200, 109, 254, 124, 216, 54)}};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__47 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__47_value;
static lean_once_cell_t l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__48_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__48;
static const lean_string_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__49_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__49 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__49_value;
static const lean_string_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__50_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "docStringExt"};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__50 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__50_value;
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__51_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__49_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__51_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__51_value_aux_0),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__50_value),LEAN_SCALAR_PTR_LITERAL(220, 176, 252, 112, 223, 70, 141, 135)}};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__51 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__51_value;
static lean_once_cell_t l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__52_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__52;
static const lean_string_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__53_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "IR"};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__53 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__53_value;
static const lean_string_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__54_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "declMapExt"};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__54 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__54_value;
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__55_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__49_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__55_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__55_value_aux_0),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__53_value),LEAN_SCALAR_PTR_LITERAL(225, 220, 115, 150, 240, 139, 111, 12)}};
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__55_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__55_value_aux_1),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__54_value),LEAN_SCALAR_PTR_LITERAL(176, 236, 150, 45, 29, 146, 124, 106)}};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__55 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__55_value;
static lean_once_cell_t l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__56_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__56;
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__1___lam__0(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__1___closed__0;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__2(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__3(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0_spec__1___redArg(lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.Data.DTreeMap.Internal.Balancing"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__0_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.DTreeMap.Internal.Impl.balanceL!"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__1_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "balanceL! input was not balanced"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__2_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__3;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__4;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.DTreeMap.Internal.Impl.balanceR!"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__5 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__5_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "balanceR! input was not balanced"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__6 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__6_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__7;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__8;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__1(lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "idx"};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson___closed__0 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson___closed__0_value;
static const lean_string_object l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "name"};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson___closed__1 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson___closed__1_value;
static const lean_string_object l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "platform"};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson___closed__2 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson___closed__2_value;
static const lean_string_object l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "leanHash"};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson___closed__3 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson___closed__3_value;
static const lean_string_object l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "configHash"};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson___closed__4 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson___closed__4_value;
static const lean_string_object l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "options"};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson___closed__5 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson___closed__5_value;
static const lean_array_object l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson___closed__6 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson___closed__6_value;
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__1(lean_object*, lean_object*);
static const lean_closure_object l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace___closed__0 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__3___boxed(lean_object*, lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__4_spec__4_spec__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "[anonymous]"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__4_spec__4_spec__5___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__4_spec__4_spec__5___closed__0_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__4_spec__4_spec__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "expected a `Name`, got '"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__4_spec__4_spec__5___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__4_spec__4_spec__5___closed__1_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__4_spec__4_spec__5___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__4_spec__4_spec__5___closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__4_spec__4_spec__5___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__4_spec__4_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__4_spec__4_spec__5___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__4_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "expected a `NameMap`, got '"};
static const lean_object* l_Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__4_spec__4___closed__0 = (const lean_object*)&l_Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__4_spec__4___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__4_spec__4(lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__4_spec__4___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__4___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__0 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__0_value;
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__1 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__1_value;
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__1_value),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__0_value),LEAN_SCALAR_PTR_LITERAL(91, 223, 152, 205, 91, 21, 95, 180)}};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__2 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__2_value;
static const lean_string_object l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Load"};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__3 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__3_value;
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__2_value),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__3_value),LEAN_SCALAR_PTR_LITERAL(220, 161, 253, 19, 127, 236, 68, 167)}};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__4 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__4_value;
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__4_value),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__49_value),LEAN_SCALAR_PTR_LITERAL(253, 154, 30, 39, 33, 163, 227, 110)}};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__5 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__5_value;
static const lean_string_object l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__6 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__6_value;
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__5_value),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__6_value),LEAN_SCALAR_PTR_LITERAL(203, 94, 47, 233, 25, 155, 207, 4)}};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__7 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__7_value;
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__7_value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(182, 71, 227, 32, 192, 195, 122, 155)}};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__8 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__8_value;
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__8_value),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 249, 1, 41, 61, 175, 29, 187)}};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__9 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__9_value;
static const lean_string_object l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "ConfigTrace"};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__10 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__10_value;
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__9_value),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__10_value),LEAN_SCALAR_PTR_LITERAL(112, 234, 7, 233, 55, 68, 23, 133)}};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__11 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__11_value;
static lean_once_cell_t l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__12;
static const lean_string_object l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__13 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__13_value;
static lean_once_cell_t l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__14;
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(84, 246, 160, 71, 192, 5, 128, 186)}};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__15 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__15_value;
static lean_once_cell_t l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__16;
static lean_once_cell_t l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__17;
static const lean_string_object l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ": "};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__18 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__18_value;
static lean_once_cell_t l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__19;
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(84, 246, 234, 130, 97, 205, 144, 82)}};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__20 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__20_value;
static lean_once_cell_t l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__21;
static lean_once_cell_t l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__22;
static lean_once_cell_t l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__23;
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson___closed__2_value),LEAN_SCALAR_PTR_LITERAL(227, 42, 147, 74, 160, 173, 203, 244)}};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__24 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__24_value;
static lean_once_cell_t l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__25;
static lean_once_cell_t l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__26;
static lean_once_cell_t l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__27;
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson___closed__3_value),LEAN_SCALAR_PTR_LITERAL(240, 241, 210, 157, 244, 84, 172, 19)}};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__28 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__28_value;
static lean_once_cell_t l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__29;
static lean_once_cell_t l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__30;
static lean_once_cell_t l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__31_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__31;
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson___closed__4_value),LEAN_SCALAR_PTR_LITERAL(226, 162, 205, 82, 193, 115, 8, 28)}};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__32 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__32_value;
static lean_once_cell_t l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__33_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__33;
static lean_once_cell_t l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__34_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__34;
static lean_once_cell_t l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__35_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__35;
static const lean_ctor_object l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson___closed__5_value),LEAN_SCALAR_PTR_LITERAL(15, 45, 121, 141, 112, 165, 100, 9)}};
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__36 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__36_value;
static lean_once_cell_t l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__37_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__37;
static lean_once_cell_t l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__38_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__38;
static lean_once_cell_t l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__39_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__39;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___boxed(lean_object*);
static const lean_closure_object l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace___closed__0 = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace = (const lean_object*)&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace___closed__0_value;
static const lean_string_object l_Lake_importConfigFile___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 108, .m_capacity = 108, .m_length = 107, .m_data = "could not acquire an exclusive configuration lock; another process may already be reconfiguring the package"};
static const lean_object* l_Lake_importConfigFile___lam__0___closed__0 = (const lean_object*)&l_Lake_importConfigFile___lam__0___closed__0_value;
static lean_once_cell_t l_Lake_importConfigFile___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_importConfigFile___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lake_importConfigFile___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_importConfigFile___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_importConfigFile___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "invalid configuration file name"};
static const lean_object* l_Lake_importConfigFile___closed__0 = (const lean_object*)&l_Lake_importConfigFile___closed__0_value;
static const lean_ctor_object l_Lake_importConfigFile___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_importConfigFile___closed__0_value),LEAN_SCALAR_PTR_LITERAL(3, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lake_importConfigFile___closed__1 = (const lean_object*)&l_Lake_importConfigFile___closed__1_value;
static const lean_string_object l_Lake_importConfigFile___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "config"};
static const lean_object* l_Lake_importConfigFile___closed__2 = (const lean_object*)&l_Lake_importConfigFile___closed__2_value;
static const lean_string_object l_Lake_importConfigFile___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "olean"};
static const lean_object* l_Lake_importConfigFile___closed__3 = (const lean_object*)&l_Lake_importConfigFile___closed__3_value;
static const lean_string_object l_Lake_importConfigFile___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "olean.trace"};
static const lean_object* l_Lake_importConfigFile___closed__4 = (const lean_object*)&l_Lake_importConfigFile___closed__4_value;
static const lean_string_object l_Lake_importConfigFile___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "olean.lock"};
static const lean_object* l_Lake_importConfigFile___closed__5 = (const lean_object*)&l_Lake_importConfigFile___closed__5_value;
LEAN_EXPORT lean_object* l_Lake_importConfigFile(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_importConfigFile___boxed(lean_object*, lean_object*, lean_object*);
static lean_object* _init_l___private_Lake_Load_Lean_Elab_0__Lake_initFn___closed__0_00___x40_Lake_Load_Lean_Elab_851604885____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1_; lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_1_ = lean_box(0);
v___x_2_ = lean_unsigned_to_nat(16u);
v___x_3_ = lean_mk_array(v___x_2_, v___x_1_);
return v___x_3_;
}
}
static lean_object* _init_l___private_Lake_Load_Lean_Elab_0__Lake_initFn___closed__1_00___x40_Lake_Load_Lean_Elab_851604885____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_4_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_initFn___closed__0_00___x40_Lake_Load_Lean_Elab_851604885____hygCtx___hyg_2_, &l___private_Lake_Load_Lean_Elab_0__Lake_initFn___closed__0_00___x40_Lake_Load_Lean_Elab_851604885____hygCtx___hyg_2__once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_initFn___closed__0_00___x40_Lake_Load_Lean_Elab_851604885____hygCtx___hyg_2_);
v___x_5_ = lean_unsigned_to_nat(0u);
v___x_6_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6_, 0, v___x_5_);
lean_ctor_set(v___x_6_, 1, v___x_4_);
return v___x_6_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Lean_Elab_0__Lake_initFn_00___x40_Lake_Load_Lean_Elab_851604885____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_8_; lean_object* v___x_9_; uint8_t v_tag_10_; 
v___x_8_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_initFn___closed__1_00___x40_Lake_Load_Lean_Elab_851604885____hygCtx___hyg_2_, &l___private_Lake_Load_Lean_Elab_0__Lake_initFn___closed__1_00___x40_Lake_Load_Lean_Elab_851604885____hygCtx___hyg_2__once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_initFn___closed__1_00___x40_Lake_Load_Lean_Elab_851604885____hygCtx___hyg_2_);
v___x_9_ = lean_st_mk_ref(v___x_8_);
v_tag_10_ = 0;
struct lean_results_1 _res = {v___x_9_, v_tag_10_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_initFn_00___x40_Lake_Load_Lean_Elab_851604885____hygCtx___hyg_2____boxed(lean_object* v_a_11_){
_start:
{
lean_object* v_res_12_; 
{
struct lean_results_1 _res = l___private_Lake_Load_Lean_Elab_0__Lake_initFn_00___x40_Lake_Load_Lean_Elab_851604885____hygCtx___hyg_2_();
v_res_12_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_12_, 0, _res.v0);
}
return v_res_12_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importModulesUsingCache_unsafe__4(){
_start:
{
lean_object* v___x_14_; 
v___x_14_ = lean_enable_initializer_execution();
return v___x_14_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importModulesUsingCache_unsafe__4___boxed(lean_object* v_a_15_){
_start:
{
lean_object* v_res_16_; 
v_res_16_ = l___private_Lake_Load_Lean_Elab_0__Lake_importModulesUsingCache_unsafe__4();
return v_res_16_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0_spec__0_spec__1___redArg(lean_object* v_xs_17_, lean_object* v_ys_18_, lean_object* v_x_19_){
_start:
{
lean_object* v_zero_20_; uint8_t v_isZero_21_; 
v_zero_20_ = lean_unsigned_to_nat(0u);
v_isZero_21_ = lean_nat_dec_eq(v_x_19_, v_zero_20_);
if (v_isZero_21_ == 1)
{
lean_dec(v_x_19_);
return v_isZero_21_;
}
else
{
lean_object* v_one_22_; lean_object* v_n_23_; lean_object* v___x_24_; lean_object* v___x_25_; uint8_t v___x_26_; 
v_one_22_ = lean_unsigned_to_nat(1u);
v_n_23_ = lean_nat_sub(v_x_19_, v_one_22_);
lean_dec(v_x_19_);
v___x_24_ = lean_array_fget_borrowed(v_xs_17_, v_n_23_);
v___x_25_ = lean_array_fget_borrowed(v_ys_18_, v_n_23_);
v___x_26_ = l_Lean_instBEqImport_beq(v___x_24_, v___x_25_);
if (v___x_26_ == 0)
{
lean_dec(v_n_23_);
return v___x_26_;
}
else
{
v_x_19_ = v_n_23_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_xs_28_, lean_object* v_ys_29_, lean_object* v_x_30_){
_start:
{
uint8_t v_res_31_; lean_object* v_r_32_; 
v_res_31_ = l_Array_isEqvAux___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0_spec__0_spec__1___redArg(v_xs_28_, v_ys_29_, v_x_30_);
lean_dec_ref(v_ys_29_);
lean_dec_ref(v_xs_28_);
v_r_32_ = lean_box(v_res_31_);
return v_r_32_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lake_importModulesUsingCache_spec__1_spec__5___redArg(lean_object* v_a_33_, lean_object* v_b_34_, lean_object* v_x_35_){
_start:
{
if (!lean_is_scalar(v_x_35_))
{
lean_object* v_key_36_; lean_object* v_value_37_; lean_object* v_tail_38_; lean_object* v___x_40_; uint8_t v_isShared_41_; uint8_t v_isSharedCheck_52_; 
v_key_36_ = lean_ctor_get(v_x_35_, 0);
v_value_37_ = lean_ctor_get(v_x_35_, 1);
v_tail_38_ = lean_ctor_get(v_x_35_, 2);
v_isSharedCheck_52_ = !lean_is_exclusive(v_x_35_);
if (v_isSharedCheck_52_ == 0)
{
v___x_40_ = v_x_35_;
v_isShared_41_ = v_isSharedCheck_52_;
goto v_resetjp_39_;
}
else
{
lean_inc(v_tail_38_);
lean_inc(v_value_37_);
lean_inc(v_key_36_);
lean_dec(v_x_35_);
v___x_40_ = lean_box(0);
v_isShared_41_ = v_isSharedCheck_52_;
goto v_resetjp_39_;
}
v_resetjp_39_:
{
lean_object* v___x_47_; lean_object* v___x_48_; uint8_t v___x_49_; 
v___x_47_ = lean_array_get_size(v_key_36_);
v___x_48_ = lean_array_get_size(v_a_33_);
v___x_49_ = lean_nat_dec_eq(v___x_47_, v___x_48_);
if (v___x_49_ == 0)
{
goto v___jp_42_;
}
else
{
uint8_t v___x_50_; 
v___x_50_ = l_Array_isEqvAux___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0_spec__0_spec__1___redArg(v_key_36_, v_a_33_, v___x_47_);
if (v___x_50_ == 0)
{
goto v___jp_42_;
}
else
{
lean_object* v___x_51_; 
lean_del_object(v___x_40_);
lean_dec(v_value_37_);
lean_dec(v_key_36_);
v___x_51_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_51_, 0, v_a_33_);
lean_ctor_set(v___x_51_, 1, v_b_34_);
lean_ctor_set(v___x_51_, 2, v_tail_38_);
return v___x_51_;
}
}
v___jp_42_:
{
lean_object* v___x_43_; lean_object* v___x_45_; 
v___x_43_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lake_importModulesUsingCache_spec__1_spec__5___redArg(v_a_33_, v_b_34_, v_tail_38_);
if (v_isShared_41_ == 0)
{
lean_ctor_set(v___x_40_, 2, v___x_43_);
v___x_45_ = v___x_40_;
goto v_reusejp_44_;
}
else
{
lean_object* v_reuseFailAlloc_46_; 
v_reuseFailAlloc_46_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_46_, 0, v_key_36_);
lean_ctor_set(v_reuseFailAlloc_46_, 1, v_value_37_);
lean_ctor_set(v_reuseFailAlloc_46_, 2, v___x_43_);
v___x_45_ = v_reuseFailAlloc_46_;
goto v_reusejp_44_;
}
v_reusejp_44_:
{
return v___x_45_;
}
}
}
}
else
{
lean_dec(v_b_34_);
lean_dec_ref(v_a_33_);
return v_x_35_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lake_importModulesUsingCache_spec__1_spec__3___redArg(lean_object* v_a_53_, lean_object* v_x_54_){
_start:
{
if (!lean_is_scalar(v_x_54_))
{
lean_object* v_key_56_; lean_object* v_tail_57_; lean_object* v___x_58_; lean_object* v___x_59_; uint8_t v___x_60_; 
v_key_56_ = lean_ctor_get(v_x_54_, 0);
v_tail_57_ = lean_ctor_get(v_x_54_, 2);
v___x_58_ = lean_array_get_size(v_key_56_);
v___x_59_ = lean_array_get_size(v_a_53_);
v___x_60_ = lean_nat_dec_eq(v___x_58_, v___x_59_);
if (v___x_60_ == 0)
{
v_x_54_ = v_tail_57_;
goto _start;
}
else
{
uint8_t v___x_62_; 
v___x_62_ = l_Array_isEqvAux___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0_spec__0_spec__1___redArg(v_key_56_, v_a_53_, v___x_58_);
if (v___x_62_ == 0)
{
v_x_54_ = v_tail_57_;
goto _start;
}
else
{
return v___x_62_;
}
}
}
else
{
uint8_t v___x_55_; 
v___x_55_ = 0;
return v___x_55_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lake_importModulesUsingCache_spec__1_spec__3___redArg___boxed(lean_object* v_a_64_, lean_object* v_x_65_){
_start:
{
uint8_t v_res_66_; lean_object* v_r_67_; 
v_res_66_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lake_importModulesUsingCache_spec__1_spec__3___redArg(v_a_64_, v_x_65_);
lean_dec(v_x_65_);
lean_dec_ref(v_a_64_);
v_r_67_ = lean_box(v_res_66_);
return v_r_67_;
}
}
LEAN_EXPORT uint64_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0_spec__1(lean_object* v_as_68_, size_t v_i_69_, size_t v_stop_70_, uint64_t v_b_71_){
_start:
{
uint8_t v___x_72_; 
v___x_72_ = lean_usize_dec_eq(v_i_69_, v_stop_70_);
if (v___x_72_ == 0)
{
lean_object* v___x_73_; uint64_t v___x_74_; uint64_t v___x_75_; size_t v___x_76_; size_t v___x_77_; 
v___x_73_ = lean_array_uget_borrowed(v_as_68_, v_i_69_);
v___x_74_ = l_Lean_instHashableImport_hash(v___x_73_);
v___x_75_ = lean_uint64_mix_hash(v_b_71_, v___x_74_);
v___x_76_ = ((size_t)1ULL);
v___x_77_ = lean_usize_add(v_i_69_, v___x_76_);
v_i_69_ = v___x_77_;
v_b_71_ = v___x_75_;
goto _start;
}
else
{
return v_b_71_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0_spec__1___boxed(lean_object* v_as_79_, lean_object* v_i_80_, lean_object* v_stop_81_, lean_object* v_b_82_){
_start:
{
size_t v_i_boxed_83_; size_t v_stop_boxed_84_; uint64_t v_b_boxed_85_; uint64_t v_res_86_; lean_object* v_r_87_; 
v_i_boxed_83_ = lean_unbox_usize(v_i_80_);
lean_dec(v_i_80_);
v_stop_boxed_84_ = lean_unbox_usize(v_stop_81_);
lean_dec(v_stop_81_);
v_b_boxed_85_ = lean_unbox_uint64(v_b_82_);
lean_dec_ref(v_b_82_);
v_res_86_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0_spec__1(v_as_79_, v_i_boxed_83_, v_stop_boxed_84_, v_b_boxed_85_);
lean_dec_ref(v_as_79_);
v_r_87_ = lean_box_uint64(v_res_86_);
return v_r_87_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lake_importModulesUsingCache_spec__1_spec__4_spec__6_spec__7___redArg(lean_object* v_x_88_, lean_object* v_x_89_){
_start:
{
if (!lean_is_scalar(v_x_89_))
{
lean_object* v_key_90_; lean_object* v_value_91_; lean_object* v_tail_92_; lean_object* v___x_94_; uint8_t v_isShared_95_; uint8_t v_isSharedCheck_123_; 
v_key_90_ = lean_ctor_get(v_x_89_, 0);
v_value_91_ = lean_ctor_get(v_x_89_, 1);
v_tail_92_ = lean_ctor_get(v_x_89_, 2);
v_isSharedCheck_123_ = !lean_is_exclusive(v_x_89_);
if (v_isSharedCheck_123_ == 0)
{
v___x_94_ = v_x_89_;
v_isShared_95_ = v_isSharedCheck_123_;
goto v_resetjp_93_;
}
else
{
lean_inc(v_tail_92_);
lean_inc(v_value_91_);
lean_inc(v_key_90_);
lean_dec(v_x_89_);
v___x_94_ = lean_box(0);
v_isShared_95_ = v_isSharedCheck_123_;
goto v_resetjp_93_;
}
v_resetjp_93_:
{
lean_object* v___x_96_; uint64_t v___y_98_; uint64_t v___x_116_; lean_object* v___x_117_; lean_object* v___x_118_; uint8_t v___x_119_; 
v___x_96_ = lean_array_get_size(v_x_88_);
v___x_116_ = 7ULL;
v___x_117_ = lean_unsigned_to_nat(0u);
v___x_118_ = lean_array_get_size(v_key_90_);
v___x_119_ = lean_nat_dec_lt(v___x_117_, v___x_118_);
if (v___x_119_ == 0)
{
v___y_98_ = v___x_116_;
goto v___jp_97_;
}
else
{
size_t v___x_120_; size_t v___x_121_; uint64_t v___x_122_; 
v___x_120_ = ((size_t)0ULL);
v___x_121_ = lean_usize_of_nat(v___x_118_);
v___x_122_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0_spec__1(v_key_90_, v___x_120_, v___x_121_, v___x_116_);
v___y_98_ = v___x_122_;
goto v___jp_97_;
}
v___jp_97_:
{
uint64_t v___x_99_; uint64_t v___x_100_; uint64_t v_fold_101_; uint64_t v___x_102_; uint64_t v___x_103_; uint64_t v___x_104_; size_t v___x_105_; size_t v___x_106_; size_t v___x_107_; size_t v___x_108_; size_t v___x_109_; lean_object* v___x_110_; lean_object* v___x_112_; 
v___x_99_ = 32ULL;
v___x_100_ = lean_uint64_shift_right(v___y_98_, v___x_99_);
v_fold_101_ = lean_uint64_xor(v___y_98_, v___x_100_);
v___x_102_ = 16ULL;
v___x_103_ = lean_uint64_shift_right(v_fold_101_, v___x_102_);
v___x_104_ = lean_uint64_xor(v_fold_101_, v___x_103_);
v___x_105_ = lean_uint64_to_usize(v___x_104_);
v___x_106_ = lean_usize_of_nat(v___x_96_);
v___x_107_ = ((size_t)1ULL);
v___x_108_ = lean_usize_sub(v___x_106_, v___x_107_);
v___x_109_ = lean_usize_land(v___x_105_, v___x_108_);
v___x_110_ = lean_array_uget_borrowed(v_x_88_, v___x_109_);
lean_inc(v___x_110_);
if (v_isShared_95_ == 0)
{
lean_ctor_set(v___x_94_, 2, v___x_110_);
v___x_112_ = v___x_94_;
goto v_reusejp_111_;
}
else
{
lean_object* v_reuseFailAlloc_115_; 
v_reuseFailAlloc_115_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_115_, 0, v_key_90_);
lean_ctor_set(v_reuseFailAlloc_115_, 1, v_value_91_);
lean_ctor_set(v_reuseFailAlloc_115_, 2, v___x_110_);
v___x_112_ = v_reuseFailAlloc_115_;
goto v_reusejp_111_;
}
v_reusejp_111_:
{
lean_object* v___x_113_; 
v___x_113_ = lean_array_uset(v_x_88_, v___x_109_, v___x_112_);
v_x_88_ = v___x_113_;
v_x_89_ = v_tail_92_;
goto _start;
}
}
}
}
else
{
return v_x_88_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lake_importModulesUsingCache_spec__1_spec__4_spec__6___redArg(lean_object* v_i_124_, lean_object* v_source_125_, lean_object* v_target_126_){
_start:
{
lean_object* v___x_127_; uint8_t v___x_128_; 
v___x_127_ = lean_array_get_size(v_source_125_);
v___x_128_ = lean_nat_dec_lt(v_i_124_, v___x_127_);
if (v___x_128_ == 0)
{
lean_dec_ref(v_source_125_);
lean_dec(v_i_124_);
return v_target_126_;
}
else
{
lean_object* v_xs_129_; lean_object* v_es_130_; lean_object* v___x_131_; lean_object* v_source_132_; lean_object* v_target_133_; lean_object* v___x_134_; lean_object* v___x_135_; 
v_xs_129_ = lean_ensure_exclusive_array(v_source_125_);
v_es_130_ = lean_array_fget_borrowed(v_xs_129_, v_i_124_);
v___x_131_ = lean_box(0);
v_source_132_ = lean_array_fset_exclusive_no_dec(v_xs_129_, v_i_124_, v___x_131_);
v_target_133_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lake_importModulesUsingCache_spec__1_spec__4_spec__6_spec__7___redArg(v_target_126_, v_es_130_);
v___x_134_ = lean_unsigned_to_nat(1u);
v___x_135_ = lean_nat_add(v_i_124_, v___x_134_);
lean_dec(v_i_124_);
v_i_124_ = v___x_135_;
v_source_125_ = v_source_132_;
v_target_126_ = v_target_133_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lake_importModulesUsingCache_spec__1_spec__4___redArg(lean_object* v_data_137_){
_start:
{
lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v_nbuckets_140_; lean_object* v___x_141_; lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; 
v___x_138_ = lean_array_get_size(v_data_137_);
v___x_139_ = lean_unsigned_to_nat(2u);
v_nbuckets_140_ = lean_nat_mul(v___x_138_, v___x_139_);
v___x_141_ = lean_unsigned_to_nat(0u);
v___x_142_ = lean_box(0);
v___x_143_ = lean_mk_array(v_nbuckets_140_, v___x_142_);
v___x_144_ = lean_array_propagate_mark(v_data_137_, v___x_143_);
v___x_145_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lake_importModulesUsingCache_spec__1_spec__4_spec__6___redArg(v___x_141_, v_data_137_, v___x_144_);
return v___x_145_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lake_importModulesUsingCache_spec__1___redArg(lean_object* v_m_146_, lean_object* v_a_147_, lean_object* v_b_148_){
_start:
{
lean_object* v_size_149_; lean_object* v_buckets_150_; lean_object* v___x_152_; uint8_t v_isShared_153_; uint8_t v_isSharedCheck_201_; 
v_size_149_ = lean_ctor_get(v_m_146_, 0);
v_buckets_150_ = lean_ctor_get(v_m_146_, 1);
v_isSharedCheck_201_ = !lean_is_exclusive(v_m_146_);
if (v_isSharedCheck_201_ == 0)
{
v___x_152_ = v_m_146_;
v_isShared_153_ = v_isSharedCheck_201_;
goto v_resetjp_151_;
}
else
{
lean_inc(v_buckets_150_);
lean_inc(v_size_149_);
lean_dec(v_m_146_);
v___x_152_ = lean_box(0);
v_isShared_153_ = v_isSharedCheck_201_;
goto v_resetjp_151_;
}
v_resetjp_151_:
{
lean_object* v___x_154_; uint64_t v___y_156_; uint64_t v___x_194_; lean_object* v___x_195_; lean_object* v___x_196_; uint8_t v___x_197_; 
v___x_154_ = lean_array_get_size(v_buckets_150_);
v___x_194_ = 7ULL;
v___x_195_ = lean_unsigned_to_nat(0u);
v___x_196_ = lean_array_get_size(v_a_147_);
v___x_197_ = lean_nat_dec_lt(v___x_195_, v___x_196_);
if (v___x_197_ == 0)
{
v___y_156_ = v___x_194_;
goto v___jp_155_;
}
else
{
size_t v___x_198_; size_t v___x_199_; uint64_t v___x_200_; 
v___x_198_ = ((size_t)0ULL);
v___x_199_ = lean_usize_of_nat(v___x_196_);
v___x_200_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0_spec__1(v_a_147_, v___x_198_, v___x_199_, v___x_194_);
v___y_156_ = v___x_200_;
goto v___jp_155_;
}
v___jp_155_:
{
uint64_t v___x_157_; uint64_t v___x_158_; uint64_t v_fold_159_; uint64_t v___x_160_; uint64_t v___x_161_; uint64_t v___x_162_; size_t v___x_163_; size_t v___x_164_; size_t v___x_165_; size_t v___x_166_; size_t v___x_167_; lean_object* v_bkt_168_; uint8_t v___x_169_; 
v___x_157_ = 32ULL;
v___x_158_ = lean_uint64_shift_right(v___y_156_, v___x_157_);
v_fold_159_ = lean_uint64_xor(v___y_156_, v___x_158_);
v___x_160_ = 16ULL;
v___x_161_ = lean_uint64_shift_right(v_fold_159_, v___x_160_);
v___x_162_ = lean_uint64_xor(v_fold_159_, v___x_161_);
v___x_163_ = lean_uint64_to_usize(v___x_162_);
v___x_164_ = lean_usize_of_nat(v___x_154_);
v___x_165_ = ((size_t)1ULL);
v___x_166_ = lean_usize_sub(v___x_164_, v___x_165_);
v___x_167_ = lean_usize_land(v___x_163_, v___x_166_);
v_bkt_168_ = lean_array_uget_borrowed(v_buckets_150_, v___x_167_);
v___x_169_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lake_importModulesUsingCache_spec__1_spec__3___redArg(v_a_147_, v_bkt_168_);
if (v___x_169_ == 0)
{
lean_object* v___x_170_; lean_object* v_size_x27_171_; lean_object* v___x_172_; lean_object* v_buckets_x27_173_; lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; uint8_t v___x_179_; 
v___x_170_ = lean_unsigned_to_nat(1u);
v_size_x27_171_ = lean_nat_add(v_size_149_, v___x_170_);
lean_dec(v_size_149_);
lean_inc(v_bkt_168_);
v___x_172_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_172_, 0, v_a_147_);
lean_ctor_set(v___x_172_, 1, v_b_148_);
lean_ctor_set(v___x_172_, 2, v_bkt_168_);
v_buckets_x27_173_ = lean_array_uset(v_buckets_150_, v___x_167_, v___x_172_);
v___x_174_ = lean_unsigned_to_nat(4u);
v___x_175_ = lean_nat_mul(v_size_x27_171_, v___x_174_);
v___x_176_ = lean_unsigned_to_nat(3u);
v___x_177_ = lean_nat_div(v___x_175_, v___x_176_);
lean_dec(v___x_175_);
v___x_178_ = lean_array_get_size(v_buckets_x27_173_);
v___x_179_ = lean_nat_dec_le(v___x_177_, v___x_178_);
lean_dec(v___x_177_);
if (v___x_179_ == 0)
{
lean_object* v_val_180_; lean_object* v___x_182_; 
v_val_180_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lake_importModulesUsingCache_spec__1_spec__4___redArg(v_buckets_x27_173_);
if (v_isShared_153_ == 0)
{
lean_ctor_set(v___x_152_, 1, v_val_180_);
lean_ctor_set(v___x_152_, 0, v_size_x27_171_);
v___x_182_ = v___x_152_;
goto v_reusejp_181_;
}
else
{
lean_object* v_reuseFailAlloc_183_; 
v_reuseFailAlloc_183_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_183_, 0, v_size_x27_171_);
lean_ctor_set(v_reuseFailAlloc_183_, 1, v_val_180_);
v___x_182_ = v_reuseFailAlloc_183_;
goto v_reusejp_181_;
}
v_reusejp_181_:
{
return v___x_182_;
}
}
else
{
lean_object* v___x_185_; 
if (v_isShared_153_ == 0)
{
lean_ctor_set(v___x_152_, 1, v_buckets_x27_173_);
lean_ctor_set(v___x_152_, 0, v_size_x27_171_);
v___x_185_ = v___x_152_;
goto v_reusejp_184_;
}
else
{
lean_object* v_reuseFailAlloc_186_; 
v_reuseFailAlloc_186_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_186_, 0, v_size_x27_171_);
lean_ctor_set(v_reuseFailAlloc_186_, 1, v_buckets_x27_173_);
v___x_185_ = v_reuseFailAlloc_186_;
goto v_reusejp_184_;
}
v_reusejp_184_:
{
return v___x_185_;
}
}
}
else
{
lean_object* v___x_187_; lean_object* v_buckets_x27_188_; lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_192_; 
lean_inc(v_bkt_168_);
v___x_187_ = lean_box(0);
v_buckets_x27_188_ = lean_array_uset(v_buckets_150_, v___x_167_, v___x_187_);
v___x_189_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lake_importModulesUsingCache_spec__1_spec__5___redArg(v_a_147_, v_b_148_, v_bkt_168_);
v___x_190_ = lean_array_uset(v_buckets_x27_188_, v___x_167_, v___x_189_);
if (v_isShared_153_ == 0)
{
lean_ctor_set(v___x_152_, 1, v___x_190_);
v___x_192_ = v___x_152_;
goto v_reusejp_191_;
}
else
{
lean_object* v_reuseFailAlloc_193_; 
v_reuseFailAlloc_193_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_193_, 0, v_size_149_);
lean_ctor_set(v_reuseFailAlloc_193_, 1, v___x_190_);
v___x_192_ = v_reuseFailAlloc_193_;
goto v_reusejp_191_;
}
v_reusejp_191_:
{
return v___x_192_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0_spec__0___redArg(lean_object* v_a_202_, lean_object* v_x_203_){
_start:
{
if (!lean_is_scalar(v_x_203_))
{
lean_object* v_key_205_; lean_object* v_value_206_; lean_object* v_tail_207_; lean_object* v___x_208_; lean_object* v___x_209_; uint8_t v___x_210_; 
v_key_205_ = lean_ctor_get(v_x_203_, 0);
v_value_206_ = lean_ctor_get(v_x_203_, 1);
v_tail_207_ = lean_ctor_get(v_x_203_, 2);
v___x_208_ = lean_array_get_size(v_key_205_);
v___x_209_ = lean_array_get_size(v_a_202_);
v___x_210_ = lean_nat_dec_eq(v___x_208_, v___x_209_);
if (v___x_210_ == 0)
{
v_x_203_ = v_tail_207_;
goto _start;
}
else
{
uint8_t v___x_212_; 
v___x_212_ = l_Array_isEqvAux___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0_spec__0_spec__1___redArg(v_key_205_, v_a_202_, v___x_208_);
if (v___x_212_ == 0)
{
v_x_203_ = v_tail_207_;
goto _start;
}
else
{
lean_object* v___x_214_; 
lean_inc(v_value_206_);
v___x_214_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_214_, 0, v_value_206_);
return v___x_214_;
}
}
}
else
{
lean_object* v___x_204_; 
v___x_204_ = lean_box(0);
return v___x_204_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0_spec__0___redArg___boxed(lean_object* v_a_215_, lean_object* v_x_216_){
_start:
{
lean_object* v_res_217_; 
v_res_217_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0_spec__0___redArg(v_a_215_, v_x_216_);
lean_dec(v_x_216_);
lean_dec_ref(v_a_215_);
return v_res_217_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0___redArg(lean_object* v_m_218_, lean_object* v_a_219_){
_start:
{
lean_object* v_buckets_220_; lean_object* v___x_221_; uint64_t v___y_223_; uint64_t v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; uint8_t v___x_240_; 
v_buckets_220_ = lean_ctor_get(v_m_218_, 1);
v___x_221_ = lean_array_get_size(v_buckets_220_);
v___x_237_ = 7ULL;
v___x_238_ = lean_unsigned_to_nat(0u);
v___x_239_ = lean_array_get_size(v_a_219_);
v___x_240_ = lean_nat_dec_lt(v___x_238_, v___x_239_);
if (v___x_240_ == 0)
{
v___y_223_ = v___x_237_;
goto v___jp_222_;
}
else
{
size_t v___x_241_; size_t v___x_242_; uint64_t v___x_243_; 
v___x_241_ = ((size_t)0ULL);
v___x_242_ = lean_usize_of_nat(v___x_239_);
v___x_243_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0_spec__1(v_a_219_, v___x_241_, v___x_242_, v___x_237_);
v___y_223_ = v___x_243_;
goto v___jp_222_;
}
v___jp_222_:
{
uint64_t v___x_224_; uint64_t v___x_225_; uint64_t v_fold_226_; uint64_t v___x_227_; uint64_t v___x_228_; uint64_t v___x_229_; size_t v___x_230_; size_t v___x_231_; size_t v___x_232_; size_t v___x_233_; size_t v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; 
v___x_224_ = 32ULL;
v___x_225_ = lean_uint64_shift_right(v___y_223_, v___x_224_);
v_fold_226_ = lean_uint64_xor(v___y_223_, v___x_225_);
v___x_227_ = 16ULL;
v___x_228_ = lean_uint64_shift_right(v_fold_226_, v___x_227_);
v___x_229_ = lean_uint64_xor(v_fold_226_, v___x_228_);
v___x_230_ = lean_uint64_to_usize(v___x_229_);
v___x_231_ = lean_usize_of_nat(v___x_221_);
v___x_232_ = ((size_t)1ULL);
v___x_233_ = lean_usize_sub(v___x_231_, v___x_232_);
v___x_234_ = lean_usize_land(v___x_230_, v___x_233_);
v___x_235_ = lean_array_uget_borrowed(v_buckets_220_, v___x_234_);
v___x_236_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0_spec__0___redArg(v_a_219_, v___x_235_);
return v___x_236_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0___redArg___boxed(lean_object* v_m_244_, lean_object* v_a_245_){
_start:
{
lean_object* v_res_246_; 
v_res_246_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0___redArg(v_m_244_, v_a_245_);
lean_dec_ref(v_a_245_);
lean_dec_ref(v_m_244_);
return v_res_246_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_importModulesUsingCache(lean_object* v_imports_249_, lean_object* v_opts_250_, uint32_t v_trustLevel_251_){
_start:
{
lean_object* v___x_253_; lean_object* v___x_254_; lean_object* v___x_255_; 
v___x_253_ = l___private_Lake_Load_Lean_Elab_0__Lake_importEnvCache;
v___x_254_ = lean_st_ref_get(v___x_253_);
v___x_255_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0___redArg(v___x_254_, v_imports_249_);
lean_dec(v___x_254_);
if (lean_obj_tag(v___x_255_) == 1)
{
lean_object* v_val_256_; uint8_t v_tag_257_; 
lean_dec_ref(v_opts_250_);
lean_dec_ref(v_imports_249_);
v_val_256_ = lean_ctor_get(v___x_255_, 0);
lean_inc(v_val_256_);
lean_dec_ref_known(v___x_255_, 1);
v_tag_257_ = 0;
struct lean_results_1 _res = {v_val_256_, v_tag_257_};
return _res;
}
else
{
lean_object* v___x_258_; lean_object* v___x_259_; uint8_t v___x_260_; uint8_t v___x_261_; uint8_t v___x_262_; lean_object* v___x_263_; lean_object* v___y_264_; uint8_t v___y_265_; 
lean_dec(v___x_255_);
v___x_258_ = lean_enable_initializer_execution();
v___x_259_ = ((lean_object*)(l_Lake_importModulesUsingCache___closed__0));
v___x_260_ = 0;
v___x_261_ = 1;
v___x_262_ = 2;
v___x_263_ = lean_box(1);
lean_inc_ref(v_imports_249_);
{
struct lean_results_1 _res = l_Lean_importModules(v_imports_249_, v_opts_250_, v_trustLevel_251_, v___x_259_, v___x_260_, v___x_261_, v___x_262_, v___x_263_, v___x_260_);
v___y_264_ = _res.v0;
v___y_265_ = _res.v1;
}
if (v___y_265_ == 0)
{
lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; uint8_t v_tag_269_; 
v___x_266_ = lean_st_ref_take(v___x_253_);
lean_inc(v___y_264_);
v___x_267_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lake_importModulesUsingCache_spec__1___redArg(v___x_266_, v_imports_249_, v___y_264_);
v___x_268_ = lean_st_ref_put(v___x_253_, v___x_267_);
v_tag_269_ = 0;
struct lean_results_1 _res = {v___y_264_, v_tag_269_};
return _res;
}
else
{
lean_dec_ref(v_imports_249_);
struct lean_results_1 _res = {v___y_264_, v___y_265_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_importModulesUsingCache___boxed(lean_object* v_imports_270_, lean_object* v_opts_271_, lean_object* v_trustLevel_272_, lean_object* v_a_273_){
_start:
{
uint32_t v_trustLevel_boxed_274_; lean_object* v_res_275_; 
v_trustLevel_boxed_274_ = lean_unbox_uint32(v_trustLevel_272_);
lean_dec(v_trustLevel_272_);
{
struct lean_results_1 _res = l_Lake_importModulesUsingCache(v_imports_270_, v_opts_271_, v_trustLevel_boxed_274_);
v_res_275_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_275_, 0, _res.v0);
}
return v_res_275_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0(lean_object* v_00_u03b2_276_, lean_object* v_m_277_, lean_object* v_a_278_){
_start:
{
lean_object* v___x_279_; 
v___x_279_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0___redArg(v_m_277_, v_a_278_);
return v___x_279_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0___boxed(lean_object* v_00_u03b2_280_, lean_object* v_m_281_, lean_object* v_a_282_){
_start:
{
lean_object* v_res_283_; 
v_res_283_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0(v_00_u03b2_280_, v_m_281_, v_a_282_);
lean_dec_ref(v_a_282_);
lean_dec_ref(v_m_281_);
return v_res_283_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lake_importModulesUsingCache_spec__1(lean_object* v_00_u03b2_284_, lean_object* v_m_285_, lean_object* v_a_286_, lean_object* v_b_287_){
_start:
{
lean_object* v___x_288_; 
v___x_288_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lake_importModulesUsingCache_spec__1___redArg(v_m_285_, v_a_286_, v_b_287_);
return v___x_288_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0_spec__0(lean_object* v_00_u03b2_289_, lean_object* v_a_290_, lean_object* v_x_291_){
_start:
{
lean_object* v___x_292_; 
v___x_292_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0_spec__0___redArg(v_a_290_, v_x_291_);
return v___x_292_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0_spec__0___boxed(lean_object* v_00_u03b2_293_, lean_object* v_a_294_, lean_object* v_x_295_){
_start:
{
lean_object* v_res_296_; 
v_res_296_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0_spec__0(v_00_u03b2_293_, v_a_294_, v_x_295_);
lean_dec(v_x_295_);
lean_dec_ref(v_a_294_);
return v_res_296_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lake_importModulesUsingCache_spec__1_spec__3(lean_object* v_00_u03b2_297_, lean_object* v_a_298_, lean_object* v_x_299_){
_start:
{
uint8_t v___x_300_; 
v___x_300_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lake_importModulesUsingCache_spec__1_spec__3___redArg(v_a_298_, v_x_299_);
return v___x_300_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lake_importModulesUsingCache_spec__1_spec__3___boxed(lean_object* v_00_u03b2_301_, lean_object* v_a_302_, lean_object* v_x_303_){
_start:
{
uint8_t v_res_304_; lean_object* v_r_305_; 
v_res_304_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lake_importModulesUsingCache_spec__1_spec__3(v_00_u03b2_301_, v_a_302_, v_x_303_);
lean_dec(v_x_303_);
lean_dec_ref(v_a_302_);
v_r_305_ = lean_box(v_res_304_);
return v_r_305_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lake_importModulesUsingCache_spec__1_spec__4(lean_object* v_00_u03b2_306_, lean_object* v_data_307_){
_start:
{
lean_object* v___x_308_; 
v___x_308_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lake_importModulesUsingCache_spec__1_spec__4___redArg(v_data_307_);
return v___x_308_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lake_importModulesUsingCache_spec__1_spec__5(lean_object* v_00_u03b2_309_, lean_object* v_a_310_, lean_object* v_b_311_, lean_object* v_x_312_){
_start:
{
lean_object* v___x_313_; 
v___x_313_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lake_importModulesUsingCache_spec__1_spec__5___redArg(v_a_310_, v_b_311_, v_x_312_);
return v___x_313_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0_spec__0_spec__1(lean_object* v_xs_314_, lean_object* v_ys_315_, lean_object* v_hsz_316_, lean_object* v_x_317_, lean_object* v_x_318_){
_start:
{
uint8_t v___x_319_; 
v___x_319_ = l_Array_isEqvAux___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0_spec__0_spec__1___redArg(v_xs_314_, v_ys_315_, v_x_317_);
return v___x_319_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0_spec__0_spec__1___boxed(lean_object* v_xs_320_, lean_object* v_ys_321_, lean_object* v_hsz_322_, lean_object* v_x_323_, lean_object* v_x_324_){
_start:
{
uint8_t v_res_325_; lean_object* v_r_326_; 
v_res_325_ = l_Array_isEqvAux___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lake_importModulesUsingCache_spec__0_spec__0_spec__1(v_xs_320_, v_ys_321_, v_hsz_322_, v_x_323_, v_x_324_);
lean_dec_ref(v_ys_321_);
lean_dec_ref(v_xs_320_);
v_r_326_ = lean_box(v_res_325_);
return v_r_326_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lake_importModulesUsingCache_spec__1_spec__4_spec__6(lean_object* v_00_u03b2_327_, lean_object* v_i_328_, lean_object* v_source_329_, lean_object* v_target_330_){
_start:
{
lean_object* v___x_331_; 
v___x_331_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lake_importModulesUsingCache_spec__1_spec__4_spec__6___redArg(v_i_328_, v_source_329_, v_target_330_);
return v___x_331_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lake_importModulesUsingCache_spec__1_spec__4_spec__6_spec__7(lean_object* v_00_u03b2_332_, lean_object* v_x_333_, lean_object* v_x_334_){
_start:
{
lean_object* v___x_335_; 
v___x_335_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lake_importModulesUsingCache_spec__1_spec__4_spec__6_spec__7___redArg(v_x_333_, v_x_334_);
return v___x_335_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Lean_Elab_0__Lake_processHeader(lean_object* v_header_337_, lean_object* v_opts_338_, lean_object* v_inputCtx_339_, lean_object* v_a_340_){
_start:
{
uint8_t v___x_342_; lean_object* v_imports_343_; uint32_t v___x_344_; lean_object* v___y_345_; uint8_t v___y_346_; 
v___x_342_ = 1;
lean_inc(v_header_337_);
v_imports_343_ = l_Lean_Elab_HeaderSyntax_imports(v_header_337_, v___x_342_);
v___x_344_ = 1024;
{
struct lean_results_1 _res = l_Lake_importModulesUsingCache(v_imports_343_, v_opts_338_, v___x_344_);
v___y_345_ = _res.v0;
v___y_346_ = _res.v1;
}
if (v___y_346_ == 0)
{
lean_object* v___x_347_; uint8_t v_tag_348_; 
lean_dec_ref(v_inputCtx_339_);
lean_dec(v_header_337_);
v___x_347_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_347_, 0, v___y_345_);
lean_ctor_set(v___x_347_, 1, v_a_340_);
v_tag_348_ = 0;
struct lean_results_1 _res = {v___x_347_, v_tag_348_};
return _res;
}
else
{
lean_object* v_fileName_349_; lean_object* v_fileMap_350_; uint8_t v___x_351_; lean_object* v___y_353_; lean_object* v___x_369_; 
v_fileName_349_ = lean_ctor_get(v_inputCtx_339_, 1);
lean_inc_ref(v_fileName_349_);
v_fileMap_350_ = lean_ctor_get(v_inputCtx_339_, 2);
lean_inc_ref(v_fileMap_350_);
lean_dec_ref(v_inputCtx_339_);
v___x_351_ = 0;
v___x_369_ = l_Lean_Syntax_getPos_x3f(v_header_337_, v___x_351_);
lean_dec(v_header_337_);
if (!lean_is_scalar(v___x_369_))
{
lean_object* v_val_371_; 
v_val_371_ = lean_ctor_get(v___x_369_, 0);
lean_inc(v_val_371_);
lean_dec_ref_known(v___x_369_, 1);
v___y_353_ = v_val_371_;
goto v___jp_352_;
}
else
{
lean_object* v___x_370_; 
v___x_370_ = lean_unsigned_to_nat(0u);
v___y_353_ = v___x_370_;
goto v___jp_352_;
}
v___jp_352_:
{
lean_object* v___x_354_; lean_object* v___x_355_; uint8_t v___x_356_; lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; uint32_t v___x_363_; lean_object* v___y_364_; uint8_t v___y_365_; 
v___x_354_ = l_Lean_FileMap_toPosition(v_fileMap_350_, v___y_353_);
lean_dec(v___y_353_);
v___x_355_ = lean_box(0);
v___x_356_ = 2;
v___x_357_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_processHeader___closed__0));
v___x_358_ = lean_io_error_to_string(v___y_345_);
v___x_359_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_359_, 0, v___x_358_);
v___x_360_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_360_, 0, v___x_359_);
v___x_361_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_361_, 0, v_fileName_349_);
lean_ctor_set(v___x_361_, 1, v___x_354_);
lean_ctor_set(v___x_361_, 2, v___x_355_);
lean_ctor_set(v___x_361_, 3, v___x_357_);
lean_ctor_set(v___x_361_, 4, v___x_360_);
lean_ctor_set_uint8(v___x_361_, sizeof(void*)*5, v___x_351_);
lean_ctor_set_uint8(v___x_361_, sizeof(void*)*5 + 1, v___x_356_);
lean_ctor_set_uint8(v___x_361_, sizeof(void*)*5 + 2, v___x_351_);
v___x_362_ = l_Lean_MessageLog_add(v___x_361_, v_a_340_);
v___x_363_ = 0;
{
struct lean_results_1 _res = l_Lean_mkEmptyEnvironment(v___x_363_);
v___y_364_ = _res.v0;
v___y_365_ = _res.v1;
}
if (v___y_365_ == 0)
{
lean_object* v___x_366_; uint8_t v_tag_367_; 
v___x_366_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_366_, 0, v___y_364_);
lean_ctor_set(v___x_366_, 1, v___x_362_);
v_tag_367_ = 0;
struct lean_results_1 _res = {v___x_366_, v_tag_367_};
return _res;
}
else
{
uint8_t v_tag_368_; 
lean_dec_ref(v___x_362_);
v_tag_368_ = 1;
struct lean_results_1 _res = {v___y_364_, v_tag_368_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_processHeader___boxed(lean_object* v_header_372_, lean_object* v_opts_373_, lean_object* v_inputCtx_374_, lean_object* v_a_375_, lean_object* v_a_376_){
_start:
{
lean_object* v_res_377_; 
{
struct lean_results_1 _res = l___private_Lake_Load_Lean_Elab_0__Lake_processHeader(v_header_372_, v_opts_373_, v_inputCtx_374_, v_a_375_);
v_res_377_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_377_, 0, _res.v0);
}
return v_res_377_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile___lam__0(lean_object* v_x_382_, lean_object* v___y_383_){
_start:
{
uint8_t v_isSilent_385_; 
v_isSilent_385_ = lean_ctor_get_uint8(v_x_382_, sizeof(void*)*5 + 2);
if (v_isSilent_385_ == 0)
{
lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; 
v___x_386_ = l_Lake_LogEntry_ofMessage(v_x_382_);
v___x_387_ = lean_box(0);
v___x_388_ = lean_array_push(v___y_383_, v___x_386_);
v___x_389_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_389_, 0, v___x_387_);
lean_ctor_set(v___x_389_, 1, v___x_388_);
return v___x_389_;
}
else
{
lean_object* v___x_390_; lean_object* v___x_391_; 
lean_dec_ref(v_x_382_);
v___x_390_ = lean_box(0);
v___x_391_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_391_, 0, v___x_390_);
lean_ctor_set(v___x_391_, 1, v___y_383_);
return v___x_391_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile___lam__0___boxed(lean_object* v_x_392_, lean_object* v___y_393_, lean_object* v___y_394_){
_start:
{
lean_object* v_res_395_; 
v_res_395_ = l___private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile___lam__0(v_x_392_, v___y_393_);
return v_res_395_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile___lam__1(lean_object* v___x_396_, lean_object* v_x_397_){
_start:
{
lean_inc(v___x_396_);
return v___x_396_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile___lam__1___boxed(lean_object* v___x_398_, lean_object* v_x_399_){
_start:
{
lean_object* v_res_400_; 
v_res_400_ = l___private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile___lam__1(v___x_398_, v_x_399_);
lean_dec(v_x_399_);
lean_dec(v___x_398_);
return v_res_400_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile___lam__2(lean_object* v___x_401_, lean_object* v_x_402_){
_start:
{
lean_inc(v___x_401_);
return v___x_401_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile___lam__2___boxed(lean_object* v___x_403_, lean_object* v_x_404_){
_start:
{
lean_object* v_res_405_; 
v_res_405_ = l___private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile___lam__2(v___x_403_, v_x_404_);
lean_dec(v_x_404_);
lean_dec(v___x_403_);
return v_res_405_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile___lam__3(lean_object* v___x_406_, lean_object* v_x_407_){
_start:
{
lean_inc_ref(v___x_406_);
return v___x_406_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile___lam__3___boxed(lean_object* v___x_408_, lean_object* v_x_409_){
_start:
{
lean_object* v_res_410_; 
v_res_410_ = l___private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile___lam__3(v___x_408_, v_x_409_);
lean_dec_ref(v_x_409_);
lean_dec_ref(v___x_408_);
return v_res_410_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0_spec__2(lean_object* v_f_411_, lean_object* v_as_412_, size_t v_i_413_, size_t v_stop_414_, lean_object* v_b_415_, lean_object* v___y_416_){
_start:
{
uint8_t v___x_418_; 
v___x_418_ = lean_usize_dec_eq(v_i_413_, v_stop_414_);
if (v___x_418_ == 0)
{
lean_object* v___x_419_; lean_object* v___x_420_; 
v___x_419_ = lean_array_uget_borrowed(v_as_412_, v_i_413_);
lean_inc_ref(v_f_411_);
lean_inc(v___x_419_);
v___x_420_ = lean_apply_3(v_f_411_, v___x_419_, v___y_416_, lean_box(0));
if (lean_ptr_tag(v___x_420_) == 0)
{
lean_object* v_a_421_; lean_object* v_a_422_; size_t v___x_423_; size_t v___x_424_; 
v_a_421_ = lean_ctor_get(v___x_420_, 0);
lean_inc(v_a_421_);
v_a_422_ = lean_ctor_get(v___x_420_, 1);
lean_inc(v_a_422_);
lean_dec_ref_known(v___x_420_, 2);
v___x_423_ = ((size_t)1ULL);
v___x_424_ = lean_usize_add(v_i_413_, v___x_423_);
v_i_413_ = v___x_424_;
v_b_415_ = v_a_421_;
v___y_416_ = v_a_422_;
goto _start;
}
else
{
lean_dec_ref(v_f_411_);
return v___x_420_;
}
}
else
{
lean_object* v___x_426_; 
lean_dec_ref(v_f_411_);
v___x_426_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_426_, 0, v_b_415_);
lean_ctor_set(v___x_426_, 1, v___y_416_);
return v___x_426_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0_spec__2___boxed(lean_object* v_f_427_, lean_object* v_as_428_, lean_object* v_i_429_, lean_object* v_stop_430_, lean_object* v_b_431_, lean_object* v___y_432_, lean_object* v___y_433_){
_start:
{
size_t v_i_boxed_434_; size_t v_stop_boxed_435_; lean_object* v_res_436_; 
v_i_boxed_434_ = lean_unbox_usize(v_i_429_);
lean_dec(v_i_429_);
v_stop_boxed_435_ = lean_unbox_usize(v_stop_430_);
lean_dec(v_stop_430_);
v_res_436_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0_spec__2(v_f_427_, v_as_428_, v_i_boxed_434_, v_stop_boxed_435_, v_b_431_, v___y_432_);
lean_dec_ref(v_as_428_);
return v_res_436_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0_spec__1_spec__2(lean_object* v_f_437_, lean_object* v_x_438_, lean_object* v___y_439_){
_start:
{
if (lean_ptr_tag(v_x_438_) == 0)
{
lean_object* v_cs_441_; lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___x_444_; uint8_t v___x_445_; 
v_cs_441_ = lean_ctor_get(v_x_438_, 0);
v___x_442_ = lean_unsigned_to_nat(0u);
v___x_443_ = lean_array_get_size(v_cs_441_);
v___x_444_ = lean_box(0);
v___x_445_ = lean_nat_dec_lt(v___x_442_, v___x_443_);
if (v___x_445_ == 0)
{
lean_object* v___x_446_; 
lean_dec_ref(v_f_437_);
v___x_446_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_446_, 0, v___x_444_);
lean_ctor_set(v___x_446_, 1, v___y_439_);
return v___x_446_;
}
else
{
size_t v___x_447_; size_t v___x_448_; lean_object* v___x_449_; 
v___x_447_ = ((size_t)0ULL);
v___x_448_ = lean_usize_of_nat(v___x_443_);
v___x_449_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0_spec__1_spec__3(v_f_437_, v_cs_441_, v___x_447_, v___x_448_, v___x_444_, v___y_439_);
return v___x_449_;
}
}
else
{
lean_object* v_vs_450_; lean_object* v___x_451_; lean_object* v___x_452_; lean_object* v___x_453_; uint8_t v___x_454_; 
v_vs_450_ = lean_ctor_get(v_x_438_, 0);
v___x_451_ = lean_unsigned_to_nat(0u);
v___x_452_ = lean_array_get_size(v_vs_450_);
v___x_453_ = lean_box(0);
v___x_454_ = lean_nat_dec_lt(v___x_451_, v___x_452_);
if (v___x_454_ == 0)
{
lean_object* v___x_455_; 
lean_dec_ref(v_f_437_);
v___x_455_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_455_, 0, v___x_453_);
lean_ctor_set(v___x_455_, 1, v___y_439_);
return v___x_455_;
}
else
{
size_t v___x_456_; size_t v___x_457_; lean_object* v___x_458_; 
v___x_456_ = ((size_t)0ULL);
v___x_457_ = lean_usize_of_nat(v___x_452_);
v___x_458_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0_spec__2(v_f_437_, v_vs_450_, v___x_456_, v___x_457_, v___x_453_, v___y_439_);
return v___x_458_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0_spec__1_spec__3(lean_object* v_f_459_, lean_object* v_as_460_, size_t v_i_461_, size_t v_stop_462_, lean_object* v_b_463_, lean_object* v___y_464_){
_start:
{
uint8_t v___x_466_; 
v___x_466_ = lean_usize_dec_eq(v_i_461_, v_stop_462_);
if (v___x_466_ == 0)
{
lean_object* v___x_467_; lean_object* v___x_468_; 
v___x_467_ = lean_array_uget_borrowed(v_as_460_, v_i_461_);
lean_inc_ref(v_f_459_);
v___x_468_ = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0_spec__1_spec__2(v_f_459_, v___x_467_, v___y_464_);
if (lean_ptr_tag(v___x_468_) == 0)
{
lean_object* v_a_469_; lean_object* v_a_470_; size_t v___x_471_; size_t v___x_472_; 
v_a_469_ = lean_ctor_get(v___x_468_, 0);
lean_inc(v_a_469_);
v_a_470_ = lean_ctor_get(v___x_468_, 1);
lean_inc(v_a_470_);
lean_dec_ref_known(v___x_468_, 2);
v___x_471_ = ((size_t)1ULL);
v___x_472_ = lean_usize_add(v_i_461_, v___x_471_);
v_i_461_ = v___x_472_;
v_b_463_ = v_a_469_;
v___y_464_ = v_a_470_;
goto _start;
}
else
{
lean_dec_ref(v_f_459_);
return v___x_468_;
}
}
else
{
lean_object* v___x_474_; 
lean_dec_ref(v_f_459_);
v___x_474_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_474_, 0, v_b_463_);
lean_ctor_set(v___x_474_, 1, v___y_464_);
return v___x_474_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_f_475_, lean_object* v_as_476_, lean_object* v_i_477_, lean_object* v_stop_478_, lean_object* v_b_479_, lean_object* v___y_480_, lean_object* v___y_481_){
_start:
{
size_t v_i_boxed_482_; size_t v_stop_boxed_483_; lean_object* v_res_484_; 
v_i_boxed_482_ = lean_unbox_usize(v_i_477_);
lean_dec(v_i_477_);
v_stop_boxed_483_ = lean_unbox_usize(v_stop_478_);
lean_dec(v_stop_478_);
v_res_484_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0_spec__1_spec__3(v_f_475_, v_as_476_, v_i_boxed_482_, v_stop_boxed_483_, v_b_479_, v___y_480_);
lean_dec_ref(v_as_476_);
return v_res_484_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_f_485_, lean_object* v_x_486_, lean_object* v___y_487_, lean_object* v___y_488_){
_start:
{
lean_object* v_res_489_; 
v_res_489_ = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0_spec__1_spec__2(v_f_485_, v_x_486_, v___y_487_);
lean_dec_ref(v_x_486_);
return v_res_489_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0_spec__3(lean_object* v_f_490_, lean_object* v_t_491_, lean_object* v___y_492_){
_start:
{
lean_object* v_root_494_; lean_object* v_tail_495_; lean_object* v___x_496_; 
v_root_494_ = lean_ctor_get(v_t_491_, 0);
v_tail_495_ = lean_ctor_get(v_t_491_, 1);
lean_inc_ref(v_f_490_);
v___x_496_ = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0_spec__1_spec__2(v_f_490_, v_root_494_, v___y_492_);
if (lean_ptr_tag(v___x_496_) == 0)
{
lean_object* v_a_497_; lean_object* v___x_499_; uint8_t v_isShared_500_; uint8_t v_isSharedCheck_511_; 
v_a_497_ = lean_ctor_get(v___x_496_, 1);
v_isSharedCheck_511_ = !lean_is_exclusive(v___x_496_);
if (v_isSharedCheck_511_ == 0)
{
lean_object* v_unused_512_; 
v_unused_512_ = lean_ctor_get(v___x_496_, 0);
lean_dec(v_unused_512_);
v___x_499_ = v___x_496_;
v_isShared_500_ = v_isSharedCheck_511_;
goto v_resetjp_498_;
}
else
{
lean_inc(v_a_497_);
lean_dec(v___x_496_);
v___x_499_ = lean_box(0);
v_isShared_500_ = v_isSharedCheck_511_;
goto v_resetjp_498_;
}
v_resetjp_498_:
{
lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; uint8_t v___x_504_; 
v___x_501_ = lean_unsigned_to_nat(0u);
v___x_502_ = lean_array_get_size(v_tail_495_);
v___x_503_ = lean_box(0);
v___x_504_ = lean_nat_dec_lt(v___x_501_, v___x_502_);
if (v___x_504_ == 0)
{
lean_object* v___x_506_; 
lean_dec_ref(v_f_490_);
if (v_isShared_500_ == 0)
{
lean_ctor_set(v___x_499_, 0, v___x_503_);
v___x_506_ = v___x_499_;
goto v_reusejp_505_;
}
else
{
lean_object* v_reuseFailAlloc_507_; 
v_reuseFailAlloc_507_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_507_, 0, v___x_503_);
lean_ctor_set(v_reuseFailAlloc_507_, 1, v_a_497_);
v___x_506_ = v_reuseFailAlloc_507_;
goto v_reusejp_505_;
}
v_reusejp_505_:
{
return v___x_506_;
}
}
else
{
size_t v___x_508_; size_t v___x_509_; lean_object* v___x_510_; 
lean_del_object(v___x_499_);
v___x_508_ = ((size_t)0ULL);
v___x_509_ = lean_usize_of_nat(v___x_502_);
v___x_510_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0_spec__2(v_f_490_, v_tail_495_, v___x_508_, v___x_509_, v___x_503_, v_a_497_);
return v___x_510_;
}
}
}
else
{
lean_dec_ref(v_f_490_);
return v___x_496_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0_spec__3___boxed(lean_object* v_f_513_, lean_object* v_t_514_, lean_object* v___y_515_, lean_object* v___y_516_){
_start:
{
lean_object* v_res_517_; 
v_res_517_ = l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0_spec__3(v_f_513_, v_t_514_, v___y_515_);
lean_dec_ref(v_t_514_);
return v_res_517_;
}
}
static lean_object* _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0_spec__1___closed__0(void){
_start:
{
lean_object* v___x_518_; 
v___x_518_ = l_Lean_instInhabitedPersistentArrayNode_default___redArg();
return v___x_518_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0_spec__1(lean_object* v_f_519_, lean_object* v_x_520_, size_t v_x_521_, size_t v_x_522_, lean_object* v___y_523_){
_start:
{
if (lean_ptr_tag(v_x_520_) == 0)
{
lean_object* v_cs_525_; lean_object* v___x_526_; size_t v___x_527_; lean_object* v_j_528_; lean_object* v___x_529_; size_t v___x_530_; size_t v___x_531_; size_t v___x_532_; size_t v___x_533_; size_t v___x_534_; size_t v___x_535_; lean_object* v___x_536_; 
v_cs_525_ = lean_ctor_get(v_x_520_, 0);
v___x_526_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0_spec__1___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0_spec__1___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0_spec__1___closed__0);
v___x_527_ = lean_usize_shift_right(v_x_521_, v_x_522_);
v_j_528_ = lean_usize_to_nat(v___x_527_);
v___x_529_ = lean_array_get_borrowed(v___x_526_, v_cs_525_, v_j_528_);
v___x_530_ = ((size_t)1ULL);
v___x_531_ = lean_usize_shift_left(v___x_530_, v_x_522_);
v___x_532_ = lean_usize_sub(v___x_531_, v___x_530_);
v___x_533_ = lean_usize_land(v_x_521_, v___x_532_);
v___x_534_ = ((size_t)5ULL);
v___x_535_ = lean_usize_sub(v_x_522_, v___x_534_);
lean_inc_ref(v_f_519_);
v___x_536_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0_spec__1(v_f_519_, v___x_529_, v___x_533_, v___x_535_, v___y_523_);
if (lean_ptr_tag(v___x_536_) == 0)
{
lean_object* v_a_537_; lean_object* v___x_539_; uint8_t v_isShared_540_; uint8_t v_isSharedCheck_552_; 
v_a_537_ = lean_ctor_get(v___x_536_, 1);
v_isSharedCheck_552_ = !lean_is_exclusive(v___x_536_);
if (v_isSharedCheck_552_ == 0)
{
lean_object* v_unused_553_; 
v_unused_553_ = lean_ctor_get(v___x_536_, 0);
lean_dec(v_unused_553_);
v___x_539_ = v___x_536_;
v_isShared_540_ = v_isSharedCheck_552_;
goto v_resetjp_538_;
}
else
{
lean_inc(v_a_537_);
lean_dec(v___x_536_);
v___x_539_ = lean_box(0);
v_isShared_540_ = v_isSharedCheck_552_;
goto v_resetjp_538_;
}
v_resetjp_538_:
{
lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; uint8_t v___x_545_; 
v___x_541_ = lean_unsigned_to_nat(1u);
v___x_542_ = lean_nat_add(v_j_528_, v___x_541_);
lean_dec(v_j_528_);
v___x_543_ = lean_array_get_size(v_cs_525_);
v___x_544_ = lean_box(0);
v___x_545_ = lean_nat_dec_lt(v___x_542_, v___x_543_);
if (v___x_545_ == 0)
{
lean_object* v___x_547_; 
lean_dec(v___x_542_);
lean_dec_ref(v_f_519_);
if (v_isShared_540_ == 0)
{
lean_ctor_set(v___x_539_, 0, v___x_544_);
v___x_547_ = v___x_539_;
goto v_reusejp_546_;
}
else
{
lean_object* v_reuseFailAlloc_548_; 
v_reuseFailAlloc_548_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_548_, 0, v___x_544_);
lean_ctor_set(v_reuseFailAlloc_548_, 1, v_a_537_);
v___x_547_ = v_reuseFailAlloc_548_;
goto v_reusejp_546_;
}
v_reusejp_546_:
{
return v___x_547_;
}
}
else
{
size_t v___x_549_; size_t v___x_550_; lean_object* v___x_551_; 
lean_del_object(v___x_539_);
v___x_549_ = lean_usize_of_nat(v___x_542_);
lean_dec(v___x_542_);
v___x_550_ = lean_usize_of_nat(v___x_543_);
v___x_551_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0_spec__1_spec__3(v_f_519_, v_cs_525_, v___x_549_, v___x_550_, v___x_544_, v_a_537_);
return v___x_551_;
}
}
}
else
{
lean_dec(v_j_528_);
lean_dec_ref(v_f_519_);
return v___x_536_;
}
}
else
{
lean_object* v_vs_554_; lean_object* v___x_555_; lean_object* v___x_556_; lean_object* v___x_557_; uint8_t v___x_558_; 
v_vs_554_ = lean_ctor_get(v_x_520_, 0);
v___x_555_ = lean_usize_to_nat(v_x_521_);
v___x_556_ = lean_array_get_size(v_vs_554_);
v___x_557_ = lean_box(0);
v___x_558_ = lean_nat_dec_lt(v___x_555_, v___x_556_);
if (v___x_558_ == 0)
{
lean_object* v___x_559_; 
lean_dec(v___x_555_);
lean_dec_ref(v_f_519_);
v___x_559_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_559_, 0, v___x_557_);
lean_ctor_set(v___x_559_, 1, v___y_523_);
return v___x_559_;
}
else
{
size_t v___x_560_; size_t v___x_561_; lean_object* v___x_562_; 
v___x_560_ = lean_usize_of_nat(v___x_555_);
lean_dec(v___x_555_);
v___x_561_ = lean_usize_of_nat(v___x_556_);
v___x_562_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0_spec__2(v_f_519_, v_vs_554_, v___x_560_, v___x_561_, v___x_557_, v___y_523_);
return v___x_562_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0_spec__1___boxed(lean_object* v_f_563_, lean_object* v_x_564_, lean_object* v_x_565_, lean_object* v_x_566_, lean_object* v___y_567_, lean_object* v___y_568_){
_start:
{
size_t v_x_9597__boxed_569_; size_t v_x_9598__boxed_570_; lean_object* v_res_571_; 
v_x_9597__boxed_569_ = lean_unbox_usize(v_x_565_);
lean_dec(v_x_565_);
v_x_9598__boxed_570_ = lean_unbox_usize(v_x_566_);
lean_dec(v_x_566_);
v_res_571_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0_spec__1(v_f_563_, v_x_564_, v_x_9597__boxed_569_, v_x_9598__boxed_570_, v___y_567_);
lean_dec_ref(v_x_564_);
return v_res_571_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0(lean_object* v_f_572_, lean_object* v_t_573_, lean_object* v_start_574_, lean_object* v___y_575_){
_start:
{
lean_object* v___x_577_; uint8_t v___x_578_; 
v___x_577_ = lean_unsigned_to_nat(0u);
v___x_578_ = lean_nat_dec_eq(v_start_574_, v___x_577_);
if (v___x_578_ == 0)
{
lean_object* v_root_579_; lean_object* v_tail_580_; size_t v_shift_581_; lean_object* v_tailOff_582_; uint8_t v___x_583_; 
v_root_579_ = lean_ctor_get(v_t_573_, 0);
v_tail_580_ = lean_ctor_get(v_t_573_, 1);
v_shift_581_ = lean_ctor_get_usize(v_t_573_, 4);
v_tailOff_582_ = lean_ctor_get(v_t_573_, 3);
v___x_583_ = lean_nat_dec_le(v_tailOff_582_, v_start_574_);
if (v___x_583_ == 0)
{
size_t v___x_584_; lean_object* v___x_585_; 
v___x_584_ = lean_usize_of_nat(v_start_574_);
lean_inc_ref(v_f_572_);
v___x_585_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0_spec__1(v_f_572_, v_root_579_, v___x_584_, v_shift_581_, v___y_575_);
if (lean_ptr_tag(v___x_585_) == 0)
{
lean_object* v_a_586_; lean_object* v___x_588_; uint8_t v_isShared_589_; uint8_t v_isSharedCheck_599_; 
v_a_586_ = lean_ctor_get(v___x_585_, 1);
v_isSharedCheck_599_ = !lean_is_exclusive(v___x_585_);
if (v_isSharedCheck_599_ == 0)
{
lean_object* v_unused_600_; 
v_unused_600_ = lean_ctor_get(v___x_585_, 0);
lean_dec(v_unused_600_);
v___x_588_ = v___x_585_;
v_isShared_589_ = v_isSharedCheck_599_;
goto v_resetjp_587_;
}
else
{
lean_inc(v_a_586_);
lean_dec(v___x_585_);
v___x_588_ = lean_box(0);
v_isShared_589_ = v_isSharedCheck_599_;
goto v_resetjp_587_;
}
v_resetjp_587_:
{
lean_object* v___x_590_; lean_object* v___x_591_; uint8_t v___x_592_; 
v___x_590_ = lean_array_get_size(v_tail_580_);
v___x_591_ = lean_box(0);
v___x_592_ = lean_nat_dec_lt(v___x_577_, v___x_590_);
if (v___x_592_ == 0)
{
lean_object* v___x_594_; 
lean_dec_ref(v_f_572_);
if (v_isShared_589_ == 0)
{
lean_ctor_set(v___x_588_, 0, v___x_591_);
v___x_594_ = v___x_588_;
goto v_reusejp_593_;
}
else
{
lean_object* v_reuseFailAlloc_595_; 
v_reuseFailAlloc_595_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_595_, 0, v___x_591_);
lean_ctor_set(v_reuseFailAlloc_595_, 1, v_a_586_);
v___x_594_ = v_reuseFailAlloc_595_;
goto v_reusejp_593_;
}
v_reusejp_593_:
{
return v___x_594_;
}
}
else
{
size_t v___x_596_; size_t v___x_597_; lean_object* v___x_598_; 
lean_del_object(v___x_588_);
v___x_596_ = ((size_t)0ULL);
v___x_597_ = lean_usize_of_nat(v___x_590_);
v___x_598_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0_spec__2(v_f_572_, v_tail_580_, v___x_596_, v___x_597_, v___x_591_, v_a_586_);
return v___x_598_;
}
}
}
else
{
lean_dec_ref(v_f_572_);
return v___x_585_;
}
}
else
{
lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; uint8_t v___x_604_; 
v___x_601_ = lean_nat_sub(v_start_574_, v_tailOff_582_);
v___x_602_ = lean_array_get_size(v_tail_580_);
v___x_603_ = lean_box(0);
v___x_604_ = lean_nat_dec_lt(v___x_601_, v___x_602_);
if (v___x_604_ == 0)
{
lean_object* v___x_605_; 
lean_dec(v___x_601_);
lean_dec_ref(v_f_572_);
v___x_605_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_605_, 0, v___x_603_);
lean_ctor_set(v___x_605_, 1, v___y_575_);
return v___x_605_;
}
else
{
size_t v___x_606_; size_t v___x_607_; lean_object* v___x_608_; 
v___x_606_ = lean_usize_of_nat(v___x_601_);
lean_dec(v___x_601_);
v___x_607_ = lean_usize_of_nat(v___x_602_);
v___x_608_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0_spec__2(v_f_572_, v_tail_580_, v___x_606_, v___x_607_, v___x_603_, v___y_575_);
return v___x_608_;
}
}
}
else
{
lean_object* v___x_609_; 
v___x_609_ = l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0_spec__3(v_f_572_, v_t_573_, v___y_575_);
return v___x_609_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0___boxed(lean_object* v_f_610_, lean_object* v_t_611_, lean_object* v_start_612_, lean_object* v___y_613_, lean_object* v___y_614_){
_start:
{
lean_object* v_res_615_; 
v_res_615_ = l_Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0(v_f_610_, v_t_611_, v_start_612_, v___y_613_);
lean_dec(v_start_612_);
lean_dec_ref(v_t_611_);
return v_res_615_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0(lean_object* v_log_616_, lean_object* v_f_617_, lean_object* v___y_618_){
_start:
{
lean_object* v_unreported_620_; lean_object* v___x_621_; lean_object* v___x_622_; 
v_unreported_620_ = lean_ctor_get(v_log_616_, 1);
v___x_621_ = lean_unsigned_to_nat(0u);
v___x_622_ = l_Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0_spec__0(v_f_617_, v_unreported_620_, v___x_621_, v___y_618_);
return v___x_622_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0___boxed(lean_object* v_log_623_, lean_object* v_f_624_, lean_object* v___y_625_, lean_object* v___y_626_){
_start:
{
lean_object* v_res_627_; 
v_res_627_ = l_Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0(v_log_623_, v_f_624_, v___y_625_);
lean_dec_ref(v_log_623_);
return v_res_627_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile(lean_object* v_pkgIdx_630_, lean_object* v_pkgName_631_, lean_object* v_pkgDir_632_, lean_object* v_lakeOpts_633_, lean_object* v_leanOpts_634_, lean_object* v_configFile_635_, lean_object* v_a_636_){
_start:
{
lean_object* v___f_638_; lean_object* v___y_639_; uint8_t v___y_640_; 
v___f_638_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile___closed__0));
{
struct lean_results_1 _res = l_IO_FS_readFile(v_configFile_635_);
v___y_639_ = _res.v0;
v___y_640_ = _res.v1;
}
if (v___y_640_ == 0)
{
uint8_t v___x_641_; lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_644_; lean_object* v___y_645_; uint8_t v___y_646_; 
v___x_641_ = 1;
v___x_642_ = lean_string_utf8_byte_size(v___y_639_);
lean_inc_ref(v_configFile_635_);
v___x_643_ = l_Lean_Parser_mkInputContext___redArg(v___y_639_, v_configFile_635_, v___x_641_, v___x_642_);
v___x_644_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v___x_643_);
{
struct lean_results_1 _res = l_Lean_Parser_parseHeader(v___x_643_, v___x_644_);
v___y_645_ = _res.v0;
v___y_646_ = _res.v1;
}
if (v___y_646_ == 0)
{
lean_object* v_snd_647_; lean_object* v_fst_648_; lean_object* v_fst_649_; lean_object* v_snd_650_; lean_object* v___x_652_; uint8_t v_isShared_653_; uint8_t v_isSharedCheck_750_; 
v_snd_647_ = lean_ctor_get(v___y_645_, 1);
lean_inc(v_snd_647_);
v_fst_648_ = lean_ctor_get(v___y_645_, 0);
lean_inc(v_fst_648_);
lean_dec(v___y_645_);
v_fst_649_ = lean_ctor_get(v_snd_647_, 0);
v_snd_650_ = lean_ctor_get(v_snd_647_, 1);
v_isSharedCheck_750_ = !lean_is_exclusive(v_snd_647_);
if (v_isSharedCheck_750_ == 0)
{
v___x_652_ = v_snd_647_;
v_isShared_653_ = v_isSharedCheck_750_;
goto v_resetjp_651_;
}
else
{
lean_inc(v_snd_650_);
lean_inc(v_fst_649_);
lean_dec(v_snd_647_);
v___x_652_ = lean_box(0);
v_isShared_653_ = v_isSharedCheck_750_;
goto v_resetjp_651_;
}
v_resetjp_651_:
{
lean_object* v___y_654_; uint8_t v___y_655_; 
lean_inc_ref(v___x_643_);
lean_inc_ref(v_leanOpts_634_);
{
struct lean_results_1 _res = l___private_Lake_Load_Lean_Elab_0__Lake_processHeader(v_fst_648_, v_leanOpts_634_, v___x_643_, v_snd_650_);
v___y_654_ = _res.v0;
v___y_655_ = _res.v1;
}
if (v___y_655_ == 0)
{
lean_object* v_fst_656_; lean_object* v_snd_657_; lean_object* v___x_659_; uint8_t v_isShared_660_; uint8_t v_isSharedCheck_741_; 
v_fst_656_ = lean_ctor_get(v___y_654_, 0);
v_snd_657_ = lean_ctor_get(v___y_654_, 1);
v_isSharedCheck_741_ = !lean_is_exclusive(v___y_654_);
if (v_isSharedCheck_741_ == 0)
{
v___x_659_ = v___y_654_;
v_isShared_660_ = v_isSharedCheck_741_;
goto v_resetjp_658_;
}
else
{
lean_inc(v_snd_657_);
lean_inc(v_fst_656_);
lean_dec(v___y_654_);
v___x_659_ = lean_box(0);
v_isShared_660_ = v_isSharedCheck_741_;
goto v_resetjp_658_;
}
v_resetjp_658_:
{
lean_object* v___y_662_; lean_object* v___y_707_; lean_object* v___y_718_; lean_object* v___x_728_; lean_object* v_asyncMode_729_; uint8_t v_logWrites_730_; lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_734_; 
v___x_728_ = l_Lake_nameExt;
v_asyncMode_729_ = lean_ctor_get(v___x_728_, 2);
v_logWrites_730_ = lean_ctor_get_uint8(v___x_728_, sizeof(void*)*6);
v___x_731_ = ((lean_object*)(l_Lake_configModuleName));
v___x_732_ = l_Lean_Environment_setMainModule(v_fst_656_, v___x_731_);
if (v_isShared_660_ == 0)
{
lean_ctor_set(v___x_659_, 1, v_pkgName_631_);
lean_ctor_set(v___x_659_, 0, v_pkgIdx_630_);
v___x_734_ = v___x_659_;
goto v_reusejp_733_;
}
else
{
lean_object* v_reuseFailAlloc_740_; 
v_reuseFailAlloc_740_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_740_, 0, v_pkgIdx_630_);
lean_ctor_set(v_reuseFailAlloc_740_, 1, v_pkgName_631_);
v___x_734_ = v_reuseFailAlloc_740_;
goto v_reusejp_733_;
}
v___jp_661_:
{
lean_object* v___x_663_; lean_object* v___y_664_; uint8_t v___y_665_; 
v___x_663_ = l_Lean_Elab_Command_mkState(v___y_662_, v_snd_657_, v_leanOpts_634_);
{
struct lean_results_1 _res = l_Lean_Elab_IO_processCommands(v___x_643_, v_fst_649_, v___x_663_);
v___y_664_ = _res.v0;
v___y_665_ = _res.v1;
}
if (v___y_665_ == 0)
{
lean_object* v_commandState_666_; lean_object* v_env_667_; lean_object* v_messages_668_; lean_object* v___x_669_; 
lean_del_object(v___x_652_);
v_commandState_666_ = lean_ctor_get(v___y_664_, 0);
lean_inc_ref(v_commandState_666_);
lean_dec(v___y_664_);
v_env_667_ = lean_ctor_get(v_commandState_666_, 0);
lean_inc_ref(v_env_667_);
v_messages_668_ = lean_ctor_get(v_commandState_666_, 1);
lean_inc_ref(v_messages_668_);
lean_dec_ref(v_commandState_666_);
v___x_669_ = l_Lean_MessageLog_forM___at___00__private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile_spec__0(v_messages_668_, v___f_638_, v_a_636_);
if (lean_ptr_tag(v___x_669_) == 0)
{
lean_object* v_a_670_; lean_object* v___x_672_; uint8_t v_isShared_673_; uint8_t v_isSharedCheck_687_; 
v_a_670_ = lean_ctor_get(v___x_669_, 1);
v_isSharedCheck_687_ = !lean_is_exclusive(v___x_669_);
if (v_isSharedCheck_687_ == 0)
{
lean_object* v_unused_688_; 
v_unused_688_ = lean_ctor_get(v___x_669_, 0);
lean_dec(v_unused_688_);
v___x_672_ = v___x_669_;
v_isShared_673_ = v_isSharedCheck_687_;
goto v_resetjp_671_;
}
else
{
lean_inc(v_a_670_);
lean_dec(v___x_669_);
v___x_672_ = lean_box(0);
v_isShared_673_ = v_isSharedCheck_687_;
goto v_resetjp_671_;
}
v_resetjp_671_:
{
uint8_t v___x_674_; 
v___x_674_ = l_Lean_MessageLog_hasErrors(v_messages_668_);
lean_dec_ref(v_messages_668_);
if (v___x_674_ == 0)
{
lean_object* v___x_676_; 
lean_dec_ref(v_configFile_635_);
if (v_isShared_673_ == 0)
{
lean_ctor_set(v___x_672_, 0, v_env_667_);
v___x_676_ = v___x_672_;
goto v_reusejp_675_;
}
else
{
lean_object* v_reuseFailAlloc_677_; 
v_reuseFailAlloc_677_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_677_, 0, v_env_667_);
lean_ctor_set(v_reuseFailAlloc_677_, 1, v_a_670_);
v___x_676_ = v_reuseFailAlloc_677_;
goto v_reusejp_675_;
}
v_reusejp_675_:
{
return v___x_676_;
}
}
else
{
lean_object* v___x_678_; lean_object* v___x_679_; uint8_t v___x_680_; lean_object* v___x_681_; lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_685_; 
lean_dec_ref(v_env_667_);
v___x_678_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile___closed__1));
v___x_679_ = lean_string_append(v_configFile_635_, v___x_678_);
v___x_680_ = 3;
v___x_681_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_681_, 0, v___x_679_);
lean_ctor_set_uint8(v___x_681_, sizeof(void*)*1, v___x_680_);
v___x_682_ = lean_array_get_size(v_a_670_);
v___x_683_ = lean_array_push(v_a_670_, v___x_681_);
if (v_isShared_673_ == 0)
{
lean_ctor_set_tag(v___x_672_, 1);
lean_ctor_set(v___x_672_, 1, v___x_683_);
lean_ctor_set(v___x_672_, 0, v___x_682_);
v___x_685_ = v___x_672_;
goto v_reusejp_684_;
}
else
{
lean_object* v_reuseFailAlloc_686_; 
v_reuseFailAlloc_686_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_686_, 0, v___x_682_);
lean_ctor_set(v_reuseFailAlloc_686_, 1, v___x_683_);
v___x_685_ = v_reuseFailAlloc_686_;
goto v_reusejp_684_;
}
v_reusejp_684_:
{
return v___x_685_;
}
}
}
}
else
{
lean_object* v_a_689_; lean_object* v_a_690_; lean_object* v___x_692_; uint8_t v_isShared_693_; uint8_t v_isSharedCheck_697_; 
lean_dec_ref(v_messages_668_);
lean_dec_ref(v_env_667_);
lean_dec_ref(v_configFile_635_);
v_a_689_ = lean_ctor_get(v___x_669_, 0);
v_a_690_ = lean_ctor_get(v___x_669_, 1);
v_isSharedCheck_697_ = !lean_is_exclusive(v___x_669_);
if (v_isSharedCheck_697_ == 0)
{
v___x_692_ = v___x_669_;
v_isShared_693_ = v_isSharedCheck_697_;
goto v_resetjp_691_;
}
else
{
lean_inc(v_a_690_);
lean_inc(v_a_689_);
lean_dec(v___x_669_);
v___x_692_ = lean_box(0);
v_isShared_693_ = v_isSharedCheck_697_;
goto v_resetjp_691_;
}
v_resetjp_691_:
{
lean_object* v___x_695_; 
if (v_isShared_693_ == 0)
{
v___x_695_ = v___x_692_;
goto v_reusejp_694_;
}
else
{
lean_object* v_reuseFailAlloc_696_; 
v_reuseFailAlloc_696_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_696_, 0, v_a_689_);
lean_ctor_set(v_reuseFailAlloc_696_, 1, v_a_690_);
v___x_695_ = v_reuseFailAlloc_696_;
goto v_reusejp_694_;
}
v_reusejp_694_:
{
return v___x_695_;
}
}
}
}
else
{
lean_object* v___x_698_; uint8_t v___x_699_; lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v___x_702_; lean_object* v___x_704_; 
lean_dec_ref(v_configFile_635_);
v___x_698_ = lean_io_error_to_string(v___y_664_);
v___x_699_ = 3;
v___x_700_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_700_, 0, v___x_698_);
lean_ctor_set_uint8(v___x_700_, sizeof(void*)*1, v___x_699_);
v___x_701_ = lean_array_get_size(v_a_636_);
v___x_702_ = lean_array_push(v_a_636_, v___x_700_);
if (v_isShared_653_ == 0)
{
lean_ctor_set_tag(v___x_652_, 1);
lean_ctor_set(v___x_652_, 1, v___x_702_);
lean_ctor_set(v___x_652_, 0, v___x_701_);
v___x_704_ = v___x_652_;
goto v_reusejp_703_;
}
else
{
lean_object* v_reuseFailAlloc_705_; 
v_reuseFailAlloc_705_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_705_, 0, v___x_701_);
lean_ctor_set(v_reuseFailAlloc_705_, 1, v___x_702_);
v___x_704_ = v_reuseFailAlloc_705_;
goto v_reusejp_703_;
}
v_reusejp_703_:
{
return v___x_704_;
}
}
}
v___jp_706_:
{
lean_object* v___x_708_; lean_object* v_asyncMode_709_; uint8_t v_logWrites_710_; lean_object* v___x_711_; lean_object* v___f_712_; lean_object* v___x_713_; 
v___x_708_ = l_Lake_optsExt;
v_asyncMode_709_ = lean_ctor_get(v___x_708_, 2);
v_logWrites_710_ = lean_ctor_get_uint8(v___x_708_, sizeof(void*)*6);
v___x_711_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_711_, 0, v_lakeOpts_633_);
v___f_712_ = lean_alloc_closure((void*)(l___private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile___lam__1___boxed), 2, 1);
lean_closure_set(v___f_712_, 0, v___x_711_);
v___x_713_ = lean_box(0);
if (v_logWrites_710_ == 0)
{
lean_object* v___x_714_; 
v___x_714_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v___x_708_, v___y_707_, v___f_712_, v_asyncMode_709_, v___x_713_, v___x_641_);
v___y_662_ = v___x_714_;
goto v___jp_661_;
}
else
{
lean_object* v___x_715_; lean_object* v___x_716_; 
v___x_715_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v___x_708_, v___y_707_);
lean_dec_ref(v___y_707_);
v___x_716_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v___x_708_, v___x_715_, v___f_712_, v_asyncMode_709_, v___x_713_, v___x_641_);
v___y_662_ = v___x_716_;
goto v___jp_661_;
}
}
v___jp_717_:
{
lean_object* v___x_719_; lean_object* v_asyncMode_720_; uint8_t v_logWrites_721_; lean_object* v___x_722_; lean_object* v___f_723_; lean_object* v___x_724_; 
v___x_719_ = l_Lake_dirExt;
v_asyncMode_720_ = lean_ctor_get(v___x_719_, 2);
v_logWrites_721_ = lean_ctor_get_uint8(v___x_719_, sizeof(void*)*6);
v___x_722_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_722_, 0, v_pkgDir_632_);
v___f_723_ = lean_alloc_closure((void*)(l___private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile___lam__2___boxed), 2, 1);
lean_closure_set(v___f_723_, 0, v___x_722_);
v___x_724_ = lean_box(0);
if (v_logWrites_721_ == 0)
{
lean_object* v___x_725_; 
v___x_725_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v___x_719_, v___y_718_, v___f_723_, v_asyncMode_720_, v___x_724_, v___x_641_);
v___y_707_ = v___x_725_;
goto v___jp_706_;
}
else
{
lean_object* v___x_726_; lean_object* v___x_727_; 
v___x_726_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v___x_719_, v___y_718_);
lean_dec_ref(v___y_718_);
v___x_727_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v___x_719_, v___x_726_, v___f_723_, v_asyncMode_720_, v___x_724_, v___x_641_);
v___y_707_ = v___x_727_;
goto v___jp_706_;
}
}
v_reusejp_733_:
{
lean_object* v___f_735_; lean_object* v___x_736_; 
v___f_735_ = lean_alloc_closure((void*)(l___private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile___lam__3___boxed), 2, 1);
lean_closure_set(v___f_735_, 0, v___x_734_);
v___x_736_ = lean_box(0);
if (v_logWrites_730_ == 0)
{
lean_object* v___x_737_; 
v___x_737_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v___x_728_, v___x_732_, v___f_735_, v_asyncMode_729_, v___x_736_, v___x_641_);
v___y_718_ = v___x_737_;
goto v___jp_717_;
}
else
{
lean_object* v___x_738_; lean_object* v___x_739_; 
v___x_738_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v___x_728_, v___x_732_);
lean_dec_ref(v___x_732_);
v___x_739_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v___x_728_, v___x_738_, v___f_735_, v_asyncMode_729_, v___x_736_, v___x_641_);
v___y_718_ = v___x_739_;
goto v___jp_717_;
}
}
}
}
else
{
lean_object* v___x_742_; uint8_t v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___x_748_; 
lean_dec(v_fst_649_);
lean_dec_ref(v___x_643_);
lean_dec_ref(v_configFile_635_);
lean_dec_ref(v_leanOpts_634_);
lean_dec(v_lakeOpts_633_);
lean_dec_ref(v_pkgDir_632_);
lean_dec(v_pkgName_631_);
lean_dec(v_pkgIdx_630_);
v___x_742_ = lean_io_error_to_string(v___y_654_);
v___x_743_ = 3;
v___x_744_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_744_, 0, v___x_742_);
lean_ctor_set_uint8(v___x_744_, sizeof(void*)*1, v___x_743_);
v___x_745_ = lean_array_get_size(v_a_636_);
v___x_746_ = lean_array_push(v_a_636_, v___x_744_);
if (v_isShared_653_ == 0)
{
lean_ctor_set_tag(v___x_652_, 1);
lean_ctor_set(v___x_652_, 1, v___x_746_);
lean_ctor_set(v___x_652_, 0, v___x_745_);
v___x_748_ = v___x_652_;
goto v_reusejp_747_;
}
else
{
lean_object* v_reuseFailAlloc_749_; 
v_reuseFailAlloc_749_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_749_, 0, v___x_745_);
lean_ctor_set(v_reuseFailAlloc_749_, 1, v___x_746_);
v___x_748_ = v_reuseFailAlloc_749_;
goto v_reusejp_747_;
}
v_reusejp_747_:
{
return v___x_748_;
}
}
}
}
else
{
lean_object* v___x_751_; uint8_t v___x_752_; lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___x_756_; 
lean_dec_ref(v___x_643_);
lean_dec_ref(v_configFile_635_);
lean_dec_ref(v_leanOpts_634_);
lean_dec(v_lakeOpts_633_);
lean_dec_ref(v_pkgDir_632_);
lean_dec(v_pkgName_631_);
lean_dec(v_pkgIdx_630_);
v___x_751_ = lean_io_error_to_string(v___y_645_);
v___x_752_ = 3;
v___x_753_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_753_, 0, v___x_751_);
lean_ctor_set_uint8(v___x_753_, sizeof(void*)*1, v___x_752_);
v___x_754_ = lean_array_get_size(v_a_636_);
v___x_755_ = lean_array_push(v_a_636_, v___x_753_);
v___x_756_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_756_, 0, v___x_754_);
lean_ctor_set(v___x_756_, 1, v___x_755_);
return v___x_756_;
}
}
else
{
lean_object* v___x_757_; uint8_t v___x_758_; lean_object* v___x_759_; lean_object* v___x_760_; lean_object* v___x_761_; lean_object* v___x_762_; 
lean_dec_ref(v_configFile_635_);
lean_dec_ref(v_leanOpts_634_);
lean_dec(v_lakeOpts_633_);
lean_dec_ref(v_pkgDir_632_);
lean_dec(v_pkgName_631_);
lean_dec(v_pkgIdx_630_);
v___x_757_ = lean_io_error_to_string(v___y_639_);
v___x_758_ = 3;
v___x_759_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_759_, 0, v___x_757_);
lean_ctor_set_uint8(v___x_759_, sizeof(void*)*1, v___x_758_);
v___x_760_ = lean_array_get_size(v_a_636_);
v___x_761_ = lean_array_push(v_a_636_, v___x_759_);
v___x_762_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_762_, 0, v___x_760_);
lean_ctor_set(v___x_762_, 1, v___x_761_);
return v___x_762_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile___boxed(lean_object* v_pkgIdx_763_, lean_object* v_pkgName_764_, lean_object* v_pkgDir_765_, lean_object* v_lakeOpts_766_, lean_object* v_leanOpts_767_, lean_object* v_configFile_768_, lean_object* v_a_769_, lean_object* v_a_770_){
_start:
{
lean_object* v_res_771_; 
v_res_771_ = l___private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile(v_pkgIdx_763_, v_pkgName_764_, v_pkgDir_765_, v_lakeOpts_766_, v_leanOpts_767_, v_configFile_768_, v_a_769_);
return v_res_771_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_addToEnv___boxed(lean_object* v_env_774_, lean_object* v_x_00___x40_Lake_Load_Lean_Elab_1076801777____hygCtx___hyg_775_){
_start:
{
lean_object* v_res_776_; 
v_res_776_ = lake_environment_add(v_env_774_, v_x_00___x40_Lake_Load_Lean_Elab_1076801777____hygCtx___hyg_775_);
return v_res_776_;
}
}
static lean_object* _init_l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__3(void){
_start:
{
lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___x_784_; 
v___x_782_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__2));
v___x_783_ = l_Lean_NameSet_empty;
v___x_784_ = l_Lean_NameSet_insert(v___x_783_, v___x_782_);
return v___x_784_;
}
}
static lean_object* _init_l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__6(void){
_start:
{
lean_object* v___x_789_; lean_object* v___x_790_; lean_object* v___x_791_; 
v___x_789_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__5));
v___x_790_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__3, &l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__3_once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__3);
v___x_791_ = l_Lean_NameSet_insert(v___x_790_, v___x_789_);
return v___x_791_;
}
}
static lean_object* _init_l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__9(void){
_start:
{
lean_object* v___x_796_; lean_object* v___x_797_; lean_object* v___x_798_; 
v___x_796_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__8));
v___x_797_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__6, &l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__6_once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__6);
v___x_798_ = l_Lean_NameSet_insert(v___x_797_, v___x_796_);
return v___x_798_;
}
}
static lean_object* _init_l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__12(void){
_start:
{
lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v___x_805_; 
v___x_803_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__11));
v___x_804_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__9, &l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__9_once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__9);
v___x_805_ = l_Lean_NameSet_insert(v___x_804_, v___x_803_);
return v___x_805_;
}
}
static lean_object* _init_l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__15(void){
_start:
{
lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v___x_812_; 
v___x_810_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__14));
v___x_811_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__12, &l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__12_once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__12);
v___x_812_ = l_Lean_NameSet_insert(v___x_811_, v___x_810_);
return v___x_812_;
}
}
static lean_object* _init_l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__18(void){
_start:
{
lean_object* v___x_817_; lean_object* v___x_818_; lean_object* v___x_819_; 
v___x_817_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__17));
v___x_818_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__15, &l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__15_once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__15);
v___x_819_ = l_Lean_NameSet_insert(v___x_818_, v___x_817_);
return v___x_819_;
}
}
static lean_object* _init_l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__21(void){
_start:
{
lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; 
v___x_824_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__20));
v___x_825_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__18, &l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__18_once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__18);
v___x_826_ = l_Lean_NameSet_insert(v___x_825_, v___x_824_);
return v___x_826_;
}
}
static lean_object* _init_l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__24(void){
_start:
{
lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; 
v___x_831_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__23));
v___x_832_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__21, &l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__21_once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__21);
v___x_833_ = l_Lean_NameSet_insert(v___x_832_, v___x_831_);
return v___x_833_;
}
}
static lean_object* _init_l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__27(void){
_start:
{
lean_object* v___x_838_; lean_object* v___x_839_; lean_object* v___x_840_; 
v___x_838_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__26));
v___x_839_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__24, &l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__24_once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__24);
v___x_840_ = l_Lean_NameSet_insert(v___x_839_, v___x_838_);
return v___x_840_;
}
}
static lean_object* _init_l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__30(void){
_start:
{
lean_object* v___x_845_; lean_object* v___x_846_; lean_object* v___x_847_; 
v___x_845_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__29));
v___x_846_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__27, &l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__27_once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__27);
v___x_847_ = l_Lean_NameSet_insert(v___x_846_, v___x_845_);
return v___x_847_;
}
}
static lean_object* _init_l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__33(void){
_start:
{
lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; 
v___x_852_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__32));
v___x_853_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__30, &l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__30_once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__30);
v___x_854_ = l_Lean_NameSet_insert(v___x_853_, v___x_852_);
return v___x_854_;
}
}
static lean_object* _init_l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__36(void){
_start:
{
lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___x_861_; 
v___x_859_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__35));
v___x_860_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__33, &l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__33_once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__33);
v___x_861_ = l_Lean_NameSet_insert(v___x_860_, v___x_859_);
return v___x_861_;
}
}
static lean_object* _init_l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__39(void){
_start:
{
lean_object* v___x_866_; lean_object* v___x_867_; lean_object* v___x_868_; 
v___x_866_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__38));
v___x_867_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__36, &l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__36_once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__36);
v___x_868_ = l_Lean_NameSet_insert(v___x_867_, v___x_866_);
return v___x_868_;
}
}
static lean_object* _init_l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__42(void){
_start:
{
lean_object* v___x_873_; lean_object* v___x_874_; lean_object* v___x_875_; 
v___x_873_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__41));
v___x_874_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__39, &l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__39_once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__39);
v___x_875_ = l_Lean_NameSet_insert(v___x_874_, v___x_873_);
return v___x_875_;
}
}
static lean_object* _init_l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__45(void){
_start:
{
lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___x_882_; 
v___x_880_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__44));
v___x_881_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__42, &l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__42_once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__42);
v___x_882_ = l_Lean_NameSet_insert(v___x_881_, v___x_880_);
return v___x_882_;
}
}
static lean_object* _init_l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__48(void){
_start:
{
lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; 
v___x_887_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__47));
v___x_888_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__45, &l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__45_once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__45);
v___x_889_ = l_Lean_NameSet_insert(v___x_888_, v___x_887_);
return v___x_889_;
}
}
static lean_object* _init_l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__52(void){
_start:
{
lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; 
v___x_895_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__51));
v___x_896_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__48, &l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__48_once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__48);
v___x_897_ = l_Lean_NameSet_insert(v___x_896_, v___x_895_);
return v___x_897_;
}
}
static lean_object* _init_l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__56(void){
_start:
{
lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; 
v___x_904_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__55));
v___x_905_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__52, &l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__52_once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__52);
v___x_906_ = l_Lean_NameSet_insert(v___x_905_, v___x_904_);
return v___x_906_;
}
}
static lean_object* _init_l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts(void){
_start:
{
lean_object* v___x_907_; 
v___x_907_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__56, &l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__56_once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts___closed__56);
return v___x_907_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__1___lam__0(lean_object* v_addEntryFn_908_, lean_object* v___x_909_, lean_object* v_s_910_){
_start:
{
lean_object* v_importedEntries_911_; lean_object* v_state_912_; lean_object* v___x_914_; uint8_t v_isShared_915_; uint8_t v_isSharedCheck_920_; 
v_importedEntries_911_ = lean_ctor_get(v_s_910_, 0);
v_state_912_ = lean_ctor_get(v_s_910_, 1);
v_isSharedCheck_920_ = !lean_is_exclusive(v_s_910_);
if (v_isSharedCheck_920_ == 0)
{
v___x_914_ = v_s_910_;
v_isShared_915_ = v_isSharedCheck_920_;
goto v_resetjp_913_;
}
else
{
lean_inc(v_state_912_);
lean_inc(v_importedEntries_911_);
lean_dec(v_s_910_);
v___x_914_ = lean_box(0);
v_isShared_915_ = v_isSharedCheck_920_;
goto v_resetjp_913_;
}
v_resetjp_913_:
{
lean_object* v_state_916_; lean_object* v___x_918_; 
v_state_916_ = lean_apply_2(v_addEntryFn_908_, v_state_912_, v___x_909_);
if (v_isShared_915_ == 0)
{
lean_ctor_set(v___x_914_, 1, v_state_916_);
v___x_918_ = v___x_914_;
goto v_reusejp_917_;
}
else
{
lean_object* v_reuseFailAlloc_919_; 
v_reuseFailAlloc_919_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_919_, 0, v_importedEntries_911_);
lean_ctor_set(v_reuseFailAlloc_919_, 1, v_state_916_);
v___x_918_ = v_reuseFailAlloc_919_;
goto v_reusejp_917_;
}
v_reusejp_917_:
{
return v___x_918_;
}
}
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__1___closed__0(void){
_start:
{
lean_object* v___x_921_; 
v___x_921_ = l_Lean_instInhabitedPersistentEnvExtension___redArg();
return v___x_921_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__1(lean_object* v_val_922_, lean_object* v_val_923_, uint8_t v___x_924_, lean_object* v_as_925_, size_t v_i_926_, size_t v_stop_927_, lean_object* v_b_928_){
_start:
{
lean_object* v___y_930_; uint8_t v___x_934_; 
v___x_934_ = lean_usize_dec_eq(v_i_926_, v_stop_927_);
if (v___x_934_ == 0)
{
lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v_toEnvExtension_937_; lean_object* v_addEntryFn_938_; uint8_t v_logWrites_939_; lean_object* v___x_940_; lean_object* v___f_941_; lean_object* v___x_942_; lean_object* v___x_943_; 
v___x_935_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__1___closed__0, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__1___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__1___closed__0);
v___x_936_ = lean_array_get_borrowed(v___x_935_, v_val_922_, v_val_923_);
v_toEnvExtension_937_ = lean_ctor_get(v___x_936_, 0);
v_addEntryFn_938_ = lean_ctor_get(v___x_936_, 3);
v_logWrites_939_ = lean_ctor_get_uint8(v_toEnvExtension_937_, sizeof(void*)*6);
v___x_940_ = lean_array_uget_borrowed(v_as_925_, v_i_926_);
lean_inc(v___x_940_);
lean_inc(v_addEntryFn_938_);
v___f_941_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__1___lam__0), 3, 2);
lean_closure_set(v___f_941_, 0, v_addEntryFn_938_);
lean_closure_set(v___f_941_, 1, v___x_940_);
v___x_942_ = lean_box(0);
v___x_943_ = lean_box(0);
if (v_logWrites_939_ == 0)
{
lean_object* v___x_944_; 
lean_inc_ref(v_toEnvExtension_937_);
v___x_944_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_937_, v_b_928_, v___f_941_, v___x_942_, v___x_943_, v___x_924_);
v___y_930_ = v___x_944_;
goto v___jp_929_;
}
else
{
lean_object* v___x_945_; lean_object* v___x_946_; 
lean_inc_ref_n(v_toEnvExtension_937_, 2);
v___x_945_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_937_, v_b_928_);
lean_dec_ref(v_b_928_);
v___x_946_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_937_, v___x_945_, v___f_941_, v___x_942_, v___x_943_, v___x_924_);
v___y_930_ = v___x_946_;
goto v___jp_929_;
}
}
else
{
return v_b_928_;
}
v___jp_929_:
{
size_t v___x_931_; size_t v___x_932_; 
v___x_931_ = ((size_t)1ULL);
v___x_932_ = lean_usize_add(v_i_926_, v___x_931_);
v_i_926_ = v___x_932_;
v_b_928_ = v___y_930_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__1___boxed(lean_object* v_val_947_, lean_object* v_val_948_, lean_object* v___x_949_, lean_object* v_as_950_, lean_object* v_i_951_, lean_object* v_stop_952_, lean_object* v_b_953_){
_start:
{
uint8_t v___x_1267__boxed_954_; size_t v_i_boxed_955_; size_t v_stop_boxed_956_; lean_object* v_res_957_; 
v___x_1267__boxed_954_ = lean_unbox(v___x_949_);
v_i_boxed_955_ = lean_unbox_usize(v_i_951_);
lean_dec(v_i_951_);
v_stop_boxed_956_ = lean_unbox_usize(v_stop_952_);
lean_dec(v_stop_952_);
v_res_957_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__1(v_val_947_, v_val_948_, v___x_1267__boxed_954_, v_as_950_, v_i_boxed_955_, v_stop_boxed_956_, v_b_953_);
lean_dec_ref(v_as_950_);
lean_dec(v_val_948_);
lean_dec_ref(v_val_947_);
return v_res_957_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__0_spec__0___redArg(lean_object* v_a_958_, lean_object* v_x_959_){
_start:
{
if (!lean_is_scalar(v_x_959_))
{
lean_object* v_key_961_; lean_object* v_value_962_; lean_object* v_tail_963_; uint8_t v___x_964_; 
v_key_961_ = lean_ctor_get(v_x_959_, 0);
v_value_962_ = lean_ctor_get(v_x_959_, 1);
v_tail_963_ = lean_ctor_get(v_x_959_, 2);
v___x_964_ = lean_name_eq(v_key_961_, v_a_958_);
if (v___x_964_ == 0)
{
v_x_959_ = v_tail_963_;
goto _start;
}
else
{
lean_object* v___x_966_; 
lean_inc(v_value_962_);
v___x_966_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_966_, 0, v_value_962_);
return v___x_966_;
}
}
else
{
lean_object* v___x_960_; 
v___x_960_ = lean_box(0);
return v___x_960_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__0_spec__0___redArg___boxed(lean_object* v_a_967_, lean_object* v_x_968_){
_start:
{
lean_object* v_res_969_; 
v_res_969_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__0_spec__0___redArg(v_a_967_, v_x_968_);
lean_dec(v_x_968_);
lean_dec(v_a_967_);
return v_res_969_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__0___redArg(lean_object* v_m_970_, lean_object* v_a_971_){
_start:
{
lean_object* v_buckets_972_; lean_object* v___x_973_; uint64_t v___y_975_; 
v_buckets_972_ = lean_ctor_get(v_m_970_, 1);
v___x_973_ = lean_array_get_size(v_buckets_972_);
if (lean_obj_tag(v_a_971_) == 0)
{
uint64_t v___x_989_; 
v___x_989_ = 1723ULL;
v___y_975_ = v___x_989_;
goto v___jp_974_;
}
else
{
uint64_t v_hash_990_; 
v_hash_990_ = lean_ctor_get_uint64(v_a_971_, sizeof(void*)*2);
v___y_975_ = v_hash_990_;
goto v___jp_974_;
}
v___jp_974_:
{
uint64_t v___x_976_; uint64_t v___x_977_; uint64_t v_fold_978_; uint64_t v___x_979_; uint64_t v___x_980_; uint64_t v___x_981_; size_t v___x_982_; size_t v___x_983_; size_t v___x_984_; size_t v___x_985_; size_t v___x_986_; lean_object* v___x_987_; lean_object* v___x_988_; 
v___x_976_ = 32ULL;
v___x_977_ = lean_uint64_shift_right(v___y_975_, v___x_976_);
v_fold_978_ = lean_uint64_xor(v___y_975_, v___x_977_);
v___x_979_ = 16ULL;
v___x_980_ = lean_uint64_shift_right(v_fold_978_, v___x_979_);
v___x_981_ = lean_uint64_xor(v_fold_978_, v___x_980_);
v___x_982_ = lean_uint64_to_usize(v___x_981_);
v___x_983_ = lean_usize_of_nat(v___x_973_);
v___x_984_ = ((size_t)1ULL);
v___x_985_ = lean_usize_sub(v___x_983_, v___x_984_);
v___x_986_ = lean_usize_land(v___x_982_, v___x_985_);
v___x_987_ = lean_array_uget_borrowed(v_buckets_972_, v___x_986_);
v___x_988_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__0_spec__0___redArg(v_a_971_, v___x_987_);
return v___x_988_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__0___redArg___boxed(lean_object* v_m_991_, lean_object* v_a_992_){
_start:
{
lean_object* v_res_993_; 
v_res_993_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__0___redArg(v_m_991_, v_a_992_);
lean_dec(v_a_992_);
lean_dec_ref(v_m_991_);
return v_res_993_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__2(lean_object* v_a_994_, lean_object* v_val_995_, lean_object* v_as_996_, size_t v_i_997_, size_t v_stop_998_, lean_object* v_b_999_){
_start:
{
lean_object* v___y_1001_; uint8_t v___x_1005_; 
v___x_1005_ = lean_usize_dec_eq(v_i_997_, v_stop_998_);
if (v___x_1005_ == 0)
{
lean_object* v___x_1006_; lean_object* v_fst_1007_; lean_object* v_snd_1008_; lean_object* v___x_1009_; uint8_t v___x_1010_; 
v___x_1006_ = lean_array_uget_borrowed(v_as_996_, v_i_997_);
v_fst_1007_ = lean_ctor_get(v___x_1006_, 0);
v_snd_1008_ = lean_ctor_get(v___x_1006_, 1);
v___x_1009_ = l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts;
v___x_1010_ = l_Lean_NameSet_contains(v___x_1009_, v_fst_1007_);
if (v___x_1010_ == 0)
{
v___y_1001_ = v_b_999_;
goto v___jp_1000_;
}
else
{
lean_object* v___x_1011_; 
v___x_1011_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__0___redArg(v_a_994_, v_fst_1007_);
if (!lean_is_scalar(v___x_1011_))
{
lean_object* v_val_1012_; lean_object* v___x_1013_; lean_object* v___x_1014_; uint8_t v___x_1015_; 
v_val_1012_ = lean_ctor_get(v___x_1011_, 0);
lean_inc(v_val_1012_);
lean_dec_ref_known(v___x_1011_, 1);
v___x_1013_ = lean_unsigned_to_nat(0u);
v___x_1014_ = lean_array_get_size(v_snd_1008_);
v___x_1015_ = lean_nat_dec_lt(v___x_1013_, v___x_1014_);
if (v___x_1015_ == 0)
{
lean_dec(v_val_1012_);
v___y_1001_ = v_b_999_;
goto v___jp_1000_;
}
else
{
size_t v___x_1016_; size_t v___x_1017_; lean_object* v___x_1018_; 
v___x_1016_ = ((size_t)0ULL);
v___x_1017_ = lean_usize_of_nat(v___x_1014_);
v___x_1018_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__1(v_val_995_, v_val_1012_, v___x_1010_, v_snd_1008_, v___x_1016_, v___x_1017_, v_b_999_);
lean_dec(v_val_1012_);
v___y_1001_ = v___x_1018_;
goto v___jp_1000_;
}
}
else
{
v___y_1001_ = v_b_999_;
goto v___jp_1000_;
}
}
}
else
{
return v_b_999_;
}
v___jp_1000_:
{
size_t v___x_1002_; size_t v___x_1003_; 
v___x_1002_ = ((size_t)1ULL);
v___x_1003_ = lean_usize_add(v_i_997_, v___x_1002_);
v_i_997_ = v___x_1003_;
v_b_999_ = v___y_1001_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__2___boxed(lean_object* v_a_1019_, lean_object* v_val_1020_, lean_object* v_as_1021_, lean_object* v_i_1022_, lean_object* v_stop_1023_, lean_object* v_b_1024_){
_start:
{
size_t v_i_boxed_1025_; size_t v_stop_boxed_1026_; lean_object* v_res_1027_; 
v_i_boxed_1025_ = lean_unbox_usize(v_i_1022_);
lean_dec(v_i_1022_);
v_stop_boxed_1026_ = lean_unbox_usize(v_stop_1023_);
lean_dec(v_stop_1023_);
v_res_1027_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__2(v_a_1019_, v_val_1020_, v_as_1021_, v_i_boxed_1025_, v_stop_boxed_1026_, v_b_1024_);
lean_dec_ref(v_as_1021_);
lean_dec_ref(v_val_1020_);
lean_dec_ref(v_a_1019_);
return v_res_1027_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__3(lean_object* v_as_1028_, size_t v_i_1029_, size_t v_stop_1030_, lean_object* v_b_1031_){
_start:
{
uint8_t v___x_1032_; 
v___x_1032_ = lean_usize_dec_eq(v_i_1029_, v_stop_1030_);
if (v___x_1032_ == 0)
{
lean_object* v___x_1033_; lean_object* v___x_1034_; size_t v___x_1035_; size_t v___x_1036_; 
v___x_1033_ = lean_array_uget_borrowed(v_as_1028_, v_i_1029_);
lean_inc(v___x_1033_);
v___x_1034_ = lake_environment_add(v_b_1031_, v___x_1033_);
v___x_1035_ = ((size_t)1ULL);
v___x_1036_ = lean_usize_add(v_i_1029_, v___x_1035_);
v_i_1029_ = v___x_1036_;
v_b_1031_ = v___x_1034_;
goto _start;
}
else
{
return v_b_1031_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__3___boxed(lean_object* v_as_1038_, lean_object* v_i_1039_, lean_object* v_stop_1040_, lean_object* v_b_1041_){
_start:
{
size_t v_i_boxed_1042_; size_t v_stop_boxed_1043_; lean_object* v_res_1044_; 
v_i_boxed_1042_ = lean_unbox_usize(v_i_1039_);
lean_dec(v_i_1039_);
v_stop_boxed_1043_ = lean_unbox_usize(v_stop_1040_);
lean_dec(v_stop_1040_);
v_res_1044_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__3(v_as_1038_, v_i_boxed_1042_, v_stop_boxed_1043_, v_b_1041_);
lean_dec_ref(v_as_1038_);
return v_res_1044_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore(lean_object* v_olean_1045_, lean_object* v_leanOpts_1046_){
_start:
{
lean_object* v___y_1048_; uint8_t v___y_1049_; 
{
struct lean_results_1 _res = l_Lean_readModuleData(v_olean_1045_);
v___y_1048_ = _res.v0;
v___y_1049_ = _res.v1;
}
if (v___y_1049_ == 0)
{
lean_object* v_fst_1050_; lean_object* v_imports_1051_; lean_object* v_constants_1052_; lean_object* v_entries_1053_; uint32_t v___x_1054_; lean_object* v___y_1055_; uint8_t v___y_1056_; 
v_fst_1050_ = lean_ctor_get(v___y_1048_, 0);
lean_inc(v_fst_1050_);
lean_dec(v___y_1048_);
v_imports_1051_ = lean_ctor_get(v_fst_1050_, 0);
lean_inc_ref(v_imports_1051_);
v_constants_1052_ = lean_ctor_get(v_fst_1050_, 2);
lean_inc_ref(v_constants_1052_);
v_entries_1053_ = lean_ctor_get(v_fst_1050_, 4);
lean_inc_ref(v_entries_1053_);
lean_dec(v_fst_1050_);
v___x_1054_ = 1024;
{
struct lean_results_1 _res = l_Lake_importModulesUsingCache(v_imports_1051_, v_leanOpts_1046_, v___x_1054_);
v___y_1055_ = _res.v0;
v___y_1056_ = _res.v1;
}
if (v___y_1056_ == 0)
{
lean_object* v___x_1057_; lean_object* v___y_1059_; lean_object* v___x_1072_; uint8_t v___x_1073_; 
v___x_1057_ = lean_unsigned_to_nat(0u);
v___x_1072_ = lean_array_get_size(v_constants_1052_);
v___x_1073_ = lean_nat_dec_lt(v___x_1057_, v___x_1072_);
if (v___x_1073_ == 0)
{
lean_dec_ref(v_constants_1052_);
v___y_1059_ = v___y_1055_;
goto v___jp_1058_;
}
else
{
size_t v___x_1074_; size_t v___x_1075_; lean_object* v___x_1076_; 
v___x_1074_ = ((size_t)0ULL);
v___x_1075_ = lean_usize_of_nat(v___x_1072_);
v___x_1076_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__3(v_constants_1052_, v___x_1074_, v___x_1075_, v___y_1055_);
lean_dec_ref(v_constants_1052_);
v___y_1059_ = v___x_1076_;
goto v___jp_1058_;
}
v___jp_1058_:
{
lean_object* v___x_1060_; lean_object* v___x_1061_; lean_object* v___y_1062_; uint8_t v___y_1063_; 
v___x_1060_ = l_Lean_persistentEnvExtensionsRef;
v___x_1061_ = lean_st_ref_get(v___x_1060_);
{
struct lean_results_1 _res = l_Lean_mkExtNameMap(v___x_1057_);
v___y_1062_ = _res.v0;
v___y_1063_ = _res.v1;
}
if (v___y_1063_ == 0)
{
lean_object* v___x_1064_; uint8_t v___x_1065_; 
v___x_1064_ = lean_array_get_size(v_entries_1053_);
v___x_1065_ = lean_nat_dec_lt(v___x_1057_, v___x_1064_);
if (v___x_1065_ == 0)
{
uint8_t v_tag_1066_; 
lean_dec(v___y_1062_);
lean_dec(v___x_1061_);
lean_dec_ref(v_entries_1053_);
v_tag_1066_ = 0;
struct lean_results_1 _res = {v___y_1059_, v_tag_1066_};
return _res;
}
else
{
size_t v___x_1067_; size_t v___x_1068_; lean_object* v___x_1069_; uint8_t v_tag_1070_; 
v___x_1067_ = ((size_t)0ULL);
v___x_1068_ = lean_usize_of_nat(v___x_1064_);
v___x_1069_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__2(v___y_1062_, v___x_1061_, v_entries_1053_, v___x_1067_, v___x_1068_, v___y_1059_);
lean_dec_ref(v_entries_1053_);
lean_dec(v___x_1061_);
lean_dec(v___y_1062_);
v_tag_1070_ = 0;
struct lean_results_1 _res = {v___x_1069_, v_tag_1070_};
return _res;
}
}
else
{
uint8_t v_tag_1071_; 
lean_dec(v___x_1061_);
lean_dec_ref(v___y_1059_);
lean_dec_ref(v_entries_1053_);
v_tag_1071_ = 1;
struct lean_results_1 _res = {v___y_1062_, v_tag_1071_};
return _res;
}
}
}
else
{
lean_dec_ref(v_entries_1053_);
lean_dec_ref(v_constants_1052_);
struct lean_results_1 _res = {v___y_1055_, v___y_1056_};
return _res;
}
}
else
{
uint8_t v_tag_1077_; 
lean_dec_ref(v_leanOpts_1046_);
v_tag_1077_ = 1;
struct lean_results_1 _res = {v___y_1048_, v_tag_1077_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore___boxed(lean_object* v_olean_1078_, lean_object* v_leanOpts_1079_, lean_object* v_a_1080_){
_start:
{
lean_object* v_res_1081_; 
{
struct lean_results_1 _res = l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore(v_olean_1078_, v_leanOpts_1079_);
v_res_1081_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1081_, 0, _res.v0);
}
lean_dec_ref(v_olean_1078_);
return v_res_1081_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__0(lean_object* v_00_u03b2_1082_, lean_object* v_m_1083_, lean_object* v_a_1084_){
_start:
{
lean_object* v___x_1085_; 
v___x_1085_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__0___redArg(v_m_1083_, v_a_1084_);
return v___x_1085_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__0___boxed(lean_object* v_00_u03b2_1086_, lean_object* v_m_1087_, lean_object* v_a_1088_){
_start:
{
lean_object* v_res_1089_; 
v_res_1089_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__0(v_00_u03b2_1086_, v_m_1087_, v_a_1088_);
lean_dec(v_a_1088_);
lean_dec_ref(v_m_1087_);
return v_res_1089_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__0_spec__0(lean_object* v_00_u03b2_1090_, lean_object* v_a_1091_, lean_object* v_x_1092_){
_start:
{
lean_object* v___x_1093_; 
v___x_1093_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__0_spec__0___redArg(v_a_1091_, v_x_1092_);
return v___x_1093_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1094_, lean_object* v_a_1095_, lean_object* v_x_1096_){
_start:
{
lean_object* v_res_1097_; 
v_res_1097_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_spec__0_spec__0(v_00_u03b2_1094_, v_a_1095_, v_x_1096_);
lean_dec(v_x_1096_);
lean_dec(v_a_1095_);
return v_res_1097_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0_spec__1___redArg(lean_object* v_msg_1098_){
_start:
{
lean_object* v___x_1099_; lean_object* v___x_1100_; 
v___x_1099_ = lean_box(1);
v___x_1100_ = lean_panic_fn_borrowed(v___x_1099_, v_msg_1098_);
return v___x_1100_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_1104_; lean_object* v___x_1105_; lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; 
v___x_1104_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__2));
v___x_1105_ = lean_unsigned_to_nat(35u);
v___x_1106_ = lean_unsigned_to_nat(182u);
v___x_1107_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__1));
v___x_1108_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__0));
v___x_1109_ = l_mkPanicMessageWithDecl(v___x_1108_, v___x_1107_, v___x_1106_, v___x_1105_, v___x_1104_);
return v___x_1109_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__4(void){
_start:
{
lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; 
v___x_1110_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__2));
v___x_1111_ = lean_unsigned_to_nat(21u);
v___x_1112_ = lean_unsigned_to_nat(183u);
v___x_1113_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__1));
v___x_1114_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__0));
v___x_1115_ = l_mkPanicMessageWithDecl(v___x_1114_, v___x_1113_, v___x_1112_, v___x_1111_, v___x_1110_);
return v___x_1115_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__7(void){
_start:
{
lean_object* v___x_1118_; lean_object* v___x_1119_; lean_object* v___x_1120_; lean_object* v___x_1121_; lean_object* v___x_1122_; lean_object* v___x_1123_; 
v___x_1118_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__6));
v___x_1119_ = lean_unsigned_to_nat(35u);
v___x_1120_ = lean_unsigned_to_nat(276u);
v___x_1121_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__5));
v___x_1122_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__0));
v___x_1123_ = l_mkPanicMessageWithDecl(v___x_1122_, v___x_1121_, v___x_1120_, v___x_1119_, v___x_1118_);
return v___x_1123_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__8(void){
_start:
{
lean_object* v___x_1124_; lean_object* v___x_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; lean_object* v___x_1128_; lean_object* v___x_1129_; 
v___x_1124_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__6));
v___x_1125_ = lean_unsigned_to_nat(21u);
v___x_1126_ = lean_unsigned_to_nat(277u);
v___x_1127_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__5));
v___x_1128_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__0));
v___x_1129_ = l_mkPanicMessageWithDecl(v___x_1128_, v___x_1127_, v___x_1126_, v___x_1125_, v___x_1124_);
return v___x_1129_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg(lean_object* v_k_1130_, lean_object* v_v_1131_, lean_object* v_t_1132_){
_start:
{
if (!lean_is_scalar(v_t_1132_))
{
lean_object* v_size_1133_; lean_object* v_k_1134_; lean_object* v_v_1135_; lean_object* v_l_1136_; lean_object* v_r_1137_; lean_object* v___x_1139_; uint8_t v_isShared_1140_; uint8_t v_isSharedCheck_1475_; 
v_size_1133_ = lean_ctor_get(v_t_1132_, 0);
v_k_1134_ = lean_ctor_get(v_t_1132_, 1);
v_v_1135_ = lean_ctor_get(v_t_1132_, 2);
v_l_1136_ = lean_ctor_get(v_t_1132_, 3);
v_r_1137_ = lean_ctor_get(v_t_1132_, 4);
v_isSharedCheck_1475_ = !lean_is_exclusive(v_t_1132_);
if (v_isSharedCheck_1475_ == 0)
{
v___x_1139_ = v_t_1132_;
v_isShared_1140_ = v_isSharedCheck_1475_;
goto v_resetjp_1138_;
}
else
{
lean_inc(v_r_1137_);
lean_inc(v_l_1136_);
lean_inc(v_v_1135_);
lean_inc(v_k_1134_);
lean_inc(v_size_1133_);
lean_dec(v_t_1132_);
v___x_1139_ = lean_box(0);
v_isShared_1140_ = v_isSharedCheck_1475_;
goto v_resetjp_1138_;
}
v_resetjp_1138_:
{
uint8_t v___x_1141_; 
v___x_1141_ = lean_string_compare(v_k_1130_, v_k_1134_);
switch(v___x_1141_)
{
case 0:
{
lean_object* v___x_1142_; 
lean_dec(v_size_1133_);
v___x_1142_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg(v_k_1130_, v_v_1131_, v_l_1136_);
if (!lean_is_scalar(v_r_1137_))
{
if (!lean_is_scalar(v___x_1142_))
{
lean_object* v_size_1143_; lean_object* v_size_1144_; lean_object* v_k_1145_; lean_object* v_v_1146_; lean_object* v_l_1147_; lean_object* v_r_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; uint8_t v___x_1151_; 
v_size_1143_ = lean_ctor_get(v_r_1137_, 0);
v_size_1144_ = lean_ctor_get(v___x_1142_, 0);
v_k_1145_ = lean_ctor_get(v___x_1142_, 1);
v_v_1146_ = lean_ctor_get(v___x_1142_, 2);
v_l_1147_ = lean_ctor_get(v___x_1142_, 3);
v_r_1148_ = lean_ctor_get(v___x_1142_, 4);
lean_inc(v_r_1148_);
v___x_1149_ = lean_unsigned_to_nat(3u);
v___x_1150_ = lean_nat_mul(v___x_1149_, v_size_1143_);
v___x_1151_ = lean_nat_dec_lt(v___x_1150_, v_size_1144_);
lean_dec(v___x_1150_);
if (v___x_1151_ == 0)
{
lean_object* v___x_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; lean_object* v___x_1156_; 
lean_dec(v_r_1148_);
v___x_1152_ = lean_unsigned_to_nat(1u);
v___x_1153_ = lean_nat_add(v___x_1152_, v_size_1144_);
v___x_1154_ = lean_nat_add(v___x_1153_, v_size_1143_);
lean_dec(v___x_1153_);
if (v_isShared_1140_ == 0)
{
lean_ctor_set(v___x_1139_, 3, v___x_1142_);
lean_ctor_set(v___x_1139_, 0, v___x_1154_);
v___x_1156_ = v___x_1139_;
goto v_reusejp_1155_;
}
else
{
lean_object* v_reuseFailAlloc_1157_; 
v_reuseFailAlloc_1157_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1157_, 0, v___x_1154_);
lean_ctor_set(v_reuseFailAlloc_1157_, 1, v_k_1134_);
lean_ctor_set(v_reuseFailAlloc_1157_, 2, v_v_1135_);
lean_ctor_set(v_reuseFailAlloc_1157_, 3, v___x_1142_);
lean_ctor_set(v_reuseFailAlloc_1157_, 4, v_r_1137_);
v___x_1156_ = v_reuseFailAlloc_1157_;
goto v_reusejp_1155_;
}
v_reusejp_1155_:
{
return v___x_1156_;
}
}
else
{
lean_object* v___x_1159_; uint8_t v_isShared_1160_; uint8_t v_isSharedCheck_1220_; 
lean_inc(v_l_1147_);
lean_inc(v_v_1146_);
lean_inc(v_k_1145_);
lean_inc(v_size_1144_);
v_isSharedCheck_1220_ = !lean_is_exclusive(v___x_1142_);
if (v_isSharedCheck_1220_ == 0)
{
lean_object* v_unused_1221_; lean_object* v_unused_1222_; lean_object* v_unused_1223_; lean_object* v_unused_1224_; lean_object* v_unused_1225_; 
v_unused_1221_ = lean_ctor_get(v___x_1142_, 4);
lean_dec(v_unused_1221_);
v_unused_1222_ = lean_ctor_get(v___x_1142_, 3);
lean_dec(v_unused_1222_);
v_unused_1223_ = lean_ctor_get(v___x_1142_, 2);
lean_dec(v_unused_1223_);
v_unused_1224_ = lean_ctor_get(v___x_1142_, 1);
lean_dec(v_unused_1224_);
v_unused_1225_ = lean_ctor_get(v___x_1142_, 0);
lean_dec(v_unused_1225_);
v___x_1159_ = v___x_1142_;
v_isShared_1160_ = v_isSharedCheck_1220_;
goto v_resetjp_1158_;
}
else
{
lean_dec(v___x_1142_);
v___x_1159_ = lean_box(0);
v_isShared_1160_ = v_isSharedCheck_1220_;
goto v_resetjp_1158_;
}
v_resetjp_1158_:
{
if (!lean_is_scalar(v_l_1147_))
{
if (!lean_is_scalar(v_r_1148_))
{
lean_object* v_size_1161_; lean_object* v_size_1162_; lean_object* v_k_1163_; lean_object* v_v_1164_; lean_object* v_l_1165_; lean_object* v_r_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; uint8_t v___x_1169_; 
v_size_1161_ = lean_ctor_get(v_l_1147_, 0);
v_size_1162_ = lean_ctor_get(v_r_1148_, 0);
v_k_1163_ = lean_ctor_get(v_r_1148_, 1);
v_v_1164_ = lean_ctor_get(v_r_1148_, 2);
v_l_1165_ = lean_ctor_get(v_r_1148_, 3);
v_r_1166_ = lean_ctor_get(v_r_1148_, 4);
v___x_1167_ = lean_unsigned_to_nat(2u);
v___x_1168_ = lean_nat_mul(v___x_1167_, v_size_1161_);
v___x_1169_ = lean_nat_dec_lt(v_size_1162_, v___x_1168_);
lean_dec(v___x_1168_);
if (v___x_1169_ == 0)
{
lean_object* v___x_1171_; uint8_t v_isShared_1172_; uint8_t v_isSharedCheck_1199_; 
lean_inc(v_r_1166_);
lean_inc(v_l_1165_);
lean_inc(v_v_1164_);
lean_inc(v_k_1163_);
v_isSharedCheck_1199_ = !lean_is_exclusive(v_r_1148_);
if (v_isSharedCheck_1199_ == 0)
{
lean_object* v_unused_1200_; lean_object* v_unused_1201_; lean_object* v_unused_1202_; lean_object* v_unused_1203_; lean_object* v_unused_1204_; 
v_unused_1200_ = lean_ctor_get(v_r_1148_, 4);
lean_dec(v_unused_1200_);
v_unused_1201_ = lean_ctor_get(v_r_1148_, 3);
lean_dec(v_unused_1201_);
v_unused_1202_ = lean_ctor_get(v_r_1148_, 2);
lean_dec(v_unused_1202_);
v_unused_1203_ = lean_ctor_get(v_r_1148_, 1);
lean_dec(v_unused_1203_);
v_unused_1204_ = lean_ctor_get(v_r_1148_, 0);
lean_dec(v_unused_1204_);
v___x_1171_ = v_r_1148_;
v_isShared_1172_ = v_isSharedCheck_1199_;
goto v_resetjp_1170_;
}
else
{
lean_dec(v_r_1148_);
v___x_1171_ = lean_box(0);
v_isShared_1172_ = v_isSharedCheck_1199_;
goto v_resetjp_1170_;
}
v_resetjp_1170_:
{
lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___y_1177_; lean_object* v___y_1178_; lean_object* v___y_1179_; lean_object* v___x_1187_; lean_object* v___y_1189_; 
v___x_1173_ = lean_unsigned_to_nat(1u);
v___x_1174_ = lean_nat_add(v___x_1173_, v_size_1144_);
lean_dec(v_size_1144_);
v___x_1175_ = lean_nat_add(v___x_1174_, v_size_1143_);
lean_dec(v___x_1174_);
v___x_1187_ = lean_nat_add(v___x_1173_, v_size_1161_);
if (!lean_is_scalar(v_l_1165_))
{
lean_object* v_size_1197_; 
v_size_1197_ = lean_ctor_get(v_l_1165_, 0);
lean_inc(v_size_1197_);
v___y_1189_ = v_size_1197_;
goto v___jp_1188_;
}
else
{
lean_object* v___x_1198_; 
v___x_1198_ = lean_unsigned_to_nat(0u);
v___y_1189_ = v___x_1198_;
goto v___jp_1188_;
}
v___jp_1176_:
{
lean_object* v___x_1180_; lean_object* v___x_1182_; 
v___x_1180_ = lean_nat_add(v___y_1177_, v___y_1179_);
lean_dec(v___y_1179_);
lean_dec(v___y_1177_);
if (v_isShared_1172_ == 0)
{
lean_ctor_set(v___x_1171_, 4, v_r_1137_);
lean_ctor_set(v___x_1171_, 3, v_r_1166_);
lean_ctor_set(v___x_1171_, 2, v_v_1135_);
lean_ctor_set(v___x_1171_, 1, v_k_1134_);
lean_ctor_set(v___x_1171_, 0, v___x_1180_);
v___x_1182_ = v___x_1171_;
goto v_reusejp_1181_;
}
else
{
lean_object* v_reuseFailAlloc_1186_; 
v_reuseFailAlloc_1186_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1186_, 0, v___x_1180_);
lean_ctor_set(v_reuseFailAlloc_1186_, 1, v_k_1134_);
lean_ctor_set(v_reuseFailAlloc_1186_, 2, v_v_1135_);
lean_ctor_set(v_reuseFailAlloc_1186_, 3, v_r_1166_);
lean_ctor_set(v_reuseFailAlloc_1186_, 4, v_r_1137_);
v___x_1182_ = v_reuseFailAlloc_1186_;
goto v_reusejp_1181_;
}
v_reusejp_1181_:
{
lean_object* v___x_1184_; 
if (v_isShared_1160_ == 0)
{
lean_ctor_set(v___x_1159_, 4, v___x_1182_);
lean_ctor_set(v___x_1159_, 3, v___y_1178_);
lean_ctor_set(v___x_1159_, 2, v_v_1164_);
lean_ctor_set(v___x_1159_, 1, v_k_1163_);
lean_ctor_set(v___x_1159_, 0, v___x_1175_);
v___x_1184_ = v___x_1159_;
goto v_reusejp_1183_;
}
else
{
lean_object* v_reuseFailAlloc_1185_; 
v_reuseFailAlloc_1185_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1185_, 0, v___x_1175_);
lean_ctor_set(v_reuseFailAlloc_1185_, 1, v_k_1163_);
lean_ctor_set(v_reuseFailAlloc_1185_, 2, v_v_1164_);
lean_ctor_set(v_reuseFailAlloc_1185_, 3, v___y_1178_);
lean_ctor_set(v_reuseFailAlloc_1185_, 4, v___x_1182_);
v___x_1184_ = v_reuseFailAlloc_1185_;
goto v_reusejp_1183_;
}
v_reusejp_1183_:
{
return v___x_1184_;
}
}
}
v___jp_1188_:
{
lean_object* v___x_1190_; lean_object* v___x_1192_; 
v___x_1190_ = lean_nat_add(v___x_1187_, v___y_1189_);
lean_dec(v___y_1189_);
lean_dec(v___x_1187_);
if (v_isShared_1140_ == 0)
{
lean_ctor_set(v___x_1139_, 4, v_l_1165_);
lean_ctor_set(v___x_1139_, 3, v_l_1147_);
lean_ctor_set(v___x_1139_, 2, v_v_1146_);
lean_ctor_set(v___x_1139_, 1, v_k_1145_);
lean_ctor_set(v___x_1139_, 0, v___x_1190_);
v___x_1192_ = v___x_1139_;
goto v_reusejp_1191_;
}
else
{
lean_object* v_reuseFailAlloc_1196_; 
v_reuseFailAlloc_1196_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1196_, 0, v___x_1190_);
lean_ctor_set(v_reuseFailAlloc_1196_, 1, v_k_1145_);
lean_ctor_set(v_reuseFailAlloc_1196_, 2, v_v_1146_);
lean_ctor_set(v_reuseFailAlloc_1196_, 3, v_l_1147_);
lean_ctor_set(v_reuseFailAlloc_1196_, 4, v_l_1165_);
v___x_1192_ = v_reuseFailAlloc_1196_;
goto v_reusejp_1191_;
}
v_reusejp_1191_:
{
lean_object* v___x_1193_; 
v___x_1193_ = lean_nat_add(v___x_1173_, v_size_1143_);
if (!lean_is_scalar(v_r_1166_))
{
lean_object* v_size_1194_; 
v_size_1194_ = lean_ctor_get(v_r_1166_, 0);
lean_inc(v_size_1194_);
v___y_1177_ = v___x_1193_;
v___y_1178_ = v___x_1192_;
v___y_1179_ = v_size_1194_;
goto v___jp_1176_;
}
else
{
lean_object* v___x_1195_; 
v___x_1195_ = lean_unsigned_to_nat(0u);
v___y_1177_ = v___x_1193_;
v___y_1178_ = v___x_1192_;
v___y_1179_ = v___x_1195_;
goto v___jp_1176_;
}
}
}
}
}
else
{
lean_object* v___x_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1211_; 
v___x_1205_ = lean_unsigned_to_nat(1u);
v___x_1206_ = lean_nat_add(v___x_1205_, v_size_1144_);
lean_dec(v_size_1144_);
v___x_1207_ = lean_nat_add(v___x_1206_, v_size_1143_);
lean_dec(v___x_1206_);
v___x_1208_ = lean_nat_add(v___x_1205_, v_size_1143_);
v___x_1209_ = lean_nat_add(v___x_1208_, v_size_1162_);
lean_dec(v___x_1208_);
if (v_isShared_1160_ == 0)
{
lean_ctor_set(v___x_1159_, 4, v_r_1137_);
lean_ctor_set(v___x_1159_, 3, v_r_1148_);
lean_ctor_set(v___x_1159_, 2, v_v_1135_);
lean_ctor_set(v___x_1159_, 1, v_k_1134_);
lean_ctor_set(v___x_1159_, 0, v___x_1209_);
v___x_1211_ = v___x_1159_;
goto v_reusejp_1210_;
}
else
{
lean_object* v_reuseFailAlloc_1215_; 
v_reuseFailAlloc_1215_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1215_, 0, v___x_1209_);
lean_ctor_set(v_reuseFailAlloc_1215_, 1, v_k_1134_);
lean_ctor_set(v_reuseFailAlloc_1215_, 2, v_v_1135_);
lean_ctor_set(v_reuseFailAlloc_1215_, 3, v_r_1148_);
lean_ctor_set(v_reuseFailAlloc_1215_, 4, v_r_1137_);
v___x_1211_ = v_reuseFailAlloc_1215_;
goto v_reusejp_1210_;
}
v_reusejp_1210_:
{
lean_object* v___x_1213_; 
if (v_isShared_1140_ == 0)
{
lean_ctor_set(v___x_1139_, 4, v___x_1211_);
lean_ctor_set(v___x_1139_, 3, v_l_1147_);
lean_ctor_set(v___x_1139_, 2, v_v_1146_);
lean_ctor_set(v___x_1139_, 1, v_k_1145_);
lean_ctor_set(v___x_1139_, 0, v___x_1207_);
v___x_1213_ = v___x_1139_;
goto v_reusejp_1212_;
}
else
{
lean_object* v_reuseFailAlloc_1214_; 
v_reuseFailAlloc_1214_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1214_, 0, v___x_1207_);
lean_ctor_set(v_reuseFailAlloc_1214_, 1, v_k_1145_);
lean_ctor_set(v_reuseFailAlloc_1214_, 2, v_v_1146_);
lean_ctor_set(v_reuseFailAlloc_1214_, 3, v_l_1147_);
lean_ctor_set(v_reuseFailAlloc_1214_, 4, v___x_1211_);
v___x_1213_ = v_reuseFailAlloc_1214_;
goto v_reusejp_1212_;
}
v_reusejp_1212_:
{
return v___x_1213_;
}
}
}
}
else
{
lean_object* v___x_1216_; lean_object* v___x_1217_; 
lean_dec_ref_known(v_l_1147_, 5);
lean_del_object(v___x_1159_);
lean_dec(v_v_1146_);
lean_dec(v_k_1145_);
lean_dec(v_size_1144_);
lean_dec_ref_known(v_r_1137_, 5);
lean_del_object(v___x_1139_);
lean_dec(v_v_1135_);
lean_dec(v_k_1134_);
v___x_1216_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__3);
v___x_1217_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0_spec__1___redArg(v___x_1216_);
return v___x_1217_;
}
}
else
{
lean_object* v___x_1218_; lean_object* v___x_1219_; 
lean_del_object(v___x_1159_);
lean_dec(v_r_1148_);
lean_dec(v_v_1146_);
lean_dec(v_k_1145_);
lean_dec(v_size_1144_);
lean_dec_ref_known(v_r_1137_, 5);
lean_del_object(v___x_1139_);
lean_dec(v_v_1135_);
lean_dec(v_k_1134_);
v___x_1218_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__4, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__4_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__4);
v___x_1219_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0_spec__1___redArg(v___x_1218_);
return v___x_1219_;
}
}
}
}
else
{
lean_object* v_size_1226_; lean_object* v___x_1227_; lean_object* v___x_1228_; lean_object* v___x_1230_; 
v_size_1226_ = lean_ctor_get(v_r_1137_, 0);
v___x_1227_ = lean_unsigned_to_nat(1u);
v___x_1228_ = lean_nat_add(v___x_1227_, v_size_1226_);
if (v_isShared_1140_ == 0)
{
lean_ctor_set(v___x_1139_, 3, v___x_1142_);
lean_ctor_set(v___x_1139_, 0, v___x_1228_);
v___x_1230_ = v___x_1139_;
goto v_reusejp_1229_;
}
else
{
lean_object* v_reuseFailAlloc_1231_; 
v_reuseFailAlloc_1231_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1231_, 0, v___x_1228_);
lean_ctor_set(v_reuseFailAlloc_1231_, 1, v_k_1134_);
lean_ctor_set(v_reuseFailAlloc_1231_, 2, v_v_1135_);
lean_ctor_set(v_reuseFailAlloc_1231_, 3, v___x_1142_);
lean_ctor_set(v_reuseFailAlloc_1231_, 4, v_r_1137_);
v___x_1230_ = v_reuseFailAlloc_1231_;
goto v_reusejp_1229_;
}
v_reusejp_1229_:
{
return v___x_1230_;
}
}
}
else
{
if (!lean_is_scalar(v___x_1142_))
{
lean_object* v_l_1232_; 
v_l_1232_ = lean_ctor_get(v___x_1142_, 3);
if (!lean_is_scalar(v_l_1232_))
{
lean_object* v_r_1233_; 
lean_inc_ref(v_l_1232_);
v_r_1233_ = lean_ctor_get(v___x_1142_, 4);
lean_inc(v_r_1233_);
if (!lean_is_scalar(v_r_1233_))
{
lean_object* v_size_1234_; lean_object* v_k_1235_; lean_object* v_v_1236_; lean_object* v___x_1238_; uint8_t v_isShared_1239_; uint8_t v_isSharedCheck_1250_; 
v_size_1234_ = lean_ctor_get(v___x_1142_, 0);
v_k_1235_ = lean_ctor_get(v___x_1142_, 1);
v_v_1236_ = lean_ctor_get(v___x_1142_, 2);
v_isSharedCheck_1250_ = !lean_is_exclusive(v___x_1142_);
if (v_isSharedCheck_1250_ == 0)
{
lean_object* v_unused_1251_; lean_object* v_unused_1252_; 
v_unused_1251_ = lean_ctor_get(v___x_1142_, 4);
lean_dec(v_unused_1251_);
v_unused_1252_ = lean_ctor_get(v___x_1142_, 3);
lean_dec(v_unused_1252_);
v___x_1238_ = v___x_1142_;
v_isShared_1239_ = v_isSharedCheck_1250_;
goto v_resetjp_1237_;
}
else
{
lean_inc(v_v_1236_);
lean_inc(v_k_1235_);
lean_inc(v_size_1234_);
lean_dec(v___x_1142_);
v___x_1238_ = lean_box(0);
v_isShared_1239_ = v_isSharedCheck_1250_;
goto v_resetjp_1237_;
}
v_resetjp_1237_:
{
lean_object* v_size_1240_; lean_object* v___x_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; lean_object* v___x_1245_; 
v_size_1240_ = lean_ctor_get(v_r_1233_, 0);
v___x_1241_ = lean_unsigned_to_nat(1u);
v___x_1242_ = lean_nat_add(v___x_1241_, v_size_1234_);
lean_dec(v_size_1234_);
v___x_1243_ = lean_nat_add(v___x_1241_, v_size_1240_);
if (v_isShared_1239_ == 0)
{
lean_ctor_set(v___x_1238_, 4, v_r_1137_);
lean_ctor_set(v___x_1238_, 3, v_r_1233_);
lean_ctor_set(v___x_1238_, 2, v_v_1135_);
lean_ctor_set(v___x_1238_, 1, v_k_1134_);
lean_ctor_set(v___x_1238_, 0, v___x_1243_);
v___x_1245_ = v___x_1238_;
goto v_reusejp_1244_;
}
else
{
lean_object* v_reuseFailAlloc_1249_; 
v_reuseFailAlloc_1249_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1249_, 0, v___x_1243_);
lean_ctor_set(v_reuseFailAlloc_1249_, 1, v_k_1134_);
lean_ctor_set(v_reuseFailAlloc_1249_, 2, v_v_1135_);
lean_ctor_set(v_reuseFailAlloc_1249_, 3, v_r_1233_);
lean_ctor_set(v_reuseFailAlloc_1249_, 4, v_r_1137_);
v___x_1245_ = v_reuseFailAlloc_1249_;
goto v_reusejp_1244_;
}
v_reusejp_1244_:
{
lean_object* v___x_1247_; 
if (v_isShared_1140_ == 0)
{
lean_ctor_set(v___x_1139_, 4, v___x_1245_);
lean_ctor_set(v___x_1139_, 3, v_l_1232_);
lean_ctor_set(v___x_1139_, 2, v_v_1236_);
lean_ctor_set(v___x_1139_, 1, v_k_1235_);
lean_ctor_set(v___x_1139_, 0, v___x_1242_);
v___x_1247_ = v___x_1139_;
goto v_reusejp_1246_;
}
else
{
lean_object* v_reuseFailAlloc_1248_; 
v_reuseFailAlloc_1248_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1248_, 0, v___x_1242_);
lean_ctor_set(v_reuseFailAlloc_1248_, 1, v_k_1235_);
lean_ctor_set(v_reuseFailAlloc_1248_, 2, v_v_1236_);
lean_ctor_set(v_reuseFailAlloc_1248_, 3, v_l_1232_);
lean_ctor_set(v_reuseFailAlloc_1248_, 4, v___x_1245_);
v___x_1247_ = v_reuseFailAlloc_1248_;
goto v_reusejp_1246_;
}
v_reusejp_1246_:
{
return v___x_1247_;
}
}
}
}
else
{
lean_object* v_k_1253_; lean_object* v_v_1254_; lean_object* v___x_1256_; uint8_t v_isShared_1257_; uint8_t v_isSharedCheck_1266_; 
v_k_1253_ = lean_ctor_get(v___x_1142_, 1);
v_v_1254_ = lean_ctor_get(v___x_1142_, 2);
v_isSharedCheck_1266_ = !lean_is_exclusive(v___x_1142_);
if (v_isSharedCheck_1266_ == 0)
{
lean_object* v_unused_1267_; lean_object* v_unused_1268_; lean_object* v_unused_1269_; 
v_unused_1267_ = lean_ctor_get(v___x_1142_, 4);
lean_dec(v_unused_1267_);
v_unused_1268_ = lean_ctor_get(v___x_1142_, 3);
lean_dec(v_unused_1268_);
v_unused_1269_ = lean_ctor_get(v___x_1142_, 0);
lean_dec(v_unused_1269_);
v___x_1256_ = v___x_1142_;
v_isShared_1257_ = v_isSharedCheck_1266_;
goto v_resetjp_1255_;
}
else
{
lean_inc(v_v_1254_);
lean_inc(v_k_1253_);
lean_dec(v___x_1142_);
v___x_1256_ = lean_box(0);
v_isShared_1257_ = v_isSharedCheck_1266_;
goto v_resetjp_1255_;
}
v_resetjp_1255_:
{
lean_object* v___x_1258_; lean_object* v___x_1259_; lean_object* v___x_1261_; 
v___x_1258_ = lean_unsigned_to_nat(3u);
v___x_1259_ = lean_unsigned_to_nat(1u);
if (v_isShared_1257_ == 0)
{
lean_ctor_set(v___x_1256_, 3, v_r_1233_);
lean_ctor_set(v___x_1256_, 2, v_v_1135_);
lean_ctor_set(v___x_1256_, 1, v_k_1134_);
lean_ctor_set(v___x_1256_, 0, v___x_1259_);
v___x_1261_ = v___x_1256_;
goto v_reusejp_1260_;
}
else
{
lean_object* v_reuseFailAlloc_1265_; 
v_reuseFailAlloc_1265_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1265_, 0, v___x_1259_);
lean_ctor_set(v_reuseFailAlloc_1265_, 1, v_k_1134_);
lean_ctor_set(v_reuseFailAlloc_1265_, 2, v_v_1135_);
lean_ctor_set(v_reuseFailAlloc_1265_, 3, v_r_1233_);
lean_ctor_set(v_reuseFailAlloc_1265_, 4, v_r_1233_);
v___x_1261_ = v_reuseFailAlloc_1265_;
goto v_reusejp_1260_;
}
v_reusejp_1260_:
{
lean_object* v___x_1263_; 
if (v_isShared_1140_ == 0)
{
lean_ctor_set(v___x_1139_, 4, v___x_1261_);
lean_ctor_set(v___x_1139_, 3, v_l_1232_);
lean_ctor_set(v___x_1139_, 2, v_v_1254_);
lean_ctor_set(v___x_1139_, 1, v_k_1253_);
lean_ctor_set(v___x_1139_, 0, v___x_1258_);
v___x_1263_ = v___x_1139_;
goto v_reusejp_1262_;
}
else
{
lean_object* v_reuseFailAlloc_1264_; 
v_reuseFailAlloc_1264_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1264_, 0, v___x_1258_);
lean_ctor_set(v_reuseFailAlloc_1264_, 1, v_k_1253_);
lean_ctor_set(v_reuseFailAlloc_1264_, 2, v_v_1254_);
lean_ctor_set(v_reuseFailAlloc_1264_, 3, v_l_1232_);
lean_ctor_set(v_reuseFailAlloc_1264_, 4, v___x_1261_);
v___x_1263_ = v_reuseFailAlloc_1264_;
goto v_reusejp_1262_;
}
v_reusejp_1262_:
{
return v___x_1263_;
}
}
}
}
}
else
{
lean_object* v_r_1270_; 
v_r_1270_ = lean_ctor_get(v___x_1142_, 4);
lean_inc(v_r_1270_);
if (!lean_is_scalar(v_r_1270_))
{
lean_object* v_k_1271_; lean_object* v_v_1272_; lean_object* v___x_1274_; uint8_t v_isShared_1275_; uint8_t v_isSharedCheck_1296_; 
lean_inc(v_l_1232_);
v_k_1271_ = lean_ctor_get(v___x_1142_, 1);
v_v_1272_ = lean_ctor_get(v___x_1142_, 2);
v_isSharedCheck_1296_ = !lean_is_exclusive(v___x_1142_);
if (v_isSharedCheck_1296_ == 0)
{
lean_object* v_unused_1297_; lean_object* v_unused_1298_; lean_object* v_unused_1299_; 
v_unused_1297_ = lean_ctor_get(v___x_1142_, 4);
lean_dec(v_unused_1297_);
v_unused_1298_ = lean_ctor_get(v___x_1142_, 3);
lean_dec(v_unused_1298_);
v_unused_1299_ = lean_ctor_get(v___x_1142_, 0);
lean_dec(v_unused_1299_);
v___x_1274_ = v___x_1142_;
v_isShared_1275_ = v_isSharedCheck_1296_;
goto v_resetjp_1273_;
}
else
{
lean_inc(v_v_1272_);
lean_inc(v_k_1271_);
lean_dec(v___x_1142_);
v___x_1274_ = lean_box(0);
v_isShared_1275_ = v_isSharedCheck_1296_;
goto v_resetjp_1273_;
}
v_resetjp_1273_:
{
lean_object* v_k_1276_; lean_object* v_v_1277_; lean_object* v___x_1279_; uint8_t v_isShared_1280_; uint8_t v_isSharedCheck_1292_; 
v_k_1276_ = lean_ctor_get(v_r_1270_, 1);
v_v_1277_ = lean_ctor_get(v_r_1270_, 2);
v_isSharedCheck_1292_ = !lean_is_exclusive(v_r_1270_);
if (v_isSharedCheck_1292_ == 0)
{
lean_object* v_unused_1293_; lean_object* v_unused_1294_; lean_object* v_unused_1295_; 
v_unused_1293_ = lean_ctor_get(v_r_1270_, 4);
lean_dec(v_unused_1293_);
v_unused_1294_ = lean_ctor_get(v_r_1270_, 3);
lean_dec(v_unused_1294_);
v_unused_1295_ = lean_ctor_get(v_r_1270_, 0);
lean_dec(v_unused_1295_);
v___x_1279_ = v_r_1270_;
v_isShared_1280_ = v_isSharedCheck_1292_;
goto v_resetjp_1278_;
}
else
{
lean_inc(v_v_1277_);
lean_inc(v_k_1276_);
lean_dec(v_r_1270_);
v___x_1279_ = lean_box(0);
v_isShared_1280_ = v_isSharedCheck_1292_;
goto v_resetjp_1278_;
}
v_resetjp_1278_:
{
lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1284_; 
v___x_1281_ = lean_unsigned_to_nat(3u);
v___x_1282_ = lean_unsigned_to_nat(1u);
if (v_isShared_1280_ == 0)
{
lean_ctor_set(v___x_1279_, 4, v_l_1232_);
lean_ctor_set(v___x_1279_, 3, v_l_1232_);
lean_ctor_set(v___x_1279_, 2, v_v_1272_);
lean_ctor_set(v___x_1279_, 1, v_k_1271_);
lean_ctor_set(v___x_1279_, 0, v___x_1282_);
v___x_1284_ = v___x_1279_;
goto v_reusejp_1283_;
}
else
{
lean_object* v_reuseFailAlloc_1291_; 
v_reuseFailAlloc_1291_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1291_, 0, v___x_1282_);
lean_ctor_set(v_reuseFailAlloc_1291_, 1, v_k_1271_);
lean_ctor_set(v_reuseFailAlloc_1291_, 2, v_v_1272_);
lean_ctor_set(v_reuseFailAlloc_1291_, 3, v_l_1232_);
lean_ctor_set(v_reuseFailAlloc_1291_, 4, v_l_1232_);
v___x_1284_ = v_reuseFailAlloc_1291_;
goto v_reusejp_1283_;
}
v_reusejp_1283_:
{
lean_object* v___x_1286_; 
if (v_isShared_1275_ == 0)
{
lean_ctor_set(v___x_1274_, 4, v_l_1232_);
lean_ctor_set(v___x_1274_, 2, v_v_1135_);
lean_ctor_set(v___x_1274_, 1, v_k_1134_);
lean_ctor_set(v___x_1274_, 0, v___x_1282_);
v___x_1286_ = v___x_1274_;
goto v_reusejp_1285_;
}
else
{
lean_object* v_reuseFailAlloc_1290_; 
v_reuseFailAlloc_1290_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1290_, 0, v___x_1282_);
lean_ctor_set(v_reuseFailAlloc_1290_, 1, v_k_1134_);
lean_ctor_set(v_reuseFailAlloc_1290_, 2, v_v_1135_);
lean_ctor_set(v_reuseFailAlloc_1290_, 3, v_l_1232_);
lean_ctor_set(v_reuseFailAlloc_1290_, 4, v_l_1232_);
v___x_1286_ = v_reuseFailAlloc_1290_;
goto v_reusejp_1285_;
}
v_reusejp_1285_:
{
lean_object* v___x_1288_; 
if (v_isShared_1140_ == 0)
{
lean_ctor_set(v___x_1139_, 4, v___x_1286_);
lean_ctor_set(v___x_1139_, 3, v___x_1284_);
lean_ctor_set(v___x_1139_, 2, v_v_1277_);
lean_ctor_set(v___x_1139_, 1, v_k_1276_);
lean_ctor_set(v___x_1139_, 0, v___x_1281_);
v___x_1288_ = v___x_1139_;
goto v_reusejp_1287_;
}
else
{
lean_object* v_reuseFailAlloc_1289_; 
v_reuseFailAlloc_1289_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1289_, 0, v___x_1281_);
lean_ctor_set(v_reuseFailAlloc_1289_, 1, v_k_1276_);
lean_ctor_set(v_reuseFailAlloc_1289_, 2, v_v_1277_);
lean_ctor_set(v_reuseFailAlloc_1289_, 3, v___x_1284_);
lean_ctor_set(v_reuseFailAlloc_1289_, 4, v___x_1286_);
v___x_1288_ = v_reuseFailAlloc_1289_;
goto v_reusejp_1287_;
}
v_reusejp_1287_:
{
return v___x_1288_;
}
}
}
}
}
}
else
{
lean_object* v___x_1300_; lean_object* v___x_1302_; 
v___x_1300_ = lean_unsigned_to_nat(2u);
if (v_isShared_1140_ == 0)
{
lean_ctor_set(v___x_1139_, 4, v_r_1270_);
lean_ctor_set(v___x_1139_, 3, v___x_1142_);
lean_ctor_set(v___x_1139_, 0, v___x_1300_);
v___x_1302_ = v___x_1139_;
goto v_reusejp_1301_;
}
else
{
lean_object* v_reuseFailAlloc_1303_; 
v_reuseFailAlloc_1303_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1303_, 0, v___x_1300_);
lean_ctor_set(v_reuseFailAlloc_1303_, 1, v_k_1134_);
lean_ctor_set(v_reuseFailAlloc_1303_, 2, v_v_1135_);
lean_ctor_set(v_reuseFailAlloc_1303_, 3, v___x_1142_);
lean_ctor_set(v_reuseFailAlloc_1303_, 4, v_r_1270_);
v___x_1302_ = v_reuseFailAlloc_1303_;
goto v_reusejp_1301_;
}
v_reusejp_1301_:
{
return v___x_1302_;
}
}
}
}
else
{
lean_object* v___x_1304_; lean_object* v___x_1306_; 
v___x_1304_ = lean_unsigned_to_nat(1u);
if (v_isShared_1140_ == 0)
{
lean_ctor_set(v___x_1139_, 4, v___x_1142_);
lean_ctor_set(v___x_1139_, 3, v___x_1142_);
lean_ctor_set(v___x_1139_, 0, v___x_1304_);
v___x_1306_ = v___x_1139_;
goto v_reusejp_1305_;
}
else
{
lean_object* v_reuseFailAlloc_1307_; 
v_reuseFailAlloc_1307_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1307_, 0, v___x_1304_);
lean_ctor_set(v_reuseFailAlloc_1307_, 1, v_k_1134_);
lean_ctor_set(v_reuseFailAlloc_1307_, 2, v_v_1135_);
lean_ctor_set(v_reuseFailAlloc_1307_, 3, v___x_1142_);
lean_ctor_set(v_reuseFailAlloc_1307_, 4, v___x_1142_);
v___x_1306_ = v_reuseFailAlloc_1307_;
goto v_reusejp_1305_;
}
v_reusejp_1305_:
{
return v___x_1306_;
}
}
}
}
case 1:
{
lean_object* v___x_1309_; 
lean_dec(v_v_1135_);
lean_dec(v_k_1134_);
if (v_isShared_1140_ == 0)
{
lean_ctor_set(v___x_1139_, 2, v_v_1131_);
lean_ctor_set(v___x_1139_, 1, v_k_1130_);
v___x_1309_ = v___x_1139_;
goto v_reusejp_1308_;
}
else
{
lean_object* v_reuseFailAlloc_1310_; 
v_reuseFailAlloc_1310_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1310_, 0, v_size_1133_);
lean_ctor_set(v_reuseFailAlloc_1310_, 1, v_k_1130_);
lean_ctor_set(v_reuseFailAlloc_1310_, 2, v_v_1131_);
lean_ctor_set(v_reuseFailAlloc_1310_, 3, v_l_1136_);
lean_ctor_set(v_reuseFailAlloc_1310_, 4, v_r_1137_);
v___x_1309_ = v_reuseFailAlloc_1310_;
goto v_reusejp_1308_;
}
v_reusejp_1308_:
{
return v___x_1309_;
}
}
case 2:
{
lean_object* v___x_1311_; 
lean_dec(v_size_1133_);
v___x_1311_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg(v_k_1130_, v_v_1131_, v_r_1137_);
if (!lean_is_scalar(v_l_1136_))
{
if (!lean_is_scalar(v___x_1311_))
{
lean_object* v_size_1312_; lean_object* v_size_1313_; lean_object* v_k_1314_; lean_object* v_v_1315_; lean_object* v_l_1316_; lean_object* v_r_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; uint8_t v___x_1320_; 
v_size_1312_ = lean_ctor_get(v_l_1136_, 0);
v_size_1313_ = lean_ctor_get(v___x_1311_, 0);
v_k_1314_ = lean_ctor_get(v___x_1311_, 1);
v_v_1315_ = lean_ctor_get(v___x_1311_, 2);
v_l_1316_ = lean_ctor_get(v___x_1311_, 3);
lean_inc(v_l_1316_);
v_r_1317_ = lean_ctor_get(v___x_1311_, 4);
v___x_1318_ = lean_unsigned_to_nat(3u);
v___x_1319_ = lean_nat_mul(v___x_1318_, v_size_1312_);
v___x_1320_ = lean_nat_dec_lt(v___x_1319_, v_size_1313_);
lean_dec(v___x_1319_);
if (v___x_1320_ == 0)
{
lean_object* v___x_1321_; lean_object* v___x_1322_; lean_object* v___x_1323_; lean_object* v___x_1325_; 
lean_dec(v_l_1316_);
v___x_1321_ = lean_unsigned_to_nat(1u);
v___x_1322_ = lean_nat_add(v___x_1321_, v_size_1312_);
v___x_1323_ = lean_nat_add(v___x_1322_, v_size_1313_);
lean_dec(v___x_1322_);
if (v_isShared_1140_ == 0)
{
lean_ctor_set(v___x_1139_, 4, v___x_1311_);
lean_ctor_set(v___x_1139_, 0, v___x_1323_);
v___x_1325_ = v___x_1139_;
goto v_reusejp_1324_;
}
else
{
lean_object* v_reuseFailAlloc_1326_; 
v_reuseFailAlloc_1326_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1326_, 0, v___x_1323_);
lean_ctor_set(v_reuseFailAlloc_1326_, 1, v_k_1134_);
lean_ctor_set(v_reuseFailAlloc_1326_, 2, v_v_1135_);
lean_ctor_set(v_reuseFailAlloc_1326_, 3, v_l_1136_);
lean_ctor_set(v_reuseFailAlloc_1326_, 4, v___x_1311_);
v___x_1325_ = v_reuseFailAlloc_1326_;
goto v_reusejp_1324_;
}
v_reusejp_1324_:
{
return v___x_1325_;
}
}
else
{
lean_object* v___x_1328_; uint8_t v_isShared_1329_; uint8_t v_isSharedCheck_1387_; 
lean_inc(v_r_1317_);
lean_inc(v_v_1315_);
lean_inc(v_k_1314_);
lean_inc(v_size_1313_);
v_isSharedCheck_1387_ = !lean_is_exclusive(v___x_1311_);
if (v_isSharedCheck_1387_ == 0)
{
lean_object* v_unused_1388_; lean_object* v_unused_1389_; lean_object* v_unused_1390_; lean_object* v_unused_1391_; lean_object* v_unused_1392_; 
v_unused_1388_ = lean_ctor_get(v___x_1311_, 4);
lean_dec(v_unused_1388_);
v_unused_1389_ = lean_ctor_get(v___x_1311_, 3);
lean_dec(v_unused_1389_);
v_unused_1390_ = lean_ctor_get(v___x_1311_, 2);
lean_dec(v_unused_1390_);
v_unused_1391_ = lean_ctor_get(v___x_1311_, 1);
lean_dec(v_unused_1391_);
v_unused_1392_ = lean_ctor_get(v___x_1311_, 0);
lean_dec(v_unused_1392_);
v___x_1328_ = v___x_1311_;
v_isShared_1329_ = v_isSharedCheck_1387_;
goto v_resetjp_1327_;
}
else
{
lean_dec(v___x_1311_);
v___x_1328_ = lean_box(0);
v_isShared_1329_ = v_isSharedCheck_1387_;
goto v_resetjp_1327_;
}
v_resetjp_1327_:
{
if (!lean_is_scalar(v_l_1316_))
{
if (!lean_is_scalar(v_r_1317_))
{
lean_object* v_size_1330_; lean_object* v_k_1331_; lean_object* v_v_1332_; lean_object* v_l_1333_; lean_object* v_r_1334_; lean_object* v_size_1335_; lean_object* v___x_1336_; lean_object* v___x_1337_; uint8_t v___x_1338_; 
v_size_1330_ = lean_ctor_get(v_l_1316_, 0);
v_k_1331_ = lean_ctor_get(v_l_1316_, 1);
v_v_1332_ = lean_ctor_get(v_l_1316_, 2);
v_l_1333_ = lean_ctor_get(v_l_1316_, 3);
v_r_1334_ = lean_ctor_get(v_l_1316_, 4);
v_size_1335_ = lean_ctor_get(v_r_1317_, 0);
v___x_1336_ = lean_unsigned_to_nat(2u);
v___x_1337_ = lean_nat_mul(v___x_1336_, v_size_1335_);
v___x_1338_ = lean_nat_dec_lt(v_size_1330_, v___x_1337_);
lean_dec(v___x_1337_);
if (v___x_1338_ == 0)
{
lean_object* v___x_1340_; uint8_t v_isShared_1341_; uint8_t v_isSharedCheck_1367_; 
lean_inc(v_r_1334_);
lean_inc(v_l_1333_);
lean_inc(v_v_1332_);
lean_inc(v_k_1331_);
v_isSharedCheck_1367_ = !lean_is_exclusive(v_l_1316_);
if (v_isSharedCheck_1367_ == 0)
{
lean_object* v_unused_1368_; lean_object* v_unused_1369_; lean_object* v_unused_1370_; lean_object* v_unused_1371_; lean_object* v_unused_1372_; 
v_unused_1368_ = lean_ctor_get(v_l_1316_, 4);
lean_dec(v_unused_1368_);
v_unused_1369_ = lean_ctor_get(v_l_1316_, 3);
lean_dec(v_unused_1369_);
v_unused_1370_ = lean_ctor_get(v_l_1316_, 2);
lean_dec(v_unused_1370_);
v_unused_1371_ = lean_ctor_get(v_l_1316_, 1);
lean_dec(v_unused_1371_);
v_unused_1372_ = lean_ctor_get(v_l_1316_, 0);
lean_dec(v_unused_1372_);
v___x_1340_ = v_l_1316_;
v_isShared_1341_ = v_isSharedCheck_1367_;
goto v_resetjp_1339_;
}
else
{
lean_dec(v_l_1316_);
v___x_1340_ = lean_box(0);
v_isShared_1341_ = v_isSharedCheck_1367_;
goto v_resetjp_1339_;
}
v_resetjp_1339_:
{
lean_object* v___x_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; lean_object* v___y_1346_; lean_object* v___y_1347_; lean_object* v___y_1348_; lean_object* v___y_1357_; 
v___x_1342_ = lean_unsigned_to_nat(1u);
v___x_1343_ = lean_nat_add(v___x_1342_, v_size_1312_);
v___x_1344_ = lean_nat_add(v___x_1343_, v_size_1313_);
lean_dec(v_size_1313_);
if (!lean_is_scalar(v_l_1333_))
{
lean_object* v_size_1365_; 
v_size_1365_ = lean_ctor_get(v_l_1333_, 0);
lean_inc(v_size_1365_);
v___y_1357_ = v_size_1365_;
goto v___jp_1356_;
}
else
{
lean_object* v___x_1366_; 
v___x_1366_ = lean_unsigned_to_nat(0u);
v___y_1357_ = v___x_1366_;
goto v___jp_1356_;
}
v___jp_1345_:
{
lean_object* v___x_1349_; lean_object* v___x_1351_; 
v___x_1349_ = lean_nat_add(v___y_1347_, v___y_1348_);
lean_dec(v___y_1348_);
lean_dec(v___y_1347_);
if (v_isShared_1341_ == 0)
{
lean_ctor_set(v___x_1340_, 4, v_r_1317_);
lean_ctor_set(v___x_1340_, 3, v_r_1334_);
lean_ctor_set(v___x_1340_, 2, v_v_1315_);
lean_ctor_set(v___x_1340_, 1, v_k_1314_);
lean_ctor_set(v___x_1340_, 0, v___x_1349_);
v___x_1351_ = v___x_1340_;
goto v_reusejp_1350_;
}
else
{
lean_object* v_reuseFailAlloc_1355_; 
v_reuseFailAlloc_1355_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1355_, 0, v___x_1349_);
lean_ctor_set(v_reuseFailAlloc_1355_, 1, v_k_1314_);
lean_ctor_set(v_reuseFailAlloc_1355_, 2, v_v_1315_);
lean_ctor_set(v_reuseFailAlloc_1355_, 3, v_r_1334_);
lean_ctor_set(v_reuseFailAlloc_1355_, 4, v_r_1317_);
v___x_1351_ = v_reuseFailAlloc_1355_;
goto v_reusejp_1350_;
}
v_reusejp_1350_:
{
lean_object* v___x_1353_; 
if (v_isShared_1329_ == 0)
{
lean_ctor_set(v___x_1328_, 4, v___x_1351_);
lean_ctor_set(v___x_1328_, 3, v___y_1346_);
lean_ctor_set(v___x_1328_, 2, v_v_1332_);
lean_ctor_set(v___x_1328_, 1, v_k_1331_);
lean_ctor_set(v___x_1328_, 0, v___x_1344_);
v___x_1353_ = v___x_1328_;
goto v_reusejp_1352_;
}
else
{
lean_object* v_reuseFailAlloc_1354_; 
v_reuseFailAlloc_1354_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1354_, 0, v___x_1344_);
lean_ctor_set(v_reuseFailAlloc_1354_, 1, v_k_1331_);
lean_ctor_set(v_reuseFailAlloc_1354_, 2, v_v_1332_);
lean_ctor_set(v_reuseFailAlloc_1354_, 3, v___y_1346_);
lean_ctor_set(v_reuseFailAlloc_1354_, 4, v___x_1351_);
v___x_1353_ = v_reuseFailAlloc_1354_;
goto v_reusejp_1352_;
}
v_reusejp_1352_:
{
return v___x_1353_;
}
}
}
v___jp_1356_:
{
lean_object* v___x_1358_; lean_object* v___x_1360_; 
v___x_1358_ = lean_nat_add(v___x_1343_, v___y_1357_);
lean_dec(v___y_1357_);
lean_dec(v___x_1343_);
if (v_isShared_1140_ == 0)
{
lean_ctor_set(v___x_1139_, 4, v_l_1333_);
lean_ctor_set(v___x_1139_, 0, v___x_1358_);
v___x_1360_ = v___x_1139_;
goto v_reusejp_1359_;
}
else
{
lean_object* v_reuseFailAlloc_1364_; 
v_reuseFailAlloc_1364_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1364_, 0, v___x_1358_);
lean_ctor_set(v_reuseFailAlloc_1364_, 1, v_k_1134_);
lean_ctor_set(v_reuseFailAlloc_1364_, 2, v_v_1135_);
lean_ctor_set(v_reuseFailAlloc_1364_, 3, v_l_1136_);
lean_ctor_set(v_reuseFailAlloc_1364_, 4, v_l_1333_);
v___x_1360_ = v_reuseFailAlloc_1364_;
goto v_reusejp_1359_;
}
v_reusejp_1359_:
{
lean_object* v___x_1361_; 
v___x_1361_ = lean_nat_add(v___x_1342_, v_size_1335_);
if (!lean_is_scalar(v_r_1334_))
{
lean_object* v_size_1362_; 
v_size_1362_ = lean_ctor_get(v_r_1334_, 0);
lean_inc(v_size_1362_);
v___y_1346_ = v___x_1360_;
v___y_1347_ = v___x_1361_;
v___y_1348_ = v_size_1362_;
goto v___jp_1345_;
}
else
{
lean_object* v___x_1363_; 
v___x_1363_ = lean_unsigned_to_nat(0u);
v___y_1346_ = v___x_1360_;
v___y_1347_ = v___x_1361_;
v___y_1348_ = v___x_1363_;
goto v___jp_1345_;
}
}
}
}
}
else
{
lean_object* v___x_1373_; lean_object* v___x_1374_; lean_object* v___x_1375_; lean_object* v___x_1376_; lean_object* v___x_1378_; 
v___x_1373_ = lean_unsigned_to_nat(1u);
v___x_1374_ = lean_nat_add(v___x_1373_, v_size_1312_);
v___x_1375_ = lean_nat_add(v___x_1374_, v_size_1313_);
lean_dec(v_size_1313_);
v___x_1376_ = lean_nat_add(v___x_1374_, v_size_1330_);
lean_dec(v___x_1374_);
if (v_isShared_1329_ == 0)
{
lean_ctor_set(v___x_1328_, 4, v_l_1316_);
lean_ctor_set(v___x_1328_, 3, v_l_1136_);
lean_ctor_set(v___x_1328_, 2, v_v_1135_);
lean_ctor_set(v___x_1328_, 1, v_k_1134_);
lean_ctor_set(v___x_1328_, 0, v___x_1376_);
v___x_1378_ = v___x_1328_;
goto v_reusejp_1377_;
}
else
{
lean_object* v_reuseFailAlloc_1382_; 
v_reuseFailAlloc_1382_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1382_, 0, v___x_1376_);
lean_ctor_set(v_reuseFailAlloc_1382_, 1, v_k_1134_);
lean_ctor_set(v_reuseFailAlloc_1382_, 2, v_v_1135_);
lean_ctor_set(v_reuseFailAlloc_1382_, 3, v_l_1136_);
lean_ctor_set(v_reuseFailAlloc_1382_, 4, v_l_1316_);
v___x_1378_ = v_reuseFailAlloc_1382_;
goto v_reusejp_1377_;
}
v_reusejp_1377_:
{
lean_object* v___x_1380_; 
if (v_isShared_1140_ == 0)
{
lean_ctor_set(v___x_1139_, 4, v_r_1317_);
lean_ctor_set(v___x_1139_, 3, v___x_1378_);
lean_ctor_set(v___x_1139_, 2, v_v_1315_);
lean_ctor_set(v___x_1139_, 1, v_k_1314_);
lean_ctor_set(v___x_1139_, 0, v___x_1375_);
v___x_1380_ = v___x_1139_;
goto v_reusejp_1379_;
}
else
{
lean_object* v_reuseFailAlloc_1381_; 
v_reuseFailAlloc_1381_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1381_, 0, v___x_1375_);
lean_ctor_set(v_reuseFailAlloc_1381_, 1, v_k_1314_);
lean_ctor_set(v_reuseFailAlloc_1381_, 2, v_v_1315_);
lean_ctor_set(v_reuseFailAlloc_1381_, 3, v___x_1378_);
lean_ctor_set(v_reuseFailAlloc_1381_, 4, v_r_1317_);
v___x_1380_ = v_reuseFailAlloc_1381_;
goto v_reusejp_1379_;
}
v_reusejp_1379_:
{
return v___x_1380_;
}
}
}
}
else
{
lean_object* v___x_1383_; lean_object* v___x_1384_; 
lean_dec_ref_known(v_l_1316_, 5);
lean_del_object(v___x_1328_);
lean_dec(v_v_1315_);
lean_dec(v_k_1314_);
lean_dec(v_size_1313_);
lean_dec_ref_known(v_l_1136_, 5);
lean_del_object(v___x_1139_);
lean_dec(v_v_1135_);
lean_dec(v_k_1134_);
v___x_1383_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__7, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__7_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__7);
v___x_1384_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0_spec__1___redArg(v___x_1383_);
return v___x_1384_;
}
}
else
{
lean_object* v___x_1385_; lean_object* v___x_1386_; 
lean_del_object(v___x_1328_);
lean_dec(v_r_1317_);
lean_dec(v_v_1315_);
lean_dec(v_k_1314_);
lean_dec(v_size_1313_);
lean_dec_ref_known(v_l_1136_, 5);
lean_del_object(v___x_1139_);
lean_dec(v_v_1135_);
lean_dec(v_k_1134_);
v___x_1385_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__8, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__8_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg___closed__8);
v___x_1386_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0_spec__1___redArg(v___x_1385_);
return v___x_1386_;
}
}
}
}
else
{
lean_object* v_size_1393_; lean_object* v___x_1394_; lean_object* v___x_1395_; lean_object* v___x_1397_; 
v_size_1393_ = lean_ctor_get(v_l_1136_, 0);
v___x_1394_ = lean_unsigned_to_nat(1u);
v___x_1395_ = lean_nat_add(v___x_1394_, v_size_1393_);
if (v_isShared_1140_ == 0)
{
lean_ctor_set(v___x_1139_, 4, v___x_1311_);
lean_ctor_set(v___x_1139_, 0, v___x_1395_);
v___x_1397_ = v___x_1139_;
goto v_reusejp_1396_;
}
else
{
lean_object* v_reuseFailAlloc_1398_; 
v_reuseFailAlloc_1398_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1398_, 0, v___x_1395_);
lean_ctor_set(v_reuseFailAlloc_1398_, 1, v_k_1134_);
lean_ctor_set(v_reuseFailAlloc_1398_, 2, v_v_1135_);
lean_ctor_set(v_reuseFailAlloc_1398_, 3, v_l_1136_);
lean_ctor_set(v_reuseFailAlloc_1398_, 4, v___x_1311_);
v___x_1397_ = v_reuseFailAlloc_1398_;
goto v_reusejp_1396_;
}
v_reusejp_1396_:
{
return v___x_1397_;
}
}
}
else
{
if (!lean_is_scalar(v___x_1311_))
{
lean_object* v_l_1399_; 
v_l_1399_ = lean_ctor_get(v___x_1311_, 3);
lean_inc(v_l_1399_);
if (!lean_is_scalar(v_l_1399_))
{
lean_object* v_r_1400_; 
v_r_1400_ = lean_ctor_get(v___x_1311_, 4);
lean_inc(v_r_1400_);
if (!lean_is_scalar(v_r_1400_))
{
lean_object* v_size_1401_; lean_object* v_k_1402_; lean_object* v_v_1403_; lean_object* v___x_1405_; uint8_t v_isShared_1406_; uint8_t v_isSharedCheck_1417_; 
v_size_1401_ = lean_ctor_get(v___x_1311_, 0);
v_k_1402_ = lean_ctor_get(v___x_1311_, 1);
v_v_1403_ = lean_ctor_get(v___x_1311_, 2);
v_isSharedCheck_1417_ = !lean_is_exclusive(v___x_1311_);
if (v_isSharedCheck_1417_ == 0)
{
lean_object* v_unused_1418_; lean_object* v_unused_1419_; 
v_unused_1418_ = lean_ctor_get(v___x_1311_, 4);
lean_dec(v_unused_1418_);
v_unused_1419_ = lean_ctor_get(v___x_1311_, 3);
lean_dec(v_unused_1419_);
v___x_1405_ = v___x_1311_;
v_isShared_1406_ = v_isSharedCheck_1417_;
goto v_resetjp_1404_;
}
else
{
lean_inc(v_v_1403_);
lean_inc(v_k_1402_);
lean_inc(v_size_1401_);
lean_dec(v___x_1311_);
v___x_1405_ = lean_box(0);
v_isShared_1406_ = v_isSharedCheck_1417_;
goto v_resetjp_1404_;
}
v_resetjp_1404_:
{
lean_object* v_size_1407_; lean_object* v___x_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; lean_object* v___x_1412_; 
v_size_1407_ = lean_ctor_get(v_l_1399_, 0);
v___x_1408_ = lean_unsigned_to_nat(1u);
v___x_1409_ = lean_nat_add(v___x_1408_, v_size_1401_);
lean_dec(v_size_1401_);
v___x_1410_ = lean_nat_add(v___x_1408_, v_size_1407_);
if (v_isShared_1406_ == 0)
{
lean_ctor_set(v___x_1405_, 4, v_l_1399_);
lean_ctor_set(v___x_1405_, 3, v_l_1136_);
lean_ctor_set(v___x_1405_, 2, v_v_1135_);
lean_ctor_set(v___x_1405_, 1, v_k_1134_);
lean_ctor_set(v___x_1405_, 0, v___x_1410_);
v___x_1412_ = v___x_1405_;
goto v_reusejp_1411_;
}
else
{
lean_object* v_reuseFailAlloc_1416_; 
v_reuseFailAlloc_1416_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1416_, 0, v___x_1410_);
lean_ctor_set(v_reuseFailAlloc_1416_, 1, v_k_1134_);
lean_ctor_set(v_reuseFailAlloc_1416_, 2, v_v_1135_);
lean_ctor_set(v_reuseFailAlloc_1416_, 3, v_l_1136_);
lean_ctor_set(v_reuseFailAlloc_1416_, 4, v_l_1399_);
v___x_1412_ = v_reuseFailAlloc_1416_;
goto v_reusejp_1411_;
}
v_reusejp_1411_:
{
lean_object* v___x_1414_; 
if (v_isShared_1140_ == 0)
{
lean_ctor_set(v___x_1139_, 4, v_r_1400_);
lean_ctor_set(v___x_1139_, 3, v___x_1412_);
lean_ctor_set(v___x_1139_, 2, v_v_1403_);
lean_ctor_set(v___x_1139_, 1, v_k_1402_);
lean_ctor_set(v___x_1139_, 0, v___x_1409_);
v___x_1414_ = v___x_1139_;
goto v_reusejp_1413_;
}
else
{
lean_object* v_reuseFailAlloc_1415_; 
v_reuseFailAlloc_1415_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1415_, 0, v___x_1409_);
lean_ctor_set(v_reuseFailAlloc_1415_, 1, v_k_1402_);
lean_ctor_set(v_reuseFailAlloc_1415_, 2, v_v_1403_);
lean_ctor_set(v_reuseFailAlloc_1415_, 3, v___x_1412_);
lean_ctor_set(v_reuseFailAlloc_1415_, 4, v_r_1400_);
v___x_1414_ = v_reuseFailAlloc_1415_;
goto v_reusejp_1413_;
}
v_reusejp_1413_:
{
return v___x_1414_;
}
}
}
}
else
{
lean_object* v_k_1420_; lean_object* v_v_1421_; lean_object* v___x_1423_; uint8_t v_isShared_1424_; uint8_t v_isSharedCheck_1445_; 
v_k_1420_ = lean_ctor_get(v___x_1311_, 1);
v_v_1421_ = lean_ctor_get(v___x_1311_, 2);
v_isSharedCheck_1445_ = !lean_is_exclusive(v___x_1311_);
if (v_isSharedCheck_1445_ == 0)
{
lean_object* v_unused_1446_; lean_object* v_unused_1447_; lean_object* v_unused_1448_; 
v_unused_1446_ = lean_ctor_get(v___x_1311_, 4);
lean_dec(v_unused_1446_);
v_unused_1447_ = lean_ctor_get(v___x_1311_, 3);
lean_dec(v_unused_1447_);
v_unused_1448_ = lean_ctor_get(v___x_1311_, 0);
lean_dec(v_unused_1448_);
v___x_1423_ = v___x_1311_;
v_isShared_1424_ = v_isSharedCheck_1445_;
goto v_resetjp_1422_;
}
else
{
lean_inc(v_v_1421_);
lean_inc(v_k_1420_);
lean_dec(v___x_1311_);
v___x_1423_ = lean_box(0);
v_isShared_1424_ = v_isSharedCheck_1445_;
goto v_resetjp_1422_;
}
v_resetjp_1422_:
{
lean_object* v_k_1425_; lean_object* v_v_1426_; lean_object* v___x_1428_; uint8_t v_isShared_1429_; uint8_t v_isSharedCheck_1441_; 
v_k_1425_ = lean_ctor_get(v_l_1399_, 1);
v_v_1426_ = lean_ctor_get(v_l_1399_, 2);
v_isSharedCheck_1441_ = !lean_is_exclusive(v_l_1399_);
if (v_isSharedCheck_1441_ == 0)
{
lean_object* v_unused_1442_; lean_object* v_unused_1443_; lean_object* v_unused_1444_; 
v_unused_1442_ = lean_ctor_get(v_l_1399_, 4);
lean_dec(v_unused_1442_);
v_unused_1443_ = lean_ctor_get(v_l_1399_, 3);
lean_dec(v_unused_1443_);
v_unused_1444_ = lean_ctor_get(v_l_1399_, 0);
lean_dec(v_unused_1444_);
v___x_1428_ = v_l_1399_;
v_isShared_1429_ = v_isSharedCheck_1441_;
goto v_resetjp_1427_;
}
else
{
lean_inc(v_v_1426_);
lean_inc(v_k_1425_);
lean_dec(v_l_1399_);
v___x_1428_ = lean_box(0);
v_isShared_1429_ = v_isSharedCheck_1441_;
goto v_resetjp_1427_;
}
v_resetjp_1427_:
{
lean_object* v___x_1430_; lean_object* v___x_1431_; lean_object* v___x_1433_; 
v___x_1430_ = lean_unsigned_to_nat(3u);
v___x_1431_ = lean_unsigned_to_nat(1u);
if (v_isShared_1429_ == 0)
{
lean_ctor_set(v___x_1428_, 4, v_r_1400_);
lean_ctor_set(v___x_1428_, 3, v_r_1400_);
lean_ctor_set(v___x_1428_, 2, v_v_1135_);
lean_ctor_set(v___x_1428_, 1, v_k_1134_);
lean_ctor_set(v___x_1428_, 0, v___x_1431_);
v___x_1433_ = v___x_1428_;
goto v_reusejp_1432_;
}
else
{
lean_object* v_reuseFailAlloc_1440_; 
v_reuseFailAlloc_1440_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1440_, 0, v___x_1431_);
lean_ctor_set(v_reuseFailAlloc_1440_, 1, v_k_1134_);
lean_ctor_set(v_reuseFailAlloc_1440_, 2, v_v_1135_);
lean_ctor_set(v_reuseFailAlloc_1440_, 3, v_r_1400_);
lean_ctor_set(v_reuseFailAlloc_1440_, 4, v_r_1400_);
v___x_1433_ = v_reuseFailAlloc_1440_;
goto v_reusejp_1432_;
}
v_reusejp_1432_:
{
lean_object* v___x_1435_; 
if (v_isShared_1424_ == 0)
{
lean_ctor_set(v___x_1423_, 3, v_r_1400_);
lean_ctor_set(v___x_1423_, 0, v___x_1431_);
v___x_1435_ = v___x_1423_;
goto v_reusejp_1434_;
}
else
{
lean_object* v_reuseFailAlloc_1439_; 
v_reuseFailAlloc_1439_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1439_, 0, v___x_1431_);
lean_ctor_set(v_reuseFailAlloc_1439_, 1, v_k_1420_);
lean_ctor_set(v_reuseFailAlloc_1439_, 2, v_v_1421_);
lean_ctor_set(v_reuseFailAlloc_1439_, 3, v_r_1400_);
lean_ctor_set(v_reuseFailAlloc_1439_, 4, v_r_1400_);
v___x_1435_ = v_reuseFailAlloc_1439_;
goto v_reusejp_1434_;
}
v_reusejp_1434_:
{
lean_object* v___x_1437_; 
if (v_isShared_1140_ == 0)
{
lean_ctor_set(v___x_1139_, 4, v___x_1435_);
lean_ctor_set(v___x_1139_, 3, v___x_1433_);
lean_ctor_set(v___x_1139_, 2, v_v_1426_);
lean_ctor_set(v___x_1139_, 1, v_k_1425_);
lean_ctor_set(v___x_1139_, 0, v___x_1430_);
v___x_1437_ = v___x_1139_;
goto v_reusejp_1436_;
}
else
{
lean_object* v_reuseFailAlloc_1438_; 
v_reuseFailAlloc_1438_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1438_, 0, v___x_1430_);
lean_ctor_set(v_reuseFailAlloc_1438_, 1, v_k_1425_);
lean_ctor_set(v_reuseFailAlloc_1438_, 2, v_v_1426_);
lean_ctor_set(v_reuseFailAlloc_1438_, 3, v___x_1433_);
lean_ctor_set(v_reuseFailAlloc_1438_, 4, v___x_1435_);
v___x_1437_ = v_reuseFailAlloc_1438_;
goto v_reusejp_1436_;
}
v_reusejp_1436_:
{
return v___x_1437_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_1449_; 
v_r_1449_ = lean_ctor_get(v___x_1311_, 4);
lean_inc(v_r_1449_);
if (!lean_is_scalar(v_r_1449_))
{
lean_object* v_k_1450_; lean_object* v_v_1451_; lean_object* v___x_1453_; uint8_t v_isShared_1454_; uint8_t v_isSharedCheck_1463_; 
v_k_1450_ = lean_ctor_get(v___x_1311_, 1);
v_v_1451_ = lean_ctor_get(v___x_1311_, 2);
v_isSharedCheck_1463_ = !lean_is_exclusive(v___x_1311_);
if (v_isSharedCheck_1463_ == 0)
{
lean_object* v_unused_1464_; lean_object* v_unused_1465_; lean_object* v_unused_1466_; 
v_unused_1464_ = lean_ctor_get(v___x_1311_, 4);
lean_dec(v_unused_1464_);
v_unused_1465_ = lean_ctor_get(v___x_1311_, 3);
lean_dec(v_unused_1465_);
v_unused_1466_ = lean_ctor_get(v___x_1311_, 0);
lean_dec(v_unused_1466_);
v___x_1453_ = v___x_1311_;
v_isShared_1454_ = v_isSharedCheck_1463_;
goto v_resetjp_1452_;
}
else
{
lean_inc(v_v_1451_);
lean_inc(v_k_1450_);
lean_dec(v___x_1311_);
v___x_1453_ = lean_box(0);
v_isShared_1454_ = v_isSharedCheck_1463_;
goto v_resetjp_1452_;
}
v_resetjp_1452_:
{
lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1458_; 
v___x_1455_ = lean_unsigned_to_nat(3u);
v___x_1456_ = lean_unsigned_to_nat(1u);
if (v_isShared_1454_ == 0)
{
lean_ctor_set(v___x_1453_, 4, v_l_1399_);
lean_ctor_set(v___x_1453_, 2, v_v_1135_);
lean_ctor_set(v___x_1453_, 1, v_k_1134_);
lean_ctor_set(v___x_1453_, 0, v___x_1456_);
v___x_1458_ = v___x_1453_;
goto v_reusejp_1457_;
}
else
{
lean_object* v_reuseFailAlloc_1462_; 
v_reuseFailAlloc_1462_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1462_, 0, v___x_1456_);
lean_ctor_set(v_reuseFailAlloc_1462_, 1, v_k_1134_);
lean_ctor_set(v_reuseFailAlloc_1462_, 2, v_v_1135_);
lean_ctor_set(v_reuseFailAlloc_1462_, 3, v_l_1399_);
lean_ctor_set(v_reuseFailAlloc_1462_, 4, v_l_1399_);
v___x_1458_ = v_reuseFailAlloc_1462_;
goto v_reusejp_1457_;
}
v_reusejp_1457_:
{
lean_object* v___x_1460_; 
if (v_isShared_1140_ == 0)
{
lean_ctor_set(v___x_1139_, 4, v_r_1449_);
lean_ctor_set(v___x_1139_, 3, v___x_1458_);
lean_ctor_set(v___x_1139_, 2, v_v_1451_);
lean_ctor_set(v___x_1139_, 1, v_k_1450_);
lean_ctor_set(v___x_1139_, 0, v___x_1455_);
v___x_1460_ = v___x_1139_;
goto v_reusejp_1459_;
}
else
{
lean_object* v_reuseFailAlloc_1461_; 
v_reuseFailAlloc_1461_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1461_, 0, v___x_1455_);
lean_ctor_set(v_reuseFailAlloc_1461_, 1, v_k_1450_);
lean_ctor_set(v_reuseFailAlloc_1461_, 2, v_v_1451_);
lean_ctor_set(v_reuseFailAlloc_1461_, 3, v___x_1458_);
lean_ctor_set(v_reuseFailAlloc_1461_, 4, v_r_1449_);
v___x_1460_ = v_reuseFailAlloc_1461_;
goto v_reusejp_1459_;
}
v_reusejp_1459_:
{
return v___x_1460_;
}
}
}
}
else
{
lean_object* v___x_1467_; lean_object* v___x_1469_; 
v___x_1467_ = lean_unsigned_to_nat(2u);
if (v_isShared_1140_ == 0)
{
lean_ctor_set(v___x_1139_, 4, v___x_1311_);
lean_ctor_set(v___x_1139_, 3, v_r_1449_);
lean_ctor_set(v___x_1139_, 0, v___x_1467_);
v___x_1469_ = v___x_1139_;
goto v_reusejp_1468_;
}
else
{
lean_object* v_reuseFailAlloc_1470_; 
v_reuseFailAlloc_1470_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1470_, 0, v___x_1467_);
lean_ctor_set(v_reuseFailAlloc_1470_, 1, v_k_1134_);
lean_ctor_set(v_reuseFailAlloc_1470_, 2, v_v_1135_);
lean_ctor_set(v_reuseFailAlloc_1470_, 3, v_r_1449_);
lean_ctor_set(v_reuseFailAlloc_1470_, 4, v___x_1311_);
v___x_1469_ = v_reuseFailAlloc_1470_;
goto v_reusejp_1468_;
}
v_reusejp_1468_:
{
return v___x_1469_;
}
}
}
}
else
{
lean_object* v___x_1471_; lean_object* v___x_1473_; 
v___x_1471_ = lean_unsigned_to_nat(1u);
if (v_isShared_1140_ == 0)
{
lean_ctor_set(v___x_1139_, 4, v___x_1311_);
lean_ctor_set(v___x_1139_, 3, v___x_1311_);
lean_ctor_set(v___x_1139_, 0, v___x_1471_);
v___x_1473_ = v___x_1139_;
goto v_reusejp_1472_;
}
else
{
lean_object* v_reuseFailAlloc_1474_; 
v_reuseFailAlloc_1474_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1474_, 0, v___x_1471_);
lean_ctor_set(v_reuseFailAlloc_1474_, 1, v_k_1134_);
lean_ctor_set(v_reuseFailAlloc_1474_, 2, v_v_1135_);
lean_ctor_set(v_reuseFailAlloc_1474_, 3, v___x_1311_);
lean_ctor_set(v_reuseFailAlloc_1474_, 4, v___x_1311_);
v___x_1473_ = v_reuseFailAlloc_1474_;
goto v_reusejp_1472_;
}
v_reusejp_1472_:
{
return v___x_1473_;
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
lean_object* v___x_1476_; lean_object* v___x_1477_; 
v___x_1476_ = lean_unsigned_to_nat(1u);
v___x_1477_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1477_, 0, v___x_1476_);
lean_ctor_set(v___x_1477_, 1, v_k_1130_);
lean_ctor_set(v___x_1477_, 2, v_v_1131_);
lean_ctor_set(v___x_1477_, 3, v_t_1132_);
lean_ctor_set(v___x_1477_, 4, v_t_1132_);
return v___x_1477_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__1_spec__3(lean_object* v_init_1478_, lean_object* v_x_1479_){
_start:
{
if (!lean_is_scalar(v_x_1479_))
{
lean_object* v_k_1480_; lean_object* v_v_1481_; lean_object* v_l_1482_; lean_object* v_r_1483_; lean_object* v___x_1484_; uint8_t v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; 
v_k_1480_ = lean_ctor_get(v_x_1479_, 1);
lean_inc(v_k_1480_);
v_v_1481_ = lean_ctor_get(v_x_1479_, 2);
lean_inc(v_v_1481_);
v_l_1482_ = lean_ctor_get(v_x_1479_, 3);
lean_inc(v_l_1482_);
v_r_1483_ = lean_ctor_get(v_x_1479_, 4);
lean_inc(v_r_1483_);
lean_dec_ref_known(v_x_1479_, 5);
v___x_1484_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__1_spec__3(v_init_1478_, v_l_1482_);
v___x_1485_ = 1;
v___x_1486_ = l_Lean_Name_toString(v_k_1480_, v___x_1485_);
v___x_1487_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1487_, 0, v_v_1481_);
v___x_1488_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg(v___x_1486_, v___x_1487_, v___x_1484_);
v_init_1478_ = v___x_1488_;
v_x_1479_ = v_r_1483_;
goto _start;
}
else
{
return v_init_1478_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0(lean_object* v_m_1490_){
_start:
{
lean_object* v___x_1491_; lean_object* v___x_1492_; lean_object* v___x_1493_; 
v___x_1491_ = lean_box(1);
v___x_1492_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__1_spec__3(v___x_1491_, v_m_1490_);
v___x_1493_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_1493_, 0, v___x_1492_);
return v___x_1493_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__1(lean_object* v_a_1494_, lean_object* v_a_1495_){
_start:
{
if (!lean_is_scalar(v_a_1494_))
{
lean_object* v_head_1497_; lean_object* v_tail_1498_; lean_object* v___x_1499_; 
v_head_1497_ = lean_ctor_get(v_a_1494_, 0);
lean_inc(v_head_1497_);
v_tail_1498_ = lean_ctor_get(v_a_1494_, 1);
lean_inc(v_tail_1498_);
lean_dec_ref_known(v_a_1494_, 2);
v___x_1499_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_1495_, v_head_1497_);
v_a_1494_ = v_tail_1498_;
v_a_1495_ = v___x_1499_;
goto _start;
}
else
{
lean_object* v___x_1496_; 
v___x_1496_ = lean_array_to_list(v_a_1495_);
return v___x_1496_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson(lean_object* v_x_1509_){
_start:
{
lean_object* v_idx_1510_; lean_object* v_name_1511_; lean_object* v_platform_1512_; lean_object* v_leanHash_1513_; uint64_t v_configHash_1514_; lean_object* v_options_1515_; lean_object* v___x_1516_; lean_object* v___x_1517_; lean_object* v___x_1518_; lean_object* v___x_1519_; lean_object* v___x_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; uint8_t v___x_1523_; lean_object* v___x_1524_; lean_object* v___x_1525_; lean_object* v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; lean_object* v___x_1530_; lean_object* v___x_1531_; lean_object* v___x_1532_; lean_object* v___x_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; lean_object* v___x_1538_; lean_object* v___x_1539_; lean_object* v___x_1540_; lean_object* v___x_1541_; lean_object* v___x_1542_; lean_object* v___x_1543_; lean_object* v___x_1544_; lean_object* v___x_1545_; lean_object* v___x_1546_; lean_object* v___x_1547_; lean_object* v___x_1548_; lean_object* v___x_1549_; lean_object* v___x_1550_; lean_object* v___x_1551_; lean_object* v___x_1552_; lean_object* v___x_1553_; 
v_idx_1510_ = lean_ctor_get(v_x_1509_, 0);
lean_inc(v_idx_1510_);
v_name_1511_ = lean_ctor_get(v_x_1509_, 1);
lean_inc(v_name_1511_);
v_platform_1512_ = lean_ctor_get(v_x_1509_, 2);
lean_inc_ref(v_platform_1512_);
v_leanHash_1513_ = lean_ctor_get(v_x_1509_, 3);
lean_inc_ref(v_leanHash_1513_);
v_configHash_1514_ = lean_ctor_get_uint64(v_x_1509_, sizeof(void*)*5);
v_options_1515_ = lean_ctor_get(v_x_1509_, 4);
lean_inc(v_options_1515_);
lean_dec_ref(v_x_1509_);
v___x_1516_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson___closed__0));
v___x_1517_ = l_Lean_JsonNumber_fromNat(v_idx_1510_);
v___x_1518_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1518_, 0, v___x_1517_);
v___x_1519_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1519_, 0, v___x_1516_);
lean_ctor_set(v___x_1519_, 1, v___x_1518_);
v___x_1520_ = lean_box(0);
v___x_1521_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1521_, 0, v___x_1519_);
lean_ctor_set(v___x_1521_, 1, v___x_1520_);
v___x_1522_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson___closed__1));
v___x_1523_ = 1;
v___x_1524_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1511_, v___x_1523_);
v___x_1525_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1525_, 0, v___x_1524_);
v___x_1526_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1526_, 0, v___x_1522_);
lean_ctor_set(v___x_1526_, 1, v___x_1525_);
v___x_1527_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1527_, 0, v___x_1526_);
lean_ctor_set(v___x_1527_, 1, v___x_1520_);
v___x_1528_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson___closed__2));
v___x_1529_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1529_, 0, v_platform_1512_);
v___x_1530_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1530_, 0, v___x_1528_);
lean_ctor_set(v___x_1530_, 1, v___x_1529_);
v___x_1531_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1531_, 0, v___x_1530_);
lean_ctor_set(v___x_1531_, 1, v___x_1520_);
v___x_1532_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson___closed__3));
v___x_1533_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1533_, 0, v_leanHash_1513_);
v___x_1534_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1534_, 0, v___x_1532_);
lean_ctor_set(v___x_1534_, 1, v___x_1533_);
v___x_1535_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1535_, 0, v___x_1534_);
lean_ctor_set(v___x_1535_, 1, v___x_1520_);
v___x_1536_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson___closed__4));
v___x_1537_ = l_Lake_lowerHexUInt64(v_configHash_1514_);
v___x_1538_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1538_, 0, v___x_1537_);
v___x_1539_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1539_, 0, v___x_1536_);
lean_ctor_set(v___x_1539_, 1, v___x_1538_);
v___x_1540_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1540_, 0, v___x_1539_);
lean_ctor_set(v___x_1540_, 1, v___x_1520_);
v___x_1541_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson___closed__5));
v___x_1542_ = l_Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0(v_options_1515_);
v___x_1543_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1543_, 0, v___x_1541_);
lean_ctor_set(v___x_1543_, 1, v___x_1542_);
v___x_1544_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1544_, 0, v___x_1543_);
lean_ctor_set(v___x_1544_, 1, v___x_1520_);
v___x_1545_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1545_, 0, v___x_1544_);
lean_ctor_set(v___x_1545_, 1, v___x_1520_);
v___x_1546_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1546_, 0, v___x_1540_);
lean_ctor_set(v___x_1546_, 1, v___x_1545_);
v___x_1547_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1547_, 0, v___x_1535_);
lean_ctor_set(v___x_1547_, 1, v___x_1546_);
v___x_1548_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1548_, 0, v___x_1531_);
lean_ctor_set(v___x_1548_, 1, v___x_1547_);
v___x_1549_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1549_, 0, v___x_1527_);
lean_ctor_set(v___x_1549_, 1, v___x_1548_);
v___x_1550_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1550_, 0, v___x_1521_);
lean_ctor_set(v___x_1550_, 1, v___x_1549_);
v___x_1551_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson___closed__6));
v___x_1552_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__1(v___x_1550_, v___x_1551_);
v___x_1553_ = l_Lean_Json_mkObj(v___x_1552_);
lean_dec(v___x_1552_);
return v___x_1553_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1554_, lean_object* v_msg_1555_){
_start:
{
lean_object* v___x_1556_; 
v___x_1556_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0_spec__1___redArg(v_msg_1555_);
return v___x_1556_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0(lean_object* v_00_u03b2_1557_, lean_object* v_k_1558_, lean_object* v_v_1559_, lean_object* v_t_1560_){
_start:
{
lean_object* v___x_1561_; 
v___x_1561_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__0___redArg(v_k_1558_, v_v_1559_, v_t_1560_);
return v___x_1561_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__1(lean_object* v_init_1562_, lean_object* v_t_1563_){
_start:
{
lean_object* v___x_1564_; 
v___x_1564_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameMap_toJson___at___00__private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson_spec__0_spec__1_spec__3(v_init_1562_, v_t_1563_);
return v___x_1564_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__0(lean_object* v_j_1567_, lean_object* v_k_1568_){
_start:
{
lean_object* v___x_1569_; lean_object* v___y_1570_; uint8_t v___y_1571_; 
v___x_1569_ = l_Lean_Json_getObjValD(v_j_1567_, v_k_1568_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_1569_);
v___y_1570_ = _res.v0;
v___y_1571_ = _res.v1;
}
lean_dec(v___x_1569_);
struct lean_results_1 _res = {v___y_1570_, v___y_1571_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__0___boxed(lean_object* v_j_1572_, lean_object* v_k_1573_){
_start:
{
lean_object* v_res_1574_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__0(v_j_1572_, v_k_1573_);
v_res_1574_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1574_, 0, _res.v0);
}
lean_dec_ref(v_k_1573_);
lean_dec(v_j_1572_);
return v_res_1574_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__1(lean_object* v_j_1575_, lean_object* v_k_1576_){
_start:
{
lean_object* v___x_1577_; 
v___x_1577_ = l_Lean_Json_getObjValD(v_j_1575_, v_k_1576_);
return l_Lean_Name_fromJson_x3f(v___x_1577_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__1___boxed(lean_object* v_j_1580_, lean_object* v_k_1581_){
_start:
{
lean_object* v_res_1582_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__1(v_j_1580_, v_k_1581_);
v_res_1582_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1582_, 0, _res.v0);
}
lean_dec_ref(v_k_1581_);
lean_dec(v_j_1580_);
return v_res_1582_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__2(lean_object* v_j_1583_, lean_object* v_k_1584_){
_start:
{
lean_object* v___x_1585_; lean_object* v___y_1586_; uint8_t v___y_1587_; 
v___x_1585_ = l_Lean_Json_getObjValD(v_j_1583_, v_k_1584_);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v___x_1585_);
v___y_1586_ = _res.v0;
v___y_1587_ = _res.v1;
}
lean_dec(v___x_1585_);
struct lean_results_1 _res = {v___y_1586_, v___y_1587_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__2___boxed(lean_object* v_j_1588_, lean_object* v_k_1589_){
_start:
{
lean_object* v_res_1590_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__2(v_j_1588_, v_k_1589_);
v_res_1590_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1590_, 0, _res.v0);
}
lean_dec_ref(v_k_1589_);
lean_dec(v_j_1588_);
return v_res_1590_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__3(lean_object* v_j_1591_, lean_object* v_k_1592_){
_start:
{
lean_object* v___x_1593_; lean_object* v___y_1594_; uint8_t v___y_1595_; 
v___x_1593_ = l_Lean_Json_getObjValD(v_j_1591_, v_k_1592_);
{
struct lean_results_1 _res = l_Lake_Hash_fromJson_x3f(v___x_1593_);
v___y_1594_ = _res.v0;
v___y_1595_ = _res.v1;
}
lean_dec(v___x_1593_);
struct lean_results_1 _res = {v___y_1594_, v___y_1595_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__3___boxed(lean_object* v_j_1596_, lean_object* v_k_1597_){
_start:
{
lean_object* v_res_1598_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__3(v_j_1596_, v_k_1597_);
v_res_1598_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1598_, 0, _res.v0);
}
lean_dec_ref(v_k_1597_);
lean_dec(v_j_1596_);
return v_res_1598_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__4_spec__4_spec__5(lean_object* v_init_1602_, lean_object* v_x_1603_){
_start:
{
if (!lean_is_scalar(v_x_1603_))
{
lean_object* v_k_1604_; lean_object* v_v_1605_; lean_object* v_l_1606_; lean_object* v_r_1607_; lean_object* v___y_1608_; uint8_t v___y_1609_; 
v_k_1604_ = lean_ctor_get(v_x_1603_, 1);
lean_inc(v_k_1604_);
v_v_1605_ = lean_ctor_get(v_x_1603_, 2);
lean_inc(v_v_1605_);
v_l_1606_ = lean_ctor_get(v_x_1603_, 3);
lean_inc(v_l_1606_);
v_r_1607_ = lean_ctor_get(v_x_1603_, 4);
lean_inc(v_r_1607_);
lean_dec_ref_known(v_x_1603_, 5);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__4_spec__4_spec__5(v_init_1602_, v_l_1606_);
v___y_1608_ = _res.v0;
v___y_1609_ = _res.v1;
}
if (v___y_1609_ == 0)
{
lean_dec(v_r_1607_);
lean_dec(v_v_1605_);
lean_dec(v_k_1604_);
struct lean_results_1 _res = {v___y_1608_, v___y_1609_};
return _res;
}
else
{
lean_object* v___x_1610_; uint8_t v___x_1611_; 
v___x_1610_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__4_spec__4_spec__5___closed__0));
v___x_1611_ = lean_string_dec_eq(v_k_1604_, v___x_1610_);
if (v___x_1611_ == 0)
{
lean_object* v_n_1612_; uint8_t v___x_1613_; 
lean_inc(v_k_1604_);
v_n_1612_ = l_String_toName(v_k_1604_);
v___x_1613_ = l_Lean_Name_isAnonymous(v_n_1612_);
if (v___x_1613_ == 0)
{
lean_object* v___y_1614_; uint8_t v___y_1615_; 
lean_dec(v_k_1604_);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v_v_1605_);
v___y_1614_ = _res.v0;
v___y_1615_ = _res.v1;
}
lean_dec(v_v_1605_);
if (v___y_1615_ == 0)
{
uint8_t v_tag_1616_; 
lean_dec(v_n_1612_);
lean_dec(v___y_1608_);
lean_dec(v_r_1607_);
v_tag_1616_ = 0;
struct lean_results_1 _res = {v___y_1614_, v_tag_1616_};
return _res;
}
else
{
lean_object* v___x_1617_; 
v___x_1617_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_n_1612_, v___y_1614_, v___y_1608_);
v_init_1602_ = v___x_1617_;
v_x_1603_ = v_r_1607_;
goto _start;
}
}
else
{
lean_object* v___x_1620_; lean_object* v___x_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; uint8_t v_tag_1624_; 
lean_dec(v_n_1612_);
lean_dec(v___y_1608_);
lean_dec(v_r_1607_);
lean_dec(v_v_1605_);
v___x_1620_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__4_spec__4_spec__5___closed__1));
v___x_1621_ = lean_string_append(v___x_1620_, v_k_1604_);
lean_dec(v_k_1604_);
v___x_1622_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__4_spec__4_spec__5___closed__2));
v___x_1623_ = lean_string_append(v___x_1621_, v___x_1622_);
v_tag_1624_ = 0;
struct lean_results_1 _res = {v___x_1623_, v_tag_1624_};
return _res;
}
}
else
{
lean_object* v___y_1625_; uint8_t v___y_1626_; 
lean_dec(v_k_1604_);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v_v_1605_);
v___y_1625_ = _res.v0;
v___y_1626_ = _res.v1;
}
lean_dec(v_v_1605_);
if (v___y_1626_ == 0)
{
uint8_t v_tag_1627_; 
lean_dec(v___y_1608_);
lean_dec(v_r_1607_);
v_tag_1627_ = 0;
struct lean_results_1 _res = {v___y_1625_, v_tag_1627_};
return _res;
}
else
{
lean_object* v___x_1628_; lean_object* v___x_1629_; 
v___x_1628_ = lean_box(0);
v___x_1629_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v___x_1628_, v___y_1625_, v___y_1608_);
v_init_1602_ = v___x_1629_;
v_x_1603_ = v_r_1607_;
goto _start;
}
}
}
}
else
{
uint8_t v_tag_1632_; 
v_tag_1632_ = 1;
struct lean_results_1 _res = {v_init_1602_, v_tag_1632_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__4_spec__4_spec__5___boxed(lean_object* v_init_1633_, lean_object* v_x_1634_){
_start:
{
lean_object* v_res_1635_; 
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__4_spec__4_spec__5(v_init_1633_, v_x_1634_);
v_res_1635_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1635_, 0, _res.v0);
}
return v_res_1635_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__4_spec__4(lean_object* v_x_1637_){
_start:
{
if (lean_obj_tag(v_x_1637_) == 5)
{
lean_object* v_kvPairs_1638_; lean_object* v___x_1639_; 
v_kvPairs_1638_ = lean_ctor_get(v_x_1637_, 0);
lean_inc(v_kvPairs_1638_);
lean_dec_ref_known(v_x_1637_, 1);
v___x_1639_ = lean_box(1);
return l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__4_spec__4_spec__5(v___x_1639_, v_kvPairs_1638_);
}
else
{
lean_object* v___x_1642_; lean_object* v___x_1643_; lean_object* v___x_1644_; lean_object* v___x_1645_; lean_object* v___x_1646_; lean_object* v___x_1647_; uint8_t v_tag_1648_; 
v___x_1642_ = ((lean_object*)(l_Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__4_spec__4___closed__0));
v___x_1643_ = lean_unsigned_to_nat(80u);
v___x_1644_ = l_Lean_Json_pretty(v_x_1637_, v___x_1643_);
v___x_1645_ = lean_string_append(v___x_1642_, v___x_1644_);
lean_dec_ref(v___x_1644_);
v___x_1646_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__4_spec__4_spec__5___closed__2));
v___x_1647_ = lean_string_append(v___x_1645_, v___x_1646_);
v_tag_1648_ = 0;
struct lean_results_1 _res = {v___x_1647_, v_tag_1648_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__4_spec__4___boxed(lean_object* v_x_1649_){
_start:
{
lean_object* v_res_1650_; 
{
struct lean_results_1 _res = l_Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__4_spec__4(v_x_1649_);
v_res_1650_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1650_, 0, _res.v0);
}
return v_res_1650_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__4(lean_object* v_j_1651_, lean_object* v_k_1652_){
_start:
{
lean_object* v___x_1653_; 
v___x_1653_ = l_Lean_Json_getObjValD(v_j_1651_, v_k_1652_);
return l_Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__4_spec__4(v___x_1653_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__4___boxed(lean_object* v_j_1656_, lean_object* v_k_1657_){
_start:
{
lean_object* v_res_1658_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__4(v_j_1656_, v_k_1657_);
v_res_1658_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1658_, 0, _res.v0);
}
lean_dec_ref(v_k_1657_);
lean_dec(v_j_1656_);
return v_res_1658_;
}
}
static lean_object* _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__12(void){
_start:
{
uint8_t v___x_1687_; lean_object* v___x_1688_; lean_object* v___x_1689_; 
v___x_1687_ = 1;
v___x_1688_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__11));
v___x_1689_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1688_, v___x_1687_);
return v___x_1689_;
}
}
static lean_object* _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__14(void){
_start:
{
lean_object* v___x_1691_; lean_object* v___x_1692_; lean_object* v___x_1693_; 
v___x_1691_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__13));
v___x_1692_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__12, &l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__12_once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__12);
v___x_1693_ = lean_string_append(v___x_1692_, v___x_1691_);
return v___x_1693_;
}
}
static lean_object* _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__16(void){
_start:
{
uint8_t v___x_1696_; lean_object* v___x_1697_; lean_object* v___x_1698_; 
v___x_1696_ = 1;
v___x_1697_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__15));
v___x_1698_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1697_, v___x_1696_);
return v___x_1698_;
}
}
static lean_object* _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__17(void){
_start:
{
lean_object* v___x_1699_; lean_object* v___x_1700_; lean_object* v___x_1701_; 
v___x_1699_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__16, &l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__16_once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__16);
v___x_1700_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__14, &l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__14_once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__14);
v___x_1701_ = lean_string_append(v___x_1700_, v___x_1699_);
return v___x_1701_;
}
}
static lean_object* _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__19(void){
_start:
{
lean_object* v___x_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; 
v___x_1703_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__18));
v___x_1704_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__17, &l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__17_once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__17);
v___x_1705_ = lean_string_append(v___x_1704_, v___x_1703_);
return v___x_1705_;
}
}
static lean_object* _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__21(void){
_start:
{
uint8_t v___x_1708_; lean_object* v___x_1709_; lean_object* v___x_1710_; 
v___x_1708_ = 1;
v___x_1709_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__20));
v___x_1710_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1709_, v___x_1708_);
return v___x_1710_;
}
}
static lean_object* _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__22(void){
_start:
{
lean_object* v___x_1711_; lean_object* v___x_1712_; lean_object* v___x_1713_; 
v___x_1711_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__21, &l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__21_once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__21);
v___x_1712_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__14, &l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__14_once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__14);
v___x_1713_ = lean_string_append(v___x_1712_, v___x_1711_);
return v___x_1713_;
}
}
static lean_object* _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__23(void){
_start:
{
lean_object* v___x_1714_; lean_object* v___x_1715_; lean_object* v___x_1716_; 
v___x_1714_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__18));
v___x_1715_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__22, &l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__22_once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__22);
v___x_1716_ = lean_string_append(v___x_1715_, v___x_1714_);
return v___x_1716_;
}
}
static lean_object* _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__25(void){
_start:
{
uint8_t v___x_1719_; lean_object* v___x_1720_; lean_object* v___x_1721_; 
v___x_1719_ = 1;
v___x_1720_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__24));
v___x_1721_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1720_, v___x_1719_);
return v___x_1721_;
}
}
static lean_object* _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__26(void){
_start:
{
lean_object* v___x_1722_; lean_object* v___x_1723_; lean_object* v___x_1724_; 
v___x_1722_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__25, &l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__25_once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__25);
v___x_1723_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__14, &l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__14_once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__14);
v___x_1724_ = lean_string_append(v___x_1723_, v___x_1722_);
return v___x_1724_;
}
}
static lean_object* _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__27(void){
_start:
{
lean_object* v___x_1725_; lean_object* v___x_1726_; lean_object* v___x_1727_; 
v___x_1725_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__18));
v___x_1726_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__26, &l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__26_once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__26);
v___x_1727_ = lean_string_append(v___x_1726_, v___x_1725_);
return v___x_1727_;
}
}
static lean_object* _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__29(void){
_start:
{
uint8_t v___x_1730_; lean_object* v___x_1731_; lean_object* v___x_1732_; 
v___x_1730_ = 1;
v___x_1731_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__28));
v___x_1732_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1731_, v___x_1730_);
return v___x_1732_;
}
}
static lean_object* _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__30(void){
_start:
{
lean_object* v___x_1733_; lean_object* v___x_1734_; lean_object* v___x_1735_; 
v___x_1733_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__29, &l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__29_once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__29);
v___x_1734_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__14, &l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__14_once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__14);
v___x_1735_ = lean_string_append(v___x_1734_, v___x_1733_);
return v___x_1735_;
}
}
static lean_object* _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__31(void){
_start:
{
lean_object* v___x_1736_; lean_object* v___x_1737_; lean_object* v___x_1738_; 
v___x_1736_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__18));
v___x_1737_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__30, &l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__30_once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__30);
v___x_1738_ = lean_string_append(v___x_1737_, v___x_1736_);
return v___x_1738_;
}
}
static lean_object* _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__33(void){
_start:
{
uint8_t v___x_1741_; lean_object* v___x_1742_; lean_object* v___x_1743_; 
v___x_1741_ = 1;
v___x_1742_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__32));
v___x_1743_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1742_, v___x_1741_);
return v___x_1743_;
}
}
static lean_object* _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__34(void){
_start:
{
lean_object* v___x_1744_; lean_object* v___x_1745_; lean_object* v___x_1746_; 
v___x_1744_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__33, &l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__33_once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__33);
v___x_1745_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__14, &l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__14_once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__14);
v___x_1746_ = lean_string_append(v___x_1745_, v___x_1744_);
return v___x_1746_;
}
}
static lean_object* _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__35(void){
_start:
{
lean_object* v___x_1747_; lean_object* v___x_1748_; lean_object* v___x_1749_; 
v___x_1747_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__18));
v___x_1748_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__34, &l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__34_once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__34);
v___x_1749_ = lean_string_append(v___x_1748_, v___x_1747_);
return v___x_1749_;
}
}
static lean_object* _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__37(void){
_start:
{
uint8_t v___x_1752_; lean_object* v___x_1753_; lean_object* v___x_1754_; 
v___x_1752_ = 1;
v___x_1753_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__36));
v___x_1754_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1753_, v___x_1752_);
return v___x_1754_;
}
}
static lean_object* _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__38(void){
_start:
{
lean_object* v___x_1755_; lean_object* v___x_1756_; lean_object* v___x_1757_; 
v___x_1755_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__37, &l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__37_once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__37);
v___x_1756_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__14, &l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__14_once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__14);
v___x_1757_ = lean_string_append(v___x_1756_, v___x_1755_);
return v___x_1757_;
}
}
static lean_object* _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__39(void){
_start:
{
lean_object* v___x_1758_; lean_object* v___x_1759_; lean_object* v___x_1760_; 
v___x_1758_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__18));
v___x_1759_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__38, &l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__38_once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__38);
v___x_1760_ = lean_string_append(v___x_1759_, v___x_1758_);
return v___x_1760_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson(lean_object* v_json_1761_){
_start:
{
lean_object* v___x_1762_; lean_object* v___y_1763_; uint8_t v___y_1764_; 
v___x_1762_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__0(v_json_1761_, v___x_1762_);
v___y_1763_ = _res.v0;
v___y_1764_ = _res.v1;
}
if (v___y_1764_ == 0)
{
lean_object* v___x_1765_; lean_object* v___x_1766_; uint8_t v_tag_1767_; 
v___x_1765_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__19, &l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__19_once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__19);
v___x_1766_ = lean_string_append(v___x_1765_, v___y_1763_);
lean_dec(v___y_1763_);
v_tag_1767_ = 0;
struct lean_results_1 _res = {v___x_1766_, v_tag_1767_};
return _res;
}
else
{
lean_object* v___x_1768_; lean_object* v___y_1769_; uint8_t v___y_1770_; 
v___x_1768_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson___closed__1));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__1(v_json_1761_, v___x_1768_);
v___y_1769_ = _res.v0;
v___y_1770_ = _res.v1;
}
if (v___y_1770_ == 0)
{
lean_object* v___x_1771_; lean_object* v___x_1772_; uint8_t v_tag_1773_; 
lean_dec(v___y_1763_);
v___x_1771_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__23, &l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__23_once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__23);
v___x_1772_ = lean_string_append(v___x_1771_, v___y_1769_);
lean_dec(v___y_1769_);
v_tag_1773_ = 0;
struct lean_results_1 _res = {v___x_1772_, v_tag_1773_};
return _res;
}
else
{
lean_object* v___x_1774_; lean_object* v___y_1775_; uint8_t v___y_1776_; 
v___x_1774_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson___closed__2));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__2(v_json_1761_, v___x_1774_);
v___y_1775_ = _res.v0;
v___y_1776_ = _res.v1;
}
if (v___y_1776_ == 0)
{
lean_object* v___x_1777_; lean_object* v___x_1778_; uint8_t v_tag_1779_; 
lean_dec(v___y_1769_);
lean_dec(v___y_1763_);
v___x_1777_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__27, &l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__27_once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__27);
v___x_1778_ = lean_string_append(v___x_1777_, v___y_1775_);
lean_dec(v___y_1775_);
v_tag_1779_ = 0;
struct lean_results_1 _res = {v___x_1778_, v_tag_1779_};
return _res;
}
else
{
lean_object* v___x_1780_; lean_object* v___y_1781_; uint8_t v___y_1782_; 
v___x_1780_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson___closed__3));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__2(v_json_1761_, v___x_1780_);
v___y_1781_ = _res.v0;
v___y_1782_ = _res.v1;
}
if (v___y_1782_ == 0)
{
lean_object* v___x_1783_; lean_object* v___x_1784_; uint8_t v_tag_1785_; 
lean_dec(v___y_1775_);
lean_dec(v___y_1769_);
lean_dec(v___y_1763_);
v___x_1783_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__31, &l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__31_once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__31);
v___x_1784_ = lean_string_append(v___x_1783_, v___y_1781_);
lean_dec(v___y_1781_);
v_tag_1785_ = 0;
struct lean_results_1 _res = {v___x_1784_, v_tag_1785_};
return _res;
}
else
{
lean_object* v___x_1786_; lean_object* v___y_1787_; uint8_t v___y_1788_; 
v___x_1786_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson___closed__4));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__3(v_json_1761_, v___x_1786_);
v___y_1787_ = _res.v0;
v___y_1788_ = _res.v1;
}
if (v___y_1788_ == 0)
{
lean_object* v___x_1789_; lean_object* v___x_1790_; uint8_t v_tag_1791_; 
lean_dec(v___y_1781_);
lean_dec(v___y_1775_);
lean_dec(v___y_1769_);
lean_dec(v___y_1763_);
v___x_1789_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__35, &l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__35_once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__35);
v___x_1790_ = lean_string_append(v___x_1789_, v___y_1787_);
lean_dec(v___y_1787_);
v_tag_1791_ = 0;
struct lean_results_1 _res = {v___x_1790_, v_tag_1791_};
return _res;
}
else
{
lean_object* v___x_1792_; lean_object* v___y_1793_; uint8_t v___y_1794_; 
v___x_1792_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson___closed__5));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__4(v_json_1761_, v___x_1792_);
v___y_1793_ = _res.v0;
v___y_1794_ = _res.v1;
}
if (v___y_1794_ == 0)
{
lean_object* v___x_1795_; lean_object* v___x_1796_; uint8_t v_tag_1797_; 
lean_dec(v___y_1787_);
lean_dec(v___y_1781_);
lean_dec(v___y_1775_);
lean_dec(v___y_1769_);
lean_dec(v___y_1763_);
v___x_1795_ = lean_obj_once(&l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__39, &l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__39_once, _init_l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___closed__39);
v___x_1796_ = lean_string_append(v___x_1795_, v___y_1793_);
lean_dec(v___y_1793_);
v_tag_1797_ = 0;
struct lean_results_1 _res = {v___x_1796_, v_tag_1797_};
return _res;
}
else
{
lean_object* v___x_1798_; uint64_t v___x_1799_; uint8_t v_tag_1800_; 
v___x_1798_ = lean_alloc_ctor(0, 5, 8);
lean_ctor_set(v___x_1798_, 0, v___y_1763_);
lean_ctor_set(v___x_1798_, 1, v___y_1769_);
lean_ctor_set(v___x_1798_, 2, v___y_1775_);
lean_ctor_set(v___x_1798_, 3, v___y_1781_);
lean_ctor_set(v___x_1798_, 4, v___y_1793_);
v___x_1799_ = lean_unbox_uint64(v___y_1787_);
lean_dec(v___y_1787_);
lean_ctor_set_uint64(v___x_1798_, sizeof(void*)*5, v___x_1799_);
v_tag_1800_ = 1;
struct lean_results_1 _res = {v___x_1798_, v_tag_1800_};
return _res;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson___boxed(lean_object* v_json_1801_){
_start:
{
lean_object* v_res_1802_; 
{
struct lean_results_1 _res = l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson(v_json_1801_);
v_res_1802_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1802_, 0, _res.v0);
}
lean_dec(v_json_1801_);
return v_res_1802_;
}
}
static lean_object* _init_l_Lake_importConfigFile___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1806_; lean_object* v___x_1807_; 
v___x_1806_ = ((lean_object*)(l_Lake_importConfigFile___lam__0___closed__0));
v___x_1807_ = lean_mk_io_user_error(v___x_1806_);
return v___x_1807_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_importConfigFile___lam__0(lean_object* v___x_1808_, lean_object* v___x_1809_, lean_object* v_h_1810_){
_start:
{
uint8_t v___x_1812_; lean_object* v___x_1813_; 
v___x_1812_ = 1;
v___x_1813_ = lean_io_prim_handle_mk(v___x_1808_, v___x_1812_);
if (lean_ptr_tag(v___x_1813_) == 0)
{
lean_object* v_a_1814_; uint8_t v___x_1815_; lean_object* v___x_1816_; 
v_a_1814_ = lean_ctor_get(v___x_1813_, 0);
lean_inc(v_a_1814_);
lean_dec_ref_known(v___x_1813_, 1);
v___x_1815_ = 1;
v___x_1816_ = lean_io_prim_handle_try_lock(v_a_1814_, v___x_1815_);
if (lean_ptr_tag(v___x_1816_) == 0)
{
lean_object* v_a_1817_; uint8_t v___x_1818_; 
v_a_1817_ = lean_ctor_get(v___x_1816_, 0);
lean_inc(v_a_1817_);
lean_dec_ref_known(v___x_1816_, 1);
v___x_1818_ = lean_unbox(v_a_1817_);
lean_dec(v_a_1817_);
if (v___x_1818_ == 0)
{
lean_object* v___x_1819_; 
lean_dec(v_a_1814_);
v___x_1819_ = lean_io_prim_handle_unlock(v_h_1810_);
if (lean_ptr_tag(v___x_1819_) == 0)
{
lean_object* v___x_1820_; uint8_t v_tag_1821_; 
lean_dec_ref_known(v___x_1819_, 1);
v___x_1820_ = lean_obj_once(&l_Lake_importConfigFile___lam__0___closed__1, &l_Lake_importConfigFile___lam__0___closed__1_once, _init_l_Lake_importConfigFile___lam__0___closed__1);
v_tag_1821_ = 1;
struct lean_results_1 _res = {v___x_1820_, v_tag_1821_};
return _res;
}
else
{
lean_object* v_a_1822_; uint8_t v_tag_1823_; 
v_a_1822_ = lean_ctor_get(v___x_1819_, 0);
lean_inc(v_a_1822_);
lean_dec_ref_known(v___x_1819_, 1);
v_tag_1823_ = 1;
struct lean_results_1 _res = {v_a_1822_, v_tag_1823_};
return _res;
}
}
else
{
lean_object* v___x_1824_; 
v___x_1824_ = lean_io_prim_handle_unlock(v_h_1810_);
if (lean_ptr_tag(v___x_1824_) == 0)
{
uint8_t v___x_1825_; lean_object* v___x_1826_; 
lean_dec_ref_known(v___x_1824_, 1);
v___x_1825_ = 3;
v___x_1826_ = lean_io_prim_handle_mk(v___x_1809_, v___x_1825_);
if (lean_ptr_tag(v___x_1826_) == 0)
{
lean_object* v_a_1827_; lean_object* v___x_1828_; 
v_a_1827_ = lean_ctor_get(v___x_1826_, 0);
lean_inc(v_a_1827_);
lean_dec_ref_known(v___x_1826_, 1);
v___x_1828_ = lean_io_prim_handle_lock(v_a_1827_, v___x_1815_);
if (lean_ptr_tag(v___x_1828_) == 0)
{
lean_object* v___x_1829_; 
lean_dec_ref_known(v___x_1828_, 1);
v___x_1829_ = lean_io_prim_handle_unlock(v_a_1814_);
lean_dec(v_a_1814_);
if (lean_ptr_tag(v___x_1829_) == 0)
{
uint8_t v_tag_1830_; 
lean_dec_ref_known(v___x_1829_, 1);
v_tag_1830_ = 0;
struct lean_results_1 _res = {v_a_1827_, v_tag_1830_};
return _res;
}
else
{
lean_object* v_a_1831_; uint8_t v_tag_1832_; 
lean_dec(v_a_1827_);
v_a_1831_ = lean_ctor_get(v___x_1829_, 0);
lean_inc(v_a_1831_);
lean_dec_ref_known(v___x_1829_, 1);
v_tag_1832_ = 1;
struct lean_results_1 _res = {v_a_1831_, v_tag_1832_};
return _res;
}
}
else
{
lean_object* v_a_1833_; uint8_t v_tag_1834_; 
lean_dec(v_a_1827_);
lean_dec(v_a_1814_);
v_a_1833_ = lean_ctor_get(v___x_1828_, 0);
lean_inc(v_a_1833_);
lean_dec_ref_known(v___x_1828_, 1);
v_tag_1834_ = 1;
struct lean_results_1 _res = {v_a_1833_, v_tag_1834_};
return _res;
}
}
else
{
lean_dec(v_a_1814_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1826_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1826_);
lean_dec_ref(v___x_1826_);
return _res;
}
}
else
{
lean_object* v_a_1835_; uint8_t v_tag_1836_; 
lean_dec(v_a_1814_);
v_a_1835_ = lean_ctor_get(v___x_1824_, 0);
lean_inc(v_a_1835_);
lean_dec_ref_known(v___x_1824_, 1);
v_tag_1836_ = 1;
struct lean_results_1 _res = {v_a_1835_, v_tag_1836_};
return _res;
}
}
}
else
{
lean_object* v_a_1837_; uint8_t v_tag_1838_; 
lean_dec(v_a_1814_);
v_a_1837_ = lean_ctor_get(v___x_1816_, 0);
lean_inc(v_a_1837_);
lean_dec_ref_known(v___x_1816_, 1);
v_tag_1838_ = 1;
struct lean_results_1 _res = {v_a_1837_, v_tag_1838_};
return _res;
}
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1813_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1813_);
lean_dec_ref(v___x_1813_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_importConfigFile___lam__0___boxed(lean_object* v___x_1839_, lean_object* v___x_1840_, lean_object* v_h_1841_, lean_object* v___y_1842_){
_start:
{
lean_object* v_res_1843_; 
{
struct lean_results_1 _res = l_Lake_importConfigFile___lam__0(v___x_1839_, v___x_1840_, v_h_1841_);
v_res_1843_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1843_, 0, _res.v0);
}
lean_dec(v_h_1841_);
lean_dec_ref(v___x_1840_);
lean_dec_ref(v___x_1839_);
return v_res_1843_;
}
}
LEAN_EXPORT lean_object* l_Lake_importConfigFile(lean_object* v_cfg_1852_, lean_object* v_a_1853_){
_start:
{
lean_object* v___y_1856_; lean_object* v_a_1857_; lean_object* v_lakeEnv_1859_; lean_object* v_wsDir_1860_; lean_object* v_pkgIdx_1861_; lean_object* v_pkgName_1862_; lean_object* v_pkgDir_1863_; lean_object* v_configFile_1864_; lean_object* v_lakeOpts_1865_; lean_object* v_leanOpts_1866_; uint8_t v_reconfigure_1867_; lean_object* v___x_1868_; 
v_lakeEnv_1859_ = lean_ctor_get(v_cfg_1852_, 0);
lean_inc_ref(v_lakeEnv_1859_);
v_wsDir_1860_ = lean_ctor_get(v_cfg_1852_, 2);
lean_inc_ref(v_wsDir_1860_);
v_pkgIdx_1861_ = lean_ctor_get(v_cfg_1852_, 3);
lean_inc(v_pkgIdx_1861_);
v_pkgName_1862_ = lean_ctor_get(v_cfg_1852_, 4);
lean_inc(v_pkgName_1862_);
v_pkgDir_1863_ = lean_ctor_get(v_cfg_1852_, 6);
lean_inc_ref(v_pkgDir_1863_);
v_configFile_1864_ = lean_ctor_get(v_cfg_1852_, 8);
lean_inc_ref_n(v_configFile_1864_, 2);
v_lakeOpts_1865_ = lean_ctor_get(v_cfg_1852_, 12);
lean_inc(v_lakeOpts_1865_);
v_leanOpts_1866_ = lean_ctor_get(v_cfg_1852_, 13);
lean_inc_ref(v_leanOpts_1866_);
v_reconfigure_1867_ = lean_ctor_get_uint8(v_cfg_1852_, sizeof(void*)*16);
lean_dec_ref(v_cfg_1852_);
v___x_1868_ = l_System_FilePath_fileName(v_configFile_1864_);
if (!lean_is_scalar(v___x_1868_))
{
lean_object* v_val_1873_; lean_object* v___x_1874_; lean_object* v___x_1875_; lean_object* v___x_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; lean_object* v_configDir_1879_; lean_object* v___y_1880_; uint8_t v___y_1881_; 
v_val_1873_ = lean_ctor_get(v___x_1868_, 0);
lean_inc(v_val_1873_);
lean_dec_ref_known(v___x_1868_, 1);
v___x_1874_ = l_Lake_defaultLakeDir;
v___x_1875_ = l_Lake_joinRelative(v_wsDir_1860_, v___x_1874_);
v___x_1876_ = ((lean_object*)(l_Lake_importConfigFile___closed__2));
v___x_1877_ = l_Lake_joinRelative(v___x_1875_, v___x_1876_);
v___x_1878_ = l_Nat_reprFast(v_pkgIdx_1861_);
v_configDir_1879_ = l_Lake_joinRelative(v___x_1877_, v___x_1878_);
lean_inc_ref(v_configDir_1879_);
{
struct lean_results_1 _res = l_IO_FS_createDirAll(v_configDir_1879_);
v___y_1880_ = _res.v0;
v___y_1881_ = _res.v1;
}
if (v___y_1881_ == 0)
{
lean_object* v___x_1882_; lean_object* v___x_1883_; lean_object* v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; lean_object* v___x_1887_; lean_object* v___x_1888_; lean_object* v___x_1889_; lean_object* v___x_1890_; lean_object* v___y_1891_; uint8_t v___y_1892_; 
lean_dec(v___y_1880_);
v___x_1882_ = ((lean_object*)(l_Lake_importConfigFile___closed__3));
lean_inc_n(v_val_1873_, 2);
v___x_1883_ = l_System_FilePath_withExtension(v_val_1873_, v___x_1882_);
lean_inc_ref_n(v_configDir_1879_, 2);
v___x_1884_ = l_Lake_joinRelative(v_configDir_1879_, v___x_1883_);
v___x_1885_ = ((lean_object*)(l_Lake_importConfigFile___closed__4));
v___x_1886_ = l_System_FilePath_withExtension(v_val_1873_, v___x_1885_);
v___x_1887_ = l_Lake_joinRelative(v_configDir_1879_, v___x_1886_);
v___x_1888_ = ((lean_object*)(l_Lake_importConfigFile___closed__5));
v___x_1889_ = l_System_FilePath_withExtension(v_val_1873_, v___x_1888_);
v___x_1890_ = l_Lake_joinRelative(v_configDir_1879_, v___x_1889_);
{
struct lean_results_1 _res = l_Lake_computeTextFileHash(v_configFile_1864_);
v___y_1891_ = _res.v0;
v___y_1892_ = _res.v1;
}
if (v___y_1892_ == 0)
{
lean_object* v_h_1894_; lean_object* v_lakeOpts_1895_; lean_object* v___y_1896_; lean_object* v___y_2049_; lean_object* v___y_2050_; lean_object* v___y_2060_; lean_object* v___y_2061_; lean_object* v___y_2062_; lean_object* v_h_2073_; lean_object* v___y_2074_; uint8_t v___x_2157_; 
v___x_2157_ = l_System_FilePath_pathExists(v___x_1887_);
if (v___x_2157_ == 0)
{
uint8_t v___x_2158_; lean_object* v___x_2159_; lean_object* v___y_2160_; uint8_t v___y_2161_; 
v___x_2158_ = 1;
lean_inc_ref(v_pkgDir_1863_);
v___x_2159_ = l_Lake_joinRelative(v_pkgDir_1863_, v___x_1874_);
{
struct lean_results_1 _res = l_IO_FS_createDirAll(v___x_2159_);
v___y_2160_ = _res.v0;
v___y_2161_ = _res.v1;
}
if (v___y_2161_ == 0)
{
uint8_t v___x_2162_; lean_object* v___x_2163_; 
lean_dec(v___y_2160_);
v___x_2162_ = 2;
v___x_2163_ = lean_io_prim_handle_mk(v___x_1887_, v___x_2162_);
if (lean_ptr_tag(v___x_2163_) == 0)
{
lean_object* v_a_2164_; lean_object* v___x_2165_; 
lean_dec_ref(v___x_1890_);
v_a_2164_ = lean_ctor_get(v___x_2163_, 0);
lean_inc(v_a_2164_);
lean_dec_ref_known(v___x_2163_, 1);
v___x_2165_ = lean_io_prim_handle_lock(v_a_2164_, v___x_2158_);
if (lean_ptr_tag(v___x_2165_) == 0)
{
lean_dec_ref_known(v___x_2165_, 1);
v_h_1894_ = v_a_2164_;
v_lakeOpts_1895_ = v_lakeOpts_1865_;
v___y_1896_ = v_a_1853_;
goto v___jp_1893_;
}
else
{
lean_object* v_a_2166_; lean_object* v___x_2167_; uint8_t v___x_2168_; lean_object* v___x_2169_; lean_object* v___x_2170_; lean_object* v___x_2171_; lean_object* v___x_2172_; 
lean_dec(v_a_2164_);
lean_dec(v___y_1891_);
lean_dec_ref(v___x_1887_);
lean_dec_ref(v___x_1884_);
lean_dec_ref(v_leanOpts_1866_);
lean_dec(v_lakeOpts_1865_);
lean_dec_ref(v_configFile_1864_);
lean_dec_ref(v_pkgDir_1863_);
lean_dec(v_pkgName_1862_);
lean_dec(v_pkgIdx_1861_);
lean_dec_ref(v_lakeEnv_1859_);
v_a_2166_ = lean_ctor_get(v___x_2165_, 0);
lean_inc(v_a_2166_);
lean_dec_ref_known(v___x_2165_, 1);
v___x_2167_ = lean_io_error_to_string(v_a_2166_);
v___x_2168_ = 3;
v___x_2169_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2169_, 0, v___x_2167_);
lean_ctor_set_uint8(v___x_2169_, sizeof(void*)*1, v___x_2168_);
v___x_2170_ = lean_array_get_size(v_a_1853_);
v___x_2171_ = lean_array_push(v_a_1853_, v___x_2169_);
v___x_2172_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2172_, 0, v___x_2170_);
lean_ctor_set(v___x_2172_, 1, v___x_2171_);
return v___x_2172_;
}
}
else
{
lean_object* v_a_2173_; 
v_a_2173_ = lean_ctor_get(v___x_2163_, 0);
lean_inc(v_a_2173_);
lean_dec_ref_known(v___x_2163_, 1);
if (lean_obj_tag(v_a_2173_) == 0)
{
uint8_t v___x_2174_; lean_object* v___x_2175_; 
lean_dec_ref_known(v_a_2173_, 2);
v___x_2174_ = 0;
v___x_2175_ = lean_io_prim_handle_mk(v___x_1887_, v___x_2174_);
if (lean_ptr_tag(v___x_2175_) == 0)
{
lean_object* v_a_2176_; 
v_a_2176_ = lean_ctor_get(v___x_2175_, 0);
lean_inc(v_a_2176_);
lean_dec_ref_known(v___x_2175_, 1);
v_h_2073_ = v_a_2176_;
v___y_2074_ = v_a_1853_;
goto v___jp_2072_;
}
else
{
lean_object* v_a_2177_; lean_object* v___x_2178_; uint8_t v___x_2179_; lean_object* v___x_2180_; lean_object* v___x_2181_; lean_object* v___x_2182_; lean_object* v___x_2183_; 
lean_dec(v___y_1891_);
lean_dec_ref(v___x_1890_);
lean_dec_ref(v___x_1887_);
lean_dec_ref(v___x_1884_);
lean_dec_ref(v_leanOpts_1866_);
lean_dec(v_lakeOpts_1865_);
lean_dec_ref(v_configFile_1864_);
lean_dec_ref(v_pkgDir_1863_);
lean_dec(v_pkgName_1862_);
lean_dec(v_pkgIdx_1861_);
lean_dec_ref(v_lakeEnv_1859_);
v_a_2177_ = lean_ctor_get(v___x_2175_, 0);
lean_inc(v_a_2177_);
lean_dec_ref_known(v___x_2175_, 1);
v___x_2178_ = lean_io_error_to_string(v_a_2177_);
v___x_2179_ = 3;
v___x_2180_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2180_, 0, v___x_2178_);
lean_ctor_set_uint8(v___x_2180_, sizeof(void*)*1, v___x_2179_);
v___x_2181_ = lean_array_get_size(v_a_1853_);
v___x_2182_ = lean_array_push(v_a_1853_, v___x_2180_);
v___x_2183_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2183_, 0, v___x_2181_);
lean_ctor_set(v___x_2183_, 1, v___x_2182_);
return v___x_2183_;
}
}
else
{
lean_object* v___x_2184_; uint8_t v___x_2185_; lean_object* v___x_2186_; lean_object* v___x_2187_; lean_object* v___x_2188_; lean_object* v___x_2189_; 
lean_dec(v___y_1891_);
lean_dec_ref(v___x_1890_);
lean_dec_ref(v___x_1887_);
lean_dec_ref(v___x_1884_);
lean_dec_ref(v_leanOpts_1866_);
lean_dec(v_lakeOpts_1865_);
lean_dec_ref(v_configFile_1864_);
lean_dec_ref(v_pkgDir_1863_);
lean_dec(v_pkgName_1862_);
lean_dec(v_pkgIdx_1861_);
lean_dec_ref(v_lakeEnv_1859_);
v___x_2184_ = lean_io_error_to_string(v_a_2173_);
v___x_2185_ = 3;
v___x_2186_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2186_, 0, v___x_2184_);
lean_ctor_set_uint8(v___x_2186_, sizeof(void*)*1, v___x_2185_);
v___x_2187_ = lean_array_get_size(v_a_1853_);
v___x_2188_ = lean_array_push(v_a_1853_, v___x_2186_);
v___x_2189_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2189_, 0, v___x_2187_);
lean_ctor_set(v___x_2189_, 1, v___x_2188_);
return v___x_2189_;
}
}
}
else
{
lean_object* v___x_2190_; uint8_t v___x_2191_; lean_object* v___x_2192_; lean_object* v___x_2193_; lean_object* v___x_2194_; lean_object* v___x_2195_; 
lean_dec(v___y_1891_);
lean_dec_ref(v___x_1890_);
lean_dec_ref(v___x_1887_);
lean_dec_ref(v___x_1884_);
lean_dec_ref(v_leanOpts_1866_);
lean_dec(v_lakeOpts_1865_);
lean_dec_ref(v_configFile_1864_);
lean_dec_ref(v_pkgDir_1863_);
lean_dec(v_pkgName_1862_);
lean_dec(v_pkgIdx_1861_);
lean_dec_ref(v_lakeEnv_1859_);
v___x_2190_ = lean_io_error_to_string(v___y_2160_);
v___x_2191_ = 3;
v___x_2192_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2192_, 0, v___x_2190_);
lean_ctor_set_uint8(v___x_2192_, sizeof(void*)*1, v___x_2191_);
v___x_2193_ = lean_array_get_size(v_a_1853_);
v___x_2194_ = lean_array_push(v_a_1853_, v___x_2192_);
v___x_2195_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2195_, 0, v___x_2193_);
lean_ctor_set(v___x_2195_, 1, v___x_2194_);
return v___x_2195_;
}
}
else
{
uint8_t v___x_2196_; lean_object* v___x_2197_; 
v___x_2196_ = 0;
v___x_2197_ = lean_io_prim_handle_mk(v___x_1887_, v___x_2196_);
if (lean_ptr_tag(v___x_2197_) == 0)
{
lean_object* v_a_2198_; 
v_a_2198_ = lean_ctor_get(v___x_2197_, 0);
lean_inc(v_a_2198_);
lean_dec_ref_known(v___x_2197_, 1);
v_h_2073_ = v_a_2198_;
v___y_2074_ = v_a_1853_;
goto v___jp_2072_;
}
else
{
lean_object* v_a_2199_; lean_object* v___x_2200_; uint8_t v___x_2201_; lean_object* v___x_2202_; lean_object* v___x_2203_; lean_object* v___x_2204_; lean_object* v___x_2205_; 
lean_dec(v___y_1891_);
lean_dec_ref(v___x_1890_);
lean_dec_ref(v___x_1887_);
lean_dec_ref(v___x_1884_);
lean_dec_ref(v_leanOpts_1866_);
lean_dec(v_lakeOpts_1865_);
lean_dec_ref(v_configFile_1864_);
lean_dec_ref(v_pkgDir_1863_);
lean_dec(v_pkgName_1862_);
lean_dec(v_pkgIdx_1861_);
lean_dec_ref(v_lakeEnv_1859_);
v_a_2199_ = lean_ctor_get(v___x_2197_, 0);
lean_inc(v_a_2199_);
lean_dec_ref_known(v___x_2197_, 1);
v___x_2200_ = lean_io_error_to_string(v_a_2199_);
v___x_2201_ = 3;
v___x_2202_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2202_, 0, v___x_2200_);
lean_ctor_set_uint8(v___x_2202_, sizeof(void*)*1, v___x_2201_);
v___x_2203_ = lean_array_get_size(v_a_1853_);
v___x_2204_ = lean_array_push(v_a_1853_, v___x_2202_);
v___x_2205_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2205_, 0, v___x_2203_);
lean_ctor_set(v___x_2205_, 1, v___x_2204_);
return v___x_2205_;
}
}
v___jp_1893_:
{
lean_object* v___x_1897_; 
v___x_1897_ = lean_io_remove_file(v___x_1884_);
if (lean_ptr_tag(v___x_1897_) == 0)
{
lean_object* v___x_1898_; lean_object* v___x_1899_; lean_object* v___x_1900_; uint64_t v___x_1901_; lean_object* v___x_1902_; lean_object* v___x_1903_; lean_object* v___x_1904_; lean_object* v___y_1905_; uint8_t v___y_1906_; 
lean_dec_ref_known(v___x_1897_, 1);
lean_dec_ref(v___x_1887_);
v___x_1898_ = l_System_Platform_target;
v___x_1899_ = l_Lake_Env_leanGithash(v_lakeEnv_1859_);
lean_dec_ref(v_lakeEnv_1859_);
lean_inc(v_lakeOpts_1895_);
lean_inc(v_pkgName_1862_);
lean_inc(v_pkgIdx_1861_);
v___x_1900_ = lean_alloc_ctor(0, 5, 8);
lean_ctor_set(v___x_1900_, 0, v_pkgIdx_1861_);
lean_ctor_set(v___x_1900_, 1, v_pkgName_1862_);
lean_ctor_set(v___x_1900_, 2, v___x_1898_);
lean_ctor_set(v___x_1900_, 3, v___x_1899_);
lean_ctor_set(v___x_1900_, 4, v_lakeOpts_1895_);
v___x_1901_ = lean_unbox_uint64(v___y_1891_);
lean_dec(v___y_1891_);
lean_ctor_set_uint64(v___x_1900_, sizeof(void*)*5, v___x_1901_);
v___x_1902_ = l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson(v___x_1900_);
v___x_1903_ = lean_unsigned_to_nat(80u);
v___x_1904_ = l_Lean_Json_pretty(v___x_1902_, v___x_1903_);
{
struct lean_results_1 _res = l_IO_FS_Handle_putStrLn(v_h_1894_, v___x_1904_);
v___y_1905_ = _res.v0;
v___y_1906_ = _res.v1;
}
if (v___y_1906_ == 0)
{
lean_object* v___x_1907_; 
lean_dec(v___y_1905_);
v___x_1907_ = lean_io_prim_handle_flush(v_h_1894_);
if (lean_ptr_tag(v___x_1907_) == 0)
{
lean_object* v___x_1908_; 
lean_dec_ref_known(v___x_1907_, 1);
v___x_1908_ = lean_io_prim_handle_truncate(v_h_1894_);
if (lean_ptr_tag(v___x_1908_) == 0)
{
lean_object* v___x_1909_; 
lean_dec_ref_known(v___x_1908_, 1);
v___x_1909_ = l___private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile(v_pkgIdx_1861_, v_pkgName_1862_, v_pkgDir_1863_, v_lakeOpts_1895_, v_leanOpts_1866_, v_configFile_1864_, v___y_1896_);
if (lean_ptr_tag(v___x_1909_) == 0)
{
lean_object* v_a_1910_; lean_object* v_a_1911_; uint8_t v___x_1912_; lean_object* v___y_1913_; uint8_t v___y_1914_; 
v_a_1910_ = lean_ctor_get(v___x_1909_, 0);
v_a_1911_ = lean_ctor_get(v___x_1909_, 1);
v___x_1912_ = 1;
lean_inc(v_a_1910_);
{
struct lean_results_1 _res = l_Lean_writeModule(v_a_1910_, v___x_1884_, v___x_1912_);
v___y_1913_ = _res.v0;
v___y_1914_ = _res.v1;
}
if (v___y_1914_ == 0)
{
lean_object* v___x_1915_; 
lean_dec(v___y_1913_);
v___x_1915_ = lean_io_prim_handle_unlock(v_h_1894_);
lean_dec(v_h_1894_);
if (lean_ptr_tag(v___x_1915_) == 0)
{
lean_dec_ref_known(v___x_1915_, 1);
return v___x_1909_;
}
else
{
lean_object* v___x_1917_; uint8_t v_isShared_1918_; uint8_t v_isSharedCheck_1928_; 
lean_inc(v_a_1911_);
v_isSharedCheck_1928_ = !lean_is_exclusive(v___x_1909_);
if (v_isSharedCheck_1928_ == 0)
{
lean_object* v_unused_1929_; lean_object* v_unused_1930_; 
v_unused_1929_ = lean_ctor_get(v___x_1909_, 1);
lean_dec(v_unused_1929_);
v_unused_1930_ = lean_ctor_get(v___x_1909_, 0);
lean_dec(v_unused_1930_);
v___x_1917_ = v___x_1909_;
v_isShared_1918_ = v_isSharedCheck_1928_;
goto v_resetjp_1916_;
}
else
{
lean_dec(v___x_1909_);
v___x_1917_ = lean_box(0);
v_isShared_1918_ = v_isSharedCheck_1928_;
goto v_resetjp_1916_;
}
v_resetjp_1916_:
{
lean_object* v_a_1919_; lean_object* v___x_1920_; uint8_t v___x_1921_; lean_object* v___x_1922_; lean_object* v___x_1923_; lean_object* v___x_1924_; lean_object* v___x_1926_; 
v_a_1919_ = lean_ctor_get(v___x_1915_, 0);
lean_inc(v_a_1919_);
lean_dec_ref_known(v___x_1915_, 1);
v___x_1920_ = lean_io_error_to_string(v_a_1919_);
v___x_1921_ = 3;
v___x_1922_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1922_, 0, v___x_1920_);
lean_ctor_set_uint8(v___x_1922_, sizeof(void*)*1, v___x_1921_);
v___x_1923_ = lean_array_get_size(v_a_1911_);
v___x_1924_ = lean_array_push(v_a_1911_, v___x_1922_);
if (v_isShared_1918_ == 0)
{
lean_ctor_set_tag(v___x_1917_, 1);
lean_ctor_set(v___x_1917_, 1, v___x_1924_);
lean_ctor_set(v___x_1917_, 0, v___x_1923_);
v___x_1926_ = v___x_1917_;
goto v_reusejp_1925_;
}
else
{
lean_object* v_reuseFailAlloc_1927_; 
v_reuseFailAlloc_1927_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1927_, 0, v___x_1923_);
lean_ctor_set(v_reuseFailAlloc_1927_, 1, v___x_1924_);
v___x_1926_ = v_reuseFailAlloc_1927_;
goto v_reusejp_1925_;
}
v_reusejp_1925_:
{
return v___x_1926_;
}
}
}
}
else
{
lean_object* v___x_1932_; uint8_t v_isShared_1933_; uint8_t v_isSharedCheck_1942_; 
lean_inc(v_a_1911_);
lean_dec(v_h_1894_);
v_isSharedCheck_1942_ = !lean_is_exclusive(v___x_1909_);
if (v_isSharedCheck_1942_ == 0)
{
lean_object* v_unused_1943_; lean_object* v_unused_1944_; 
v_unused_1943_ = lean_ctor_get(v___x_1909_, 1);
lean_dec(v_unused_1943_);
v_unused_1944_ = lean_ctor_get(v___x_1909_, 0);
lean_dec(v_unused_1944_);
v___x_1932_ = v___x_1909_;
v_isShared_1933_ = v_isSharedCheck_1942_;
goto v_resetjp_1931_;
}
else
{
lean_dec(v___x_1909_);
v___x_1932_ = lean_box(0);
v_isShared_1933_ = v_isSharedCheck_1942_;
goto v_resetjp_1931_;
}
v_resetjp_1931_:
{
lean_object* v___x_1934_; uint8_t v___x_1935_; lean_object* v___x_1936_; lean_object* v___x_1937_; lean_object* v___x_1938_; lean_object* v___x_1940_; 
v___x_1934_ = lean_io_error_to_string(v___y_1913_);
v___x_1935_ = 3;
v___x_1936_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1936_, 0, v___x_1934_);
lean_ctor_set_uint8(v___x_1936_, sizeof(void*)*1, v___x_1935_);
v___x_1937_ = lean_array_get_size(v_a_1911_);
v___x_1938_ = lean_array_push(v_a_1911_, v___x_1936_);
if (v_isShared_1933_ == 0)
{
lean_ctor_set_tag(v___x_1932_, 1);
lean_ctor_set(v___x_1932_, 1, v___x_1938_);
lean_ctor_set(v___x_1932_, 0, v___x_1937_);
v___x_1940_ = v___x_1932_;
goto v_reusejp_1939_;
}
else
{
lean_object* v_reuseFailAlloc_1941_; 
v_reuseFailAlloc_1941_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1941_, 0, v___x_1937_);
lean_ctor_set(v_reuseFailAlloc_1941_, 1, v___x_1938_);
v___x_1940_ = v_reuseFailAlloc_1941_;
goto v_reusejp_1939_;
}
v_reusejp_1939_:
{
return v___x_1940_;
}
}
}
}
else
{
lean_dec(v_h_1894_);
lean_dec_ref(v___x_1884_);
return v___x_1909_;
}
}
else
{
lean_object* v_a_1945_; lean_object* v___x_1946_; uint8_t v___x_1947_; lean_object* v___x_1948_; lean_object* v___x_1949_; lean_object* v___x_1950_; lean_object* v___x_1951_; 
lean_dec(v_lakeOpts_1895_);
lean_dec(v_h_1894_);
lean_dec_ref(v___x_1884_);
lean_dec_ref(v_leanOpts_1866_);
lean_dec_ref(v_configFile_1864_);
lean_dec_ref(v_pkgDir_1863_);
lean_dec(v_pkgName_1862_);
lean_dec(v_pkgIdx_1861_);
v_a_1945_ = lean_ctor_get(v___x_1908_, 0);
lean_inc(v_a_1945_);
lean_dec_ref_known(v___x_1908_, 1);
v___x_1946_ = lean_io_error_to_string(v_a_1945_);
v___x_1947_ = 3;
v___x_1948_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1948_, 0, v___x_1946_);
lean_ctor_set_uint8(v___x_1948_, sizeof(void*)*1, v___x_1947_);
v___x_1949_ = lean_array_get_size(v___y_1896_);
v___x_1950_ = lean_array_push(v___y_1896_, v___x_1948_);
v___x_1951_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1951_, 0, v___x_1949_);
lean_ctor_set(v___x_1951_, 1, v___x_1950_);
return v___x_1951_;
}
}
else
{
lean_object* v_a_1952_; lean_object* v___x_1953_; uint8_t v___x_1954_; lean_object* v___x_1955_; lean_object* v___x_1956_; lean_object* v___x_1957_; lean_object* v___x_1958_; 
lean_dec(v_lakeOpts_1895_);
lean_dec(v_h_1894_);
lean_dec_ref(v___x_1884_);
lean_dec_ref(v_leanOpts_1866_);
lean_dec_ref(v_configFile_1864_);
lean_dec_ref(v_pkgDir_1863_);
lean_dec(v_pkgName_1862_);
lean_dec(v_pkgIdx_1861_);
v_a_1952_ = lean_ctor_get(v___x_1907_, 0);
lean_inc(v_a_1952_);
lean_dec_ref_known(v___x_1907_, 1);
v___x_1953_ = lean_io_error_to_string(v_a_1952_);
v___x_1954_ = 3;
v___x_1955_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1955_, 0, v___x_1953_);
lean_ctor_set_uint8(v___x_1955_, sizeof(void*)*1, v___x_1954_);
v___x_1956_ = lean_array_get_size(v___y_1896_);
v___x_1957_ = lean_array_push(v___y_1896_, v___x_1955_);
v___x_1958_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1958_, 0, v___x_1956_);
lean_ctor_set(v___x_1958_, 1, v___x_1957_);
return v___x_1958_;
}
}
else
{
lean_object* v___x_1959_; uint8_t v___x_1960_; lean_object* v___x_1961_; lean_object* v___x_1962_; lean_object* v___x_1963_; lean_object* v___x_1964_; 
lean_dec(v_lakeOpts_1895_);
lean_dec(v_h_1894_);
lean_dec_ref(v___x_1884_);
lean_dec_ref(v_leanOpts_1866_);
lean_dec_ref(v_configFile_1864_);
lean_dec_ref(v_pkgDir_1863_);
lean_dec(v_pkgName_1862_);
lean_dec(v_pkgIdx_1861_);
v___x_1959_ = lean_io_error_to_string(v___y_1905_);
v___x_1960_ = 3;
v___x_1961_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1961_, 0, v___x_1959_);
lean_ctor_set_uint8(v___x_1961_, sizeof(void*)*1, v___x_1960_);
v___x_1962_ = lean_array_get_size(v___y_1896_);
v___x_1963_ = lean_array_push(v___y_1896_, v___x_1961_);
v___x_1964_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1964_, 0, v___x_1962_);
lean_ctor_set(v___x_1964_, 1, v___x_1963_);
return v___x_1964_;
}
}
else
{
lean_object* v_a_1965_; 
v_a_1965_ = lean_ctor_get(v___x_1897_, 0);
lean_inc(v_a_1965_);
lean_dec_ref_known(v___x_1897_, 1);
if (lean_obj_tag(v_a_1965_) == 11)
{
lean_object* v___x_1966_; lean_object* v___x_1967_; lean_object* v___x_1968_; uint64_t v___x_1969_; lean_object* v___x_1970_; lean_object* v___x_1971_; lean_object* v___x_1972_; lean_object* v___y_1973_; uint8_t v___y_1974_; 
lean_dec_ref_known(v_a_1965_, 2);
lean_dec_ref(v___x_1887_);
v___x_1966_ = l_System_Platform_target;
v___x_1967_ = l_Lake_Env_leanGithash(v_lakeEnv_1859_);
lean_dec_ref(v_lakeEnv_1859_);
lean_inc(v_lakeOpts_1895_);
lean_inc(v_pkgName_1862_);
lean_inc(v_pkgIdx_1861_);
v___x_1968_ = lean_alloc_ctor(0, 5, 8);
lean_ctor_set(v___x_1968_, 0, v_pkgIdx_1861_);
lean_ctor_set(v___x_1968_, 1, v_pkgName_1862_);
lean_ctor_set(v___x_1968_, 2, v___x_1966_);
lean_ctor_set(v___x_1968_, 3, v___x_1967_);
lean_ctor_set(v___x_1968_, 4, v_lakeOpts_1895_);
v___x_1969_ = lean_unbox_uint64(v___y_1891_);
lean_dec(v___y_1891_);
lean_ctor_set_uint64(v___x_1968_, sizeof(void*)*5, v___x_1969_);
v___x_1970_ = l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson(v___x_1968_);
v___x_1971_ = lean_unsigned_to_nat(80u);
v___x_1972_ = l_Lean_Json_pretty(v___x_1970_, v___x_1971_);
{
struct lean_results_1 _res = l_IO_FS_Handle_putStrLn(v_h_1894_, v___x_1972_);
v___y_1973_ = _res.v0;
v___y_1974_ = _res.v1;
}
if (v___y_1974_ == 0)
{
lean_object* v___x_1975_; 
lean_dec(v___y_1973_);
v___x_1975_ = lean_io_prim_handle_flush(v_h_1894_);
if (lean_ptr_tag(v___x_1975_) == 0)
{
lean_object* v___x_1976_; 
lean_dec_ref_known(v___x_1975_, 1);
v___x_1976_ = lean_io_prim_handle_truncate(v_h_1894_);
if (lean_ptr_tag(v___x_1976_) == 0)
{
lean_object* v___x_1977_; 
lean_dec_ref_known(v___x_1976_, 1);
v___x_1977_ = l___private_Lake_Load_Lean_Elab_0__Lake_elabConfigFile(v_pkgIdx_1861_, v_pkgName_1862_, v_pkgDir_1863_, v_lakeOpts_1895_, v_leanOpts_1866_, v_configFile_1864_, v___y_1896_);
if (lean_ptr_tag(v___x_1977_) == 0)
{
lean_object* v_a_1978_; lean_object* v_a_1979_; uint8_t v___x_1980_; lean_object* v___y_1981_; uint8_t v___y_1982_; 
v_a_1978_ = lean_ctor_get(v___x_1977_, 0);
v_a_1979_ = lean_ctor_get(v___x_1977_, 1);
v___x_1980_ = 1;
lean_inc(v_a_1978_);
{
struct lean_results_1 _res = l_Lean_writeModule(v_a_1978_, v___x_1884_, v___x_1980_);
v___y_1981_ = _res.v0;
v___y_1982_ = _res.v1;
}
if (v___y_1982_ == 0)
{
lean_object* v___x_1983_; 
lean_dec(v___y_1981_);
v___x_1983_ = lean_io_prim_handle_unlock(v_h_1894_);
lean_dec(v_h_1894_);
if (lean_ptr_tag(v___x_1983_) == 0)
{
lean_dec_ref_known(v___x_1983_, 1);
return v___x_1977_;
}
else
{
lean_object* v___x_1985_; uint8_t v_isShared_1986_; uint8_t v_isSharedCheck_1996_; 
lean_inc(v_a_1979_);
v_isSharedCheck_1996_ = !lean_is_exclusive(v___x_1977_);
if (v_isSharedCheck_1996_ == 0)
{
lean_object* v_unused_1997_; lean_object* v_unused_1998_; 
v_unused_1997_ = lean_ctor_get(v___x_1977_, 1);
lean_dec(v_unused_1997_);
v_unused_1998_ = lean_ctor_get(v___x_1977_, 0);
lean_dec(v_unused_1998_);
v___x_1985_ = v___x_1977_;
v_isShared_1986_ = v_isSharedCheck_1996_;
goto v_resetjp_1984_;
}
else
{
lean_dec(v___x_1977_);
v___x_1985_ = lean_box(0);
v_isShared_1986_ = v_isSharedCheck_1996_;
goto v_resetjp_1984_;
}
v_resetjp_1984_:
{
lean_object* v_a_1987_; lean_object* v___x_1988_; uint8_t v___x_1989_; lean_object* v___x_1990_; lean_object* v___x_1991_; lean_object* v___x_1992_; lean_object* v___x_1994_; 
v_a_1987_ = lean_ctor_get(v___x_1983_, 0);
lean_inc(v_a_1987_);
lean_dec_ref_known(v___x_1983_, 1);
v___x_1988_ = lean_io_error_to_string(v_a_1987_);
v___x_1989_ = 3;
v___x_1990_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1990_, 0, v___x_1988_);
lean_ctor_set_uint8(v___x_1990_, sizeof(void*)*1, v___x_1989_);
v___x_1991_ = lean_array_get_size(v_a_1979_);
v___x_1992_ = lean_array_push(v_a_1979_, v___x_1990_);
if (v_isShared_1986_ == 0)
{
lean_ctor_set_tag(v___x_1985_, 1);
lean_ctor_set(v___x_1985_, 1, v___x_1992_);
lean_ctor_set(v___x_1985_, 0, v___x_1991_);
v___x_1994_ = v___x_1985_;
goto v_reusejp_1993_;
}
else
{
lean_object* v_reuseFailAlloc_1995_; 
v_reuseFailAlloc_1995_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1995_, 0, v___x_1991_);
lean_ctor_set(v_reuseFailAlloc_1995_, 1, v___x_1992_);
v___x_1994_ = v_reuseFailAlloc_1995_;
goto v_reusejp_1993_;
}
v_reusejp_1993_:
{
return v___x_1994_;
}
}
}
}
else
{
lean_object* v___x_2000_; uint8_t v_isShared_2001_; uint8_t v_isSharedCheck_2010_; 
lean_inc(v_a_1979_);
lean_dec(v_h_1894_);
v_isSharedCheck_2010_ = !lean_is_exclusive(v___x_1977_);
if (v_isSharedCheck_2010_ == 0)
{
lean_object* v_unused_2011_; lean_object* v_unused_2012_; 
v_unused_2011_ = lean_ctor_get(v___x_1977_, 1);
lean_dec(v_unused_2011_);
v_unused_2012_ = lean_ctor_get(v___x_1977_, 0);
lean_dec(v_unused_2012_);
v___x_2000_ = v___x_1977_;
v_isShared_2001_ = v_isSharedCheck_2010_;
goto v_resetjp_1999_;
}
else
{
lean_dec(v___x_1977_);
v___x_2000_ = lean_box(0);
v_isShared_2001_ = v_isSharedCheck_2010_;
goto v_resetjp_1999_;
}
v_resetjp_1999_:
{
lean_object* v___x_2002_; uint8_t v___x_2003_; lean_object* v___x_2004_; lean_object* v___x_2005_; lean_object* v___x_2006_; lean_object* v___x_2008_; 
v___x_2002_ = lean_io_error_to_string(v___y_1981_);
v___x_2003_ = 3;
v___x_2004_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2004_, 0, v___x_2002_);
lean_ctor_set_uint8(v___x_2004_, sizeof(void*)*1, v___x_2003_);
v___x_2005_ = lean_array_get_size(v_a_1979_);
v___x_2006_ = lean_array_push(v_a_1979_, v___x_2004_);
if (v_isShared_2001_ == 0)
{
lean_ctor_set_tag(v___x_2000_, 1);
lean_ctor_set(v___x_2000_, 1, v___x_2006_);
lean_ctor_set(v___x_2000_, 0, v___x_2005_);
v___x_2008_ = v___x_2000_;
goto v_reusejp_2007_;
}
else
{
lean_object* v_reuseFailAlloc_2009_; 
v_reuseFailAlloc_2009_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2009_, 0, v___x_2005_);
lean_ctor_set(v_reuseFailAlloc_2009_, 1, v___x_2006_);
v___x_2008_ = v_reuseFailAlloc_2009_;
goto v_reusejp_2007_;
}
v_reusejp_2007_:
{
return v___x_2008_;
}
}
}
}
else
{
lean_dec(v_h_1894_);
lean_dec_ref(v___x_1884_);
return v___x_1977_;
}
}
else
{
lean_object* v_a_2013_; lean_object* v___x_2014_; uint8_t v___x_2015_; lean_object* v___x_2016_; lean_object* v___x_2017_; lean_object* v___x_2018_; lean_object* v___x_2019_; 
lean_dec(v_lakeOpts_1895_);
lean_dec(v_h_1894_);
lean_dec_ref(v___x_1884_);
lean_dec_ref(v_leanOpts_1866_);
lean_dec_ref(v_configFile_1864_);
lean_dec_ref(v_pkgDir_1863_);
lean_dec(v_pkgName_1862_);
lean_dec(v_pkgIdx_1861_);
v_a_2013_ = lean_ctor_get(v___x_1976_, 0);
lean_inc(v_a_2013_);
lean_dec_ref_known(v___x_1976_, 1);
v___x_2014_ = lean_io_error_to_string(v_a_2013_);
v___x_2015_ = 3;
v___x_2016_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2016_, 0, v___x_2014_);
lean_ctor_set_uint8(v___x_2016_, sizeof(void*)*1, v___x_2015_);
v___x_2017_ = lean_array_get_size(v___y_1896_);
v___x_2018_ = lean_array_push(v___y_1896_, v___x_2016_);
v___x_2019_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2019_, 0, v___x_2017_);
lean_ctor_set(v___x_2019_, 1, v___x_2018_);
return v___x_2019_;
}
}
else
{
lean_object* v_a_2020_; lean_object* v___x_2021_; uint8_t v___x_2022_; lean_object* v___x_2023_; lean_object* v___x_2024_; lean_object* v___x_2025_; lean_object* v___x_2026_; 
lean_dec(v_lakeOpts_1895_);
lean_dec(v_h_1894_);
lean_dec_ref(v___x_1884_);
lean_dec_ref(v_leanOpts_1866_);
lean_dec_ref(v_configFile_1864_);
lean_dec_ref(v_pkgDir_1863_);
lean_dec(v_pkgName_1862_);
lean_dec(v_pkgIdx_1861_);
v_a_2020_ = lean_ctor_get(v___x_1975_, 0);
lean_inc(v_a_2020_);
lean_dec_ref_known(v___x_1975_, 1);
v___x_2021_ = lean_io_error_to_string(v_a_2020_);
v___x_2022_ = 3;
v___x_2023_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2023_, 0, v___x_2021_);
lean_ctor_set_uint8(v___x_2023_, sizeof(void*)*1, v___x_2022_);
v___x_2024_ = lean_array_get_size(v___y_1896_);
v___x_2025_ = lean_array_push(v___y_1896_, v___x_2023_);
v___x_2026_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2026_, 0, v___x_2024_);
lean_ctor_set(v___x_2026_, 1, v___x_2025_);
return v___x_2026_;
}
}
else
{
lean_object* v___x_2027_; uint8_t v___x_2028_; lean_object* v___x_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; lean_object* v___x_2032_; 
lean_dec(v_lakeOpts_1895_);
lean_dec(v_h_1894_);
lean_dec_ref(v___x_1884_);
lean_dec_ref(v_leanOpts_1866_);
lean_dec_ref(v_configFile_1864_);
lean_dec_ref(v_pkgDir_1863_);
lean_dec(v_pkgName_1862_);
lean_dec(v_pkgIdx_1861_);
v___x_2027_ = lean_io_error_to_string(v___y_1973_);
v___x_2028_ = 3;
v___x_2029_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2029_, 0, v___x_2027_);
lean_ctor_set_uint8(v___x_2029_, sizeof(void*)*1, v___x_2028_);
v___x_2030_ = lean_array_get_size(v___y_1896_);
v___x_2031_ = lean_array_push(v___y_1896_, v___x_2029_);
v___x_2032_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2032_, 0, v___x_2030_);
lean_ctor_set(v___x_2032_, 1, v___x_2031_);
return v___x_2032_;
}
}
else
{
lean_object* v___x_2033_; uint8_t v___x_2034_; lean_object* v___x_2035_; lean_object* v___x_2036_; lean_object* v___x_2037_; lean_object* v___x_2038_; 
lean_dec(v_lakeOpts_1895_);
lean_dec(v___y_1891_);
lean_dec_ref(v___x_1884_);
lean_dec_ref(v_leanOpts_1866_);
lean_dec_ref(v_configFile_1864_);
lean_dec_ref(v_pkgDir_1863_);
lean_dec(v_pkgName_1862_);
lean_dec(v_pkgIdx_1861_);
lean_dec_ref(v_lakeEnv_1859_);
v___x_2033_ = lean_io_error_to_string(v_a_1965_);
v___x_2034_ = 3;
v___x_2035_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2035_, 0, v___x_2033_);
lean_ctor_set_uint8(v___x_2035_, sizeof(void*)*1, v___x_2034_);
v___x_2036_ = lean_array_get_size(v___y_1896_);
v___x_2037_ = lean_array_push(v___y_1896_, v___x_2035_);
v___x_2038_ = lean_io_prim_handle_unlock(v_h_1894_);
lean_dec(v_h_1894_);
if (lean_ptr_tag(v___x_2038_) == 0)
{
lean_object* v___x_2039_; 
lean_dec_ref_known(v___x_2038_, 1);
v___x_2039_ = lean_io_remove_file(v___x_1887_);
lean_dec_ref(v___x_1887_);
if (lean_ptr_tag(v___x_2039_) == 0)
{
lean_dec_ref_known(v___x_2039_, 1);
v___y_1856_ = v___x_2036_;
v_a_1857_ = v___x_2037_;
goto v___jp_1855_;
}
else
{
lean_object* v_a_2040_; lean_object* v___x_2041_; lean_object* v___x_2042_; lean_object* v___x_2043_; 
v_a_2040_ = lean_ctor_get(v___x_2039_, 0);
lean_inc(v_a_2040_);
lean_dec_ref_known(v___x_2039_, 1);
v___x_2041_ = lean_io_error_to_string(v_a_2040_);
v___x_2042_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2042_, 0, v___x_2041_);
lean_ctor_set_uint8(v___x_2042_, sizeof(void*)*1, v___x_2034_);
v___x_2043_ = lean_array_push(v___x_2037_, v___x_2042_);
v___y_1856_ = v___x_2036_;
v_a_1857_ = v___x_2043_;
goto v___jp_1855_;
}
}
else
{
lean_object* v_a_2044_; lean_object* v___x_2045_; lean_object* v___x_2046_; lean_object* v___x_2047_; 
lean_dec_ref(v___x_1887_);
v_a_2044_ = lean_ctor_get(v___x_2038_, 0);
lean_inc(v_a_2044_);
lean_dec_ref_known(v___x_2038_, 1);
v___x_2045_ = lean_io_error_to_string(v_a_2044_);
v___x_2046_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2046_, 0, v___x_2045_);
lean_ctor_set_uint8(v___x_2046_, sizeof(void*)*1, v___x_2034_);
v___x_2047_ = lean_array_push(v___x_2037_, v___x_2046_);
v___y_1856_ = v___x_2036_;
v_a_1857_ = v___x_2047_;
goto v___jp_1855_;
}
}
}
}
v___jp_2048_:
{
lean_object* v___y_2051_; uint8_t v___y_2052_; 
{
struct lean_results_1 _res = l_Lake_importConfigFile___lam__0(v___x_1890_, v___x_1887_, v___y_2049_);
v___y_2051_ = _res.v0;
v___y_2052_ = _res.v1;
}
lean_dec(v___y_2049_);
lean_dec_ref(v___x_1890_);
if (v___y_2052_ == 0)
{
v_h_1894_ = v___y_2051_;
v_lakeOpts_1895_ = v_lakeOpts_1865_;
v___y_1896_ = v___y_2050_;
goto v___jp_1893_;
}
else
{
lean_object* v___x_2053_; uint8_t v___x_2054_; lean_object* v___x_2055_; lean_object* v___x_2056_; lean_object* v___x_2057_; lean_object* v___x_2058_; 
lean_dec(v___y_1891_);
lean_dec_ref(v___x_1887_);
lean_dec_ref(v___x_1884_);
lean_dec_ref(v_leanOpts_1866_);
lean_dec(v_lakeOpts_1865_);
lean_dec_ref(v_configFile_1864_);
lean_dec_ref(v_pkgDir_1863_);
lean_dec(v_pkgName_1862_);
lean_dec(v_pkgIdx_1861_);
lean_dec_ref(v_lakeEnv_1859_);
v___x_2053_ = lean_io_error_to_string(v___y_2051_);
v___x_2054_ = 3;
v___x_2055_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2055_, 0, v___x_2053_);
lean_ctor_set_uint8(v___x_2055_, sizeof(void*)*1, v___x_2054_);
v___x_2056_ = lean_array_get_size(v___y_2050_);
v___x_2057_ = lean_array_push(v___y_2050_, v___x_2055_);
v___x_2058_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2058_, 0, v___x_2056_);
lean_ctor_set(v___x_2058_, 1, v___x_2057_);
return v___x_2058_;
}
}
v___jp_2059_:
{
lean_object* v___y_2063_; uint8_t v___y_2064_; 
{
struct lean_results_1 _res = l_Lake_importConfigFile___lam__0(v___x_1890_, v___x_1887_, v___y_2061_);
v___y_2063_ = _res.v0;
v___y_2064_ = _res.v1;
}
lean_dec(v___y_2061_);
lean_dec_ref(v___x_1890_);
if (v___y_2064_ == 0)
{
lean_object* v_options_2065_; 
v_options_2065_ = lean_ctor_get(v___y_2060_, 4);
lean_inc(v_options_2065_);
lean_dec_ref(v___y_2060_);
v_h_1894_ = v___y_2063_;
v_lakeOpts_1895_ = v_options_2065_;
v___y_1896_ = v___y_2062_;
goto v___jp_1893_;
}
else
{
lean_object* v___x_2066_; uint8_t v___x_2067_; lean_object* v___x_2068_; lean_object* v___x_2069_; lean_object* v___x_2070_; lean_object* v___x_2071_; 
lean_dec_ref(v___y_2060_);
lean_dec(v___y_1891_);
lean_dec_ref(v___x_1887_);
lean_dec_ref(v___x_1884_);
lean_dec_ref(v_leanOpts_1866_);
lean_dec_ref(v_configFile_1864_);
lean_dec_ref(v_pkgDir_1863_);
lean_dec(v_pkgName_1862_);
lean_dec(v_pkgIdx_1861_);
lean_dec_ref(v_lakeEnv_1859_);
v___x_2066_ = lean_io_error_to_string(v___y_2063_);
v___x_2067_ = 3;
v___x_2068_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2068_, 0, v___x_2066_);
lean_ctor_set_uint8(v___x_2068_, sizeof(void*)*1, v___x_2067_);
v___x_2069_ = lean_array_get_size(v___y_2062_);
v___x_2070_ = lean_array_push(v___y_2062_, v___x_2068_);
v___x_2071_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2071_, 0, v___x_2069_);
lean_ctor_set(v___x_2071_, 1, v___x_2070_);
return v___x_2071_;
}
}
v___jp_2072_:
{
if (v_reconfigure_1867_ == 0)
{
lean_object* v___x_2075_; 
v___x_2075_ = lean_io_prim_handle_lock(v_h_2073_, v_reconfigure_1867_);
if (lean_ptr_tag(v___x_2075_) == 0)
{
lean_object* v___y_2076_; uint8_t v___y_2077_; 
lean_dec_ref_known(v___x_2075_, 1);
{
struct lean_results_1 _res = l_IO_FS_Handle_readToEnd(v_h_2073_);
v___y_2076_ = _res.v0;
v___y_2077_ = _res.v1;
}
if (v___y_2077_ == 0)
{
lean_object* v___y_2078_; uint8_t v___y_2079_; 
{
struct lean_results_1 _res = l_Lean_Json_parse(v___y_2076_);
v___y_2078_ = _res.v0;
v___y_2079_ = _res.v1;
}
if (v___y_2079_ == 0)
{
lean_object* v___y_2080_; uint8_t v___y_2081_; 
lean_dec(v___y_2078_);
{
struct lean_results_1 _res = l_Lake_importConfigFile___lam__0(v___x_1890_, v___x_1887_, v_h_2073_);
v___y_2080_ = _res.v0;
v___y_2081_ = _res.v1;
}
lean_dec(v_h_2073_);
lean_dec_ref(v___x_1890_);
if (v___y_2081_ == 0)
{
v_h_1894_ = v___y_2080_;
v_lakeOpts_1895_ = v_lakeOpts_1865_;
v___y_1896_ = v___y_2074_;
goto v___jp_1893_;
}
else
{
lean_object* v___x_2082_; uint8_t v___x_2083_; lean_object* v___x_2084_; lean_object* v___x_2085_; lean_object* v___x_2086_; lean_object* v___x_2087_; 
lean_dec(v___y_1891_);
lean_dec_ref(v___x_1887_);
lean_dec_ref(v___x_1884_);
lean_dec_ref(v_leanOpts_1866_);
lean_dec(v_lakeOpts_1865_);
lean_dec_ref(v_configFile_1864_);
lean_dec_ref(v_pkgDir_1863_);
lean_dec(v_pkgName_1862_);
lean_dec(v_pkgIdx_1861_);
lean_dec_ref(v_lakeEnv_1859_);
v___x_2082_ = lean_io_error_to_string(v___y_2080_);
v___x_2083_ = 3;
v___x_2084_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2084_, 0, v___x_2082_);
lean_ctor_set_uint8(v___x_2084_, sizeof(void*)*1, v___x_2083_);
v___x_2085_ = lean_array_get_size(v___y_2074_);
v___x_2086_ = lean_array_push(v___y_2074_, v___x_2084_);
v___x_2087_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2087_, 0, v___x_2085_);
lean_ctor_set(v___x_2087_, 1, v___x_2086_);
return v___x_2087_;
}
}
else
{
lean_object* v___y_2088_; uint8_t v___y_2089_; 
{
struct lean_results_1 _res = l___private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson(v___y_2078_);
v___y_2088_ = _res.v0;
v___y_2089_ = _res.v1;
}
if (v___y_2089_ == 0)
{
lean_object* v___y_2090_; uint8_t v___y_2091_; 
lean_dec(v___y_2088_);
{
struct lean_results_1 _res = l_Lean_Json_getObj_x3f(v___y_2078_);
v___y_2090_ = _res.v0;
v___y_2091_ = _res.v1;
}
lean_dec(v___y_2078_);
if (v___y_2091_ == 0)
{
lean_dec(v___y_2090_);
v___y_2049_ = v_h_2073_;
v___y_2050_ = v___y_2074_;
goto v___jp_2048_;
}
else
{
lean_object* v___x_2092_; lean_object* v___x_2093_; 
v___x_2092_ = ((lean_object*)(l___private_Lake_Load_Lean_Elab_0__Lake_instToJsonConfigTrace_toJson___closed__5));
v___x_2093_ = l_Lake_JsonObject_getJson_x3f(v___y_2090_, v___x_2092_);
lean_dec(v___y_2090_);
if (!lean_is_scalar(v___x_2093_))
{
lean_object* v_val_2094_; lean_object* v___y_2095_; uint8_t v___y_2096_; 
v_val_2094_ = lean_ctor_get(v___x_2093_, 0);
lean_inc(v_val_2094_);
lean_dec_ref_known(v___x_2093_, 1);
{
struct lean_results_1 _res = l_Lean_NameMap_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_Load_Lean_Elab_0__Lake_instFromJsonConfigTrace_fromJson_spec__4_spec__4(v_val_2094_);
v___y_2095_ = _res.v0;
v___y_2096_ = _res.v1;
}
if (v___y_2096_ == 0)
{
lean_dec(v___y_2095_);
v___y_2049_ = v_h_2073_;
v___y_2050_ = v___y_2074_;
goto v___jp_2048_;
}
else
{
lean_object* v___y_2097_; uint8_t v___y_2098_; 
lean_dec(v_lakeOpts_1865_);
{
struct lean_results_1 _res = l_Lake_importConfigFile___lam__0(v___x_1890_, v___x_1887_, v_h_2073_);
v___y_2097_ = _res.v0;
v___y_2098_ = _res.v1;
}
lean_dec(v_h_2073_);
lean_dec_ref(v___x_1890_);
if (v___y_2098_ == 0)
{
v_h_1894_ = v___y_2097_;
v_lakeOpts_1895_ = v___y_2095_;
v___y_1896_ = v___y_2074_;
goto v___jp_1893_;
}
else
{
lean_object* v___x_2099_; uint8_t v___x_2100_; lean_object* v___x_2101_; lean_object* v___x_2102_; lean_object* v___x_2103_; lean_object* v___x_2104_; 
lean_dec(v___y_2095_);
lean_dec(v___y_1891_);
lean_dec_ref(v___x_1887_);
lean_dec_ref(v___x_1884_);
lean_dec_ref(v_leanOpts_1866_);
lean_dec_ref(v_configFile_1864_);
lean_dec_ref(v_pkgDir_1863_);
lean_dec(v_pkgName_1862_);
lean_dec(v_pkgIdx_1861_);
lean_dec_ref(v_lakeEnv_1859_);
v___x_2099_ = lean_io_error_to_string(v___y_2097_);
v___x_2100_ = 3;
v___x_2101_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2101_, 0, v___x_2099_);
lean_ctor_set_uint8(v___x_2101_, sizeof(void*)*1, v___x_2100_);
v___x_2102_ = lean_array_get_size(v___y_2074_);
v___x_2103_ = lean_array_push(v___y_2074_, v___x_2101_);
v___x_2104_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2104_, 0, v___x_2102_);
lean_ctor_set(v___x_2104_, 1, v___x_2103_);
return v___x_2104_;
}
}
}
else
{
v___y_2049_ = v_h_2073_;
v___y_2050_ = v___y_2074_;
goto v___jp_2048_;
}
}
}
else
{
uint8_t v___x_2105_; 
lean_dec(v___y_2078_);
lean_dec(v_lakeOpts_1865_);
v___x_2105_ = l_System_FilePath_pathExists(v___x_1884_);
if (v___x_2105_ == 0)
{
v___y_2060_ = v___y_2088_;
v___y_2061_ = v_h_2073_;
v___y_2062_ = v___y_2074_;
goto v___jp_2059_;
}
else
{
lean_object* v_idx_2106_; lean_object* v_name_2107_; lean_object* v_platform_2108_; lean_object* v_leanHash_2109_; uint64_t v_configHash_2110_; uint8_t v___x_2111_; 
v_idx_2106_ = lean_ctor_get(v___y_2088_, 0);
v_name_2107_ = lean_ctor_get(v___y_2088_, 1);
v_platform_2108_ = lean_ctor_get(v___y_2088_, 2);
v_leanHash_2109_ = lean_ctor_get(v___y_2088_, 3);
v_configHash_2110_ = lean_ctor_get_uint64(v___y_2088_, sizeof(void*)*5);
v___x_2111_ = lean_nat_dec_eq(v_idx_2106_, v_pkgIdx_1861_);
if (v___x_2111_ == 0)
{
v___y_2060_ = v___y_2088_;
v___y_2061_ = v_h_2073_;
v___y_2062_ = v___y_2074_;
goto v___jp_2059_;
}
else
{
uint8_t v___x_2112_; 
v___x_2112_ = lean_name_eq(v_name_2107_, v_pkgName_1862_);
if (v___x_2112_ == 0)
{
v___y_2060_ = v___y_2088_;
v___y_2061_ = v_h_2073_;
v___y_2062_ = v___y_2074_;
goto v___jp_2059_;
}
else
{
uint64_t v___x_2113_; uint8_t v___x_2114_; 
v___x_2113_ = lean_unbox_uint64(v___y_1891_);
v___x_2114_ = lean_uint64_dec_eq(v_configHash_2110_, v___x_2113_);
if (v___x_2114_ == 0)
{
v___y_2060_ = v___y_2088_;
v___y_2061_ = v_h_2073_;
v___y_2062_ = v___y_2074_;
goto v___jp_2059_;
}
else
{
lean_object* v___x_2115_; uint8_t v___x_2116_; 
v___x_2115_ = l_System_Platform_target;
v___x_2116_ = lean_string_dec_eq(v_platform_2108_, v___x_2115_);
if (v___x_2116_ == 0)
{
v___y_2060_ = v___y_2088_;
v___y_2061_ = v_h_2073_;
v___y_2062_ = v___y_2074_;
goto v___jp_2059_;
}
else
{
lean_object* v___x_2117_; uint8_t v___x_2118_; 
v___x_2117_ = l_Lake_Env_leanGithash(v_lakeEnv_1859_);
v___x_2118_ = lean_string_dec_eq(v_leanHash_2109_, v___x_2117_);
lean_dec_ref(v___x_2117_);
if (v___x_2118_ == 0)
{
v___y_2060_ = v___y_2088_;
v___y_2061_ = v_h_2073_;
v___y_2062_ = v___y_2074_;
goto v___jp_2059_;
}
else
{
lean_object* v___y_2119_; uint8_t v___y_2120_; 
lean_dec(v___y_2088_);
lean_dec(v___y_1891_);
lean_dec_ref(v___x_1890_);
lean_dec_ref(v___x_1887_);
lean_dec_ref(v_configFile_1864_);
lean_dec_ref(v_pkgDir_1863_);
lean_dec(v_pkgName_1862_);
lean_dec(v_pkgIdx_1861_);
lean_dec_ref(v_lakeEnv_1859_);
{
struct lean_results_1 _res = l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore(v___x_1884_, v_leanOpts_1866_);
v___y_2119_ = _res.v0;
v___y_2120_ = _res.v1;
}
lean_dec_ref(v___x_1884_);
if (v___y_2120_ == 0)
{
lean_object* v___x_2121_; 
v___x_2121_ = lean_io_prim_handle_unlock(v_h_2073_);
lean_dec(v_h_2073_);
if (lean_ptr_tag(v___x_2121_) == 0)
{
lean_object* v___x_2122_; 
lean_dec_ref_known(v___x_2121_, 1);
v___x_2122_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2122_, 0, v___y_2119_);
lean_ctor_set(v___x_2122_, 1, v___y_2074_);
return v___x_2122_;
}
else
{
lean_object* v_a_2123_; lean_object* v___x_2124_; uint8_t v___x_2125_; lean_object* v___x_2126_; lean_object* v___x_2127_; lean_object* v___x_2128_; lean_object* v___x_2129_; 
lean_dec(v___y_2119_);
v_a_2123_ = lean_ctor_get(v___x_2121_, 0);
lean_inc(v_a_2123_);
lean_dec_ref_known(v___x_2121_, 1);
v___x_2124_ = lean_io_error_to_string(v_a_2123_);
v___x_2125_ = 3;
v___x_2126_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2126_, 0, v___x_2124_);
lean_ctor_set_uint8(v___x_2126_, sizeof(void*)*1, v___x_2125_);
v___x_2127_ = lean_array_get_size(v___y_2074_);
v___x_2128_ = lean_array_push(v___y_2074_, v___x_2126_);
v___x_2129_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2129_, 0, v___x_2127_);
lean_ctor_set(v___x_2129_, 1, v___x_2128_);
return v___x_2129_;
}
}
else
{
lean_object* v___x_2130_; uint8_t v___x_2131_; lean_object* v___x_2132_; lean_object* v___x_2133_; lean_object* v___x_2134_; lean_object* v___x_2135_; 
lean_dec(v_h_2073_);
v___x_2130_ = lean_io_error_to_string(v___y_2119_);
v___x_2131_ = 3;
v___x_2132_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2132_, 0, v___x_2130_);
lean_ctor_set_uint8(v___x_2132_, sizeof(void*)*1, v___x_2131_);
v___x_2133_ = lean_array_get_size(v___y_2074_);
v___x_2134_ = lean_array_push(v___y_2074_, v___x_2132_);
v___x_2135_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2135_, 0, v___x_2133_);
lean_ctor_set(v___x_2135_, 1, v___x_2134_);
return v___x_2135_;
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
lean_object* v___x_2136_; uint8_t v___x_2137_; lean_object* v___x_2138_; lean_object* v___x_2139_; lean_object* v___x_2140_; lean_object* v___x_2141_; 
lean_dec(v_h_2073_);
lean_dec(v___y_1891_);
lean_dec_ref(v___x_1890_);
lean_dec_ref(v___x_1887_);
lean_dec_ref(v___x_1884_);
lean_dec_ref(v_leanOpts_1866_);
lean_dec(v_lakeOpts_1865_);
lean_dec_ref(v_configFile_1864_);
lean_dec_ref(v_pkgDir_1863_);
lean_dec(v_pkgName_1862_);
lean_dec(v_pkgIdx_1861_);
lean_dec_ref(v_lakeEnv_1859_);
v___x_2136_ = lean_io_error_to_string(v___y_2076_);
v___x_2137_ = 3;
v___x_2138_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2138_, 0, v___x_2136_);
lean_ctor_set_uint8(v___x_2138_, sizeof(void*)*1, v___x_2137_);
v___x_2139_ = lean_array_get_size(v___y_2074_);
v___x_2140_ = lean_array_push(v___y_2074_, v___x_2138_);
v___x_2141_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2141_, 0, v___x_2139_);
lean_ctor_set(v___x_2141_, 1, v___x_2140_);
return v___x_2141_;
}
}
else
{
lean_object* v_a_2142_; lean_object* v___x_2143_; uint8_t v___x_2144_; lean_object* v___x_2145_; lean_object* v___x_2146_; lean_object* v___x_2147_; lean_object* v___x_2148_; 
lean_dec(v_h_2073_);
lean_dec(v___y_1891_);
lean_dec_ref(v___x_1890_);
lean_dec_ref(v___x_1887_);
lean_dec_ref(v___x_1884_);
lean_dec_ref(v_leanOpts_1866_);
lean_dec(v_lakeOpts_1865_);
lean_dec_ref(v_configFile_1864_);
lean_dec_ref(v_pkgDir_1863_);
lean_dec(v_pkgName_1862_);
lean_dec(v_pkgIdx_1861_);
lean_dec_ref(v_lakeEnv_1859_);
v_a_2142_ = lean_ctor_get(v___x_2075_, 0);
lean_inc(v_a_2142_);
lean_dec_ref_known(v___x_2075_, 1);
v___x_2143_ = lean_io_error_to_string(v_a_2142_);
v___x_2144_ = 3;
v___x_2145_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2145_, 0, v___x_2143_);
lean_ctor_set_uint8(v___x_2145_, sizeof(void*)*1, v___x_2144_);
v___x_2146_ = lean_array_get_size(v___y_2074_);
v___x_2147_ = lean_array_push(v___y_2074_, v___x_2145_);
v___x_2148_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2148_, 0, v___x_2146_);
lean_ctor_set(v___x_2148_, 1, v___x_2147_);
return v___x_2148_;
}
}
else
{
lean_object* v___y_2149_; uint8_t v___y_2150_; 
{
struct lean_results_1 _res = l_Lake_importConfigFile___lam__0(v___x_1890_, v___x_1887_, v_h_2073_);
v___y_2149_ = _res.v0;
v___y_2150_ = _res.v1;
}
lean_dec(v_h_2073_);
lean_dec_ref(v___x_1890_);
if (v___y_2150_ == 0)
{
v_h_1894_ = v___y_2149_;
v_lakeOpts_1895_ = v_lakeOpts_1865_;
v___y_1896_ = v___y_2074_;
goto v___jp_1893_;
}
else
{
lean_object* v___x_2151_; uint8_t v___x_2152_; lean_object* v___x_2153_; lean_object* v___x_2154_; lean_object* v___x_2155_; lean_object* v___x_2156_; 
lean_dec(v___y_1891_);
lean_dec_ref(v___x_1887_);
lean_dec_ref(v___x_1884_);
lean_dec_ref(v_leanOpts_1866_);
lean_dec(v_lakeOpts_1865_);
lean_dec_ref(v_configFile_1864_);
lean_dec_ref(v_pkgDir_1863_);
lean_dec(v_pkgName_1862_);
lean_dec(v_pkgIdx_1861_);
lean_dec_ref(v_lakeEnv_1859_);
v___x_2151_ = lean_io_error_to_string(v___y_2149_);
v___x_2152_ = 3;
v___x_2153_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2153_, 0, v___x_2151_);
lean_ctor_set_uint8(v___x_2153_, sizeof(void*)*1, v___x_2152_);
v___x_2154_ = lean_array_get_size(v___y_2074_);
v___x_2155_ = lean_array_push(v___y_2074_, v___x_2153_);
v___x_2156_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2156_, 0, v___x_2154_);
lean_ctor_set(v___x_2156_, 1, v___x_2155_);
return v___x_2156_;
}
}
}
}
else
{
lean_object* v___x_2206_; uint8_t v___x_2207_; lean_object* v___x_2208_; lean_object* v___x_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; 
lean_dec_ref(v___x_1890_);
lean_dec_ref(v___x_1887_);
lean_dec_ref(v___x_1884_);
lean_dec_ref(v_leanOpts_1866_);
lean_dec(v_lakeOpts_1865_);
lean_dec_ref(v_configFile_1864_);
lean_dec_ref(v_pkgDir_1863_);
lean_dec(v_pkgName_1862_);
lean_dec(v_pkgIdx_1861_);
lean_dec_ref(v_lakeEnv_1859_);
v___x_2206_ = lean_io_error_to_string(v___y_1891_);
v___x_2207_ = 3;
v___x_2208_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2208_, 0, v___x_2206_);
lean_ctor_set_uint8(v___x_2208_, sizeof(void*)*1, v___x_2207_);
v___x_2209_ = lean_array_get_size(v_a_1853_);
v___x_2210_ = lean_array_push(v_a_1853_, v___x_2208_);
v___x_2211_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2211_, 0, v___x_2209_);
lean_ctor_set(v___x_2211_, 1, v___x_2210_);
return v___x_2211_;
}
}
else
{
lean_object* v___x_2212_; uint8_t v___x_2213_; lean_object* v___x_2214_; lean_object* v___x_2215_; lean_object* v___x_2216_; lean_object* v___x_2217_; 
lean_dec_ref(v_configDir_1879_);
lean_dec(v_val_1873_);
lean_dec_ref(v_leanOpts_1866_);
lean_dec(v_lakeOpts_1865_);
lean_dec_ref(v_configFile_1864_);
lean_dec_ref(v_pkgDir_1863_);
lean_dec(v_pkgName_1862_);
lean_dec(v_pkgIdx_1861_);
lean_dec_ref(v_lakeEnv_1859_);
v___x_2212_ = lean_io_error_to_string(v___y_1880_);
v___x_2213_ = 3;
v___x_2214_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2214_, 0, v___x_2212_);
lean_ctor_set_uint8(v___x_2214_, sizeof(void*)*1, v___x_2213_);
v___x_2215_ = lean_array_get_size(v_a_1853_);
v___x_2216_ = lean_array_push(v_a_1853_, v___x_2214_);
v___x_2217_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2217_, 0, v___x_2215_);
lean_ctor_set(v___x_2217_, 1, v___x_2216_);
return v___x_2217_;
}
}
else
{
lean_object* v___x_1869_; lean_object* v___x_1870_; lean_object* v___x_1871_; lean_object* v___x_1872_; 
lean_dec_ref(v_leanOpts_1866_);
lean_dec(v_lakeOpts_1865_);
lean_dec_ref(v_configFile_1864_);
lean_dec_ref(v_pkgDir_1863_);
lean_dec(v_pkgName_1862_);
lean_dec(v_pkgIdx_1861_);
lean_dec_ref(v_wsDir_1860_);
lean_dec_ref(v_lakeEnv_1859_);
v___x_1869_ = ((lean_object*)(l_Lake_importConfigFile___closed__1));
v___x_1870_ = lean_array_get_size(v_a_1853_);
v___x_1871_ = lean_array_push(v_a_1853_, v___x_1869_);
v___x_1872_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1872_, 0, v___x_1870_);
lean_ctor_set(v___x_1872_, 1, v___x_1871_);
return v___x_1872_;
}
v___jp_1855_:
{
lean_object* v___x_1858_; 
v___x_1858_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1858_, 0, v___y_1856_);
lean_ctor_set(v___x_1858_, 1, v_a_1857_);
return v___x_1858_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_importConfigFile___boxed(lean_object* v_cfg_2218_, lean_object* v_a_2219_, lean_object* v_a_2220_){
_start:
{
lean_object* v_res_2221_; 
v_res_2221_ = l_Lake_importConfigFile(v_cfg_2218_, v_a_2219_);
return v_res_2221_;
}
}
lean_object* runtime_initialize_Lake_Load_Config(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_IR_CompilerM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Frontend(uint8_t builtin);
lean_object* runtime_initialize_Lake_DSL_Extensions(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_JsonObject(uint8_t builtin);
lean_object* runtime_initialize_Init_System_Platform(uint8_t builtin);
lean_object* runtime_initialize_Lake_DSL_AttributesCore(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Load_Lean_Elab(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Lake_Load_Config(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_IR_CompilerM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Frontend(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_DSL_Extensions(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_JsonObject(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_System_Platform(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_DSL_AttributesCore(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_Load_Lean_Elab_0__Lake_initFn_00___x40_Lake_Load_Lean_Elab_851604885____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l___private_Lake_Load_Lean_Elab_0__Lake_importEnvCache = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lake_Load_Lean_Elab_0__Lake_importEnvCache);
lean_dec_ref(res);
l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts = _init_l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts();
lean_mark_persistent(l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Load_Lean_Elab(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lake_Load_Config(uint8_t builtin);
lean_object* initialize_Lean_Compiler_IR_CompilerM(uint8_t builtin);
lean_object* initialize_Lean_Elab_Frontend(uint8_t builtin);
lean_object* initialize_Lake_DSL_Extensions(uint8_t builtin);
lean_object* initialize_Lake_Util_JsonObject(uint8_t builtin);
lean_object* initialize_Init_System_Platform(uint8_t builtin);
lean_object* initialize_Lake_DSL_AttributesCore(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Load_Lean_Elab(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lake_Load_Config(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_IR_CompilerM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Frontend(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_DSL_Extensions(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_JsonObject(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_System_Platform(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_DSL_AttributesCore(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Load_Lean_Elab(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Load_Lean_Elab(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Load_Lean_Elab(builtin);
}
#ifdef __cplusplus
}
#endif
