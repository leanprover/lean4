// Lean compiler output
// Module: Lake.CLI.BuiltinLint
// Imports: public import Lean.Linter.EnvLinter public import Lean.Linter.PersistentLintLog import Lean.Elab.DocString.Builtin.Postponed import Lean.Linter.CodeQuality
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
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
uint8_t l_Lean_NameSet_contains(lean_object*, lean_object*);
lean_object* lean_mk_io_user_error(lean_object*);
lean_object* l_Lean_MessageData_toString(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_InternalExceptionId_getName(lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_Name_getRoot(lean_object*);
extern lean_object* l_Lean_instInhabitedFileMap_default;
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_Core_getMaxHeartbeats(lean_object*);
extern lean_object* l_Lean_firstFrontendMacroScope;
uint16_t l_Lean_OptionFlags_ofOptions(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
extern lean_object* l_Lean_NameSet_empty;
lean_object* lean_io_get_num_heartbeats();
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* lean_get_stdout();
lean_object* lean_io_error_to_string(lean_object*);
lean_object* lean_array_get_size(lean_object*);
struct lean_results_1 l_Lean_Linter_EnvLinter_formatLinterResults(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Environment_mainModule(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
extern lean_object* l_Lean_builtinDeclRanges;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
uint8_t l_Lean_isRecCore(lean_object*, lean_object*);
lean_object* l_Lean_Name_getPrefix(lean_object*);
extern lean_object* l_Lean_declRangeExt;
lean_object* l_Lean_MapDeclarationExtension_find_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_isAuxRecursor(lean_object*, lean_object*);
uint8_t l_Lean_isNoConfusion(lean_object*, lean_object*);
lean_object* lean_get_stderr();
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
extern lean_object* l_Lean_unknownIdentifierMessageTag;
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_Environment_allImportedModuleNames(lean_object*);
struct lean_results_1 l_Lean_SearchPath_findWithExt(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
double lean_float_of_nat(lean_object*);
struct lean_results_1 l_Lean_Linter_EnvLinter_lintCore(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Linter_EnvLinter_getEnvLinters(lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
extern lean_object* l_Lean_maxRecDepth;
struct lean_results_1 l_Lean_Linter_EnvLinter_getDeclsInPackage___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_inheritedTraceOptions;
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_Kernel_enableDiag(lean_object*, uint8_t);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint8_t l_Lean_Kernel_isDiagnosticsEnabled(lean_object*);
uint16_t lean_uint16_land(uint16_t, uint16_t);
uint8_t lean_uint16_dec_eq(uint16_t, uint16_t);
uint8_t l_Lean_Linter_isLinterEnabledByOptions(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Linter_CodeQuality_getPackageChecks(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Linter_CodeQuality_runPackageChecks(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_format(lean_object*, lean_object*);
extern lean_object* l_Std_Format_defWidth;
lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedPosition_default;
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_string_dec_lt(lean_object*, lean_object*);
uint32_t lean_string_utf8_get(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_string_utf8_next(lean_object*, lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Json_pretty(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_NameSet_insert(lean_object*, lean_object*);
extern lean_object* l_Lean_Linter_linterSetsExt;
extern lean_object* l_Lean_Linter_instInhabitedLinterSetsState_default;
lean_object* l_Lean_instInhabitedPersistentEnvExtensionState___redArg(lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
extern lean_object* l_Lean_linter_doc_deferred;
uint8_t l_Lean_Linter_getLinterValue(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Doc_DeferredCheck_run(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_getVersoModuleDoc_x3f(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Linter_getAllCodeQualityEntries(lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_SerialMessage_toString(lean_object*, uint8_t);
lean_object* l_Lean_Linter_getAllLints(lean_object*);
lean_object* lean_enable_initializer_execution();
struct lean_results_1 l_Lean_findOLean(lean_object*);
struct lean_results_1 l_Lean_readModuleData(lean_object*);
lean_object* lean_compacted_region_free(lean_object*);
struct lean_results_1 l_Lean_importModules(lean_object*, lean_object*, uint32_t, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, uint8_t);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
lean_object* l_Lean_LeanOptions_ofArray(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
uint64_t lean_string_hash(lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_string_utf8_extract(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l_String_Slice_toString(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_String_intercalate(lean_object*, lean_object*);
struct lean_results_1 l_IO_FS_writeFile(lean_object*, lean_object*);
struct lean_results_1 l_IO_FS_readFile(lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* l_String_Slice_subslice_x21(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Linter_CodeQuality_instToJsonEntry_toJson(lean_object*);
lean_object* lean_array_uset_exclusive_no_dec(lean_object*, size_t, lean_object*);
struct lean_results_1 l_Lean_getSrcSearchPath();
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_Mode_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_Mode_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_Mode_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_Mode_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_Mode_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_Mode_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_Mode_report_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_Mode_report_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_Mode_report_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_Mode_report_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_Mode_recordExceptions_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_Mode_recordExceptions_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_Mode_recordExceptions_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_Mode_recordExceptions_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_Mode_codeQuality_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_Mode_codeQuality_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_Mode_codeQuality_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_Mode_codeQuality_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_BuiltinLint_instBEqMode_beq(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_instBEqMode_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_BuiltinLint_instBEqMode___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_BuiltinLint_instBEqMode_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_BuiltinLint_instBEqMode___closed__0 = (const lean_object*)&l_Lake_BuiltinLint_instBEqMode___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_BuiltinLint_instBEqMode = (const lean_object*)&l_Lake_BuiltinLint_instBEqMode___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_BuiltinLint_leanOptOverrides_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "weak"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_BuiltinLint_leanOptOverrides_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_BuiltinLint_leanOptOverrides_spec__1___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_BuiltinLint_leanOptOverrides_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_BuiltinLint_leanOptOverrides_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(63, 5, 49, 232, 223, 147, 119, 138)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_BuiltinLint_leanOptOverrides_spec__1___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_BuiltinLint_leanOptOverrides_spec__1___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_BuiltinLint_leanOptOverrides_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_BuiltinLint_leanOptOverrides_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_BuiltinLint_leanOptOverrides_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_BuiltinLint_leanOptOverrides_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lake_BuiltinLint_leanOptOverrides_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lake_BuiltinLint_leanOptOverrides_spec__0_spec__0___boxed(lean_object*, lean_object*);
static const lean_array_object l_Lake_BuiltinLint_leanOptOverrides___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_BuiltinLint_leanOptOverrides___closed__0 = (const lean_object*)&l_Lake_BuiltinLint_leanOptOverrides___closed__0_value;
static const lean_string_object l_Lake_BuiltinLint_leanOptOverrides___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "internal"};
static const lean_object* l_Lake_BuiltinLint_leanOptOverrides___closed__1 = (const lean_object*)&l_Lake_BuiltinLint_leanOptOverrides___closed__1_value;
static const lean_string_object l_Lake_BuiltinLint_leanOptOverrides___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "cmdlineSnapshots"};
static const lean_object* l_Lake_BuiltinLint_leanOptOverrides___closed__2 = (const lean_object*)&l_Lake_BuiltinLint_leanOptOverrides___closed__2_value;
static const lean_ctor_object l_Lake_BuiltinLint_leanOptOverrides___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_BuiltinLint_leanOptOverrides___closed__1_value),LEAN_SCALAR_PTR_LITERAL(177, 49, 45, 44, 152, 148, 209, 41)}};
static const lean_ctor_object l_Lake_BuiltinLint_leanOptOverrides___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_BuiltinLint_leanOptOverrides___closed__3_value_aux_0),((lean_object*)&l_Lake_BuiltinLint_leanOptOverrides___closed__2_value),LEAN_SCALAR_PTR_LITERAL(129, 168, 39, 157, 17, 55, 119, 69)}};
static const lean_object* l_Lake_BuiltinLint_leanOptOverrides___closed__3 = (const lean_object*)&l_Lake_BuiltinLint_leanOptOverrides___closed__3_value;
static const lean_ctor_object l_Lake_BuiltinLint_leanOptOverrides___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 1}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lake_BuiltinLint_leanOptOverrides___closed__4 = (const lean_object*)&l_Lake_BuiltinLint_leanOptOverrides___closed__4_value;
static const lean_ctor_object l_Lake_BuiltinLint_leanOptOverrides___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_BuiltinLint_leanOptOverrides___closed__3_value),((lean_object*)&l_Lake_BuiltinLint_leanOptOverrides___closed__4_value)}};
static const lean_object* l_Lake_BuiltinLint_leanOptOverrides___closed__5 = (const lean_object*)&l_Lake_BuiltinLint_leanOptOverrides___closed__5_value;
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_leanOptOverrides(lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_leanOptOverrides___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lake_BuiltinLint_leanOptOverrides_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lake_BuiltinLint_leanOptOverrides_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lake_BuiltinLint_instInhabitedExceptionRecord_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lake_BuiltinLint_instInhabitedExceptionRecord_default___closed__0 = (const lean_object*)&l_Lake_BuiltinLint_instInhabitedExceptionRecord_default___closed__0_value;
static lean_once_cell_t l_Lake_BuiltinLint_instInhabitedExceptionRecord_default___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_BuiltinLint_instInhabitedExceptionRecord_default___closed__1;
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_instInhabitedExceptionRecord_default;
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_instInhabitedExceptionRecord;
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_LintingOutcome_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_LintingOutcome_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_LintingOutcome_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_LintingOutcome_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_LintingOutcome_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_LintingOutcome_reported_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_LintingOutcome_reported_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_LintingOutcome_recorded_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_LintingOutcome_recorded_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_LintingOutcome_codeQualityChecks_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_LintingOutcome_codeQualityChecks_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_DeferredCheckOutcome_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_DeferredCheckOutcome_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_DeferredCheckOutcome_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_DeferredCheckOutcome_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_DeferredCheckOutcome_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_DeferredCheckOutcome_reported_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_DeferredCheckOutcome_reported_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_DeferredCheckOutcome_recorded_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_DeferredCheckOutcome_recorded_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectTextLints_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectTextLints_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectTextLints___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectTextLints___closed__0 = (const lean_object*)&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectTextLints___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectTextLints(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectTextLints___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectRecordedCodeQuality_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectRecordedCodeQuality_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectRecordedCodeQuality_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectRecordedCodeQuality_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectRecordedCodeQuality_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectRecordedCodeQuality_spec__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectRecordedCodeQuality_spec__2___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectRecordedCodeQuality_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectRecordedCodeQuality_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectRecordedCodeQuality___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectRecordedCodeQuality___closed__0 = (const lean_object*)&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectRecordedCodeQuality___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectRecordedCodeQuality(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectRecordedCodeQuality___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_getIsModule(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_getIsModule___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordedMarker___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = "-- recorded by `lake lint --record-exceptions`"};
static const lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordedMarker___closed__0 = (const lean_object*)&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordedMarker___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordedMarker = (const lean_object*)&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordedMarker___closed__0_value;
LEAN_EXPORT uint8_t l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_isIndentChar(uint32_t);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_isIndentChar___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_takeWhileAux___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_leadingWhitespace_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_takeWhileAux___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_leadingWhitespace_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_leadingWhitespace(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_leadingWhitespace___boxed(lean_object*);
static const lean_ctor_object l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__7___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__7___redArg___closed__0 = (const lean_object*)&l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__7___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__7___redArg();
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__7___redArg___boxed(lean_object*);
static lean_once_cell_t l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__7___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__7___closed__0;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__7(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__7___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__19(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__19___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__20(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_eprint___at___00IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17_spec__27(lean_object*);
LEAN_EXPORT lean_object* l_IO_eprint___at___00IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17_spec__27___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17(lean_object*);
LEAN_EXPORT lean_object* l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__15(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__15___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__16(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__9(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__12_spec__15_spec__33___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__12_spec__15___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__12___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__11___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__11___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__13___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__4_spec__9(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__4_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3_spec__7___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__6___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__6___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__6(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_print___at___00IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13_spec__22(lean_object*);
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13_spec__22___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13(lean_object*);
LEAN_EXPORT lean_object* l_IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__12___lam__0(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__12___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__10___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "set_option "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__10___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__10___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__10___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = " false in "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__10___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__10___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__10(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg___lam__0(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__12(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " in "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__3;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__4;
static const lean_array_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__5_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "recording "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__6 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__6_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = " exception"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__7 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__7_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "s"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__8 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__8_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "warning: could not read `"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__9 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__9_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "`; skipping its "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__10 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__10_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = " exception(s)"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__11 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__11_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__3_spec__5_spec__26___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__3_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__2___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles___closed__0;
static lean_once_cell_t l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3_spec__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__11(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__11___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__12(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__13(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__12_spec__15(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__3_spec__5_spec__26(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__12_spec__15_spec__33(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isRec___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isRec___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isRec___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isRec___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_describeSite___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "the docstring of `"};
static const lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_describeSite___closed__0 = (const lean_object*)&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_describeSite___closed__0_value;
static const lean_string_object l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_describeSite___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_describeSite___closed__1 = (const lean_object*)&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_describeSite___closed__1_value;
static const lean_string_object l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_describeSite___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "module docstring #"};
static const lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_describeSite___closed__2 = (const lean_object*)&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_describeSite___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_describeSite(lean_object*);
static lean_once_cell_t l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___lam__1(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "warning: could not determine the position of "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = " in `"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "`; cannot record a `"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__2_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "` exception"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__3_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__4_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "warning: could not locate source file for `"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__5_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "` to record a `"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__6 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "error: in module `"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "`, in "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ": "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg___closed__2_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = ": error: in "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg___closed__3_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " ("};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg___closed__4_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg___closed__5_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "internal exception "};
static const lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__0 = (const lean_object*)&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__0_value;
static const lean_string_object l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "internal exception #"};
static const lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__1 = (const lean_object*)&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__1_value;
static const lean_string_object l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = " (unknown)"};
static const lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__2 = (const lean_object*)&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__2_value;
static const lean_closure_object l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__3 = (const lean_object*)&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__3_value;
static const lean_array_object l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__4 = (const lean_object*)&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__4_value;
static lean_once_cell_t l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__5;
static lean_once_cell_t l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static uint16_t l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__6;
static lean_once_cell_t l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__7;
static const lean_string_object l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "_uniq"};
static const lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__8 = (const lean_object*)&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__8_value;
static const lean_ctor_object l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__8_value),LEAN_SCALAR_PTR_LITERAL(237, 141, 162, 170, 202, 74, 55, 55)}};
static const lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__9 = (const lean_object*)&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__9_value;
static const lean_ctor_object l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__9_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__10 = (const lean_object*)&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__10_value;
static const lean_ctor_object l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__11 = (const lean_object*)&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__11_value;
static lean_once_cell_t l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__12;
static lean_once_cell_t l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__13;
static lean_once_cell_t l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__14;
static lean_once_cell_t l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__15;
static lean_once_cell_t l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__16;
static lean_once_cell_t l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__17;
static lean_once_cell_t l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__18;
static lean_once_cell_t l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__19;
static lean_once_cell_t l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__20;
static lean_once_cell_t l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static uint16_t l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__21;
static lean_once_cell_t l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__22;
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__9_spec__9___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__9_spec__9___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__9_spec__9___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__9_spec__9(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__9_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__9(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__4(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__8(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 57, .m_capacity = 57, .m_length = 56, .m_data = "warning: could not determine the command position of a `"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__2___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "` text-linter warning in `"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__2___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__2___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "`; skipping its exception"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__2___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__2___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__2(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "` to record its text-linter exceptions"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__7___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__7___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__7(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__5(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "-- Text linter diagnostics in "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__6___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__6___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__6___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__6___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__6___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__6(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__4_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters___closed__0 = (const lean_object*)&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___lam__0(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__0 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__0_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__1;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__2 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__2_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__3;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__4 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__4_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__5;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__6 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__6_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__7;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__8 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__8_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__9;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__10 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__10_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__11;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__12 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__12_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__13;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__14 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__14_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__15;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__16 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__16_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__17;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__18 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__18_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__19;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__20 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__20_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__21;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___closed__1;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "warning: no declaration range for `"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__3(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__4(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__10(uint8_t, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__7(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__8___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__9(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "-- Environment linting passed for "};
static const lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__0 = (const lean_object*)&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__0_value;
static const lean_string_object l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__1 = (const lean_object*)&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__1_value;
static const lean_string_object l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "in "};
static const lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__2 = (const lean_object*)&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__2_value;
static const lean_string_object l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "-- No environment linters were run for "};
static const lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__3 = (const lean_object*)&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__3_value;
static const lean_ctor_object l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__4 = (const lean_object*)&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__4_value;
static lean_once_cell_t l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__5;
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__1___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_run_unsafe__1();
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_run_unsafe__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_run_unsafe__4(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_run_unsafe__4___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Options_set___at___00Lake_BuiltinLint_run_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Options_set___at___00Lake_BuiltinLint_run_spec__0___closed__0 = (const lean_object*)&l_Lean_Options_set___at___00Lake_BuiltinLint_run_spec__0___closed__0_value;
static const lean_ctor_object l_Lean_Options_set___at___00Lake_BuiltinLint_run_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Options_set___at___00Lake_BuiltinLint_run_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Options_set___at___00Lake_BuiltinLint_run_spec__0___closed__1 = (const lean_object*)&l_Lean_Options_set___at___00Lake_BuiltinLint_run_spec__0___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lake_BuiltinLint_run_spec__0(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lake_BuiltinLint_run_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_println___at___00Lake_BuiltinLint_run_spec__4(lean_object*);
LEAN_EXPORT lean_object* l_IO_println___at___00Lake_BuiltinLint_run_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__5(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_BuiltinLint_run_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_BuiltinLint_run_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_BuiltinLint_run_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_BuiltinLint_run_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__3___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__3___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Linter"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__3___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__3___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "EnvLinter"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__3___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__3___closed__2_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__3___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__3___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__3___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__3___closed__3_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__3___closed__1_value),LEAN_SCALAR_PTR_LITERAL(200, 24, 215, 162, 183, 90, 3, 112)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__3___closed__3_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__3___closed__2_value),LEAN_SCALAR_PTR_LITERAL(251, 76, 236, 169, 217, 120, 18, 80)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__3___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__3___closed__3_value;
static const lean_array_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__3___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__3___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lake_BuiltinLint_run___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_BuiltinLint_run___closed__0;
static lean_once_cell_t l_Lake_BuiltinLint_run___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_BuiltinLint_run___closed__1;
static lean_once_cell_t l_Lake_BuiltinLint_run___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_BuiltinLint_run___closed__2;
static const lean_string_object l_Lake_BuiltinLint_run___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 52, .m_capacity = 52, .m_length = 51, .m_data = "lake lint: no modules specified for builtin linting"};
static const lean_object* l_Lake_BuiltinLint_run___closed__3 = (const lean_object*)&l_Lake_BuiltinLint_run___closed__3_value;
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_run___boxed__const__1;
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_run___boxed__const__2;
LEAN_EXPORT struct lean_results_1 l_Lake_BuiltinLint_run(lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_run___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_Mode_ctorIdx___impl(uint8_t v_x_1_){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = lean_box(v_x_1_);
v___x_3_ = lean_obj_tag_nat(v___x_2_);
lean_dec(v___x_2_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_Mode_ctorIdx___impl___boxed(lean_object* v_x_4_){
_start:
{
uint8_t v_x_4__boxed_5_; lean_object* v_res_6_; 
v_x_4__boxed_5_ = lean_unbox(v_x_4_);
v_res_6_ = l_Lake_BuiltinLint_Mode_ctorIdx___impl(v_x_4__boxed_5_);
return v_res_6_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_Mode_ctorElim___redArg(lean_object* v_k_7_){
_start:
{
lean_inc(v_k_7_);
return v_k_7_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_Mode_ctorElim___redArg___boxed(lean_object* v_k_8_){
_start:
{
lean_object* v_res_9_; 
v_res_9_ = l_Lake_BuiltinLint_Mode_ctorElim___redArg(v_k_8_);
lean_dec(v_k_8_);
return v_res_9_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_Mode_ctorElim(lean_object* v_motive_10_, lean_object* v_ctorIdx_11_, uint8_t v_t_12_, lean_object* v_h_13_, lean_object* v_k_14_){
_start:
{
lean_inc(v_k_14_);
return v_k_14_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_Mode_ctorElim___boxed(lean_object* v_motive_15_, lean_object* v_ctorIdx_16_, lean_object* v_t_17_, lean_object* v_h_18_, lean_object* v_k_19_){
_start:
{
uint8_t v_t_boxed_20_; lean_object* v_res_21_; 
v_t_boxed_20_ = lean_unbox(v_t_17_);
v_res_21_ = l_Lake_BuiltinLint_Mode_ctorElim(v_motive_15_, v_ctorIdx_16_, v_t_boxed_20_, v_h_18_, v_k_19_);
lean_dec(v_k_19_);
lean_dec(v_ctorIdx_16_);
return v_res_21_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_Mode_report_elim___redArg(lean_object* v_report_22_){
_start:
{
lean_inc(v_report_22_);
return v_report_22_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_Mode_report_elim___redArg___boxed(lean_object* v_report_23_){
_start:
{
lean_object* v_res_24_; 
v_res_24_ = l_Lake_BuiltinLint_Mode_report_elim___redArg(v_report_23_);
lean_dec(v_report_23_);
return v_res_24_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_Mode_report_elim(lean_object* v_motive_25_, uint8_t v_t_26_, lean_object* v_h_27_, lean_object* v_report_28_){
_start:
{
lean_inc(v_report_28_);
return v_report_28_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_Mode_report_elim___boxed(lean_object* v_motive_29_, lean_object* v_t_30_, lean_object* v_h_31_, lean_object* v_report_32_){
_start:
{
uint8_t v_t_boxed_33_; lean_object* v_res_34_; 
v_t_boxed_33_ = lean_unbox(v_t_30_);
v_res_34_ = l_Lake_BuiltinLint_Mode_report_elim(v_motive_29_, v_t_boxed_33_, v_h_31_, v_report_32_);
lean_dec(v_report_32_);
return v_res_34_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_Mode_recordExceptions_elim___redArg(lean_object* v_recordExceptions_35_){
_start:
{
lean_inc(v_recordExceptions_35_);
return v_recordExceptions_35_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_Mode_recordExceptions_elim___redArg___boxed(lean_object* v_recordExceptions_36_){
_start:
{
lean_object* v_res_37_; 
v_res_37_ = l_Lake_BuiltinLint_Mode_recordExceptions_elim___redArg(v_recordExceptions_36_);
lean_dec(v_recordExceptions_36_);
return v_res_37_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_Mode_recordExceptions_elim(lean_object* v_motive_38_, uint8_t v_t_39_, lean_object* v_h_40_, lean_object* v_recordExceptions_41_){
_start:
{
lean_inc(v_recordExceptions_41_);
return v_recordExceptions_41_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_Mode_recordExceptions_elim___boxed(lean_object* v_motive_42_, lean_object* v_t_43_, lean_object* v_h_44_, lean_object* v_recordExceptions_45_){
_start:
{
uint8_t v_t_boxed_46_; lean_object* v_res_47_; 
v_t_boxed_46_ = lean_unbox(v_t_43_);
v_res_47_ = l_Lake_BuiltinLint_Mode_recordExceptions_elim(v_motive_42_, v_t_boxed_46_, v_h_44_, v_recordExceptions_45_);
lean_dec(v_recordExceptions_45_);
return v_res_47_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_Mode_codeQuality_elim___redArg(lean_object* v_codeQuality_48_){
_start:
{
lean_inc(v_codeQuality_48_);
return v_codeQuality_48_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_Mode_codeQuality_elim___redArg___boxed(lean_object* v_codeQuality_49_){
_start:
{
lean_object* v_res_50_; 
v_res_50_ = l_Lake_BuiltinLint_Mode_codeQuality_elim___redArg(v_codeQuality_49_);
lean_dec(v_codeQuality_49_);
return v_res_50_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_Mode_codeQuality_elim(lean_object* v_motive_51_, uint8_t v_t_52_, lean_object* v_h_53_, lean_object* v_codeQuality_54_){
_start:
{
lean_inc(v_codeQuality_54_);
return v_codeQuality_54_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_Mode_codeQuality_elim___boxed(lean_object* v_motive_55_, lean_object* v_t_56_, lean_object* v_h_57_, lean_object* v_codeQuality_58_){
_start:
{
uint8_t v_t_boxed_59_; lean_object* v_res_60_; 
v_t_boxed_59_ = lean_unbox(v_t_56_);
v_res_60_ = l_Lake_BuiltinLint_Mode_codeQuality_elim(v_motive_55_, v_t_boxed_59_, v_h_57_, v_codeQuality_58_);
lean_dec(v_codeQuality_58_);
return v_res_60_;
}
}
LEAN_EXPORT uint8_t l_Lake_BuiltinLint_instBEqMode_beq(uint8_t v_x_61_, uint8_t v_y_62_){
_start:
{
lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; uint8_t v___x_67_; 
v___x_63_ = lean_box(v_x_61_);
v___x_64_ = lean_obj_tag_nat(v___x_63_);
lean_dec(v___x_63_);
v___x_65_ = lean_box(v_y_62_);
v___x_66_ = lean_obj_tag_nat(v___x_65_);
lean_dec(v___x_65_);
v___x_67_ = lean_nat_dec_eq(v___x_64_, v___x_66_);
return v___x_67_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_instBEqMode_beq___boxed(lean_object* v_x_68_, lean_object* v_y_69_){
_start:
{
uint8_t v_x_24__boxed_70_; uint8_t v_y_25__boxed_71_; uint8_t v_res_72_; lean_object* v_r_73_; 
v_x_24__boxed_70_ = lean_unbox(v_x_68_);
v_y_25__boxed_71_ = lean_unbox(v_y_69_);
v_res_72_ = l_Lake_BuiltinLint_instBEqMode_beq(v_x_24__boxed_70_, v_y_25__boxed_71_);
v_r_73_ = lean_box(v_res_72_);
return v_r_73_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_BuiltinLint_leanOptOverrides_spec__1(size_t v_sz_79_, size_t v_i_80_, lean_object* v_bs_81_){
_start:
{
uint8_t v___x_82_; 
v___x_82_ = lean_usize_dec_lt(v_i_80_, v_sz_79_);
if (v___x_82_ == 0)
{
return v_bs_81_;
}
else
{
lean_object* v_v_83_; lean_object* v_fst_84_; lean_object* v_snd_85_; lean_object* v___x_87_; uint8_t v_isShared_88_; uint8_t v_isSharedCheck_102_; 
v_v_83_ = lean_array_uget(v_bs_81_, v_i_80_);
v_fst_84_ = lean_ctor_get(v_v_83_, 0);
v_snd_85_ = lean_ctor_get(v_v_83_, 1);
v_isSharedCheck_102_ = !lean_is_exclusive(v_v_83_);
if (v_isSharedCheck_102_ == 0)
{
v___x_87_ = v_v_83_;
v_isShared_88_ = v_isSharedCheck_102_;
goto v_resetjp_86_;
}
else
{
lean_inc(v_snd_85_);
lean_inc(v_fst_84_);
lean_dec(v_v_83_);
v___x_87_ = lean_box(0);
v_isShared_88_ = v_isSharedCheck_102_;
goto v_resetjp_86_;
}
v_resetjp_86_:
{
lean_object* v___x_89_; lean_object* v_bs_x27_90_; lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; uint8_t v___x_94_; lean_object* v___x_96_; 
v___x_89_ = lean_unsigned_to_nat(0u);
v_bs_x27_90_ = lean_array_uset(v_bs_81_, v_i_80_, v___x_89_);
v___x_91_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_BuiltinLint_leanOptOverrides_spec__1___closed__1));
v___x_92_ = l_Lean_Name_append(v___x_91_, v_fst_84_);
v___x_93_ = lean_alloc_ctor(1, 0, 1);
v___x_94_ = lean_unbox(v_snd_85_);
lean_dec(v_snd_85_);
lean_ctor_set_uint8(v___x_93_, 0, v___x_94_);
if (v_isShared_88_ == 0)
{
lean_ctor_set(v___x_87_, 1, v___x_93_);
lean_ctor_set(v___x_87_, 0, v___x_92_);
v___x_96_ = v___x_87_;
goto v_reusejp_95_;
}
else
{
lean_object* v_reuseFailAlloc_101_; 
v_reuseFailAlloc_101_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_101_, 0, v___x_92_);
lean_ctor_set(v_reuseFailAlloc_101_, 1, v___x_93_);
v___x_96_ = v_reuseFailAlloc_101_;
goto v_reusejp_95_;
}
v_reusejp_95_:
{
size_t v___x_97_; size_t v___x_98_; lean_object* v___x_99_; 
v___x_97_ = ((size_t)1ULL);
v___x_98_ = lean_usize_add(v_i_80_, v___x_97_);
v___x_99_ = lean_array_uset(v_bs_x27_90_, v_i_80_, v___x_96_);
v_i_80_ = v___x_98_;
v_bs_81_ = v___x_99_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_BuiltinLint_leanOptOverrides_spec__1___boxed(lean_object* v_sz_103_, lean_object* v_i_104_, lean_object* v_bs_105_){
_start:
{
size_t v_sz_boxed_106_; size_t v_i_boxed_107_; lean_object* v_res_108_; 
v_sz_boxed_106_ = lean_unbox_usize(v_sz_103_);
lean_dec(v_sz_103_);
v_i_boxed_107_ = lean_unbox_usize(v_i_104_);
lean_dec(v_i_104_);
v_res_108_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_BuiltinLint_leanOptOverrides_spec__1(v_sz_boxed_106_, v_i_boxed_107_, v_bs_105_);
return v_res_108_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_BuiltinLint_leanOptOverrides_spec__2(lean_object* v_as_109_, size_t v_i_110_, size_t v_stop_111_, lean_object* v_b_112_){
_start:
{
uint8_t v___x_113_; 
v___x_113_ = lean_usize_dec_eq(v_i_110_, v_stop_111_);
if (v___x_113_ == 0)
{
lean_object* v___x_114_; lean_object* v_fst_115_; lean_object* v_snd_116_; lean_object* v___x_117_; size_t v___x_118_; size_t v___x_119_; 
v___x_114_ = lean_array_uget_borrowed(v_as_109_, v_i_110_);
v_fst_115_ = lean_ctor_get(v___x_114_, 0);
v_snd_116_ = lean_ctor_get(v___x_114_, 1);
lean_inc(v_snd_116_);
lean_inc(v_fst_115_);
v___x_117_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_fst_115_, v_snd_116_, v_b_112_);
v___x_118_ = ((size_t)1ULL);
v___x_119_ = lean_usize_add(v_i_110_, v___x_118_);
v_i_110_ = v___x_119_;
v_b_112_ = v___x_117_;
goto _start;
}
else
{
return v_b_112_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_BuiltinLint_leanOptOverrides_spec__2___boxed(lean_object* v_as_121_, lean_object* v_i_122_, lean_object* v_stop_123_, lean_object* v_b_124_){
_start:
{
size_t v_i_boxed_125_; size_t v_stop_boxed_126_; lean_object* v_res_127_; 
v_i_boxed_125_ = lean_unbox_usize(v_i_122_);
lean_dec(v_i_122_);
v_stop_boxed_126_ = lean_unbox_usize(v_stop_123_);
lean_dec(v_stop_123_);
v_res_127_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_BuiltinLint_leanOptOverrides_spec__2(v_as_121_, v_i_boxed_125_, v_stop_boxed_126_, v_b_124_);
lean_dec_ref(v_as_121_);
return v_res_127_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lake_BuiltinLint_leanOptOverrides_spec__0_spec__0(lean_object* v_init_128_, lean_object* v_x_129_){
_start:
{
if (!lean_is_scalar(v_x_129_))
{
lean_object* v_k_130_; lean_object* v_v_131_; lean_object* v_l_132_; lean_object* v_r_133_; lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___x_136_; 
v_k_130_ = lean_ctor_get(v_x_129_, 1);
v_v_131_ = lean_ctor_get(v_x_129_, 2);
v_l_132_ = lean_ctor_get(v_x_129_, 3);
v_r_133_ = lean_ctor_get(v_x_129_, 4);
v___x_134_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lake_BuiltinLint_leanOptOverrides_spec__0_spec__0(v_init_128_, v_l_132_);
lean_inc(v_v_131_);
lean_inc(v_k_130_);
v___x_135_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_135_, 0, v_k_130_);
lean_ctor_set(v___x_135_, 1, v_v_131_);
v___x_136_ = lean_array_push(v___x_134_, v___x_135_);
v_init_128_ = v___x_136_;
v_x_129_ = v_r_133_;
goto _start;
}
else
{
return v_init_128_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lake_BuiltinLint_leanOptOverrides_spec__0_spec__0___boxed(lean_object* v_init_138_, lean_object* v_x_139_){
_start:
{
lean_object* v_res_140_; 
v_res_140_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lake_BuiltinLint_leanOptOverrides_spec__0_spec__0(v_init_138_, v_x_139_);
lean_dec(v_x_139_);
return v_res_140_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_leanOptOverrides(lean_object* v_args_153_){
_start:
{
lean_object* v_linterOverrides_154_; uint8_t v_mode_155_; lean_object* v___y_157_; lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_171_; uint8_t v___x_172_; 
v_linterOverrides_154_ = lean_ctor_get(v_args_153_, 0);
v_mode_155_ = lean_ctor_get_uint8(v_args_153_, sizeof(void*)*4 + 1);
v___x_169_ = lean_box(1);
v___x_170_ = lean_unsigned_to_nat(0u);
v___x_171_ = lean_array_get_size(v_linterOverrides_154_);
v___x_172_ = lean_nat_dec_lt(v___x_170_, v___x_171_);
if (v___x_172_ == 0)
{
v___y_157_ = v___x_169_;
goto v___jp_156_;
}
else
{
size_t v___x_173_; size_t v___x_174_; lean_object* v___x_175_; 
v___x_173_ = ((size_t)0ULL);
v___x_174_ = lean_usize_of_nat(v___x_171_);
v___x_175_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_BuiltinLint_leanOptOverrides_spec__2(v_linterOverrides_154_, v___x_173_, v___x_174_, v___x_169_);
v___y_157_ = v___x_175_;
goto v___jp_156_;
}
v___jp_156_:
{
lean_object* v___x_158_; lean_object* v___x_159_; size_t v_sz_160_; size_t v___x_161_; lean_object* v_base_162_; uint8_t v___x_163_; uint8_t v___x_164_; 
v___x_158_ = ((lean_object*)(l_Lake_BuiltinLint_leanOptOverrides___closed__0));
v___x_159_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lake_BuiltinLint_leanOptOverrides_spec__0_spec__0(v___x_158_, v___y_157_);
lean_dec(v___y_157_);
v_sz_160_ = lean_array_size(v___x_159_);
v___x_161_ = ((size_t)0ULL);
v_base_162_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_BuiltinLint_leanOptOverrides_spec__1(v_sz_160_, v___x_161_, v___x_159_);
v___x_163_ = 1;
v___x_164_ = l_Lake_BuiltinLint_instBEqMode_beq(v_mode_155_, v___x_163_);
if (v___x_164_ == 0)
{
lean_object* v___x_165_; 
v___x_165_ = l_Lean_LeanOptions_ofArray(v_base_162_);
lean_dec_ref(v_base_162_);
return v___x_165_;
}
else
{
lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; 
v___x_166_ = ((lean_object*)(l_Lake_BuiltinLint_leanOptOverrides___closed__5));
v___x_167_ = lean_array_push(v_base_162_, v___x_166_);
v___x_168_ = l_Lean_LeanOptions_ofArray(v___x_167_);
lean_dec_ref(v___x_167_);
return v___x_168_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_leanOptOverrides___boxed(lean_object* v_args_176_){
_start:
{
lean_object* v_res_177_; 
v_res_177_ = l_Lake_BuiltinLint_leanOptOverrides(v_args_176_);
lean_dec_ref(v_args_176_);
return v_res_177_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lake_BuiltinLint_leanOptOverrides_spec__0(lean_object* v_init_178_, lean_object* v_t_179_){
_start:
{
lean_object* v___x_180_; 
v___x_180_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lake_BuiltinLint_leanOptOverrides_spec__0_spec__0(v_init_178_, v_t_179_);
return v___x_180_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lake_BuiltinLint_leanOptOverrides_spec__0___boxed(lean_object* v_init_181_, lean_object* v_t_182_){
_start:
{
lean_object* v_res_183_; 
v_res_183_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00Lake_BuiltinLint_leanOptOverrides_spec__0(v_init_181_, v_t_182_);
lean_dec(v_t_182_);
return v_res_183_;
}
}
static lean_object* _init_l_Lake_BuiltinLint_instInhabitedExceptionRecord_default___closed__1(void){
_start:
{
lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; 
v___x_185_ = lean_box(0);
v___x_186_ = l_Lean_instInhabitedPosition_default;
v___x_187_ = ((lean_object*)(l_Lake_BuiltinLint_instInhabitedExceptionRecord_default___closed__0));
v___x_188_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_188_, 0, v___x_187_);
lean_ctor_set(v___x_188_, 1, v___x_186_);
lean_ctor_set(v___x_188_, 2, v___x_185_);
return v___x_188_;
}
}
static lean_object* _init_l_Lake_BuiltinLint_instInhabitedExceptionRecord_default(void){
_start:
{
lean_object* v___x_189_; 
v___x_189_ = lean_obj_once(&l_Lake_BuiltinLint_instInhabitedExceptionRecord_default___closed__1, &l_Lake_BuiltinLint_instInhabitedExceptionRecord_default___closed__1_once, _init_l_Lake_BuiltinLint_instInhabitedExceptionRecord_default___closed__1);
return v___x_189_;
}
}
static lean_object* _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_instInhabitedExceptionRecord(void){
_start:
{
lean_object* v___x_190_; 
v___x_190_ = l_Lake_BuiltinLint_instInhabitedExceptionRecord_default;
return v___x_190_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_LintingOutcome_ctorIdx___impl(lean_object* v_x_191_){
_start:
{
lean_object* v___x_192_; 
v___x_192_ = lean_obj_tag_nat(v_x_191_);
return v___x_192_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_LintingOutcome_ctorIdx___impl___boxed(lean_object* v_x_193_){
_start:
{
lean_object* v_res_194_; 
v_res_194_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_LintingOutcome_ctorIdx___impl(v_x_193_);
lean_dec_ref(v_x_193_);
return v_res_194_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_LintingOutcome_ctorElim___redArg(lean_object* v_t_195_, lean_object* v_k_196_){
_start:
{
switch(lean_ptr_tag(v_t_195_))
{
case 0:
{
uint8_t v_failed_197_; lean_object* v___x_198_; lean_object* v___x_199_; 
v_failed_197_ = lean_ctor_get_uint8(v_t_195_, 0);
lean_dec_ref_known(v_t_195_, 0);
v___x_198_ = lean_box(v_failed_197_);
v___x_199_ = lean_apply_1(v_k_196_, v___x_198_);
return v___x_199_;
}
case 1:
{
lean_object* v_records_200_; uint8_t v_unlocated_201_; lean_object* v___x_202_; lean_object* v___x_203_; 
v_records_200_ = lean_ctor_get(v_t_195_, 0);
lean_inc_ref(v_records_200_);
v_unlocated_201_ = lean_ctor_get_uint8(v_t_195_, sizeof(void*)*1);
lean_dec_ref_known(v_t_195_, 1);
v___x_202_ = lean_box(v_unlocated_201_);
v___x_203_ = lean_apply_2(v_k_196_, v_records_200_, v___x_202_);
return v___x_203_;
}
case 2:
{
lean_object* v_entries_204_; lean_object* v___x_205_; 
v_entries_204_ = lean_ctor_get(v_t_195_, 0);
lean_inc_ref(v_entries_204_);
lean_dec_ref_known(v_t_195_, 1);
v___x_205_ = lean_apply_1(v_k_196_, v_entries_204_);
return v___x_205_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_LintingOutcome_ctorElim(lean_object* v_motive_206_, lean_object* v_ctorIdx_207_, lean_object* v_t_208_, lean_object* v_h_209_, lean_object* v_k_210_){
_start:
{
lean_object* v___x_211_; 
v___x_211_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_LintingOutcome_ctorElim___redArg(v_t_208_, v_k_210_);
return v___x_211_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_LintingOutcome_ctorElim___boxed(lean_object* v_motive_212_, lean_object* v_ctorIdx_213_, lean_object* v_t_214_, lean_object* v_h_215_, lean_object* v_k_216_){
_start:
{
lean_object* v_res_217_; 
v_res_217_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_LintingOutcome_ctorElim(v_motive_212_, v_ctorIdx_213_, v_t_214_, v_h_215_, v_k_216_);
lean_dec(v_ctorIdx_213_);
return v_res_217_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_LintingOutcome_reported_elim___redArg(lean_object* v_t_218_, lean_object* v_reported_219_){
_start:
{
lean_object* v___x_220_; 
v___x_220_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_LintingOutcome_ctorElim___redArg(v_t_218_, v_reported_219_);
return v___x_220_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_LintingOutcome_reported_elim(lean_object* v_motive_221_, lean_object* v_t_222_, lean_object* v_h_223_, lean_object* v_reported_224_){
_start:
{
lean_object* v___x_225_; 
v___x_225_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_LintingOutcome_ctorElim___redArg(v_t_222_, v_reported_224_);
return v___x_225_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_LintingOutcome_recorded_elim___redArg(lean_object* v_t_226_, lean_object* v_recorded_227_){
_start:
{
lean_object* v___x_228_; 
v___x_228_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_LintingOutcome_ctorElim___redArg(v_t_226_, v_recorded_227_);
return v___x_228_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_LintingOutcome_recorded_elim(lean_object* v_motive_229_, lean_object* v_t_230_, lean_object* v_h_231_, lean_object* v_recorded_232_){
_start:
{
lean_object* v___x_233_; 
v___x_233_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_LintingOutcome_ctorElim___redArg(v_t_230_, v_recorded_232_);
return v___x_233_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_LintingOutcome_codeQualityChecks_elim___redArg(lean_object* v_t_234_, lean_object* v_codeQualityChecks_235_){
_start:
{
lean_object* v___x_236_; 
v___x_236_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_LintingOutcome_ctorElim___redArg(v_t_234_, v_codeQualityChecks_235_);
return v___x_236_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_LintingOutcome_codeQualityChecks_elim(lean_object* v_motive_237_, lean_object* v_t_238_, lean_object* v_h_239_, lean_object* v_codeQualityChecks_240_){
_start:
{
lean_object* v___x_241_; 
v___x_241_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_LintingOutcome_ctorElim___redArg(v_t_238_, v_codeQualityChecks_240_);
return v___x_241_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_DeferredCheckOutcome_ctorIdx___impl(lean_object* v_x_242_){
_start:
{
lean_object* v___x_243_; 
v___x_243_ = lean_obj_tag_nat(v_x_242_);
return v___x_243_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_DeferredCheckOutcome_ctorIdx___impl___boxed(lean_object* v_x_244_){
_start:
{
lean_object* v_res_245_; 
v_res_245_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_DeferredCheckOutcome_ctorIdx___impl(v_x_244_);
lean_dec_ref(v_x_244_);
return v_res_245_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_DeferredCheckOutcome_ctorElim___redArg(lean_object* v_t_246_, lean_object* v_k_247_){
_start:
{
if (lean_ptr_tag(v_t_246_) == 0)
{
uint8_t v_failed_248_; lean_object* v___x_249_; lean_object* v___x_250_; 
v_failed_248_ = lean_ctor_get_uint8(v_t_246_, 0);
lean_dec_ref_known(v_t_246_, 0);
v___x_249_ = lean_box(v_failed_248_);
v___x_250_ = lean_apply_1(v_k_247_, v___x_249_);
return v___x_250_;
}
else
{
lean_object* v_records_251_; uint8_t v_unlocated_252_; lean_object* v___x_253_; lean_object* v___x_254_; 
v_records_251_ = lean_ctor_get(v_t_246_, 0);
lean_inc_ref(v_records_251_);
v_unlocated_252_ = lean_ctor_get_uint8(v_t_246_, sizeof(void*)*1);
lean_dec_ref_known(v_t_246_, 1);
v___x_253_ = lean_box(v_unlocated_252_);
v___x_254_ = lean_apply_2(v_k_247_, v_records_251_, v___x_253_);
return v___x_254_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_DeferredCheckOutcome_ctorElim(lean_object* v_motive_255_, lean_object* v_ctorIdx_256_, lean_object* v_t_257_, lean_object* v_h_258_, lean_object* v_k_259_){
_start:
{
lean_object* v___x_260_; 
v___x_260_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_DeferredCheckOutcome_ctorElim___redArg(v_t_257_, v_k_259_);
return v___x_260_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_DeferredCheckOutcome_ctorElim___boxed(lean_object* v_motive_261_, lean_object* v_ctorIdx_262_, lean_object* v_t_263_, lean_object* v_h_264_, lean_object* v_k_265_){
_start:
{
lean_object* v_res_266_; 
v_res_266_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_DeferredCheckOutcome_ctorElim(v_motive_261_, v_ctorIdx_262_, v_t_263_, v_h_264_, v_k_265_);
lean_dec(v_ctorIdx_262_);
return v_res_266_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_DeferredCheckOutcome_reported_elim___redArg(lean_object* v_t_267_, lean_object* v_reported_268_){
_start:
{
lean_object* v___x_269_; 
v___x_269_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_DeferredCheckOutcome_ctorElim___redArg(v_t_267_, v_reported_268_);
return v___x_269_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_DeferredCheckOutcome_reported_elim(lean_object* v_motive_270_, lean_object* v_t_271_, lean_object* v_h_272_, lean_object* v_reported_273_){
_start:
{
lean_object* v___x_274_; 
v___x_274_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_DeferredCheckOutcome_ctorElim___redArg(v_t_271_, v_reported_273_);
return v___x_274_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_DeferredCheckOutcome_recorded_elim___redArg(lean_object* v_t_275_, lean_object* v_recorded_276_){
_start:
{
lean_object* v___x_277_; 
v___x_277_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_DeferredCheckOutcome_ctorElim___redArg(v_t_275_, v_recorded_276_);
return v___x_277_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_DeferredCheckOutcome_recorded_elim(lean_object* v_motive_278_, lean_object* v_t_279_, lean_object* v_h_280_, lean_object* v_recorded_281_){
_start:
{
lean_object* v___x_282_; 
v___x_282_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_DeferredCheckOutcome_ctorElim___redArg(v_t_279_, v_recorded_281_);
return v___x_282_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectTextLints_spec__0(lean_object* v_pkgRoot_283_, lean_object* v_as_284_, size_t v_i_285_, size_t v_stop_286_, lean_object* v_b_287_){
_start:
{
lean_object* v___y_289_; uint8_t v___x_293_; 
v___x_293_ = lean_usize_dec_eq(v_i_285_, v_stop_286_);
if (v___x_293_ == 0)
{
lean_object* v___x_294_; lean_object* v_fst_295_; lean_object* v_snd_296_; uint8_t v___x_297_; 
v___x_294_ = lean_array_uget_borrowed(v_as_284_, v_i_285_);
v_fst_295_ = lean_ctor_get(v___x_294_, 0);
v_snd_296_ = lean_ctor_get(v___x_294_, 1);
v___x_297_ = l_Lean_Name_isPrefixOf(v_pkgRoot_283_, v_fst_295_);
if (v___x_297_ == 0)
{
v___y_289_ = v_b_287_;
goto v___jp_288_;
}
else
{
lean_object* v___x_298_; lean_object* v___x_299_; uint8_t v___x_300_; 
v___x_298_ = lean_array_get_size(v_snd_296_);
v___x_299_ = lean_unsigned_to_nat(0u);
v___x_300_ = lean_nat_dec_eq(v___x_298_, v___x_299_);
if (v___x_300_ == 0)
{
lean_object* v___x_301_; 
lean_inc(v___x_294_);
v___x_301_ = lean_array_push(v_b_287_, v___x_294_);
v___y_289_ = v___x_301_;
goto v___jp_288_;
}
else
{
v___y_289_ = v_b_287_;
goto v___jp_288_;
}
}
}
else
{
return v_b_287_;
}
v___jp_288_:
{
size_t v___x_290_; size_t v___x_291_; 
v___x_290_ = ((size_t)1ULL);
v___x_291_ = lean_usize_add(v_i_285_, v___x_290_);
v_i_285_ = v___x_291_;
v_b_287_ = v___y_289_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectTextLints_spec__0___boxed(lean_object* v_pkgRoot_302_, lean_object* v_as_303_, lean_object* v_i_304_, lean_object* v_stop_305_, lean_object* v_b_306_){
_start:
{
size_t v_i_boxed_307_; size_t v_stop_boxed_308_; lean_object* v_res_309_; 
v_i_boxed_307_ = lean_unbox_usize(v_i_304_);
lean_dec(v_i_304_);
v_stop_boxed_308_ = lean_unbox_usize(v_stop_305_);
lean_dec(v_stop_305_);
v_res_309_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectTextLints_spec__0(v_pkgRoot_302_, v_as_303_, v_i_boxed_307_, v_stop_boxed_308_, v_b_306_);
lean_dec_ref(v_as_303_);
lean_dec(v_pkgRoot_302_);
return v_res_309_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectTextLints(lean_object* v_env_312_, lean_object* v_pkgRoot_313_){
_start:
{
lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; uint8_t v___x_318_; 
v___x_314_ = lean_unsigned_to_nat(0u);
v___x_315_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectTextLints___closed__0));
v___x_316_ = l_Lean_Linter_getAllLints(v_env_312_);
v___x_317_ = lean_array_get_size(v___x_316_);
v___x_318_ = lean_nat_dec_lt(v___x_314_, v___x_317_);
if (v___x_318_ == 0)
{
lean_dec_ref(v___x_316_);
return v___x_315_;
}
else
{
size_t v___x_319_; size_t v___x_320_; lean_object* v___x_321_; 
v___x_319_ = ((size_t)0ULL);
v___x_320_ = lean_usize_of_nat(v___x_317_);
v___x_321_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectTextLints_spec__0(v_pkgRoot_313_, v___x_316_, v___x_319_, v___x_320_, v___x_315_);
lean_dec_ref(v___x_316_);
return v___x_321_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectTextLints___boxed(lean_object* v_env_322_, lean_object* v_pkgRoot_323_){
_start:
{
lean_object* v_res_324_; 
v_res_324_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectTextLints(v_env_322_, v_pkgRoot_323_);
lean_dec(v_pkgRoot_323_);
lean_dec_ref(v_env_322_);
return v_res_324_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectRecordedCodeQuality_spec__0(size_t v_sz_325_, size_t v_i_326_, lean_object* v_bs_327_){
_start:
{
uint8_t v___x_328_; 
v___x_328_ = lean_usize_dec_lt(v_i_326_, v_sz_325_);
if (v___x_328_ == 0)
{
return v_bs_327_;
}
else
{
lean_object* v_v_329_; lean_object* v_entry_330_; lean_object* v___x_331_; lean_object* v_bs_x27_332_; size_t v___x_333_; size_t v___x_334_; lean_object* v___x_335_; 
v_v_329_ = lean_array_uget_borrowed(v_bs_327_, v_i_326_);
v_entry_330_ = lean_ctor_get(v_v_329_, 1);
lean_inc_ref(v_entry_330_);
v___x_331_ = lean_unsigned_to_nat(0u);
v_bs_x27_332_ = lean_array_uset(v_bs_327_, v_i_326_, v___x_331_);
v___x_333_ = ((size_t)1ULL);
v___x_334_ = lean_usize_add(v_i_326_, v___x_333_);
v___x_335_ = lean_array_uset(v_bs_x27_332_, v_i_326_, v_entry_330_);
v_i_326_ = v___x_334_;
v_bs_327_ = v___x_335_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectRecordedCodeQuality_spec__0___boxed(lean_object* v_sz_337_, lean_object* v_i_338_, lean_object* v_bs_339_){
_start:
{
size_t v_sz_boxed_340_; size_t v_i_boxed_341_; lean_object* v_res_342_; 
v_sz_boxed_340_ = lean_unbox_usize(v_sz_337_);
lean_dec(v_sz_337_);
v_i_boxed_341_ = lean_unbox_usize(v_i_338_);
lean_dec(v_i_338_);
v_res_342_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectRecordedCodeQuality_spec__0(v_sz_boxed_340_, v_i_boxed_341_, v_bs_339_);
return v_res_342_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectRecordedCodeQuality_spec__1(lean_object* v_linterOpts_343_, lean_object* v_as_344_, size_t v_i_345_, size_t v_stop_346_, lean_object* v_b_347_){
_start:
{
lean_object* v___y_349_; uint8_t v___x_353_; 
v___x_353_ = lean_usize_dec_eq(v_i_345_, v_stop_346_);
if (v___x_353_ == 0)
{
lean_object* v___x_354_; lean_object* v_linter_x3f_355_; 
v___x_354_ = lean_array_uget_borrowed(v_as_344_, v_i_345_);
v_linter_x3f_355_ = lean_ctor_get(v___x_354_, 0);
if (!lean_is_scalar(v_linter_x3f_355_))
{
lean_object* v_val_357_; uint8_t v___x_358_; 
v_val_357_ = lean_ctor_get(v_linter_x3f_355_, 0);
v___x_358_ = l_Lean_Linter_isLinterEnabledByOptions(v_val_357_, v_linterOpts_343_);
if (v___x_358_ == 0)
{
v___y_349_ = v_b_347_;
goto v___jp_348_;
}
else
{
lean_object* v___x_359_; 
lean_inc(v___x_354_);
v___x_359_ = lean_array_push(v_b_347_, v___x_354_);
v___y_349_ = v___x_359_;
goto v___jp_348_;
}
}
else
{
lean_object* v___x_356_; 
lean_inc(v___x_354_);
v___x_356_ = lean_array_push(v_b_347_, v___x_354_);
v___y_349_ = v___x_356_;
goto v___jp_348_;
}
}
else
{
return v_b_347_;
}
v___jp_348_:
{
size_t v___x_350_; size_t v___x_351_; 
v___x_350_ = ((size_t)1ULL);
v___x_351_ = lean_usize_add(v_i_345_, v___x_350_);
v_i_345_ = v___x_351_;
v_b_347_ = v___y_349_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectRecordedCodeQuality_spec__1___boxed(lean_object* v_linterOpts_360_, lean_object* v_as_361_, lean_object* v_i_362_, lean_object* v_stop_363_, lean_object* v_b_364_){
_start:
{
size_t v_i_boxed_365_; size_t v_stop_boxed_366_; lean_object* v_res_367_; 
v_i_boxed_365_ = lean_unbox_usize(v_i_362_);
lean_dec(v_i_362_);
v_stop_boxed_366_ = lean_unbox_usize(v_stop_363_);
lean_dec(v_stop_363_);
v_res_367_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectRecordedCodeQuality_spec__1(v_linterOpts_360_, v_as_361_, v_i_boxed_365_, v_stop_boxed_366_, v_b_364_);
lean_dec_ref(v_as_361_);
lean_dec_ref(v_linterOpts_360_);
return v_res_367_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectRecordedCodeQuality_spec__2(lean_object* v_mod_370_, lean_object* v_args_371_, lean_object* v_linterOpts_372_, lean_object* v_as_373_, size_t v_sz_374_, size_t v_i_375_, lean_object* v_b_376_){
_start:
{
lean_object* v_a_378_; uint8_t v___x_382_; 
v___x_382_ = lean_usize_dec_lt(v_i_375_, v_sz_374_);
if (v___x_382_ == 0)
{
return v_b_376_;
}
else
{
lean_object* v_a_383_; lean_object* v_fst_384_; lean_object* v_snd_385_; lean_object* v___x_387_; uint8_t v_isShared_388_; uint8_t v_isSharedCheck_420_; 
v_a_383_ = lean_array_uget(v_as_373_, v_i_375_);
v_fst_384_ = lean_ctor_get(v_a_383_, 0);
v_snd_385_ = lean_ctor_get(v_a_383_, 1);
v_isSharedCheck_420_ = !lean_is_exclusive(v_a_383_);
if (v_isSharedCheck_420_ == 0)
{
v___x_387_ = v_a_383_;
v_isShared_388_ = v_isSharedCheck_420_;
goto v_resetjp_386_;
}
else
{
lean_inc(v_snd_385_);
lean_inc(v_fst_384_);
lean_dec(v_a_383_);
v___x_387_ = lean_box(0);
v_isShared_388_ = v_isSharedCheck_420_;
goto v_resetjp_386_;
}
v_resetjp_386_:
{
lean_object* v_fst_389_; lean_object* v_snd_390_; lean_object* v___x_392_; uint8_t v_isShared_393_; uint8_t v_isSharedCheck_419_; 
v_fst_389_ = lean_ctor_get(v_b_376_, 0);
v_snd_390_ = lean_ctor_get(v_b_376_, 1);
v_isSharedCheck_419_ = !lean_is_exclusive(v_b_376_);
if (v_isSharedCheck_419_ == 0)
{
v___x_392_ = v_b_376_;
v_isShared_393_ = v_isSharedCheck_419_;
goto v_resetjp_391_;
}
else
{
lean_inc(v_snd_390_);
lean_inc(v_fst_389_);
lean_dec(v_b_376_);
v___x_392_ = lean_box(0);
v_isShared_393_ = v_isSharedCheck_419_;
goto v_resetjp_391_;
}
v_resetjp_391_:
{
lean_object* v___x_398_; uint8_t v___x_399_; 
v___x_398_ = l_Lean_Name_getRoot(v_mod_370_);
v___x_399_ = l_Lean_Name_isPrefixOf(v___x_398_, v_fst_384_);
lean_dec(v___x_398_);
if (v___x_399_ == 0)
{
lean_del_object(v___x_387_);
lean_dec(v_snd_385_);
lean_dec(v_fst_384_);
goto v___jp_394_;
}
else
{
uint8_t v___x_400_; 
v___x_400_ = l_Lean_NameSet_contains(v_fst_389_, v_fst_384_);
if (v___x_400_ == 0)
{
uint8_t v_lintOnly_401_; lean_object* v___x_402_; lean_object* v___y_404_; 
lean_del_object(v___x_392_);
v_lintOnly_401_ = lean_ctor_get_uint8(v_args_371_, sizeof(void*)*4);
v___x_402_ = l_Lean_NameSet_insert(v_fst_389_, v_fst_384_);
if (v_lintOnly_401_ == 0)
{
v___y_404_ = v_snd_385_;
goto v___jp_403_;
}
else
{
lean_object* v___x_412_; lean_object* v___x_413_; lean_object* v___x_414_; uint8_t v___x_415_; 
v___x_412_ = lean_unsigned_to_nat(0u);
v___x_413_ = lean_array_get_size(v_snd_385_);
v___x_414_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectRecordedCodeQuality_spec__2___closed__0));
v___x_415_ = lean_nat_dec_lt(v___x_412_, v___x_413_);
if (v___x_415_ == 0)
{
lean_dec(v_snd_385_);
v___y_404_ = v___x_414_;
goto v___jp_403_;
}
else
{
size_t v___x_416_; size_t v___x_417_; lean_object* v___x_418_; 
v___x_416_ = ((size_t)0ULL);
v___x_417_ = lean_usize_of_nat(v___x_413_);
v___x_418_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectRecordedCodeQuality_spec__1(v_linterOpts_372_, v_snd_385_, v___x_416_, v___x_417_, v___x_414_);
lean_dec(v_snd_385_);
v___y_404_ = v___x_418_;
goto v___jp_403_;
}
}
v___jp_403_:
{
size_t v_sz_405_; size_t v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v___x_410_; 
v_sz_405_ = lean_array_size(v___y_404_);
v___x_406_ = ((size_t)0ULL);
v___x_407_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectRecordedCodeQuality_spec__0(v_sz_405_, v___x_406_, v___y_404_);
v___x_408_ = l_Array_append___redArg(v_snd_390_, v___x_407_);
lean_dec_ref(v___x_407_);
if (v_isShared_388_ == 0)
{
lean_ctor_set(v___x_387_, 1, v___x_408_);
lean_ctor_set(v___x_387_, 0, v___x_402_);
v___x_410_ = v___x_387_;
goto v_reusejp_409_;
}
else
{
lean_object* v_reuseFailAlloc_411_; 
v_reuseFailAlloc_411_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_411_, 0, v___x_402_);
lean_ctor_set(v_reuseFailAlloc_411_, 1, v___x_408_);
v___x_410_ = v_reuseFailAlloc_411_;
goto v_reusejp_409_;
}
v_reusejp_409_:
{
v_a_378_ = v___x_410_;
goto v___jp_377_;
}
}
}
else
{
lean_del_object(v___x_387_);
lean_dec(v_snd_385_);
lean_dec(v_fst_384_);
goto v___jp_394_;
}
}
v___jp_394_:
{
lean_object* v___x_396_; 
if (v_isShared_393_ == 0)
{
v___x_396_ = v___x_392_;
goto v_reusejp_395_;
}
else
{
lean_object* v_reuseFailAlloc_397_; 
v_reuseFailAlloc_397_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_397_, 0, v_fst_389_);
lean_ctor_set(v_reuseFailAlloc_397_, 1, v_snd_390_);
v___x_396_ = v_reuseFailAlloc_397_;
goto v_reusejp_395_;
}
v_reusejp_395_:
{
v_a_378_ = v___x_396_;
goto v___jp_377_;
}
}
}
}
}
v___jp_377_:
{
size_t v___x_379_; size_t v___x_380_; 
v___x_379_ = ((size_t)1ULL);
v___x_380_ = lean_usize_add(v_i_375_, v___x_379_);
v_i_375_ = v___x_380_;
v_b_376_ = v_a_378_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectRecordedCodeQuality_spec__2___boxed(lean_object* v_mod_421_, lean_object* v_args_422_, lean_object* v_linterOpts_423_, lean_object* v_as_424_, lean_object* v_sz_425_, lean_object* v_i_426_, lean_object* v_b_427_){
_start:
{
size_t v_sz_boxed_428_; size_t v_i_boxed_429_; lean_object* v_res_430_; 
v_sz_boxed_428_ = lean_unbox_usize(v_sz_425_);
lean_dec(v_sz_425_);
v_i_boxed_429_ = lean_unbox_usize(v_i_426_);
lean_dec(v_i_426_);
v_res_430_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectRecordedCodeQuality_spec__2(v_mod_421_, v_args_422_, v_linterOpts_423_, v_as_424_, v_sz_boxed_428_, v_i_boxed_429_, v_b_427_);
lean_dec_ref(v_as_424_);
lean_dec_ref(v_linterOpts_423_);
lean_dec_ref(v_args_422_);
lean_dec(v_mod_421_);
return v_res_430_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectRecordedCodeQuality(lean_object* v_args_433_, lean_object* v_linterOpts_434_, lean_object* v_env_435_, lean_object* v_mod_436_, lean_object* v_collectedModules_437_){
_start:
{
lean_object* v_acc_438_; lean_object* v___x_439_; lean_object* v___x_440_; size_t v_sz_441_; size_t v___x_442_; lean_object* v___x_443_; lean_object* v_fst_444_; lean_object* v_snd_445_; lean_object* v___x_447_; uint8_t v_isShared_448_; uint8_t v_isSharedCheck_452_; 
v_acc_438_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectRecordedCodeQuality___closed__0));
v___x_439_ = l_Lean_Linter_getAllCodeQualityEntries(v_env_435_);
v___x_440_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_440_, 0, v_collectedModules_437_);
lean_ctor_set(v___x_440_, 1, v_acc_438_);
v_sz_441_ = lean_array_size(v___x_439_);
v___x_442_ = ((size_t)0ULL);
v___x_443_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectRecordedCodeQuality_spec__2(v_mod_436_, v_args_433_, v_linterOpts_434_, v___x_439_, v_sz_441_, v___x_442_, v___x_440_);
lean_dec_ref(v___x_439_);
v_fst_444_ = lean_ctor_get(v___x_443_, 0);
v_snd_445_ = lean_ctor_get(v___x_443_, 1);
v_isSharedCheck_452_ = !lean_is_exclusive(v___x_443_);
if (v_isSharedCheck_452_ == 0)
{
v___x_447_ = v___x_443_;
v_isShared_448_ = v_isSharedCheck_452_;
goto v_resetjp_446_;
}
else
{
lean_inc(v_snd_445_);
lean_inc(v_fst_444_);
lean_dec(v___x_443_);
v___x_447_ = lean_box(0);
v_isShared_448_ = v_isSharedCheck_452_;
goto v_resetjp_446_;
}
v_resetjp_446_:
{
lean_object* v___x_450_; 
if (v_isShared_448_ == 0)
{
lean_ctor_set(v___x_447_, 1, v_fst_444_);
lean_ctor_set(v___x_447_, 0, v_snd_445_);
v___x_450_ = v___x_447_;
goto v_reusejp_449_;
}
else
{
lean_object* v_reuseFailAlloc_451_; 
v_reuseFailAlloc_451_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_451_, 0, v_snd_445_);
lean_ctor_set(v_reuseFailAlloc_451_, 1, v_fst_444_);
v___x_450_ = v_reuseFailAlloc_451_;
goto v_reusejp_449_;
}
v_reusejp_449_:
{
return v___x_450_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectRecordedCodeQuality___boxed(lean_object* v_args_453_, lean_object* v_linterOpts_454_, lean_object* v_env_455_, lean_object* v_mod_456_, lean_object* v_collectedModules_457_){
_start:
{
lean_object* v_res_458_; 
v_res_458_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectRecordedCodeQuality(v_args_453_, v_linterOpts_454_, v_env_455_, v_mod_456_, v_collectedModules_457_);
lean_dec(v_mod_456_);
lean_dec_ref(v_env_455_);
lean_dec_ref(v_linterOpts_454_);
lean_dec_ref(v_args_453_);
return v_res_458_;
}
}
LEAN_EXPORT uint8_t l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_getIsModule(lean_object* v_modData_459_){
_start:
{
uint8_t v_isModule_461_; 
v_isModule_461_ = lean_ctor_get_uint8(v_modData_459_, sizeof(void*)*7);
return v_isModule_461_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_getIsModule___boxed(lean_object* v_modData_462_, lean_object* v_a_463_){
_start:
{
uint8_t v_res_464_; lean_object* v_r_465_; 
v_res_464_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_getIsModule(v_modData_462_);
lean_dec_ref(v_modData_462_);
v_r_465_ = lean_box(v_res_464_);
return v_r_465_;
}
}
LEAN_EXPORT uint8_t l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_isIndentChar(uint32_t v_c_468_){
_start:
{
uint32_t v___x_469_; uint8_t v___x_470_; 
v___x_469_ = 32;
v___x_470_ = lean_uint32_dec_eq(v_c_468_, v___x_469_);
if (v___x_470_ == 0)
{
uint32_t v___x_471_; uint8_t v___x_472_; 
v___x_471_ = 9;
v___x_472_ = lean_uint32_dec_eq(v_c_468_, v___x_471_);
return v___x_472_;
}
else
{
return v___x_470_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_isIndentChar___boxed(lean_object* v_c_473_){
_start:
{
uint32_t v_c_boxed_474_; uint8_t v_res_475_; lean_object* v_r_476_; 
v_c_boxed_474_ = lean_unbox_uint32(v_c_473_);
lean_dec(v_c_473_);
v_res_475_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_isIndentChar(v_c_boxed_474_);
v_r_476_ = lean_box(v_res_475_);
return v_r_476_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_takeWhileAux___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_leadingWhitespace_spec__0(lean_object* v_s_477_, lean_object* v_stopPos_478_, lean_object* v_i_479_){
_start:
{
uint8_t v___x_480_; 
v___x_480_ = lean_nat_dec_lt(v_i_479_, v_stopPos_478_);
if (v___x_480_ == 0)
{
return v_i_479_;
}
else
{
uint32_t v___x_481_; uint8_t v___x_482_; 
v___x_481_ = lean_string_utf8_get(v_s_477_, v_i_479_);
v___x_482_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_isIndentChar(v___x_481_);
if (v___x_482_ == 0)
{
return v_i_479_;
}
else
{
lean_object* v___x_483_; 
v___x_483_ = lean_string_utf8_next(v_s_477_, v_i_479_);
lean_dec(v_i_479_);
v_i_479_ = v___x_483_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_takeWhileAux___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_leadingWhitespace_spec__0___boxed(lean_object* v_s_485_, lean_object* v_stopPos_486_, lean_object* v_i_487_){
_start:
{
lean_object* v_res_488_; 
v_res_488_ = l_Substring_Raw_takeWhileAux___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_leadingWhitespace_spec__0(v_s_485_, v_stopPos_486_, v_i_487_);
lean_dec(v_stopPos_486_);
lean_dec_ref(v_s_485_);
return v_res_488_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_leadingWhitespace(lean_object* v_line_489_){
_start:
{
lean_object* v___x_490_; lean_object* v___x_491_; lean_object* v_e_492_; lean_object* v___x_493_; 
v___x_490_ = lean_unsigned_to_nat(0u);
v___x_491_ = lean_string_utf8_byte_size(v_line_489_);
v_e_492_ = l_Substring_Raw_takeWhileAux___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_leadingWhitespace_spec__0(v_line_489_, v___x_491_, v___x_490_);
v___x_493_ = lean_string_utf8_extract(v_line_489_, v___x_490_, v_e_492_);
lean_dec(v_e_492_);
return v___x_493_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_leadingWhitespace___boxed(lean_object* v_line_494_){
_start:
{
lean_object* v_res_495_; 
v_res_495_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_leadingWhitespace(v_line_494_);
lean_dec_ref(v_line_494_);
return v_res_495_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__7___redArg(){
_start:
{
lean_object* v___x_499_; 
v___x_499_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__7___redArg___closed__0));
return v___x_499_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__7___redArg___boxed(lean_object* v___dummy_500_){
_start:
{
lean_object* v_res_501_; 
v_res_501_ = l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__7___redArg();
return v_res_501_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__7___closed__0(void){
_start:
{
lean_object* v___x_502_; 
v___x_502_ = l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__7___redArg();
return v___x_502_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__7(lean_object* v_s_503_){
_start:
{
lean_object* v___x_504_; 
v___x_504_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__7___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__7___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__7___closed__0);
return v___x_504_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__7___boxed(lean_object* v_s_505_){
_start:
{
lean_object* v_res_506_; 
v_res_506_ = l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__7(v_s_505_);
lean_dec_ref(v_s_505_);
return v_res_506_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__19(lean_object* v_x_507_, lean_object* v_x_508_){
_start:
{
if (!lean_is_scalar(v_x_508_))
{
lean_object* v_key_509_; lean_object* v_value_510_; lean_object* v_tail_511_; lean_object* v___x_512_; lean_object* v___x_513_; 
v_key_509_ = lean_ctor_get(v_x_508_, 0);
v_value_510_ = lean_ctor_get(v_x_508_, 1);
v_tail_511_ = lean_ctor_get(v_x_508_, 2);
lean_inc(v_value_510_);
lean_inc(v_key_509_);
v___x_512_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_512_, 0, v_key_509_);
lean_ctor_set(v___x_512_, 1, v_value_510_);
v___x_513_ = lean_array_push(v_x_507_, v___x_512_);
v_x_507_ = v___x_513_;
v_x_508_ = v_tail_511_;
goto _start;
}
else
{
return v_x_507_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__19___boxed(lean_object* v_x_515_, lean_object* v_x_516_){
_start:
{
lean_object* v_res_517_; 
v_res_517_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__19(v_x_515_, v_x_516_);
lean_dec(v_x_516_);
return v_res_517_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__20(lean_object* v_as_518_, size_t v_i_519_, size_t v_stop_520_, lean_object* v_b_521_){
_start:
{
uint8_t v___x_522_; 
v___x_522_ = lean_usize_dec_eq(v_i_519_, v_stop_520_);
if (v___x_522_ == 0)
{
lean_object* v___x_523_; lean_object* v___x_524_; size_t v___x_525_; size_t v___x_526_; 
v___x_523_ = lean_array_uget_borrowed(v_as_518_, v_i_519_);
v___x_524_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__19(v_b_521_, v___x_523_);
v___x_525_ = ((size_t)1ULL);
v___x_526_ = lean_usize_add(v_i_519_, v___x_525_);
v_i_519_ = v___x_526_;
v_b_521_ = v___x_524_;
goto _start;
}
else
{
return v_b_521_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__20___boxed(lean_object* v_as_528_, lean_object* v_i_529_, lean_object* v_stop_530_, lean_object* v_b_531_){
_start:
{
size_t v_i_boxed_532_; size_t v_stop_boxed_533_; lean_object* v_res_534_; 
v_i_boxed_532_ = lean_unbox_usize(v_i_529_);
lean_dec(v_i_529_);
v_stop_boxed_533_ = lean_unbox_usize(v_stop_530_);
lean_dec(v_stop_530_);
v_res_534_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__20(v_as_528_, v_i_boxed_532_, v_stop_boxed_533_, v_b_531_);
lean_dec_ref(v_as_528_);
return v_res_534_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_eprint___at___00IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17_spec__27(lean_object* v_s_535_){
_start:
{
lean_object* v___x_537_; lean_object* v_putStr_538_; lean_object* v___x_539_; 
v___x_537_ = lean_get_stderr();
v_putStr_538_ = lean_ctor_get(v___x_537_, 4);
lean_inc_ref(v_putStr_538_);
lean_dec_ref(v___x_537_);
v___x_539_ = lean_apply_2(v_putStr_538_, v_s_535_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_539_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_539_);
lean_dec_ref(v___x_539_);
return _res;
}
}
LEAN_EXPORT lean_object* l_IO_eprint___at___00IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17_spec__27___boxed(lean_object* v_s_540_, lean_object* v_a_541_){
_start:
{
lean_object* v_res_542_; 
{
struct lean_results_1 _res = l_IO_eprint___at___00IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17_spec__27(v_s_540_);
v_res_542_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_542_, 0, _res.v0);
}
return v_res_542_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17(lean_object* v_s_543_){
_start:
{
uint32_t v___x_545_; lean_object* v___x_546_; 
v___x_545_ = 10;
v___x_546_ = lean_string_push(v_s_543_, v___x_545_);
return l_IO_eprint___at___00IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17_spec__27(v___x_546_);
}
}
LEAN_EXPORT lean_object* l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17___boxed(lean_object* v_s_549_, lean_object* v_a_550_){
_start:
{
lean_object* v_res_551_; 
{
struct lean_results_1 _res = l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17(v_s_549_);
v_res_551_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_551_, 0, _res.v0);
}
return v_res_551_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___lam__0(lean_object* v_a_552_, lean_object* v_b_553_){
_start:
{
lean_object* v_fst_554_; lean_object* v_fst_555_; uint8_t v___x_556_; 
v_fst_554_ = lean_ctor_get(v_b_553_, 0);
v_fst_555_ = lean_ctor_get(v_a_552_, 0);
v___x_556_ = lean_nat_dec_lt(v_fst_554_, v_fst_555_);
return v___x_556_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___lam__0___boxed(lean_object* v_a_557_, lean_object* v_b_558_){
_start:
{
uint8_t v_res_559_; lean_object* v_r_560_; 
v_res_559_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___lam__0(v_a_557_, v_b_558_);
lean_dec_ref(v_b_558_);
lean_dec_ref(v_a_557_);
v_r_560_ = lean_box(v_res_559_);
return v_r_560_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg___lam__0(lean_object* v_a_561_, lean_object* v_b_562_){
_start:
{
lean_object* v_fst_563_; lean_object* v_fst_564_; uint8_t v___x_565_; 
v_fst_563_ = lean_ctor_get(v_b_562_, 0);
v_fst_564_ = lean_ctor_get(v_a_561_, 0);
v___x_565_ = lean_nat_dec_lt(v_fst_563_, v_fst_564_);
return v___x_565_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg___lam__0___boxed(lean_object* v_a_566_, lean_object* v_b_567_){
_start:
{
uint8_t v_res_568_; lean_object* v_r_569_; 
v_res_568_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg___lam__0(v_a_566_, v_b_567_);
lean_dec_ref(v_b_567_);
lean_dec_ref(v_a_566_);
v_r_569_ = lean_box(v_res_568_);
return v_r_569_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg(lean_object* v_as_570_, size_t v_lo_571_, size_t v_hi_572_, size_t v_i_573_, size_t v_k_574_){
_start:
{
uint8_t v___x_575_; 
v___x_575_ = lean_usize_dec_lt(v_k_574_, v_hi_572_);
if (v___x_575_ == 0)
{
uint8_t v___x_576_; 
v___x_576_ = lean_usize_dec_eq(v_lo_571_, v_hi_572_);
if (v___x_576_ == 0)
{
lean_object* v_as_577_; uint8_t v___x_578_; 
v_as_577_ = lean_array_uswap(v_as_570_, v_i_573_, v_hi_572_);
v___x_578_ = lean_usize_dec_le(v_hi_572_, v_i_573_);
if (v___x_578_ == 0)
{
lean_object* v___x_579_; size_t v___x_580_; size_t v___x_581_; 
v___x_579_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg(v_as_577_, v_lo_571_, v_i_573_, v_lo_571_, v_lo_571_);
v___x_580_ = ((size_t)1ULL);
v___x_581_ = lean_usize_add(v_i_573_, v___x_580_);
v_as_570_ = v___x_579_;
v_lo_571_ = v___x_581_;
v_i_573_ = v___x_581_;
v_k_574_ = v___x_581_;
goto _start;
}
else
{
return v_as_577_;
}
}
else
{
return v_as_570_;
}
}
else
{
lean_object* v___y_584_; uint8_t v___x_596_; 
v___x_596_ = lean_usize_dec_eq(v_k_574_, v_lo_571_);
if (v___x_596_ == 0)
{
v___y_584_ = v_as_570_;
goto v___jp_583_;
}
else
{
size_t v___x_597_; size_t v___x_598_; size_t v___x_599_; size_t v_mid_600_; lean_object* v___y_602_; lean_object* v___y_608_; lean_object* v___x_613_; lean_object* v___x_614_; uint8_t v___x_615_; 
v___x_597_ = lean_usize_sub(v_hi_572_, v_lo_571_);
v___x_598_ = ((size_t)1ULL);
v___x_599_ = lean_usize_shift_right(v___x_597_, v___x_598_);
v_mid_600_ = lean_usize_add(v_lo_571_, v___x_599_);
v___x_613_ = lean_array_uget_borrowed(v_as_570_, v_mid_600_);
v___x_614_ = lean_array_uget_borrowed(v_as_570_, v_lo_571_);
v___x_615_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg___lam__0(v___x_613_, v___x_614_);
if (v___x_615_ == 0)
{
v___y_608_ = v_as_570_;
goto v___jp_607_;
}
else
{
lean_object* v___x_616_; 
v___x_616_ = lean_array_uswap(v_as_570_, v_lo_571_, v_mid_600_);
v___y_608_ = v___x_616_;
goto v___jp_607_;
}
v___jp_601_:
{
lean_object* v___x_603_; lean_object* v___x_604_; uint8_t v___x_605_; 
v___x_603_ = lean_array_uget_borrowed(v___y_602_, v_mid_600_);
v___x_604_ = lean_array_uget_borrowed(v___y_602_, v_hi_572_);
v___x_605_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg___lam__0(v___x_603_, v___x_604_);
if (v___x_605_ == 0)
{
v___y_584_ = v___y_602_;
goto v___jp_583_;
}
else
{
lean_object* v___x_606_; 
v___x_606_ = lean_array_uswap(v___y_602_, v_mid_600_, v_hi_572_);
v___y_584_ = v___x_606_;
goto v___jp_583_;
}
}
v___jp_607_:
{
lean_object* v___x_609_; lean_object* v___x_610_; uint8_t v___x_611_; 
v___x_609_ = lean_array_uget_borrowed(v___y_608_, v_hi_572_);
v___x_610_ = lean_array_uget_borrowed(v___y_608_, v_lo_571_);
v___x_611_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg___lam__0(v___x_609_, v___x_610_);
if (v___x_611_ == 0)
{
v___y_602_ = v___y_608_;
goto v___jp_601_;
}
else
{
lean_object* v___x_612_; 
v___x_612_ = lean_array_uswap(v___y_608_, v_lo_571_, v_hi_572_);
v___y_602_ = v___x_612_;
goto v___jp_601_;
}
}
}
v___jp_583_:
{
lean_object* v___x_585_; lean_object* v___x_586_; uint8_t v___x_587_; 
v___x_585_ = lean_array_uget_borrowed(v___y_584_, v_k_574_);
v___x_586_ = lean_array_uget_borrowed(v___y_584_, v_hi_572_);
v___x_587_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg___lam__0(v___x_585_, v___x_586_);
if (v___x_587_ == 0)
{
size_t v___x_588_; size_t v___x_589_; 
v___x_588_ = ((size_t)1ULL);
v___x_589_ = lean_usize_add(v_k_574_, v___x_588_);
v_as_570_ = v___y_584_;
v_k_574_ = v___x_589_;
goto _start;
}
else
{
lean_object* v___x_591_; size_t v___x_592_; size_t v___x_593_; size_t v___x_594_; 
v___x_591_ = lean_array_uswap(v___y_584_, v_i_573_, v_k_574_);
v___x_592_ = ((size_t)1ULL);
v___x_593_ = lean_usize_add(v_i_573_, v___x_592_);
v___x_594_ = lean_usize_add(v_k_574_, v___x_592_);
v_as_570_ = v___x_591_;
v_i_573_ = v___x_593_;
v_k_574_ = v___x_594_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg___boxed(lean_object* v_as_617_, lean_object* v_lo_618_, lean_object* v_hi_619_, lean_object* v_i_620_, lean_object* v_k_621_){
_start:
{
size_t v_lo_boxed_622_; size_t v_hi_boxed_623_; size_t v_i_boxed_624_; size_t v_k_boxed_625_; lean_object* v_res_626_; 
v_lo_boxed_622_ = lean_unbox_usize(v_lo_618_);
lean_dec(v_lo_618_);
v_hi_boxed_623_ = lean_unbox_usize(v_hi_619_);
lean_dec(v_hi_619_);
v_i_boxed_624_ = lean_unbox_usize(v_i_620_);
lean_dec(v_i_620_);
v_k_boxed_625_ = lean_unbox_usize(v_k_621_);
lean_dec(v_k_621_);
v_res_626_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg(v_as_617_, v_lo_boxed_622_, v_hi_boxed_623_, v_i_boxed_624_, v_k_boxed_625_);
return v_res_626_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__15(lean_object* v_x_627_, lean_object* v_x_628_){
_start:
{
if (!lean_is_scalar(v_x_628_))
{
lean_object* v_key_629_; lean_object* v_value_630_; lean_object* v_tail_631_; lean_object* v___x_632_; lean_object* v___x_633_; 
v_key_629_ = lean_ctor_get(v_x_628_, 0);
v_value_630_ = lean_ctor_get(v_x_628_, 1);
v_tail_631_ = lean_ctor_get(v_x_628_, 2);
lean_inc(v_value_630_);
lean_inc(v_key_629_);
v___x_632_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_632_, 0, v_key_629_);
lean_ctor_set(v___x_632_, 1, v_value_630_);
v___x_633_ = lean_array_push(v_x_627_, v___x_632_);
v_x_627_ = v___x_633_;
v_x_628_ = v_tail_631_;
goto _start;
}
else
{
return v_x_627_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__15___boxed(lean_object* v_x_635_, lean_object* v_x_636_){
_start:
{
lean_object* v_res_637_; 
v_res_637_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__15(v_x_635_, v_x_636_);
lean_dec(v_x_636_);
return v_res_637_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__16(lean_object* v_as_638_, size_t v_i_639_, size_t v_stop_640_, lean_object* v_b_641_){
_start:
{
uint8_t v___x_642_; 
v___x_642_ = lean_usize_dec_eq(v_i_639_, v_stop_640_);
if (v___x_642_ == 0)
{
lean_object* v___x_643_; lean_object* v___x_644_; size_t v___x_645_; size_t v___x_646_; 
v___x_643_ = lean_array_uget_borrowed(v_as_638_, v_i_639_);
v___x_644_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__15(v_b_641_, v___x_643_);
v___x_645_ = ((size_t)1ULL);
v___x_646_ = lean_usize_add(v_i_639_, v___x_645_);
v_i_639_ = v___x_646_;
v_b_641_ = v___x_644_;
goto _start;
}
else
{
return v_b_641_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__16___boxed(lean_object* v_as_648_, lean_object* v_i_649_, lean_object* v_stop_650_, lean_object* v_b_651_){
_start:
{
size_t v_i_boxed_652_; size_t v_stop_boxed_653_; lean_object* v_res_654_; 
v_i_boxed_652_ = lean_unbox_usize(v_i_649_);
lean_dec(v_i_649_);
v_stop_boxed_653_ = lean_unbox_usize(v_stop_650_);
lean_dec(v_stop_650_);
v_res_654_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__16(v_as_648_, v_i_boxed_652_, v_stop_boxed_653_, v_b_651_);
lean_dec_ref(v_as_648_);
return v_res_654_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__8___redArg(lean_object* v_a_655_, lean_object* v___x_656_, lean_object* v___x_657_, lean_object* v_a_658_, lean_object* v_b_659_){
_start:
{
lean_object* v_it_661_; lean_object* v_startInclusive_662_; lean_object* v_endExclusive_663_; 
if (!lean_is_scalar(v_a_658_))
{
lean_object* v_currPos_667_; lean_object* v_searcher_668_; lean_object* v___x_670_; uint8_t v_isShared_671_; uint8_t v_isSharedCheck_691_; 
v_currPos_667_ = lean_ctor_get(v_a_658_, 0);
v_searcher_668_ = lean_ctor_get(v_a_658_, 1);
v_isSharedCheck_691_ = !lean_is_exclusive(v_a_658_);
if (v_isSharedCheck_691_ == 0)
{
v___x_670_ = v_a_658_;
v_isShared_671_ = v_isSharedCheck_691_;
goto v_resetjp_669_;
}
else
{
lean_inc(v_searcher_668_);
lean_inc(v_currPos_667_);
lean_dec(v_a_658_);
v___x_670_ = lean_box(0);
v_isShared_671_ = v_isSharedCheck_691_;
goto v_resetjp_669_;
}
v_resetjp_669_:
{
uint8_t v_decide_672_; 
v_decide_672_ = lean_nat_dec_eq(v_searcher_668_, v___x_657_);
if (v_decide_672_ == 0)
{
uint32_t v___x_673_; uint32_t v___x_674_; uint8_t v___x_675_; 
v___x_673_ = 10;
v___x_674_ = lean_string_utf8_get_fast(v_a_655_, v_searcher_668_);
v___x_675_ = lean_uint32_dec_eq(v___x_674_, v___x_673_);
if (v___x_675_ == 0)
{
lean_object* v___x_676_; lean_object* v___x_678_; 
v___x_676_ = lean_string_utf8_next_fast(v_a_655_, v_searcher_668_);
lean_dec(v_searcher_668_);
if (v_isShared_671_ == 0)
{
lean_ctor_set(v___x_670_, 1, v___x_676_);
v___x_678_ = v___x_670_;
goto v_reusejp_677_;
}
else
{
lean_object* v_reuseFailAlloc_680_; 
v_reuseFailAlloc_680_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_680_, 0, v_currPos_667_);
lean_ctor_set(v_reuseFailAlloc_680_, 1, v___x_676_);
v___x_678_ = v_reuseFailAlloc_680_;
goto v_reusejp_677_;
}
v_reusejp_677_:
{
v_a_658_ = v___x_678_;
goto _start;
}
}
else
{
lean_object* v___x_681_; lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v_slice_684_; lean_object* v_nextIt_686_; 
v___x_681_ = lean_string_utf8_next_fast(v_a_655_, v_searcher_668_);
v___x_682_ = lean_nat_sub(v___x_681_, v_searcher_668_);
v___x_683_ = lean_nat_add(v_searcher_668_, v___x_682_);
lean_dec(v___x_682_);
v_slice_684_ = l_String_Slice_subslice_x21(v___x_656_, v_currPos_667_, v_searcher_668_);
lean_inc(v___x_683_);
if (v_isShared_671_ == 0)
{
lean_ctor_set(v___x_670_, 1, v___x_683_);
lean_ctor_set(v___x_670_, 0, v___x_683_);
v_nextIt_686_ = v___x_670_;
goto v_reusejp_685_;
}
else
{
lean_object* v_reuseFailAlloc_689_; 
v_reuseFailAlloc_689_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_689_, 0, v___x_683_);
lean_ctor_set(v_reuseFailAlloc_689_, 1, v___x_683_);
v_nextIt_686_ = v_reuseFailAlloc_689_;
goto v_reusejp_685_;
}
v_reusejp_685_:
{
lean_object* v_startInclusive_687_; lean_object* v_endExclusive_688_; 
v_startInclusive_687_ = lean_ctor_get(v_slice_684_, 0);
lean_inc(v_startInclusive_687_);
v_endExclusive_688_ = lean_ctor_get(v_slice_684_, 1);
lean_inc(v_endExclusive_688_);
lean_dec_ref(v_slice_684_);
v_it_661_ = v_nextIt_686_;
v_startInclusive_662_ = v_startInclusive_687_;
v_endExclusive_663_ = v_endExclusive_688_;
goto v___jp_660_;
}
}
}
else
{
lean_object* v___x_690_; 
lean_del_object(v___x_670_);
lean_dec(v_searcher_668_);
v___x_690_ = lean_box(1);
lean_inc(v___x_657_);
v_it_661_ = v___x_690_;
v_startInclusive_662_ = v_currPos_667_;
v_endExclusive_663_ = v___x_657_;
goto v___jp_660_;
}
}
}
else
{
lean_dec(v___x_657_);
lean_dec_ref(v_a_655_);
return v_b_659_;
}
v___jp_660_:
{
lean_object* v___x_664_; lean_object* v___x_665_; 
lean_inc_ref(v_a_655_);
v___x_664_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_664_, 0, v_a_655_);
lean_ctor_set(v___x_664_, 1, v_startInclusive_662_);
lean_ctor_set(v___x_664_, 2, v_endExclusive_663_);
v___x_665_ = lean_array_push(v_b_659_, v___x_664_);
v_a_658_ = v_it_661_;
v_b_659_ = v___x_665_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__8___redArg___boxed(lean_object* v_a_692_, lean_object* v___x_693_, lean_object* v___x_694_, lean_object* v_a_695_, lean_object* v_b_696_){
_start:
{
lean_object* v_res_697_; 
v_res_697_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__8___redArg(v_a_692_, v___x_693_, v___x_694_, v_a_695_, v_b_696_);
lean_dec_ref(v___x_693_);
return v_res_697_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__9(size_t v_sz_698_, size_t v_i_699_, lean_object* v_bs_700_){
_start:
{
uint8_t v___x_701_; 
v___x_701_ = lean_usize_dec_lt(v_i_699_, v_sz_698_);
if (v___x_701_ == 0)
{
return v_bs_700_;
}
else
{
lean_object* v_v_702_; lean_object* v___x_703_; lean_object* v_bs_x27_704_; lean_object* v___x_705_; size_t v___x_706_; size_t v___x_707_; lean_object* v___x_708_; 
v_v_702_ = lean_array_uget(v_bs_700_, v_i_699_);
v___x_703_ = lean_unsigned_to_nat(0u);
v_bs_x27_704_ = lean_array_uset(v_bs_700_, v_i_699_, v___x_703_);
v___x_705_ = l_String_Slice_toString(v_v_702_);
lean_dec(v_v_702_);
v___x_706_ = ((size_t)1ULL);
v___x_707_ = lean_usize_add(v_i_699_, v___x_706_);
v___x_708_ = lean_array_uset(v_bs_x27_704_, v_i_699_, v___x_705_);
v_i_699_ = v___x_707_;
v_bs_700_ = v___x_708_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__9___boxed(lean_object* v_sz_710_, lean_object* v_i_711_, lean_object* v_bs_712_){
_start:
{
size_t v_sz_boxed_713_; size_t v_i_boxed_714_; lean_object* v_res_715_; 
v_sz_boxed_713_ = lean_unbox_usize(v_sz_710_);
lean_dec(v_sz_710_);
v_i_boxed_714_ = lean_unbox_usize(v_i_711_);
lean_dec(v_i_711_);
v_res_715_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__9(v_sz_boxed_713_, v_i_boxed_714_, v_bs_712_);
return v_res_715_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__12_spec__15_spec__33___redArg(lean_object* v_x_716_, lean_object* v_x_717_){
_start:
{
if (!lean_is_scalar(v_x_717_))
{
lean_object* v_key_718_; lean_object* v_value_719_; lean_object* v_tail_720_; lean_object* v___x_722_; uint8_t v_isShared_723_; uint8_t v_isSharedCheck_743_; 
v_key_718_ = lean_ctor_get(v_x_717_, 0);
v_value_719_ = lean_ctor_get(v_x_717_, 1);
v_tail_720_ = lean_ctor_get(v_x_717_, 2);
v_isSharedCheck_743_ = !lean_is_exclusive(v_x_717_);
if (v_isSharedCheck_743_ == 0)
{
v___x_722_ = v_x_717_;
v_isShared_723_ = v_isSharedCheck_743_;
goto v_resetjp_721_;
}
else
{
lean_inc(v_tail_720_);
lean_inc(v_value_719_);
lean_inc(v_key_718_);
lean_dec(v_x_717_);
v___x_722_ = lean_box(0);
v_isShared_723_ = v_isSharedCheck_743_;
goto v_resetjp_721_;
}
v_resetjp_721_:
{
lean_object* v___x_724_; uint64_t v___x_725_; uint64_t v___x_726_; uint64_t v___x_727_; uint64_t v_fold_728_; uint64_t v___x_729_; uint64_t v___x_730_; uint64_t v___x_731_; size_t v___x_732_; size_t v___x_733_; size_t v___x_734_; size_t v___x_735_; size_t v___x_736_; lean_object* v___x_737_; lean_object* v___x_739_; 
v___x_724_ = lean_array_get_size(v_x_716_);
v___x_725_ = lean_uint64_of_nat(v_key_718_);
v___x_726_ = 32ULL;
v___x_727_ = lean_uint64_shift_right(v___x_725_, v___x_726_);
v_fold_728_ = lean_uint64_xor(v___x_725_, v___x_727_);
v___x_729_ = 16ULL;
v___x_730_ = lean_uint64_shift_right(v_fold_728_, v___x_729_);
v___x_731_ = lean_uint64_xor(v_fold_728_, v___x_730_);
v___x_732_ = lean_uint64_to_usize(v___x_731_);
v___x_733_ = lean_usize_of_nat(v___x_724_);
v___x_734_ = ((size_t)1ULL);
v___x_735_ = lean_usize_sub(v___x_733_, v___x_734_);
v___x_736_ = lean_usize_land(v___x_732_, v___x_735_);
v___x_737_ = lean_array_uget_borrowed(v_x_716_, v___x_736_);
lean_inc(v___x_737_);
if (v_isShared_723_ == 0)
{
lean_ctor_set(v___x_722_, 2, v___x_737_);
v___x_739_ = v___x_722_;
goto v_reusejp_738_;
}
else
{
lean_object* v_reuseFailAlloc_742_; 
v_reuseFailAlloc_742_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_742_, 0, v_key_718_);
lean_ctor_set(v_reuseFailAlloc_742_, 1, v_value_719_);
lean_ctor_set(v_reuseFailAlloc_742_, 2, v___x_737_);
v___x_739_ = v_reuseFailAlloc_742_;
goto v_reusejp_738_;
}
v_reusejp_738_:
{
lean_object* v___x_740_; 
v___x_740_ = lean_array_uset(v_x_716_, v___x_736_, v___x_739_);
v_x_716_ = v___x_740_;
v_x_717_ = v_tail_720_;
goto _start;
}
}
}
else
{
return v_x_716_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__12_spec__15___redArg(lean_object* v_i_744_, lean_object* v_source_745_, lean_object* v_target_746_){
_start:
{
lean_object* v___x_747_; uint8_t v___x_748_; 
v___x_747_ = lean_array_get_size(v_source_745_);
v___x_748_ = lean_nat_dec_lt(v_i_744_, v___x_747_);
if (v___x_748_ == 0)
{
lean_dec_ref(v_source_745_);
lean_dec(v_i_744_);
return v_target_746_;
}
else
{
lean_object* v_xs_749_; lean_object* v_es_750_; lean_object* v___x_751_; lean_object* v_source_752_; lean_object* v_target_753_; lean_object* v___x_754_; lean_object* v___x_755_; 
v_xs_749_ = lean_ensure_exclusive_array(v_source_745_);
v_es_750_ = lean_array_fget_borrowed(v_xs_749_, v_i_744_);
v___x_751_ = lean_box(0);
v_source_752_ = lean_array_fset_exclusive_no_dec(v_xs_749_, v_i_744_, v___x_751_);
v_target_753_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__12_spec__15_spec__33___redArg(v_target_746_, v_es_750_);
v___x_754_ = lean_unsigned_to_nat(1u);
v___x_755_ = lean_nat_add(v_i_744_, v___x_754_);
lean_dec(v_i_744_);
v_i_744_ = v___x_755_;
v_source_745_ = v_source_752_;
v_target_746_ = v_target_753_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__12___redArg(lean_object* v_data_757_){
_start:
{
lean_object* v___x_758_; lean_object* v___x_759_; lean_object* v_nbuckets_760_; lean_object* v___x_761_; lean_object* v___x_762_; lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___x_765_; 
v___x_758_ = lean_array_get_size(v_data_757_);
v___x_759_ = lean_unsigned_to_nat(2u);
v_nbuckets_760_ = lean_nat_mul(v___x_758_, v___x_759_);
v___x_761_ = lean_unsigned_to_nat(0u);
v___x_762_ = lean_box(0);
v___x_763_ = lean_mk_array(v_nbuckets_760_, v___x_762_);
v___x_764_ = lean_array_propagate_mark(v_data_757_, v___x_763_);
v___x_765_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__12_spec__15___redArg(v___x_761_, v_data_757_, v___x_764_);
return v___x_765_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__11___redArg(lean_object* v_a_766_, lean_object* v_x_767_){
_start:
{
if (!lean_is_scalar(v_x_767_))
{
lean_object* v_key_769_; lean_object* v_tail_770_; uint8_t v___x_771_; 
v_key_769_ = lean_ctor_get(v_x_767_, 0);
v_tail_770_ = lean_ctor_get(v_x_767_, 2);
v___x_771_ = lean_nat_dec_eq(v_key_769_, v_a_766_);
if (v___x_771_ == 0)
{
v_x_767_ = v_tail_770_;
goto _start;
}
else
{
return v___x_771_;
}
}
else
{
uint8_t v___x_768_; 
v___x_768_ = 0;
return v___x_768_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__11___redArg___boxed(lean_object* v_a_773_, lean_object* v_x_774_){
_start:
{
uint8_t v_res_775_; lean_object* v_r_776_; 
v_res_775_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__11___redArg(v_a_773_, v_x_774_);
lean_dec(v_x_774_);
lean_dec(v_a_773_);
v_r_776_ = lean_box(v_res_775_);
return v_r_776_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__13___redArg(lean_object* v_a_777_, lean_object* v_b_778_, lean_object* v_x_779_){
_start:
{
if (!lean_is_scalar(v_x_779_))
{
lean_object* v_key_780_; lean_object* v_value_781_; lean_object* v_tail_782_; lean_object* v___x_784_; uint8_t v_isShared_785_; uint8_t v_isSharedCheck_794_; 
v_key_780_ = lean_ctor_get(v_x_779_, 0);
v_value_781_ = lean_ctor_get(v_x_779_, 1);
v_tail_782_ = lean_ctor_get(v_x_779_, 2);
v_isSharedCheck_794_ = !lean_is_exclusive(v_x_779_);
if (v_isSharedCheck_794_ == 0)
{
v___x_784_ = v_x_779_;
v_isShared_785_ = v_isSharedCheck_794_;
goto v_resetjp_783_;
}
else
{
lean_inc(v_tail_782_);
lean_inc(v_value_781_);
lean_inc(v_key_780_);
lean_dec(v_x_779_);
v___x_784_ = lean_box(0);
v_isShared_785_ = v_isSharedCheck_794_;
goto v_resetjp_783_;
}
v_resetjp_783_:
{
uint8_t v___x_786_; 
v___x_786_ = lean_nat_dec_eq(v_key_780_, v_a_777_);
if (v___x_786_ == 0)
{
lean_object* v___x_787_; lean_object* v___x_789_; 
v___x_787_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__13___redArg(v_a_777_, v_b_778_, v_tail_782_);
if (v_isShared_785_ == 0)
{
lean_ctor_set(v___x_784_, 2, v___x_787_);
v___x_789_ = v___x_784_;
goto v_reusejp_788_;
}
else
{
lean_object* v_reuseFailAlloc_790_; 
v_reuseFailAlloc_790_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_790_, 0, v_key_780_);
lean_ctor_set(v_reuseFailAlloc_790_, 1, v_value_781_);
lean_ctor_set(v_reuseFailAlloc_790_, 2, v___x_787_);
v___x_789_ = v_reuseFailAlloc_790_;
goto v_reusejp_788_;
}
v_reusejp_788_:
{
return v___x_789_;
}
}
else
{
lean_object* v___x_792_; 
lean_dec(v_value_781_);
lean_dec(v_key_780_);
if (v_isShared_785_ == 0)
{
lean_ctor_set(v___x_784_, 1, v_b_778_);
lean_ctor_set(v___x_784_, 0, v_a_777_);
v___x_792_ = v___x_784_;
goto v_reusejp_791_;
}
else
{
lean_object* v_reuseFailAlloc_793_; 
v_reuseFailAlloc_793_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_793_, 0, v_a_777_);
lean_ctor_set(v_reuseFailAlloc_793_, 1, v_b_778_);
lean_ctor_set(v_reuseFailAlloc_793_, 2, v_tail_782_);
v___x_792_ = v_reuseFailAlloc_793_;
goto v_reusejp_791_;
}
v_reusejp_791_:
{
return v___x_792_;
}
}
}
}
else
{
lean_dec(v_b_778_);
lean_dec(v_a_777_);
return v_x_779_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5___redArg(lean_object* v_m_795_, lean_object* v_a_796_, lean_object* v_b_797_){
_start:
{
lean_object* v_size_798_; lean_object* v_buckets_799_; lean_object* v___x_801_; uint8_t v_isShared_802_; uint8_t v_isSharedCheck_842_; 
v_size_798_ = lean_ctor_get(v_m_795_, 0);
v_buckets_799_ = lean_ctor_get(v_m_795_, 1);
v_isSharedCheck_842_ = !lean_is_exclusive(v_m_795_);
if (v_isSharedCheck_842_ == 0)
{
v___x_801_ = v_m_795_;
v_isShared_802_ = v_isSharedCheck_842_;
goto v_resetjp_800_;
}
else
{
lean_inc(v_buckets_799_);
lean_inc(v_size_798_);
lean_dec(v_m_795_);
v___x_801_ = lean_box(0);
v_isShared_802_ = v_isSharedCheck_842_;
goto v_resetjp_800_;
}
v_resetjp_800_:
{
lean_object* v___x_803_; uint64_t v___x_804_; uint64_t v___x_805_; uint64_t v___x_806_; uint64_t v_fold_807_; uint64_t v___x_808_; uint64_t v___x_809_; uint64_t v___x_810_; size_t v___x_811_; size_t v___x_812_; size_t v___x_813_; size_t v___x_814_; size_t v___x_815_; lean_object* v_bkt_816_; uint8_t v___x_817_; 
v___x_803_ = lean_array_get_size(v_buckets_799_);
v___x_804_ = lean_uint64_of_nat(v_a_796_);
v___x_805_ = 32ULL;
v___x_806_ = lean_uint64_shift_right(v___x_804_, v___x_805_);
v_fold_807_ = lean_uint64_xor(v___x_804_, v___x_806_);
v___x_808_ = 16ULL;
v___x_809_ = lean_uint64_shift_right(v_fold_807_, v___x_808_);
v___x_810_ = lean_uint64_xor(v_fold_807_, v___x_809_);
v___x_811_ = lean_uint64_to_usize(v___x_810_);
v___x_812_ = lean_usize_of_nat(v___x_803_);
v___x_813_ = ((size_t)1ULL);
v___x_814_ = lean_usize_sub(v___x_812_, v___x_813_);
v___x_815_ = lean_usize_land(v___x_811_, v___x_814_);
v_bkt_816_ = lean_array_uget_borrowed(v_buckets_799_, v___x_815_);
v___x_817_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__11___redArg(v_a_796_, v_bkt_816_);
if (v___x_817_ == 0)
{
lean_object* v___x_818_; lean_object* v_size_x27_819_; lean_object* v___x_820_; lean_object* v_buckets_x27_821_; lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; uint8_t v___x_827_; 
v___x_818_ = lean_unsigned_to_nat(1u);
v_size_x27_819_ = lean_nat_add(v_size_798_, v___x_818_);
lean_dec(v_size_798_);
lean_inc(v_bkt_816_);
v___x_820_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_820_, 0, v_a_796_);
lean_ctor_set(v___x_820_, 1, v_b_797_);
lean_ctor_set(v___x_820_, 2, v_bkt_816_);
v_buckets_x27_821_ = lean_array_uset(v_buckets_799_, v___x_815_, v___x_820_);
v___x_822_ = lean_unsigned_to_nat(4u);
v___x_823_ = lean_nat_mul(v_size_x27_819_, v___x_822_);
v___x_824_ = lean_unsigned_to_nat(3u);
v___x_825_ = lean_nat_div(v___x_823_, v___x_824_);
lean_dec(v___x_823_);
v___x_826_ = lean_array_get_size(v_buckets_x27_821_);
v___x_827_ = lean_nat_dec_le(v___x_825_, v___x_826_);
lean_dec(v___x_825_);
if (v___x_827_ == 0)
{
lean_object* v_val_828_; lean_object* v___x_830_; 
v_val_828_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__12___redArg(v_buckets_x27_821_);
if (v_isShared_802_ == 0)
{
lean_ctor_set(v___x_801_, 1, v_val_828_);
lean_ctor_set(v___x_801_, 0, v_size_x27_819_);
v___x_830_ = v___x_801_;
goto v_reusejp_829_;
}
else
{
lean_object* v_reuseFailAlloc_831_; 
v_reuseFailAlloc_831_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_831_, 0, v_size_x27_819_);
lean_ctor_set(v_reuseFailAlloc_831_, 1, v_val_828_);
v___x_830_ = v_reuseFailAlloc_831_;
goto v_reusejp_829_;
}
v_reusejp_829_:
{
return v___x_830_;
}
}
else
{
lean_object* v___x_833_; 
if (v_isShared_802_ == 0)
{
lean_ctor_set(v___x_801_, 1, v_buckets_x27_821_);
lean_ctor_set(v___x_801_, 0, v_size_x27_819_);
v___x_833_ = v___x_801_;
goto v_reusejp_832_;
}
else
{
lean_object* v_reuseFailAlloc_834_; 
v_reuseFailAlloc_834_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_834_, 0, v_size_x27_819_);
lean_ctor_set(v_reuseFailAlloc_834_, 1, v_buckets_x27_821_);
v___x_833_ = v_reuseFailAlloc_834_;
goto v_reusejp_832_;
}
v_reusejp_832_:
{
return v___x_833_;
}
}
}
else
{
lean_object* v___x_835_; lean_object* v_buckets_x27_836_; lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v___x_840_; 
lean_inc(v_bkt_816_);
v___x_835_ = lean_box(0);
v_buckets_x27_836_ = lean_array_uset(v_buckets_799_, v___x_815_, v___x_835_);
v___x_837_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__13___redArg(v_a_796_, v_b_797_, v_bkt_816_);
v___x_838_ = lean_array_uset(v_buckets_x27_836_, v___x_815_, v___x_837_);
if (v_isShared_802_ == 0)
{
lean_ctor_set(v___x_801_, 1, v___x_838_);
v___x_840_ = v___x_801_;
goto v_reusejp_839_;
}
else
{
lean_object* v_reuseFailAlloc_841_; 
v_reuseFailAlloc_841_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_841_, 0, v_size_798_);
lean_ctor_set(v_reuseFailAlloc_841_, 1, v___x_838_);
v___x_840_ = v_reuseFailAlloc_841_;
goto v_reusejp_839_;
}
v_reusejp_839_:
{
return v___x_840_;
}
}
}
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__4_spec__9(lean_object* v_a_843_, lean_object* v_as_844_, size_t v_i_845_, size_t v_stop_846_){
_start:
{
uint8_t v___x_847_; 
v___x_847_ = lean_usize_dec_eq(v_i_845_, v_stop_846_);
if (v___x_847_ == 0)
{
lean_object* v___x_848_; uint8_t v___x_849_; 
v___x_848_ = lean_array_uget_borrowed(v_as_844_, v_i_845_);
v___x_849_ = lean_name_eq(v_a_843_, v___x_848_);
if (v___x_849_ == 0)
{
size_t v___x_850_; size_t v___x_851_; 
v___x_850_ = ((size_t)1ULL);
v___x_851_ = lean_usize_add(v_i_845_, v___x_850_);
v_i_845_ = v___x_851_;
goto _start;
}
else
{
return v___x_849_;
}
}
else
{
uint8_t v___x_853_; 
v___x_853_ = 0;
return v___x_853_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__4_spec__9___boxed(lean_object* v_a_854_, lean_object* v_as_855_, lean_object* v_i_856_, lean_object* v_stop_857_){
_start:
{
size_t v_i_boxed_858_; size_t v_stop_boxed_859_; uint8_t v_res_860_; lean_object* v_r_861_; 
v_i_boxed_858_ = lean_unbox_usize(v_i_856_);
lean_dec(v_i_856_);
v_stop_boxed_859_ = lean_unbox_usize(v_stop_857_);
lean_dec(v_stop_857_);
v_res_860_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__4_spec__9(v_a_854_, v_as_855_, v_i_boxed_858_, v_stop_boxed_859_);
lean_dec_ref(v_as_855_);
lean_dec(v_a_854_);
v_r_861_ = lean_box(v_res_860_);
return v_r_861_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__4(lean_object* v_as_862_, lean_object* v_a_863_){
_start:
{
lean_object* v___x_864_; lean_object* v___x_865_; uint8_t v___x_866_; 
v___x_864_ = lean_unsigned_to_nat(0u);
v___x_865_ = lean_array_get_size(v_as_862_);
v___x_866_ = lean_nat_dec_lt(v___x_864_, v___x_865_);
if (v___x_866_ == 0)
{
return v___x_866_;
}
else
{
size_t v___x_867_; size_t v___x_868_; uint8_t v___x_869_; 
v___x_867_ = ((size_t)0ULL);
v___x_868_ = lean_usize_of_nat(v___x_865_);
v___x_869_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__4_spec__9(v_a_863_, v_as_862_, v___x_867_, v___x_868_);
return v___x_869_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__4___boxed(lean_object* v_as_870_, lean_object* v_a_871_){
_start:
{
uint8_t v_res_872_; lean_object* v_r_873_; 
v_res_872_ = l_Array_contains___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__4(v_as_870_, v_a_871_);
lean_dec(v_a_871_);
lean_dec_ref(v_as_870_);
v_r_873_ = lean_box(v_res_872_);
return v_r_873_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3_spec__7___redArg(lean_object* v_a_874_, lean_object* v_fallback_875_, lean_object* v_x_876_){
_start:
{
if (!lean_is_scalar(v_x_876_))
{
lean_object* v_key_877_; lean_object* v_value_878_; lean_object* v_tail_879_; uint8_t v___x_880_; 
v_key_877_ = lean_ctor_get(v_x_876_, 0);
v_value_878_ = lean_ctor_get(v_x_876_, 1);
v_tail_879_ = lean_ctor_get(v_x_876_, 2);
v___x_880_ = lean_nat_dec_eq(v_key_877_, v_a_874_);
if (v___x_880_ == 0)
{
v_x_876_ = v_tail_879_;
goto _start;
}
else
{
lean_inc(v_value_878_);
return v_value_878_;
}
}
else
{
lean_inc(v_fallback_875_);
return v_fallback_875_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3_spec__7___redArg___boxed(lean_object* v_a_882_, lean_object* v_fallback_883_, lean_object* v_x_884_){
_start:
{
lean_object* v_res_885_; 
v_res_885_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3_spec__7___redArg(v_a_882_, v_fallback_883_, v_x_884_);
lean_dec(v_x_884_);
lean_dec(v_fallback_883_);
lean_dec(v_a_882_);
return v_res_885_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3___redArg(lean_object* v_m_886_, lean_object* v_a_887_, lean_object* v_fallback_888_){
_start:
{
lean_object* v_buckets_889_; lean_object* v___x_890_; uint64_t v___x_891_; uint64_t v___x_892_; uint64_t v___x_893_; uint64_t v_fold_894_; uint64_t v___x_895_; uint64_t v___x_896_; uint64_t v___x_897_; size_t v___x_898_; size_t v___x_899_; size_t v___x_900_; size_t v___x_901_; size_t v___x_902_; lean_object* v___x_903_; lean_object* v___x_904_; 
v_buckets_889_ = lean_ctor_get(v_m_886_, 1);
v___x_890_ = lean_array_get_size(v_buckets_889_);
v___x_891_ = lean_uint64_of_nat(v_a_887_);
v___x_892_ = 32ULL;
v___x_893_ = lean_uint64_shift_right(v___x_891_, v___x_892_);
v_fold_894_ = lean_uint64_xor(v___x_891_, v___x_893_);
v___x_895_ = 16ULL;
v___x_896_ = lean_uint64_shift_right(v_fold_894_, v___x_895_);
v___x_897_ = lean_uint64_xor(v_fold_894_, v___x_896_);
v___x_898_ = lean_uint64_to_usize(v___x_897_);
v___x_899_ = lean_usize_of_nat(v___x_890_);
v___x_900_ = ((size_t)1ULL);
v___x_901_ = lean_usize_sub(v___x_899_, v___x_900_);
v___x_902_ = lean_usize_land(v___x_898_, v___x_901_);
v___x_903_ = lean_array_uget_borrowed(v_buckets_889_, v___x_902_);
v___x_904_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3_spec__7___redArg(v_a_887_, v_fallback_888_, v___x_903_);
return v___x_904_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3___redArg___boxed(lean_object* v_m_905_, lean_object* v_a_906_, lean_object* v_fallback_907_){
_start:
{
lean_object* v_res_908_; 
v_res_908_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3___redArg(v_m_905_, v_a_906_, v_fallback_907_);
lean_dec(v_fallback_907_);
lean_dec(v_a_906_);
lean_dec_ref(v_m_905_);
return v_res_908_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__6(lean_object* v_as_911_, size_t v_sz_912_, size_t v_i_913_, lean_object* v_b_914_){
_start:
{
lean_object* v_a_917_; uint8_t v___x_922_; 
v___x_922_ = lean_usize_dec_lt(v_i_913_, v_sz_912_);
if (v___x_922_ == 0)
{
uint8_t v_tag_923_; 
v_tag_923_ = 0;
struct lean_results_1 _res = {v_b_914_, v_tag_923_};
return _res;
}
else
{
lean_object* v_a_924_; lean_object* v_fst_925_; lean_object* v_snd_926_; lean_object* v___x_927_; lean_object* v___x_928_; uint8_t v___x_929_; 
v_a_924_ = lean_array_uget_borrowed(v_as_911_, v_i_913_);
v_fst_925_ = lean_ctor_get(v_a_924_, 0);
v_snd_926_ = lean_ctor_get(v_a_924_, 1);
v___x_927_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__6___closed__0));
v___x_928_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3___redArg(v_b_914_, v_fst_925_, v___x_927_);
v___x_929_ = l_Array_contains___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__4(v___x_928_, v_snd_926_);
if (v___x_929_ == 0)
{
lean_object* v___x_930_; lean_object* v___x_931_; 
lean_inc(v_snd_926_);
v___x_930_ = lean_array_push(v___x_928_, v_snd_926_);
lean_inc(v_fst_925_);
v___x_931_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5___redArg(v_b_914_, v_fst_925_, v___x_930_);
v_a_917_ = v___x_931_;
goto v___jp_916_;
}
else
{
lean_dec(v___x_928_);
v_a_917_ = v_b_914_;
goto v___jp_916_;
}
}
v___jp_916_:
{
size_t v___x_918_; size_t v___x_919_; 
v___x_918_ = ((size_t)1ULL);
v___x_919_ = lean_usize_add(v_i_913_, v___x_918_);
v_i_913_ = v___x_919_;
v_b_914_ = v_a_917_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__6___boxed(lean_object* v_as_932_, lean_object* v_sz_933_, lean_object* v_i_934_, lean_object* v_b_935_, lean_object* v___y_936_){
_start:
{
size_t v_sz_boxed_937_; size_t v_i_boxed_938_; lean_object* v_res_939_; 
v_sz_boxed_937_ = lean_unbox_usize(v_sz_933_);
lean_dec(v_sz_933_);
v_i_boxed_938_ = lean_unbox_usize(v_i_934_);
lean_dec(v_i_934_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__6(v_as_932_, v_sz_boxed_937_, v_i_boxed_938_, v_b_935_);
v_res_939_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_939_, 0, _res.v0);
}
lean_dec_ref(v_as_932_);
return v_res_939_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_print___at___00IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13_spec__22(lean_object* v_s_940_){
_start:
{
lean_object* v___x_942_; lean_object* v_putStr_943_; lean_object* v___x_944_; 
v___x_942_ = lean_get_stdout();
v_putStr_943_ = lean_ctor_get(v___x_942_, 4);
lean_inc_ref(v_putStr_943_);
lean_dec_ref(v___x_942_);
v___x_944_ = lean_apply_2(v_putStr_943_, v_s_940_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_944_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_944_);
lean_dec_ref(v___x_944_);
return _res;
}
}
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13_spec__22___boxed(lean_object* v_s_945_, lean_object* v_a_946_){
_start:
{
lean_object* v_res_947_; 
{
struct lean_results_1 _res = l_IO_print___at___00IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13_spec__22(v_s_945_);
v_res_947_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_947_, 0, _res.v0);
}
return v_res_947_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13(lean_object* v_s_948_){
_start:
{
uint32_t v___x_950_; lean_object* v___x_951_; 
v___x_950_ = 10;
v___x_951_ = lean_string_push(v_s_948_, v___x_950_);
return l_IO_print___at___00IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13_spec__22(v___x_951_);
}
}
LEAN_EXPORT lean_object* l_IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13___boxed(lean_object* v_s_954_, lean_object* v_a_955_){
_start:
{
lean_object* v_res_956_; 
{
struct lean_results_1 _res = l_IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13(v_s_954_);
v_res_956_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_956_, 0, _res.v0);
}
return v_res_956_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__12___lam__0(uint8_t v___x_957_, lean_object* v_a_958_, lean_object* v_b_959_){
_start:
{
lean_object* v___x_960_; lean_object* v___x_961_; uint8_t v___x_962_; 
v___x_960_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_a_958_, v___x_957_);
v___x_961_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_b_959_, v___x_957_);
v___x_962_ = lean_string_dec_lt(v___x_960_, v___x_961_);
lean_dec_ref(v___x_961_);
lean_dec_ref(v___x_960_);
return v___x_962_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__12___lam__0___boxed(lean_object* v___x_963_, lean_object* v_a_964_, lean_object* v_b_965_){
_start:
{
uint8_t v___x_10564__boxed_966_; uint8_t v_res_967_; lean_object* v_r_968_; 
v___x_10564__boxed_966_ = lean_unbox(v___x_963_);
v_res_967_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__12___lam__0(v___x_10564__boxed_966_, v_a_964_, v_b_965_);
v_r_968_ = lean_box(v_res_967_);
return v_r_968_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__10(lean_object* v___x_971_, lean_object* v___x_972_, lean_object* v___x_973_, size_t v_sz_974_, size_t v_i_975_, lean_object* v_bs_976_){
_start:
{
uint8_t v___x_977_; 
v___x_977_ = lean_usize_dec_lt(v_i_975_, v_sz_974_);
if (v___x_977_ == 0)
{
lean_dec_ref(v___x_971_);
return v_bs_976_;
}
else
{
uint8_t v___x_978_; lean_object* v_v_979_; lean_object* v___x_980_; lean_object* v_bs_x27_981_; lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v___x_984_; lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v___x_989_; size_t v___x_990_; size_t v___x_991_; lean_object* v___x_992_; 
v___x_978_ = lean_nat_dec_lt(v___x_972_, v___x_973_);
v_v_979_ = lean_array_uget(v_bs_976_, v_i_975_);
v___x_980_ = lean_unsigned_to_nat(0u);
v_bs_x27_981_ = lean_array_uset(v_bs_976_, v_i_975_, v___x_980_);
v___x_982_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__10___closed__0));
lean_inc_ref(v___x_971_);
v___x_983_ = lean_string_append(v___x_971_, v___x_982_);
v___x_984_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_v_979_, v___x_978_);
v___x_985_ = lean_string_append(v___x_983_, v___x_984_);
lean_dec_ref(v___x_984_);
v___x_986_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__10___closed__1));
v___x_987_ = lean_string_append(v___x_985_, v___x_986_);
v___x_988_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordedMarker___closed__0));
v___x_989_ = lean_string_append(v___x_987_, v___x_988_);
v___x_990_ = ((size_t)1ULL);
v___x_991_ = lean_usize_add(v_i_975_, v___x_990_);
v___x_992_ = lean_array_uset(v_bs_x27_981_, v_i_975_, v___x_989_);
v_i_975_ = v___x_991_;
v_bs_976_ = v___x_992_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__10___boxed(lean_object* v___x_994_, lean_object* v___x_995_, lean_object* v___x_996_, lean_object* v_sz_997_, lean_object* v_i_998_, lean_object* v_bs_999_){
_start:
{
size_t v_sz_boxed_1000_; size_t v_i_boxed_1001_; lean_object* v_res_1002_; 
v_sz_boxed_1000_ = lean_unbox_usize(v_sz_997_);
lean_dec(v_sz_997_);
v_i_boxed_1001_ = lean_unbox_usize(v_i_998_);
lean_dec(v_i_998_);
v_res_1002_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__10(v___x_994_, v___x_995_, v___x_996_, v_sz_boxed_1000_, v_i_boxed_1001_, v_bs_999_);
lean_dec(v___x_996_);
lean_dec(v___x_995_);
return v_res_1002_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg___lam__0(uint8_t v___x_1003_, lean_object* v_a_1004_, lean_object* v_b_1005_){
_start:
{
lean_object* v___x_1006_; lean_object* v___x_1007_; uint8_t v___x_1008_; 
v___x_1006_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_a_1004_, v___x_1003_);
v___x_1007_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_b_1005_, v___x_1003_);
v___x_1008_ = lean_string_dec_lt(v___x_1006_, v___x_1007_);
lean_dec_ref(v___x_1007_);
lean_dec_ref(v___x_1006_);
return v___x_1008_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg___lam__0___boxed(lean_object* v___x_1009_, lean_object* v_a_1010_, lean_object* v_b_1011_){
_start:
{
uint8_t v___x_10619__boxed_1012_; uint8_t v_res_1013_; lean_object* v_r_1014_; 
v___x_10619__boxed_1012_ = lean_unbox(v___x_1009_);
v_res_1013_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg___lam__0(v___x_10619__boxed_1012_, v_a_1010_, v_b_1011_);
v_r_1014_ = lean_box(v_res_1013_);
return v_r_1014_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg(lean_object* v___x_1015_, lean_object* v___x_1016_, lean_object* v_as_1017_, size_t v_lo_1018_, size_t v_hi_1019_, size_t v_i_1020_, size_t v_k_1021_){
_start:
{
uint8_t v___x_1022_; 
v___x_1022_ = lean_usize_dec_lt(v_k_1021_, v_hi_1019_);
if (v___x_1022_ == 0)
{
uint8_t v___x_1023_; 
v___x_1023_ = lean_usize_dec_eq(v_lo_1018_, v_hi_1019_);
if (v___x_1023_ == 0)
{
lean_object* v_as_1024_; uint8_t v___x_1025_; 
v_as_1024_ = lean_array_uswap(v_as_1017_, v_i_1020_, v_hi_1019_);
v___x_1025_ = lean_usize_dec_le(v_hi_1019_, v_i_1020_);
if (v___x_1025_ == 0)
{
lean_object* v___x_1026_; size_t v___x_1027_; size_t v___x_1028_; 
v___x_1026_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg(v___x_1015_, v___x_1016_, v_as_1024_, v_lo_1018_, v_i_1020_, v_lo_1018_, v_lo_1018_);
v___x_1027_ = ((size_t)1ULL);
v___x_1028_ = lean_usize_add(v_i_1020_, v___x_1027_);
v_as_1017_ = v___x_1026_;
v_lo_1018_ = v___x_1028_;
v_i_1020_ = v___x_1028_;
v_k_1021_ = v___x_1028_;
goto _start;
}
else
{
return v_as_1024_;
}
}
else
{
return v_as_1017_;
}
}
else
{
uint8_t v___x_1030_; lean_object* v___y_1032_; uint8_t v___x_1044_; 
v___x_1030_ = lean_nat_dec_lt(v___x_1015_, v___x_1016_);
v___x_1044_ = lean_usize_dec_eq(v_k_1021_, v_lo_1018_);
if (v___x_1044_ == 0)
{
v___y_1032_ = v_as_1017_;
goto v___jp_1031_;
}
else
{
size_t v___x_1045_; size_t v___x_1046_; size_t v___x_1047_; size_t v_mid_1048_; lean_object* v___y_1050_; lean_object* v___y_1056_; lean_object* v___x_1061_; lean_object* v___x_1062_; uint8_t v___x_1063_; 
v___x_1045_ = lean_usize_sub(v_hi_1019_, v_lo_1018_);
v___x_1046_ = ((size_t)1ULL);
v___x_1047_ = lean_usize_shift_right(v___x_1045_, v___x_1046_);
v_mid_1048_ = lean_usize_add(v_lo_1018_, v___x_1047_);
v___x_1061_ = lean_array_uget_borrowed(v_as_1017_, v_mid_1048_);
v___x_1062_ = lean_array_uget_borrowed(v_as_1017_, v_lo_1018_);
lean_inc(v___x_1062_);
lean_inc(v___x_1061_);
v___x_1063_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg___lam__0(v___x_1030_, v___x_1061_, v___x_1062_);
if (v___x_1063_ == 0)
{
v___y_1056_ = v_as_1017_;
goto v___jp_1055_;
}
else
{
lean_object* v___x_1064_; 
v___x_1064_ = lean_array_uswap(v_as_1017_, v_lo_1018_, v_mid_1048_);
v___y_1056_ = v___x_1064_;
goto v___jp_1055_;
}
v___jp_1049_:
{
lean_object* v___x_1051_; lean_object* v___x_1052_; uint8_t v___x_1053_; 
v___x_1051_ = lean_array_uget_borrowed(v___y_1050_, v_mid_1048_);
v___x_1052_ = lean_array_uget_borrowed(v___y_1050_, v_hi_1019_);
lean_inc(v___x_1052_);
lean_inc(v___x_1051_);
v___x_1053_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg___lam__0(v___x_1030_, v___x_1051_, v___x_1052_);
if (v___x_1053_ == 0)
{
v___y_1032_ = v___y_1050_;
goto v___jp_1031_;
}
else
{
lean_object* v___x_1054_; 
v___x_1054_ = lean_array_uswap(v___y_1050_, v_mid_1048_, v_hi_1019_);
v___y_1032_ = v___x_1054_;
goto v___jp_1031_;
}
}
v___jp_1055_:
{
lean_object* v___x_1057_; lean_object* v___x_1058_; uint8_t v___x_1059_; 
v___x_1057_ = lean_array_uget_borrowed(v___y_1056_, v_hi_1019_);
v___x_1058_ = lean_array_uget_borrowed(v___y_1056_, v_lo_1018_);
lean_inc(v___x_1058_);
lean_inc(v___x_1057_);
v___x_1059_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg___lam__0(v___x_1030_, v___x_1057_, v___x_1058_);
if (v___x_1059_ == 0)
{
v___y_1050_ = v___y_1056_;
goto v___jp_1049_;
}
else
{
lean_object* v___x_1060_; 
v___x_1060_ = lean_array_uswap(v___y_1056_, v_lo_1018_, v_hi_1019_);
v___y_1050_ = v___x_1060_;
goto v___jp_1049_;
}
}
}
v___jp_1031_:
{
lean_object* v___x_1033_; lean_object* v___x_1034_; uint8_t v___x_1035_; 
v___x_1033_ = lean_array_uget_borrowed(v___y_1032_, v_k_1021_);
v___x_1034_ = lean_array_uget_borrowed(v___y_1032_, v_hi_1019_);
lean_inc(v___x_1034_);
lean_inc(v___x_1033_);
v___x_1035_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg___lam__0(v___x_1030_, v___x_1033_, v___x_1034_);
if (v___x_1035_ == 0)
{
size_t v___x_1036_; size_t v___x_1037_; 
v___x_1036_ = ((size_t)1ULL);
v___x_1037_ = lean_usize_add(v_k_1021_, v___x_1036_);
v_as_1017_ = v___y_1032_;
v_k_1021_ = v___x_1037_;
goto _start;
}
else
{
lean_object* v___x_1039_; size_t v___x_1040_; size_t v___x_1041_; size_t v___x_1042_; 
v___x_1039_ = lean_array_uswap(v___y_1032_, v_i_1020_, v_k_1021_);
v___x_1040_ = ((size_t)1ULL);
v___x_1041_ = lean_usize_add(v_i_1020_, v___x_1040_);
v___x_1042_ = lean_usize_add(v_k_1021_, v___x_1040_);
v_as_1017_ = v___x_1039_;
v_i_1020_ = v___x_1041_;
v_k_1021_ = v___x_1042_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg___boxed(lean_object* v___x_1065_, lean_object* v___x_1066_, lean_object* v_as_1067_, lean_object* v_lo_1068_, lean_object* v_hi_1069_, lean_object* v_i_1070_, lean_object* v_k_1071_){
_start:
{
size_t v_lo_boxed_1072_; size_t v_hi_boxed_1073_; size_t v_i_boxed_1074_; size_t v_k_boxed_1075_; lean_object* v_res_1076_; 
v_lo_boxed_1072_ = lean_unbox_usize(v_lo_1068_);
lean_dec(v_lo_1068_);
v_hi_boxed_1073_ = lean_unbox_usize(v_hi_1069_);
lean_dec(v_hi_1069_);
v_i_boxed_1074_ = lean_unbox_usize(v_i_1070_);
lean_dec(v_i_1070_);
v_k_boxed_1075_ = lean_unbox_usize(v_k_1071_);
lean_dec(v_k_1071_);
v_res_1076_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg(v___x_1065_, v___x_1066_, v_as_1067_, v_lo_boxed_1072_, v_hi_boxed_1073_, v_i_boxed_1074_, v_k_boxed_1075_);
lean_dec(v___x_1066_);
lean_dec(v___x_1065_);
return v_res_1076_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__12(lean_object* v_as_1077_, size_t v_sz_1078_, size_t v_i_1079_, lean_object* v_b_1080_){
_start:
{
lean_object* v_a_1083_; uint8_t v___x_1088_; 
v___x_1088_ = lean_usize_dec_lt(v_i_1079_, v_sz_1078_);
if (v___x_1088_ == 0)
{
uint8_t v_tag_1089_; 
v_tag_1089_ = 0;
struct lean_results_1 _res = {v_b_1080_, v_tag_1089_};
return _res;
}
else
{
lean_object* v_a_1090_; lean_object* v_fst_1091_; lean_object* v_snd_1092_; lean_object* v_fst_1093_; lean_object* v_snd_1094_; lean_object* v___x_1096_; uint8_t v_isShared_1097_; uint8_t v_isSharedCheck_1141_; 
v_a_1090_ = lean_array_uget_borrowed(v_as_1077_, v_i_1079_);
v_fst_1091_ = lean_ctor_get(v_a_1090_, 0);
v_snd_1092_ = lean_ctor_get(v_a_1090_, 1);
v_fst_1093_ = lean_ctor_get(v_b_1080_, 0);
v_snd_1094_ = lean_ctor_get(v_b_1080_, 1);
v_isSharedCheck_1141_ = !lean_is_exclusive(v_b_1080_);
if (v_isSharedCheck_1141_ == 0)
{
v___x_1096_ = v_b_1080_;
v_isShared_1097_ = v_isSharedCheck_1141_;
goto v_resetjp_1095_;
}
else
{
lean_inc(v_snd_1094_);
lean_inc(v_fst_1093_);
lean_dec(v_b_1080_);
v___x_1096_ = lean_box(0);
v_isShared_1097_ = v_isSharedCheck_1141_;
goto v_resetjp_1095_;
}
v_resetjp_1095_:
{
lean_object* v___x_1098_; lean_object* v___x_1099_; lean_object* v___x_1100_; uint8_t v___x_1101_; 
v___x_1098_ = lean_unsigned_to_nat(1u);
v___x_1099_ = lean_nat_sub(v_fst_1091_, v___x_1098_);
v___x_1100_ = lean_array_get_size(v_fst_1093_);
v___x_1101_ = lean_nat_dec_lt(v___x_1099_, v___x_1100_);
if (v___x_1101_ == 0)
{
lean_object* v___x_1103_; 
lean_dec(v___x_1099_);
if (v_isShared_1097_ == 0)
{
v___x_1103_ = v___x_1096_;
goto v_reusejp_1102_;
}
else
{
lean_object* v_reuseFailAlloc_1104_; 
v_reuseFailAlloc_1104_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1104_, 0, v_fst_1093_);
lean_ctor_set(v_reuseFailAlloc_1104_, 1, v_snd_1094_);
v___x_1103_ = v_reuseFailAlloc_1104_;
goto v_reusejp_1102_;
}
v_reusejp_1102_:
{
v_a_1083_ = v___x_1103_;
goto v___jp_1082_;
}
}
else
{
lean_object* v___x_1105_; lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___y_1109_; lean_object* v___x_1122_; uint8_t v___x_1123_; 
v___x_1105_ = lean_unsigned_to_nat(0u);
v___x_1106_ = lean_array_fget_borrowed(v_fst_1093_, v___x_1099_);
v___x_1107_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_leadingWhitespace(v___x_1106_);
v___x_1122_ = lean_array_get_size(v_snd_1092_);
v___x_1123_ = lean_nat_dec_eq(v___x_1122_, v___x_1105_);
if (v___x_1123_ == 0)
{
lean_object* v___x_1124_; lean_object* v___f_1125_; lean_object* v___y_1127_; lean_object* v___y_1128_; lean_object* v___x_1136_; lean_object* v___y_1138_; uint8_t v___x_1140_; 
v___x_1124_ = lean_box(v___x_1101_);
v___f_1125_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__12___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1125_, 0, v___x_1124_);
v___x_1136_ = lean_nat_sub(v___x_1122_, v___x_1098_);
v___x_1140_ = lean_nat_dec_le(v___x_1105_, v___x_1136_);
if (v___x_1140_ == 0)
{
lean_inc(v___x_1136_);
v___y_1138_ = v___x_1136_;
goto v___jp_1137_;
}
else
{
v___y_1138_ = v___x_1105_;
goto v___jp_1137_;
}
v___jp_1126_:
{
size_t v___x_1129_; lean_object* v___x_1130_; uint8_t v___x_1131_; 
v___x_1129_ = lean_usize_of_nat(v___x_1122_);
v___x_1130_ = lean_usize_to_nat(v___x_1129_);
v___x_1131_ = lean_nat_dec_eq(v___x_1130_, v___x_1122_);
lean_dec(v___x_1130_);
if (v___x_1131_ == 0)
{
lean_object* v___x_1132_; 
lean_inc(v_snd_1092_);
v___x_1132_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_1125_, v___x_1122_, v_snd_1092_, v___y_1127_, v___y_1128_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_1128_);
v___y_1109_ = v___x_1132_;
goto v___jp_1108_;
}
else
{
size_t v_lo_1133_; size_t v_hi_1134_; lean_object* v___x_1135_; 
lean_dec_ref(v___f_1125_);
v_lo_1133_ = lean_usize_of_nat(v___y_1127_);
lean_dec(v___y_1127_);
v_hi_1134_ = lean_usize_of_nat(v___y_1128_);
lean_dec(v___y_1128_);
lean_inc(v_snd_1092_);
v___x_1135_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg(v___x_1099_, v___x_1100_, v_snd_1092_, v_lo_1133_, v_hi_1134_, v_lo_1133_, v_lo_1133_);
v___y_1109_ = v___x_1135_;
goto v___jp_1108_;
}
}
v___jp_1137_:
{
uint8_t v___x_1139_; 
v___x_1139_ = lean_nat_dec_le(v___y_1138_, v___x_1136_);
if (v___x_1139_ == 0)
{
lean_dec(v___x_1136_);
lean_inc(v___y_1138_);
v___y_1127_ = v___y_1138_;
v___y_1128_ = v___y_1138_;
goto v___jp_1126_;
}
else
{
v___y_1127_ = v___y_1138_;
v___y_1128_ = v___x_1136_;
goto v___jp_1126_;
}
}
}
else
{
lean_inc(v_snd_1092_);
v___y_1109_ = v_snd_1092_;
goto v___jp_1108_;
}
v___jp_1108_:
{
size_t v_sz_1110_; size_t v___x_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; lean_object* v___x_1116_; lean_object* v___x_1117_; lean_object* v___x_1118_; lean_object* v___x_1120_; 
v_sz_1110_ = lean_array_size(v___y_1109_);
v___x_1111_ = ((size_t)0ULL);
v___x_1112_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__10(v___x_1107_, v___x_1099_, v___x_1100_, v_sz_1110_, v___x_1111_, v___y_1109_);
lean_inc(v___x_1099_);
v___x_1113_ = l_Array_extract___redArg(v_fst_1093_, v___x_1105_, v___x_1099_);
v___x_1114_ = l_Array_append___redArg(v___x_1113_, v___x_1112_);
v___x_1115_ = l_Array_extract___redArg(v_fst_1093_, v___x_1099_, v___x_1100_);
lean_dec(v_fst_1093_);
v___x_1116_ = l_Array_append___redArg(v___x_1114_, v___x_1115_);
lean_dec_ref(v___x_1115_);
v___x_1117_ = lean_array_get_size(v___x_1112_);
lean_dec_ref(v___x_1112_);
v___x_1118_ = lean_nat_add(v_snd_1094_, v___x_1117_);
lean_dec(v_snd_1094_);
if (v_isShared_1097_ == 0)
{
lean_ctor_set(v___x_1096_, 1, v___x_1118_);
lean_ctor_set(v___x_1096_, 0, v___x_1116_);
v___x_1120_ = v___x_1096_;
goto v_reusejp_1119_;
}
else
{
lean_object* v_reuseFailAlloc_1121_; 
v_reuseFailAlloc_1121_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1121_, 0, v___x_1116_);
lean_ctor_set(v_reuseFailAlloc_1121_, 1, v___x_1118_);
v___x_1120_ = v_reuseFailAlloc_1121_;
goto v_reusejp_1119_;
}
v_reusejp_1119_:
{
v_a_1083_ = v___x_1120_;
goto v___jp_1082_;
}
}
}
}
}
v___jp_1082_:
{
size_t v___x_1084_; size_t v___x_1085_; 
v___x_1084_ = ((size_t)1ULL);
v___x_1085_ = lean_usize_add(v_i_1079_, v___x_1084_);
v_i_1079_ = v___x_1085_;
v_b_1080_ = v_a_1083_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__12___boxed(lean_object* v_as_1142_, lean_object* v_sz_1143_, lean_object* v_i_1144_, lean_object* v_b_1145_, lean_object* v___y_1146_){
_start:
{
size_t v_sz_boxed_1147_; size_t v_i_boxed_1148_; lean_object* v_res_1149_; 
v_sz_boxed_1147_ = lean_unbox_usize(v_sz_1143_);
lean_dec(v_sz_1143_);
v_i_boxed_1148_ = lean_unbox_usize(v_i_1144_);
lean_dec(v_i_1144_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__12(v_as_1142_, v_sz_boxed_1147_, v_i_boxed_1148_, v_b_1145_);
v_res_1149_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1149_, 0, _res.v0);
}
lean_dec_ref(v_as_1142_);
return v_res_1149_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__3(void){
_start:
{
lean_object* v___x_1153_; lean_object* v___x_1154_; lean_object* v___x_1155_; 
v___x_1153_ = lean_box(0);
v___x_1154_ = lean_unsigned_to_nat(16u);
v___x_1155_ = lean_mk_array(v___x_1154_, v___x_1153_);
return v___x_1155_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__4(void){
_start:
{
lean_object* v___x_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; 
v___x_1156_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__3);
v___x_1157_ = lean_unsigned_to_nat(0u);
v___x_1158_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1158_, 0, v___x_1157_);
lean_ctor_set(v___x_1158_, 1, v___x_1156_);
return v___x_1158_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18(lean_object* v_as_1167_, size_t v_sz_1168_, size_t v_i_1169_, lean_object* v_b_1170_){
_start:
{
lean_object* v_a_1173_; uint8_t v___x_1178_; 
v___x_1178_ = lean_usize_dec_lt(v_i_1169_, v_sz_1168_);
if (v___x_1178_ == 0)
{
uint8_t v_tag_1179_; 
v_tag_1179_ = 0;
struct lean_results_1 _res = {v_b_1170_, v_tag_1179_};
return _res;
}
else
{
lean_object* v_a_1180_; lean_object* v_snd_1181_; lean_object* v_fst_1182_; lean_object* v_snd_1183_; lean_object* v___x_1185_; uint8_t v_isShared_1186_; uint8_t v_isSharedCheck_1286_; 
v_a_1180_ = lean_array_uget_borrowed(v_as_1167_, v_i_1169_);
v_snd_1181_ = lean_ctor_get(v_a_1180_, 1);
lean_inc(v_snd_1181_);
v_fst_1182_ = lean_ctor_get(v_snd_1181_, 0);
v_snd_1183_ = lean_ctor_get(v_snd_1181_, 1);
v_isSharedCheck_1286_ = !lean_is_exclusive(v_snd_1181_);
if (v_isSharedCheck_1286_ == 0)
{
v___x_1185_ = v_snd_1181_;
v_isShared_1186_ = v_isSharedCheck_1286_;
goto v_resetjp_1184_;
}
else
{
lean_inc(v_snd_1183_);
lean_inc(v_fst_1182_);
lean_dec(v_snd_1181_);
v___x_1185_ = lean_box(0);
v_isShared_1186_ = v_isSharedCheck_1286_;
goto v_resetjp_1184_;
}
v_resetjp_1184_:
{
lean_object* v___f_1187_; lean_object* v___x_1188_; lean_object* v___y_1190_; lean_object* v___y_1191_; lean_object* v___y_1192_; lean_object* v___x_1204_; lean_object* v___x_1205_; size_t v_sz_1206_; size_t v___x_1207_; lean_object* v___y_1208_; uint8_t v___y_1209_; 
v___f_1187_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__0));
v___x_1188_ = lean_box(0);
v___x_1204_ = lean_unsigned_to_nat(0u);
v___x_1205_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__4, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__4_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__4);
v_sz_1206_ = lean_array_size(v_snd_1183_);
v___x_1207_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__6(v_snd_1183_, v_sz_1206_, v___x_1207_, v___x_1205_);
v___y_1208_ = _res.v0;
v___y_1209_ = _res.v1;
}
if (v___y_1209_ == 0)
{
lean_object* v___y_1210_; uint8_t v___y_1211_; 
{
struct lean_results_1 _res = l_IO_FS_readFile(v_fst_1182_);
v___y_1210_ = _res.v0;
v___y_1211_ = _res.v1;
}
if (v___y_1211_ == 0)
{
lean_object* v___x_1212_; lean_object* v___x_1213_; lean_object* v_size_1214_; lean_object* v_buckets_1215_; lean_object* v___x_1216_; lean_object* v___x_1217_; lean_object* v___x_1218_; size_t v_sz_1219_; lean_object* v___x_1220_; lean_object* v___y_1222_; lean_object* v___y_1223_; lean_object* v___y_1243_; lean_object* v___y_1244_; lean_object* v___y_1245_; lean_object* v___y_1246_; lean_object* v___y_1247_; lean_object* v___y_1256_; lean_object* v___y_1257_; lean_object* v___y_1258_; lean_object* v___y_1259_; lean_object* v___y_1260_; lean_object* v___y_1263_; lean_object* v___x_1269_; lean_object* v___x_1270_; uint8_t v___x_1271_; 
lean_dec(v_snd_1183_);
v___x_1212_ = lean_string_utf8_byte_size(v___y_1210_);
lean_inc(v___y_1210_);
v___x_1213_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1213_, 0, v___y_1210_);
lean_ctor_set(v___x_1213_, 1, v___x_1204_);
lean_ctor_set(v___x_1213_, 2, v___x_1212_);
v_size_1214_ = lean_ctor_get(v___y_1208_, 0);
lean_inc(v_size_1214_);
v_buckets_1215_ = lean_ctor_get(v___y_1208_, 1);
lean_inc_ref(v_buckets_1215_);
lean_dec(v___y_1208_);
v___x_1216_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__7___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__7___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__7___closed__0);
v___x_1217_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__5));
v___x_1218_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__8___redArg(v___y_1210_, v___x_1213_, v___x_1212_, v___x_1216_, v___x_1217_);
lean_dec_ref_known(v___x_1213_, 3);
v_sz_1219_ = lean_array_size(v___x_1218_);
v___x_1220_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__9(v_sz_1219_, v___x_1207_, v___x_1218_);
v___x_1269_ = lean_mk_empty_array_with_capacity(v_size_1214_);
lean_dec(v_size_1214_);
v___x_1270_ = lean_array_get_size(v_buckets_1215_);
v___x_1271_ = lean_nat_dec_lt(v___x_1204_, v___x_1270_);
if (v___x_1271_ == 0)
{
lean_dec_ref(v_buckets_1215_);
v___y_1263_ = v___x_1269_;
goto v___jp_1262_;
}
else
{
size_t v___x_1272_; lean_object* v___x_1273_; 
v___x_1272_ = lean_usize_of_nat(v___x_1270_);
v___x_1273_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__16(v_buckets_1215_, v___x_1207_, v___x_1272_, v___x_1269_);
lean_dec_ref(v_buckets_1215_);
v___y_1263_ = v___x_1273_;
goto v___jp_1262_;
}
v___jp_1221_:
{
lean_object* v___x_1225_; 
if (v_isShared_1186_ == 0)
{
lean_ctor_set(v___x_1185_, 1, v___x_1204_);
lean_ctor_set(v___x_1185_, 0, v___x_1220_);
v___x_1225_ = v___x_1185_;
goto v_reusejp_1224_;
}
else
{
lean_object* v_reuseFailAlloc_1241_; 
v_reuseFailAlloc_1241_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1241_, 0, v___x_1220_);
lean_ctor_set(v_reuseFailAlloc_1241_, 1, v___x_1204_);
v___x_1225_ = v_reuseFailAlloc_1241_;
goto v_reusejp_1224_;
}
v_reusejp_1224_:
{
size_t v_sz_1226_; lean_object* v___y_1227_; uint8_t v___y_1228_; 
v_sz_1226_ = lean_array_size(v___y_1223_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__12(v___y_1223_, v_sz_1226_, v___x_1207_, v___x_1225_);
v___y_1227_ = _res.v0;
v___y_1228_ = _res.v1;
}
lean_dec_ref(v___y_1223_);
if (v___y_1228_ == 0)
{
lean_object* v_fst_1229_; lean_object* v_snd_1230_; uint8_t v___x_1231_; 
v_fst_1229_ = lean_ctor_get(v___y_1227_, 0);
lean_inc(v_fst_1229_);
v_snd_1230_ = lean_ctor_get(v___y_1227_, 1);
lean_inc(v_snd_1230_);
lean_dec(v___y_1227_);
v___x_1231_ = lean_nat_dec_lt(v___x_1204_, v_snd_1230_);
if (v___x_1231_ == 0)
{
lean_dec(v_snd_1230_);
lean_dec(v_fst_1229_);
lean_dec(v_fst_1182_);
v_a_1173_ = v___x_1188_;
goto v___jp_1172_;
}
else
{
lean_object* v___x_1232_; lean_object* v___x_1233_; lean_object* v___x_1234_; lean_object* v___x_1235_; lean_object* v___x_1236_; uint8_t v___x_1237_; 
v___x_1232_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__6));
v___x_1233_ = l_Nat_reprFast(v_snd_1230_);
v___x_1234_ = lean_string_append(v___x_1232_, v___x_1233_);
lean_dec_ref(v___x_1233_);
v___x_1235_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__7));
v___x_1236_ = lean_string_append(v___x_1234_, v___x_1235_);
v___x_1237_ = lean_nat_dec_eq(v_snd_1230_, v___y_1222_);
lean_dec(v_snd_1230_);
if (v___x_1237_ == 0)
{
lean_object* v___x_1238_; 
v___x_1238_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__8));
v___y_1190_ = v_fst_1229_;
v___y_1191_ = v___x_1236_;
v___y_1192_ = v___x_1238_;
goto v___jp_1189_;
}
else
{
lean_object* v___x_1239_; 
v___x_1239_ = ((lean_object*)(l_Lake_BuiltinLint_instInhabitedExceptionRecord_default___closed__0));
v___y_1190_ = v_fst_1229_;
v___y_1191_ = v___x_1236_;
v___y_1192_ = v___x_1239_;
goto v___jp_1189_;
}
}
}
else
{
uint8_t v_tag_1240_; 
lean_dec(v_fst_1182_);
v_tag_1240_ = 1;
struct lean_results_1 _res = {v___y_1227_, v_tag_1240_};
return _res;
}
}
}
v___jp_1242_:
{
size_t v___x_1248_; lean_object* v___x_1249_; uint8_t v___x_1250_; 
v___x_1248_ = lean_usize_of_nat(v___y_1246_);
v___x_1249_ = lean_usize_to_nat(v___x_1248_);
v___x_1250_ = lean_nat_dec_eq(v___x_1249_, v___y_1246_);
lean_dec(v___x_1249_);
if (v___x_1250_ == 0)
{
lean_object* v___x_1251_; 
v___x_1251_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_1187_, v___y_1246_, v___y_1244_, v___y_1245_, v___y_1247_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_1247_);
lean_dec(v___y_1246_);
v___y_1222_ = v___y_1243_;
v___y_1223_ = v___x_1251_;
goto v___jp_1221_;
}
else
{
size_t v_lo_1252_; size_t v_hi_1253_; lean_object* v___x_1254_; 
lean_dec(v___y_1246_);
v_lo_1252_ = lean_usize_of_nat(v___y_1245_);
lean_dec(v___y_1245_);
v_hi_1253_ = lean_usize_of_nat(v___y_1247_);
lean_dec(v___y_1247_);
v___x_1254_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg(v___y_1244_, v_lo_1252_, v_hi_1253_, v_lo_1252_, v_lo_1252_);
v___y_1222_ = v___y_1243_;
v___y_1223_ = v___x_1254_;
goto v___jp_1221_;
}
}
v___jp_1255_:
{
uint8_t v___x_1261_; 
v___x_1261_ = lean_nat_dec_le(v___y_1260_, v___y_1258_);
if (v___x_1261_ == 0)
{
lean_dec(v___y_1258_);
lean_inc(v___y_1260_);
v___y_1243_ = v___y_1256_;
v___y_1244_ = v___y_1257_;
v___y_1245_ = v___y_1260_;
v___y_1246_ = v___y_1259_;
v___y_1247_ = v___y_1260_;
goto v___jp_1242_;
}
else
{
v___y_1243_ = v___y_1256_;
v___y_1244_ = v___y_1257_;
v___y_1245_ = v___y_1260_;
v___y_1246_ = v___y_1259_;
v___y_1247_ = v___y_1258_;
goto v___jp_1242_;
}
}
v___jp_1262_:
{
lean_object* v___x_1264_; lean_object* v___x_1265_; uint8_t v___x_1266_; 
v___x_1264_ = lean_unsigned_to_nat(1u);
v___x_1265_ = lean_array_get_size(v___y_1263_);
v___x_1266_ = lean_nat_dec_eq(v___x_1265_, v___x_1204_);
if (v___x_1266_ == 0)
{
lean_object* v___x_1267_; uint8_t v___x_1268_; 
v___x_1267_ = lean_nat_sub(v___x_1265_, v___x_1264_);
v___x_1268_ = lean_nat_dec_le(v___x_1204_, v___x_1267_);
if (v___x_1268_ == 0)
{
lean_inc(v___x_1267_);
v___y_1256_ = v___x_1264_;
v___y_1257_ = v___y_1263_;
v___y_1258_ = v___x_1267_;
v___y_1259_ = v___x_1265_;
v___y_1260_ = v___x_1267_;
goto v___jp_1255_;
}
else
{
v___y_1256_ = v___x_1264_;
v___y_1257_ = v___y_1263_;
v___y_1258_ = v___x_1267_;
v___y_1259_ = v___x_1265_;
v___y_1260_ = v___x_1204_;
goto v___jp_1255_;
}
}
else
{
v___y_1222_ = v___x_1264_;
v___y_1223_ = v___y_1263_;
goto v___jp_1221_;
}
}
}
else
{
lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___y_1283_; uint8_t v___y_1284_; 
lean_dec(v___y_1210_);
lean_dec(v___y_1208_);
lean_del_object(v___x_1185_);
v___x_1274_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__9));
v___x_1275_ = lean_string_append(v___x_1274_, v_fst_1182_);
lean_dec(v_fst_1182_);
v___x_1276_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__10));
v___x_1277_ = lean_string_append(v___x_1275_, v___x_1276_);
v___x_1278_ = lean_array_get_size(v_snd_1183_);
lean_dec(v_snd_1183_);
v___x_1279_ = l_Nat_reprFast(v___x_1278_);
v___x_1280_ = lean_string_append(v___x_1277_, v___x_1279_);
lean_dec_ref(v___x_1279_);
v___x_1281_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__11));
v___x_1282_ = lean_string_append(v___x_1280_, v___x_1281_);
{
struct lean_results_1 _res = l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17(v___x_1282_);
v___y_1283_ = _res.v0;
v___y_1284_ = _res.v1;
}
if (v___y_1284_ == 0)
{
lean_dec(v___y_1283_);
v_a_1173_ = v___x_1188_;
goto v___jp_1172_;
}
else
{
struct lean_results_1 _res = {v___y_1283_, v___y_1284_};
return _res;
}
}
}
else
{
uint8_t v_tag_1285_; 
lean_del_object(v___x_1185_);
lean_dec(v_snd_1183_);
lean_dec(v_fst_1182_);
v_tag_1285_ = 1;
struct lean_results_1 _res = {v___y_1208_, v_tag_1285_};
return _res;
}
v___jp_1189_:
{
lean_object* v___x_1193_; lean_object* v___x_1194_; lean_object* v___x_1195_; lean_object* v___x_1196_; lean_object* v___y_1197_; uint8_t v___y_1198_; 
v___x_1193_ = lean_string_append(v___y_1191_, v___y_1192_);
v___x_1194_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__1));
v___x_1195_ = lean_string_append(v___x_1193_, v___x_1194_);
v___x_1196_ = lean_string_append(v___x_1195_, v_fst_1182_);
{
struct lean_results_1 _res = l_IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13(v___x_1196_);
v___y_1197_ = _res.v0;
v___y_1198_ = _res.v1;
}
if (v___y_1198_ == 0)
{
lean_object* v___x_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; lean_object* v___y_1202_; uint8_t v___y_1203_; 
lean_dec(v___y_1197_);
v___x_1199_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__2));
v___x_1200_ = lean_array_to_list(v___y_1190_);
v___x_1201_ = l_String_intercalate(v___x_1199_, v___x_1200_);
{
struct lean_results_1 _res = l_IO_FS_writeFile(v_fst_1182_, v___x_1201_);
v___y_1202_ = _res.v0;
v___y_1203_ = _res.v1;
}
lean_dec_ref(v___x_1201_);
lean_dec(v_fst_1182_);
if (v___y_1203_ == 0)
{
lean_dec(v___y_1202_);
v_a_1173_ = v___x_1188_;
goto v___jp_1172_;
}
else
{
struct lean_results_1 _res = {v___y_1202_, v___y_1203_};
return _res;
}
}
else
{
lean_dec(v___y_1190_);
lean_dec(v_fst_1182_);
struct lean_results_1 _res = {v___y_1197_, v___y_1198_};
return _res;
}
}
}
}
v___jp_1172_:
{
size_t v___x_1174_; size_t v___x_1175_; 
v___x_1174_ = ((size_t)1ULL);
v___x_1175_ = lean_usize_add(v_i_1169_, v___x_1174_);
v_i_1169_ = v___x_1175_;
v_b_1170_ = v_a_1173_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___boxed(lean_object* v_as_1287_, lean_object* v_sz_1288_, lean_object* v_i_1289_, lean_object* v_b_1290_, lean_object* v___y_1291_){
_start:
{
size_t v_sz_boxed_1292_; size_t v_i_boxed_1293_; lean_object* v_res_1294_; 
v_sz_boxed_1292_ = lean_unbox_usize(v_sz_1288_);
lean_dec(v_sz_1288_);
v_i_boxed_1293_ = lean_unbox_usize(v_i_1289_);
lean_dec(v_i_1289_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18(v_as_1287_, v_sz_boxed_1292_, v_i_boxed_1293_, v_b_1290_);
v_res_1294_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1294_, 0, _res.v0);
}
lean_dec_ref(v_as_1287_);
return v_res_1294_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__2___redArg(lean_object* v_a_1295_, lean_object* v_x_1296_){
_start:
{
if (!lean_is_scalar(v_x_1296_))
{
lean_object* v_key_1298_; lean_object* v_tail_1299_; uint8_t v___x_1300_; 
v_key_1298_ = lean_ctor_get(v_x_1296_, 0);
v_tail_1299_ = lean_ctor_get(v_x_1296_, 2);
v___x_1300_ = lean_string_dec_eq(v_key_1298_, v_a_1295_);
if (v___x_1300_ == 0)
{
v_x_1296_ = v_tail_1299_;
goto _start;
}
else
{
return v___x_1300_;
}
}
else
{
uint8_t v___x_1297_; 
v___x_1297_ = 0;
return v___x_1297_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__2___redArg___boxed(lean_object* v_a_1302_, lean_object* v_x_1303_){
_start:
{
uint8_t v_res_1304_; lean_object* v_r_1305_; 
v_res_1304_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__2___redArg(v_a_1302_, v_x_1303_);
lean_dec(v_x_1303_);
lean_dec_ref(v_a_1302_);
v_r_1305_ = lean_box(v_res_1304_);
return v_r_1305_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__4___redArg(lean_object* v_a_1306_, lean_object* v_b_1307_, lean_object* v_x_1308_){
_start:
{
if (!lean_is_scalar(v_x_1308_))
{
lean_object* v_key_1309_; lean_object* v_value_1310_; lean_object* v_tail_1311_; lean_object* v___x_1313_; uint8_t v_isShared_1314_; uint8_t v_isSharedCheck_1323_; 
v_key_1309_ = lean_ctor_get(v_x_1308_, 0);
v_value_1310_ = lean_ctor_get(v_x_1308_, 1);
v_tail_1311_ = lean_ctor_get(v_x_1308_, 2);
v_isSharedCheck_1323_ = !lean_is_exclusive(v_x_1308_);
if (v_isSharedCheck_1323_ == 0)
{
v___x_1313_ = v_x_1308_;
v_isShared_1314_ = v_isSharedCheck_1323_;
goto v_resetjp_1312_;
}
else
{
lean_inc(v_tail_1311_);
lean_inc(v_value_1310_);
lean_inc(v_key_1309_);
lean_dec(v_x_1308_);
v___x_1313_ = lean_box(0);
v_isShared_1314_ = v_isSharedCheck_1323_;
goto v_resetjp_1312_;
}
v_resetjp_1312_:
{
uint8_t v___x_1315_; 
v___x_1315_ = lean_string_dec_eq(v_key_1309_, v_a_1306_);
if (v___x_1315_ == 0)
{
lean_object* v___x_1316_; lean_object* v___x_1318_; 
v___x_1316_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__4___redArg(v_a_1306_, v_b_1307_, v_tail_1311_);
if (v_isShared_1314_ == 0)
{
lean_ctor_set(v___x_1313_, 2, v___x_1316_);
v___x_1318_ = v___x_1313_;
goto v_reusejp_1317_;
}
else
{
lean_object* v_reuseFailAlloc_1319_; 
v_reuseFailAlloc_1319_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1319_, 0, v_key_1309_);
lean_ctor_set(v_reuseFailAlloc_1319_, 1, v_value_1310_);
lean_ctor_set(v_reuseFailAlloc_1319_, 2, v___x_1316_);
v___x_1318_ = v_reuseFailAlloc_1319_;
goto v_reusejp_1317_;
}
v_reusejp_1317_:
{
return v___x_1318_;
}
}
else
{
lean_object* v___x_1321_; 
lean_dec(v_value_1310_);
lean_dec(v_key_1309_);
if (v_isShared_1314_ == 0)
{
lean_ctor_set(v___x_1313_, 1, v_b_1307_);
lean_ctor_set(v___x_1313_, 0, v_a_1306_);
v___x_1321_ = v___x_1313_;
goto v_reusejp_1320_;
}
else
{
lean_object* v_reuseFailAlloc_1322_; 
v_reuseFailAlloc_1322_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1322_, 0, v_a_1306_);
lean_ctor_set(v_reuseFailAlloc_1322_, 1, v_b_1307_);
lean_ctor_set(v_reuseFailAlloc_1322_, 2, v_tail_1311_);
v___x_1321_ = v_reuseFailAlloc_1322_;
goto v_reusejp_1320_;
}
v_reusejp_1320_:
{
return v___x_1321_;
}
}
}
}
else
{
lean_dec(v_b_1307_);
lean_dec_ref(v_a_1306_);
return v_x_1308_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__3_spec__5_spec__26___redArg(lean_object* v_x_1324_, lean_object* v_x_1325_){
_start:
{
if (!lean_is_scalar(v_x_1325_))
{
lean_object* v_key_1326_; lean_object* v_value_1327_; lean_object* v_tail_1328_; lean_object* v___x_1330_; uint8_t v_isShared_1331_; uint8_t v_isSharedCheck_1351_; 
v_key_1326_ = lean_ctor_get(v_x_1325_, 0);
v_value_1327_ = lean_ctor_get(v_x_1325_, 1);
v_tail_1328_ = lean_ctor_get(v_x_1325_, 2);
v_isSharedCheck_1351_ = !lean_is_exclusive(v_x_1325_);
if (v_isSharedCheck_1351_ == 0)
{
v___x_1330_ = v_x_1325_;
v_isShared_1331_ = v_isSharedCheck_1351_;
goto v_resetjp_1329_;
}
else
{
lean_inc(v_tail_1328_);
lean_inc(v_value_1327_);
lean_inc(v_key_1326_);
lean_dec(v_x_1325_);
v___x_1330_ = lean_box(0);
v_isShared_1331_ = v_isSharedCheck_1351_;
goto v_resetjp_1329_;
}
v_resetjp_1329_:
{
lean_object* v___x_1332_; uint64_t v___x_1333_; uint64_t v___x_1334_; uint64_t v___x_1335_; uint64_t v_fold_1336_; uint64_t v___x_1337_; uint64_t v___x_1338_; uint64_t v___x_1339_; size_t v___x_1340_; size_t v___x_1341_; size_t v___x_1342_; size_t v___x_1343_; size_t v___x_1344_; lean_object* v___x_1345_; lean_object* v___x_1347_; 
v___x_1332_ = lean_array_get_size(v_x_1324_);
v___x_1333_ = lean_string_hash(v_key_1326_);
v___x_1334_ = 32ULL;
v___x_1335_ = lean_uint64_shift_right(v___x_1333_, v___x_1334_);
v_fold_1336_ = lean_uint64_xor(v___x_1333_, v___x_1335_);
v___x_1337_ = 16ULL;
v___x_1338_ = lean_uint64_shift_right(v_fold_1336_, v___x_1337_);
v___x_1339_ = lean_uint64_xor(v_fold_1336_, v___x_1338_);
v___x_1340_ = lean_uint64_to_usize(v___x_1339_);
v___x_1341_ = lean_usize_of_nat(v___x_1332_);
v___x_1342_ = ((size_t)1ULL);
v___x_1343_ = lean_usize_sub(v___x_1341_, v___x_1342_);
v___x_1344_ = lean_usize_land(v___x_1340_, v___x_1343_);
v___x_1345_ = lean_array_uget_borrowed(v_x_1324_, v___x_1344_);
lean_inc(v___x_1345_);
if (v_isShared_1331_ == 0)
{
lean_ctor_set(v___x_1330_, 2, v___x_1345_);
v___x_1347_ = v___x_1330_;
goto v_reusejp_1346_;
}
else
{
lean_object* v_reuseFailAlloc_1350_; 
v_reuseFailAlloc_1350_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1350_, 0, v_key_1326_);
lean_ctor_set(v_reuseFailAlloc_1350_, 1, v_value_1327_);
lean_ctor_set(v_reuseFailAlloc_1350_, 2, v___x_1345_);
v___x_1347_ = v_reuseFailAlloc_1350_;
goto v_reusejp_1346_;
}
v_reusejp_1346_:
{
lean_object* v___x_1348_; 
v___x_1348_ = lean_array_uset(v_x_1324_, v___x_1344_, v___x_1347_);
v_x_1324_ = v___x_1348_;
v_x_1325_ = v_tail_1328_;
goto _start;
}
}
}
else
{
return v_x_1324_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__3_spec__5___redArg(lean_object* v_i_1352_, lean_object* v_source_1353_, lean_object* v_target_1354_){
_start:
{
lean_object* v___x_1355_; uint8_t v___x_1356_; 
v___x_1355_ = lean_array_get_size(v_source_1353_);
v___x_1356_ = lean_nat_dec_lt(v_i_1352_, v___x_1355_);
if (v___x_1356_ == 0)
{
lean_dec_ref(v_source_1353_);
lean_dec(v_i_1352_);
return v_target_1354_;
}
else
{
lean_object* v_xs_1357_; lean_object* v_es_1358_; lean_object* v___x_1359_; lean_object* v_source_1360_; lean_object* v_target_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; 
v_xs_1357_ = lean_ensure_exclusive_array(v_source_1353_);
v_es_1358_ = lean_array_fget_borrowed(v_xs_1357_, v_i_1352_);
v___x_1359_ = lean_box(0);
v_source_1360_ = lean_array_fset_exclusive_no_dec(v_xs_1357_, v_i_1352_, v___x_1359_);
v_target_1361_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__3_spec__5_spec__26___redArg(v_target_1354_, v_es_1358_);
v___x_1362_ = lean_unsigned_to_nat(1u);
v___x_1363_ = lean_nat_add(v_i_1352_, v___x_1362_);
lean_dec(v_i_1352_);
v_i_1352_ = v___x_1363_;
v_source_1353_ = v_source_1360_;
v_target_1354_ = v_target_1361_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__3___redArg(lean_object* v_data_1365_){
_start:
{
lean_object* v___x_1366_; lean_object* v___x_1367_; lean_object* v_nbuckets_1368_; lean_object* v___x_1369_; lean_object* v___x_1370_; lean_object* v___x_1371_; lean_object* v___x_1372_; lean_object* v___x_1373_; 
v___x_1366_ = lean_array_get_size(v_data_1365_);
v___x_1367_ = lean_unsigned_to_nat(2u);
v_nbuckets_1368_ = lean_nat_mul(v___x_1366_, v___x_1367_);
v___x_1369_ = lean_unsigned_to_nat(0u);
v___x_1370_ = lean_box(0);
v___x_1371_ = lean_mk_array(v_nbuckets_1368_, v___x_1370_);
v___x_1372_ = lean_array_propagate_mark(v_data_1365_, v___x_1371_);
v___x_1373_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__3_spec__5___redArg(v___x_1369_, v_data_1365_, v___x_1372_);
return v___x_1373_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1___redArg(lean_object* v_m_1374_, lean_object* v_a_1375_, lean_object* v_b_1376_){
_start:
{
lean_object* v_size_1377_; lean_object* v_buckets_1378_; lean_object* v___x_1380_; uint8_t v_isShared_1381_; uint8_t v_isSharedCheck_1421_; 
v_size_1377_ = lean_ctor_get(v_m_1374_, 0);
v_buckets_1378_ = lean_ctor_get(v_m_1374_, 1);
v_isSharedCheck_1421_ = !lean_is_exclusive(v_m_1374_);
if (v_isSharedCheck_1421_ == 0)
{
v___x_1380_ = v_m_1374_;
v_isShared_1381_ = v_isSharedCheck_1421_;
goto v_resetjp_1379_;
}
else
{
lean_inc(v_buckets_1378_);
lean_inc(v_size_1377_);
lean_dec(v_m_1374_);
v___x_1380_ = lean_box(0);
v_isShared_1381_ = v_isSharedCheck_1421_;
goto v_resetjp_1379_;
}
v_resetjp_1379_:
{
lean_object* v___x_1382_; uint64_t v___x_1383_; uint64_t v___x_1384_; uint64_t v___x_1385_; uint64_t v_fold_1386_; uint64_t v___x_1387_; uint64_t v___x_1388_; uint64_t v___x_1389_; size_t v___x_1390_; size_t v___x_1391_; size_t v___x_1392_; size_t v___x_1393_; size_t v___x_1394_; lean_object* v_bkt_1395_; uint8_t v___x_1396_; 
v___x_1382_ = lean_array_get_size(v_buckets_1378_);
v___x_1383_ = lean_string_hash(v_a_1375_);
v___x_1384_ = 32ULL;
v___x_1385_ = lean_uint64_shift_right(v___x_1383_, v___x_1384_);
v_fold_1386_ = lean_uint64_xor(v___x_1383_, v___x_1385_);
v___x_1387_ = 16ULL;
v___x_1388_ = lean_uint64_shift_right(v_fold_1386_, v___x_1387_);
v___x_1389_ = lean_uint64_xor(v_fold_1386_, v___x_1388_);
v___x_1390_ = lean_uint64_to_usize(v___x_1389_);
v___x_1391_ = lean_usize_of_nat(v___x_1382_);
v___x_1392_ = ((size_t)1ULL);
v___x_1393_ = lean_usize_sub(v___x_1391_, v___x_1392_);
v___x_1394_ = lean_usize_land(v___x_1390_, v___x_1393_);
v_bkt_1395_ = lean_array_uget_borrowed(v_buckets_1378_, v___x_1394_);
v___x_1396_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__2___redArg(v_a_1375_, v_bkt_1395_);
if (v___x_1396_ == 0)
{
lean_object* v___x_1397_; lean_object* v_size_x27_1398_; lean_object* v___x_1399_; lean_object* v_buckets_x27_1400_; lean_object* v___x_1401_; lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; uint8_t v___x_1406_; 
v___x_1397_ = lean_unsigned_to_nat(1u);
v_size_x27_1398_ = lean_nat_add(v_size_1377_, v___x_1397_);
lean_dec(v_size_1377_);
lean_inc(v_bkt_1395_);
v___x_1399_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1399_, 0, v_a_1375_);
lean_ctor_set(v___x_1399_, 1, v_b_1376_);
lean_ctor_set(v___x_1399_, 2, v_bkt_1395_);
v_buckets_x27_1400_ = lean_array_uset(v_buckets_1378_, v___x_1394_, v___x_1399_);
v___x_1401_ = lean_unsigned_to_nat(4u);
v___x_1402_ = lean_nat_mul(v_size_x27_1398_, v___x_1401_);
v___x_1403_ = lean_unsigned_to_nat(3u);
v___x_1404_ = lean_nat_div(v___x_1402_, v___x_1403_);
lean_dec(v___x_1402_);
v___x_1405_ = lean_array_get_size(v_buckets_x27_1400_);
v___x_1406_ = lean_nat_dec_le(v___x_1404_, v___x_1405_);
lean_dec(v___x_1404_);
if (v___x_1406_ == 0)
{
lean_object* v_val_1407_; lean_object* v___x_1409_; 
v_val_1407_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__3___redArg(v_buckets_x27_1400_);
if (v_isShared_1381_ == 0)
{
lean_ctor_set(v___x_1380_, 1, v_val_1407_);
lean_ctor_set(v___x_1380_, 0, v_size_x27_1398_);
v___x_1409_ = v___x_1380_;
goto v_reusejp_1408_;
}
else
{
lean_object* v_reuseFailAlloc_1410_; 
v_reuseFailAlloc_1410_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1410_, 0, v_size_x27_1398_);
lean_ctor_set(v_reuseFailAlloc_1410_, 1, v_val_1407_);
v___x_1409_ = v_reuseFailAlloc_1410_;
goto v_reusejp_1408_;
}
v_reusejp_1408_:
{
return v___x_1409_;
}
}
else
{
lean_object* v___x_1412_; 
if (v_isShared_1381_ == 0)
{
lean_ctor_set(v___x_1380_, 1, v_buckets_x27_1400_);
lean_ctor_set(v___x_1380_, 0, v_size_x27_1398_);
v___x_1412_ = v___x_1380_;
goto v_reusejp_1411_;
}
else
{
lean_object* v_reuseFailAlloc_1413_; 
v_reuseFailAlloc_1413_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1413_, 0, v_size_x27_1398_);
lean_ctor_set(v_reuseFailAlloc_1413_, 1, v_buckets_x27_1400_);
v___x_1412_ = v_reuseFailAlloc_1413_;
goto v_reusejp_1411_;
}
v_reusejp_1411_:
{
return v___x_1412_;
}
}
}
else
{
lean_object* v___x_1414_; lean_object* v_buckets_x27_1415_; lean_object* v___x_1416_; lean_object* v___x_1417_; lean_object* v___x_1419_; 
lean_inc(v_bkt_1395_);
v___x_1414_ = lean_box(0);
v_buckets_x27_1415_ = lean_array_uset(v_buckets_1378_, v___x_1394_, v___x_1414_);
v___x_1416_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__4___redArg(v_a_1375_, v_b_1376_, v_bkt_1395_);
v___x_1417_ = lean_array_uset(v_buckets_x27_1415_, v___x_1394_, v___x_1416_);
if (v_isShared_1381_ == 0)
{
lean_ctor_set(v___x_1380_, 1, v___x_1417_);
v___x_1419_ = v___x_1380_;
goto v_reusejp_1418_;
}
else
{
lean_object* v_reuseFailAlloc_1420_; 
v_reuseFailAlloc_1420_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1420_, 0, v_size_1377_);
lean_ctor_set(v_reuseFailAlloc_1420_, 1, v___x_1417_);
v___x_1419_ = v_reuseFailAlloc_1420_;
goto v_reusejp_1418_;
}
v_reusejp_1418_:
{
return v___x_1419_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0_spec__0___redArg(lean_object* v_a_1422_, lean_object* v_fallback_1423_, lean_object* v_x_1424_){
_start:
{
if (!lean_is_scalar(v_x_1424_))
{
lean_object* v_key_1425_; lean_object* v_value_1426_; lean_object* v_tail_1427_; uint8_t v___x_1428_; 
v_key_1425_ = lean_ctor_get(v_x_1424_, 0);
v_value_1426_ = lean_ctor_get(v_x_1424_, 1);
v_tail_1427_ = lean_ctor_get(v_x_1424_, 2);
v___x_1428_ = lean_string_dec_eq(v_key_1425_, v_a_1422_);
if (v___x_1428_ == 0)
{
v_x_1424_ = v_tail_1427_;
goto _start;
}
else
{
lean_inc(v_value_1426_);
return v_value_1426_;
}
}
else
{
lean_inc(v_fallback_1423_);
return v_fallback_1423_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0_spec__0___redArg___boxed(lean_object* v_a_1430_, lean_object* v_fallback_1431_, lean_object* v_x_1432_){
_start:
{
lean_object* v_res_1433_; 
v_res_1433_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0_spec__0___redArg(v_a_1430_, v_fallback_1431_, v_x_1432_);
lean_dec(v_x_1432_);
lean_dec(v_fallback_1431_);
lean_dec_ref(v_a_1430_);
return v_res_1433_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0___redArg(lean_object* v_m_1434_, lean_object* v_a_1435_, lean_object* v_fallback_1436_){
_start:
{
lean_object* v_buckets_1437_; lean_object* v___x_1438_; uint64_t v___x_1439_; uint64_t v___x_1440_; uint64_t v___x_1441_; uint64_t v_fold_1442_; uint64_t v___x_1443_; uint64_t v___x_1444_; uint64_t v___x_1445_; size_t v___x_1446_; size_t v___x_1447_; size_t v___x_1448_; size_t v___x_1449_; size_t v___x_1450_; lean_object* v___x_1451_; lean_object* v___x_1452_; 
v_buckets_1437_ = lean_ctor_get(v_m_1434_, 1);
v___x_1438_ = lean_array_get_size(v_buckets_1437_);
v___x_1439_ = lean_string_hash(v_a_1435_);
v___x_1440_ = 32ULL;
v___x_1441_ = lean_uint64_shift_right(v___x_1439_, v___x_1440_);
v_fold_1442_ = lean_uint64_xor(v___x_1439_, v___x_1441_);
v___x_1443_ = 16ULL;
v___x_1444_ = lean_uint64_shift_right(v_fold_1442_, v___x_1443_);
v___x_1445_ = lean_uint64_xor(v_fold_1442_, v___x_1444_);
v___x_1446_ = lean_uint64_to_usize(v___x_1445_);
v___x_1447_ = lean_usize_of_nat(v___x_1438_);
v___x_1448_ = ((size_t)1ULL);
v___x_1449_ = lean_usize_sub(v___x_1447_, v___x_1448_);
v___x_1450_ = lean_usize_land(v___x_1446_, v___x_1449_);
v___x_1451_ = lean_array_uget_borrowed(v_buckets_1437_, v___x_1450_);
v___x_1452_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0_spec__0___redArg(v_a_1435_, v_fallback_1436_, v___x_1451_);
return v___x_1452_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0___redArg___boxed(lean_object* v_m_1453_, lean_object* v_a_1454_, lean_object* v_fallback_1455_){
_start:
{
lean_object* v_res_1456_; 
v_res_1456_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0___redArg(v_m_1453_, v_a_1454_, v_fallback_1455_);
lean_dec(v_fallback_1455_);
lean_dec_ref(v_a_1454_);
lean_dec_ref(v_m_1453_);
return v_res_1456_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__2(lean_object* v_as_1459_, size_t v_sz_1460_, size_t v_i_1461_, lean_object* v_b_1462_){
_start:
{
uint8_t v___x_1464_; 
v___x_1464_ = lean_usize_dec_lt(v_i_1461_, v_sz_1460_);
if (v___x_1464_ == 0)
{
uint8_t v_tag_1465_; 
v_tag_1465_ = 0;
struct lean_results_1 _res = {v_b_1462_, v_tag_1465_};
return _res;
}
else
{
lean_object* v_a_1466_; lean_object* v_file_1467_; lean_object* v_pos_1468_; lean_object* v_option_1469_; lean_object* v___x_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; lean_object* v_fst_1473_; lean_object* v_snd_1474_; lean_object* v___x_1476_; uint8_t v_isShared_1477_; uint8_t v_isSharedCheck_1496_; 
v_a_1466_ = lean_array_uget_borrowed(v_as_1459_, v_i_1461_);
v_file_1467_ = lean_ctor_get(v_a_1466_, 0);
v_pos_1468_ = lean_ctor_get(v_a_1466_, 1);
lean_inc_ref(v_pos_1468_);
v_option_1469_ = lean_ctor_get(v_a_1466_, 2);
v___x_1470_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__2___closed__0));
lean_inc_ref(v_file_1467_);
v___x_1471_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1471_, 0, v_file_1467_);
lean_ctor_set(v___x_1471_, 1, v___x_1470_);
v___x_1472_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0___redArg(v_b_1462_, v_file_1467_, v___x_1471_);
lean_dec_ref_known(v___x_1471_, 2);
v_fst_1473_ = lean_ctor_get(v___x_1472_, 0);
v_snd_1474_ = lean_ctor_get(v___x_1472_, 1);
v_isSharedCheck_1496_ = !lean_is_exclusive(v___x_1472_);
if (v_isSharedCheck_1496_ == 0)
{
v___x_1476_ = v___x_1472_;
v_isShared_1477_ = v_isSharedCheck_1496_;
goto v_resetjp_1475_;
}
else
{
lean_inc(v_snd_1474_);
lean_inc(v_fst_1473_);
lean_dec(v___x_1472_);
v___x_1476_ = lean_box(0);
v_isShared_1477_ = v_isSharedCheck_1496_;
goto v_resetjp_1475_;
}
v_resetjp_1475_:
{
lean_object* v_line_1478_; lean_object* v___x_1480_; uint8_t v_isShared_1481_; uint8_t v_isSharedCheck_1494_; 
v_line_1478_ = lean_ctor_get(v_pos_1468_, 0);
v_isSharedCheck_1494_ = !lean_is_exclusive(v_pos_1468_);
if (v_isSharedCheck_1494_ == 0)
{
lean_object* v_unused_1495_; 
v_unused_1495_ = lean_ctor_get(v_pos_1468_, 1);
lean_dec(v_unused_1495_);
v___x_1480_ = v_pos_1468_;
v_isShared_1481_ = v_isSharedCheck_1494_;
goto v_resetjp_1479_;
}
else
{
lean_inc(v_line_1478_);
lean_dec(v_pos_1468_);
v___x_1480_ = lean_box(0);
v_isShared_1481_ = v_isSharedCheck_1494_;
goto v_resetjp_1479_;
}
v_resetjp_1479_:
{
lean_object* v___x_1483_; 
lean_inc(v_option_1469_);
if (v_isShared_1477_ == 0)
{
lean_ctor_set(v___x_1476_, 1, v_option_1469_);
lean_ctor_set(v___x_1476_, 0, v_line_1478_);
v___x_1483_ = v___x_1476_;
goto v_reusejp_1482_;
}
else
{
lean_object* v_reuseFailAlloc_1493_; 
v_reuseFailAlloc_1493_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1493_, 0, v_line_1478_);
lean_ctor_set(v_reuseFailAlloc_1493_, 1, v_option_1469_);
v___x_1483_ = v_reuseFailAlloc_1493_;
goto v_reusejp_1482_;
}
v_reusejp_1482_:
{
lean_object* v___x_1484_; lean_object* v___x_1486_; 
v___x_1484_ = lean_array_push(v_snd_1474_, v___x_1483_);
if (v_isShared_1481_ == 0)
{
lean_ctor_set(v___x_1480_, 1, v___x_1484_);
lean_ctor_set(v___x_1480_, 0, v_fst_1473_);
v___x_1486_ = v___x_1480_;
goto v_reusejp_1485_;
}
else
{
lean_object* v_reuseFailAlloc_1492_; 
v_reuseFailAlloc_1492_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1492_, 0, v_fst_1473_);
lean_ctor_set(v_reuseFailAlloc_1492_, 1, v___x_1484_);
v___x_1486_ = v_reuseFailAlloc_1492_;
goto v_reusejp_1485_;
}
v_reusejp_1485_:
{
lean_object* v___x_1487_; size_t v___x_1488_; size_t v___x_1489_; 
lean_inc_ref(v_file_1467_);
v___x_1487_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1___redArg(v_b_1462_, v_file_1467_, v___x_1486_);
v___x_1488_ = ((size_t)1ULL);
v___x_1489_ = lean_usize_add(v_i_1461_, v___x_1488_);
v_i_1461_ = v___x_1489_;
v_b_1462_ = v___x_1487_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__2___boxed(lean_object* v_as_1497_, lean_object* v_sz_1498_, lean_object* v_i_1499_, lean_object* v_b_1500_, lean_object* v___y_1501_){
_start:
{
size_t v_sz_boxed_1502_; size_t v_i_boxed_1503_; lean_object* v_res_1504_; 
v_sz_boxed_1502_ = lean_unbox_usize(v_sz_1498_);
lean_dec(v_sz_1498_);
v_i_boxed_1503_ = lean_unbox_usize(v_i_1499_);
lean_dec(v_i_1499_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__2(v_as_1497_, v_sz_boxed_1502_, v_i_boxed_1503_, v_b_1500_);
v_res_1504_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1504_, 0, _res.v0);
}
lean_dec_ref(v_as_1497_);
return v_res_1504_;
}
}
static lean_object* _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles___closed__0(void){
_start:
{
lean_object* v___x_1505_; lean_object* v___x_1506_; lean_object* v___x_1507_; 
v___x_1505_ = lean_box(0);
v___x_1506_ = lean_unsigned_to_nat(16u);
v___x_1507_ = lean_mk_array(v___x_1506_, v___x_1505_);
return v___x_1507_;
}
}
static lean_object* _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles___closed__1(void){
_start:
{
lean_object* v___x_1508_; lean_object* v___x_1509_; lean_object* v_byFile_1510_; 
v___x_1508_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles___closed__0, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles___closed__0_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles___closed__0);
v___x_1509_ = lean_unsigned_to_nat(0u);
v_byFile_1510_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_byFile_1510_, 0, v___x_1509_);
lean_ctor_set(v_byFile_1510_, 1, v___x_1508_);
return v_byFile_1510_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles(lean_object* v_records_1511_){
_start:
{
lean_object* v___x_1513_; lean_object* v_byFile_1514_; size_t v_sz_1515_; size_t v___x_1516_; lean_object* v___y_1517_; uint8_t v___y_1518_; 
v___x_1513_ = lean_unsigned_to_nat(0u);
v_byFile_1514_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles___closed__1, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles___closed__1_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles___closed__1);
v_sz_1515_ = lean_array_size(v_records_1511_);
v___x_1516_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__2(v_records_1511_, v_sz_1515_, v___x_1516_, v_byFile_1514_);
v___y_1517_ = _res.v0;
v___y_1518_ = _res.v1;
}
if (v___y_1518_ == 0)
{
lean_object* v___y_1520_; lean_object* v_size_1526_; lean_object* v_buckets_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; uint8_t v___x_1530_; 
v_size_1526_ = lean_ctor_get(v___y_1517_, 0);
lean_inc(v_size_1526_);
v_buckets_1527_ = lean_ctor_get(v___y_1517_, 1);
lean_inc_ref(v_buckets_1527_);
lean_dec(v___y_1517_);
v___x_1528_ = lean_mk_empty_array_with_capacity(v_size_1526_);
lean_dec(v_size_1526_);
v___x_1529_ = lean_array_get_size(v_buckets_1527_);
v___x_1530_ = lean_nat_dec_lt(v___x_1513_, v___x_1529_);
if (v___x_1530_ == 0)
{
lean_dec_ref(v_buckets_1527_);
v___y_1520_ = v___x_1528_;
goto v___jp_1519_;
}
else
{
size_t v___x_1531_; lean_object* v___x_1532_; 
v___x_1531_ = lean_usize_of_nat(v___x_1529_);
v___x_1532_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__20(v_buckets_1527_, v___x_1516_, v___x_1531_, v___x_1528_);
lean_dec_ref(v_buckets_1527_);
v___y_1520_ = v___x_1532_;
goto v___jp_1519_;
}
v___jp_1519_:
{
lean_object* v___x_1521_; size_t v_sz_1522_; lean_object* v___y_1523_; uint8_t v___y_1524_; 
v___x_1521_ = lean_box(0);
v_sz_1522_ = lean_array_size(v___y_1520_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18(v___y_1520_, v_sz_1522_, v___x_1516_, v___x_1521_);
v___y_1523_ = _res.v0;
v___y_1524_ = _res.v1;
}
lean_dec_ref(v___y_1520_);
if (v___y_1524_ == 0)
{
uint8_t v_tag_1525_; 
lean_dec(v___y_1523_);
v_tag_1525_ = 0;
struct lean_results_1 _res = {v___x_1521_, v_tag_1525_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1523_, v___y_1524_};
return _res;
}
}
}
else
{
uint8_t v_tag_1533_; 
v_tag_1533_ = 1;
struct lean_results_1 _res = {v___y_1517_, v_tag_1533_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles___boxed(lean_object* v_records_1534_, lean_object* v_a_1535_){
_start:
{
lean_object* v_res_1536_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles(v_records_1534_);
v_res_1536_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1536_, 0, _res.v0);
}
lean_dec_ref(v_records_1534_);
return v_res_1536_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0(lean_object* v_00_u03b2_1537_, lean_object* v_m_1538_, lean_object* v_a_1539_, lean_object* v_fallback_1540_){
_start:
{
lean_object* v___x_1541_; 
v___x_1541_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0___redArg(v_m_1538_, v_a_1539_, v_fallback_1540_);
return v___x_1541_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0___boxed(lean_object* v_00_u03b2_1542_, lean_object* v_m_1543_, lean_object* v_a_1544_, lean_object* v_fallback_1545_){
_start:
{
lean_object* v_res_1546_; 
v_res_1546_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0(v_00_u03b2_1542_, v_m_1543_, v_a_1544_, v_fallback_1545_);
lean_dec(v_fallback_1545_);
lean_dec_ref(v_a_1544_);
lean_dec_ref(v_m_1543_);
return v_res_1546_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1(lean_object* v_00_u03b2_1547_, lean_object* v_m_1548_, lean_object* v_a_1549_, lean_object* v_b_1550_){
_start:
{
lean_object* v___x_1551_; 
v___x_1551_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1___redArg(v_m_1548_, v_a_1549_, v_b_1550_);
return v___x_1551_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3(lean_object* v_00_u03b2_1552_, lean_object* v_m_1553_, lean_object* v_a_1554_, lean_object* v_fallback_1555_){
_start:
{
lean_object* v___x_1556_; 
v___x_1556_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3___redArg(v_m_1553_, v_a_1554_, v_fallback_1555_);
return v___x_1556_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3___boxed(lean_object* v_00_u03b2_1557_, lean_object* v_m_1558_, lean_object* v_a_1559_, lean_object* v_fallback_1560_){
_start:
{
lean_object* v_res_1561_; 
v_res_1561_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3(v_00_u03b2_1557_, v_m_1558_, v_a_1559_, v_fallback_1560_);
lean_dec(v_fallback_1560_);
lean_dec(v_a_1559_);
lean_dec_ref(v_m_1558_);
return v_res_1561_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5(lean_object* v_00_u03b2_1562_, lean_object* v_m_1563_, lean_object* v_a_1564_, lean_object* v_b_1565_){
_start:
{
lean_object* v___x_1566_; 
v___x_1566_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5___redArg(v_m_1563_, v_a_1564_, v_b_1565_);
return v___x_1566_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__8(lean_object* v_a_1567_, lean_object* v___x_1568_, lean_object* v___x_1569_, lean_object* v_inst_1570_, lean_object* v_R_1571_, lean_object* v_a_1572_, lean_object* v_b_1573_){
_start:
{
lean_object* v___x_1574_; 
v___x_1574_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__8___redArg(v_a_1567_, v___x_1568_, v___x_1569_, v_a_1572_, v_b_1573_);
return v___x_1574_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__8___boxed(lean_object* v_a_1575_, lean_object* v___x_1576_, lean_object* v___x_1577_, lean_object* v_inst_1578_, lean_object* v_R_1579_, lean_object* v_a_1580_, lean_object* v_b_1581_){
_start:
{
lean_object* v_res_1582_; 
v_res_1582_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__8(v_a_1575_, v___x_1576_, v___x_1577_, v_inst_1578_, v_R_1579_, v_a_1580_, v_b_1581_);
lean_dec_ref(v___x_1576_);
return v_res_1582_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11(lean_object* v___x_1583_, lean_object* v___x_1584_, lean_object* v_n_1585_, lean_object* v_as_1586_, size_t v_lo_1587_, size_t v_hi_1588_, size_t v_i_1589_, size_t v_k_1590_, lean_object* v_hli_1591_, lean_object* v_hik_1592_, lean_object* v_hkh_1593_, lean_object* v_hhn_1594_){
_start:
{
lean_object* v___x_1595_; 
v___x_1595_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg(v___x_1583_, v___x_1584_, v_as_1586_, v_lo_1587_, v_hi_1588_, v_i_1589_, v_k_1590_);
return v___x_1595_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___boxed(lean_object* v___x_1596_, lean_object* v___x_1597_, lean_object* v_n_1598_, lean_object* v_as_1599_, lean_object* v_lo_1600_, lean_object* v_hi_1601_, lean_object* v_i_1602_, lean_object* v_k_1603_, lean_object* v_hli_1604_, lean_object* v_hik_1605_, lean_object* v_hkh_1606_, lean_object* v_hhn_1607_){
_start:
{
size_t v_lo_boxed_1608_; size_t v_hi_boxed_1609_; size_t v_i_boxed_1610_; size_t v_k_boxed_1611_; lean_object* v_res_1612_; 
v_lo_boxed_1608_ = lean_unbox_usize(v_lo_1600_);
lean_dec(v_lo_1600_);
v_hi_boxed_1609_ = lean_unbox_usize(v_hi_1601_);
lean_dec(v_hi_1601_);
v_i_boxed_1610_ = lean_unbox_usize(v_i_1602_);
lean_dec(v_i_1602_);
v_k_boxed_1611_ = lean_unbox_usize(v_k_1603_);
lean_dec(v_k_1603_);
v_res_1612_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11(v___x_1596_, v___x_1597_, v_n_1598_, v_as_1599_, v_lo_boxed_1608_, v_hi_boxed_1609_, v_i_boxed_1610_, v_k_boxed_1611_, v_hli_1604_, v_hik_1605_, v_hkh_1606_, v_hhn_1607_);
lean_dec(v_n_1598_);
lean_dec(v___x_1597_);
lean_dec(v___x_1596_);
return v_res_1612_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14(lean_object* v_n_1613_, lean_object* v_as_1614_, size_t v_lo_1615_, size_t v_hi_1616_, size_t v_i_1617_, size_t v_k_1618_, lean_object* v_hli_1619_, lean_object* v_hik_1620_, lean_object* v_hkh_1621_, lean_object* v_hhn_1622_){
_start:
{
lean_object* v___x_1623_; 
v___x_1623_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg(v_as_1614_, v_lo_1615_, v_hi_1616_, v_i_1617_, v_k_1618_);
return v___x_1623_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___boxed(lean_object* v_n_1624_, lean_object* v_as_1625_, lean_object* v_lo_1626_, lean_object* v_hi_1627_, lean_object* v_i_1628_, lean_object* v_k_1629_, lean_object* v_hli_1630_, lean_object* v_hik_1631_, lean_object* v_hkh_1632_, lean_object* v_hhn_1633_){
_start:
{
size_t v_lo_boxed_1634_; size_t v_hi_boxed_1635_; size_t v_i_boxed_1636_; size_t v_k_boxed_1637_; lean_object* v_res_1638_; 
v_lo_boxed_1634_ = lean_unbox_usize(v_lo_1626_);
lean_dec(v_lo_1626_);
v_hi_boxed_1635_ = lean_unbox_usize(v_hi_1627_);
lean_dec(v_hi_1627_);
v_i_boxed_1636_ = lean_unbox_usize(v_i_1628_);
lean_dec(v_i_1628_);
v_k_boxed_1637_ = lean_unbox_usize(v_k_1629_);
lean_dec(v_k_1629_);
v_res_1638_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14(v_n_1624_, v_as_1625_, v_lo_boxed_1634_, v_hi_boxed_1635_, v_i_boxed_1636_, v_k_boxed_1637_, v_hli_1630_, v_hik_1631_, v_hkh_1632_, v_hhn_1633_);
lean_dec(v_n_1624_);
return v_res_1638_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0_spec__0(lean_object* v_00_u03b2_1639_, lean_object* v_a_1640_, lean_object* v_fallback_1641_, lean_object* v_x_1642_){
_start:
{
lean_object* v___x_1643_; 
v___x_1643_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0_spec__0___redArg(v_a_1640_, v_fallback_1641_, v_x_1642_);
return v___x_1643_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1644_, lean_object* v_a_1645_, lean_object* v_fallback_1646_, lean_object* v_x_1647_){
_start:
{
lean_object* v_res_1648_; 
v_res_1648_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0_spec__0(v_00_u03b2_1644_, v_a_1645_, v_fallback_1646_, v_x_1647_);
lean_dec(v_x_1647_);
lean_dec(v_fallback_1646_);
lean_dec_ref(v_a_1645_);
return v_res_1648_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__2(lean_object* v_00_u03b2_1649_, lean_object* v_a_1650_, lean_object* v_x_1651_){
_start:
{
uint8_t v___x_1652_; 
v___x_1652_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__2___redArg(v_a_1650_, v_x_1651_);
return v___x_1652_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__2___boxed(lean_object* v_00_u03b2_1653_, lean_object* v_a_1654_, lean_object* v_x_1655_){
_start:
{
uint8_t v_res_1656_; lean_object* v_r_1657_; 
v_res_1656_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__2(v_00_u03b2_1653_, v_a_1654_, v_x_1655_);
lean_dec(v_x_1655_);
lean_dec_ref(v_a_1654_);
v_r_1657_ = lean_box(v_res_1656_);
return v_r_1657_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__3(lean_object* v_00_u03b2_1658_, lean_object* v_data_1659_){
_start:
{
lean_object* v___x_1660_; 
v___x_1660_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__3___redArg(v_data_1659_);
return v___x_1660_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__4(lean_object* v_00_u03b2_1661_, lean_object* v_a_1662_, lean_object* v_b_1663_, lean_object* v_x_1664_){
_start:
{
lean_object* v___x_1665_; 
v___x_1665_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__4___redArg(v_a_1662_, v_b_1663_, v_x_1664_);
return v___x_1665_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3_spec__7(lean_object* v_00_u03b2_1666_, lean_object* v_a_1667_, lean_object* v_fallback_1668_, lean_object* v_x_1669_){
_start:
{
lean_object* v___x_1670_; 
v___x_1670_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3_spec__7___redArg(v_a_1667_, v_fallback_1668_, v_x_1669_);
return v___x_1670_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3_spec__7___boxed(lean_object* v_00_u03b2_1671_, lean_object* v_a_1672_, lean_object* v_fallback_1673_, lean_object* v_x_1674_){
_start:
{
lean_object* v_res_1675_; 
v_res_1675_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3_spec__7(v_00_u03b2_1671_, v_a_1672_, v_fallback_1673_, v_x_1674_);
lean_dec(v_x_1674_);
lean_dec(v_fallback_1673_);
lean_dec(v_a_1672_);
return v_res_1675_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__11(lean_object* v_00_u03b2_1676_, lean_object* v_a_1677_, lean_object* v_x_1678_){
_start:
{
uint8_t v___x_1679_; 
v___x_1679_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__11___redArg(v_a_1677_, v_x_1678_);
return v___x_1679_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__11___boxed(lean_object* v_00_u03b2_1680_, lean_object* v_a_1681_, lean_object* v_x_1682_){
_start:
{
uint8_t v_res_1683_; lean_object* v_r_1684_; 
v_res_1683_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__11(v_00_u03b2_1680_, v_a_1681_, v_x_1682_);
lean_dec(v_x_1682_);
lean_dec(v_a_1681_);
v_r_1684_ = lean_box(v_res_1683_);
return v_r_1684_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__12(lean_object* v_00_u03b2_1685_, lean_object* v_data_1686_){
_start:
{
lean_object* v___x_1687_; 
v___x_1687_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__12___redArg(v_data_1686_);
return v___x_1687_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__13(lean_object* v_00_u03b2_1688_, lean_object* v_a_1689_, lean_object* v_b_1690_, lean_object* v_x_1691_){
_start:
{
lean_object* v___x_1692_; 
v___x_1692_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__13___redArg(v_a_1689_, v_b_1690_, v_x_1691_);
return v___x_1692_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__3_spec__5(lean_object* v_00_u03b2_1693_, lean_object* v_i_1694_, lean_object* v_source_1695_, lean_object* v_target_1696_){
_start:
{
lean_object* v___x_1697_; 
v___x_1697_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__3_spec__5___redArg(v_i_1694_, v_source_1695_, v_target_1696_);
return v___x_1697_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__12_spec__15(lean_object* v_00_u03b2_1698_, lean_object* v_i_1699_, lean_object* v_source_1700_, lean_object* v_target_1701_){
_start:
{
lean_object* v___x_1702_; 
v___x_1702_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__12_spec__15___redArg(v_i_1699_, v_source_1700_, v_target_1701_);
return v___x_1702_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__3_spec__5_spec__26(lean_object* v_00_u03b2_1703_, lean_object* v_x_1704_, lean_object* v_x_1705_){
_start:
{
lean_object* v___x_1706_; 
v___x_1706_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__3_spec__5_spec__26___redArg(v_x_1704_, v_x_1705_);
return v___x_1706_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__12_spec__15_spec__33(lean_object* v_00_u03b2_1707_, lean_object* v_x_1708_, lean_object* v_x_1709_){
_start:
{
lean_object* v___x_1710_; 
v___x_1710_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__12_spec__15_spec__33___redArg(v_x_1708_, v_x_1709_);
return v___x_1710_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__1___redArg(lean_object* v_declName_1711_, lean_object* v___y_1712_){
_start:
{
lean_object* v___x_1714_; lean_object* v_env_1715_; lean_object* v___x_1716_; lean_object* v_env_1717_; lean_object* v___x_1718_; lean_object* v_toEnvExtension_1719_; lean_object* v_asyncMode_1720_; uint8_t v___x_1721_; lean_object* v___x_1722_; 
v___x_1714_ = lean_st_ref_get(v___y_1712_);
v_env_1715_ = lean_ctor_get(v___x_1714_, 0);
lean_inc_ref(v_env_1715_);
lean_dec(v___x_1714_);
v___x_1716_ = lean_st_ref_get(v___y_1712_);
v_env_1717_ = lean_ctor_get(v___x_1716_, 0);
lean_inc_ref(v_env_1717_);
lean_dec(v___x_1716_);
v___x_1718_ = l_Lean_declRangeExt;
v_toEnvExtension_1719_ = lean_ctor_get(v___x_1718_, 0);
v_asyncMode_1720_ = lean_ctor_get(v_toEnvExtension_1719_, 2);
v___x_1721_ = 0;
lean_inc(v_declName_1711_);
v___x_1722_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_1718_, v_env_1715_, v_declName_1711_, v_asyncMode_1720_, v___x_1721_);
lean_dec_ref(v_env_1715_);
if (!lean_is_scalar(v___x_1722_))
{
uint8_t v_tag_1726_; 
lean_dec_ref(v_env_1717_);
lean_dec(v_declName_1711_);
v_tag_1726_ = 0;
struct lean_results_1 _res = {v___x_1722_, v_tag_1726_};
return _res;
}
else
{
uint8_t v___x_1723_; lean_object* v___x_1724_; uint8_t v_tag_1725_; 
v___x_1723_ = 1;
v___x_1724_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_1718_, v_env_1717_, v_declName_1711_, v_asyncMode_1720_, v___x_1723_);
lean_dec_ref(v_env_1717_);
v_tag_1725_ = 0;
struct lean_results_1 _res = {v___x_1724_, v_tag_1725_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__1___redArg___boxed(lean_object* v_declName_1727_, lean_object* v___y_1728_, lean_object* v___y_1729_){
_start:
{
lean_object* v_res_1730_; 
{
struct lean_results_1 _res = l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__1___redArg(v_declName_1727_, v___y_1728_);
v_res_1730_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1730_, 0, _res.v0);
}
lean_dec(v___y_1728_);
return v_res_1730_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isRec___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__0___redArg(lean_object* v_declName_1731_, lean_object* v___y_1732_){
_start:
{
lean_object* v___x_1734_; lean_object* v_env_1735_; uint8_t v___x_1736_; uint8_t v_tag_1737_; lean_object* v___x_1738_; 
v___x_1734_ = lean_st_ref_get(v___y_1732_);
v_env_1735_ = lean_ctor_get(v___x_1734_, 0);
lean_inc_ref(v_env_1735_);
lean_dec(v___x_1734_);
v___x_1736_ = l_Lean_isRecCore(v_env_1735_, v_declName_1731_);
lean_dec_ref(v_env_1735_);
v_tag_1737_ = 0;
v___x_1738_ = lean_box(v___x_1736_);
struct lean_results_1 _res = {v___x_1738_, v_tag_1737_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_isRec___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_declName_1739_, lean_object* v___y_1740_, lean_object* v___y_1741_){
_start:
{
lean_object* v_res_1742_; 
{
struct lean_results_1 _res = l_Lean_isRec___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__0___redArg(v_declName_1739_, v___y_1740_);
v_res_1742_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1742_, 0, _res.v0);
}
lean_dec(v___y_1740_);
lean_dec(v_declName_1739_);
return v_res_1742_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0(lean_object* v_declName_1743_, lean_object* v___y_1744_, lean_object* v___y_1745_){
_start:
{
lean_object* v_ranges_1748_; lean_object* v___x_1754_; lean_object* v_env_1755_; lean_object* v___y_1756_; uint8_t v___y_1757_; uint8_t v___x_1762_; 
v___x_1754_ = lean_st_ref_get(v___y_1745_);
v_env_1755_ = lean_ctor_get(v___x_1754_, 0);
lean_inc_ref(v_env_1755_);
lean_dec(v___x_1754_);
{
struct lean_results_1 _res = l_Lean_isRec___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__0___redArg(v_declName_1743_, v___y_1745_);
v___y_1756_ = _res.v0;
v___y_1757_ = _res.v1;
}
lean_inc(v_declName_1743_);
v___x_1762_ = l_Lean_isAuxRecursor(v_env_1755_, v_declName_1743_);
if (v___x_1762_ == 0)
{
uint8_t v___x_1763_; 
lean_inc(v_declName_1743_);
v___x_1763_ = l_Lean_isNoConfusion(v_env_1755_, v_declName_1743_);
lean_dec_ref(v_env_1755_);
if (v___x_1763_ == 0)
{
uint8_t v___x_1764_; 
v___x_1764_ = lean_unbox(v___y_1756_);
lean_dec(v___y_1756_);
if (v___x_1764_ == 0)
{
lean_object* v___y_1765_; uint8_t v___y_1766_; 
lean_inc(v_declName_1743_);
{
struct lean_results_1 _res = l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__1___redArg(v_declName_1743_, v___y_1745_);
v___y_1765_ = _res.v0;
v___y_1766_ = _res.v1;
}
v_ranges_1748_ = v___y_1765_;
goto v___jp_1747_;
}
else
{
goto v___jp_1758_;
}
}
else
{
lean_dec(v___y_1756_);
goto v___jp_1758_;
}
}
else
{
lean_dec(v___y_1756_);
lean_dec_ref(v_env_1755_);
goto v___jp_1758_;
}
v___jp_1747_:
{
if (!lean_is_scalar(v_ranges_1748_))
{
uint8_t v_tag_1753_; 
lean_dec(v_declName_1743_);
v_tag_1753_ = 0;
struct lean_results_1 _res = {v_ranges_1748_, v_tag_1753_};
return _res;
}
else
{
lean_object* v___x_1749_; lean_object* v___x_1750_; lean_object* v___x_1751_; uint8_t v_tag_1752_; 
v___x_1749_ = l_Lean_builtinDeclRanges;
v___x_1750_ = lean_st_ref_get(v___x_1749_);
v___x_1751_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_1750_, v_declName_1743_);
lean_dec(v_declName_1743_);
lean_dec(v___x_1750_);
v_tag_1752_ = 0;
struct lean_results_1 _res = {v___x_1751_, v_tag_1752_};
return _res;
}
}
v___jp_1758_:
{
lean_object* v___x_1759_; lean_object* v___y_1760_; uint8_t v___y_1761_; 
v___x_1759_ = l_Lean_Name_getPrefix(v_declName_1743_);
{
struct lean_results_1 _res = l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__1___redArg(v___x_1759_, v___y_1745_);
v___y_1760_ = _res.v0;
v___y_1761_ = _res.v1;
}
v_ranges_1748_ = v___y_1760_;
goto v___jp_1747_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0___boxed(lean_object* v_declName_1767_, lean_object* v___y_1768_, lean_object* v___y_1769_, lean_object* v___y_1770_){
_start:
{
lean_object* v_res_1771_; 
{
struct lean_results_1 _res = l_Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0(v_declName_1767_, v___y_1768_, v___y_1769_);
v_res_1771_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1771_, 0, _res.v0);
}
lean_dec(v___y_1769_);
lean_dec_ref(v___y_1768_);
return v_res_1771_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f(lean_object* v_failMod_1772_, lean_object* v_site_1773_, lean_object* v_a_1774_, lean_object* v_a_1775_){
_start:
{
if (lean_ptr_tag(v_site_1773_) == 0)
{
lean_object* v_name_1777_; lean_object* v___y_1778_; uint8_t v___y_1779_; 
v_name_1777_ = lean_ctor_get(v_site_1773_, 0);
lean_inc(v_name_1777_);
lean_dec_ref_known(v_site_1773_, 1);
{
struct lean_results_1 _res = l_Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0(v_name_1777_, v_a_1774_, v_a_1775_);
v___y_1778_ = _res.v0;
v___y_1779_ = _res.v1;
}
if (v___y_1779_ == 0)
{
if (!lean_is_scalar(v___y_1778_))
{
lean_object* v_val_1782_; lean_object* v___x_1784_; uint8_t v_isShared_1785_; uint8_t v_isSharedCheck_1792_; 
v_val_1782_ = lean_ctor_get(v___y_1778_, 0);
v_isSharedCheck_1792_ = !lean_is_exclusive(v___y_1778_);
if (v_isSharedCheck_1792_ == 0)
{
v___x_1784_ = v___y_1778_;
v_isShared_1785_ = v_isSharedCheck_1792_;
goto v_resetjp_1783_;
}
else
{
lean_inc(v_val_1782_);
lean_dec(v___y_1778_);
v___x_1784_ = lean_box(0);
v_isShared_1785_ = v_isSharedCheck_1792_;
goto v_resetjp_1783_;
}
v_resetjp_1783_:
{
lean_object* v_range_1786_; lean_object* v_pos_1787_; lean_object* v___x_1789_; 
v_range_1786_ = lean_ctor_get(v_val_1782_, 0);
lean_inc_ref(v_range_1786_);
lean_dec(v_val_1782_);
v_pos_1787_ = lean_ctor_get(v_range_1786_, 0);
lean_inc_ref(v_pos_1787_);
lean_dec_ref(v_range_1786_);
if (v_isShared_1785_ == 0)
{
lean_ctor_set(v___x_1784_, 0, v_pos_1787_);
v___x_1789_ = v___x_1784_;
goto v_reusejp_1788_;
}
else
{
lean_object* v_reuseFailAlloc_1791_; 
v_reuseFailAlloc_1791_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1791_, 0, v_pos_1787_);
v___x_1789_ = v_reuseFailAlloc_1791_;
goto v_reusejp_1788_;
}
v_reusejp_1788_:
{
uint8_t v_tag_1790_; 
v_tag_1790_ = 0;
struct lean_results_1 _res = {v___x_1789_, v_tag_1790_};
return _res;
}
}
}
else
{
lean_object* v___x_1780_; uint8_t v_tag_1781_; 
v___x_1780_ = lean_box(0);
v_tag_1781_ = 0;
struct lean_results_1 _res = {v___x_1780_, v_tag_1781_};
return _res;
}
}
else
{
uint8_t v_tag_1793_; 
v_tag_1793_ = 1;
struct lean_results_1 _res = {v___y_1778_, v_tag_1793_};
return _res;
}
}
else
{
lean_object* v_n_1794_; lean_object* v___x_1795_; lean_object* v_env_1796_; lean_object* v___x_1797_; 
v_n_1794_ = lean_ctor_get(v_site_1773_, 0);
lean_inc(v_n_1794_);
lean_dec_ref_known(v_site_1773_, 1);
v___x_1795_ = lean_st_ref_get(v_a_1775_);
v_env_1796_ = lean_ctor_get(v___x_1795_, 0);
lean_inc_ref(v_env_1796_);
lean_dec(v___x_1795_);
v___x_1797_ = l_Lean_getVersoModuleDoc_x3f(v_env_1796_, v_failMod_1772_);
lean_dec_ref(v_env_1796_);
if (lean_obj_tag(v___x_1797_) == 1)
{
lean_object* v_val_1798_; lean_object* v___x_1800_; uint8_t v_isShared_1801_; uint8_t v_isSharedCheck_1813_; 
v_val_1798_ = lean_ctor_get(v___x_1797_, 0);
v_isSharedCheck_1813_ = !lean_is_exclusive(v___x_1797_);
if (v_isSharedCheck_1813_ == 0)
{
v___x_1800_ = v___x_1797_;
v_isShared_1801_ = v_isSharedCheck_1813_;
goto v_resetjp_1799_;
}
else
{
lean_inc(v_val_1798_);
lean_dec(v___x_1797_);
v___x_1800_ = lean_box(0);
v_isShared_1801_ = v_isSharedCheck_1813_;
goto v_resetjp_1799_;
}
v_resetjp_1799_:
{
lean_object* v___x_1802_; uint8_t v___x_1803_; 
v___x_1802_ = lean_array_get_size(v_val_1798_);
v___x_1803_ = lean_nat_dec_lt(v_n_1794_, v___x_1802_);
if (v___x_1803_ == 0)
{
lean_object* v___x_1804_; uint8_t v_tag_1805_; 
lean_del_object(v___x_1800_);
lean_dec(v_val_1798_);
lean_dec(v_n_1794_);
v___x_1804_ = lean_box(0);
v_tag_1805_ = 0;
struct lean_results_1 _res = {v___x_1804_, v_tag_1805_};
return _res;
}
else
{
lean_object* v___x_1806_; lean_object* v_declarationRange_1807_; lean_object* v_pos_1808_; lean_object* v___x_1810_; 
v___x_1806_ = lean_array_fget(v_val_1798_, v_n_1794_);
lean_dec(v_n_1794_);
lean_dec(v_val_1798_);
v_declarationRange_1807_ = lean_ctor_get(v___x_1806_, 2);
lean_inc_ref(v_declarationRange_1807_);
lean_dec(v___x_1806_);
v_pos_1808_ = lean_ctor_get(v_declarationRange_1807_, 0);
lean_inc_ref(v_pos_1808_);
lean_dec_ref(v_declarationRange_1807_);
if (v_isShared_1801_ == 0)
{
lean_ctor_set(v___x_1800_, 0, v_pos_1808_);
v___x_1810_ = v___x_1800_;
goto v_reusejp_1809_;
}
else
{
lean_object* v_reuseFailAlloc_1812_; 
v_reuseFailAlloc_1812_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1812_, 0, v_pos_1808_);
v___x_1810_ = v_reuseFailAlloc_1812_;
goto v_reusejp_1809_;
}
v_reusejp_1809_:
{
uint8_t v_tag_1811_; 
v_tag_1811_ = 0;
struct lean_results_1 _res = {v___x_1810_, v_tag_1811_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1814_; uint8_t v_tag_1815_; 
lean_dec(v___x_1797_);
lean_dec(v_n_1794_);
v___x_1814_ = lean_box(0);
v_tag_1815_ = 0;
struct lean_results_1 _res = {v___x_1814_, v_tag_1815_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f___boxed(lean_object* v_failMod_1816_, lean_object* v_site_1817_, lean_object* v_a_1818_, lean_object* v_a_1819_, lean_object* v_a_1820_){
_start:
{
lean_object* v_res_1821_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f(v_failMod_1816_, v_site_1817_, v_a_1818_, v_a_1819_);
v_res_1821_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1821_, 0, _res.v0);
}
lean_dec(v_a_1819_);
lean_dec_ref(v_a_1818_);
lean_dec(v_failMod_1816_);
return v_res_1821_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isRec___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__0(lean_object* v_declName_1822_, lean_object* v___y_1823_, lean_object* v___y_1824_){
_start:
{
return l_Lean_isRec___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__0___redArg(v_declName_1822_, v___y_1824_);
}
}
LEAN_EXPORT lean_object* l_Lean_isRec___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__0___boxed(lean_object* v_declName_1828_, lean_object* v___y_1829_, lean_object* v___y_1830_, lean_object* v___y_1831_){
_start:
{
lean_object* v_res_1832_; 
{
struct lean_results_1 _res = l_Lean_isRec___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__0(v_declName_1828_, v___y_1829_, v___y_1830_);
v_res_1832_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1832_, 0, _res.v0);
}
lean_dec(v___y_1830_);
lean_dec_ref(v___y_1829_);
lean_dec(v_declName_1828_);
return v_res_1832_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__1(lean_object* v_declName_1833_, lean_object* v___y_1834_, lean_object* v___y_1835_){
_start:
{
return l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__1___redArg(v_declName_1833_, v___y_1835_);
}
}
LEAN_EXPORT lean_object* l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__1___boxed(lean_object* v_declName_1839_, lean_object* v___y_1840_, lean_object* v___y_1841_, lean_object* v___y_1842_){
_start:
{
lean_object* v_res_1843_; 
{
struct lean_results_1 _res = l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__1(v_declName_1839_, v___y_1840_, v___y_1841_);
v_res_1843_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1843_, 0, _res.v0);
}
lean_dec(v___y_1841_);
lean_dec_ref(v___y_1840_);
return v_res_1843_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_describeSite(lean_object* v_x_1847_){
_start:
{
if (lean_ptr_tag(v_x_1847_) == 0)
{
lean_object* v_name_1848_; lean_object* v___x_1849_; uint8_t v___x_1850_; lean_object* v___x_1851_; lean_object* v___x_1852_; lean_object* v___x_1853_; lean_object* v___x_1854_; 
v_name_1848_ = lean_ctor_get(v_x_1847_, 0);
lean_inc(v_name_1848_);
lean_dec_ref_known(v_x_1847_, 1);
v___x_1849_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_describeSite___closed__0));
v___x_1850_ = 1;
v___x_1851_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1848_, v___x_1850_);
v___x_1852_ = lean_string_append(v___x_1849_, v___x_1851_);
lean_dec_ref(v___x_1851_);
v___x_1853_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_describeSite___closed__1));
v___x_1854_ = lean_string_append(v___x_1852_, v___x_1853_);
return v___x_1854_;
}
else
{
lean_object* v_n_1855_; lean_object* v___x_1856_; lean_object* v___x_1857_; lean_object* v___x_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; 
v_n_1855_ = lean_ctor_get(v_x_1847_, 0);
lean_inc(v_n_1855_);
lean_dec_ref_known(v_x_1847_, 1);
v___x_1856_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_describeSite___closed__2));
v___x_1857_ = lean_unsigned_to_nat(1u);
v___x_1858_ = lean_nat_add(v_n_1855_, v___x_1857_);
lean_dec(v_n_1855_);
v___x_1859_ = l_Nat_reprFast(v___x_1858_);
lean_dec(v___x_1858_);
v___x_1860_ = lean_string_append(v___x_1856_, v___x_1859_);
lean_dec_ref(v___x_1859_);
return v___x_1860_;
}
}
}
static lean_object* _init_l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_1861_; lean_object* v___x_1862_; 
v___x_1861_ = l_Lean_Linter_instInhabitedLinterSetsState_default;
v___x_1862_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1861_);
return v___x_1862_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___redArg(lean_object* v_o_1863_, lean_object* v___y_1864_){
_start:
{
lean_object* v___x_1866_; lean_object* v_env_1867_; lean_object* v___x_1868_; lean_object* v_toEnvExtension_1869_; lean_object* v_asyncMode_1870_; lean_object* v___x_1871_; uint8_t v___x_1872_; lean_object* v___x_1873_; lean_object* v___x_1874_; lean_object* v_state_1875_; lean_object* v_merged_1876_; lean_object* v___x_1878_; uint8_t v_isShared_1879_; uint8_t v_isSharedCheck_1884_; 
v___x_1866_ = lean_st_ref_get(v___y_1864_);
v_env_1867_ = lean_ctor_get(v___x_1866_, 0);
lean_inc_ref(v_env_1867_);
lean_dec(v___x_1866_);
v___x_1868_ = l_Lean_Linter_linterSetsExt;
v_toEnvExtension_1869_ = lean_ctor_get(v___x_1868_, 0);
v_asyncMode_1870_ = lean_ctor_get(v_toEnvExtension_1869_, 2);
v___x_1871_ = lean_box(0);
v___x_1872_ = 0;
v___x_1873_ = lean_obj_once(&l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___redArg___closed__0, &l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___redArg___closed__0_once, _init_l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___redArg___closed__0);
v___x_1874_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1873_, v_toEnvExtension_1869_, v_env_1867_, v_asyncMode_1870_, v___x_1871_, v___x_1872_);
lean_dec_ref(v_env_1867_);
v_state_1875_ = lean_ctor_get(v___x_1874_, 1);
lean_inc(v_state_1875_);
lean_dec(v___x_1874_);
v_merged_1876_ = lean_ctor_get(v_state_1875_, 0);
v_isSharedCheck_1884_ = !lean_is_exclusive(v_state_1875_);
if (v_isSharedCheck_1884_ == 0)
{
lean_object* v_unused_1885_; 
v_unused_1885_ = lean_ctor_get(v_state_1875_, 1);
lean_dec(v_unused_1885_);
v___x_1878_ = v_state_1875_;
v_isShared_1879_ = v_isSharedCheck_1884_;
goto v_resetjp_1877_;
}
else
{
lean_inc(v_merged_1876_);
lean_dec(v_state_1875_);
v___x_1878_ = lean_box(0);
v_isShared_1879_ = v_isSharedCheck_1884_;
goto v_resetjp_1877_;
}
v_resetjp_1877_:
{
lean_object* v___x_1881_; 
if (v_isShared_1879_ == 0)
{
lean_ctor_set(v___x_1878_, 1, v_merged_1876_);
lean_ctor_set(v___x_1878_, 0, v_o_1863_);
v___x_1881_ = v___x_1878_;
goto v_reusejp_1880_;
}
else
{
lean_object* v_reuseFailAlloc_1883_; 
v_reuseFailAlloc_1883_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1883_, 0, v_o_1863_);
lean_ctor_set(v_reuseFailAlloc_1883_, 1, v_merged_1876_);
v___x_1881_ = v_reuseFailAlloc_1883_;
goto v_reusejp_1880_;
}
v_reusejp_1880_:
{
uint8_t v_tag_1882_; 
v_tag_1882_ = 0;
struct lean_results_1 _res = {v___x_1881_, v_tag_1882_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___redArg___boxed(lean_object* v_o_1886_, lean_object* v___y_1887_, lean_object* v___y_1888_){
_start:
{
lean_object* v_res_1889_; 
{
struct lean_results_1 _res = l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___redArg(v_o_1886_, v___y_1887_);
v_res_1889_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1889_, 0, _res.v0);
}
lean_dec(v___y_1887_);
return v_res_1889_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0(lean_object* v_o_1890_, lean_object* v___y_1891_, lean_object* v___y_1892_){
_start:
{
return l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___redArg(v_o_1890_, v___y_1892_);
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___boxed(lean_object* v_o_1896_, lean_object* v___y_1897_, lean_object* v___y_1898_, lean_object* v___y_1899_){
_start:
{
lean_object* v_res_1900_; 
{
struct lean_results_1 _res = l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0(v_o_1896_, v___y_1897_, v___y_1898_);
v_res_1900_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1900_, 0, _res.v0);
}
lean_dec(v___y_1898_);
lean_dec_ref(v___y_1897_);
return v_res_1900_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__2(lean_object* v_opts_1901_, lean_object* v_opt_1902_){
_start:
{
lean_object* v_name_1903_; lean_object* v_defValue_1904_; lean_object* v_map_1905_; lean_object* v___x_1906_; 
v_name_1903_ = lean_ctor_get(v_opt_1902_, 0);
v_defValue_1904_ = lean_ctor_get(v_opt_1902_, 1);
v_map_1905_ = lean_ctor_get(v_opts_1901_, 0);
v___x_1906_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1905_, v_name_1903_);
if (!lean_is_scalar(v___x_1906_))
{
lean_object* v_val_1907_; 
v_val_1907_ = lean_ctor_get(v___x_1906_, 0);
lean_inc(v_val_1907_);
lean_dec_ref_known(v___x_1906_, 1);
if (lean_obj_tag(v_val_1907_) == 3)
{
lean_object* v_v_1908_; 
v_v_1908_ = lean_ctor_get(v_val_1907_, 0);
lean_inc(v_v_1908_);
lean_dec_ref_known(v_val_1907_, 1);
return v_v_1908_;
}
else
{
lean_dec(v_val_1907_);
lean_inc(v_defValue_1904_);
return v_defValue_1904_;
}
}
else
{
lean_inc(v_defValue_1904_);
return v_defValue_1904_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__2___boxed(lean_object* v_opts_1909_, lean_object* v_opt_1910_){
_start:
{
lean_object* v_res_1911_; 
v_res_1911_ = l_Lean_Option_get___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__2(v_opts_1909_, v_opt_1910_);
lean_dec_ref(v_opt_1910_);
lean_dec_ref(v_opts_1909_);
return v_res_1911_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___lam__0(lean_object* v_c_1912_, lean_object* v___y_1913_, lean_object* v___y_1914_){
_start:
{
lean_object* v_options_1916_; lean_object* v___y_1917_; uint8_t v___y_1918_; lean_object* v___x_1919_; uint8_t v___x_1920_; uint8_t v_tag_1921_; lean_object* v___x_1922_; 
v_options_1916_ = lean_ctor_get(v_c_1912_, 6);
lean_inc_ref(v_options_1916_);
lean_dec_ref(v_c_1912_);
{
struct lean_results_1 _res = l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___redArg(v_options_1916_, v___y_1914_);
v___y_1917_ = _res.v0;
v___y_1918_ = _res.v1;
}
v___x_1919_ = l_Lean_linter_doc_deferred;
v___x_1920_ = l_Lean_Linter_getLinterValue(v___x_1919_, v___y_1917_);
lean_dec(v___y_1917_);
v_tag_1921_ = 0;
v___x_1922_ = lean_box(v___x_1920_);
struct lean_results_1 _res = {v___x_1922_, v_tag_1921_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___lam__0___boxed(lean_object* v_c_1923_, lean_object* v___y_1924_, lean_object* v___y_1925_, lean_object* v___y_1926_){
_start:
{
lean_object* v_res_1927_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___lam__0(v_c_1923_, v___y_1924_, v___y_1925_);
v_res_1927_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1927_, 0, _res.v0);
}
lean_dec(v___y_1925_);
lean_dec_ref(v___y_1924_);
return v_res_1927_;
}
}
LEAN_EXPORT uint8_t l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___lam__1(lean_object* v_pkgRoot_1928_, lean_object* v_docCheckedModules_1929_, uint8_t v___y_1930_, lean_object* v_m_1931_){
_start:
{
uint8_t v___x_1932_; 
v___x_1932_ = l_Lean_Name_isPrefixOf(v_pkgRoot_1928_, v_m_1931_);
if (v___x_1932_ == 0)
{
return v___x_1932_;
}
else
{
uint8_t v___x_1933_; 
v___x_1933_ = l_Lean_NameSet_contains(v_docCheckedModules_1929_, v_m_1931_);
if (v___x_1933_ == 0)
{
return v___y_1930_;
}
else
{
uint8_t v___x_1934_; 
v___x_1934_ = 0;
return v___x_1934_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___lam__1___boxed(lean_object* v_pkgRoot_1935_, lean_object* v_docCheckedModules_1936_, lean_object* v___y_1937_, lean_object* v_m_1938_){
_start:
{
uint8_t v___y_6774__boxed_1939_; uint8_t v_res_1940_; lean_object* v_r_1941_; 
v___y_6774__boxed_1939_ = lean_unbox(v___y_1937_);
v_res_1940_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___lam__1(v_pkgRoot_1935_, v_docCheckedModules_1936_, v___y_6774__boxed_1939_, v_m_1938_);
lean_dec(v_m_1938_);
lean_dec(v_docCheckedModules_1936_);
lean_dec(v_pkgRoot_1935_);
v_r_1941_ = lean_box(v_res_1940_);
return v_r_1941_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4(uint8_t v___x_1949_, lean_object* v_sp_1950_, lean_object* v_as_1951_, size_t v_sz_1952_, size_t v_i_1953_, lean_object* v_b_1954_, lean_object* v___y_1955_, lean_object* v___y_1956_){
_start:
{
lean_object* v_a_1959_; uint8_t v_unlocated_1964_; 
v_unlocated_1964_ = lean_usize_dec_lt(v_i_1953_, v_sz_1952_);
if (v_unlocated_1964_ == 0)
{
uint8_t v_tag_1965_; 
lean_dec(v_sp_1950_);
v_tag_1965_ = 0;
struct lean_results_1 _res = {v_b_1954_, v_tag_1965_};
return _res;
}
else
{
lean_object* v_a_1966_; lean_object* v_snd_1967_; lean_object* v_fst_1968_; lean_object* v___x_1970_; uint8_t v_isShared_1971_; uint8_t v_isSharedCheck_2064_; 
v_a_1966_ = lean_array_uget_borrowed(v_as_1951_, v_i_1953_);
v_snd_1967_ = lean_ctor_get(v_a_1966_, 1);
lean_inc(v_snd_1967_);
v_fst_1968_ = lean_ctor_get(v_snd_1967_, 0);
v_isSharedCheck_2064_ = !lean_is_exclusive(v_snd_1967_);
if (v_isSharedCheck_2064_ == 0)
{
lean_object* v_unused_2065_; 
v_unused_2065_ = lean_ctor_get(v_snd_1967_, 1);
lean_dec(v_unused_2065_);
v___x_1970_ = v_snd_1967_;
v_isShared_1971_ = v_isSharedCheck_2064_;
goto v_resetjp_1969_;
}
else
{
lean_inc(v_fst_1968_);
lean_dec(v_snd_1967_);
v___x_1970_ = lean_box(0);
v_isShared_1971_ = v_isSharedCheck_2064_;
goto v_resetjp_1969_;
}
v_resetjp_1969_:
{
lean_object* v_fst_1972_; lean_object* v_fst_1973_; lean_object* v_snd_1974_; lean_object* v___x_1976_; uint8_t v_isShared_1977_; uint8_t v_isSharedCheck_2063_; 
v_fst_1972_ = lean_ctor_get(v_a_1966_, 0);
v_fst_1973_ = lean_ctor_get(v_b_1954_, 0);
v_snd_1974_ = lean_ctor_get(v_b_1954_, 1);
v_isSharedCheck_2063_ = !lean_is_exclusive(v_b_1954_);
if (v_isSharedCheck_2063_ == 0)
{
v___x_1976_ = v_b_1954_;
v_isShared_1977_ = v_isSharedCheck_2063_;
goto v_resetjp_1975_;
}
else
{
lean_inc(v_snd_1974_);
lean_inc(v_fst_1973_);
lean_dec(v_b_1954_);
v___x_1976_ = lean_box(0);
v_isShared_1977_ = v_isSharedCheck_2063_;
goto v_resetjp_1975_;
}
v_resetjp_1975_:
{
lean_object* v_site_1978_; lean_object* v___y_1979_; uint8_t v___y_1980_; 
v_site_1978_ = lean_ctor_get(v_fst_1968_, 0);
lean_inc_ref_n(v_site_1978_, 2);
lean_dec(v_fst_1968_);
{
struct lean_results_1 _res = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f(v_fst_1972_, v_site_1978_, v___y_1955_, v___y_1956_);
v___y_1979_ = _res.v0;
v___y_1980_ = _res.v1;
}
if (v___y_1980_ == 0)
{
if (!lean_is_scalar(v___y_1979_))
{
lean_object* v_val_2010_; lean_object* v___x_2012_; uint8_t v_isShared_2013_; uint8_t v_isSharedCheck_2061_; 
lean_dec_ref(v_site_1978_);
v_val_2010_ = lean_ctor_get(v___y_1979_, 0);
v_isSharedCheck_2061_ = !lean_is_exclusive(v___y_1979_);
if (v_isSharedCheck_2061_ == 0)
{
v___x_2012_ = v___y_1979_;
v_isShared_2013_ = v_isSharedCheck_2061_;
goto v_resetjp_2011_;
}
else
{
lean_inc(v_val_2010_);
lean_dec(v___y_1979_);
v___x_2012_ = lean_box(0);
v_isShared_2013_ = v_isSharedCheck_2061_;
goto v_resetjp_2011_;
}
v_resetjp_2011_:
{
lean_object* v_ref_2014_; lean_object* v___x_2015_; lean_object* v___y_2016_; uint8_t v___y_2017_; 
v_ref_2014_ = lean_ctor_get(v___y_1955_, 2);
v___x_2015_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__4));
lean_inc(v_fst_1972_);
lean_inc(v_sp_1950_);
{
struct lean_results_1 _res = l_Lean_SearchPath_findWithExt(v_sp_1950_, v___x_2015_, v_fst_1972_);
v___y_2016_ = _res.v0;
v___y_2017_ = _res.v1;
}
if (v___y_2017_ == 0)
{
if (!lean_is_scalar(v___y_2016_))
{
lean_object* v_val_2044_; lean_object* v___x_2045_; lean_object* v_name_2046_; lean_object* v___x_2047_; lean_object* v___x_2048_; lean_object* v___x_2050_; 
lean_del_object(v___x_2012_);
lean_del_object(v___x_1970_);
v_val_2044_ = lean_ctor_get(v___y_2016_, 0);
lean_inc(v_val_2044_);
lean_dec_ref_known(v___y_2016_, 1);
v___x_2045_ = l_Lean_linter_doc_deferred;
v_name_2046_ = lean_ctor_get(v___x_2045_, 0);
lean_inc(v_name_2046_);
v___x_2047_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2047_, 0, v_val_2044_);
lean_ctor_set(v___x_2047_, 1, v_val_2010_);
lean_ctor_set(v___x_2047_, 2, v_name_2046_);
v___x_2048_ = lean_array_push(v_fst_1973_, v___x_2047_);
if (v_isShared_1977_ == 0)
{
lean_ctor_set(v___x_1976_, 0, v___x_2048_);
v___x_2050_ = v___x_1976_;
goto v_reusejp_2049_;
}
else
{
lean_object* v_reuseFailAlloc_2051_; 
v_reuseFailAlloc_2051_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2051_, 0, v___x_2048_);
lean_ctor_set(v_reuseFailAlloc_2051_, 1, v_snd_1974_);
v___x_2050_ = v_reuseFailAlloc_2051_;
goto v_reusejp_2049_;
}
v_reusejp_2049_:
{
v_a_1959_ = v___x_2050_;
goto v___jp_1958_;
}
}
else
{
lean_object* v___x_2018_; lean_object* v_name_2019_; lean_object* v___x_2020_; lean_object* v___x_2021_; lean_object* v___x_2022_; lean_object* v___x_2023_; lean_object* v___x_2024_; lean_object* v___x_2025_; lean_object* v___x_2026_; lean_object* v___x_2027_; lean_object* v___x_2028_; lean_object* v___y_2029_; uint8_t v___y_2030_; 
lean_dec(v_val_2010_);
lean_dec(v_snd_1974_);
v___x_2018_ = l_Lean_linter_doc_deferred;
v_name_2019_ = lean_ctor_get(v___x_2018_, 0);
v___x_2020_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__5));
lean_inc(v_fst_1972_);
v___x_2021_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_fst_1972_, v___x_1949_);
v___x_2022_ = lean_string_append(v___x_2020_, v___x_2021_);
lean_dec_ref(v___x_2021_);
v___x_2023_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__6));
v___x_2024_ = lean_string_append(v___x_2022_, v___x_2023_);
lean_inc(v_name_2019_);
v___x_2025_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_2019_, v___x_1949_);
v___x_2026_ = lean_string_append(v___x_2024_, v___x_2025_);
lean_dec_ref(v___x_2025_);
v___x_2027_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__3));
v___x_2028_ = lean_string_append(v___x_2026_, v___x_2027_);
{
struct lean_results_1 _res = l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17(v___x_2028_);
v___y_2029_ = _res.v0;
v___y_2030_ = _res.v1;
}
if (v___y_2030_ == 0)
{
lean_object* v___x_2031_; lean_object* v___x_2033_; 
lean_dec(v___y_2029_);
lean_del_object(v___x_2012_);
lean_del_object(v___x_1970_);
v___x_2031_ = lean_box(v_unlocated_1964_);
if (v_isShared_1977_ == 0)
{
lean_ctor_set(v___x_1976_, 1, v___x_2031_);
v___x_2033_ = v___x_1976_;
goto v_reusejp_2032_;
}
else
{
lean_object* v_reuseFailAlloc_2034_; 
v_reuseFailAlloc_2034_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2034_, 0, v_fst_1973_);
lean_ctor_set(v_reuseFailAlloc_2034_, 1, v___x_2031_);
v___x_2033_ = v_reuseFailAlloc_2034_;
goto v_reusejp_2032_;
}
v_reusejp_2032_:
{
v_a_1959_ = v___x_2033_;
goto v___jp_1958_;
}
}
else
{
lean_object* v___x_2035_; lean_object* v___x_2037_; 
lean_del_object(v___x_1976_);
lean_dec(v_fst_1973_);
lean_dec(v_sp_1950_);
v___x_2035_ = lean_io_error_to_string(v___y_2029_);
if (v_isShared_2013_ == 0)
{
lean_ctor_set_tag(v___x_2012_, 3);
lean_ctor_set(v___x_2012_, 0, v___x_2035_);
v___x_2037_ = v___x_2012_;
goto v_reusejp_2036_;
}
else
{
lean_object* v_reuseFailAlloc_2043_; 
v_reuseFailAlloc_2043_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2043_, 0, v___x_2035_);
v___x_2037_ = v_reuseFailAlloc_2043_;
goto v_reusejp_2036_;
}
v_reusejp_2036_:
{
lean_object* v___x_2038_; lean_object* v___x_2040_; 
v___x_2038_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2038_, 0, v___x_2037_);
lean_inc(v_ref_2014_);
if (v_isShared_1971_ == 0)
{
lean_ctor_set(v___x_1970_, 1, v___x_2038_);
lean_ctor_set(v___x_1970_, 0, v_ref_2014_);
v___x_2040_ = v___x_1970_;
goto v_reusejp_2039_;
}
else
{
lean_object* v_reuseFailAlloc_2042_; 
v_reuseFailAlloc_2042_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2042_, 0, v_ref_2014_);
lean_ctor_set(v_reuseFailAlloc_2042_, 1, v___x_2038_);
v___x_2040_ = v_reuseFailAlloc_2042_;
goto v_reusejp_2039_;
}
v_reusejp_2039_:
{
uint8_t v_tag_2041_; 
v_tag_2041_ = 1;
struct lean_results_1 _res = {v___x_2040_, v_tag_2041_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_2052_; lean_object* v___x_2054_; 
lean_dec(v_val_2010_);
lean_del_object(v___x_1976_);
lean_dec(v_snd_1974_);
lean_dec(v_fst_1973_);
lean_dec(v_sp_1950_);
v___x_2052_ = lean_io_error_to_string(v___y_2016_);
if (v_isShared_2013_ == 0)
{
lean_ctor_set_tag(v___x_2012_, 3);
lean_ctor_set(v___x_2012_, 0, v___x_2052_);
v___x_2054_ = v___x_2012_;
goto v_reusejp_2053_;
}
else
{
lean_object* v_reuseFailAlloc_2060_; 
v_reuseFailAlloc_2060_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2060_, 0, v___x_2052_);
v___x_2054_ = v_reuseFailAlloc_2060_;
goto v_reusejp_2053_;
}
v_reusejp_2053_:
{
lean_object* v___x_2055_; lean_object* v___x_2057_; 
v___x_2055_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2055_, 0, v___x_2054_);
lean_inc(v_ref_2014_);
if (v_isShared_1971_ == 0)
{
lean_ctor_set(v___x_1970_, 1, v___x_2055_);
lean_ctor_set(v___x_1970_, 0, v_ref_2014_);
v___x_2057_ = v___x_1970_;
goto v_reusejp_2056_;
}
else
{
lean_object* v_reuseFailAlloc_2059_; 
v_reuseFailAlloc_2059_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2059_, 0, v_ref_2014_);
lean_ctor_set(v_reuseFailAlloc_2059_, 1, v___x_2055_);
v___x_2057_ = v_reuseFailAlloc_2059_;
goto v_reusejp_2056_;
}
v_reusejp_2056_:
{
uint8_t v_tag_2058_; 
v_tag_2058_ = 1;
struct lean_results_1 _res = {v___x_2057_, v_tag_2058_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_1981_; lean_object* v_name_1982_; lean_object* v_ref_1983_; lean_object* v___x_1984_; lean_object* v___x_1985_; lean_object* v___x_1986_; lean_object* v___x_1987_; lean_object* v___x_1988_; lean_object* v___x_1989_; lean_object* v___x_1990_; lean_object* v___x_1991_; lean_object* v___x_1992_; lean_object* v___x_1993_; lean_object* v___x_1994_; lean_object* v___x_1995_; lean_object* v___x_1996_; lean_object* v___y_1997_; uint8_t v___y_1998_; 
lean_dec(v_snd_1974_);
v___x_1981_ = l_Lean_linter_doc_deferred;
v_name_1982_ = lean_ctor_get(v___x_1981_, 0);
v_ref_1983_ = lean_ctor_get(v___y_1955_, 2);
lean_inc(v_fst_1972_);
v___x_1984_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_fst_1972_, v___x_1949_);
v___x_1985_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__0));
v___x_1986_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_describeSite(v_site_1978_);
v___x_1987_ = lean_string_append(v___x_1985_, v___x_1986_);
lean_dec_ref(v___x_1986_);
v___x_1988_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__1));
v___x_1989_ = lean_string_append(v___x_1987_, v___x_1988_);
v___x_1990_ = lean_string_append(v___x_1989_, v___x_1984_);
lean_dec_ref(v___x_1984_);
v___x_1991_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__2));
v___x_1992_ = lean_string_append(v___x_1990_, v___x_1991_);
lean_inc(v_name_1982_);
v___x_1993_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1982_, v___x_1949_);
v___x_1994_ = lean_string_append(v___x_1992_, v___x_1993_);
lean_dec_ref(v___x_1993_);
v___x_1995_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__3));
v___x_1996_ = lean_string_append(v___x_1994_, v___x_1995_);
{
struct lean_results_1 _res = l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17(v___x_1996_);
v___y_1997_ = _res.v0;
v___y_1998_ = _res.v1;
}
if (v___y_1998_ == 0)
{
lean_object* v___x_1999_; lean_object* v___x_2001_; 
lean_dec(v___y_1997_);
lean_del_object(v___x_1970_);
v___x_1999_ = lean_box(v_unlocated_1964_);
if (v_isShared_1977_ == 0)
{
lean_ctor_set(v___x_1976_, 1, v___x_1999_);
v___x_2001_ = v___x_1976_;
goto v_reusejp_2000_;
}
else
{
lean_object* v_reuseFailAlloc_2002_; 
v_reuseFailAlloc_2002_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2002_, 0, v_fst_1973_);
lean_ctor_set(v_reuseFailAlloc_2002_, 1, v___x_1999_);
v___x_2001_ = v_reuseFailAlloc_2002_;
goto v_reusejp_2000_;
}
v_reusejp_2000_:
{
v_a_1959_ = v___x_2001_;
goto v___jp_1958_;
}
}
else
{
lean_object* v___x_2003_; lean_object* v___x_2004_; lean_object* v___x_2005_; lean_object* v___x_2007_; 
lean_del_object(v___x_1976_);
lean_dec(v_fst_1973_);
lean_dec(v_sp_1950_);
v___x_2003_ = lean_io_error_to_string(v___y_1997_);
v___x_2004_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2004_, 0, v___x_2003_);
v___x_2005_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2005_, 0, v___x_2004_);
lean_inc(v_ref_1983_);
if (v_isShared_1971_ == 0)
{
lean_ctor_set(v___x_1970_, 1, v___x_2005_);
lean_ctor_set(v___x_1970_, 0, v_ref_1983_);
v___x_2007_ = v___x_1970_;
goto v_reusejp_2006_;
}
else
{
lean_object* v_reuseFailAlloc_2009_; 
v_reuseFailAlloc_2009_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2009_, 0, v_ref_1983_);
lean_ctor_set(v_reuseFailAlloc_2009_, 1, v___x_2005_);
v___x_2007_ = v_reuseFailAlloc_2009_;
goto v_reusejp_2006_;
}
v_reusejp_2006_:
{
uint8_t v_tag_2008_; 
v_tag_2008_ = 1;
struct lean_results_1 _res = {v___x_2007_, v_tag_2008_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2062_; 
lean_dec_ref(v_site_1978_);
lean_del_object(v___x_1976_);
lean_dec(v_snd_1974_);
lean_dec(v_fst_1973_);
lean_del_object(v___x_1970_);
lean_dec(v_sp_1950_);
v_tag_2062_ = 1;
struct lean_results_1 _res = {v___y_1979_, v_tag_2062_};
return _res;
}
}
}
}
v___jp_1958_:
{
size_t v___x_1960_; size_t v___x_1961_; 
v___x_1960_ = ((size_t)1ULL);
v___x_1961_ = lean_usize_add(v_i_1953_, v___x_1960_);
v_i_1953_ = v___x_1961_;
v_b_1954_ = v_a_1959_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___boxed(lean_object* v___x_2066_, lean_object* v_sp_2067_, lean_object* v_as_2068_, lean_object* v_sz_2069_, lean_object* v_i_2070_, lean_object* v_b_2071_, lean_object* v___y_2072_, lean_object* v___y_2073_, lean_object* v___y_2074_){
_start:
{
uint8_t v___x_6813__boxed_2075_; size_t v_sz_boxed_2076_; size_t v_i_boxed_2077_; lean_object* v_res_2078_; 
v___x_6813__boxed_2075_ = lean_unbox(v___x_2066_);
v_sz_boxed_2076_ = lean_unbox_usize(v_sz_2069_);
lean_dec(v_sz_2069_);
v_i_boxed_2077_ = lean_unbox_usize(v_i_2070_);
lean_dec(v_i_2070_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4(v___x_6813__boxed_2075_, v_sp_2067_, v_as_2068_, v_sz_boxed_2076_, v_i_boxed_2077_, v_b_2071_, v___y_2072_, v___y_2073_);
v_res_2078_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2078_, 0, _res.v0);
}
lean_dec(v___y_2073_);
lean_dec_ref(v___y_2072_);
lean_dec_ref(v_as_2068_);
return v_res_2078_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg(lean_object* v_sp_2085_, uint8_t v___y_2086_, lean_object* v_as_2087_, size_t v_sz_2088_, size_t v_i_2089_, lean_object* v_b_2090_, lean_object* v___y_2091_){
_start:
{
lean_object* v_a_2094_; uint8_t v___x_2099_; 
v___x_2099_ = lean_usize_dec_lt(v_i_2089_, v_sz_2088_);
if (v___x_2099_ == 0)
{
uint8_t v_tag_2100_; 
lean_dec(v_sp_2085_);
v_tag_2100_ = 0;
struct lean_results_1 _res = {v_b_2090_, v_tag_2100_};
return _res;
}
else
{
lean_object* v_a_2101_; lean_object* v_snd_2102_; lean_object* v_fst_2103_; lean_object* v_fst_2104_; lean_object* v_snd_2105_; lean_object* v___x_2107_; uint8_t v_isShared_2108_; uint8_t v_isSharedCheck_2179_; 
v_a_2101_ = lean_array_uget_borrowed(v_as_2087_, v_i_2089_);
v_snd_2102_ = lean_ctor_get(v_a_2101_, 1);
lean_inc(v_snd_2102_);
v_fst_2103_ = lean_ctor_get(v_snd_2102_, 0);
lean_inc(v_fst_2103_);
v_fst_2104_ = lean_ctor_get(v_a_2101_, 0);
v_snd_2105_ = lean_ctor_get(v_snd_2102_, 1);
v_isSharedCheck_2179_ = !lean_is_exclusive(v_snd_2102_);
if (v_isSharedCheck_2179_ == 0)
{
lean_object* v_unused_2180_; 
v_unused_2180_ = lean_ctor_get(v_snd_2102_, 0);
lean_dec(v_unused_2180_);
v___x_2107_ = v_snd_2102_;
v_isShared_2108_ = v_isSharedCheck_2179_;
goto v_resetjp_2106_;
}
else
{
lean_inc(v_snd_2105_);
lean_dec(v_snd_2102_);
v___x_2107_ = lean_box(0);
v_isShared_2108_ = v_isSharedCheck_2179_;
goto v_resetjp_2106_;
}
v_resetjp_2106_:
{
lean_object* v_site_2109_; lean_object* v_sourceString_2110_; lean_object* v___x_2111_; lean_object* v___y_2113_; lean_object* v___x_2171_; lean_object* v___x_2172_; uint8_t v___x_2173_; 
v_site_2109_ = lean_ctor_get(v_fst_2103_, 0);
lean_inc_ref(v_site_2109_);
v_sourceString_2110_ = lean_ctor_get(v_fst_2103_, 2);
lean_inc_ref(v_sourceString_2110_);
lean_dec(v_fst_2103_);
v___x_2111_ = lean_box(0);
v___x_2171_ = lean_string_utf8_byte_size(v_sourceString_2110_);
v___x_2172_ = lean_unsigned_to_nat(0u);
v___x_2173_ = lean_nat_dec_eq(v___x_2171_, v___x_2172_);
if (v___x_2173_ == 0)
{
lean_object* v___x_2174_; lean_object* v___x_2175_; lean_object* v___x_2176_; lean_object* v___x_2177_; 
v___x_2174_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg___closed__4));
v___x_2175_ = lean_string_append(v___x_2174_, v_sourceString_2110_);
lean_dec_ref(v_sourceString_2110_);
v___x_2176_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg___closed__5));
v___x_2177_ = lean_string_append(v___x_2175_, v___x_2176_);
v___y_2113_ = v___x_2177_;
goto v___jp_2112_;
}
else
{
lean_object* v___x_2178_; 
lean_dec_ref(v_sourceString_2110_);
v___x_2178_ = ((lean_object*)(l_Lake_BuiltinLint_instInhabitedExceptionRecord_default___closed__0));
v___y_2113_ = v___x_2178_;
goto v___jp_2112_;
}
v___jp_2112_:
{
lean_object* v_ref_2114_; lean_object* v___x_2115_; lean_object* v___y_2116_; uint8_t v___y_2117_; 
v_ref_2114_ = lean_ctor_get(v___y_2091_, 2);
v___x_2115_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__4));
lean_inc(v_fst_2104_);
lean_inc(v_sp_2085_);
{
struct lean_results_1 _res = l_Lean_SearchPath_findWithExt(v_sp_2085_, v___x_2115_, v_fst_2104_);
v___y_2116_ = _res.v0;
v___y_2117_ = _res.v1;
}
if (v___y_2117_ == 0)
{
if (!lean_is_scalar(v___y_2116_))
{
lean_object* v_val_2139_; lean_object* v___x_2141_; uint8_t v_isShared_2142_; uint8_t v_isSharedCheck_2163_; 
v_val_2139_ = lean_ctor_get(v___y_2116_, 0);
v_isSharedCheck_2163_ = !lean_is_exclusive(v___y_2116_);
if (v_isSharedCheck_2163_ == 0)
{
v___x_2141_ = v___y_2116_;
v_isShared_2142_ = v_isSharedCheck_2163_;
goto v_resetjp_2140_;
}
else
{
lean_inc(v_val_2139_);
lean_dec(v___y_2116_);
v___x_2141_ = lean_box(0);
v_isShared_2142_ = v_isSharedCheck_2163_;
goto v_resetjp_2140_;
}
v_resetjp_2140_:
{
lean_object* v___x_2143_; lean_object* v___x_2144_; lean_object* v___x_2145_; lean_object* v___x_2146_; lean_object* v___x_2147_; lean_object* v___x_2148_; lean_object* v___x_2149_; lean_object* v___x_2150_; lean_object* v___x_2151_; lean_object* v___y_2152_; uint8_t v___y_2153_; 
v___x_2143_ = l_Lean_MessageData_toString(v_snd_2105_);
v___x_2144_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg___closed__3));
v___x_2145_ = lean_string_append(v_val_2139_, v___x_2144_);
v___x_2146_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_describeSite(v_site_2109_);
v___x_2147_ = lean_string_append(v___x_2145_, v___x_2146_);
lean_dec_ref(v___x_2146_);
v___x_2148_ = lean_string_append(v___x_2147_, v___y_2113_);
lean_dec_ref(v___y_2113_);
v___x_2149_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg___closed__2));
v___x_2150_ = lean_string_append(v___x_2148_, v___x_2149_);
v___x_2151_ = lean_string_append(v___x_2150_, v___x_2143_);
lean_dec_ref(v___x_2143_);
{
struct lean_results_1 _res = l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17(v___x_2151_);
v___y_2152_ = _res.v0;
v___y_2153_ = _res.v1;
}
if (v___y_2153_ == 0)
{
lean_dec(v___y_2152_);
lean_del_object(v___x_2141_);
lean_del_object(v___x_2107_);
v_a_2094_ = v___x_2111_;
goto v___jp_2093_;
}
else
{
lean_object* v___x_2154_; lean_object* v___x_2156_; 
lean_dec(v_sp_2085_);
v___x_2154_ = lean_io_error_to_string(v___y_2152_);
if (v_isShared_2142_ == 0)
{
lean_ctor_set_tag(v___x_2141_, 3);
lean_ctor_set(v___x_2141_, 0, v___x_2154_);
v___x_2156_ = v___x_2141_;
goto v_reusejp_2155_;
}
else
{
lean_object* v_reuseFailAlloc_2162_; 
v_reuseFailAlloc_2162_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2162_, 0, v___x_2154_);
v___x_2156_ = v_reuseFailAlloc_2162_;
goto v_reusejp_2155_;
}
v_reusejp_2155_:
{
lean_object* v___x_2157_; lean_object* v___x_2159_; 
v___x_2157_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2157_, 0, v___x_2156_);
lean_inc(v_ref_2114_);
if (v_isShared_2108_ == 0)
{
lean_ctor_set(v___x_2107_, 1, v___x_2157_);
lean_ctor_set(v___x_2107_, 0, v_ref_2114_);
v___x_2159_ = v___x_2107_;
goto v_reusejp_2158_;
}
else
{
lean_object* v_reuseFailAlloc_2161_; 
v_reuseFailAlloc_2161_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2161_, 0, v_ref_2114_);
lean_ctor_set(v_reuseFailAlloc_2161_, 1, v___x_2157_);
v___x_2159_ = v_reuseFailAlloc_2161_;
goto v_reusejp_2158_;
}
v_reusejp_2158_:
{
uint8_t v_tag_2160_; 
v_tag_2160_ = 1;
struct lean_results_1 _res = {v___x_2159_, v_tag_2160_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_2118_; lean_object* v___x_2119_; lean_object* v___x_2120_; lean_object* v___x_2121_; lean_object* v___x_2122_; lean_object* v___x_2123_; lean_object* v___x_2124_; lean_object* v___x_2125_; lean_object* v___x_2126_; lean_object* v___x_2127_; lean_object* v___x_2128_; lean_object* v___x_2129_; lean_object* v___y_2130_; uint8_t v___y_2131_; 
v___x_2118_ = l_Lean_MessageData_toString(v_snd_2105_);
v___x_2119_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg___closed__0));
lean_inc(v_fst_2104_);
v___x_2120_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_fst_2104_, v___y_2086_);
v___x_2121_ = lean_string_append(v___x_2119_, v___x_2120_);
lean_dec_ref(v___x_2120_);
v___x_2122_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg___closed__1));
v___x_2123_ = lean_string_append(v___x_2121_, v___x_2122_);
v___x_2124_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_describeSite(v_site_2109_);
v___x_2125_ = lean_string_append(v___x_2123_, v___x_2124_);
lean_dec_ref(v___x_2124_);
v___x_2126_ = lean_string_append(v___x_2125_, v___y_2113_);
lean_dec_ref(v___y_2113_);
v___x_2127_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg___closed__2));
v___x_2128_ = lean_string_append(v___x_2126_, v___x_2127_);
v___x_2129_ = lean_string_append(v___x_2128_, v___x_2118_);
lean_dec_ref(v___x_2118_);
{
struct lean_results_1 _res = l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17(v___x_2129_);
v___y_2130_ = _res.v0;
v___y_2131_ = _res.v1;
}
if (v___y_2131_ == 0)
{
lean_dec(v___y_2130_);
lean_del_object(v___x_2107_);
v_a_2094_ = v___x_2111_;
goto v___jp_2093_;
}
else
{
lean_object* v___x_2132_; lean_object* v___x_2133_; lean_object* v___x_2134_; lean_object* v___x_2136_; 
lean_dec(v_sp_2085_);
v___x_2132_ = lean_io_error_to_string(v___y_2130_);
v___x_2133_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2133_, 0, v___x_2132_);
v___x_2134_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2134_, 0, v___x_2133_);
lean_inc(v_ref_2114_);
if (v_isShared_2108_ == 0)
{
lean_ctor_set(v___x_2107_, 1, v___x_2134_);
lean_ctor_set(v___x_2107_, 0, v_ref_2114_);
v___x_2136_ = v___x_2107_;
goto v_reusejp_2135_;
}
else
{
lean_object* v_reuseFailAlloc_2138_; 
v_reuseFailAlloc_2138_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2138_, 0, v_ref_2114_);
lean_ctor_set(v_reuseFailAlloc_2138_, 1, v___x_2134_);
v___x_2136_ = v_reuseFailAlloc_2138_;
goto v_reusejp_2135_;
}
v_reusejp_2135_:
{
uint8_t v_tag_2137_; 
v_tag_2137_ = 1;
struct lean_results_1 _res = {v___x_2136_, v_tag_2137_};
return _res;
}
}
}
}
else
{
lean_object* v___x_2164_; lean_object* v___x_2165_; lean_object* v___x_2166_; lean_object* v___x_2168_; 
lean_dec_ref(v___y_2113_);
lean_dec_ref(v_site_2109_);
lean_dec(v_snd_2105_);
lean_dec(v_sp_2085_);
v___x_2164_ = lean_io_error_to_string(v___y_2116_);
v___x_2165_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2165_, 0, v___x_2164_);
v___x_2166_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2166_, 0, v___x_2165_);
lean_inc(v_ref_2114_);
if (v_isShared_2108_ == 0)
{
lean_ctor_set(v___x_2107_, 1, v___x_2166_);
lean_ctor_set(v___x_2107_, 0, v_ref_2114_);
v___x_2168_ = v___x_2107_;
goto v_reusejp_2167_;
}
else
{
lean_object* v_reuseFailAlloc_2170_; 
v_reuseFailAlloc_2170_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2170_, 0, v_ref_2114_);
lean_ctor_set(v_reuseFailAlloc_2170_, 1, v___x_2166_);
v___x_2168_ = v_reuseFailAlloc_2170_;
goto v_reusejp_2167_;
}
v_reusejp_2167_:
{
uint8_t v_tag_2169_; 
v_tag_2169_ = 1;
struct lean_results_1 _res = {v___x_2168_, v_tag_2169_};
return _res;
}
}
}
}
}
v___jp_2093_:
{
size_t v___x_2095_; size_t v___x_2096_; 
v___x_2095_ = ((size_t)1ULL);
v___x_2096_ = lean_usize_add(v_i_2089_, v___x_2095_);
v_i_2089_ = v___x_2096_;
v_b_2090_ = v_a_2094_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg___boxed(lean_object* v_sp_2181_, lean_object* v___y_2182_, lean_object* v_as_2183_, lean_object* v_sz_2184_, lean_object* v_i_2185_, lean_object* v_b_2186_, lean_object* v___y_2187_, lean_object* v___y_2188_){
_start:
{
uint8_t v___y_7055__boxed_2189_; size_t v_sz_boxed_2190_; size_t v_i_boxed_2191_; lean_object* v_res_2192_; 
v___y_7055__boxed_2189_ = lean_unbox(v___y_2182_);
v_sz_boxed_2190_ = lean_unbox_usize(v_sz_2184_);
lean_dec(v_sz_2184_);
v_i_boxed_2191_ = lean_unbox_usize(v_i_2185_);
lean_dec(v_i_2185_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg(v_sp_2181_, v___y_7055__boxed_2189_, v_as_2183_, v_sz_boxed_2190_, v_i_boxed_2191_, v_b_2186_, v___y_2187_);
v_res_2192_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2192_, 0, _res.v0);
}
lean_dec_ref(v___y_2187_);
lean_dec_ref(v_as_2183_);
return v_res_2192_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__1(lean_object* v_pkgRoot_2193_, lean_object* v_as_2194_, size_t v_sz_2195_, size_t v_i_2196_, lean_object* v_b_2197_){
_start:
{
lean_object* v_a_2200_; uint8_t v___x_2205_; 
v___x_2205_ = lean_usize_dec_lt(v_i_2196_, v_sz_2195_);
if (v___x_2205_ == 0)
{
uint8_t v_tag_2206_; 
v_tag_2206_ = 0;
struct lean_results_1 _res = {v_b_2197_, v_tag_2206_};
return _res;
}
else
{
lean_object* v_a_2207_; uint8_t v___x_2208_; 
v_a_2207_ = lean_array_uget_borrowed(v_as_2194_, v_i_2196_);
v___x_2208_ = l_Lean_Name_isPrefixOf(v_pkgRoot_2193_, v_a_2207_);
if (v___x_2208_ == 0)
{
v_a_2200_ = v_b_2197_;
goto v___jp_2199_;
}
else
{
lean_object* v___x_2209_; 
lean_inc(v_a_2207_);
v___x_2209_ = l_Lean_NameSet_insert(v_b_2197_, v_a_2207_);
v_a_2200_ = v___x_2209_;
goto v___jp_2199_;
}
}
v___jp_2199_:
{
size_t v___x_2201_; size_t v___x_2202_; 
v___x_2201_ = ((size_t)1ULL);
v___x_2202_ = lean_usize_add(v_i_2196_, v___x_2201_);
v_i_2196_ = v___x_2202_;
v_b_2197_ = v_a_2200_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__1___boxed(lean_object* v_pkgRoot_2210_, lean_object* v_as_2211_, lean_object* v_sz_2212_, lean_object* v_i_2213_, lean_object* v_b_2214_, lean_object* v___y_2215_){
_start:
{
size_t v_sz_boxed_2216_; size_t v_i_boxed_2217_; lean_object* v_res_2218_; 
v_sz_boxed_2216_ = lean_unbox_usize(v_sz_2212_);
lean_dec(v_sz_2212_);
v_i_boxed_2217_ = lean_unbox_usize(v_i_2213_);
lean_dec(v_i_2213_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__1(v_pkgRoot_2210_, v_as_2211_, v_sz_boxed_2216_, v_i_boxed_2217_, v_b_2214_);
v_res_2218_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2218_, 0, _res.v0);
}
lean_dec_ref(v_as_2211_);
lean_dec(v_pkgRoot_2210_);
return v_res_2218_;
}
}
static lean_object* _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__5(void){
_start:
{
lean_object* v___x_2225_; lean_object* v___x_2226_; 
v___x_2225_ = l_Lean_Options_empty;
v___x_2226_ = l_Lean_Core_getMaxHeartbeats(v___x_2225_);
return v___x_2226_;
}
}
static uint16_t _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__6(void){
_start:
{
lean_object* v___x_2227_; uint16_t v___x_2228_; 
v___x_2227_ = l_Lean_Options_empty;
v___x_2228_ = l_Lean_OptionFlags_ofOptions(v___x_2227_);
return v___x_2228_;
}
}
static lean_object* _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__7(void){
_start:
{
lean_object* v___x_2229_; lean_object* v___x_2230_; lean_object* v___x_2231_; 
v___x_2229_ = lean_unsigned_to_nat(1u);
v___x_2230_ = l_Lean_firstFrontendMacroScope;
v___x_2231_ = lean_nat_add(v___x_2230_, v___x_2229_);
return v___x_2231_;
}
}
static lean_object* _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__12(void){
_start:
{
lean_object* v___x_2242_; lean_object* v___x_2243_; lean_object* v___x_2244_; 
v___x_2242_ = lean_unsigned_to_nat(32u);
v___x_2243_ = lean_mk_empty_array_with_capacity(v___x_2242_);
v___x_2244_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2244_, 0, v___x_2243_);
return v___x_2244_;
}
}
static lean_object* _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__13(void){
_start:
{
size_t v___x_2245_; lean_object* v___x_2246_; lean_object* v___x_2247_; lean_object* v___x_2248_; lean_object* v___x_2249_; lean_object* v___x_2250_; 
v___x_2245_ = ((size_t)5ULL);
v___x_2246_ = lean_unsigned_to_nat(0u);
v___x_2247_ = lean_unsigned_to_nat(32u);
v___x_2248_ = lean_mk_empty_array_with_capacity(v___x_2247_);
v___x_2249_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__12, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__12_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__12);
v___x_2250_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2250_, 0, v___x_2249_);
lean_ctor_set(v___x_2250_, 1, v___x_2248_);
lean_ctor_set(v___x_2250_, 2, v___x_2246_);
lean_ctor_set(v___x_2250_, 3, v___x_2246_);
lean_ctor_set_usize(v___x_2250_, 4, v___x_2245_);
return v___x_2250_;
}
}
static lean_object* _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__14(void){
_start:
{
lean_object* v___x_2251_; uint64_t v___x_2252_; lean_object* v___x_2253_; 
v___x_2251_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__13, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__13_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__13);
v___x_2252_ = 0ULL;
v___x_2253_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_2253_, 0, v___x_2251_);
lean_ctor_set_uint64(v___x_2253_, sizeof(void*)*1, v___x_2252_);
return v___x_2253_;
}
}
static lean_object* _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__15(void){
_start:
{
lean_object* v___x_2254_; 
v___x_2254_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_2254_;
}
}
static lean_object* _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__16(void){
_start:
{
lean_object* v___x_2255_; lean_object* v___x_2256_; 
v___x_2255_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__15, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__15_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__15);
v___x_2256_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2256_, 0, v___x_2255_);
return v___x_2256_;
}
}
static lean_object* _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__17(void){
_start:
{
lean_object* v___x_2257_; lean_object* v___x_2258_; 
v___x_2257_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__16, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__16_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__16);
v___x_2258_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2258_, 0, v___x_2257_);
lean_ctor_set(v___x_2258_, 1, v___x_2257_);
return v___x_2258_;
}
}
static lean_object* _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__18(void){
_start:
{
lean_object* v___x_2259_; lean_object* v___x_2260_; lean_object* v___x_2261_; lean_object* v___x_2262_; 
v___x_2259_ = lean_unsigned_to_nat(0u);
v___x_2260_ = l_Lean_Options_empty;
v___x_2261_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__6___closed__0));
v___x_2262_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_2262_, 0, v___x_2261_);
lean_ctor_set(v___x_2262_, 1, v___x_2260_);
lean_ctor_set(v___x_2262_, 2, v___x_2261_);
lean_ctor_set(v___x_2262_, 3, v___x_2259_);
lean_ctor_set(v___x_2262_, 4, v___x_2259_);
lean_ctor_set(v___x_2262_, 5, v___x_2259_);
lean_ctor_set(v___x_2262_, 6, v___x_2261_);
lean_ctor_set(v___x_2262_, 7, v___x_2261_);
return v___x_2262_;
}
}
static lean_object* _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__19(void){
_start:
{
lean_object* v___x_2263_; lean_object* v___x_2264_; lean_object* v___x_2265_; 
v___x_2263_ = l_Lean_NameSet_empty;
v___x_2264_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__13, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__13_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__13);
v___x_2265_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2265_, 0, v___x_2264_);
lean_ctor_set(v___x_2265_, 1, v___x_2264_);
lean_ctor_set(v___x_2265_, 2, v___x_2263_);
return v___x_2265_;
}
}
static lean_object* _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__20(void){
_start:
{
lean_object* v___x_2266_; lean_object* v___x_2267_; uint8_t v_unlocated_2268_; lean_object* v___x_2269_; 
v___x_2266_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__13, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__13_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__13);
v___x_2267_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__16, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__16_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__16);
v_unlocated_2268_ = 1;
v___x_2269_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2269_, 0, v___x_2267_);
lean_ctor_set(v___x_2269_, 1, v___x_2267_);
lean_ctor_set(v___x_2269_, 2, v___x_2266_);
lean_ctor_set_uint8(v___x_2269_, sizeof(void*)*3, v_unlocated_2268_);
return v___x_2269_;
}
}
static uint16_t _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__21(void){
_start:
{
uint16_t v___x_2270_; uint16_t v___x_2271_; uint16_t v___x_2272_; 
v___x_2270_ = 512;
v___x_2271_ = lean_uint16_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__6, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__6_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__6);
v___x_2272_ = lean_uint16_land(v___x_2271_, v___x_2270_);
return v___x_2272_;
}
}
static uint8_t _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__22(void){
_start:
{
uint16_t v___x_2273_; uint16_t v___x_2274_; uint8_t v___x_2275_; 
v___x_2273_ = 0;
v___x_2274_ = lean_uint16_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__21, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__21_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__21);
v___x_2275_ = lean_uint16_dec_eq(v___x_2274_, v___x_2273_);
return v___x_2275_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks(lean_object* v_args_2276_, lean_object* v_linterOpts_2277_, lean_object* v_sp_2278_, lean_object* v_env_2279_, lean_object* v_pkgRoot_2280_, lean_object* v_docCheckedModules_2281_){
_start:
{
lean_object* v___y_2284_; lean_object* v_a_2288_; uint8_t v___y_2292_; lean_object* v_a_2293_; lean_object* v___y_2310_; lean_object* v_a_2311_; lean_object* v___y_2323_; uint8_t v___y_2324_; uint8_t v_lintOnly_2326_; uint8_t v_mode_2327_; lean_object* v___f_2328_; lean_object* v___y_2330_; lean_object* v___y_2331_; lean_object* v___y_2332_; lean_object* v___y_2333_; uint8_t v___y_2334_; uint16_t v___y_2335_; uint8_t v___y_2336_; lean_object* v_fileName_2337_; lean_object* v_fileMap_2338_; lean_object* v_currNamespace_2339_; lean_object* v_openDecls_2340_; lean_object* v_initHeartbeats_2341_; lean_object* v_maxHeartbeats_2342_; lean_object* v_quotContext_2343_; lean_object* v_currMacroScope_2344_; lean_object* v_cancelTk_x3f_2345_; lean_object* v_inheritedTraceOptions_2346_; lean_object* v_currRecDepth_2347_; lean_object* v_ref_2348_; uint8_t v_suppressElabErrors_2349_; uint8_t v_checkDeprecated_2350_; uint8_t v_isRecordingDeps_2351_; lean_object* v___y_2352_; lean_object* v___y_2380_; lean_object* v___y_2381_; lean_object* v___y_2382_; lean_object* v___y_2383_; lean_object* v___y_2384_; uint8_t v___y_2385_; uint8_t v___y_2386_; lean_object* v___y_2387_; uint16_t v___y_2388_; uint8_t v___y_2389_; uint8_t v___y_2427_; 
v_lintOnly_2326_ = lean_ctor_get_uint8(v_args_2276_, sizeof(void*)*4);
v_mode_2327_ = lean_ctor_get_uint8(v_args_2276_, sizeof(void*)*4 + 1);
v___f_2328_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__3));
if (v_lintOnly_2326_ == 0)
{
lean_object* v___x_2469_; uint8_t v___x_2470_; 
v___x_2469_ = l_Lean_linter_doc_deferred;
v___x_2470_ = l_Lean_Linter_getLinterValue(v___x_2469_, v_linterOpts_2277_);
v___y_2427_ = v___x_2470_;
goto v___jp_2426_;
}
else
{
lean_object* v___x_2471_; lean_object* v_name_2472_; uint8_t v___x_2473_; 
v___x_2471_ = l_Lean_linter_doc_deferred;
v_name_2472_ = lean_ctor_get(v___x_2471_, 0);
v___x_2473_ = l_Lean_Linter_isLinterEnabledByOptions(v_name_2472_, v_linterOpts_2277_);
v___y_2427_ = v___x_2473_;
goto v___jp_2426_;
}
v___jp_2283_:
{
lean_object* v___x_2285_; uint8_t v_tag_2286_; 
v___x_2285_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2285_, 0, v___y_2284_);
lean_ctor_set(v___x_2285_, 1, v_docCheckedModules_2281_);
v_tag_2286_ = 0;
struct lean_results_1 _res = {v___x_2285_, v_tag_2286_};
return _res;
}
v___jp_2287_:
{
lean_object* v___x_2289_; uint8_t v_tag_2290_; 
v___x_2289_ = lean_mk_io_user_error(v_a_2288_);
v_tag_2290_ = 1;
struct lean_results_1 _res = {v___x_2289_, v_tag_2290_};
return _res;
}
v___jp_2291_:
{
if (lean_ptr_tag(v_a_2293_) == 0)
{
lean_object* v_msg_2294_; lean_object* v___x_2295_; lean_object* v___x_2296_; uint8_t v_tag_2297_; 
v_msg_2294_ = lean_ctor_get(v_a_2293_, 1);
lean_inc_ref(v_msg_2294_);
lean_dec_ref_known(v_a_2293_, 2);
v___x_2295_ = l_Lean_MessageData_toString(v_msg_2294_);
v___x_2296_ = lean_mk_io_user_error(v___x_2295_);
v_tag_2297_ = 1;
struct lean_results_1 _res = {v___x_2296_, v_tag_2297_};
return _res;
}
else
{
lean_object* v_id_2298_; lean_object* v___y_2299_; uint8_t v___y_2300_; 
v_id_2298_ = lean_ctor_get(v_a_2293_, 0);
lean_inc(v_id_2298_);
lean_dec_ref_known(v_a_2293_, 2);
{
struct lean_results_1 _res = l_Lean_InternalExceptionId_getName(v_id_2298_);
v___y_2299_ = _res.v0;
v___y_2300_ = _res.v1;
}
if (v___y_2300_ == 0)
{
lean_object* v___x_2301_; lean_object* v___x_2302_; lean_object* v___x_2303_; 
lean_dec(v_id_2298_);
v___x_2301_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__0));
v___x_2302_ = l_Lean_Name_toString(v___y_2299_, v___y_2292_);
v___x_2303_ = lean_string_append(v___x_2301_, v___x_2302_);
lean_dec_ref(v___x_2302_);
v_a_2288_ = v___x_2303_;
goto v___jp_2287_;
}
else
{
lean_object* v___x_2304_; lean_object* v___x_2305_; lean_object* v___x_2306_; lean_object* v___x_2307_; lean_object* v___x_2308_; 
lean_dec(v___y_2299_);
v___x_2304_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__1));
v___x_2305_ = l_Nat_reprFast(v_id_2298_);
lean_dec(v_id_2298_);
v___x_2306_ = lean_string_append(v___x_2304_, v___x_2305_);
lean_dec_ref(v___x_2305_);
v___x_2307_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__2));
v___x_2308_ = lean_string_append(v___x_2306_, v___x_2307_);
v_a_2288_ = v___x_2308_;
goto v___jp_2287_;
}
}
}
v___jp_2309_:
{
lean_object* v___x_2312_; lean_object* v___x_2313_; lean_object* v_moduleNames_2314_; size_t v_sz_2315_; size_t v___x_2316_; lean_object* v___y_2317_; uint8_t v___y_2318_; 
v___x_2312_ = lean_st_ref_get(v___y_2310_);
lean_dec(v___y_2310_);
lean_dec(v___x_2312_);
v___x_2313_ = l_Lean_Environment_header(v_env_2279_);
lean_dec_ref(v_env_2279_);
v_moduleNames_2314_ = lean_ctor_get(v___x_2313_, 4);
lean_inc_ref(v_moduleNames_2314_);
lean_dec_ref(v___x_2313_);
v_sz_2315_ = lean_array_size(v_moduleNames_2314_);
v___x_2316_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__1(v_pkgRoot_2280_, v_moduleNames_2314_, v_sz_2315_, v___x_2316_, v_docCheckedModules_2281_);
v___y_2317_ = _res.v0;
v___y_2318_ = _res.v1;
}
lean_dec_ref(v_moduleNames_2314_);
lean_dec(v_pkgRoot_2280_);
if (v___y_2318_ == 0)
{
lean_object* v___x_2319_; uint8_t v_tag_2320_; 
v___x_2319_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2319_, 0, v_a_2311_);
lean_ctor_set(v___x_2319_, 1, v___y_2317_);
v_tag_2320_ = 0;
struct lean_results_1 _res = {v___x_2319_, v_tag_2320_};
return _res;
}
else
{
uint8_t v_tag_2321_; 
lean_dec_ref(v_a_2311_);
v_tag_2321_ = 1;
struct lean_results_1 _res = {v___y_2317_, v_tag_2321_};
return _res;
}
}
v___jp_2322_:
{
lean_object* v___x_2325_; 
v___x_2325_ = lean_alloc_ctor(0, 0, 1);
lean_ctor_set_uint8(v___x_2325_, 0, v___y_2324_);
v___y_2310_ = v___y_2323_;
v_a_2311_ = v___x_2325_;
goto v___jp_2309_;
}
v___jp_2329_:
{
lean_object* v___x_2353_; lean_object* v___x_2354_; lean_object* v___x_2355_; lean_object* v___x_2356_; lean_object* v___y_2357_; uint8_t v___y_2358_; 
v___x_2353_ = l_Lean_maxRecDepth;
v___x_2354_ = l_Lean_Option_get___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__2(v___y_2333_, v___x_2353_);
lean_inc_ref(v___y_2333_);
v___x_2355_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_2355_, 0, v_fileName_2337_);
lean_ctor_set(v___x_2355_, 1, v_fileMap_2338_);
lean_ctor_set(v___x_2355_, 2, v___y_2333_);
lean_ctor_set(v___x_2355_, 3, v___x_2354_);
lean_ctor_set(v___x_2355_, 4, v_currNamespace_2339_);
lean_ctor_set(v___x_2355_, 5, v_openDecls_2340_);
lean_ctor_set(v___x_2355_, 6, v_initHeartbeats_2341_);
lean_ctor_set(v___x_2355_, 7, v_maxHeartbeats_2342_);
lean_ctor_set(v___x_2355_, 8, v_quotContext_2343_);
lean_ctor_set(v___x_2355_, 9, v_currMacroScope_2344_);
lean_ctor_set(v___x_2355_, 10, v_cancelTk_x3f_2345_);
lean_ctor_set(v___x_2355_, 11, v_inheritedTraceOptions_2346_);
v___x_2356_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2356_, 0, v___x_2355_);
lean_ctor_set(v___x_2356_, 1, v_currRecDepth_2347_);
lean_ctor_set(v___x_2356_, 2, v_ref_2348_);
lean_ctor_set_uint16(v___x_2356_, sizeof(void*)*3, v___y_2335_);
lean_ctor_set_uint8(v___x_2356_, sizeof(void*)*3 + 2, v_suppressElabErrors_2349_);
lean_ctor_set_uint8(v___x_2356_, sizeof(void*)*3 + 3, v_checkDeprecated_2350_);
lean_ctor_set_uint8(v___x_2356_, sizeof(void*)*3 + 4, v_isRecordingDeps_2351_);
{
struct lean_results_1 _res = l_Lean_Doc_DeferredCheck_run(v___y_2330_, v___f_2328_, v___x_2356_, v___y_2352_);
v___y_2357_ = _res.v0;
v___y_2358_ = _res.v1;
}
if (v___y_2358_ == 0)
{
uint8_t v___x_2359_; uint8_t v___x_2360_; 
v___x_2359_ = 1;
v___x_2360_ = l_Lake_BuiltinLint_instBEqMode_beq(v_mode_2327_, v___x_2359_);
if (v___x_2360_ == 0)
{
lean_object* v___x_2361_; size_t v_sz_2362_; size_t v___x_2363_; lean_object* v___y_2364_; uint8_t v___y_2365_; 
lean_dec(v___y_2352_);
v___x_2361_ = lean_box(0);
v_sz_2362_ = lean_array_size(v___y_2357_);
v___x_2363_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg(v_sp_2278_, v___y_2334_, v___y_2357_, v_sz_2362_, v___x_2363_, v___x_2361_, v___x_2356_);
v___y_2364_ = _res.v0;
v___y_2365_ = _res.v1;
}
lean_dec_ref_known(v___x_2356_, 3);
if (v___y_2365_ == 0)
{
lean_object* v___x_2366_; uint8_t v___x_2367_; 
lean_dec(v___y_2364_);
v___x_2366_ = lean_array_get_size(v___y_2357_);
lean_dec(v___y_2357_);
v___x_2367_ = lean_nat_dec_eq(v___x_2366_, v___y_2332_);
lean_dec(v___y_2332_);
if (v___x_2367_ == 0)
{
v___y_2323_ = v___y_2331_;
v___y_2324_ = v___y_2334_;
goto v___jp_2322_;
}
else
{
v___y_2323_ = v___y_2331_;
v___y_2324_ = v___x_2360_;
goto v___jp_2322_;
}
}
else
{
lean_dec(v___y_2357_);
lean_dec(v___y_2332_);
lean_dec(v___y_2331_);
lean_dec(v_docCheckedModules_2281_);
lean_dec(v_pkgRoot_2280_);
lean_dec_ref(v_env_2279_);
v___y_2292_ = v___y_2334_;
v_a_2293_ = v___y_2364_;
goto v___jp_2291_;
}
}
else
{
lean_object* v___x_2368_; lean_object* v___x_2369_; lean_object* v___x_2370_; size_t v_sz_2371_; size_t v___x_2372_; lean_object* v___y_2373_; uint8_t v___y_2374_; 
v___x_2368_ = lean_mk_empty_array_with_capacity(v___y_2332_);
lean_dec(v___y_2332_);
v___x_2369_ = lean_box(v___y_2336_);
v___x_2370_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2370_, 0, v___x_2368_);
lean_ctor_set(v___x_2370_, 1, v___x_2369_);
v_sz_2371_ = lean_array_size(v___y_2357_);
v___x_2372_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4(v___x_2360_, v_sp_2278_, v___y_2357_, v_sz_2371_, v___x_2372_, v___x_2370_, v___x_2356_, v___y_2352_);
v___y_2373_ = _res.v0;
v___y_2374_ = _res.v1;
}
lean_dec(v___y_2352_);
lean_dec_ref_known(v___x_2356_, 3);
lean_dec(v___y_2357_);
if (v___y_2374_ == 0)
{
lean_object* v_fst_2375_; lean_object* v_snd_2376_; lean_object* v___x_2377_; uint8_t v___x_2378_; 
v_fst_2375_ = lean_ctor_get(v___y_2373_, 0);
lean_inc(v_fst_2375_);
v_snd_2376_ = lean_ctor_get(v___y_2373_, 1);
lean_inc(v_snd_2376_);
lean_dec(v___y_2373_);
v___x_2377_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v___x_2377_, 0, v_fst_2375_);
v___x_2378_ = lean_unbox(v_snd_2376_);
lean_dec(v_snd_2376_);
lean_ctor_set_uint8(v___x_2377_, sizeof(void*)*1, v___x_2378_);
v___y_2310_ = v___y_2331_;
v_a_2311_ = v___x_2377_;
goto v___jp_2309_;
}
else
{
lean_dec(v___y_2331_);
lean_dec(v_docCheckedModules_2281_);
lean_dec(v_pkgRoot_2280_);
lean_dec_ref(v_env_2279_);
v___y_2292_ = v___y_2334_;
v_a_2293_ = v___y_2373_;
goto v___jp_2291_;
}
}
}
else
{
lean_dec_ref_known(v___x_2356_, 3);
lean_dec(v___y_2352_);
lean_dec(v___y_2332_);
lean_dec(v___y_2331_);
lean_dec(v_docCheckedModules_2281_);
lean_dec(v_pkgRoot_2280_);
lean_dec_ref(v_env_2279_);
lean_dec(v_sp_2278_);
v___y_2292_ = v___y_2334_;
v_a_2293_ = v___y_2357_;
goto v___jp_2291_;
}
}
v___jp_2379_:
{
lean_object* v___x_2390_; lean_object* v_env_2391_; lean_object* v_nextMacroScope_2392_; lean_object* v_ngen_2393_; lean_object* v_auxDeclNGen_2394_; lean_object* v_traceState_2395_; lean_object* v_recordedDeps_2396_; lean_object* v_messages_2397_; lean_object* v_infoState_2398_; lean_object* v_snapshotTasks_2399_; lean_object* v___x_2401_; uint8_t v_isShared_2402_; uint8_t v_isSharedCheck_2424_; 
v___x_2390_ = lean_st_ref_take(v___y_2381_);
v_env_2391_ = lean_ctor_get(v___x_2390_, 0);
v_nextMacroScope_2392_ = lean_ctor_get(v___x_2390_, 1);
v_ngen_2393_ = lean_ctor_get(v___x_2390_, 2);
v_auxDeclNGen_2394_ = lean_ctor_get(v___x_2390_, 3);
v_traceState_2395_ = lean_ctor_get(v___x_2390_, 4);
v_recordedDeps_2396_ = lean_ctor_get(v___x_2390_, 6);
v_messages_2397_ = lean_ctor_get(v___x_2390_, 7);
v_infoState_2398_ = lean_ctor_get(v___x_2390_, 8);
v_snapshotTasks_2399_ = lean_ctor_get(v___x_2390_, 9);
v_isSharedCheck_2424_ = !lean_is_exclusive(v___x_2390_);
if (v_isSharedCheck_2424_ == 0)
{
lean_object* v_unused_2425_; 
v_unused_2425_ = lean_ctor_get(v___x_2390_, 5);
lean_dec(v_unused_2425_);
v___x_2401_ = v___x_2390_;
v_isShared_2402_ = v_isSharedCheck_2424_;
goto v_resetjp_2400_;
}
else
{
lean_inc(v_snapshotTasks_2399_);
lean_inc(v_infoState_2398_);
lean_inc(v_messages_2397_);
lean_inc(v_recordedDeps_2396_);
lean_inc(v_traceState_2395_);
lean_inc(v_auxDeclNGen_2394_);
lean_inc(v_ngen_2393_);
lean_inc(v_nextMacroScope_2392_);
lean_inc(v_env_2391_);
lean_dec(v___x_2390_);
v___x_2401_ = lean_box(0);
v_isShared_2402_ = v_isSharedCheck_2424_;
goto v_resetjp_2400_;
}
v_resetjp_2400_:
{
lean_object* v___x_2403_; lean_object* v___x_2405_; 
v___x_2403_ = l_Lean_Kernel_enableDiag(v_env_2391_, v___y_2386_);
lean_inc_ref(v___y_2387_);
if (v_isShared_2402_ == 0)
{
lean_ctor_set(v___x_2401_, 5, v___y_2387_);
lean_ctor_set(v___x_2401_, 0, v___x_2403_);
v___x_2405_ = v___x_2401_;
goto v_reusejp_2404_;
}
else
{
lean_object* v_reuseFailAlloc_2423_; 
v_reuseFailAlloc_2423_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2423_, 0, v___x_2403_);
lean_ctor_set(v_reuseFailAlloc_2423_, 1, v_nextMacroScope_2392_);
lean_ctor_set(v_reuseFailAlloc_2423_, 2, v_ngen_2393_);
lean_ctor_set(v_reuseFailAlloc_2423_, 3, v_auxDeclNGen_2394_);
lean_ctor_set(v_reuseFailAlloc_2423_, 4, v_traceState_2395_);
lean_ctor_set(v_reuseFailAlloc_2423_, 5, v___y_2387_);
lean_ctor_set(v_reuseFailAlloc_2423_, 6, v_recordedDeps_2396_);
lean_ctor_set(v_reuseFailAlloc_2423_, 7, v_messages_2397_);
lean_ctor_set(v_reuseFailAlloc_2423_, 8, v_infoState_2398_);
lean_ctor_set(v_reuseFailAlloc_2423_, 9, v_snapshotTasks_2399_);
v___x_2405_ = v_reuseFailAlloc_2423_;
goto v_reusejp_2404_;
}
v_reusejp_2404_:
{
lean_object* v___x_2406_; lean_object* v_toCold_2407_; lean_object* v_currRecDepth_2408_; lean_object* v_ref_2409_; uint8_t v_suppressElabErrors_2410_; uint8_t v_checkDeprecated_2411_; uint8_t v_isRecordingDeps_2412_; lean_object* v_fileName_2413_; lean_object* v_fileMap_2414_; lean_object* v_currNamespace_2415_; lean_object* v_openDecls_2416_; lean_object* v_initHeartbeats_2417_; lean_object* v_maxHeartbeats_2418_; lean_object* v_quotContext_2419_; lean_object* v_currMacroScope_2420_; lean_object* v_cancelTk_x3f_2421_; lean_object* v_inheritedTraceOptions_2422_; 
v___x_2406_ = lean_st_ref_put(v___y_2381_, v___x_2405_);
v_toCold_2407_ = lean_ctor_get(v___y_2382_, 0);
lean_inc_ref(v_toCold_2407_);
v_currRecDepth_2408_ = lean_ctor_get(v___y_2382_, 1);
lean_inc(v_currRecDepth_2408_);
v_ref_2409_ = lean_ctor_get(v___y_2382_, 2);
lean_inc(v_ref_2409_);
v_suppressElabErrors_2410_ = lean_ctor_get_uint8(v___y_2382_, sizeof(void*)*3 + 2);
v_checkDeprecated_2411_ = lean_ctor_get_uint8(v___y_2382_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2412_ = lean_ctor_get_uint8(v___y_2382_, sizeof(void*)*3 + 4);
lean_dec_ref(v___y_2382_);
v_fileName_2413_ = lean_ctor_get(v_toCold_2407_, 0);
lean_inc_ref(v_fileName_2413_);
v_fileMap_2414_ = lean_ctor_get(v_toCold_2407_, 1);
lean_inc_ref(v_fileMap_2414_);
v_currNamespace_2415_ = lean_ctor_get(v_toCold_2407_, 4);
lean_inc(v_currNamespace_2415_);
v_openDecls_2416_ = lean_ctor_get(v_toCold_2407_, 5);
lean_inc(v_openDecls_2416_);
v_initHeartbeats_2417_ = lean_ctor_get(v_toCold_2407_, 6);
lean_inc(v_initHeartbeats_2417_);
v_maxHeartbeats_2418_ = lean_ctor_get(v_toCold_2407_, 7);
lean_inc(v_maxHeartbeats_2418_);
v_quotContext_2419_ = lean_ctor_get(v_toCold_2407_, 8);
lean_inc(v_quotContext_2419_);
v_currMacroScope_2420_ = lean_ctor_get(v_toCold_2407_, 9);
lean_inc(v_currMacroScope_2420_);
v_cancelTk_x3f_2421_ = lean_ctor_get(v_toCold_2407_, 10);
lean_inc(v_cancelTk_x3f_2421_);
v_inheritedTraceOptions_2422_ = lean_ctor_get(v_toCold_2407_, 11);
lean_inc_ref(v_inheritedTraceOptions_2422_);
lean_dec_ref(v_toCold_2407_);
lean_inc(v___y_2381_);
v___y_2330_ = v___y_2380_;
v___y_2331_ = v___y_2381_;
v___y_2332_ = v___y_2383_;
v___y_2333_ = v___y_2384_;
v___y_2334_ = v___y_2385_;
v___y_2335_ = v___y_2388_;
v___y_2336_ = v___y_2389_;
v_fileName_2337_ = v_fileName_2413_;
v_fileMap_2338_ = v_fileMap_2414_;
v_currNamespace_2339_ = v_currNamespace_2415_;
v_openDecls_2340_ = v_openDecls_2416_;
v_initHeartbeats_2341_ = v_initHeartbeats_2417_;
v_maxHeartbeats_2342_ = v_maxHeartbeats_2418_;
v_quotContext_2343_ = v_quotContext_2419_;
v_currMacroScope_2344_ = v_currMacroScope_2420_;
v_cancelTk_x3f_2345_ = v_cancelTk_x3f_2421_;
v_inheritedTraceOptions_2346_ = v_inheritedTraceOptions_2422_;
v_currRecDepth_2347_ = v_currRecDepth_2408_;
v_ref_2348_ = v_ref_2409_;
v_suppressElabErrors_2349_ = v_suppressElabErrors_2410_;
v_checkDeprecated_2350_ = v_checkDeprecated_2411_;
v_isRecordingDeps_2351_ = v_isRecordingDeps_2412_;
v___y_2352_ = v___y_2381_;
goto v___jp_2329_;
}
}
}
v___jp_2426_:
{
if (v___y_2427_ == 0)
{
uint8_t v___x_2428_; uint8_t v___x_2429_; 
lean_dec(v_pkgRoot_2280_);
lean_dec_ref(v_env_2279_);
lean_dec(v_sp_2278_);
v___x_2428_ = 1;
v___x_2429_ = l_Lake_BuiltinLint_instBEqMode_beq(v_mode_2327_, v___x_2428_);
if (v___x_2429_ == 0)
{
lean_object* v___x_2430_; 
v___x_2430_ = lean_alloc_ctor(0, 0, 1);
lean_ctor_set_uint8(v___x_2430_, 0, v___x_2429_);
v___y_2284_ = v___x_2430_;
goto v___jp_2283_;
}
else
{
lean_object* v___x_2431_; lean_object* v___x_2432_; 
v___x_2431_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__4));
v___x_2432_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v___x_2432_, 0, v___x_2431_);
lean_ctor_set_uint8(v___x_2432_, sizeof(void*)*1, v___y_2427_);
v___y_2284_ = v___x_2432_;
goto v___jp_2283_;
}
}
else
{
lean_object* v___x_2433_; lean_object* v___f_2434_; lean_object* v___x_2435_; lean_object* v___x_2436_; lean_object* v___x_2437_; lean_object* v___x_2438_; lean_object* v___x_2439_; lean_object* v___x_2440_; lean_object* v___x_2441_; lean_object* v___x_2442_; lean_object* v___x_2443_; lean_object* v___x_2444_; lean_object* v___x_2445_; uint16_t v___x_2446_; uint8_t v___x_2447_; uint8_t v___x_2448_; lean_object* v___x_2449_; lean_object* v___x_2450_; lean_object* v___x_2451_; lean_object* v___x_2452_; lean_object* v___x_2453_; lean_object* v___x_2454_; lean_object* v___x_2455_; lean_object* v___x_2456_; lean_object* v___x_2457_; lean_object* v___x_2458_; lean_object* v___x_2459_; lean_object* v___x_2460_; lean_object* v___x_2461_; lean_object* v___x_2462_; lean_object* v___x_2463_; lean_object* v___x_2464_; lean_object* v___x_2465_; lean_object* v_env_2466_; uint8_t v___x_2467_; uint8_t v___x_2468_; 
v___x_2433_ = lean_box(v___y_2427_);
lean_inc(v_docCheckedModules_2281_);
lean_inc(v_pkgRoot_2280_);
v___f_2434_ = lean_alloc_closure((void*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___lam__1___boxed), 4, 3);
lean_closure_set(v___f_2434_, 0, v_pkgRoot_2280_);
lean_closure_set(v___f_2434_, 1, v_docCheckedModules_2281_);
lean_closure_set(v___f_2434_, 2, v___x_2433_);
v___x_2435_ = ((lean_object*)(l_Lake_BuiltinLint_instInhabitedExceptionRecord_default___closed__0));
v___x_2436_ = l_Lean_instInhabitedFileMap_default;
v___x_2437_ = l_Lean_Options_empty;
v___x_2438_ = lean_unsigned_to_nat(1000u);
v___x_2439_ = lean_box(0);
v___x_2440_ = lean_box(0);
v___x_2441_ = lean_unsigned_to_nat(0u);
v___x_2442_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__5, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__5_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__5);
v___x_2443_ = l_Lean_firstFrontendMacroScope;
v___x_2444_ = lean_box(0);
v___x_2445_ = lean_box(0);
v___x_2446_ = lean_uint16_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__6, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__6_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__6);
v___x_2447_ = 0;
v___x_2448_ = 0;
v___x_2449_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__7, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__7_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__7);
v___x_2450_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__10));
v___x_2451_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__11));
v___x_2452_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__14, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__14_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__14);
v___x_2453_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__17, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__17_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__17);
v___x_2454_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__6___closed__0));
v___x_2455_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__18, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__18_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__18);
v___x_2456_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__19, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__19_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__19);
v___x_2457_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__20, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__20_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__20);
lean_inc_ref(v_env_2279_);
v___x_2458_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_2458_, 0, v_env_2279_);
lean_ctor_set(v___x_2458_, 1, v___x_2449_);
lean_ctor_set(v___x_2458_, 2, v___x_2450_);
lean_ctor_set(v___x_2458_, 3, v___x_2451_);
lean_ctor_set(v___x_2458_, 4, v___x_2452_);
lean_ctor_set(v___x_2458_, 5, v___x_2453_);
lean_ctor_set(v___x_2458_, 6, v___x_2455_);
lean_ctor_set(v___x_2458_, 7, v___x_2456_);
lean_ctor_set(v___x_2458_, 8, v___x_2457_);
lean_ctor_set(v___x_2458_, 9, v___x_2454_);
v___x_2459_ = lean_io_get_num_heartbeats();
v___x_2460_ = lean_st_mk_ref(v___x_2458_);
v___x_2461_ = l_Lean_inheritedTraceOptions;
v___x_2462_ = lean_st_ref_get(v___x_2461_);
lean_inc(v___x_2462_);
lean_inc(v___x_2459_);
v___x_2463_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_2463_, 0, v___x_2435_);
lean_ctor_set(v___x_2463_, 1, v___x_2436_);
lean_ctor_set(v___x_2463_, 2, v___x_2437_);
lean_ctor_set(v___x_2463_, 3, v___x_2438_);
lean_ctor_set(v___x_2463_, 4, v___x_2439_);
lean_ctor_set(v___x_2463_, 5, v___x_2440_);
lean_ctor_set(v___x_2463_, 6, v___x_2459_);
lean_ctor_set(v___x_2463_, 7, v___x_2442_);
lean_ctor_set(v___x_2463_, 8, v___x_2439_);
lean_ctor_set(v___x_2463_, 9, v___x_2443_);
lean_ctor_set(v___x_2463_, 10, v___x_2444_);
lean_ctor_set(v___x_2463_, 11, v___x_2462_);
v___x_2464_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2464_, 0, v___x_2463_);
lean_ctor_set(v___x_2464_, 1, v___x_2441_);
lean_ctor_set(v___x_2464_, 2, v___x_2445_);
lean_ctor_set_uint16(v___x_2464_, sizeof(void*)*3, v___x_2446_);
lean_ctor_set_uint8(v___x_2464_, sizeof(void*)*3 + 2, v___x_2447_);
lean_ctor_set_uint8(v___x_2464_, sizeof(void*)*3 + 3, v___x_2448_);
lean_ctor_set_uint8(v___x_2464_, sizeof(void*)*3 + 4, v___x_2447_);
v___x_2465_ = lean_st_ref_get(v___x_2460_);
v_env_2466_ = lean_ctor_get(v___x_2465_, 0);
lean_inc_ref(v_env_2466_);
lean_dec(v___x_2465_);
v___x_2467_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_2466_);
lean_dec_ref(v_env_2466_);
v___x_2468_ = lean_uint8_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__22, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__22_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__22);
if (v___x_2468_ == 0)
{
if (v___x_2467_ == 0)
{
lean_dec(v___x_2462_);
lean_dec(v___x_2459_);
v___y_2380_ = v___f_2434_;
v___y_2381_ = v___x_2460_;
v___y_2382_ = v___x_2464_;
v___y_2383_ = v___x_2441_;
v___y_2384_ = v___x_2437_;
v___y_2385_ = v___y_2427_;
v___y_2386_ = v___y_2427_;
v___y_2387_ = v___x_2453_;
v___y_2388_ = v___x_2446_;
v___y_2389_ = v___x_2447_;
goto v___jp_2379_;
}
else
{
lean_dec_ref_known(v___x_2464_, 3);
lean_inc(v___x_2460_);
v___y_2330_ = v___f_2434_;
v___y_2331_ = v___x_2460_;
v___y_2332_ = v___x_2441_;
v___y_2333_ = v___x_2437_;
v___y_2334_ = v___y_2427_;
v___y_2335_ = v___x_2446_;
v___y_2336_ = v___x_2447_;
v_fileName_2337_ = v___x_2435_;
v_fileMap_2338_ = v___x_2436_;
v_currNamespace_2339_ = v___x_2439_;
v_openDecls_2340_ = v___x_2440_;
v_initHeartbeats_2341_ = v___x_2459_;
v_maxHeartbeats_2342_ = v___x_2442_;
v_quotContext_2343_ = v___x_2439_;
v_currMacroScope_2344_ = v___x_2443_;
v_cancelTk_x3f_2345_ = v___x_2444_;
v_inheritedTraceOptions_2346_ = v___x_2462_;
v_currRecDepth_2347_ = v___x_2441_;
v_ref_2348_ = v___x_2445_;
v_suppressElabErrors_2349_ = v___x_2447_;
v_checkDeprecated_2350_ = v___x_2448_;
v_isRecordingDeps_2351_ = v___x_2447_;
v___y_2352_ = v___x_2460_;
goto v___jp_2329_;
}
}
else
{
if (v___x_2467_ == 0)
{
lean_dec_ref_known(v___x_2464_, 3);
lean_inc(v___x_2460_);
v___y_2330_ = v___f_2434_;
v___y_2331_ = v___x_2460_;
v___y_2332_ = v___x_2441_;
v___y_2333_ = v___x_2437_;
v___y_2334_ = v___y_2427_;
v___y_2335_ = v___x_2446_;
v___y_2336_ = v___x_2447_;
v_fileName_2337_ = v___x_2435_;
v_fileMap_2338_ = v___x_2436_;
v_currNamespace_2339_ = v___x_2439_;
v_openDecls_2340_ = v___x_2440_;
v_initHeartbeats_2341_ = v___x_2459_;
v_maxHeartbeats_2342_ = v___x_2442_;
v_quotContext_2343_ = v___x_2439_;
v_currMacroScope_2344_ = v___x_2443_;
v_cancelTk_x3f_2345_ = v___x_2444_;
v_inheritedTraceOptions_2346_ = v___x_2462_;
v_currRecDepth_2347_ = v___x_2441_;
v_ref_2348_ = v___x_2445_;
v_suppressElabErrors_2349_ = v___x_2447_;
v_checkDeprecated_2350_ = v___x_2448_;
v_isRecordingDeps_2351_ = v___x_2447_;
v___y_2352_ = v___x_2460_;
goto v___jp_2329_;
}
else
{
lean_dec(v___x_2462_);
lean_dec(v___x_2459_);
v___y_2380_ = v___f_2434_;
v___y_2381_ = v___x_2460_;
v___y_2382_ = v___x_2464_;
v___y_2383_ = v___x_2441_;
v___y_2384_ = v___x_2437_;
v___y_2385_ = v___y_2427_;
v___y_2386_ = v___x_2447_;
v___y_2387_ = v___x_2453_;
v___y_2388_ = v___x_2446_;
v___y_2389_ = v___x_2447_;
goto v___jp_2379_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___boxed(lean_object* v_args_2474_, lean_object* v_linterOpts_2475_, lean_object* v_sp_2476_, lean_object* v_env_2477_, lean_object* v_pkgRoot_2478_, lean_object* v_docCheckedModules_2479_, lean_object* v_a_2480_){
_start:
{
lean_object* v_res_2481_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks(v_args_2474_, v_linterOpts_2475_, v_sp_2476_, v_env_2477_, v_pkgRoot_2478_, v_docCheckedModules_2479_);
v_res_2481_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2481_, 0, _res.v0);
}
lean_dec_ref(v_linterOpts_2475_);
lean_dec_ref(v_args_2474_);
return v_res_2481_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3(lean_object* v_sp_2482_, uint8_t v___y_2483_, lean_object* v_as_2484_, size_t v_sz_2485_, size_t v_i_2486_, lean_object* v_b_2487_, lean_object* v___y_2488_, lean_object* v___y_2489_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg(v_sp_2482_, v___y_2483_, v_as_2484_, v_sz_2485_, v_i_2486_, v_b_2487_, v___y_2488_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___boxed(lean_object* v_sp_2493_, lean_object* v___y_2494_, lean_object* v_as_2495_, lean_object* v_sz_2496_, lean_object* v_i_2497_, lean_object* v_b_2498_, lean_object* v___y_2499_, lean_object* v___y_2500_, lean_object* v___y_2501_){
_start:
{
uint8_t v___y_7757__boxed_2502_; size_t v_sz_boxed_2503_; size_t v_i_boxed_2504_; lean_object* v_res_2505_; 
v___y_7757__boxed_2502_ = lean_unbox(v___y_2494_);
v_sz_boxed_2503_ = lean_unbox_usize(v_sz_2496_);
lean_dec(v_sz_2496_);
v_i_boxed_2504_ = lean_unbox_usize(v_i_2497_);
lean_dec(v_i_2497_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3(v_sp_2493_, v___y_7757__boxed_2502_, v_as_2495_, v_sz_boxed_2503_, v_i_boxed_2504_, v_b_2498_, v___y_2499_, v___y_2500_);
v_res_2505_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2505_, 0, _res.v0);
}
lean_dec(v___y_2500_);
lean_dec_ref(v___y_2499_);
lean_dec_ref(v_as_2495_);
return v_res_2505_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__1(lean_object* v_linterOpts_2506_, lean_object* v_as_2507_, size_t v_i_2508_, size_t v_stop_2509_, lean_object* v_b_2510_){
_start:
{
lean_object* v___y_2512_; uint8_t v___x_2516_; 
v___x_2516_ = lean_usize_dec_eq(v_i_2508_, v_stop_2509_);
if (v___x_2516_ == 0)
{
lean_object* v___x_2517_; lean_object* v_linter_2518_; uint8_t v___x_2519_; 
v___x_2517_ = lean_array_uget_borrowed(v_as_2507_, v_i_2508_);
v_linter_2518_ = lean_ctor_get(v___x_2517_, 0);
v___x_2519_ = l_Lean_Linter_isLinterEnabledByOptions(v_linter_2518_, v_linterOpts_2506_);
if (v___x_2519_ == 0)
{
v___y_2512_ = v_b_2510_;
goto v___jp_2511_;
}
else
{
lean_object* v___x_2520_; 
lean_inc(v___x_2517_);
v___x_2520_ = lean_array_push(v_b_2510_, v___x_2517_);
v___y_2512_ = v___x_2520_;
goto v___jp_2511_;
}
}
else
{
return v_b_2510_;
}
v___jp_2511_:
{
size_t v___x_2513_; size_t v___x_2514_; 
v___x_2513_ = ((size_t)1ULL);
v___x_2514_ = lean_usize_add(v_i_2508_, v___x_2513_);
v_i_2508_ = v___x_2514_;
v_b_2510_ = v___y_2512_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__1___boxed(lean_object* v_linterOpts_2521_, lean_object* v_as_2522_, lean_object* v_i_2523_, lean_object* v_stop_2524_, lean_object* v_b_2525_){
_start:
{
size_t v_i_boxed_2526_; size_t v_stop_boxed_2527_; lean_object* v_res_2528_; 
v_i_boxed_2526_ = lean_unbox_usize(v_i_2523_);
lean_dec(v_i_2523_);
v_stop_boxed_2527_ = lean_unbox_usize(v_stop_2524_);
lean_dec(v_stop_2524_);
v_res_2528_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__1(v_linterOpts_2521_, v_as_2522_, v_i_boxed_2526_, v_stop_boxed_2527_, v_b_2525_);
lean_dec_ref(v_as_2522_);
lean_dec_ref(v_linterOpts_2521_);
return v_res_2528_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__9_spec__9(lean_object* v_linterOpts_2531_, lean_object* v_as_2532_, size_t v_i_2533_, size_t v_stop_2534_, lean_object* v_b_2535_){
_start:
{
lean_object* v___y_2537_; uint8_t v___x_2541_; 
v___x_2541_ = lean_usize_dec_eq(v_i_2533_, v_stop_2534_);
if (v___x_2541_ == 0)
{
lean_object* v___x_2542_; lean_object* v_fst_2543_; lean_object* v_snd_2544_; lean_object* v___x_2546_; uint8_t v_isShared_2547_; uint8_t v_isSharedCheck_2564_; 
v___x_2542_ = lean_array_uget(v_as_2532_, v_i_2533_);
v_fst_2543_ = lean_ctor_get(v___x_2542_, 0);
v_snd_2544_ = lean_ctor_get(v___x_2542_, 1);
v_isSharedCheck_2564_ = !lean_is_exclusive(v___x_2542_);
if (v_isSharedCheck_2564_ == 0)
{
v___x_2546_ = v___x_2542_;
v_isShared_2547_ = v_isSharedCheck_2564_;
goto v_resetjp_2545_;
}
else
{
lean_inc(v_snd_2544_);
lean_inc(v_fst_2543_);
lean_dec(v___x_2542_);
v___x_2546_ = lean_box(0);
v_isShared_2547_ = v_isSharedCheck_2564_;
goto v_resetjp_2545_;
}
v_resetjp_2545_:
{
lean_object* v___y_2549_; lean_object* v___x_2557_; lean_object* v___x_2558_; lean_object* v___x_2559_; uint8_t v___x_2560_; 
v___x_2557_ = lean_unsigned_to_nat(0u);
v___x_2558_ = lean_array_get_size(v_snd_2544_);
v___x_2559_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__9_spec__9___closed__0));
v___x_2560_ = lean_nat_dec_lt(v___x_2557_, v___x_2558_);
if (v___x_2560_ == 0)
{
lean_dec(v_snd_2544_);
v___y_2549_ = v___x_2559_;
goto v___jp_2548_;
}
else
{
size_t v___x_2561_; size_t v___x_2562_; lean_object* v___x_2563_; 
v___x_2561_ = ((size_t)0ULL);
v___x_2562_ = lean_usize_of_nat(v___x_2558_);
v___x_2563_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__1(v_linterOpts_2531_, v_snd_2544_, v___x_2561_, v___x_2562_, v___x_2559_);
lean_dec(v_snd_2544_);
v___y_2549_ = v___x_2563_;
goto v___jp_2548_;
}
v___jp_2548_:
{
lean_object* v___x_2550_; lean_object* v___x_2551_; uint8_t v___x_2552_; 
v___x_2550_ = lean_array_get_size(v___y_2549_);
v___x_2551_ = lean_unsigned_to_nat(0u);
v___x_2552_ = lean_nat_dec_eq(v___x_2550_, v___x_2551_);
if (v___x_2552_ == 0)
{
lean_object* v___x_2554_; 
if (v_isShared_2547_ == 0)
{
lean_ctor_set(v___x_2546_, 1, v___y_2549_);
v___x_2554_ = v___x_2546_;
goto v_reusejp_2553_;
}
else
{
lean_object* v_reuseFailAlloc_2556_; 
v_reuseFailAlloc_2556_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2556_, 0, v_fst_2543_);
lean_ctor_set(v_reuseFailAlloc_2556_, 1, v___y_2549_);
v___x_2554_ = v_reuseFailAlloc_2556_;
goto v_reusejp_2553_;
}
v_reusejp_2553_:
{
lean_object* v___x_2555_; 
v___x_2555_ = lean_array_push(v_b_2535_, v___x_2554_);
v___y_2537_ = v___x_2555_;
goto v___jp_2536_;
}
}
else
{
lean_dec_ref(v___y_2549_);
lean_del_object(v___x_2546_);
lean_dec(v_fst_2543_);
v___y_2537_ = v_b_2535_;
goto v___jp_2536_;
}
}
}
}
else
{
return v_b_2535_;
}
v___jp_2536_:
{
size_t v___x_2538_; size_t v___x_2539_; 
v___x_2538_ = ((size_t)1ULL);
v___x_2539_ = lean_usize_add(v_i_2533_, v___x_2538_);
v_i_2533_ = v___x_2539_;
v_b_2535_ = v___y_2537_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__9_spec__9___boxed(lean_object* v_linterOpts_2565_, lean_object* v_as_2566_, lean_object* v_i_2567_, lean_object* v_stop_2568_, lean_object* v_b_2569_){
_start:
{
size_t v_i_boxed_2570_; size_t v_stop_boxed_2571_; lean_object* v_res_2572_; 
v_i_boxed_2570_ = lean_unbox_usize(v_i_2567_);
lean_dec(v_i_2567_);
v_stop_boxed_2571_ = lean_unbox_usize(v_stop_2568_);
lean_dec(v_stop_2568_);
v_res_2572_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__9_spec__9(v_linterOpts_2565_, v_as_2566_, v_i_boxed_2570_, v_stop_boxed_2571_, v_b_2569_);
lean_dec_ref(v_as_2566_);
lean_dec_ref(v_linterOpts_2565_);
return v_res_2572_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__9(lean_object* v_linterOpts_2573_, lean_object* v_as_2574_, lean_object* v_start_2575_, lean_object* v_stop_2576_){
_start:
{
lean_object* v___x_2577_; uint8_t v___x_2578_; 
v___x_2577_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectTextLints___closed__0));
v___x_2578_ = lean_nat_dec_lt(v_start_2575_, v_stop_2576_);
if (v___x_2578_ == 0)
{
return v___x_2577_;
}
else
{
lean_object* v___x_2579_; uint8_t v___x_2580_; 
v___x_2579_ = lean_array_get_size(v_as_2574_);
v___x_2580_ = lean_nat_dec_le(v_stop_2576_, v___x_2579_);
if (v___x_2580_ == 0)
{
uint8_t v___x_2581_; 
v___x_2581_ = lean_nat_dec_lt(v_start_2575_, v___x_2579_);
if (v___x_2581_ == 0)
{
return v___x_2577_;
}
else
{
size_t v___x_2582_; size_t v___x_2583_; lean_object* v___x_2584_; 
v___x_2582_ = lean_usize_of_nat(v_start_2575_);
v___x_2583_ = lean_usize_of_nat(v___x_2579_);
v___x_2584_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__9_spec__9(v_linterOpts_2573_, v_as_2574_, v___x_2582_, v___x_2583_, v___x_2577_);
return v___x_2584_;
}
}
else
{
size_t v___x_2585_; size_t v___x_2586_; lean_object* v___x_2587_; 
v___x_2585_ = lean_usize_of_nat(v_start_2575_);
v___x_2586_ = lean_usize_of_nat(v_stop_2576_);
v___x_2587_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__9_spec__9(v_linterOpts_2573_, v_as_2574_, v___x_2585_, v___x_2586_, v___x_2577_);
return v___x_2587_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__9___boxed(lean_object* v_linterOpts_2588_, lean_object* v_as_2589_, lean_object* v_start_2590_, lean_object* v_stop_2591_){
_start:
{
lean_object* v_res_2592_; 
v_res_2592_ = l_Array_filterMapM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__9(v_linterOpts_2588_, v_as_2589_, v_start_2590_, v_stop_2591_);
lean_dec(v_stop_2591_);
lean_dec(v_start_2590_);
lean_dec_ref(v_as_2589_);
lean_dec_ref(v_linterOpts_2588_);
return v_res_2592_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__3(lean_object* v_fst_2593_, lean_object* v_init_2594_, lean_object* v_x_2595_){
_start:
{
if (!lean_is_scalar(v_x_2595_))
{
lean_object* v_k_2597_; lean_object* v_v_2598_; lean_object* v_l_2599_; lean_object* v_r_2600_; uint8_t v_anyUnlocated_2601_; lean_object* v___y_2602_; uint8_t v___y_2603_; lean_object* v_a_2604_; lean_object* v___x_2606_; uint8_t v_isShared_2607_; uint8_t v_isSharedCheck_2618_; 
v_k_2597_ = lean_ctor_get(v_x_2595_, 1);
lean_inc(v_k_2597_);
v_v_2598_ = lean_ctor_get(v_x_2595_, 2);
lean_inc(v_v_2598_);
v_l_2599_ = lean_ctor_get(v_x_2595_, 3);
lean_inc(v_l_2599_);
v_r_2600_ = lean_ctor_get(v_x_2595_, 4);
lean_inc(v_r_2600_);
lean_dec_ref_known(v_x_2595_, 5);
v_anyUnlocated_2601_ = 1;
lean_inc(v_fst_2593_);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__3(v_fst_2593_, v_init_2594_, v_l_2599_);
v___y_2602_ = _res.v0;
v___y_2603_ = _res.v1;
}
v_a_2604_ = lean_ctor_get(v___y_2602_, 0);
v_isSharedCheck_2618_ = !lean_is_exclusive(v___y_2602_);
if (v_isSharedCheck_2618_ == 0)
{
v___x_2606_ = v___y_2602_;
v_isShared_2607_ = v_isSharedCheck_2618_;
goto v_resetjp_2605_;
}
else
{
lean_inc(v_a_2604_);
lean_dec(v___y_2602_);
v___x_2606_ = lean_box(0);
v_isShared_2607_ = v_isSharedCheck_2618_;
goto v_resetjp_2605_;
}
v_resetjp_2605_:
{
lean_object* v___x_2608_; lean_object* v___x_2610_; 
v___x_2608_ = l_Lean_Name_toString(v_k_2597_, v_anyUnlocated_2601_);
lean_inc(v_fst_2593_);
if (v_isShared_2607_ == 0)
{
lean_ctor_set_tag(v___x_2606_, 0);
lean_ctor_set(v___x_2606_, 0, v_fst_2593_);
v___x_2610_ = v___x_2606_;
goto v_reusejp_2609_;
}
else
{
lean_object* v_reuseFailAlloc_2617_; 
v_reuseFailAlloc_2617_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2617_, 0, v_fst_2593_);
v___x_2610_ = v_reuseFailAlloc_2617_;
goto v_reusejp_2609_;
}
v_reusejp_2609_:
{
double v___x_2611_; lean_object* v___x_2612_; lean_object* v___x_2613_; lean_object* v___x_2614_; 
v___x_2611_ = lean_float_of_nat(v_v_2598_);
lean_dec(v_v_2598_);
v___x_2612_ = lean_alloc_ctor(0, 0, 8);
lean_ctor_set_float(v___x_2612_, 0, v___x_2611_);
v___x_2613_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2613_, 0, v___x_2608_);
lean_ctor_set(v___x_2613_, 1, v___x_2610_);
lean_ctor_set(v___x_2613_, 2, v___x_2612_);
v___x_2614_ = lean_array_push(v_a_2604_, v___x_2613_);
v_init_2594_ = v___x_2614_;
v_x_2595_ = v_r_2600_;
goto _start;
}
}
}
else
{
lean_object* v___x_2619_; uint8_t v_tag_2620_; 
lean_dec(v_fst_2593_);
v___x_2619_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2619_, 0, v_init_2594_);
v_tag_2620_ = 0;
struct lean_results_1 _res = {v___x_2619_, v_tag_2620_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__3___boxed(lean_object* v_fst_2621_, lean_object* v_init_2622_, lean_object* v_x_2623_, lean_object* v___y_2624_){
_start:
{
lean_object* v_res_2625_; 
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__3(v_fst_2621_, v_init_2622_, v_x_2623_);
v_res_2625_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2625_, 0, _res.v0);
}
return v_res_2625_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__0___redArg(lean_object* v_t_2626_, lean_object* v_k_2627_, lean_object* v_fallback_2628_){
_start:
{
if (!lean_is_scalar(v_t_2626_))
{
lean_object* v_k_2629_; lean_object* v_v_2630_; lean_object* v_l_2631_; lean_object* v_r_2632_; uint8_t v___x_2633_; 
v_k_2629_ = lean_ctor_get(v_t_2626_, 1);
v_v_2630_ = lean_ctor_get(v_t_2626_, 2);
v_l_2631_ = lean_ctor_get(v_t_2626_, 3);
v_r_2632_ = lean_ctor_get(v_t_2626_, 4);
v___x_2633_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_2627_, v_k_2629_);
switch(v___x_2633_)
{
case 0:
{
v_t_2626_ = v_l_2631_;
goto _start;
}
case 1:
{
lean_inc(v_v_2630_);
return v_v_2630_;
}
case 2:
{
v_t_2626_ = v_r_2632_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_inc(v_fallback_2628_);
return v_fallback_2628_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__0___redArg___boxed(lean_object* v_t_2636_, lean_object* v_k_2637_, lean_object* v_fallback_2638_){
_start:
{
lean_object* v_res_2639_; 
v_res_2639_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__0___redArg(v_t_2636_, v_k_2637_, v_fallback_2638_);
lean_dec(v_fallback_2638_);
lean_dec(v_k_2637_);
lean_dec(v_t_2636_);
return v_res_2639_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__4(lean_object* v_as_2640_, size_t v_i_2641_, size_t v_stop_2642_, lean_object* v_b_2643_){
_start:
{
uint8_t v___x_2644_; 
v___x_2644_ = lean_usize_dec_eq(v_i_2641_, v_stop_2642_);
if (v___x_2644_ == 0)
{
lean_object* v___x_2645_; lean_object* v_linter_2646_; lean_object* v___x_2647_; lean_object* v___x_2648_; lean_object* v___x_2649_; lean_object* v___x_2650_; lean_object* v___x_2651_; size_t v___x_2652_; size_t v___x_2653_; 
v___x_2645_ = lean_array_uget_borrowed(v_as_2640_, v_i_2641_);
v_linter_2646_ = lean_ctor_get(v___x_2645_, 0);
v___x_2647_ = lean_unsigned_to_nat(0u);
v___x_2648_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__0___redArg(v_b_2643_, v_linter_2646_, v___x_2647_);
v___x_2649_ = lean_unsigned_to_nat(1u);
v___x_2650_ = lean_nat_add(v___x_2648_, v___x_2649_);
lean_dec(v___x_2648_);
lean_inc(v_linter_2646_);
v___x_2651_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_linter_2646_, v___x_2650_, v_b_2643_);
v___x_2652_ = ((size_t)1ULL);
v___x_2653_ = lean_usize_add(v_i_2641_, v___x_2652_);
v_i_2641_ = v___x_2653_;
v_b_2643_ = v___x_2651_;
goto _start;
}
else
{
return v_b_2643_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__4___boxed(lean_object* v_as_2655_, lean_object* v_i_2656_, lean_object* v_stop_2657_, lean_object* v_b_2658_){
_start:
{
size_t v_i_boxed_2659_; size_t v_stop_boxed_2660_; lean_object* v_res_2661_; 
v_i_boxed_2659_ = lean_unbox_usize(v_i_2656_);
lean_dec(v_i_2656_);
v_stop_boxed_2660_ = lean_unbox_usize(v_stop_2657_);
lean_dec(v_stop_2657_);
v_res_2661_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__4(v_as_2655_, v_i_boxed_2659_, v_stop_boxed_2660_, v_b_2658_);
lean_dec_ref(v_as_2655_);
return v_res_2661_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__8(lean_object* v_as_2662_, size_t v_sz_2663_, size_t v_i_2664_, lean_object* v_b_2665_){
_start:
{
lean_object* v_a_2668_; uint8_t v___x_2673_; 
v___x_2673_ = lean_usize_dec_lt(v_i_2664_, v_sz_2663_);
if (v___x_2673_ == 0)
{
uint8_t v_tag_2674_; 
v_tag_2674_ = 0;
struct lean_results_1 _res = {v_b_2665_, v_tag_2674_};
return _res;
}
else
{
lean_object* v_a_2675_; lean_object* v_fst_2676_; lean_object* v_snd_2677_; lean_object* v___y_2679_; lean_object* v___x_2684_; lean_object* v___x_2685_; lean_object* v___x_2686_; uint8_t v___x_2687_; 
v_a_2675_ = lean_array_uget_borrowed(v_as_2662_, v_i_2664_);
v_fst_2676_ = lean_ctor_get(v_a_2675_, 0);
v_snd_2677_ = lean_ctor_get(v_a_2675_, 1);
v___x_2684_ = lean_box(1);
v___x_2685_ = lean_unsigned_to_nat(0u);
v___x_2686_ = lean_array_get_size(v_snd_2677_);
v___x_2687_ = lean_nat_dec_lt(v___x_2685_, v___x_2686_);
if (v___x_2687_ == 0)
{
v___y_2679_ = v___x_2684_;
goto v___jp_2678_;
}
else
{
size_t v___x_2688_; size_t v___x_2689_; lean_object* v___x_2690_; 
v___x_2688_ = ((size_t)0ULL);
v___x_2689_ = lean_usize_of_nat(v___x_2686_);
v___x_2690_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__4(v_snd_2677_, v___x_2688_, v___x_2689_, v___x_2684_);
v___y_2679_ = v___x_2690_;
goto v___jp_2678_;
}
v___jp_2678_:
{
lean_object* v___y_2680_; uint8_t v___y_2681_; 
lean_inc(v_fst_2676_);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__3(v_fst_2676_, v_b_2665_, v___y_2679_);
v___y_2680_ = _res.v0;
v___y_2681_ = _res.v1;
}
if (v___y_2681_ == 0)
{
lean_object* v_a_2682_; 
v_a_2682_ = lean_ctor_get(v___y_2680_, 0);
lean_inc(v_a_2682_);
lean_dec(v___y_2680_);
v_a_2668_ = v_a_2682_;
goto v___jp_2667_;
}
else
{
uint8_t v_tag_2683_; 
v_tag_2683_ = 1;
struct lean_results_1 _res = {v___y_2680_, v_tag_2683_};
return _res;
}
}
}
v___jp_2667_:
{
size_t v___x_2669_; size_t v___x_2670_; 
v___x_2669_ = ((size_t)1ULL);
v___x_2670_ = lean_usize_add(v_i_2664_, v___x_2669_);
v_i_2664_ = v___x_2670_;
v_b_2665_ = v_a_2668_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__8___boxed(lean_object* v_as_2691_, lean_object* v_sz_2692_, lean_object* v_i_2693_, lean_object* v_b_2694_, lean_object* v___y_2695_){
_start:
{
size_t v_sz_boxed_2696_; size_t v_i_boxed_2697_; lean_object* v_res_2698_; 
v_sz_boxed_2696_ = lean_unbox_usize(v_sz_2692_);
lean_dec(v_sz_2692_);
v_i_boxed_2697_ = lean_unbox_usize(v_i_2693_);
lean_dec(v_i_2693_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__8(v_as_2691_, v_sz_boxed_2696_, v_i_boxed_2697_, v_b_2694_);
v_res_2698_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2698_, 0, _res.v0);
}
lean_dec_ref(v_as_2691_);
return v_res_2698_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__2(lean_object* v_fst_2702_, lean_object* v_val_2703_, lean_object* v_as_2704_, size_t v_sz_2705_, size_t v_i_2706_, lean_object* v_b_2707_){
_start:
{
lean_object* v_a_2710_; uint8_t v_anyUnlocated_2715_; 
v_anyUnlocated_2715_ = lean_usize_dec_lt(v_i_2706_, v_sz_2705_);
if (v_anyUnlocated_2715_ == 0)
{
uint8_t v_tag_2716_; 
lean_dec_ref(v_val_2703_);
lean_dec(v_fst_2702_);
v_tag_2716_ = 0;
struct lean_results_1 _res = {v_b_2707_, v_tag_2716_};
return _res;
}
else
{
lean_object* v_fst_2717_; lean_object* v_snd_2718_; lean_object* v___x_2720_; uint8_t v_isShared_2721_; uint8_t v_isSharedCheck_2756_; 
v_fst_2717_ = lean_ctor_get(v_b_2707_, 0);
v_snd_2718_ = lean_ctor_get(v_b_2707_, 1);
v_isSharedCheck_2756_ = !lean_is_exclusive(v_b_2707_);
if (v_isSharedCheck_2756_ == 0)
{
v___x_2720_ = v_b_2707_;
v_isShared_2721_ = v_isSharedCheck_2756_;
goto v_resetjp_2719_;
}
else
{
lean_inc(v_snd_2718_);
lean_inc(v_fst_2717_);
lean_dec(v_b_2707_);
v___x_2720_ = lean_box(0);
v_isShared_2721_ = v_isSharedCheck_2756_;
goto v_resetjp_2719_;
}
v_resetjp_2719_:
{
lean_object* v_a_2722_; lean_object* v_position_x3f_2723_; 
v_a_2722_ = lean_array_uget(v_as_2704_, v_i_2706_);
v_position_x3f_2723_ = lean_ctor_get(v_a_2722_, 2);
if (!lean_is_scalar(v_position_x3f_2723_))
{
lean_object* v_linter_2741_; lean_object* v___x_2743_; uint8_t v_isShared_2744_; uint8_t v_isSharedCheck_2753_; 
lean_inc_ref(v_position_x3f_2723_);
v_linter_2741_ = lean_ctor_get(v_a_2722_, 0);
v_isSharedCheck_2753_ = !lean_is_exclusive(v_a_2722_);
if (v_isSharedCheck_2753_ == 0)
{
lean_object* v_unused_2754_; lean_object* v_unused_2755_; 
v_unused_2754_ = lean_ctor_get(v_a_2722_, 2);
lean_dec(v_unused_2754_);
v_unused_2755_ = lean_ctor_get(v_a_2722_, 1);
lean_dec(v_unused_2755_);
v___x_2743_ = v_a_2722_;
v_isShared_2744_ = v_isSharedCheck_2753_;
goto v_resetjp_2742_;
}
else
{
lean_inc(v_linter_2741_);
lean_dec(v_a_2722_);
v___x_2743_ = lean_box(0);
v_isShared_2744_ = v_isSharedCheck_2753_;
goto v_resetjp_2742_;
}
v_resetjp_2742_:
{
lean_object* v_val_2745_; lean_object* v___x_2747_; 
v_val_2745_ = lean_ctor_get(v_position_x3f_2723_, 0);
lean_inc(v_val_2745_);
lean_dec_ref_known(v_position_x3f_2723_, 1);
lean_inc_ref(v_val_2703_);
if (v_isShared_2744_ == 0)
{
lean_ctor_set(v___x_2743_, 2, v_linter_2741_);
lean_ctor_set(v___x_2743_, 1, v_val_2745_);
lean_ctor_set(v___x_2743_, 0, v_val_2703_);
v___x_2747_ = v___x_2743_;
goto v_reusejp_2746_;
}
else
{
lean_object* v_reuseFailAlloc_2752_; 
v_reuseFailAlloc_2752_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2752_, 0, v_val_2703_);
lean_ctor_set(v_reuseFailAlloc_2752_, 1, v_val_2745_);
lean_ctor_set(v_reuseFailAlloc_2752_, 2, v_linter_2741_);
v___x_2747_ = v_reuseFailAlloc_2752_;
goto v_reusejp_2746_;
}
v_reusejp_2746_:
{
lean_object* v___x_2748_; lean_object* v___x_2750_; 
v___x_2748_ = lean_array_push(v_fst_2717_, v___x_2747_);
if (v_isShared_2721_ == 0)
{
lean_ctor_set(v___x_2720_, 0, v___x_2748_);
v___x_2750_ = v___x_2720_;
goto v_reusejp_2749_;
}
else
{
lean_object* v_reuseFailAlloc_2751_; 
v_reuseFailAlloc_2751_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2751_, 0, v___x_2748_);
lean_ctor_set(v_reuseFailAlloc_2751_, 1, v_snd_2718_);
v___x_2750_ = v_reuseFailAlloc_2751_;
goto v_reusejp_2749_;
}
v_reusejp_2749_:
{
v_a_2710_ = v___x_2750_;
goto v___jp_2709_;
}
}
}
}
else
{
lean_object* v_linter_2724_; lean_object* v___x_2725_; lean_object* v___x_2726_; lean_object* v___x_2727_; lean_object* v___x_2728_; lean_object* v___x_2729_; lean_object* v___x_2730_; lean_object* v___x_2731_; lean_object* v___x_2732_; lean_object* v___x_2733_; lean_object* v___y_2734_; uint8_t v___y_2735_; 
lean_dec(v_snd_2718_);
v_linter_2724_ = lean_ctor_get(v_a_2722_, 0);
lean_inc(v_linter_2724_);
lean_dec(v_a_2722_);
v___x_2725_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__2___closed__0));
v___x_2726_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_linter_2724_, v_anyUnlocated_2715_);
v___x_2727_ = lean_string_append(v___x_2725_, v___x_2726_);
lean_dec_ref(v___x_2726_);
v___x_2728_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__2___closed__1));
v___x_2729_ = lean_string_append(v___x_2727_, v___x_2728_);
lean_inc(v_fst_2702_);
v___x_2730_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_fst_2702_, v_anyUnlocated_2715_);
v___x_2731_ = lean_string_append(v___x_2729_, v___x_2730_);
lean_dec_ref(v___x_2730_);
v___x_2732_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__2___closed__2));
v___x_2733_ = lean_string_append(v___x_2731_, v___x_2732_);
{
struct lean_results_1 _res = l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17(v___x_2733_);
v___y_2734_ = _res.v0;
v___y_2735_ = _res.v1;
}
if (v___y_2735_ == 0)
{
lean_object* v___x_2736_; lean_object* v___x_2738_; 
lean_dec(v___y_2734_);
v___x_2736_ = lean_box(v_anyUnlocated_2715_);
if (v_isShared_2721_ == 0)
{
lean_ctor_set(v___x_2720_, 1, v___x_2736_);
v___x_2738_ = v___x_2720_;
goto v_reusejp_2737_;
}
else
{
lean_object* v_reuseFailAlloc_2739_; 
v_reuseFailAlloc_2739_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2739_, 0, v_fst_2717_);
lean_ctor_set(v_reuseFailAlloc_2739_, 1, v___x_2736_);
v___x_2738_ = v_reuseFailAlloc_2739_;
goto v_reusejp_2737_;
}
v_reusejp_2737_:
{
v_a_2710_ = v___x_2738_;
goto v___jp_2709_;
}
}
else
{
uint8_t v_tag_2740_; 
lean_del_object(v___x_2720_);
lean_dec(v_fst_2717_);
lean_dec_ref(v_val_2703_);
lean_dec(v_fst_2702_);
v_tag_2740_ = 1;
struct lean_results_1 _res = {v___y_2734_, v_tag_2740_};
return _res;
}
}
}
}
v___jp_2709_:
{
size_t v___x_2711_; size_t v___x_2712_; 
v___x_2711_ = ((size_t)1ULL);
v___x_2712_ = lean_usize_add(v_i_2706_, v___x_2711_);
v_i_2706_ = v___x_2712_;
v_b_2707_ = v_a_2710_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__2___boxed(lean_object* v_fst_2757_, lean_object* v_val_2758_, lean_object* v_as_2759_, lean_object* v_sz_2760_, lean_object* v_i_2761_, lean_object* v_b_2762_, lean_object* v___y_2763_){
_start:
{
size_t v_sz_boxed_2764_; size_t v_i_boxed_2765_; lean_object* v_res_2766_; 
v_sz_boxed_2764_ = lean_unbox_usize(v_sz_2760_);
lean_dec(v_sz_2760_);
v_i_boxed_2765_ = lean_unbox_usize(v_i_2761_);
lean_dec(v_i_2761_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__2(v_fst_2757_, v_val_2758_, v_as_2759_, v_sz_boxed_2764_, v_i_boxed_2765_, v_b_2762_);
v_res_2766_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2766_, 0, _res.v0);
}
lean_dec_ref(v_as_2759_);
return v_res_2766_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__7(lean_object* v_sp_2768_, lean_object* v_as_2769_, size_t v_sz_2770_, size_t v_i_2771_, lean_object* v_b_2772_){
_start:
{
lean_object* v_a_2775_; uint8_t v_anyUnlocated_2780_; 
v_anyUnlocated_2780_ = lean_usize_dec_lt(v_i_2771_, v_sz_2770_);
if (v_anyUnlocated_2780_ == 0)
{
uint8_t v_tag_2781_; 
lean_dec(v_sp_2768_);
v_tag_2781_ = 0;
struct lean_results_1 _res = {v_b_2772_, v_tag_2781_};
return _res;
}
else
{
lean_object* v_a_2782_; lean_object* v_fst_2783_; lean_object* v_snd_2784_; lean_object* v_fst_2785_; lean_object* v_snd_2786_; lean_object* v___x_2788_; uint8_t v_isShared_2789_; uint8_t v_isSharedCheck_2823_; 
v_a_2782_ = lean_array_uget_borrowed(v_as_2769_, v_i_2771_);
v_fst_2783_ = lean_ctor_get(v_a_2782_, 0);
v_snd_2784_ = lean_ctor_get(v_a_2782_, 1);
v_fst_2785_ = lean_ctor_get(v_b_2772_, 0);
v_snd_2786_ = lean_ctor_get(v_b_2772_, 1);
v_isSharedCheck_2823_ = !lean_is_exclusive(v_b_2772_);
if (v_isSharedCheck_2823_ == 0)
{
v___x_2788_ = v_b_2772_;
v_isShared_2789_ = v_isSharedCheck_2823_;
goto v_resetjp_2787_;
}
else
{
lean_inc(v_snd_2786_);
lean_inc(v_fst_2785_);
lean_dec(v_b_2772_);
v___x_2788_ = lean_box(0);
v_isShared_2789_ = v_isSharedCheck_2823_;
goto v_resetjp_2787_;
}
v_resetjp_2787_:
{
lean_object* v___x_2790_; lean_object* v___y_2791_; uint8_t v___y_2792_; 
v___x_2790_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__4));
lean_inc(v_fst_2783_);
lean_inc(v_sp_2768_);
{
struct lean_results_1 _res = l_Lean_SearchPath_findWithExt(v_sp_2768_, v___x_2790_, v_fst_2783_);
v___y_2791_ = _res.v0;
v___y_2792_ = _res.v1;
}
if (v___y_2792_ == 0)
{
if (lean_obj_tag(v___y_2791_) == 1)
{
lean_object* v_val_2793_; lean_object* v___x_2795_; 
v_val_2793_ = lean_ctor_get(v___y_2791_, 0);
lean_inc(v_val_2793_);
lean_dec_ref_known(v___y_2791_, 1);
if (v_isShared_2789_ == 0)
{
v___x_2795_ = v___x_2788_;
goto v_reusejp_2794_;
}
else
{
lean_object* v_reuseFailAlloc_2809_; 
v_reuseFailAlloc_2809_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2809_, 0, v_fst_2785_);
lean_ctor_set(v_reuseFailAlloc_2809_, 1, v_snd_2786_);
v___x_2795_ = v_reuseFailAlloc_2809_;
goto v_reusejp_2794_;
}
v_reusejp_2794_:
{
size_t v_sz_2796_; size_t v___x_2797_; lean_object* v___y_2798_; uint8_t v___y_2799_; 
v_sz_2796_ = lean_array_size(v_snd_2784_);
v___x_2797_ = ((size_t)0ULL);
lean_inc(v_fst_2783_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__2(v_fst_2783_, v_val_2793_, v_snd_2784_, v_sz_2796_, v___x_2797_, v___x_2795_);
v___y_2798_ = _res.v0;
v___y_2799_ = _res.v1;
}
if (v___y_2799_ == 0)
{
lean_object* v_fst_2800_; lean_object* v_snd_2801_; lean_object* v___x_2803_; uint8_t v_isShared_2804_; uint8_t v_isSharedCheck_2808_; 
v_fst_2800_ = lean_ctor_get(v___y_2798_, 0);
v_snd_2801_ = lean_ctor_get(v___y_2798_, 1);
v_isSharedCheck_2808_ = !lean_is_exclusive(v___y_2798_);
if (v_isSharedCheck_2808_ == 0)
{
v___x_2803_ = v___y_2798_;
v_isShared_2804_ = v_isSharedCheck_2808_;
goto v_resetjp_2802_;
}
else
{
lean_inc(v_snd_2801_);
lean_inc(v_fst_2800_);
lean_dec(v___y_2798_);
v___x_2803_ = lean_box(0);
v_isShared_2804_ = v_isSharedCheck_2808_;
goto v_resetjp_2802_;
}
v_resetjp_2802_:
{
lean_object* v___x_2806_; 
if (v_isShared_2804_ == 0)
{
v___x_2806_ = v___x_2803_;
goto v_reusejp_2805_;
}
else
{
lean_object* v_reuseFailAlloc_2807_; 
v_reuseFailAlloc_2807_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2807_, 0, v_fst_2800_);
lean_ctor_set(v_reuseFailAlloc_2807_, 1, v_snd_2801_);
v___x_2806_ = v_reuseFailAlloc_2807_;
goto v_reusejp_2805_;
}
v_reusejp_2805_:
{
v_a_2775_ = v___x_2806_;
goto v___jp_2774_;
}
}
}
else
{
lean_dec(v_sp_2768_);
struct lean_results_1 _res = {v___y_2798_, v___y_2799_};
return _res;
}
}
}
else
{
lean_object* v___x_2810_; lean_object* v___x_2811_; lean_object* v___x_2812_; lean_object* v___x_2813_; lean_object* v___x_2814_; lean_object* v___y_2815_; uint8_t v___y_2816_; 
lean_dec(v___y_2791_);
lean_dec(v_snd_2786_);
v___x_2810_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__5));
lean_inc(v_fst_2783_);
v___x_2811_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_fst_2783_, v_anyUnlocated_2780_);
v___x_2812_ = lean_string_append(v___x_2810_, v___x_2811_);
lean_dec_ref(v___x_2811_);
v___x_2813_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__7___closed__0));
v___x_2814_ = lean_string_append(v___x_2812_, v___x_2813_);
{
struct lean_results_1 _res = l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17(v___x_2814_);
v___y_2815_ = _res.v0;
v___y_2816_ = _res.v1;
}
if (v___y_2816_ == 0)
{
lean_object* v___x_2817_; lean_object* v___x_2819_; 
lean_dec(v___y_2815_);
v___x_2817_ = lean_box(v_anyUnlocated_2780_);
if (v_isShared_2789_ == 0)
{
lean_ctor_set(v___x_2788_, 1, v___x_2817_);
v___x_2819_ = v___x_2788_;
goto v_reusejp_2818_;
}
else
{
lean_object* v_reuseFailAlloc_2820_; 
v_reuseFailAlloc_2820_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2820_, 0, v_fst_2785_);
lean_ctor_set(v_reuseFailAlloc_2820_, 1, v___x_2817_);
v___x_2819_ = v_reuseFailAlloc_2820_;
goto v_reusejp_2818_;
}
v_reusejp_2818_:
{
v_a_2775_ = v___x_2819_;
goto v___jp_2774_;
}
}
else
{
uint8_t v_tag_2821_; 
lean_del_object(v___x_2788_);
lean_dec(v_fst_2785_);
lean_dec(v_sp_2768_);
v_tag_2821_ = 1;
struct lean_results_1 _res = {v___y_2815_, v_tag_2821_};
return _res;
}
}
}
else
{
uint8_t v_tag_2822_; 
lean_del_object(v___x_2788_);
lean_dec(v_snd_2786_);
lean_dec(v_fst_2785_);
lean_dec(v_sp_2768_);
v_tag_2822_ = 1;
struct lean_results_1 _res = {v___y_2791_, v_tag_2822_};
return _res;
}
}
}
v___jp_2774_:
{
size_t v___x_2776_; size_t v___x_2777_; 
v___x_2776_ = ((size_t)1ULL);
v___x_2777_ = lean_usize_add(v_i_2771_, v___x_2776_);
v_i_2771_ = v___x_2777_;
v_b_2772_ = v_a_2775_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__7___boxed(lean_object* v_sp_2824_, lean_object* v_as_2825_, lean_object* v_sz_2826_, lean_object* v_i_2827_, lean_object* v_b_2828_, lean_object* v___y_2829_){
_start:
{
size_t v_sz_boxed_2830_; size_t v_i_boxed_2831_; lean_object* v_res_2832_; 
v_sz_boxed_2830_ = lean_unbox_usize(v_sz_2826_);
lean_dec(v_sz_2826_);
v_i_boxed_2831_ = lean_unbox_usize(v_i_2827_);
lean_dec(v_i_2827_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__7(v_sp_2824_, v_as_2825_, v_sz_boxed_2830_, v_i_boxed_2831_, v_b_2828_);
v_res_2832_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2832_, 0, _res.v0);
}
lean_dec_ref(v_as_2825_);
return v_res_2832_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__5(lean_object* v___y_2833_, lean_object* v_as_2834_, size_t v_sz_2835_, size_t v_i_2836_, lean_object* v_b_2837_){
_start:
{
uint8_t v___x_2839_; 
v___x_2839_ = lean_usize_dec_lt(v_i_2836_, v_sz_2835_);
if (v___x_2839_ == 0)
{
uint8_t v_tag_2840_; 
lean_dec_ref(v___y_2833_);
v_tag_2840_ = 0;
struct lean_results_1 _res = {v_b_2837_, v_tag_2840_};
return _res;
}
else
{
lean_object* v_a_2841_; lean_object* v_message_2842_; lean_object* v_toBaseMessage_2843_; lean_object* v_kind_2844_; lean_object* v___x_2846_; uint8_t v_isShared_2847_; uint8_t v_isSharedCheck_2875_; 
v_a_2841_ = lean_array_uget_borrowed(v_as_2834_, v_i_2836_);
v_message_2842_ = lean_ctor_get(v_a_2841_, 1);
lean_inc_ref(v_message_2842_);
v_toBaseMessage_2843_ = lean_ctor_get(v_message_2842_, 0);
v_kind_2844_ = lean_ctor_get(v_message_2842_, 1);
v_isSharedCheck_2875_ = !lean_is_exclusive(v_message_2842_);
if (v_isSharedCheck_2875_ == 0)
{
v___x_2846_ = v_message_2842_;
v_isShared_2847_ = v_isSharedCheck_2875_;
goto v_resetjp_2845_;
}
else
{
lean_inc(v_kind_2844_);
lean_inc(v_toBaseMessage_2843_);
lean_dec(v_message_2842_);
v___x_2846_ = lean_box(0);
v_isShared_2847_ = v_isSharedCheck_2875_;
goto v_resetjp_2845_;
}
v_resetjp_2845_:
{
lean_object* v_pos_2848_; lean_object* v_endPos_2849_; uint8_t v_keepFullRange_2850_; uint8_t v_severity_2851_; uint8_t v_isSilent_2852_; lean_object* v_caption_2853_; lean_object* v_data_2854_; lean_object* v___x_2856_; uint8_t v_isShared_2857_; uint8_t v_isSharedCheck_2873_; 
v_pos_2848_ = lean_ctor_get(v_toBaseMessage_2843_, 1);
v_endPos_2849_ = lean_ctor_get(v_toBaseMessage_2843_, 2);
v_keepFullRange_2850_ = lean_ctor_get_uint8(v_toBaseMessage_2843_, sizeof(void*)*5);
v_severity_2851_ = lean_ctor_get_uint8(v_toBaseMessage_2843_, sizeof(void*)*5 + 1);
v_isSilent_2852_ = lean_ctor_get_uint8(v_toBaseMessage_2843_, sizeof(void*)*5 + 2);
v_caption_2853_ = lean_ctor_get(v_toBaseMessage_2843_, 3);
v_data_2854_ = lean_ctor_get(v_toBaseMessage_2843_, 4);
v_isSharedCheck_2873_ = !lean_is_exclusive(v_toBaseMessage_2843_);
if (v_isSharedCheck_2873_ == 0)
{
lean_object* v_unused_2874_; 
v_unused_2874_ = lean_ctor_get(v_toBaseMessage_2843_, 0);
lean_dec(v_unused_2874_);
v___x_2856_ = v_toBaseMessage_2843_;
v_isShared_2857_ = v_isSharedCheck_2873_;
goto v_resetjp_2855_;
}
else
{
lean_inc(v_data_2854_);
lean_inc(v_caption_2853_);
lean_inc(v_endPos_2849_);
lean_inc(v_pos_2848_);
lean_dec(v_toBaseMessage_2843_);
v___x_2856_ = lean_box(0);
v_isShared_2857_ = v_isSharedCheck_2873_;
goto v_resetjp_2855_;
}
v_resetjp_2855_:
{
lean_object* v___x_2858_; lean_object* v___x_2860_; 
v___x_2858_ = lean_box(0);
lean_inc_ref(v___y_2833_);
if (v_isShared_2857_ == 0)
{
lean_ctor_set(v___x_2856_, 0, v___y_2833_);
v___x_2860_ = v___x_2856_;
goto v_reusejp_2859_;
}
else
{
lean_object* v_reuseFailAlloc_2872_; 
v_reuseFailAlloc_2872_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v_reuseFailAlloc_2872_, 0, v___y_2833_);
lean_ctor_set(v_reuseFailAlloc_2872_, 1, v_pos_2848_);
lean_ctor_set(v_reuseFailAlloc_2872_, 2, v_endPos_2849_);
lean_ctor_set(v_reuseFailAlloc_2872_, 3, v_caption_2853_);
lean_ctor_set(v_reuseFailAlloc_2872_, 4, v_data_2854_);
lean_ctor_set_uint8(v_reuseFailAlloc_2872_, sizeof(void*)*5, v_keepFullRange_2850_);
lean_ctor_set_uint8(v_reuseFailAlloc_2872_, sizeof(void*)*5 + 1, v_severity_2851_);
lean_ctor_set_uint8(v_reuseFailAlloc_2872_, sizeof(void*)*5 + 2, v_isSilent_2852_);
v___x_2860_ = v_reuseFailAlloc_2872_;
goto v_reusejp_2859_;
}
v_reusejp_2859_:
{
lean_object* v___x_2862_; 
if (v_isShared_2847_ == 0)
{
lean_ctor_set(v___x_2846_, 0, v___x_2860_);
v___x_2862_ = v___x_2846_;
goto v_reusejp_2861_;
}
else
{
lean_object* v_reuseFailAlloc_2871_; 
v_reuseFailAlloc_2871_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2871_, 0, v___x_2860_);
lean_ctor_set(v_reuseFailAlloc_2871_, 1, v_kind_2844_);
v___x_2862_ = v_reuseFailAlloc_2871_;
goto v_reusejp_2861_;
}
v_reusejp_2861_:
{
uint8_t v___x_2863_; lean_object* v___x_2864_; lean_object* v___y_2865_; uint8_t v___y_2866_; 
v___x_2863_ = 0;
v___x_2864_ = l_Lean_SerialMessage_toString(v___x_2862_, v___x_2863_);
{
struct lean_results_1 _res = l_IO_print___at___00IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13_spec__22(v___x_2864_);
v___y_2865_ = _res.v0;
v___y_2866_ = _res.v1;
}
if (v___y_2866_ == 0)
{
size_t v___x_2867_; size_t v___x_2868_; 
lean_dec(v___y_2865_);
v___x_2867_ = ((size_t)1ULL);
v___x_2868_ = lean_usize_add(v_i_2836_, v___x_2867_);
v_i_2836_ = v___x_2868_;
v_b_2837_ = v___x_2858_;
goto _start;
}
else
{
lean_dec_ref(v___y_2833_);
struct lean_results_1 _res = {v___y_2865_, v___y_2866_};
return _res;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__5___boxed(lean_object* v___y_2876_, lean_object* v_as_2877_, lean_object* v_sz_2878_, lean_object* v_i_2879_, lean_object* v_b_2880_, lean_object* v___y_2881_){
_start:
{
size_t v_sz_boxed_2882_; size_t v_i_boxed_2883_; lean_object* v_res_2884_; 
v_sz_boxed_2882_ = lean_unbox_usize(v_sz_2878_);
lean_dec(v_sz_2878_);
v_i_boxed_2883_ = lean_unbox_usize(v_i_2879_);
lean_dec(v_i_2879_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__5(v___y_2876_, v_as_2877_, v_sz_boxed_2882_, v_i_boxed_2883_, v_b_2880_);
v_res_2884_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2884_, 0, _res.v0);
}
lean_dec_ref(v_as_2877_);
return v_res_2884_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__6(lean_object* v_sp_2887_, lean_object* v_as_2888_, size_t v_sz_2889_, size_t v_i_2890_, lean_object* v_b_2891_){
_start:
{
uint8_t v___x_2893_; 
v___x_2893_ = lean_usize_dec_lt(v_i_2890_, v_sz_2889_);
if (v___x_2893_ == 0)
{
uint8_t v_tag_2894_; 
lean_dec(v_sp_2887_);
v_tag_2894_ = 0;
struct lean_results_1 _res = {v_b_2891_, v_tag_2894_};
return _res;
}
else
{
lean_object* v_a_2895_; lean_object* v_fst_2896_; lean_object* v_snd_2897_; lean_object* v___x_2898_; lean_object* v___x_2899_; lean_object* v___x_2900_; lean_object* v___x_2901_; lean_object* v___x_2902_; lean_object* v___x_2903_; lean_object* v___y_2904_; uint8_t v___y_2905_; 
v_a_2895_ = lean_array_uget_borrowed(v_as_2888_, v_i_2890_);
v_fst_2896_ = lean_ctor_get(v_a_2895_, 0);
v_snd_2897_ = lean_ctor_get(v_a_2895_, 1);
v___x_2898_ = lean_box(0);
v___x_2899_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__6___closed__0));
lean_inc(v_fst_2896_);
v___x_2900_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_fst_2896_, v___x_2893_);
v___x_2901_ = lean_string_append(v___x_2899_, v___x_2900_);
v___x_2902_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__6___closed__1));
v___x_2903_ = lean_string_append(v___x_2901_, v___x_2902_);
{
struct lean_results_1 _res = l_IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13(v___x_2903_);
v___y_2904_ = _res.v0;
v___y_2905_ = _res.v1;
}
if (v___y_2905_ == 0)
{
lean_object* v___x_2906_; lean_object* v___y_2907_; uint8_t v___y_2908_; 
lean_dec(v___y_2904_);
v___x_2906_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__4));
lean_inc(v_fst_2896_);
lean_inc(v_sp_2887_);
{
struct lean_results_1 _res = l_Lean_SearchPath_findWithExt(v_sp_2887_, v___x_2906_, v_fst_2896_);
v___y_2907_ = _res.v0;
v___y_2908_ = _res.v1;
}
if (v___y_2908_ == 0)
{
lean_object* v___y_2910_; 
if (!lean_is_scalar(v___y_2907_))
{
lean_object* v_val_2919_; 
lean_dec_ref(v___x_2900_);
v_val_2919_ = lean_ctor_get(v___y_2907_, 0);
lean_inc(v_val_2919_);
lean_dec_ref_known(v___y_2907_, 1);
v___y_2910_ = v_val_2919_;
goto v___jp_2909_;
}
else
{
v___y_2910_ = v___x_2900_;
goto v___jp_2909_;
}
v___jp_2909_:
{
size_t v_sz_2911_; size_t v___x_2912_; lean_object* v___y_2913_; uint8_t v___y_2914_; 
v_sz_2911_ = lean_array_size(v_snd_2897_);
v___x_2912_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__5(v___y_2910_, v_snd_2897_, v_sz_2911_, v___x_2912_, v___x_2898_);
v___y_2913_ = _res.v0;
v___y_2914_ = _res.v1;
}
if (v___y_2914_ == 0)
{
size_t v___x_2915_; size_t v___x_2916_; 
lean_dec(v___y_2913_);
v___x_2915_ = ((size_t)1ULL);
v___x_2916_ = lean_usize_add(v_i_2890_, v___x_2915_);
v_i_2890_ = v___x_2916_;
v_b_2891_ = v___x_2898_;
goto _start;
}
else
{
lean_dec(v_sp_2887_);
struct lean_results_1 _res = {v___y_2913_, v___y_2914_};
return _res;
}
}
}
else
{
uint8_t v_tag_2920_; 
lean_dec_ref(v___x_2900_);
lean_dec(v_sp_2887_);
v_tag_2920_ = 1;
struct lean_results_1 _res = {v___y_2907_, v_tag_2920_};
return _res;
}
}
else
{
lean_dec_ref(v___x_2900_);
lean_dec(v_sp_2887_);
struct lean_results_1 _res = {v___y_2904_, v___y_2905_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__6___boxed(lean_object* v_sp_2921_, lean_object* v_as_2922_, lean_object* v_sz_2923_, lean_object* v_i_2924_, lean_object* v_b_2925_, lean_object* v___y_2926_){
_start:
{
size_t v_sz_boxed_2927_; size_t v_i_boxed_2928_; lean_object* v_res_2929_; 
v_sz_boxed_2927_ = lean_unbox_usize(v_sz_2923_);
lean_dec(v_sz_2923_);
v_i_boxed_2928_ = lean_unbox_usize(v_i_2924_);
lean_dec(v_i_2924_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__6(v_sp_2921_, v_as_2922_, v_sz_boxed_2927_, v_i_boxed_2928_, v_b_2925_);
v_res_2929_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2929_, 0, _res.v0);
}
lean_dec_ref(v_as_2922_);
return v_res_2929_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters(lean_object* v_args_2934_, lean_object* v_linterOpts_2935_, lean_object* v_sp_2936_, lean_object* v_env_2937_, lean_object* v_mod_2938_){
_start:
{
uint8_t v_lintOnly_2940_; uint8_t v_mode_2941_; lean_object* v___y_2943_; uint8_t v___y_2944_; lean_object* v___y_2973_; lean_object* v___x_2979_; lean_object* v_textGroups_2980_; 
v_lintOnly_2940_ = lean_ctor_get_uint8(v_args_2934_, sizeof(void*)*4);
v_mode_2941_ = lean_ctor_get_uint8(v_args_2934_, sizeof(void*)*4 + 1);
v___x_2979_ = l_Lean_Name_getRoot(v_mod_2938_);
v_textGroups_2980_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectTextLints(v_env_2937_, v___x_2979_);
lean_dec(v___x_2979_);
if (v_lintOnly_2940_ == 0)
{
v___y_2973_ = v_textGroups_2980_;
goto v___jp_2972_;
}
else
{
lean_object* v___x_2981_; lean_object* v___x_2982_; lean_object* v___x_2983_; 
v___x_2981_ = lean_unsigned_to_nat(0u);
v___x_2982_ = lean_array_get_size(v_textGroups_2980_);
v___x_2983_ = l_Array_filterMapM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__9(v_linterOpts_2935_, v_textGroups_2980_, v___x_2981_, v___x_2982_);
lean_dec_ref(v_textGroups_2980_);
v___y_2973_ = v___x_2983_;
goto v___jp_2972_;
}
v___jp_2942_:
{
switch(v_mode_2941_)
{
case 0:
{
lean_object* v___x_2945_; size_t v_sz_2946_; size_t v___x_2947_; lean_object* v___y_2948_; uint8_t v___y_2949_; 
v___x_2945_ = lean_box(0);
v_sz_2946_ = lean_array_size(v___y_2943_);
v___x_2947_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__6(v_sp_2936_, v___y_2943_, v_sz_2946_, v___x_2947_, v___x_2945_);
v___y_2948_ = _res.v0;
v___y_2949_ = _res.v1;
}
lean_dec_ref(v___y_2943_);
if (v___y_2949_ == 0)
{
lean_object* v___x_2950_; uint8_t v_tag_2951_; 
lean_dec(v___y_2948_);
v___x_2950_ = lean_alloc_ctor(0, 0, 1);
lean_ctor_set_uint8(v___x_2950_, 0, v___y_2944_);
v_tag_2951_ = 0;
struct lean_results_1 _res = {v___x_2950_, v_tag_2951_};
return _res;
}
else
{
uint8_t v_tag_2952_; 
v_tag_2952_ = 1;
struct lean_results_1 _res = {v___y_2948_, v_tag_2952_};
return _res;
}
}
case 1:
{
lean_object* v___x_2953_; size_t v_sz_2954_; size_t v___x_2955_; lean_object* v___y_2956_; uint8_t v___y_2957_; 
v___x_2953_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters___closed__0));
v_sz_2954_ = lean_array_size(v___y_2943_);
v___x_2955_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__7(v_sp_2936_, v___y_2943_, v_sz_2954_, v___x_2955_, v___x_2953_);
v___y_2956_ = _res.v0;
v___y_2957_ = _res.v1;
}
lean_dec_ref(v___y_2943_);
if (v___y_2957_ == 0)
{
lean_object* v_fst_2958_; lean_object* v_snd_2959_; lean_object* v___x_2960_; uint8_t v___x_2961_; uint8_t v_tag_2962_; 
v_fst_2958_ = lean_ctor_get(v___y_2956_, 0);
lean_inc(v_fst_2958_);
v_snd_2959_ = lean_ctor_get(v___y_2956_, 1);
lean_inc(v_snd_2959_);
lean_dec(v___y_2956_);
v___x_2960_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v___x_2960_, 0, v_fst_2958_);
v___x_2961_ = lean_unbox(v_snd_2959_);
lean_dec(v_snd_2959_);
lean_ctor_set_uint8(v___x_2960_, sizeof(void*)*1, v___x_2961_);
v_tag_2962_ = 0;
struct lean_results_1 _res = {v___x_2960_, v_tag_2962_};
return _res;
}
else
{
uint8_t v_tag_2963_; 
v_tag_2963_ = 1;
struct lean_results_1 _res = {v___y_2956_, v_tag_2963_};
return _res;
}
}
case 2:
{
lean_object* v_codeQualityEntries_2964_; size_t v_sz_2965_; size_t v___x_2966_; lean_object* v___y_2967_; uint8_t v___y_2968_; 
lean_dec(v_sp_2936_);
v_codeQualityEntries_2964_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectRecordedCodeQuality___closed__0));
v_sz_2965_ = lean_array_size(v___y_2943_);
v___x_2966_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__8(v___y_2943_, v_sz_2965_, v___x_2966_, v_codeQualityEntries_2964_);
v___y_2967_ = _res.v0;
v___y_2968_ = _res.v1;
}
lean_dec_ref(v___y_2943_);
if (v___y_2968_ == 0)
{
lean_object* v___x_2969_; uint8_t v_tag_2970_; 
v___x_2969_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2969_, 0, v___y_2967_);
v_tag_2970_ = 0;
struct lean_results_1 _res = {v___x_2969_, v_tag_2970_};
return _res;
}
else
{
uint8_t v_tag_2971_; 
v_tag_2971_ = 1;
struct lean_results_1 _res = {v___y_2967_, v_tag_2971_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
v___jp_2972_:
{
lean_object* v___x_2974_; lean_object* v___x_2975_; uint8_t v___x_2976_; 
v___x_2974_ = lean_array_get_size(v___y_2973_);
v___x_2975_ = lean_unsigned_to_nat(0u);
v___x_2976_ = lean_nat_dec_eq(v___x_2974_, v___x_2975_);
if (v___x_2976_ == 0)
{
uint8_t v___x_2977_; 
v___x_2977_ = 1;
v___y_2943_ = v___y_2973_;
v___y_2944_ = v___x_2977_;
goto v___jp_2942_;
}
else
{
uint8_t v___x_2978_; 
v___x_2978_ = 0;
v___y_2943_ = v___y_2973_;
v___y_2944_ = v___x_2978_;
goto v___jp_2942_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters___boxed(lean_object* v_args_2984_, lean_object* v_linterOpts_2985_, lean_object* v_sp_2986_, lean_object* v_env_2987_, lean_object* v_mod_2988_, lean_object* v_a_2989_){
_start:
{
lean_object* v_res_2990_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters(v_args_2984_, v_linterOpts_2985_, v_sp_2986_, v_env_2987_, v_mod_2988_);
v_res_2990_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2990_, 0, _res.v0);
}
lean_dec(v_mod_2988_);
lean_dec_ref(v_env_2987_);
lean_dec_ref(v_linterOpts_2985_);
lean_dec_ref(v_args_2984_);
return v_res_2990_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__0(lean_object* v_00_u03b4_2991_, lean_object* v_t_2992_, lean_object* v_k_2993_, lean_object* v_fallback_2994_){
_start:
{
lean_object* v___x_2995_; 
v___x_2995_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__0___redArg(v_t_2992_, v_k_2993_, v_fallback_2994_);
return v___x_2995_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__0___boxed(lean_object* v_00_u03b4_2996_, lean_object* v_t_2997_, lean_object* v_k_2998_, lean_object* v_fallback_2999_){
_start:
{
lean_object* v_res_3000_; 
v_res_3000_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__0(v_00_u03b4_2996_, v_t_2997_, v_k_2998_, v_fallback_2999_);
lean_dec(v_fallback_2999_);
lean_dec(v_k_2998_);
lean_dec(v_t_2997_);
return v_res_3000_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___lam__0(uint8_t v___y_3001_, lean_object* v_____r_3002_, lean_object* v___y_3003_, lean_object* v___y_3004_){
_start:
{
lean_object* v___x_3006_; uint8_t v_tag_3007_; 
v___x_3006_ = lean_alloc_ctor(0, 0, 1);
lean_ctor_set_uint8(v___x_3006_, 0, v___y_3001_);
v_tag_3007_ = 0;
struct lean_results_1 _res = {v___x_3006_, v_tag_3007_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___lam__0___boxed(lean_object* v___y_3008_, lean_object* v_____r_3009_, lean_object* v___y_3010_, lean_object* v___y_3011_, lean_object* v___y_3012_){
_start:
{
uint8_t v___y_14618__boxed_3013_; lean_object* v_res_3014_; 
v___y_14618__boxed_3013_ = lean_unbox(v___y_3008_);
{
struct lean_results_1 _res = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___lam__0(v___y_14618__boxed_3013_, v_____r_3009_, v___y_3010_, v___y_3011_);
v_res_3014_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3014_, 0, _res.v0);
}
lean_dec(v___y_3011_);
lean_dec_ref(v___y_3010_);
return v_res_3014_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__0(void){
_start:
{
lean_object* v___x_3015_; lean_object* v___x_3016_; 
v___x_3015_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__15, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__15_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__15);
v___x_3016_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3016_, 0, v___x_3015_);
return v___x_3016_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__1(void){
_start:
{
lean_object* v___x_3017_; lean_object* v___x_3018_; lean_object* v___x_3019_; 
v___x_3017_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__0);
v___x_3018_ = lean_unsigned_to_nat(0u);
v___x_3019_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_3019_, 0, v___x_3018_);
lean_ctor_set(v___x_3019_, 1, v___x_3018_);
lean_ctor_set(v___x_3019_, 2, v___x_3018_);
lean_ctor_set(v___x_3019_, 3, v___x_3018_);
lean_ctor_set(v___x_3019_, 4, v___x_3017_);
lean_ctor_set(v___x_3019_, 5, v___x_3017_);
lean_ctor_set(v___x_3019_, 6, v___x_3017_);
lean_ctor_set(v___x_3019_, 7, v___x_3017_);
lean_ctor_set(v___x_3019_, 8, v___x_3017_);
lean_ctor_set(v___x_3019_, 9, v___x_3017_);
lean_ctor_set(v___x_3019_, 10, v___x_3017_);
return v___x_3019_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__2(void){
_start:
{
lean_object* v___x_3020_; lean_object* v___x_3021_; lean_object* v___x_3022_; 
v___x_3020_ = lean_unsigned_to_nat(32u);
v___x_3021_ = lean_mk_empty_array_with_capacity(v___x_3020_);
v___x_3022_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3022_, 0, v___x_3021_);
return v___x_3022_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__3(void){
_start:
{
size_t v___x_3023_; lean_object* v___x_3024_; lean_object* v___x_3025_; lean_object* v___x_3026_; lean_object* v___x_3027_; lean_object* v___x_3028_; 
v___x_3023_ = ((size_t)5ULL);
v___x_3024_ = lean_unsigned_to_nat(0u);
v___x_3025_ = lean_unsigned_to_nat(32u);
v___x_3026_ = lean_mk_empty_array_with_capacity(v___x_3025_);
v___x_3027_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__2);
v___x_3028_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_3028_, 0, v___x_3027_);
lean_ctor_set(v___x_3028_, 1, v___x_3026_);
lean_ctor_set(v___x_3028_, 2, v___x_3024_);
lean_ctor_set(v___x_3028_, 3, v___x_3024_);
lean_ctor_set_usize(v___x_3028_, 4, v___x_3023_);
return v___x_3028_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__4(void){
_start:
{
lean_object* v___x_3029_; lean_object* v___x_3030_; lean_object* v___x_3031_; lean_object* v___x_3032_; 
v___x_3029_ = lean_box(1);
v___x_3030_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__3);
v___x_3031_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__0);
v___x_3032_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3032_, 0, v___x_3031_);
lean_ctor_set(v___x_3032_, 1, v___x_3030_);
lean_ctor_set(v___x_3032_, 2, v___x_3029_);
return v___x_3032_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18(lean_object* v_msgData_3033_, lean_object* v___y_3034_, lean_object* v___y_3035_){
_start:
{
lean_object* v___x_3037_; lean_object* v_toCold_3038_; lean_object* v_env_3039_; lean_object* v_options_3040_; uint8_t v___x_3041_; lean_object* v_env_3042_; lean_object* v___x_3043_; lean_object* v___x_3044_; lean_object* v___x_3045_; lean_object* v___x_3046_; uint8_t v_tag_3047_; 
v___x_3037_ = lean_st_ref_get(v___y_3035_);
v_toCold_3038_ = lean_ctor_get(v___y_3034_, 0);
v_env_3039_ = lean_ctor_get(v___x_3037_, 0);
lean_inc_ref(v_env_3039_);
lean_dec(v___x_3037_);
v_options_3040_ = lean_ctor_get(v_toCold_3038_, 2);
v___x_3041_ = 0;
v_env_3042_ = l_Lean_Environment_setRecordingDeps(v_env_3039_, v___x_3041_);
v___x_3043_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__1);
v___x_3044_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__4);
lean_inc_ref(v_options_3040_);
v___x_3045_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3045_, 0, v_env_3042_);
lean_ctor_set(v___x_3045_, 1, v___x_3043_);
lean_ctor_set(v___x_3045_, 2, v___x_3044_);
lean_ctor_set(v___x_3045_, 3, v_options_3040_);
v___x_3046_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3046_, 0, v___x_3045_);
lean_ctor_set(v___x_3046_, 1, v_msgData_3033_);
v_tag_3047_ = 0;
struct lean_results_1 _res = {v___x_3046_, v_tag_3047_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___boxed(lean_object* v_msgData_3048_, lean_object* v___y_3049_, lean_object* v___y_3050_, lean_object* v___y_3051_){
_start:
{
lean_object* v_res_3052_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18(v_msgData_3048_, v___y_3049_, v___y_3050_);
v_res_3052_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3052_, 0, _res.v0);
}
lean_dec(v___y_3050_);
lean_dec_ref(v___y_3049_);
return v_res_3052_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17___redArg(lean_object* v_msg_3053_, lean_object* v___y_3054_, lean_object* v___y_3055_){
_start:
{
lean_object* v_ref_3057_; lean_object* v___y_3058_; uint8_t v___y_3059_; lean_object* v___x_3060_; uint8_t v_tag_3061_; 
v_ref_3057_ = lean_ctor_get(v___y_3054_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18(v_msg_3053_, v___y_3054_, v___y_3055_);
v___y_3058_ = _res.v0;
v___y_3059_ = _res.v1;
}
lean_inc(v_ref_3057_);
v___x_3060_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3060_, 0, v_ref_3057_);
lean_ctor_set(v___x_3060_, 1, v___y_3058_);
v_tag_3061_ = 1;
struct lean_results_1 _res = {v___x_3060_, v_tag_3061_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17___redArg___boxed(lean_object* v_msg_3062_, lean_object* v___y_3063_, lean_object* v___y_3064_, lean_object* v___y_3065_){
_start:
{
lean_object* v_res_3066_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17___redArg(v_msg_3062_, v___y_3063_, v___y_3064_);
v_res_3066_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3066_, 0, _res.v0);
}
lean_dec(v___y_3064_);
lean_dec_ref(v___y_3063_);
return v_res_3066_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15___redArg(lean_object* v_ref_3067_, lean_object* v_msg_3068_, lean_object* v___y_3069_, lean_object* v___y_3070_){
_start:
{
lean_object* v_toCold_3072_; lean_object* v_currRecDepth_3073_; lean_object* v_ref_3074_; uint16_t v_optionFlags_3075_; uint8_t v_suppressElabErrors_3076_; uint8_t v_checkDeprecated_3077_; uint8_t v_isRecordingDeps_3078_; lean_object* v_ref_3079_; lean_object* v___x_3080_; lean_object* v___y_3081_; uint8_t v___y_3082_; 
v_toCold_3072_ = lean_ctor_get(v___y_3069_, 0);
v_currRecDepth_3073_ = lean_ctor_get(v___y_3069_, 1);
v_ref_3074_ = lean_ctor_get(v___y_3069_, 2);
v_optionFlags_3075_ = lean_ctor_get_uint16(v___y_3069_, sizeof(void*)*3);
v_suppressElabErrors_3076_ = lean_ctor_get_uint8(v___y_3069_, sizeof(void*)*3 + 2);
v_checkDeprecated_3077_ = lean_ctor_get_uint8(v___y_3069_, sizeof(void*)*3 + 3);
v_isRecordingDeps_3078_ = lean_ctor_get_uint8(v___y_3069_, sizeof(void*)*3 + 4);
v_ref_3079_ = l_Lean_replaceRef(v_ref_3067_, v_ref_3074_);
lean_inc(v_currRecDepth_3073_);
lean_inc_ref(v_toCold_3072_);
v___x_3080_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3080_, 0, v_toCold_3072_);
lean_ctor_set(v___x_3080_, 1, v_currRecDepth_3073_);
lean_ctor_set(v___x_3080_, 2, v_ref_3079_);
lean_ctor_set_uint16(v___x_3080_, sizeof(void*)*3, v_optionFlags_3075_);
lean_ctor_set_uint8(v___x_3080_, sizeof(void*)*3 + 2, v_suppressElabErrors_3076_);
lean_ctor_set_uint8(v___x_3080_, sizeof(void*)*3 + 3, v_checkDeprecated_3077_);
lean_ctor_set_uint8(v___x_3080_, sizeof(void*)*3 + 4, v_isRecordingDeps_3078_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17___redArg(v_msg_3068_, v___x_3080_, v___y_3070_);
v___y_3081_ = _res.v0;
v___y_3082_ = _res.v1;
}
lean_dec_ref_known(v___x_3080_, 3);
struct lean_results_1 _res = {v___y_3081_, v___y_3082_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15___redArg___boxed(lean_object* v_ref_3083_, lean_object* v_msg_3084_, lean_object* v___y_3085_, lean_object* v___y_3086_, lean_object* v___y_3087_){
_start:
{
lean_object* v_res_3088_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15___redArg(v_ref_3083_, v_msg_3084_, v___y_3085_, v___y_3086_);
v_res_3088_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3088_, 0, _res.v0);
}
lean_dec(v___y_3086_);
lean_dec_ref(v___y_3085_);
lean_dec(v_ref_3083_);
return v_res_3088_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__1(void){
_start:
{
lean_object* v___x_3090_; lean_object* v___x_3091_; 
v___x_3090_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__0));
v___x_3091_ = l_Lean_stringToMessageData(v___x_3090_);
return v___x_3091_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__3(void){
_start:
{
lean_object* v___x_3093_; lean_object* v___x_3094_; 
v___x_3093_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__2));
v___x_3094_ = l_Lean_stringToMessageData(v___x_3093_);
return v___x_3094_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__5(void){
_start:
{
lean_object* v___x_3096_; lean_object* v___x_3097_; 
v___x_3096_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__4));
v___x_3097_ = l_Lean_stringToMessageData(v___x_3096_);
return v___x_3097_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__7(void){
_start:
{
lean_object* v___x_3099_; lean_object* v___x_3100_; 
v___x_3099_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__6));
v___x_3100_ = l_Lean_stringToMessageData(v___x_3099_);
return v___x_3100_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__9(void){
_start:
{
lean_object* v___x_3102_; lean_object* v___x_3103_; 
v___x_3102_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__8));
v___x_3103_ = l_Lean_stringToMessageData(v___x_3102_);
return v___x_3103_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__11(void){
_start:
{
lean_object* v___x_3105_; lean_object* v___x_3106_; 
v___x_3105_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__10));
v___x_3106_ = l_Lean_stringToMessageData(v___x_3105_);
return v___x_3106_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__13(void){
_start:
{
lean_object* v___x_3108_; lean_object* v___x_3109_; 
v___x_3108_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__12));
v___x_3109_ = l_Lean_stringToMessageData(v___x_3108_);
return v___x_3109_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__15(void){
_start:
{
lean_object* v___x_3111_; lean_object* v___x_3112_; 
v___x_3111_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__14));
v___x_3112_ = l_Lean_stringToMessageData(v___x_3111_);
return v___x_3112_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__17(void){
_start:
{
lean_object* v___x_3114_; lean_object* v___x_3115_; 
v___x_3114_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__16));
v___x_3115_ = l_Lean_stringToMessageData(v___x_3114_);
return v___x_3115_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__19(void){
_start:
{
lean_object* v___x_3117_; lean_object* v___x_3118_; 
v___x_3117_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__18));
v___x_3118_ = l_Lean_stringToMessageData(v___x_3117_);
return v___x_3118_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__21(void){
_start:
{
lean_object* v___x_3120_; lean_object* v___x_3121_; 
v___x_3120_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__20));
v___x_3121_ = l_Lean_stringToMessageData(v___x_3120_);
return v___x_3121_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg(lean_object* v_msg_3122_, lean_object* v_declHint_3123_, lean_object* v___y_3124_){
_start:
{
lean_object* v___x_3126_; lean_object* v___x_3127_; lean_object* v_env_3128_; uint8_t v___x_3129_; 
v___x_3126_ = lean_box(0);
v___x_3127_ = lean_st_ref_get(v___y_3124_);
v_env_3128_ = lean_ctor_get(v___x_3127_, 0);
lean_inc_ref(v_env_3128_);
lean_dec(v___x_3127_);
v___x_3129_ = l_Lean_Name_isAnonymous(v_declHint_3123_);
if (v___x_3129_ == 0)
{
uint8_t v_isExporting_3130_; 
v_isExporting_3130_ = lean_ctor_get_uint8(v_env_3128_, sizeof(void*)*13);
if (v_isExporting_3130_ == 0)
{
uint8_t v_tag_3131_; 
lean_dec_ref(v_env_3128_);
lean_dec(v_declHint_3123_);
v_tag_3131_ = 0;
struct lean_results_1 _res = {v_msg_3122_, v_tag_3131_};
return _res;
}
else
{
lean_object* v___x_3132_; uint8_t v___x_3133_; 
lean_inc_ref(v_env_3128_);
v___x_3132_ = l_Lean_Environment_setExporting(v_env_3128_, v___x_3129_);
v___x_3133_ = l_Lean_Environment_contains(v___x_3132_, v_declHint_3123_, v_isExporting_3130_);
if (v___x_3133_ == 0)
{
uint8_t v_tag_3134_; 
lean_dec_ref(v___x_3132_);
lean_dec_ref(v_env_3128_);
lean_dec(v_declHint_3123_);
v_tag_3134_ = 0;
struct lean_results_1 _res = {v_msg_3122_, v_tag_3134_};
return _res;
}
else
{
lean_object* v___x_3135_; lean_object* v___x_3136_; lean_object* v___x_3137_; lean_object* v___x_3138_; lean_object* v___x_3139_; lean_object* v_c_3140_; lean_object* v___x_3141_; 
v___x_3135_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__1);
v___x_3136_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__4);
v___x_3137_ = l_Lean_Options_empty;
lean_inc_ref(v___x_3132_);
v___x_3138_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3138_, 0, v___x_3132_);
lean_ctor_set(v___x_3138_, 1, v___x_3135_);
lean_ctor_set(v___x_3138_, 2, v___x_3136_);
lean_ctor_set(v___x_3138_, 3, v___x_3137_);
lean_inc(v_declHint_3123_);
v___x_3139_ = l_Lean_MessageData_ofConstName(v_declHint_3123_, v___x_3129_);
v_c_3140_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_3140_, 0, v___x_3138_);
lean_ctor_set(v_c_3140_, 1, v___x_3139_);
v___x_3141_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_3132_, v_declHint_3123_);
lean_dec_ref(v___x_3132_);
if (!lean_is_scalar(v___x_3141_))
{
lean_object* v_val_3149_; lean_object* v___x_3150_; lean_object* v_modules_3151_; lean_object* v_moduleNames_3152_; lean_object* v_mod_3153_; uint8_t v___x_3166_; 
v_val_3149_ = lean_ctor_get(v___x_3141_, 0);
lean_inc(v_val_3149_);
lean_dec_ref_known(v___x_3141_, 1);
v___x_3150_ = l_Lean_Environment_header(v_env_3128_);
lean_dec_ref(v_env_3128_);
v_modules_3151_ = lean_ctor_get(v___x_3150_, 3);
lean_inc_ref(v_modules_3151_);
v_moduleNames_3152_ = lean_ctor_get(v___x_3150_, 4);
lean_inc_ref(v_moduleNames_3152_);
lean_dec_ref(v___x_3150_);
v_mod_3153_ = lean_array_get(v___x_3126_, v_moduleNames_3152_, v_val_3149_);
lean_dec_ref(v_moduleNames_3152_);
v___x_3166_ = l_Lean_isPrivateName(v_declHint_3123_);
lean_dec(v_declHint_3123_);
if (v___x_3166_ == 0)
{
lean_object* v___x_3167_; uint8_t v___x_3168_; 
v___x_3167_ = lean_array_get_size(v_modules_3151_);
v___x_3168_ = lean_nat_dec_lt(v_val_3149_, v___x_3167_);
if (v___x_3168_ == 0)
{
lean_dec_ref(v_modules_3151_);
lean_dec(v_val_3149_);
goto v___jp_3154_;
}
else
{
lean_object* v___x_3169_; lean_object* v_toImport_3170_; uint8_t v_isExported_3171_; 
v___x_3169_ = lean_array_fget(v_modules_3151_, v_val_3149_);
lean_dec(v_val_3149_);
lean_dec_ref(v_modules_3151_);
v_toImport_3170_ = lean_ctor_get(v___x_3169_, 0);
lean_inc_ref(v_toImport_3170_);
lean_dec(v___x_3169_);
v_isExported_3171_ = lean_ctor_get_uint8(v_toImport_3170_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_3170_);
if (v_isExported_3171_ == 0)
{
goto v___jp_3154_;
}
else
{
lean_object* v___x_3172_; lean_object* v___x_3173_; lean_object* v___x_3174_; lean_object* v___x_3175_; lean_object* v___x_3176_; lean_object* v___x_3177_; lean_object* v___x_3178_; lean_object* v___x_3179_; lean_object* v___x_3180_; lean_object* v___x_3181_; lean_object* v___x_3182_; lean_object* v___x_3183_; lean_object* v___x_3184_; uint8_t v_tag_3185_; 
v___x_3172_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__11, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__11_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__11);
v___x_3173_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3173_, 0, v___x_3172_);
lean_ctor_set(v___x_3173_, 1, v_c_3140_);
v___x_3174_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__13, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__13_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__13);
v___x_3175_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3175_, 0, v___x_3173_);
lean_ctor_set(v___x_3175_, 1, v___x_3174_);
v___x_3176_ = l_Lean_MessageData_ofName(v_mod_3153_);
lean_inc_ref(v___x_3176_);
v___x_3177_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3177_, 0, v___x_3175_);
lean_ctor_set(v___x_3177_, 1, v___x_3176_);
v___x_3178_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__15);
v___x_3179_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3179_, 0, v___x_3177_);
lean_ctor_set(v___x_3179_, 1, v___x_3178_);
v___x_3180_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3180_, 0, v___x_3179_);
lean_ctor_set(v___x_3180_, 1, v___x_3176_);
v___x_3181_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__17, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__17_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__17);
v___x_3182_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3182_, 0, v___x_3180_);
lean_ctor_set(v___x_3182_, 1, v___x_3181_);
v___x_3183_ = l_Lean_MessageData_note(v___x_3182_);
v___x_3184_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3184_, 0, v_msg_3122_);
lean_ctor_set(v___x_3184_, 1, v___x_3183_);
v_tag_3185_ = 0;
struct lean_results_1 _res = {v___x_3184_, v_tag_3185_};
return _res;
}
}
}
else
{
lean_object* v___x_3186_; lean_object* v___x_3187_; lean_object* v___x_3188_; lean_object* v___x_3189_; lean_object* v___x_3190_; lean_object* v___x_3191_; lean_object* v___x_3192_; lean_object* v___x_3193_; lean_object* v___x_3194_; lean_object* v___x_3195_; uint8_t v_tag_3196_; 
lean_dec_ref(v_modules_3151_);
lean_dec(v_val_3149_);
v___x_3186_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__1);
v___x_3187_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3187_, 0, v___x_3186_);
lean_ctor_set(v___x_3187_, 1, v_c_3140_);
v___x_3188_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__19, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__19_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__19);
v___x_3189_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3189_, 0, v___x_3187_);
lean_ctor_set(v___x_3189_, 1, v___x_3188_);
v___x_3190_ = l_Lean_MessageData_ofName(v_mod_3153_);
v___x_3191_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3191_, 0, v___x_3189_);
lean_ctor_set(v___x_3191_, 1, v___x_3190_);
v___x_3192_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__21, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__21_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__21);
v___x_3193_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3193_, 0, v___x_3191_);
lean_ctor_set(v___x_3193_, 1, v___x_3192_);
v___x_3194_ = l_Lean_MessageData_note(v___x_3193_);
v___x_3195_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3195_, 0, v_msg_3122_);
lean_ctor_set(v___x_3195_, 1, v___x_3194_);
v_tag_3196_ = 0;
struct lean_results_1 _res = {v___x_3195_, v_tag_3196_};
return _res;
}
v___jp_3154_:
{
lean_object* v___x_3155_; lean_object* v___x_3156_; lean_object* v___x_3157_; lean_object* v___x_3158_; lean_object* v___x_3159_; lean_object* v___x_3160_; lean_object* v___x_3161_; lean_object* v___x_3162_; lean_object* v___x_3163_; lean_object* v___x_3164_; uint8_t v_tag_3165_; 
v___x_3155_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__5);
v___x_3156_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3156_, 0, v___x_3155_);
lean_ctor_set(v___x_3156_, 1, v_c_3140_);
v___x_3157_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__7);
v___x_3158_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3158_, 0, v___x_3156_);
lean_ctor_set(v___x_3158_, 1, v___x_3157_);
v___x_3159_ = l_Lean_MessageData_ofName(v_mod_3153_);
v___x_3160_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3160_, 0, v___x_3158_);
lean_ctor_set(v___x_3160_, 1, v___x_3159_);
v___x_3161_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__9, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__9_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__9);
v___x_3162_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3162_, 0, v___x_3160_);
lean_ctor_set(v___x_3162_, 1, v___x_3161_);
v___x_3163_ = l_Lean_MessageData_note(v___x_3162_);
v___x_3164_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3164_, 0, v_msg_3122_);
lean_ctor_set(v___x_3164_, 1, v___x_3163_);
v_tag_3165_ = 0;
struct lean_results_1 _res = {v___x_3164_, v_tag_3165_};
return _res;
}
}
else
{
lean_object* v___x_3142_; lean_object* v___x_3143_; lean_object* v___x_3144_; lean_object* v___x_3145_; lean_object* v___x_3146_; lean_object* v___x_3147_; uint8_t v_tag_3148_; 
lean_dec_ref(v_env_3128_);
lean_dec(v_declHint_3123_);
v___x_3142_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__1);
v___x_3143_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3143_, 0, v___x_3142_);
lean_ctor_set(v___x_3143_, 1, v_c_3140_);
v___x_3144_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__3);
v___x_3145_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3145_, 0, v___x_3143_);
lean_ctor_set(v___x_3145_, 1, v___x_3144_);
v___x_3146_ = l_Lean_MessageData_note(v___x_3145_);
v___x_3147_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3147_, 0, v_msg_3122_);
lean_ctor_set(v___x_3147_, 1, v___x_3146_);
v_tag_3148_ = 0;
struct lean_results_1 _res = {v___x_3147_, v_tag_3148_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3197_; 
lean_dec_ref(v_env_3128_);
lean_dec(v_declHint_3123_);
v_tag_3197_ = 0;
struct lean_results_1 _res = {v_msg_3122_, v_tag_3197_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___boxed(lean_object* v_msg_3198_, lean_object* v_declHint_3199_, lean_object* v___y_3200_, lean_object* v___y_3201_){
_start:
{
lean_object* v_res_3202_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg(v_msg_3198_, v_declHint_3199_, v___y_3200_);
v_res_3202_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3202_, 0, _res.v0);
}
lean_dec(v___y_3200_);
return v_res_3202_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14(lean_object* v_msg_3203_, lean_object* v_declHint_3204_, lean_object* v___y_3205_, lean_object* v___y_3206_){
_start:
{
lean_object* v___y_3208_; uint8_t v___y_3209_; lean_object* v___x_3210_; lean_object* v___x_3211_; uint8_t v_tag_3212_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg(v_msg_3203_, v_declHint_3204_, v___y_3206_);
v___y_3208_ = _res.v0;
v___y_3209_ = _res.v1;
}
v___x_3210_ = l_Lean_unknownIdentifierMessageTag;
v___x_3211_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_3211_, 0, v___x_3210_);
lean_ctor_set(v___x_3211_, 1, v___y_3208_);
v_tag_3212_ = 0;
struct lean_results_1 _res = {v___x_3211_, v_tag_3212_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14___boxed(lean_object* v_msg_3213_, lean_object* v_declHint_3214_, lean_object* v___y_3215_, lean_object* v___y_3216_, lean_object* v___y_3217_){
_start:
{
lean_object* v_res_3218_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14(v_msg_3213_, v_declHint_3214_, v___y_3215_, v___y_3216_);
v_res_3218_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3218_, 0, _res.v0);
}
lean_dec(v___y_3216_);
lean_dec_ref(v___y_3215_);
return v_res_3218_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13___redArg(lean_object* v_ref_3219_, lean_object* v_msg_3220_, lean_object* v_declHint_3221_, lean_object* v___y_3222_, lean_object* v___y_3223_){
_start:
{
lean_object* v___y_3225_; uint8_t v___y_3226_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14(v_msg_3220_, v_declHint_3221_, v___y_3222_, v___y_3223_);
v___y_3225_ = _res.v0;
v___y_3226_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15___redArg(v_ref_3219_, v___y_3225_, v___y_3222_, v___y_3223_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13___redArg___boxed(lean_object* v_ref_3229_, lean_object* v_msg_3230_, lean_object* v_declHint_3231_, lean_object* v___y_3232_, lean_object* v___y_3233_, lean_object* v___y_3234_){
_start:
{
lean_object* v_res_3235_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13___redArg(v_ref_3229_, v_msg_3230_, v_declHint_3231_, v___y_3232_, v___y_3233_);
v_res_3235_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3235_, 0, _res.v0);
}
lean_dec(v___y_3233_);
lean_dec_ref(v___y_3232_);
lean_dec(v_ref_3229_);
return v_res_3235_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___closed__1(void){
_start:
{
lean_object* v___x_3237_; lean_object* v___x_3238_; 
v___x_3237_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___closed__0));
v___x_3238_ = l_Lean_stringToMessageData(v___x_3237_);
return v___x_3238_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___closed__2(void){
_start:
{
lean_object* v___x_3239_; lean_object* v___x_3240_; 
v___x_3239_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_describeSite___closed__1));
v___x_3240_ = l_Lean_stringToMessageData(v___x_3239_);
return v___x_3240_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg(lean_object* v_ref_3241_, lean_object* v_constName_3242_, lean_object* v___y_3243_, lean_object* v___y_3244_){
_start:
{
lean_object* v___x_3246_; uint8_t v___x_3247_; lean_object* v___x_3248_; lean_object* v___x_3249_; lean_object* v___x_3250_; lean_object* v___x_3251_; 
v___x_3246_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___closed__1);
v___x_3247_ = 0;
lean_inc(v_constName_3242_);
v___x_3248_ = l_Lean_MessageData_ofConstName(v_constName_3242_, v___x_3247_);
v___x_3249_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3249_, 0, v___x_3246_);
lean_ctor_set(v___x_3249_, 1, v___x_3248_);
v___x_3250_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___closed__2, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___closed__2_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___closed__2);
v___x_3251_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3251_, 0, v___x_3249_);
lean_ctor_set(v___x_3251_, 1, v___x_3250_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13___redArg(v_ref_3241_, v___x_3251_, v_constName_3242_, v___y_3243_, v___y_3244_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___boxed(lean_object* v_ref_3254_, lean_object* v_constName_3255_, lean_object* v___y_3256_, lean_object* v___y_3257_, lean_object* v___y_3258_){
_start:
{
lean_object* v_res_3259_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg(v_ref_3254_, v_constName_3255_, v___y_3256_, v___y_3257_);
v_res_3259_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3259_, 0, _res.v0);
}
lean_dec(v___y_3257_);
lean_dec_ref(v___y_3256_);
lean_dec(v_ref_3254_);
return v_res_3259_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1___redArg(lean_object* v_constName_3260_, lean_object* v___y_3261_, lean_object* v___y_3262_){
_start:
{
lean_object* v_ref_3264_; 
v_ref_3264_ = lean_ctor_get(v___y_3261_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg(v_ref_3264_, v_constName_3260_, v___y_3261_, v___y_3262_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_constName_3267_, lean_object* v___y_3268_, lean_object* v___y_3269_, lean_object* v___y_3270_){
_start:
{
lean_object* v_res_3271_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1___redArg(v_constName_3267_, v___y_3268_, v___y_3269_);
v_res_3271_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3271_, 0, _res.v0);
}
lean_dec(v___y_3269_);
lean_dec_ref(v___y_3268_);
return v_res_3271_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0(lean_object* v_constName_3272_, lean_object* v___y_3273_, lean_object* v___y_3274_){
_start:
{
lean_object* v___x_3276_; lean_object* v_env_3277_; uint8_t v___x_3278_; lean_object* v___x_3279_; 
v___x_3276_ = lean_st_ref_get(v___y_3274_);
v_env_3277_ = lean_ctor_get(v___x_3276_, 0);
lean_inc_ref(v_env_3277_);
lean_dec(v___x_3276_);
v___x_3278_ = 0;
v___x_3279_ = l_Lean_Environment_find_x3f(v_env_3277_, v_constName_3272_, v___x_3278_);
lean_dec_ref(v_env_3277_);
if (!lean_is_scalar(v___x_3279_))
{
lean_object* v_val_3282_; uint8_t v_tag_3283_; 
lean_dec(v_constName_3272_);
v_val_3282_ = lean_ctor_get(v___x_3279_, 0);
lean_inc(v_val_3282_);
lean_dec_ref_known(v___x_3279_, 1);
v_tag_3283_ = 0;
struct lean_results_1 _res = {v_val_3282_, v_tag_3283_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1___redArg(v_constName_3272_, v___y_3273_, v___y_3274_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0___boxed(lean_object* v_constName_3284_, lean_object* v___y_3285_, lean_object* v___y_3286_, lean_object* v___y_3287_){
_start:
{
lean_object* v_res_3288_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0(v_constName_3284_, v___y_3285_, v___y_3286_);
v_res_3288_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3288_, 0, _res.v0);
}
lean_dec(v___y_3286_);
lean_dec_ref(v___y_3285_);
return v_res_3288_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0(lean_object* v_declName_3289_, lean_object* v___y_3290_, lean_object* v___y_3291_){
_start:
{
lean_object* v___x_3293_; lean_object* v___y_3294_; uint8_t v___y_3295_; 
v___x_3293_ = lean_box(0);
lean_inc(v_declName_3289_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0(v_declName_3289_, v___y_3290_, v___y_3291_);
v___y_3294_ = _res.v0;
v___y_3295_ = _res.v1;
}
if (v___y_3295_ == 0)
{
lean_object* v___x_3296_; lean_object* v_env_3297_; lean_object* v___x_3298_; 
lean_dec(v___y_3294_);
v___x_3296_ = lean_st_ref_get(v___y_3291_);
v_env_3297_ = lean_ctor_get(v___x_3296_, 0);
lean_inc_ref(v_env_3297_);
lean_dec(v___x_3296_);
v___x_3298_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3297_, v_declName_3289_);
lean_dec(v_declName_3289_);
lean_dec_ref(v_env_3297_);
if (!lean_is_scalar(v___x_3298_))
{
lean_object* v_val_3301_; lean_object* v___x_3303_; uint8_t v_isShared_3304_; uint8_t v_isSharedCheck_3313_; 
v_val_3301_ = lean_ctor_get(v___x_3298_, 0);
v_isSharedCheck_3313_ = !lean_is_exclusive(v___x_3298_);
if (v_isSharedCheck_3313_ == 0)
{
v___x_3303_ = v___x_3298_;
v_isShared_3304_ = v_isSharedCheck_3313_;
goto v_resetjp_3302_;
}
else
{
lean_inc(v_val_3301_);
lean_dec(v___x_3298_);
v___x_3303_ = lean_box(0);
v_isShared_3304_ = v_isSharedCheck_3313_;
goto v_resetjp_3302_;
}
v_resetjp_3302_:
{
lean_object* v___x_3305_; lean_object* v_env_3306_; lean_object* v___x_3307_; lean_object* v___x_3308_; lean_object* v___x_3310_; 
v___x_3305_ = lean_st_ref_get(v___y_3291_);
v_env_3306_ = lean_ctor_get(v___x_3305_, 0);
lean_inc_ref(v_env_3306_);
lean_dec(v___x_3305_);
v___x_3307_ = l_Lean_Environment_allImportedModuleNames(v_env_3306_);
lean_dec_ref(v_env_3306_);
v___x_3308_ = lean_array_get(v___x_3293_, v___x_3307_, v_val_3301_);
lean_dec(v_val_3301_);
lean_dec_ref(v___x_3307_);
if (v_isShared_3304_ == 0)
{
lean_ctor_set(v___x_3303_, 0, v___x_3308_);
v___x_3310_ = v___x_3303_;
goto v_reusejp_3309_;
}
else
{
lean_object* v_reuseFailAlloc_3312_; 
v_reuseFailAlloc_3312_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3312_, 0, v___x_3308_);
v___x_3310_ = v_reuseFailAlloc_3312_;
goto v_reusejp_3309_;
}
v_reusejp_3309_:
{
uint8_t v_tag_3311_; 
v_tag_3311_ = 0;
struct lean_results_1 _res = {v___x_3310_, v_tag_3311_};
return _res;
}
}
}
else
{
lean_object* v___x_3299_; uint8_t v_tag_3300_; 
v___x_3299_ = lean_box(0);
v_tag_3300_ = 0;
struct lean_results_1 _res = {v___x_3299_, v_tag_3300_};
return _res;
}
}
else
{
uint8_t v_tag_3314_; 
lean_dec(v_declName_3289_);
v_tag_3314_ = 1;
struct lean_results_1 _res = {v___y_3294_, v_tag_3314_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0___boxed(lean_object* v_declName_3315_, lean_object* v___y_3316_, lean_object* v___y_3317_, lean_object* v___y_3318_){
_start:
{
lean_object* v_res_3319_; 
{
struct lean_results_1 _res = l_Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0(v_declName_3315_, v___y_3316_, v___y_3317_);
v_res_3319_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3319_, 0, _res.v0);
}
lean_dec(v___y_3317_);
lean_dec_ref(v___y_3316_);
return v_res_3319_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__1(lean_object* v_fst_3321_, lean_object* v_sp_3322_, lean_object* v___x_3323_, lean_object* v_as_3324_, size_t v_sz_3325_, size_t v_i_3326_, lean_object* v_b_3327_, lean_object* v___y_3328_, lean_object* v___y_3329_){
_start:
{
lean_object* v_a_3332_; uint8_t v___x_3337_; 
v___x_3337_ = lean_usize_dec_lt(v_i_3326_, v_sz_3325_);
if (v___x_3337_ == 0)
{
uint8_t v_tag_3338_; 
lean_dec(v___x_3323_);
lean_dec(v_sp_3322_);
lean_dec_ref(v_fst_3321_);
v_tag_3338_ = 0;
struct lean_results_1 _res = {v_b_3327_, v_tag_3338_};
return _res;
}
else
{
lean_object* v_a_3339_; lean_object* v_fst_3340_; lean_object* v___x_3342_; uint8_t v_isShared_3343_; uint8_t v_isSharedCheck_3435_; 
v_a_3339_ = lean_array_uget(v_as_3324_, v_i_3326_);
v_fst_3340_ = lean_ctor_get(v_a_3339_, 0);
v_isSharedCheck_3435_ = !lean_is_exclusive(v_a_3339_);
if (v_isSharedCheck_3435_ == 0)
{
lean_object* v_unused_3436_; 
v_unused_3436_ = lean_ctor_get(v_a_3339_, 1);
lean_dec(v_unused_3436_);
v___x_3342_ = v_a_3339_;
v_isShared_3343_ = v_isSharedCheck_3435_;
goto v_resetjp_3341_;
}
else
{
lean_inc(v_fst_3340_);
lean_dec(v_a_3339_);
v___x_3342_ = lean_box(0);
v_isShared_3343_ = v_isSharedCheck_3435_;
goto v_resetjp_3341_;
}
v_resetjp_3341_:
{
lean_object* v_fst_3344_; lean_object* v_snd_3345_; lean_object* v___x_3347_; uint8_t v_isShared_3348_; uint8_t v_isSharedCheck_3434_; 
v_fst_3344_ = lean_ctor_get(v_b_3327_, 0);
v_snd_3345_ = lean_ctor_get(v_b_3327_, 1);
v_isSharedCheck_3434_ = !lean_is_exclusive(v_b_3327_);
if (v_isSharedCheck_3434_ == 0)
{
v___x_3347_ = v_b_3327_;
v_isShared_3348_ = v_isSharedCheck_3434_;
goto v_resetjp_3346_;
}
else
{
lean_inc(v_snd_3345_);
lean_inc(v_fst_3344_);
lean_dec(v_b_3327_);
v___x_3347_ = lean_box(0);
v_isShared_3348_ = v_isSharedCheck_3434_;
goto v_resetjp_3346_;
}
v_resetjp_3346_:
{
lean_object* v___y_3349_; uint8_t v___y_3350_; 
lean_inc(v_fst_3340_);
{
struct lean_results_1 _res = l_Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0(v_fst_3340_, v___y_3328_, v___y_3329_);
v___y_3349_ = _res.v0;
v___y_3350_ = _res.v1;
}
if (v___y_3350_ == 0)
{
if (!lean_is_scalar(v___y_3349_))
{
lean_object* v_val_3375_; lean_object* v___x_3377_; uint8_t v_isShared_3378_; uint8_t v_isSharedCheck_3432_; 
v_val_3375_ = lean_ctor_get(v___y_3349_, 0);
v_isSharedCheck_3432_ = !lean_is_exclusive(v___y_3349_);
if (v_isSharedCheck_3432_ == 0)
{
v___x_3377_ = v___y_3349_;
v_isShared_3378_ = v_isSharedCheck_3432_;
goto v_resetjp_3376_;
}
else
{
lean_inc(v_val_3375_);
lean_dec(v___y_3349_);
v___x_3377_ = lean_box(0);
v_isShared_3378_ = v_isSharedCheck_3432_;
goto v_resetjp_3376_;
}
v_resetjp_3376_:
{
lean_object* v___y_3379_; uint8_t v___y_3380_; 
{
struct lean_results_1 _res = l_Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0(v_fst_3340_, v___y_3328_, v___y_3329_);
v___y_3379_ = _res.v0;
v___y_3380_ = _res.v1;
}
if (v___y_3380_ == 0)
{
lean_object* v___y_3382_; 
if (!lean_is_scalar(v___y_3379_))
{
lean_object* v_val_3430_; 
v_val_3430_ = lean_ctor_get(v___y_3379_, 0);
lean_inc(v_val_3430_);
lean_dec_ref_known(v___y_3379_, 1);
v___y_3382_ = v_val_3430_;
goto v___jp_3381_;
}
else
{
lean_inc(v___x_3323_);
v___y_3382_ = v___x_3323_;
goto v___jp_3381_;
}
v___jp_3381_:
{
lean_object* v_ref_3383_; lean_object* v___x_3384_; lean_object* v___y_3385_; uint8_t v___y_3386_; 
v_ref_3383_ = lean_ctor_get(v___y_3328_, 2);
v___x_3384_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__4));
lean_inc(v___y_3382_);
lean_inc(v_sp_3322_);
{
struct lean_results_1 _res = l_Lean_SearchPath_findWithExt(v_sp_3322_, v___x_3384_, v___y_3382_);
v___y_3385_ = _res.v0;
v___y_3386_ = _res.v1;
}
if (v___y_3386_ == 0)
{
if (!lean_is_scalar(v___y_3385_))
{
lean_object* v_range_3412_; lean_object* v_val_3413_; lean_object* v_pos_3414_; lean_object* v_optName_3415_; lean_object* v___x_3416_; lean_object* v___x_3417_; lean_object* v___x_3419_; 
lean_dec(v___y_3382_);
lean_del_object(v___x_3377_);
lean_del_object(v___x_3342_);
v_range_3412_ = lean_ctor_get(v_val_3375_, 0);
lean_inc_ref(v_range_3412_);
lean_dec(v_val_3375_);
v_val_3413_ = lean_ctor_get(v___y_3385_, 0);
lean_inc(v_val_3413_);
lean_dec_ref_known(v___y_3385_, 1);
v_pos_3414_ = lean_ctor_get(v_range_3412_, 0);
lean_inc_ref(v_pos_3414_);
lean_dec_ref(v_range_3412_);
v_optName_3415_ = lean_ctor_get(v_fst_3321_, 1);
lean_inc(v_optName_3415_);
v___x_3416_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3416_, 0, v_val_3413_);
lean_ctor_set(v___x_3416_, 1, v_pos_3414_);
lean_ctor_set(v___x_3416_, 2, v_optName_3415_);
v___x_3417_ = lean_array_push(v_fst_3344_, v___x_3416_);
if (v_isShared_3348_ == 0)
{
lean_ctor_set(v___x_3347_, 0, v___x_3417_);
v___x_3419_ = v___x_3347_;
goto v_reusejp_3418_;
}
else
{
lean_object* v_reuseFailAlloc_3420_; 
v_reuseFailAlloc_3420_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3420_, 0, v___x_3417_);
lean_ctor_set(v_reuseFailAlloc_3420_, 1, v_snd_3345_);
v___x_3419_ = v_reuseFailAlloc_3420_;
goto v_reusejp_3418_;
}
v_reusejp_3418_:
{
v_a_3332_ = v___x_3419_;
goto v___jp_3331_;
}
}
else
{
lean_object* v_optName_3387_; lean_object* v___x_3388_; lean_object* v___x_3389_; lean_object* v___x_3390_; lean_object* v___x_3391_; lean_object* v___x_3392_; lean_object* v___x_3393_; lean_object* v___x_3394_; lean_object* v___x_3395_; lean_object* v___x_3396_; lean_object* v___y_3397_; uint8_t v___y_3398_; 
lean_dec(v_val_3375_);
lean_dec(v_snd_3345_);
v_optName_3387_ = lean_ctor_get(v_fst_3321_, 1);
v___x_3388_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__5));
v___x_3389_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___y_3382_, v___x_3337_);
v___x_3390_ = lean_string_append(v___x_3388_, v___x_3389_);
lean_dec_ref(v___x_3389_);
v___x_3391_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__6));
v___x_3392_ = lean_string_append(v___x_3390_, v___x_3391_);
lean_inc(v_optName_3387_);
v___x_3393_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_optName_3387_, v___x_3337_);
v___x_3394_ = lean_string_append(v___x_3392_, v___x_3393_);
lean_dec_ref(v___x_3393_);
v___x_3395_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__3));
v___x_3396_ = lean_string_append(v___x_3394_, v___x_3395_);
{
struct lean_results_1 _res = l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17(v___x_3396_);
v___y_3397_ = _res.v0;
v___y_3398_ = _res.v1;
}
if (v___y_3398_ == 0)
{
lean_object* v___x_3399_; lean_object* v___x_3401_; 
lean_dec(v___y_3397_);
lean_del_object(v___x_3377_);
lean_del_object(v___x_3342_);
v___x_3399_ = lean_box(v___x_3337_);
if (v_isShared_3348_ == 0)
{
lean_ctor_set(v___x_3347_, 1, v___x_3399_);
v___x_3401_ = v___x_3347_;
goto v_reusejp_3400_;
}
else
{
lean_object* v_reuseFailAlloc_3402_; 
v_reuseFailAlloc_3402_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3402_, 0, v_fst_3344_);
lean_ctor_set(v_reuseFailAlloc_3402_, 1, v___x_3399_);
v___x_3401_ = v_reuseFailAlloc_3402_;
goto v_reusejp_3400_;
}
v_reusejp_3400_:
{
v_a_3332_ = v___x_3401_;
goto v___jp_3331_;
}
}
else
{
lean_object* v___x_3403_; lean_object* v___x_3405_; 
lean_del_object(v___x_3347_);
lean_dec(v_fst_3344_);
lean_dec(v___x_3323_);
lean_dec(v_sp_3322_);
lean_dec_ref(v_fst_3321_);
v___x_3403_ = lean_io_error_to_string(v___y_3397_);
if (v_isShared_3378_ == 0)
{
lean_ctor_set_tag(v___x_3377_, 3);
lean_ctor_set(v___x_3377_, 0, v___x_3403_);
v___x_3405_ = v___x_3377_;
goto v_reusejp_3404_;
}
else
{
lean_object* v_reuseFailAlloc_3411_; 
v_reuseFailAlloc_3411_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3411_, 0, v___x_3403_);
v___x_3405_ = v_reuseFailAlloc_3411_;
goto v_reusejp_3404_;
}
v_reusejp_3404_:
{
lean_object* v___x_3406_; lean_object* v___x_3408_; 
v___x_3406_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3406_, 0, v___x_3405_);
lean_inc(v_ref_3383_);
if (v_isShared_3343_ == 0)
{
lean_ctor_set(v___x_3342_, 1, v___x_3406_);
lean_ctor_set(v___x_3342_, 0, v_ref_3383_);
v___x_3408_ = v___x_3342_;
goto v_reusejp_3407_;
}
else
{
lean_object* v_reuseFailAlloc_3410_; 
v_reuseFailAlloc_3410_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3410_, 0, v_ref_3383_);
lean_ctor_set(v_reuseFailAlloc_3410_, 1, v___x_3406_);
v___x_3408_ = v_reuseFailAlloc_3410_;
goto v_reusejp_3407_;
}
v_reusejp_3407_:
{
uint8_t v_tag_3409_; 
v_tag_3409_ = 1;
struct lean_results_1 _res = {v___x_3408_, v_tag_3409_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_3421_; lean_object* v___x_3423_; 
lean_dec(v___y_3382_);
lean_dec(v_val_3375_);
lean_del_object(v___x_3347_);
lean_dec(v_snd_3345_);
lean_dec(v_fst_3344_);
lean_dec(v___x_3323_);
lean_dec(v_sp_3322_);
lean_dec_ref(v_fst_3321_);
v___x_3421_ = lean_io_error_to_string(v___y_3385_);
if (v_isShared_3378_ == 0)
{
lean_ctor_set_tag(v___x_3377_, 3);
lean_ctor_set(v___x_3377_, 0, v___x_3421_);
v___x_3423_ = v___x_3377_;
goto v_reusejp_3422_;
}
else
{
lean_object* v_reuseFailAlloc_3429_; 
v_reuseFailAlloc_3429_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3429_, 0, v___x_3421_);
v___x_3423_ = v_reuseFailAlloc_3429_;
goto v_reusejp_3422_;
}
v_reusejp_3422_:
{
lean_object* v___x_3424_; lean_object* v___x_3426_; 
v___x_3424_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3424_, 0, v___x_3423_);
lean_inc(v_ref_3383_);
if (v_isShared_3343_ == 0)
{
lean_ctor_set(v___x_3342_, 1, v___x_3424_);
lean_ctor_set(v___x_3342_, 0, v_ref_3383_);
v___x_3426_ = v___x_3342_;
goto v_reusejp_3425_;
}
else
{
lean_object* v_reuseFailAlloc_3428_; 
v_reuseFailAlloc_3428_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3428_, 0, v_ref_3383_);
lean_ctor_set(v_reuseFailAlloc_3428_, 1, v___x_3424_);
v___x_3426_ = v_reuseFailAlloc_3428_;
goto v_reusejp_3425_;
}
v_reusejp_3425_:
{
uint8_t v_tag_3427_; 
v_tag_3427_ = 1;
struct lean_results_1 _res = {v___x_3426_, v_tag_3427_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_3431_; 
lean_del_object(v___x_3377_);
lean_dec(v_val_3375_);
lean_del_object(v___x_3347_);
lean_dec(v_snd_3345_);
lean_dec(v_fst_3344_);
lean_del_object(v___x_3342_);
lean_dec(v___x_3323_);
lean_dec(v_sp_3322_);
lean_dec_ref(v_fst_3321_);
v_tag_3431_ = 1;
struct lean_results_1 _res = {v___y_3379_, v_tag_3431_};
return _res;
}
}
}
else
{
lean_object* v_optName_3351_; lean_object* v_ref_3352_; lean_object* v___x_3353_; lean_object* v___x_3354_; lean_object* v___x_3355_; lean_object* v___x_3356_; lean_object* v___x_3357_; lean_object* v___x_3358_; lean_object* v___x_3359_; lean_object* v___x_3360_; lean_object* v___x_3361_; lean_object* v___y_3362_; uint8_t v___y_3363_; 
lean_dec(v_snd_3345_);
v_optName_3351_ = lean_ctor_get(v_fst_3321_, 1);
v_ref_3352_ = lean_ctor_get(v___y_3328_, 2);
v___x_3353_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_fst_3340_, v___x_3337_);
v___x_3354_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__1___closed__0));
v___x_3355_ = lean_string_append(v___x_3354_, v___x_3353_);
lean_dec_ref(v___x_3353_);
v___x_3356_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__2));
v___x_3357_ = lean_string_append(v___x_3355_, v___x_3356_);
lean_inc(v_optName_3351_);
v___x_3358_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_optName_3351_, v___x_3337_);
v___x_3359_ = lean_string_append(v___x_3357_, v___x_3358_);
lean_dec_ref(v___x_3358_);
v___x_3360_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__3));
v___x_3361_ = lean_string_append(v___x_3359_, v___x_3360_);
{
struct lean_results_1 _res = l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17(v___x_3361_);
v___y_3362_ = _res.v0;
v___y_3363_ = _res.v1;
}
if (v___y_3363_ == 0)
{
lean_object* v___x_3364_; lean_object* v___x_3366_; 
lean_dec(v___y_3362_);
lean_del_object(v___x_3342_);
v___x_3364_ = lean_box(v___x_3337_);
if (v_isShared_3348_ == 0)
{
lean_ctor_set(v___x_3347_, 1, v___x_3364_);
v___x_3366_ = v___x_3347_;
goto v_reusejp_3365_;
}
else
{
lean_object* v_reuseFailAlloc_3367_; 
v_reuseFailAlloc_3367_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3367_, 0, v_fst_3344_);
lean_ctor_set(v_reuseFailAlloc_3367_, 1, v___x_3364_);
v___x_3366_ = v_reuseFailAlloc_3367_;
goto v_reusejp_3365_;
}
v_reusejp_3365_:
{
v_a_3332_ = v___x_3366_;
goto v___jp_3331_;
}
}
else
{
lean_object* v___x_3368_; lean_object* v___x_3369_; lean_object* v___x_3370_; lean_object* v___x_3372_; 
lean_del_object(v___x_3347_);
lean_dec(v_fst_3344_);
lean_dec(v___x_3323_);
lean_dec(v_sp_3322_);
lean_dec_ref(v_fst_3321_);
v___x_3368_ = lean_io_error_to_string(v___y_3362_);
v___x_3369_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3369_, 0, v___x_3368_);
v___x_3370_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3370_, 0, v___x_3369_);
lean_inc(v_ref_3352_);
if (v_isShared_3343_ == 0)
{
lean_ctor_set(v___x_3342_, 1, v___x_3370_);
lean_ctor_set(v___x_3342_, 0, v_ref_3352_);
v___x_3372_ = v___x_3342_;
goto v_reusejp_3371_;
}
else
{
lean_object* v_reuseFailAlloc_3374_; 
v_reuseFailAlloc_3374_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3374_, 0, v_ref_3352_);
lean_ctor_set(v_reuseFailAlloc_3374_, 1, v___x_3370_);
v___x_3372_ = v_reuseFailAlloc_3374_;
goto v_reusejp_3371_;
}
v_reusejp_3371_:
{
uint8_t v_tag_3373_; 
v_tag_3373_ = 1;
struct lean_results_1 _res = {v___x_3372_, v_tag_3373_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3433_; 
lean_del_object(v___x_3347_);
lean_dec(v_snd_3345_);
lean_dec(v_fst_3344_);
lean_del_object(v___x_3342_);
lean_dec(v_fst_3340_);
lean_dec(v___x_3323_);
lean_dec(v_sp_3322_);
lean_dec_ref(v_fst_3321_);
v_tag_3433_ = 1;
struct lean_results_1 _res = {v___y_3349_, v_tag_3433_};
return _res;
}
}
}
}
v___jp_3331_:
{
size_t v___x_3333_; size_t v___x_3334_; 
v___x_3333_ = ((size_t)1ULL);
v___x_3334_ = lean_usize_add(v_i_3326_, v___x_3333_);
v_i_3326_ = v___x_3334_;
v_b_3327_ = v_a_3332_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__1___boxed(lean_object* v_fst_3437_, lean_object* v_sp_3438_, lean_object* v___x_3439_, lean_object* v_as_3440_, lean_object* v_sz_3441_, lean_object* v_i_3442_, lean_object* v_b_3443_, lean_object* v___y_3444_, lean_object* v___y_3445_, lean_object* v___y_3446_){
_start:
{
size_t v_sz_boxed_3447_; size_t v_i_boxed_3448_; lean_object* v_res_3449_; 
v_sz_boxed_3447_ = lean_unbox_usize(v_sz_3441_);
lean_dec(v_sz_3441_);
v_i_boxed_3448_ = lean_unbox_usize(v_i_3442_);
lean_dec(v_i_3442_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__1(v_fst_3437_, v_sp_3438_, v___x_3439_, v_as_3440_, v_sz_boxed_3447_, v_i_boxed_3448_, v_b_3443_, v___y_3444_, v___y_3445_);
v_res_3449_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3449_, 0, _res.v0);
}
lean_dec(v___y_3445_);
lean_dec_ref(v___y_3444_);
lean_dec_ref(v_as_3440_);
return v_res_3449_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__2(lean_object* v_x_3450_, lean_object* v_x_3451_){
_start:
{
if (!lean_is_scalar(v_x_3451_))
{
lean_object* v_key_3452_; lean_object* v_value_3453_; lean_object* v_tail_3454_; lean_object* v___x_3455_; lean_object* v___x_3456_; 
v_key_3452_ = lean_ctor_get(v_x_3451_, 0);
v_value_3453_ = lean_ctor_get(v_x_3451_, 1);
v_tail_3454_ = lean_ctor_get(v_x_3451_, 2);
lean_inc(v_value_3453_);
lean_inc(v_key_3452_);
v___x_3455_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3455_, 0, v_key_3452_);
lean_ctor_set(v___x_3455_, 1, v_value_3453_);
v___x_3456_ = lean_array_push(v_x_3450_, v___x_3455_);
v_x_3450_ = v___x_3456_;
v_x_3451_ = v_tail_3454_;
goto _start;
}
else
{
return v_x_3450_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__2___boxed(lean_object* v_x_3458_, lean_object* v_x_3459_){
_start:
{
lean_object* v_res_3460_; 
v_res_3460_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__2(v_x_3458_, v_x_3459_);
lean_dec(v_x_3459_);
return v_res_3460_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__3(lean_object* v_as_3461_, size_t v_i_3462_, size_t v_stop_3463_, lean_object* v_b_3464_){
_start:
{
uint8_t v___x_3465_; 
v___x_3465_ = lean_usize_dec_eq(v_i_3462_, v_stop_3463_);
if (v___x_3465_ == 0)
{
lean_object* v___x_3466_; lean_object* v___x_3467_; size_t v___x_3468_; size_t v___x_3469_; 
v___x_3466_ = lean_array_uget_borrowed(v_as_3461_, v_i_3462_);
v___x_3467_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__2(v_b_3464_, v___x_3466_);
v___x_3468_ = ((size_t)1ULL);
v___x_3469_ = lean_usize_add(v_i_3462_, v___x_3468_);
v_i_3462_ = v___x_3469_;
v_b_3464_ = v___x_3467_;
goto _start;
}
else
{
return v_b_3464_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__3___boxed(lean_object* v_as_3471_, lean_object* v_i_3472_, lean_object* v_stop_3473_, lean_object* v_b_3474_){
_start:
{
size_t v_i_boxed_3475_; size_t v_stop_boxed_3476_; lean_object* v_res_3477_; 
v_i_boxed_3475_ = lean_unbox_usize(v_i_3472_);
lean_dec(v_i_3472_);
v_stop_boxed_3476_ = lean_unbox_usize(v_stop_3473_);
lean_dec(v_stop_3473_);
v_res_3477_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__3(v_as_3471_, v_i_boxed_3475_, v_stop_boxed_3476_, v_b_3474_);
lean_dec_ref(v_as_3471_);
return v_res_3477_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__4(lean_object* v_sp_3478_, lean_object* v___x_3479_, lean_object* v_as_3480_, size_t v_sz_3481_, size_t v_i_3482_, lean_object* v_b_3483_, lean_object* v___y_3484_, lean_object* v___y_3485_){
_start:
{
uint8_t v___x_3487_; 
v___x_3487_ = lean_usize_dec_lt(v_i_3482_, v_sz_3481_);
if (v___x_3487_ == 0)
{
uint8_t v_tag_3488_; 
lean_dec(v___x_3479_);
lean_dec(v_sp_3478_);
v_tag_3488_ = 0;
struct lean_results_1 _res = {v_b_3483_, v_tag_3488_};
return _res;
}
else
{
lean_object* v_a_3489_; lean_object* v_fst_3490_; lean_object* v_snd_3491_; lean_object* v_fst_3492_; lean_object* v_snd_3493_; lean_object* v___x_3495_; uint8_t v_isShared_3496_; uint8_t v_isSharedCheck_3528_; 
v_a_3489_ = lean_array_uget_borrowed(v_as_3480_, v_i_3482_);
v_fst_3490_ = lean_ctor_get(v_a_3489_, 0);
v_snd_3491_ = lean_ctor_get(v_a_3489_, 1);
v_fst_3492_ = lean_ctor_get(v_b_3483_, 0);
v_snd_3493_ = lean_ctor_get(v_b_3483_, 1);
v_isSharedCheck_3528_ = !lean_is_exclusive(v_b_3483_);
if (v_isSharedCheck_3528_ == 0)
{
v___x_3495_ = v_b_3483_;
v_isShared_3496_ = v_isSharedCheck_3528_;
goto v_resetjp_3494_;
}
else
{
lean_inc(v_snd_3493_);
lean_inc(v_fst_3492_);
lean_dec(v_b_3483_);
v___x_3495_ = lean_box(0);
v_isShared_3496_ = v_isSharedCheck_3528_;
goto v_resetjp_3494_;
}
v_resetjp_3494_:
{
lean_object* v___y_3498_; lean_object* v_size_3519_; lean_object* v_buckets_3520_; lean_object* v___x_3521_; lean_object* v___x_3522_; lean_object* v___x_3523_; uint8_t v___x_3524_; 
v_size_3519_ = lean_ctor_get(v_snd_3491_, 0);
v_buckets_3520_ = lean_ctor_get(v_snd_3491_, 1);
v___x_3521_ = lean_mk_empty_array_with_capacity(v_size_3519_);
v___x_3522_ = lean_unsigned_to_nat(0u);
v___x_3523_ = lean_array_get_size(v_buckets_3520_);
v___x_3524_ = lean_nat_dec_lt(v___x_3522_, v___x_3523_);
if (v___x_3524_ == 0)
{
v___y_3498_ = v___x_3521_;
goto v___jp_3497_;
}
else
{
size_t v___x_3525_; size_t v___x_3526_; lean_object* v___x_3527_; 
v___x_3525_ = ((size_t)0ULL);
v___x_3526_ = lean_usize_of_nat(v___x_3523_);
v___x_3527_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__3(v_buckets_3520_, v___x_3525_, v___x_3526_, v___x_3521_);
v___y_3498_ = v___x_3527_;
goto v___jp_3497_;
}
v___jp_3497_:
{
lean_object* v___x_3500_; 
if (v_isShared_3496_ == 0)
{
v___x_3500_ = v___x_3495_;
goto v_reusejp_3499_;
}
else
{
lean_object* v_reuseFailAlloc_3518_; 
v_reuseFailAlloc_3518_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3518_, 0, v_fst_3492_);
lean_ctor_set(v_reuseFailAlloc_3518_, 1, v_snd_3493_);
v___x_3500_ = v_reuseFailAlloc_3518_;
goto v_reusejp_3499_;
}
v_reusejp_3499_:
{
size_t v_sz_3501_; size_t v___x_3502_; lean_object* v___y_3503_; uint8_t v___y_3504_; 
v_sz_3501_ = lean_array_size(v___y_3498_);
v___x_3502_ = ((size_t)0ULL);
lean_inc(v___x_3479_);
lean_inc(v_sp_3478_);
lean_inc(v_fst_3490_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__1(v_fst_3490_, v_sp_3478_, v___x_3479_, v___y_3498_, v_sz_3501_, v___x_3502_, v___x_3500_, v___y_3484_, v___y_3485_);
v___y_3503_ = _res.v0;
v___y_3504_ = _res.v1;
}
lean_dec_ref(v___y_3498_);
if (v___y_3504_ == 0)
{
lean_object* v_fst_3505_; lean_object* v_snd_3506_; lean_object* v___x_3508_; uint8_t v_isShared_3509_; uint8_t v_isSharedCheck_3517_; 
v_fst_3505_ = lean_ctor_get(v___y_3503_, 0);
v_snd_3506_ = lean_ctor_get(v___y_3503_, 1);
v_isSharedCheck_3517_ = !lean_is_exclusive(v___y_3503_);
if (v_isSharedCheck_3517_ == 0)
{
v___x_3508_ = v___y_3503_;
v_isShared_3509_ = v_isSharedCheck_3517_;
goto v_resetjp_3507_;
}
else
{
lean_inc(v_snd_3506_);
lean_inc(v_fst_3505_);
lean_dec(v___y_3503_);
v___x_3508_ = lean_box(0);
v_isShared_3509_ = v_isSharedCheck_3517_;
goto v_resetjp_3507_;
}
v_resetjp_3507_:
{
lean_object* v___x_3511_; 
if (v_isShared_3509_ == 0)
{
v___x_3511_ = v___x_3508_;
goto v_reusejp_3510_;
}
else
{
lean_object* v_reuseFailAlloc_3516_; 
v_reuseFailAlloc_3516_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3516_, 0, v_fst_3505_);
lean_ctor_set(v_reuseFailAlloc_3516_, 1, v_snd_3506_);
v___x_3511_ = v_reuseFailAlloc_3516_;
goto v_reusejp_3510_;
}
v_reusejp_3510_:
{
size_t v___x_3512_; size_t v___x_3513_; 
v___x_3512_ = ((size_t)1ULL);
v___x_3513_ = lean_usize_add(v_i_3482_, v___x_3512_);
v_i_3482_ = v___x_3513_;
v_b_3483_ = v___x_3511_;
goto _start;
}
}
}
else
{
lean_dec(v___x_3479_);
lean_dec(v_sp_3478_);
struct lean_results_1 _res = {v___y_3503_, v___y_3504_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__4___boxed(lean_object* v_sp_3529_, lean_object* v___x_3530_, lean_object* v_as_3531_, lean_object* v_sz_3532_, lean_object* v_i_3533_, lean_object* v_b_3534_, lean_object* v___y_3535_, lean_object* v___y_3536_, lean_object* v___y_3537_){
_start:
{
size_t v_sz_boxed_3538_; size_t v_i_boxed_3539_; lean_object* v_res_3540_; 
v_sz_boxed_3538_ = lean_unbox_usize(v_sz_3532_);
lean_dec(v_sz_3532_);
v_i_boxed_3539_ = lean_unbox_usize(v_i_3533_);
lean_dec(v_i_3533_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__4(v_sp_3529_, v___x_3530_, v_as_3531_, v_sz_boxed_3538_, v_i_boxed_3539_, v_b_3534_, v___y_3535_, v___y_3536_);
v_res_3540_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3540_, 0, _res.v0);
}
lean_dec(v___y_3536_);
lean_dec_ref(v___y_3535_);
lean_dec_ref(v_as_3531_);
return v_res_3540_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__10(uint8_t v___y_3541_, lean_object* v_as_3542_, size_t v_i_3543_, size_t v_stop_3544_){
_start:
{
uint8_t v___x_3545_; 
v___x_3545_ = lean_usize_dec_eq(v_i_3543_, v_stop_3544_);
if (v___x_3545_ == 0)
{
lean_object* v___x_3546_; lean_object* v_snd_3547_; lean_object* v_size_3548_; uint8_t v___x_3549_; lean_object* v___x_3550_; uint8_t v___x_3551_; 
v___x_3546_ = lean_array_uget_borrowed(v_as_3542_, v_i_3543_);
v_snd_3547_ = lean_ctor_get(v___x_3546_, 1);
v_size_3548_ = lean_ctor_get(v_snd_3547_, 0);
v___x_3549_ = 1;
v___x_3550_ = lean_unsigned_to_nat(0u);
v___x_3551_ = lean_nat_dec_eq(v_size_3548_, v___x_3550_);
if (v___x_3551_ == 0)
{
return v___x_3549_;
}
else
{
if (v___y_3541_ == 0)
{
size_t v___x_3552_; size_t v___x_3553_; 
v___x_3552_ = ((size_t)1ULL);
v___x_3553_ = lean_usize_add(v_i_3543_, v___x_3552_);
v_i_3543_ = v___x_3553_;
goto _start;
}
else
{
return v___x_3549_;
}
}
}
else
{
uint8_t v___x_3555_; 
v___x_3555_ = 0;
return v___x_3555_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__10___boxed(lean_object* v___y_3556_, lean_object* v_as_3557_, lean_object* v_i_3558_, lean_object* v_stop_3559_){
_start:
{
uint8_t v___y_15575__boxed_3560_; size_t v_i_boxed_3561_; size_t v_stop_boxed_3562_; uint8_t v_res_3563_; lean_object* v_r_3564_; 
v___y_15575__boxed_3560_ = lean_unbox(v___y_3556_);
v_i_boxed_3561_ = lean_unbox_usize(v_i_3558_);
lean_dec(v_i_3558_);
v_stop_boxed_3562_ = lean_unbox_usize(v_stop_3559_);
lean_dec(v_stop_3559_);
v_res_3563_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__10(v___y_15575__boxed_3560_, v_as_3557_, v_i_boxed_3561_, v_stop_boxed_3562_);
lean_dec_ref(v_as_3557_);
v_r_3564_ = lean_box(v_res_3563_);
return v_r_3564_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__6___redArg(lean_object* v_k_3565_, lean_object* v_v_3566_, lean_object* v_t_3567_){
_start:
{
lean_object* v___y_3569_; lean_object* v___y_3570_; lean_object* v___y_3571_; lean_object* v___y_3572_; lean_object* v___y_3573_; lean_object* v___y_3574_; lean_object* v___y_3575_; lean_object* v___y_3576_; lean_object* v___y_3577_; lean_object* v___y_3578_; 
if (!lean_is_scalar(v_t_3567_))
{
lean_object* v_size_3582_; lean_object* v_k_3583_; lean_object* v_v_3584_; lean_object* v_l_3585_; lean_object* v_r_3586_; lean_object* v___x_3588_; uint8_t v_isShared_3589_; uint8_t v_isSharedCheck_3824_; 
v_size_3582_ = lean_ctor_get(v_t_3567_, 0);
v_k_3583_ = lean_ctor_get(v_t_3567_, 1);
v_v_3584_ = lean_ctor_get(v_t_3567_, 2);
v_l_3585_ = lean_ctor_get(v_t_3567_, 3);
v_r_3586_ = lean_ctor_get(v_t_3567_, 4);
v_isSharedCheck_3824_ = !lean_is_exclusive(v_t_3567_);
if (v_isSharedCheck_3824_ == 0)
{
v___x_3588_ = v_t_3567_;
v_isShared_3589_ = v_isSharedCheck_3824_;
goto v_resetjp_3587_;
}
else
{
lean_inc(v_r_3586_);
lean_inc(v_l_3585_);
lean_inc(v_v_3584_);
lean_inc(v_k_3583_);
lean_inc(v_size_3582_);
lean_dec(v_t_3567_);
v___x_3588_ = lean_box(0);
v_isShared_3589_ = v_isSharedCheck_3824_;
goto v_resetjp_3587_;
}
v_resetjp_3587_:
{
lean_object* v___y_3591_; lean_object* v___y_3592_; lean_object* v___y_3593_; lean_object* v___y_3594_; lean_object* v___y_3595_; lean_object* v___y_3596_; lean_object* v___y_3597_; lean_object* v___y_3604_; lean_object* v___y_3605_; lean_object* v___y_3606_; lean_object* v___y_3607_; lean_object* v___y_3608_; lean_object* v___y_3609_; lean_object* v___y_3610_; lean_object* v___y_3611_; lean_object* v___y_3612_; lean_object* v___y_3613_; lean_object* v___y_3614_; lean_object* v___y_3615_; lean_object* v___y_3622_; lean_object* v___y_3623_; lean_object* v___y_3624_; lean_object* v___y_3625_; lean_object* v___y_3626_; lean_object* v___y_3627_; lean_object* v___y_3628_; lean_object* v___y_3629_; lean_object* v___y_3630_; lean_object* v___y_3631_; lean_object* v___y_3632_; lean_object* v___y_3633_; uint8_t v___y_3640_; lean_object* v_fst_3818_; lean_object* v_snd_3819_; lean_object* v_fst_3820_; lean_object* v_snd_3821_; uint8_t v___x_3822_; 
v_fst_3818_ = lean_ctor_get(v_k_3565_, 0);
v_snd_3819_ = lean_ctor_get(v_k_3565_, 1);
v_fst_3820_ = lean_ctor_get(v_k_3583_, 0);
v_snd_3821_ = lean_ctor_get(v_k_3583_, 1);
v___x_3822_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_fst_3818_, v_fst_3820_);
if (v___x_3822_ == 1)
{
uint8_t v___x_3823_; 
v___x_3823_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_snd_3819_, v_snd_3821_);
v___y_3640_ = v___x_3823_;
goto v___jp_3639_;
}
else
{
v___y_3640_ = v___x_3822_;
goto v___jp_3639_;
}
v___jp_3590_:
{
lean_object* v___x_3598_; lean_object* v___x_3600_; 
v___x_3598_ = lean_nat_add(v___y_3596_, v___y_3597_);
lean_dec(v___y_3597_);
lean_dec(v___y_3596_);
if (v_isShared_3589_ == 0)
{
lean_ctor_set(v___x_3588_, 3, v___y_3595_);
lean_ctor_set(v___x_3588_, 0, v___x_3598_);
v___x_3600_ = v___x_3588_;
goto v_reusejp_3599_;
}
else
{
lean_object* v_reuseFailAlloc_3602_; 
v_reuseFailAlloc_3602_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3602_, 0, v___x_3598_);
lean_ctor_set(v_reuseFailAlloc_3602_, 1, v_k_3583_);
lean_ctor_set(v_reuseFailAlloc_3602_, 2, v_v_3584_);
lean_ctor_set(v_reuseFailAlloc_3602_, 3, v___y_3595_);
lean_ctor_set(v_reuseFailAlloc_3602_, 4, v_r_3586_);
v___x_3600_ = v_reuseFailAlloc_3602_;
goto v_reusejp_3599_;
}
v_reusejp_3599_:
{
lean_object* v___x_3601_; 
v___x_3601_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3601_, 0, v___y_3591_);
lean_ctor_set(v___x_3601_, 1, v___y_3594_);
lean_ctor_set(v___x_3601_, 2, v___y_3593_);
lean_ctor_set(v___x_3601_, 3, v___y_3592_);
lean_ctor_set(v___x_3601_, 4, v___x_3600_);
return v___x_3601_;
}
}
v___jp_3603_:
{
lean_object* v___x_3616_; lean_object* v___x_3617_; lean_object* v___x_3618_; 
v___x_3616_ = lean_nat_add(v___y_3614_, v___y_3615_);
lean_dec(v___y_3615_);
lean_dec(v___y_3614_);
v___x_3617_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3617_, 0, v___x_3616_);
lean_ctor_set(v___x_3617_, 1, v___y_3609_);
lean_ctor_set(v___x_3617_, 2, v___y_3610_);
lean_ctor_set(v___x_3617_, 3, v___y_3613_);
lean_ctor_set(v___x_3617_, 4, v___y_3605_);
v___x_3618_ = lean_nat_add(v___y_3612_, v___y_3611_);
lean_dec(v___y_3611_);
if (!lean_is_scalar(v___y_3608_))
{
lean_object* v_size_3619_; 
v_size_3619_ = lean_ctor_get(v___y_3608_, 0);
lean_inc(v_size_3619_);
v___y_3591_ = v___y_3604_;
v___y_3592_ = v___x_3617_;
v___y_3593_ = v___y_3607_;
v___y_3594_ = v___y_3606_;
v___y_3595_ = v___y_3608_;
v___y_3596_ = v___x_3618_;
v___y_3597_ = v_size_3619_;
goto v___jp_3590_;
}
else
{
lean_object* v___x_3620_; 
v___x_3620_ = lean_unsigned_to_nat(0u);
v___y_3591_ = v___y_3604_;
v___y_3592_ = v___x_3617_;
v___y_3593_ = v___y_3607_;
v___y_3594_ = v___y_3606_;
v___y_3595_ = v___y_3608_;
v___y_3596_ = v___x_3618_;
v___y_3597_ = v___x_3620_;
goto v___jp_3590_;
}
}
v___jp_3621_:
{
lean_object* v___x_3634_; lean_object* v___x_3635_; lean_object* v___x_3636_; 
v___x_3634_ = lean_nat_add(v___y_3627_, v___y_3633_);
lean_dec(v___y_3633_);
lean_dec(v___y_3627_);
v___x_3635_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3635_, 0, v___x_3634_);
lean_ctor_set(v___x_3635_, 1, v_k_3583_);
lean_ctor_set(v___x_3635_, 2, v_v_3584_);
lean_ctor_set(v___x_3635_, 3, v_l_3585_);
lean_ctor_set(v___x_3635_, 4, v___y_3631_);
v___x_3636_ = lean_nat_add(v___y_3622_, v___y_3626_);
lean_dec(v___y_3626_);
if (!lean_is_scalar(v___y_3623_))
{
lean_object* v_size_3637_; 
v_size_3637_ = lean_ctor_get(v___y_3623_, 0);
lean_inc(v_size_3637_);
v___y_3569_ = v___y_3623_;
v___y_3570_ = v___y_3625_;
v___y_3571_ = v___y_3624_;
v___y_3572_ = v___x_3635_;
v___y_3573_ = v___y_3629_;
v___y_3574_ = v___y_3628_;
v___y_3575_ = v___x_3636_;
v___y_3576_ = v___y_3630_;
v___y_3577_ = v___y_3632_;
v___y_3578_ = v_size_3637_;
goto v___jp_3568_;
}
else
{
lean_object* v___x_3638_; 
v___x_3638_ = lean_unsigned_to_nat(0u);
v___y_3569_ = v___y_3623_;
v___y_3570_ = v___y_3625_;
v___y_3571_ = v___y_3624_;
v___y_3572_ = v___x_3635_;
v___y_3573_ = v___y_3629_;
v___y_3574_ = v___y_3628_;
v___y_3575_ = v___x_3636_;
v___y_3576_ = v___y_3630_;
v___y_3577_ = v___y_3632_;
v___y_3578_ = v___x_3638_;
goto v___jp_3568_;
}
}
v___jp_3639_:
{
switch(v___y_3640_)
{
case 0:
{
lean_object* v_impl_3641_; lean_object* v___x_3642_; 
lean_dec(v_size_3582_);
v_impl_3641_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__6___redArg(v_k_3565_, v_v_3566_, v_l_3585_);
v___x_3642_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_3586_))
{
lean_object* v_size_3643_; lean_object* v_size_3644_; lean_object* v_k_3645_; lean_object* v_v_3646_; lean_object* v_l_3647_; lean_object* v_r_3648_; lean_object* v___x_3649_; lean_object* v___x_3650_; uint8_t v___x_3651_; 
v_size_3643_ = lean_ctor_get(v_r_3586_, 0);
v_size_3644_ = lean_ctor_get(v_impl_3641_, 0);
v_k_3645_ = lean_ctor_get(v_impl_3641_, 1);
v_v_3646_ = lean_ctor_get(v_impl_3641_, 2);
v_l_3647_ = lean_ctor_get(v_impl_3641_, 3);
v_r_3648_ = lean_ctor_get(v_impl_3641_, 4);
v___x_3649_ = lean_unsigned_to_nat(3u);
v___x_3650_ = lean_nat_mul(v___x_3649_, v_size_3643_);
v___x_3651_ = lean_nat_dec_lt(v___x_3650_, v_size_3644_);
lean_dec(v___x_3650_);
if (v___x_3651_ == 0)
{
lean_object* v___x_3652_; lean_object* v___x_3653_; lean_object* v___x_3654_; 
lean_del_object(v___x_3588_);
v___x_3652_ = lean_nat_add(v___x_3642_, v_size_3644_);
v___x_3653_ = lean_nat_add(v___x_3652_, v_size_3643_);
lean_dec(v___x_3652_);
v___x_3654_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3654_, 0, v___x_3653_);
lean_ctor_set(v___x_3654_, 1, v_k_3583_);
lean_ctor_set(v___x_3654_, 2, v_v_3584_);
lean_ctor_set(v___x_3654_, 3, v_impl_3641_);
lean_ctor_set(v___x_3654_, 4, v_r_3586_);
return v___x_3654_;
}
else
{
lean_object* v___x_3656_; uint8_t v_isShared_3657_; uint8_t v_isSharedCheck_3680_; 
lean_inc(v_r_3648_);
lean_inc(v_l_3647_);
lean_inc(v_v_3646_);
lean_inc(v_k_3645_);
lean_inc(v_size_3644_);
v_isSharedCheck_3680_ = !lean_is_exclusive(v_impl_3641_);
if (v_isSharedCheck_3680_ == 0)
{
lean_object* v_unused_3681_; lean_object* v_unused_3682_; lean_object* v_unused_3683_; lean_object* v_unused_3684_; lean_object* v_unused_3685_; 
v_unused_3681_ = lean_ctor_get(v_impl_3641_, 4);
lean_dec(v_unused_3681_);
v_unused_3682_ = lean_ctor_get(v_impl_3641_, 3);
lean_dec(v_unused_3682_);
v_unused_3683_ = lean_ctor_get(v_impl_3641_, 2);
lean_dec(v_unused_3683_);
v_unused_3684_ = lean_ctor_get(v_impl_3641_, 1);
lean_dec(v_unused_3684_);
v_unused_3685_ = lean_ctor_get(v_impl_3641_, 0);
lean_dec(v_unused_3685_);
v___x_3656_ = v_impl_3641_;
v_isShared_3657_ = v_isSharedCheck_3680_;
goto v_resetjp_3655_;
}
else
{
lean_dec(v_impl_3641_);
v___x_3656_ = lean_box(0);
v_isShared_3657_ = v_isSharedCheck_3680_;
goto v_resetjp_3655_;
}
v_resetjp_3655_:
{
lean_object* v_size_3658_; lean_object* v_size_3659_; lean_object* v_k_3660_; lean_object* v_v_3661_; lean_object* v_l_3662_; lean_object* v_r_3663_; lean_object* v___x_3664_; lean_object* v___x_3665_; uint8_t v___x_3666_; 
v_size_3658_ = lean_ctor_get(v_l_3647_, 0);
v_size_3659_ = lean_ctor_get(v_r_3648_, 0);
v_k_3660_ = lean_ctor_get(v_r_3648_, 1);
v_v_3661_ = lean_ctor_get(v_r_3648_, 2);
v_l_3662_ = lean_ctor_get(v_r_3648_, 3);
v_r_3663_ = lean_ctor_get(v_r_3648_, 4);
v___x_3664_ = lean_unsigned_to_nat(2u);
v___x_3665_ = lean_nat_mul(v___x_3664_, v_size_3658_);
v___x_3666_ = lean_nat_dec_lt(v_size_3659_, v___x_3665_);
lean_dec(v___x_3665_);
if (v___x_3666_ == 0)
{
lean_object* v___x_3667_; lean_object* v___x_3668_; lean_object* v___x_3669_; 
lean_inc(v_r_3663_);
lean_inc(v_l_3662_);
lean_inc(v_v_3661_);
lean_inc(v_k_3660_);
lean_del_object(v___x_3656_);
lean_dec(v_r_3648_);
v___x_3667_ = lean_nat_add(v___x_3642_, v_size_3644_);
lean_dec(v_size_3644_);
v___x_3668_ = lean_nat_add(v___x_3667_, v_size_3643_);
lean_dec(v___x_3667_);
v___x_3669_ = lean_nat_add(v___x_3642_, v_size_3658_);
if (!lean_is_scalar(v_l_3662_))
{
lean_object* v_size_3670_; 
v_size_3670_ = lean_ctor_get(v_l_3662_, 0);
lean_inc(v_size_3670_);
lean_inc(v_size_3643_);
v___y_3604_ = v___x_3668_;
v___y_3605_ = v_l_3662_;
v___y_3606_ = v_k_3660_;
v___y_3607_ = v_v_3661_;
v___y_3608_ = v_r_3663_;
v___y_3609_ = v_k_3645_;
v___y_3610_ = v_v_3646_;
v___y_3611_ = v_size_3643_;
v___y_3612_ = v___x_3642_;
v___y_3613_ = v_l_3647_;
v___y_3614_ = v___x_3669_;
v___y_3615_ = v_size_3670_;
goto v___jp_3603_;
}
else
{
lean_object* v___x_3671_; 
v___x_3671_ = lean_unsigned_to_nat(0u);
lean_inc(v_size_3643_);
v___y_3604_ = v___x_3668_;
v___y_3605_ = v_l_3662_;
v___y_3606_ = v_k_3660_;
v___y_3607_ = v_v_3661_;
v___y_3608_ = v_r_3663_;
v___y_3609_ = v_k_3645_;
v___y_3610_ = v_v_3646_;
v___y_3611_ = v_size_3643_;
v___y_3612_ = v___x_3642_;
v___y_3613_ = v_l_3647_;
v___y_3614_ = v___x_3669_;
v___y_3615_ = v___x_3671_;
goto v___jp_3603_;
}
}
else
{
lean_object* v___x_3672_; lean_object* v___x_3673_; lean_object* v___x_3674_; lean_object* v___x_3675_; lean_object* v___x_3677_; 
lean_del_object(v___x_3588_);
v___x_3672_ = lean_nat_add(v___x_3642_, v_size_3644_);
lean_dec(v_size_3644_);
v___x_3673_ = lean_nat_add(v___x_3672_, v_size_3643_);
lean_dec(v___x_3672_);
v___x_3674_ = lean_nat_add(v___x_3642_, v_size_3643_);
v___x_3675_ = lean_nat_add(v___x_3674_, v_size_3659_);
lean_dec(v___x_3674_);
if (v_isShared_3657_ == 0)
{
lean_ctor_set(v___x_3656_, 4, v_r_3586_);
lean_ctor_set(v___x_3656_, 3, v_r_3648_);
lean_ctor_set(v___x_3656_, 2, v_v_3584_);
lean_ctor_set(v___x_3656_, 1, v_k_3583_);
lean_ctor_set(v___x_3656_, 0, v___x_3675_);
v___x_3677_ = v___x_3656_;
goto v_reusejp_3676_;
}
else
{
lean_object* v_reuseFailAlloc_3679_; 
v_reuseFailAlloc_3679_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3679_, 0, v___x_3675_);
lean_ctor_set(v_reuseFailAlloc_3679_, 1, v_k_3583_);
lean_ctor_set(v_reuseFailAlloc_3679_, 2, v_v_3584_);
lean_ctor_set(v_reuseFailAlloc_3679_, 3, v_r_3648_);
lean_ctor_set(v_reuseFailAlloc_3679_, 4, v_r_3586_);
v___x_3677_ = v_reuseFailAlloc_3679_;
goto v_reusejp_3676_;
}
v_reusejp_3676_:
{
lean_object* v___x_3678_; 
v___x_3678_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3678_, 0, v___x_3673_);
lean_ctor_set(v___x_3678_, 1, v_k_3645_);
lean_ctor_set(v___x_3678_, 2, v_v_3646_);
lean_ctor_set(v___x_3678_, 3, v_l_3647_);
lean_ctor_set(v___x_3678_, 4, v___x_3677_);
return v___x_3678_;
}
}
}
}
}
else
{
lean_object* v_l_3686_; 
lean_del_object(v___x_3588_);
v_l_3686_ = lean_ctor_get(v_impl_3641_, 3);
if (!lean_is_scalar(v_l_3686_))
{
lean_object* v_r_3687_; lean_object* v_k_3688_; lean_object* v_v_3689_; lean_object* v___x_3691_; uint8_t v_isShared_3692_; uint8_t v_isSharedCheck_3698_; 
lean_inc_ref(v_l_3686_);
v_r_3687_ = lean_ctor_get(v_impl_3641_, 4);
v_k_3688_ = lean_ctor_get(v_impl_3641_, 1);
v_v_3689_ = lean_ctor_get(v_impl_3641_, 2);
v_isSharedCheck_3698_ = !lean_is_exclusive(v_impl_3641_);
if (v_isSharedCheck_3698_ == 0)
{
lean_object* v_unused_3699_; lean_object* v_unused_3700_; 
v_unused_3699_ = lean_ctor_get(v_impl_3641_, 3);
lean_dec(v_unused_3699_);
v_unused_3700_ = lean_ctor_get(v_impl_3641_, 0);
lean_dec(v_unused_3700_);
v___x_3691_ = v_impl_3641_;
v_isShared_3692_ = v_isSharedCheck_3698_;
goto v_resetjp_3690_;
}
else
{
lean_inc(v_r_3687_);
lean_inc(v_v_3689_);
lean_inc(v_k_3688_);
lean_dec(v_impl_3641_);
v___x_3691_ = lean_box(0);
v_isShared_3692_ = v_isSharedCheck_3698_;
goto v_resetjp_3690_;
}
v_resetjp_3690_:
{
lean_object* v___x_3693_; lean_object* v___x_3695_; 
v___x_3693_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_3687_);
if (v_isShared_3692_ == 0)
{
lean_ctor_set(v___x_3691_, 3, v_r_3687_);
lean_ctor_set(v___x_3691_, 2, v_v_3584_);
lean_ctor_set(v___x_3691_, 1, v_k_3583_);
lean_ctor_set(v___x_3691_, 0, v___x_3642_);
v___x_3695_ = v___x_3691_;
goto v_reusejp_3694_;
}
else
{
lean_object* v_reuseFailAlloc_3697_; 
v_reuseFailAlloc_3697_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3697_, 0, v___x_3642_);
lean_ctor_set(v_reuseFailAlloc_3697_, 1, v_k_3583_);
lean_ctor_set(v_reuseFailAlloc_3697_, 2, v_v_3584_);
lean_ctor_set(v_reuseFailAlloc_3697_, 3, v_r_3687_);
lean_ctor_set(v_reuseFailAlloc_3697_, 4, v_r_3687_);
v___x_3695_ = v_reuseFailAlloc_3697_;
goto v_reusejp_3694_;
}
v_reusejp_3694_:
{
lean_object* v___x_3696_; 
v___x_3696_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3696_, 0, v___x_3693_);
lean_ctor_set(v___x_3696_, 1, v_k_3688_);
lean_ctor_set(v___x_3696_, 2, v_v_3689_);
lean_ctor_set(v___x_3696_, 3, v_l_3686_);
lean_ctor_set(v___x_3696_, 4, v___x_3695_);
return v___x_3696_;
}
}
}
else
{
lean_object* v_r_3701_; 
v_r_3701_ = lean_ctor_get(v_impl_3641_, 4);
lean_inc(v_r_3701_);
if (!lean_is_scalar(v_r_3701_))
{
lean_object* v_k_3702_; lean_object* v_v_3703_; lean_object* v___x_3705_; uint8_t v_isShared_3706_; uint8_t v_isSharedCheck_3724_; 
lean_inc(v_l_3686_);
v_k_3702_ = lean_ctor_get(v_impl_3641_, 1);
v_v_3703_ = lean_ctor_get(v_impl_3641_, 2);
v_isSharedCheck_3724_ = !lean_is_exclusive(v_impl_3641_);
if (v_isSharedCheck_3724_ == 0)
{
lean_object* v_unused_3725_; lean_object* v_unused_3726_; lean_object* v_unused_3727_; 
v_unused_3725_ = lean_ctor_get(v_impl_3641_, 4);
lean_dec(v_unused_3725_);
v_unused_3726_ = lean_ctor_get(v_impl_3641_, 3);
lean_dec(v_unused_3726_);
v_unused_3727_ = lean_ctor_get(v_impl_3641_, 0);
lean_dec(v_unused_3727_);
v___x_3705_ = v_impl_3641_;
v_isShared_3706_ = v_isSharedCheck_3724_;
goto v_resetjp_3704_;
}
else
{
lean_inc(v_v_3703_);
lean_inc(v_k_3702_);
lean_dec(v_impl_3641_);
v___x_3705_ = lean_box(0);
v_isShared_3706_ = v_isSharedCheck_3724_;
goto v_resetjp_3704_;
}
v_resetjp_3704_:
{
lean_object* v_k_3707_; lean_object* v_v_3708_; lean_object* v___x_3710_; uint8_t v_isShared_3711_; uint8_t v_isSharedCheck_3720_; 
v_k_3707_ = lean_ctor_get(v_r_3701_, 1);
v_v_3708_ = lean_ctor_get(v_r_3701_, 2);
v_isSharedCheck_3720_ = !lean_is_exclusive(v_r_3701_);
if (v_isSharedCheck_3720_ == 0)
{
lean_object* v_unused_3721_; lean_object* v_unused_3722_; lean_object* v_unused_3723_; 
v_unused_3721_ = lean_ctor_get(v_r_3701_, 4);
lean_dec(v_unused_3721_);
v_unused_3722_ = lean_ctor_get(v_r_3701_, 3);
lean_dec(v_unused_3722_);
v_unused_3723_ = lean_ctor_get(v_r_3701_, 0);
lean_dec(v_unused_3723_);
v___x_3710_ = v_r_3701_;
v_isShared_3711_ = v_isSharedCheck_3720_;
goto v_resetjp_3709_;
}
else
{
lean_inc(v_v_3708_);
lean_inc(v_k_3707_);
lean_dec(v_r_3701_);
v___x_3710_ = lean_box(0);
v_isShared_3711_ = v_isSharedCheck_3720_;
goto v_resetjp_3709_;
}
v_resetjp_3709_:
{
lean_object* v___x_3712_; lean_object* v___x_3714_; 
v___x_3712_ = lean_unsigned_to_nat(3u);
if (v_isShared_3711_ == 0)
{
lean_ctor_set(v___x_3710_, 4, v_l_3686_);
lean_ctor_set(v___x_3710_, 3, v_l_3686_);
lean_ctor_set(v___x_3710_, 2, v_v_3703_);
lean_ctor_set(v___x_3710_, 1, v_k_3702_);
lean_ctor_set(v___x_3710_, 0, v___x_3642_);
v___x_3714_ = v___x_3710_;
goto v_reusejp_3713_;
}
else
{
lean_object* v_reuseFailAlloc_3719_; 
v_reuseFailAlloc_3719_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3719_, 0, v___x_3642_);
lean_ctor_set(v_reuseFailAlloc_3719_, 1, v_k_3702_);
lean_ctor_set(v_reuseFailAlloc_3719_, 2, v_v_3703_);
lean_ctor_set(v_reuseFailAlloc_3719_, 3, v_l_3686_);
lean_ctor_set(v_reuseFailAlloc_3719_, 4, v_l_3686_);
v___x_3714_ = v_reuseFailAlloc_3719_;
goto v_reusejp_3713_;
}
v_reusejp_3713_:
{
lean_object* v___x_3716_; 
if (v_isShared_3706_ == 0)
{
lean_ctor_set(v___x_3705_, 4, v_l_3686_);
lean_ctor_set(v___x_3705_, 2, v_v_3584_);
lean_ctor_set(v___x_3705_, 1, v_k_3583_);
lean_ctor_set(v___x_3705_, 0, v___x_3642_);
v___x_3716_ = v___x_3705_;
goto v_reusejp_3715_;
}
else
{
lean_object* v_reuseFailAlloc_3718_; 
v_reuseFailAlloc_3718_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3718_, 0, v___x_3642_);
lean_ctor_set(v_reuseFailAlloc_3718_, 1, v_k_3583_);
lean_ctor_set(v_reuseFailAlloc_3718_, 2, v_v_3584_);
lean_ctor_set(v_reuseFailAlloc_3718_, 3, v_l_3686_);
lean_ctor_set(v_reuseFailAlloc_3718_, 4, v_l_3686_);
v___x_3716_ = v_reuseFailAlloc_3718_;
goto v_reusejp_3715_;
}
v_reusejp_3715_:
{
lean_object* v___x_3717_; 
v___x_3717_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3717_, 0, v___x_3712_);
lean_ctor_set(v___x_3717_, 1, v_k_3707_);
lean_ctor_set(v___x_3717_, 2, v_v_3708_);
lean_ctor_set(v___x_3717_, 3, v___x_3714_);
lean_ctor_set(v___x_3717_, 4, v___x_3716_);
return v___x_3717_;
}
}
}
}
}
else
{
lean_object* v___x_3728_; lean_object* v___x_3729_; 
v___x_3728_ = lean_unsigned_to_nat(2u);
v___x_3729_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3729_, 0, v___x_3728_);
lean_ctor_set(v___x_3729_, 1, v_k_3583_);
lean_ctor_set(v___x_3729_, 2, v_v_3584_);
lean_ctor_set(v___x_3729_, 3, v_impl_3641_);
lean_ctor_set(v___x_3729_, 4, v_r_3701_);
return v___x_3729_;
}
}
}
}
case 1:
{
lean_object* v___x_3730_; 
lean_del_object(v___x_3588_);
lean_dec(v_v_3584_);
lean_dec(v_k_3583_);
v___x_3730_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3730_, 0, v_size_3582_);
lean_ctor_set(v___x_3730_, 1, v_k_3565_);
lean_ctor_set(v___x_3730_, 2, v_v_3566_);
lean_ctor_set(v___x_3730_, 3, v_l_3585_);
lean_ctor_set(v___x_3730_, 4, v_r_3586_);
return v___x_3730_;
}
case 2:
{
lean_object* v_impl_3731_; lean_object* v___x_3732_; 
lean_del_object(v___x_3588_);
lean_dec(v_size_3582_);
v_impl_3731_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__6___redArg(v_k_3565_, v_v_3566_, v_r_3586_);
v___x_3732_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_3585_))
{
lean_object* v_size_3733_; lean_object* v_size_3734_; lean_object* v_k_3735_; lean_object* v_v_3736_; lean_object* v_l_3737_; lean_object* v_r_3738_; lean_object* v___x_3739_; lean_object* v___x_3740_; uint8_t v___x_3741_; 
v_size_3733_ = lean_ctor_get(v_l_3585_, 0);
v_size_3734_ = lean_ctor_get(v_impl_3731_, 0);
v_k_3735_ = lean_ctor_get(v_impl_3731_, 1);
v_v_3736_ = lean_ctor_get(v_impl_3731_, 2);
v_l_3737_ = lean_ctor_get(v_impl_3731_, 3);
v_r_3738_ = lean_ctor_get(v_impl_3731_, 4);
v___x_3739_ = lean_unsigned_to_nat(3u);
v___x_3740_ = lean_nat_mul(v___x_3739_, v_size_3733_);
v___x_3741_ = lean_nat_dec_lt(v___x_3740_, v_size_3734_);
lean_dec(v___x_3740_);
if (v___x_3741_ == 0)
{
lean_object* v___x_3742_; lean_object* v___x_3743_; lean_object* v___x_3744_; 
v___x_3742_ = lean_nat_add(v___x_3732_, v_size_3733_);
v___x_3743_ = lean_nat_add(v___x_3742_, v_size_3734_);
lean_dec(v___x_3742_);
v___x_3744_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3744_, 0, v___x_3743_);
lean_ctor_set(v___x_3744_, 1, v_k_3583_);
lean_ctor_set(v___x_3744_, 2, v_v_3584_);
lean_ctor_set(v___x_3744_, 3, v_l_3585_);
lean_ctor_set(v___x_3744_, 4, v_impl_3731_);
return v___x_3744_;
}
else
{
lean_object* v___x_3746_; uint8_t v_isShared_3747_; uint8_t v_isSharedCheck_3768_; 
lean_inc(v_r_3738_);
lean_inc(v_l_3737_);
lean_inc(v_v_3736_);
lean_inc(v_k_3735_);
lean_inc(v_size_3734_);
v_isSharedCheck_3768_ = !lean_is_exclusive(v_impl_3731_);
if (v_isSharedCheck_3768_ == 0)
{
lean_object* v_unused_3769_; lean_object* v_unused_3770_; lean_object* v_unused_3771_; lean_object* v_unused_3772_; lean_object* v_unused_3773_; 
v_unused_3769_ = lean_ctor_get(v_impl_3731_, 4);
lean_dec(v_unused_3769_);
v_unused_3770_ = lean_ctor_get(v_impl_3731_, 3);
lean_dec(v_unused_3770_);
v_unused_3771_ = lean_ctor_get(v_impl_3731_, 2);
lean_dec(v_unused_3771_);
v_unused_3772_ = lean_ctor_get(v_impl_3731_, 1);
lean_dec(v_unused_3772_);
v_unused_3773_ = lean_ctor_get(v_impl_3731_, 0);
lean_dec(v_unused_3773_);
v___x_3746_ = v_impl_3731_;
v_isShared_3747_ = v_isSharedCheck_3768_;
goto v_resetjp_3745_;
}
else
{
lean_dec(v_impl_3731_);
v___x_3746_ = lean_box(0);
v_isShared_3747_ = v_isSharedCheck_3768_;
goto v_resetjp_3745_;
}
v_resetjp_3745_:
{
lean_object* v_size_3748_; lean_object* v_k_3749_; lean_object* v_v_3750_; lean_object* v_l_3751_; lean_object* v_r_3752_; lean_object* v_size_3753_; lean_object* v___x_3754_; lean_object* v___x_3755_; uint8_t v___x_3756_; 
v_size_3748_ = lean_ctor_get(v_l_3737_, 0);
v_k_3749_ = lean_ctor_get(v_l_3737_, 1);
v_v_3750_ = lean_ctor_get(v_l_3737_, 2);
v_l_3751_ = lean_ctor_get(v_l_3737_, 3);
v_r_3752_ = lean_ctor_get(v_l_3737_, 4);
v_size_3753_ = lean_ctor_get(v_r_3738_, 0);
v___x_3754_ = lean_unsigned_to_nat(2u);
v___x_3755_ = lean_nat_mul(v___x_3754_, v_size_3753_);
v___x_3756_ = lean_nat_dec_lt(v_size_3748_, v___x_3755_);
lean_dec(v___x_3755_);
if (v___x_3756_ == 0)
{
lean_object* v___x_3757_; lean_object* v___x_3758_; 
lean_inc(v_size_3753_);
lean_inc(v_r_3752_);
lean_inc(v_l_3751_);
lean_inc(v_v_3750_);
lean_inc(v_k_3749_);
lean_del_object(v___x_3746_);
lean_dec(v_l_3737_);
v___x_3757_ = lean_nat_add(v___x_3732_, v_size_3733_);
v___x_3758_ = lean_nat_add(v___x_3757_, v_size_3734_);
lean_dec(v_size_3734_);
if (!lean_is_scalar(v_l_3751_))
{
lean_object* v_size_3759_; 
v_size_3759_ = lean_ctor_get(v_l_3751_, 0);
lean_inc(v_size_3759_);
v___y_3622_ = v___x_3732_;
v___y_3623_ = v_r_3752_;
v___y_3624_ = v_k_3735_;
v___y_3625_ = v___x_3758_;
v___y_3626_ = v_size_3753_;
v___y_3627_ = v___x_3757_;
v___y_3628_ = v_r_3738_;
v___y_3629_ = v_v_3750_;
v___y_3630_ = v_v_3736_;
v___y_3631_ = v_l_3751_;
v___y_3632_ = v_k_3749_;
v___y_3633_ = v_size_3759_;
goto v___jp_3621_;
}
else
{
lean_object* v___x_3760_; 
v___x_3760_ = lean_unsigned_to_nat(0u);
v___y_3622_ = v___x_3732_;
v___y_3623_ = v_r_3752_;
v___y_3624_ = v_k_3735_;
v___y_3625_ = v___x_3758_;
v___y_3626_ = v_size_3753_;
v___y_3627_ = v___x_3757_;
v___y_3628_ = v_r_3738_;
v___y_3629_ = v_v_3750_;
v___y_3630_ = v_v_3736_;
v___y_3631_ = v_l_3751_;
v___y_3632_ = v_k_3749_;
v___y_3633_ = v___x_3760_;
goto v___jp_3621_;
}
}
else
{
lean_object* v___x_3761_; lean_object* v___x_3762_; lean_object* v___x_3763_; lean_object* v___x_3765_; 
v___x_3761_ = lean_nat_add(v___x_3732_, v_size_3733_);
v___x_3762_ = lean_nat_add(v___x_3761_, v_size_3734_);
lean_dec(v_size_3734_);
v___x_3763_ = lean_nat_add(v___x_3761_, v_size_3748_);
lean_dec(v___x_3761_);
if (v_isShared_3747_ == 0)
{
lean_ctor_set(v___x_3746_, 4, v_l_3737_);
lean_ctor_set(v___x_3746_, 3, v_l_3585_);
lean_ctor_set(v___x_3746_, 2, v_v_3584_);
lean_ctor_set(v___x_3746_, 1, v_k_3583_);
lean_ctor_set(v___x_3746_, 0, v___x_3763_);
v___x_3765_ = v___x_3746_;
goto v_reusejp_3764_;
}
else
{
lean_object* v_reuseFailAlloc_3767_; 
v_reuseFailAlloc_3767_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3767_, 0, v___x_3763_);
lean_ctor_set(v_reuseFailAlloc_3767_, 1, v_k_3583_);
lean_ctor_set(v_reuseFailAlloc_3767_, 2, v_v_3584_);
lean_ctor_set(v_reuseFailAlloc_3767_, 3, v_l_3585_);
lean_ctor_set(v_reuseFailAlloc_3767_, 4, v_l_3737_);
v___x_3765_ = v_reuseFailAlloc_3767_;
goto v_reusejp_3764_;
}
v_reusejp_3764_:
{
lean_object* v___x_3766_; 
v___x_3766_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3766_, 0, v___x_3762_);
lean_ctor_set(v___x_3766_, 1, v_k_3735_);
lean_ctor_set(v___x_3766_, 2, v_v_3736_);
lean_ctor_set(v___x_3766_, 3, v___x_3765_);
lean_ctor_set(v___x_3766_, 4, v_r_3738_);
return v___x_3766_;
}
}
}
}
}
else
{
lean_object* v_l_3774_; 
v_l_3774_ = lean_ctor_get(v_impl_3731_, 3);
lean_inc(v_l_3774_);
if (!lean_is_scalar(v_l_3774_))
{
lean_object* v_r_3775_; lean_object* v_k_3776_; lean_object* v_v_3777_; lean_object* v___x_3779_; uint8_t v_isShared_3780_; uint8_t v_isSharedCheck_3798_; 
v_r_3775_ = lean_ctor_get(v_impl_3731_, 4);
v_k_3776_ = lean_ctor_get(v_impl_3731_, 1);
v_v_3777_ = lean_ctor_get(v_impl_3731_, 2);
v_isSharedCheck_3798_ = !lean_is_exclusive(v_impl_3731_);
if (v_isSharedCheck_3798_ == 0)
{
lean_object* v_unused_3799_; lean_object* v_unused_3800_; 
v_unused_3799_ = lean_ctor_get(v_impl_3731_, 3);
lean_dec(v_unused_3799_);
v_unused_3800_ = lean_ctor_get(v_impl_3731_, 0);
lean_dec(v_unused_3800_);
v___x_3779_ = v_impl_3731_;
v_isShared_3780_ = v_isSharedCheck_3798_;
goto v_resetjp_3778_;
}
else
{
lean_inc(v_r_3775_);
lean_inc(v_v_3777_);
lean_inc(v_k_3776_);
lean_dec(v_impl_3731_);
v___x_3779_ = lean_box(0);
v_isShared_3780_ = v_isSharedCheck_3798_;
goto v_resetjp_3778_;
}
v_resetjp_3778_:
{
lean_object* v_k_3781_; lean_object* v_v_3782_; lean_object* v___x_3784_; uint8_t v_isShared_3785_; uint8_t v_isSharedCheck_3794_; 
v_k_3781_ = lean_ctor_get(v_l_3774_, 1);
v_v_3782_ = lean_ctor_get(v_l_3774_, 2);
v_isSharedCheck_3794_ = !lean_is_exclusive(v_l_3774_);
if (v_isSharedCheck_3794_ == 0)
{
lean_object* v_unused_3795_; lean_object* v_unused_3796_; lean_object* v_unused_3797_; 
v_unused_3795_ = lean_ctor_get(v_l_3774_, 4);
lean_dec(v_unused_3795_);
v_unused_3796_ = lean_ctor_get(v_l_3774_, 3);
lean_dec(v_unused_3796_);
v_unused_3797_ = lean_ctor_get(v_l_3774_, 0);
lean_dec(v_unused_3797_);
v___x_3784_ = v_l_3774_;
v_isShared_3785_ = v_isSharedCheck_3794_;
goto v_resetjp_3783_;
}
else
{
lean_inc(v_v_3782_);
lean_inc(v_k_3781_);
lean_dec(v_l_3774_);
v___x_3784_ = lean_box(0);
v_isShared_3785_ = v_isSharedCheck_3794_;
goto v_resetjp_3783_;
}
v_resetjp_3783_:
{
lean_object* v___x_3786_; lean_object* v___x_3788_; 
v___x_3786_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_3775_, 2);
if (v_isShared_3785_ == 0)
{
lean_ctor_set(v___x_3784_, 4, v_r_3775_);
lean_ctor_set(v___x_3784_, 3, v_r_3775_);
lean_ctor_set(v___x_3784_, 2, v_v_3584_);
lean_ctor_set(v___x_3784_, 1, v_k_3583_);
lean_ctor_set(v___x_3784_, 0, v___x_3732_);
v___x_3788_ = v___x_3784_;
goto v_reusejp_3787_;
}
else
{
lean_object* v_reuseFailAlloc_3793_; 
v_reuseFailAlloc_3793_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3793_, 0, v___x_3732_);
lean_ctor_set(v_reuseFailAlloc_3793_, 1, v_k_3583_);
lean_ctor_set(v_reuseFailAlloc_3793_, 2, v_v_3584_);
lean_ctor_set(v_reuseFailAlloc_3793_, 3, v_r_3775_);
lean_ctor_set(v_reuseFailAlloc_3793_, 4, v_r_3775_);
v___x_3788_ = v_reuseFailAlloc_3793_;
goto v_reusejp_3787_;
}
v_reusejp_3787_:
{
lean_object* v___x_3790_; 
lean_inc(v_r_3775_);
if (v_isShared_3780_ == 0)
{
lean_ctor_set(v___x_3779_, 3, v_r_3775_);
lean_ctor_set(v___x_3779_, 0, v___x_3732_);
v___x_3790_ = v___x_3779_;
goto v_reusejp_3789_;
}
else
{
lean_object* v_reuseFailAlloc_3792_; 
v_reuseFailAlloc_3792_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3792_, 0, v___x_3732_);
lean_ctor_set(v_reuseFailAlloc_3792_, 1, v_k_3776_);
lean_ctor_set(v_reuseFailAlloc_3792_, 2, v_v_3777_);
lean_ctor_set(v_reuseFailAlloc_3792_, 3, v_r_3775_);
lean_ctor_set(v_reuseFailAlloc_3792_, 4, v_r_3775_);
v___x_3790_ = v_reuseFailAlloc_3792_;
goto v_reusejp_3789_;
}
v_reusejp_3789_:
{
lean_object* v___x_3791_; 
v___x_3791_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3791_, 0, v___x_3786_);
lean_ctor_set(v___x_3791_, 1, v_k_3781_);
lean_ctor_set(v___x_3791_, 2, v_v_3782_);
lean_ctor_set(v___x_3791_, 3, v___x_3788_);
lean_ctor_set(v___x_3791_, 4, v___x_3790_);
return v___x_3791_;
}
}
}
}
}
else
{
lean_object* v_r_3801_; 
v_r_3801_ = lean_ctor_get(v_impl_3731_, 4);
lean_inc(v_r_3801_);
if (!lean_is_scalar(v_r_3801_))
{
lean_object* v_k_3802_; lean_object* v_v_3803_; lean_object* v___x_3805_; uint8_t v_isShared_3806_; uint8_t v_isSharedCheck_3812_; 
v_k_3802_ = lean_ctor_get(v_impl_3731_, 1);
v_v_3803_ = lean_ctor_get(v_impl_3731_, 2);
v_isSharedCheck_3812_ = !lean_is_exclusive(v_impl_3731_);
if (v_isSharedCheck_3812_ == 0)
{
lean_object* v_unused_3813_; lean_object* v_unused_3814_; lean_object* v_unused_3815_; 
v_unused_3813_ = lean_ctor_get(v_impl_3731_, 4);
lean_dec(v_unused_3813_);
v_unused_3814_ = lean_ctor_get(v_impl_3731_, 3);
lean_dec(v_unused_3814_);
v_unused_3815_ = lean_ctor_get(v_impl_3731_, 0);
lean_dec(v_unused_3815_);
v___x_3805_ = v_impl_3731_;
v_isShared_3806_ = v_isSharedCheck_3812_;
goto v_resetjp_3804_;
}
else
{
lean_inc(v_v_3803_);
lean_inc(v_k_3802_);
lean_dec(v_impl_3731_);
v___x_3805_ = lean_box(0);
v_isShared_3806_ = v_isSharedCheck_3812_;
goto v_resetjp_3804_;
}
v_resetjp_3804_:
{
lean_object* v___x_3807_; lean_object* v___x_3809_; 
v___x_3807_ = lean_unsigned_to_nat(3u);
if (v_isShared_3806_ == 0)
{
lean_ctor_set(v___x_3805_, 4, v_l_3774_);
lean_ctor_set(v___x_3805_, 2, v_v_3584_);
lean_ctor_set(v___x_3805_, 1, v_k_3583_);
lean_ctor_set(v___x_3805_, 0, v___x_3732_);
v___x_3809_ = v___x_3805_;
goto v_reusejp_3808_;
}
else
{
lean_object* v_reuseFailAlloc_3811_; 
v_reuseFailAlloc_3811_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3811_, 0, v___x_3732_);
lean_ctor_set(v_reuseFailAlloc_3811_, 1, v_k_3583_);
lean_ctor_set(v_reuseFailAlloc_3811_, 2, v_v_3584_);
lean_ctor_set(v_reuseFailAlloc_3811_, 3, v_l_3774_);
lean_ctor_set(v_reuseFailAlloc_3811_, 4, v_l_3774_);
v___x_3809_ = v_reuseFailAlloc_3811_;
goto v_reusejp_3808_;
}
v_reusejp_3808_:
{
lean_object* v___x_3810_; 
v___x_3810_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3810_, 0, v___x_3807_);
lean_ctor_set(v___x_3810_, 1, v_k_3802_);
lean_ctor_set(v___x_3810_, 2, v_v_3803_);
lean_ctor_set(v___x_3810_, 3, v___x_3809_);
lean_ctor_set(v___x_3810_, 4, v_r_3801_);
return v___x_3810_;
}
}
}
else
{
lean_object* v___x_3816_; lean_object* v___x_3817_; 
v___x_3816_ = lean_unsigned_to_nat(2u);
v___x_3817_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3817_, 0, v___x_3816_);
lean_ctor_set(v___x_3817_, 1, v_k_3583_);
lean_ctor_set(v___x_3817_, 2, v_v_3584_);
lean_ctor_set(v___x_3817_, 3, v_r_3801_);
lean_ctor_set(v___x_3817_, 4, v_impl_3731_);
return v___x_3817_;
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
}
else
{
lean_object* v___x_3825_; lean_object* v___x_3826_; 
v___x_3825_ = lean_unsigned_to_nat(1u);
v___x_3826_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3826_, 0, v___x_3825_);
lean_ctor_set(v___x_3826_, 1, v_k_3565_);
lean_ctor_set(v___x_3826_, 2, v_v_3566_);
lean_ctor_set(v___x_3826_, 3, v_t_3567_);
lean_ctor_set(v___x_3826_, 4, v_t_3567_);
return v___x_3826_;
}
v___jp_3568_:
{
lean_object* v___x_3579_; lean_object* v___x_3580_; lean_object* v___x_3581_; 
v___x_3579_ = lean_nat_add(v___y_3575_, v___y_3578_);
lean_dec(v___y_3578_);
lean_dec(v___y_3575_);
v___x_3580_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3580_, 0, v___x_3579_);
lean_ctor_set(v___x_3580_, 1, v___y_3571_);
lean_ctor_set(v___x_3580_, 2, v___y_3576_);
lean_ctor_set(v___x_3580_, 3, v___y_3569_);
lean_ctor_set(v___x_3580_, 4, v___y_3574_);
v___x_3581_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3581_, 0, v___y_3570_);
lean_ctor_set(v___x_3581_, 1, v___y_3577_);
lean_ctor_set(v___x_3581_, 2, v___y_3573_);
lean_ctor_set(v___x_3581_, 3, v___y_3572_);
lean_ctor_set(v___x_3581_, 4, v___x_3580_);
return v___x_3581_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__5___redArg(lean_object* v_t_3827_, lean_object* v_k_3828_, lean_object* v_fallback_3829_){
_start:
{
if (!lean_is_scalar(v_t_3827_))
{
lean_object* v_k_3830_; lean_object* v_v_3831_; lean_object* v_l_3832_; lean_object* v_r_3833_; uint8_t v___y_3835_; lean_object* v_fst_3838_; lean_object* v_snd_3839_; lean_object* v_fst_3840_; lean_object* v_snd_3841_; uint8_t v___x_3842_; 
v_k_3830_ = lean_ctor_get(v_t_3827_, 1);
v_v_3831_ = lean_ctor_get(v_t_3827_, 2);
v_l_3832_ = lean_ctor_get(v_t_3827_, 3);
v_r_3833_ = lean_ctor_get(v_t_3827_, 4);
v_fst_3838_ = lean_ctor_get(v_k_3828_, 0);
v_snd_3839_ = lean_ctor_get(v_k_3828_, 1);
v_fst_3840_ = lean_ctor_get(v_k_3830_, 0);
v_snd_3841_ = lean_ctor_get(v_k_3830_, 1);
v___x_3842_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_fst_3838_, v_fst_3840_);
if (v___x_3842_ == 1)
{
uint8_t v___x_3843_; 
v___x_3843_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_snd_3839_, v_snd_3841_);
v___y_3835_ = v___x_3843_;
goto v___jp_3834_;
}
else
{
v___y_3835_ = v___x_3842_;
goto v___jp_3834_;
}
v___jp_3834_:
{
switch(v___y_3835_)
{
case 0:
{
v_t_3827_ = v_l_3832_;
goto _start;
}
case 1:
{
lean_inc(v_v_3831_);
return v_v_3831_;
}
case 2:
{
v_t_3827_ = v_r_3833_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_inc(v_fallback_3829_);
return v_fallback_3829_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__5___redArg___boxed(lean_object* v_t_3844_, lean_object* v_k_3845_, lean_object* v_fallback_3846_){
_start:
{
lean_object* v_res_3847_; 
v_res_3847_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__5___redArg(v_t_3844_, v_k_3845_, v_fallback_3846_);
lean_dec(v_fallback_3846_);
lean_dec_ref(v_k_3845_);
lean_dec(v_t_3844_);
return v_res_3847_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__7(lean_object* v___x_3848_, lean_object* v_as_3849_, size_t v_sz_3850_, size_t v_i_3851_, lean_object* v_b_3852_, lean_object* v___y_3853_, lean_object* v___y_3854_){
_start:
{
uint8_t v___x_3856_; 
v___x_3856_ = lean_usize_dec_lt(v_i_3851_, v_sz_3850_);
if (v___x_3856_ == 0)
{
uint8_t v_tag_3857_; 
lean_dec(v___x_3848_);
v_tag_3857_ = 0;
struct lean_results_1 _res = {v_b_3852_, v_tag_3857_};
return _res;
}
else
{
lean_object* v_a_3858_; lean_object* v_fst_3859_; lean_object* v___x_3861_; uint8_t v_isShared_3862_; uint8_t v_isSharedCheck_3881_; 
v_a_3858_ = lean_array_uget(v_as_3849_, v_i_3851_);
v_fst_3859_ = lean_ctor_get(v_a_3858_, 0);
v_isSharedCheck_3881_ = !lean_is_exclusive(v_a_3858_);
if (v_isSharedCheck_3881_ == 0)
{
lean_object* v_unused_3882_; 
v_unused_3882_ = lean_ctor_get(v_a_3858_, 1);
lean_dec(v_unused_3882_);
v___x_3861_ = v_a_3858_;
v_isShared_3862_ = v_isSharedCheck_3881_;
goto v_resetjp_3860_;
}
else
{
lean_inc(v_fst_3859_);
lean_dec(v_a_3858_);
v___x_3861_ = lean_box(0);
v_isShared_3862_ = v_isSharedCheck_3881_;
goto v_resetjp_3860_;
}
v_resetjp_3860_:
{
lean_object* v___x_3863_; lean_object* v___y_3864_; uint8_t v___y_3865_; 
v___x_3863_ = lean_unsigned_to_nat(0u);
lean_inc(v_fst_3859_);
{
struct lean_results_1 _res = l_Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0(v_fst_3859_, v___y_3853_, v___y_3854_);
v___y_3864_ = _res.v0;
v___y_3865_ = _res.v1;
}
if (v___y_3865_ == 0)
{
lean_object* v___y_3867_; 
if (!lean_is_scalar(v___y_3864_))
{
lean_object* v_val_3879_; 
v_val_3879_ = lean_ctor_get(v___y_3864_, 0);
lean_inc(v_val_3879_);
lean_dec_ref_known(v___y_3864_, 1);
v___y_3867_ = v_val_3879_;
goto v___jp_3866_;
}
else
{
lean_inc(v___x_3848_);
v___y_3867_ = v___x_3848_;
goto v___jp_3866_;
}
v___jp_3866_:
{
lean_object* v___x_3869_; 
if (v_isShared_3862_ == 0)
{
lean_ctor_set(v___x_3861_, 1, v_fst_3859_);
lean_ctor_set(v___x_3861_, 0, v___y_3867_);
v___x_3869_ = v___x_3861_;
goto v_reusejp_3868_;
}
else
{
lean_object* v_reuseFailAlloc_3878_; 
v_reuseFailAlloc_3878_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3878_, 0, v___y_3867_);
lean_ctor_set(v_reuseFailAlloc_3878_, 1, v_fst_3859_);
v___x_3869_ = v_reuseFailAlloc_3878_;
goto v_reusejp_3868_;
}
v_reusejp_3868_:
{
lean_object* v___x_3870_; lean_object* v___x_3871_; lean_object* v___x_3872_; lean_object* v___x_3873_; size_t v___x_3874_; size_t v___x_3875_; 
v___x_3870_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__5___redArg(v_b_3852_, v___x_3869_, v___x_3863_);
v___x_3871_ = lean_unsigned_to_nat(1u);
v___x_3872_ = lean_nat_add(v___x_3870_, v___x_3871_);
lean_dec(v___x_3870_);
v___x_3873_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__6___redArg(v___x_3869_, v___x_3872_, v_b_3852_);
v___x_3874_ = ((size_t)1ULL);
v___x_3875_ = lean_usize_add(v_i_3851_, v___x_3874_);
v_i_3851_ = v___x_3875_;
v_b_3852_ = v___x_3873_;
goto _start;
}
}
}
else
{
uint8_t v_tag_3880_; 
lean_del_object(v___x_3861_);
lean_dec(v_fst_3859_);
lean_dec(v_b_3852_);
lean_dec(v___x_3848_);
v_tag_3880_ = 1;
struct lean_results_1 _res = {v___y_3864_, v_tag_3880_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__7___boxed(lean_object* v___x_3883_, lean_object* v_as_3884_, lean_object* v_sz_3885_, lean_object* v_i_3886_, lean_object* v_b_3887_, lean_object* v___y_3888_, lean_object* v___y_3889_, lean_object* v___y_3890_){
_start:
{
size_t v_sz_boxed_3891_; size_t v_i_boxed_3892_; lean_object* v_res_3893_; 
v_sz_boxed_3891_ = lean_unbox_usize(v_sz_3885_);
lean_dec(v_sz_3885_);
v_i_boxed_3892_ = lean_unbox_usize(v_i_3886_);
lean_dec(v_i_3886_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__7(v___x_3883_, v_as_3884_, v_sz_boxed_3891_, v_i_boxed_3892_, v_b_3887_, v___y_3888_, v___y_3889_);
v_res_3893_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3893_, 0, _res.v0);
}
lean_dec(v___y_3889_);
lean_dec_ref(v___y_3888_);
lean_dec_ref(v_as_3884_);
return v_res_3893_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__8___redArg(lean_object* v_fst_3894_, lean_object* v_init_3895_, lean_object* v_x_3896_){
_start:
{
if (!lean_is_scalar(v_x_3896_))
{
lean_object* v_k_3898_; lean_object* v_v_3899_; lean_object* v_l_3900_; lean_object* v_r_3901_; uint8_t v___x_3902_; lean_object* v___y_3903_; uint8_t v___y_3904_; lean_object* v_a_3905_; lean_object* v_fst_3906_; lean_object* v_snd_3907_; lean_object* v___x_3909_; uint8_t v_isShared_3910_; uint8_t v_isSharedCheck_3922_; 
v_k_3898_ = lean_ctor_get(v_x_3896_, 1);
lean_inc(v_k_3898_);
v_v_3899_ = lean_ctor_get(v_x_3896_, 2);
lean_inc(v_v_3899_);
v_l_3900_ = lean_ctor_get(v_x_3896_, 3);
lean_inc(v_l_3900_);
v_r_3901_ = lean_ctor_get(v_x_3896_, 4);
lean_inc(v_r_3901_);
lean_dec_ref_known(v_x_3896_, 5);
v___x_3902_ = 1;
lean_inc_ref(v_fst_3894_);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__8___redArg(v_fst_3894_, v_init_3895_, v_l_3900_);
v___y_3903_ = _res.v0;
v___y_3904_ = _res.v1;
}
v_a_3905_ = lean_ctor_get(v___y_3903_, 0);
lean_inc(v_a_3905_);
lean_dec(v___y_3903_);
v_fst_3906_ = lean_ctor_get(v_k_3898_, 0);
v_snd_3907_ = lean_ctor_get(v_k_3898_, 1);
v_isSharedCheck_3922_ = !lean_is_exclusive(v_k_3898_);
if (v_isSharedCheck_3922_ == 0)
{
v___x_3909_ = v_k_3898_;
v_isShared_3910_ = v_isSharedCheck_3922_;
goto v_resetjp_3908_;
}
else
{
lean_inc(v_snd_3907_);
lean_inc(v_fst_3906_);
lean_dec(v_k_3898_);
v___x_3909_ = lean_box(0);
v_isShared_3910_ = v_isSharedCheck_3922_;
goto v_resetjp_3908_;
}
v_resetjp_3908_:
{
lean_object* v_optName_3911_; lean_object* v___x_3912_; lean_object* v___x_3914_; 
v_optName_3911_ = lean_ctor_get(v_fst_3894_, 1);
lean_inc(v_optName_3911_);
v___x_3912_ = l_Lean_Name_toString(v_optName_3911_, v___x_3902_);
if (v_isShared_3910_ == 0)
{
lean_ctor_set_tag(v___x_3909_, 1);
v___x_3914_ = v___x_3909_;
goto v_reusejp_3913_;
}
else
{
lean_object* v_reuseFailAlloc_3921_; 
v_reuseFailAlloc_3921_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3921_, 0, v_fst_3906_);
lean_ctor_set(v_reuseFailAlloc_3921_, 1, v_snd_3907_);
v___x_3914_ = v_reuseFailAlloc_3921_;
goto v_reusejp_3913_;
}
v_reusejp_3913_:
{
double v___x_3915_; lean_object* v___x_3916_; lean_object* v___x_3917_; lean_object* v___x_3918_; 
v___x_3915_ = lean_float_of_nat(v_v_3899_);
lean_dec(v_v_3899_);
v___x_3916_ = lean_alloc_ctor(0, 0, 8);
lean_ctor_set_float(v___x_3916_, 0, v___x_3915_);
v___x_3917_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3917_, 0, v___x_3912_);
lean_ctor_set(v___x_3917_, 1, v___x_3914_);
lean_ctor_set(v___x_3917_, 2, v___x_3916_);
v___x_3918_ = lean_array_push(v_a_3905_, v___x_3917_);
v_init_3895_ = v___x_3918_;
v_x_3896_ = v_r_3901_;
goto _start;
}
}
}
else
{
lean_object* v___x_3923_; uint8_t v_tag_3924_; 
lean_dec_ref(v_fst_3894_);
v___x_3923_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3923_, 0, v_init_3895_);
v_tag_3924_ = 0;
struct lean_results_1 _res = {v___x_3923_, v_tag_3924_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__8___redArg___boxed(lean_object* v_fst_3925_, lean_object* v_init_3926_, lean_object* v_x_3927_, lean_object* v___y_3928_){
_start:
{
lean_object* v_res_3929_; 
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__8___redArg(v_fst_3925_, v_init_3926_, v_x_3927_);
v_res_3929_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3929_, 0, _res.v0);
}
return v_res_3929_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__9(lean_object* v___x_3930_, lean_object* v_as_3931_, size_t v_sz_3932_, size_t v_i_3933_, lean_object* v_b_3934_, lean_object* v___y_3935_, lean_object* v___y_3936_){
_start:
{
lean_object* v_a_3939_; uint8_t v___x_3944_; 
v___x_3944_ = lean_usize_dec_lt(v_i_3933_, v_sz_3932_);
if (v___x_3944_ == 0)
{
uint8_t v_tag_3945_; 
lean_dec(v___x_3930_);
v_tag_3945_ = 0;
struct lean_results_1 _res = {v_b_3934_, v_tag_3945_};
return _res;
}
else
{
lean_object* v_a_3946_; lean_object* v_snd_3947_; lean_object* v_fst_3948_; lean_object* v_size_3949_; lean_object* v_buckets_3950_; lean_object* v___x_3951_; lean_object* v___y_3953_; lean_object* v___x_3963_; lean_object* v___x_3964_; lean_object* v___x_3965_; uint8_t v___x_3966_; 
v_a_3946_ = lean_array_uget_borrowed(v_as_3931_, v_i_3933_);
v_snd_3947_ = lean_ctor_get(v_a_3946_, 1);
v_fst_3948_ = lean_ctor_get(v_a_3946_, 0);
v_size_3949_ = lean_ctor_get(v_snd_3947_, 0);
v_buckets_3950_ = lean_ctor_get(v_snd_3947_, 1);
v___x_3951_ = lean_box(1);
v___x_3963_ = lean_mk_empty_array_with_capacity(v_size_3949_);
v___x_3964_ = lean_unsigned_to_nat(0u);
v___x_3965_ = lean_array_get_size(v_buckets_3950_);
v___x_3966_ = lean_nat_dec_lt(v___x_3964_, v___x_3965_);
if (v___x_3966_ == 0)
{
v___y_3953_ = v___x_3963_;
goto v___jp_3952_;
}
else
{
size_t v___x_3967_; size_t v___x_3968_; lean_object* v___x_3969_; 
v___x_3967_ = ((size_t)0ULL);
v___x_3968_ = lean_usize_of_nat(v___x_3965_);
v___x_3969_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__3(v_buckets_3950_, v___x_3967_, v___x_3968_, v___x_3963_);
v___y_3953_ = v___x_3969_;
goto v___jp_3952_;
}
v___jp_3952_:
{
size_t v_sz_3954_; size_t v___x_3955_; lean_object* v___y_3956_; uint8_t v___y_3957_; 
v_sz_3954_ = lean_array_size(v___y_3953_);
v___x_3955_ = ((size_t)0ULL);
lean_inc(v___x_3930_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__7(v___x_3930_, v___y_3953_, v_sz_3954_, v___x_3955_, v___x_3951_, v___y_3935_, v___y_3936_);
v___y_3956_ = _res.v0;
v___y_3957_ = _res.v1;
}
lean_dec_ref(v___y_3953_);
if (v___y_3957_ == 0)
{
lean_object* v___y_3958_; uint8_t v___y_3959_; 
lean_inc(v_fst_3948_);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__8___redArg(v_fst_3948_, v_b_3934_, v___y_3956_);
v___y_3958_ = _res.v0;
v___y_3959_ = _res.v1;
}
if (v___y_3959_ == 0)
{
lean_object* v_a_3960_; 
v_a_3960_ = lean_ctor_get(v___y_3958_, 0);
lean_inc(v_a_3960_);
lean_dec(v___y_3958_);
v_a_3939_ = v_a_3960_;
goto v___jp_3938_;
}
else
{
uint8_t v_tag_3961_; 
lean_dec(v___x_3930_);
v_tag_3961_ = 1;
struct lean_results_1 _res = {v___y_3958_, v_tag_3961_};
return _res;
}
}
else
{
uint8_t v_tag_3962_; 
lean_dec_ref(v_b_3934_);
lean_dec(v___x_3930_);
v_tag_3962_ = 1;
struct lean_results_1 _res = {v___y_3956_, v_tag_3962_};
return _res;
}
}
}
v___jp_3938_:
{
size_t v___x_3940_; size_t v___x_3941_; 
v___x_3940_ = ((size_t)1ULL);
v___x_3941_ = lean_usize_add(v_i_3933_, v___x_3940_);
v_i_3933_ = v___x_3941_;
v_b_3934_ = v_a_3939_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__9___boxed(lean_object* v___x_3970_, lean_object* v_as_3971_, lean_object* v_sz_3972_, lean_object* v_i_3973_, lean_object* v_b_3974_, lean_object* v___y_3975_, lean_object* v___y_3976_, lean_object* v___y_3977_){
_start:
{
size_t v_sz_boxed_3978_; size_t v_i_boxed_3979_; lean_object* v_res_3980_; 
v_sz_boxed_3978_ = lean_unbox_usize(v_sz_3972_);
lean_dec(v_sz_3972_);
v_i_boxed_3979_ = lean_unbox_usize(v_i_3973_);
lean_dec(v_i_3973_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__9(v___x_3970_, v_as_3971_, v_sz_boxed_3978_, v_i_boxed_3979_, v_b_3974_, v___y_3975_, v___y_3976_);
v_res_3980_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3980_, 0, _res.v0);
}
lean_dec(v___y_3976_);
lean_dec_ref(v___y_3975_);
lean_dec_ref(v_as_3971_);
return v_res_3980_;
}
}
static lean_object* _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__5(void){
_start:
{
lean_object* v___x_3987_; lean_object* v___x_3988_; lean_object* v___x_3989_; 
v___x_3987_ = l_Lean_maxRecDepth;
v___x_3988_ = l_Lean_Options_empty;
v___x_3989_ = l_Lean_Option_get___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__2(v___x_3988_, v___x_3987_);
return v___x_3989_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters(lean_object* v_args_3990_, lean_object* v_linterOpts_3991_, lean_object* v_sp_3992_, lean_object* v_env_3993_, lean_object* v_mod_3994_){
_start:
{
lean_object* v_a_3997_; lean_object* v_msg_4001_; lean_object* v_a_4006_; lean_object* v___x_4020_; lean_object* v___x_4021_; lean_object* v___x_4022_; lean_object* v___x_4023_; lean_object* v___x_4024_; lean_object* v___x_4025_; lean_object* v___x_4026_; lean_object* v___x_4027_; lean_object* v___x_4028_; lean_object* v___x_4029_; lean_object* v___x_4030_; uint16_t v___x_4031_; uint8_t v___x_4032_; uint8_t v___x_4033_; lean_object* v___x_4034_; lean_object* v___x_4035_; lean_object* v___x_4036_; lean_object* v___x_4037_; lean_object* v___x_4038_; lean_object* v___x_4039_; lean_object* v___x_4040_; lean_object* v___x_4041_; uint8_t v___x_4042_; lean_object* v___x_4043_; lean_object* v___x_4044_; lean_object* v___x_4045_; lean_object* v___x_4046_; lean_object* v_a_4048_; lean_object* v___y_4052_; lean_object* v___y_4055_; lean_object* v___y_4056_; lean_object* v___y_4057_; lean_object* v___y_4058_; uint8_t v___y_4059_; lean_object* v___y_4060_; uint8_t v___y_4061_; uint8_t v___y_4062_; lean_object* v___y_4109_; lean_object* v___y_4110_; uint8_t v___y_4111_; lean_object* v___y_4112_; lean_object* v___y_4113_; uint8_t v___y_4114_; lean_object* v___y_4123_; lean_object* v___y_4124_; uint8_t v___y_4125_; lean_object* v___y_4126_; lean_object* v___y_4127_; lean_object* v_fileName_4146_; lean_object* v_fileMap_4147_; lean_object* v_currNamespace_4148_; lean_object* v_openDecls_4149_; lean_object* v_initHeartbeats_4150_; lean_object* v_maxHeartbeats_4151_; lean_object* v_quotContext_4152_; lean_object* v_currMacroScope_4153_; lean_object* v_cancelTk_x3f_4154_; lean_object* v_inheritedTraceOptions_4155_; lean_object* v_currRecDepth_4156_; lean_object* v_ref_4157_; uint8_t v_suppressElabErrors_4158_; uint8_t v_checkDeprecated_4159_; uint8_t v_isRecordingDeps_4160_; lean_object* v___x_4170_; lean_object* v___x_4171_; lean_object* v___x_4172_; uint8_t v___y_4174_; lean_object* v_env_4195_; uint8_t v___x_4196_; uint8_t v___x_4197_; 
v___x_4020_ = l_Lean_Name_getRoot(v_mod_3994_);
v___x_4021_ = ((lean_object*)(l_Lake_BuiltinLint_instInhabitedExceptionRecord_default___closed__0));
v___x_4022_ = l_Lean_instInhabitedFileMap_default;
v___x_4023_ = l_Lean_Options_empty;
v___x_4024_ = lean_box(0);
v___x_4025_ = lean_box(0);
v___x_4026_ = lean_unsigned_to_nat(0u);
v___x_4027_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__5, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__5_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__5);
v___x_4028_ = l_Lean_firstFrontendMacroScope;
v___x_4029_ = lean_box(0);
v___x_4030_ = lean_box(0);
v___x_4031_ = lean_uint16_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__6, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__6_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__6);
v___x_4032_ = 0;
v___x_4033_ = 0;
v___x_4034_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__7, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__7_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__7);
v___x_4035_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__10));
v___x_4036_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__11));
v___x_4037_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__14, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__14_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__14);
v___x_4038_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__17, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__17_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__17);
v___x_4039_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__6___closed__0));
v___x_4040_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__18, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__18_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__18);
v___x_4041_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__19, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__19_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__19);
v___x_4042_ = 1;
v___x_4043_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__20, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__20_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__20);
v___x_4044_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_4044_, 0, v_env_3993_);
lean_ctor_set(v___x_4044_, 1, v___x_4034_);
lean_ctor_set(v___x_4044_, 2, v___x_4035_);
lean_ctor_set(v___x_4044_, 3, v___x_4036_);
lean_ctor_set(v___x_4044_, 4, v___x_4037_);
lean_ctor_set(v___x_4044_, 5, v___x_4038_);
lean_ctor_set(v___x_4044_, 6, v___x_4040_);
lean_ctor_set(v___x_4044_, 7, v___x_4041_);
lean_ctor_set(v___x_4044_, 8, v___x_4043_);
lean_ctor_set(v___x_4044_, 9, v___x_4039_);
v___x_4045_ = lean_io_get_num_heartbeats();
v___x_4046_ = lean_st_mk_ref(v___x_4044_);
v___x_4170_ = l_Lean_inheritedTraceOptions;
v___x_4171_ = lean_st_ref_get(v___x_4170_);
v___x_4172_ = lean_st_ref_get(v___x_4046_);
v_env_4195_ = lean_ctor_get(v___x_4172_, 0);
lean_inc_ref(v_env_4195_);
lean_dec(v___x_4172_);
v___x_4196_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_4195_);
lean_dec_ref(v_env_4195_);
v___x_4197_ = lean_uint8_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__22, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__22_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__22);
if (v___x_4197_ == 0)
{
if (v___x_4196_ == 0)
{
v___y_4174_ = v___x_4042_;
goto v___jp_4173_;
}
else
{
v_fileName_4146_ = v___x_4021_;
v_fileMap_4147_ = v___x_4022_;
v_currNamespace_4148_ = v___x_4024_;
v_openDecls_4149_ = v___x_4025_;
v_initHeartbeats_4150_ = v___x_4045_;
v_maxHeartbeats_4151_ = v___x_4027_;
v_quotContext_4152_ = v___x_4024_;
v_currMacroScope_4153_ = v___x_4028_;
v_cancelTk_x3f_4154_ = v___x_4029_;
v_inheritedTraceOptions_4155_ = v___x_4171_;
v_currRecDepth_4156_ = v___x_4026_;
v_ref_4157_ = v___x_4030_;
v_suppressElabErrors_4158_ = v___x_4032_;
v_checkDeprecated_4159_ = v___x_4033_;
v_isRecordingDeps_4160_ = v___x_4032_;
goto v___jp_4145_;
}
}
else
{
if (v___x_4196_ == 0)
{
v_fileName_4146_ = v___x_4021_;
v_fileMap_4147_ = v___x_4022_;
v_currNamespace_4148_ = v___x_4024_;
v_openDecls_4149_ = v___x_4025_;
v_initHeartbeats_4150_ = v___x_4045_;
v_maxHeartbeats_4151_ = v___x_4027_;
v_quotContext_4152_ = v___x_4024_;
v_currMacroScope_4153_ = v___x_4028_;
v_cancelTk_x3f_4154_ = v___x_4029_;
v_inheritedTraceOptions_4155_ = v___x_4171_;
v_currRecDepth_4156_ = v___x_4026_;
v_ref_4157_ = v___x_4030_;
v_suppressElabErrors_4158_ = v___x_4032_;
v_checkDeprecated_4159_ = v___x_4033_;
v_isRecordingDeps_4160_ = v___x_4032_;
goto v___jp_4145_;
}
else
{
v___y_4174_ = v___x_4032_;
goto v___jp_4173_;
}
}
v___jp_3996_:
{
lean_object* v___x_3998_; uint8_t v_tag_3999_; 
v___x_3998_ = lean_mk_io_user_error(v_a_3997_);
v_tag_3999_ = 1;
struct lean_results_1 _res = {v___x_3998_, v_tag_3999_};
return _res;
}
v___jp_4000_:
{
lean_object* v___x_4002_; lean_object* v___x_4003_; uint8_t v_tag_4004_; 
v___x_4002_ = l_Lean_MessageData_toString(v_msg_4001_);
v___x_4003_ = lean_mk_io_user_error(v___x_4002_);
v_tag_4004_ = 1;
struct lean_results_1 _res = {v___x_4003_, v_tag_4004_};
return _res;
}
v___jp_4005_:
{
if (lean_ptr_tag(v_a_4006_) == 0)
{
lean_object* v_msg_4007_; 
v_msg_4007_ = lean_ctor_get(v_a_4006_, 1);
lean_inc_ref(v_msg_4007_);
lean_dec_ref_known(v_a_4006_, 2);
v_msg_4001_ = v_msg_4007_;
goto v___jp_4000_;
}
else
{
lean_object* v_id_4008_; lean_object* v___y_4009_; uint8_t v___y_4010_; 
v_id_4008_ = lean_ctor_get(v_a_4006_, 0);
lean_inc(v_id_4008_);
lean_dec_ref_known(v_a_4006_, 2);
{
struct lean_results_1 _res = l_Lean_InternalExceptionId_getName(v_id_4008_);
v___y_4009_ = _res.v0;
v___y_4010_ = _res.v1;
}
if (v___y_4010_ == 0)
{
lean_object* v___x_4011_; uint8_t v___x_4012_; lean_object* v___x_4013_; lean_object* v___x_4014_; 
lean_dec(v_id_4008_);
v___x_4011_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__0));
v___x_4012_ = 1;
v___x_4013_ = l_Lean_Name_toString(v___y_4009_, v___x_4012_);
v___x_4014_ = lean_string_append(v___x_4011_, v___x_4013_);
lean_dec_ref(v___x_4013_);
v_a_3997_ = v___x_4014_;
goto v___jp_3996_;
}
else
{
lean_object* v___x_4015_; lean_object* v___x_4016_; lean_object* v___x_4017_; lean_object* v___x_4018_; lean_object* v___x_4019_; 
lean_dec(v___y_4009_);
v___x_4015_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__1));
v___x_4016_ = l_Nat_reprFast(v_id_4008_);
lean_dec(v_id_4008_);
v___x_4017_ = lean_string_append(v___x_4015_, v___x_4016_);
lean_dec_ref(v___x_4016_);
v___x_4018_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__2));
v___x_4019_ = lean_string_append(v___x_4017_, v___x_4018_);
v_a_3997_ = v___x_4019_;
goto v___jp_3996_;
}
}
}
v___jp_4047_:
{
lean_object* v___x_4049_; uint8_t v_tag_4050_; 
v___x_4049_ = lean_st_ref_get(v___x_4046_);
lean_dec(v___x_4046_);
lean_dec(v___x_4049_);
v_tag_4050_ = 0;
struct lean_results_1 _res = {v_a_4048_, v_tag_4050_};
return _res;
}
v___jp_4051_:
{
lean_object* v_a_4053_; 
v_a_4053_ = lean_ctor_get(v___y_4052_, 0);
lean_inc(v_a_4053_);
lean_dec_ref(v___y_4052_);
v_a_4048_ = v_a_4053_;
goto v___jp_4047_;
}
v___jp_4054_:
{
switch(v___y_4059_)
{
case 0:
{
lean_dec(v_sp_3992_);
if (v___y_4062_ == 0)
{
lean_object* v___x_4063_; lean_object* v___x_4064_; lean_object* v___x_4065_; lean_object* v___x_4066_; lean_object* v___x_4067_; lean_object* v___y_4068_; uint8_t v___y_4069_; 
lean_dec_ref(v___y_4060_);
lean_dec_ref(v___y_4057_);
lean_dec_ref(v___y_4055_);
v___x_4063_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__0));
v___x_4064_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_mod_3994_, v___x_4042_);
v___x_4065_ = lean_string_append(v___x_4063_, v___x_4064_);
lean_dec_ref(v___x_4064_);
v___x_4066_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__1));
v___x_4067_ = lean_string_append(v___x_4065_, v___x_4066_);
{
struct lean_results_1 _res = l_IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13(v___x_4067_);
v___y_4068_ = _res.v0;
v___y_4069_ = _res.v1;
}
if (v___y_4069_ == 0)
{
lean_object* v___x_4070_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___lam__0(v___y_4062_, v___y_4068_, v___y_4056_, v___y_4058_);
v___x_4070_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4070_, 0, _res.v0);
}
lean_dec(v___y_4058_);
lean_dec_ref(v___y_4056_);
v___y_4052_ = v___x_4070_;
goto v___jp_4051_;
}
else
{
lean_object* v___x_4071_; lean_object* v___x_4072_; lean_object* v___x_4073_; 
lean_dec(v___y_4058_);
lean_dec_ref(v___y_4056_);
lean_dec(v___x_4046_);
v___x_4071_ = lean_io_error_to_string(v___y_4068_);
v___x_4072_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4072_, 0, v___x_4071_);
v___x_4073_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4073_, 0, v___x_4072_);
v_msg_4001_ = v___x_4073_;
goto v___jp_4000_;
}
}
else
{
lean_object* v___x_4074_; lean_object* v___x_4075_; lean_object* v___x_4076_; lean_object* v___x_4077_; lean_object* v___y_4078_; uint8_t v___y_4079_; 
v___x_4074_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__2));
v___x_4075_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_mod_3994_, v___y_4062_);
v___x_4076_ = lean_string_append(v___x_4074_, v___x_4075_);
lean_dec_ref(v___x_4075_);
v___x_4077_ = lean_array_get_size(v___y_4057_);
lean_dec_ref(v___y_4057_);
{
struct lean_results_1 _res = l_Lean_Linter_EnvLinter_formatLinterResults(v___y_4060_, v___y_4055_, v___x_4042_, v___x_4076_, v___x_4077_, v___x_4042_, v___y_4056_, v___y_4058_);
v___y_4078_ = _res.v0;
v___y_4079_ = _res.v1;
}
lean_dec_ref(v___y_4055_);
if (v___y_4079_ == 0)
{
lean_object* v___x_4080_; lean_object* v___y_4081_; uint8_t v___y_4082_; 
v___x_4080_ = l_Lean_MessageData_toString(v___y_4078_);
{
struct lean_results_1 _res = l_IO_print___at___00IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13_spec__22(v___x_4080_);
v___y_4081_ = _res.v0;
v___y_4082_ = _res.v1;
}
if (v___y_4082_ == 0)
{
lean_object* v___x_4083_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___lam__0(v___y_4062_, v___y_4081_, v___y_4056_, v___y_4058_);
v___x_4083_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4083_, 0, _res.v0);
}
lean_dec(v___y_4058_);
lean_dec_ref(v___y_4056_);
v___y_4052_ = v___x_4083_;
goto v___jp_4051_;
}
else
{
lean_object* v___x_4084_; lean_object* v___x_4085_; lean_object* v___x_4086_; 
lean_dec(v___y_4058_);
lean_dec_ref(v___y_4056_);
lean_dec(v___x_4046_);
v___x_4084_ = lean_io_error_to_string(v___y_4081_);
v___x_4085_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4085_, 0, v___x_4084_);
v___x_4086_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4086_, 0, v___x_4085_);
v_msg_4001_ = v___x_4086_;
goto v___jp_4000_;
}
}
else
{
lean_dec(v___y_4058_);
lean_dec_ref(v___y_4056_);
lean_dec(v___x_4046_);
v_a_4006_ = v___y_4078_;
goto v___jp_4005_;
}
}
}
case 1:
{
lean_object* v___x_4087_; lean_object* v_env_4088_; lean_object* v___x_4089_; lean_object* v___x_4090_; lean_object* v___x_4091_; size_t v_sz_4092_; size_t v___x_4093_; lean_object* v___y_4094_; uint8_t v___y_4095_; 
lean_dec_ref(v___y_4057_);
lean_dec_ref(v___y_4055_);
lean_dec(v_mod_3994_);
v___x_4087_ = lean_st_ref_get(v___y_4058_);
v_env_4088_ = lean_ctor_get(v___x_4087_, 0);
lean_inc_ref(v_env_4088_);
lean_dec(v___x_4087_);
v___x_4089_ = l_Lean_Environment_mainModule(v_env_4088_);
lean_dec_ref(v_env_4088_);
v___x_4090_ = lean_box(v___y_4061_);
v___x_4091_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4091_, 0, v___x_4039_);
lean_ctor_set(v___x_4091_, 1, v___x_4090_);
v_sz_4092_ = lean_array_size(v___y_4060_);
v___x_4093_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__4(v_sp_3992_, v___x_4089_, v___y_4060_, v_sz_4092_, v___x_4093_, v___x_4091_, v___y_4056_, v___y_4058_);
v___y_4094_ = _res.v0;
v___y_4095_ = _res.v1;
}
lean_dec(v___y_4058_);
lean_dec_ref(v___y_4056_);
lean_dec_ref(v___y_4060_);
if (v___y_4095_ == 0)
{
lean_object* v_fst_4096_; lean_object* v_snd_4097_; lean_object* v___x_4098_; uint8_t v___x_4099_; 
v_fst_4096_ = lean_ctor_get(v___y_4094_, 0);
lean_inc(v_fst_4096_);
v_snd_4097_ = lean_ctor_get(v___y_4094_, 1);
lean_inc(v_snd_4097_);
lean_dec(v___y_4094_);
v___x_4098_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v___x_4098_, 0, v_fst_4096_);
v___x_4099_ = lean_unbox(v_snd_4097_);
lean_dec(v_snd_4097_);
lean_ctor_set_uint8(v___x_4098_, sizeof(void*)*1, v___x_4099_);
v_a_4048_ = v___x_4098_;
goto v___jp_4047_;
}
else
{
lean_dec(v___x_4046_);
v_a_4006_ = v___y_4094_;
goto v___jp_4005_;
}
}
case 2:
{
lean_object* v___x_4100_; lean_object* v_env_4101_; lean_object* v___x_4102_; size_t v_sz_4103_; size_t v___x_4104_; lean_object* v___y_4105_; uint8_t v___y_4106_; 
lean_dec_ref(v___y_4057_);
lean_dec_ref(v___y_4055_);
lean_dec(v_mod_3994_);
lean_dec(v_sp_3992_);
v___x_4100_ = lean_st_ref_get(v___y_4058_);
v_env_4101_ = lean_ctor_get(v___x_4100_, 0);
lean_inc_ref(v_env_4101_);
lean_dec(v___x_4100_);
v___x_4102_ = l_Lean_Environment_mainModule(v_env_4101_);
lean_dec_ref(v_env_4101_);
v_sz_4103_ = lean_array_size(v___y_4060_);
v___x_4104_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__9(v___x_4102_, v___y_4060_, v_sz_4103_, v___x_4104_, v___x_4039_, v___y_4056_, v___y_4058_);
v___y_4105_ = _res.v0;
v___y_4106_ = _res.v1;
}
lean_dec(v___y_4058_);
lean_dec_ref(v___y_4056_);
lean_dec_ref(v___y_4060_);
if (v___y_4106_ == 0)
{
lean_object* v___x_4107_; 
v___x_4107_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_4107_, 0, v___y_4105_);
v_a_4048_ = v___x_4107_;
goto v___jp_4047_;
}
else
{
lean_dec(v___x_4046_);
v_a_4006_ = v___y_4105_;
goto v___jp_4005_;
}
}
default: LEAN_UNREACHABLE();
}
}
v___jp_4108_:
{
lean_object* v___y_4115_; uint8_t v___y_4116_; 
lean_inc_ref(v___y_4113_);
{
struct lean_results_1 _res = l_Lean_Linter_EnvLinter_lintCore(v___y_4110_, v___y_4113_, v___y_4109_, v___y_4112_);
v___y_4115_ = _res.v0;
v___y_4116_ = _res.v1;
}
if (v___y_4116_ == 0)
{
lean_object* v___x_4117_; uint8_t v___x_4118_; 
v___x_4117_ = lean_array_get_size(v___y_4115_);
v___x_4118_ = lean_nat_dec_lt(v___x_4026_, v___x_4117_);
if (v___x_4118_ == 0)
{
v___y_4055_ = v___y_4110_;
v___y_4056_ = v___y_4109_;
v___y_4057_ = v___y_4113_;
v___y_4058_ = v___y_4112_;
v___y_4059_ = v___y_4111_;
v___y_4060_ = v___y_4115_;
v___y_4061_ = v___y_4114_;
v___y_4062_ = v___x_4118_;
goto v___jp_4054_;
}
else
{
if (v___x_4118_ == 0)
{
v___y_4055_ = v___y_4110_;
v___y_4056_ = v___y_4109_;
v___y_4057_ = v___y_4113_;
v___y_4058_ = v___y_4112_;
v___y_4059_ = v___y_4111_;
v___y_4060_ = v___y_4115_;
v___y_4061_ = v___y_4114_;
v___y_4062_ = v___x_4118_;
goto v___jp_4054_;
}
else
{
size_t v___x_4119_; size_t v___x_4120_; uint8_t v___x_4121_; 
v___x_4119_ = ((size_t)0ULL);
v___x_4120_ = lean_usize_of_nat(v___x_4117_);
v___x_4121_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__10(v___y_4114_, v___y_4115_, v___x_4119_, v___x_4120_);
v___y_4055_ = v___y_4110_;
v___y_4056_ = v___y_4109_;
v___y_4057_ = v___y_4113_;
v___y_4058_ = v___y_4112_;
v___y_4059_ = v___y_4111_;
v___y_4060_ = v___y_4115_;
v___y_4061_ = v___y_4114_;
v___y_4062_ = v___x_4121_;
goto v___jp_4054_;
}
}
}
else
{
lean_dec_ref(v___y_4113_);
lean_dec(v___y_4112_);
lean_dec_ref(v___y_4110_);
lean_dec_ref(v___y_4109_);
lean_dec(v___x_4046_);
lean_dec(v_mod_3994_);
lean_dec(v_sp_3992_);
v_a_4006_ = v___y_4115_;
goto v___jp_4005_;
}
}
v___jp_4122_:
{
lean_object* v___y_4128_; uint8_t v___y_4129_; 
{
struct lean_results_1 _res = l_Lean_Linter_EnvLinter_getEnvLinters(v___y_4127_, v___y_4124_, v___y_4126_);
v___y_4128_ = _res.v0;
v___y_4129_ = _res.v1;
}
lean_dec(v___y_4127_);
if (v___y_4129_ == 0)
{
lean_object* v___x_4130_; uint8_t v___x_4131_; 
v___x_4130_ = lean_array_get_size(v___y_4128_);
v___x_4131_ = lean_nat_dec_eq(v___x_4130_, v___x_4026_);
if (v___x_4131_ == 0)
{
v___y_4109_ = v___y_4124_;
v___y_4110_ = v___y_4123_;
v___y_4111_ = v___y_4125_;
v___y_4112_ = v___y_4126_;
v___y_4113_ = v___y_4128_;
v___y_4114_ = v___x_4131_;
goto v___jp_4108_;
}
else
{
uint8_t v___x_4132_; uint8_t v___x_4133_; 
v___x_4132_ = 0;
v___x_4133_ = l_Lake_BuiltinLint_instBEqMode_beq(v___y_4125_, v___x_4132_);
if (v___x_4133_ == 0)
{
v___y_4109_ = v___y_4124_;
v___y_4110_ = v___y_4123_;
v___y_4111_ = v___y_4125_;
v___y_4112_ = v___y_4126_;
v___y_4113_ = v___y_4128_;
v___y_4114_ = v___x_4133_;
goto v___jp_4108_;
}
else
{
lean_object* v___x_4134_; lean_object* v___x_4135_; lean_object* v___x_4136_; lean_object* v___x_4137_; lean_object* v___x_4138_; lean_object* v___y_4139_; uint8_t v___y_4140_; 
lean_dec(v___y_4128_);
lean_dec(v___y_4126_);
lean_dec_ref(v___y_4124_);
lean_dec_ref(v___y_4123_);
lean_dec(v_sp_3992_);
v___x_4134_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__3));
v___x_4135_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_mod_3994_, v___x_4133_);
v___x_4136_ = lean_string_append(v___x_4134_, v___x_4135_);
lean_dec_ref(v___x_4135_);
v___x_4137_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__1));
v___x_4138_ = lean_string_append(v___x_4136_, v___x_4137_);
{
struct lean_results_1 _res = l_IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13(v___x_4138_);
v___y_4139_ = _res.v0;
v___y_4140_ = _res.v1;
}
if (v___y_4140_ == 0)
{
lean_object* v___x_4141_; 
lean_dec(v___y_4139_);
v___x_4141_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__4));
v_a_4048_ = v___x_4141_;
goto v___jp_4047_;
}
else
{
lean_object* v___x_4142_; lean_object* v___x_4143_; lean_object* v___x_4144_; 
lean_dec(v___x_4046_);
v___x_4142_ = lean_io_error_to_string(v___y_4139_);
v___x_4143_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4143_, 0, v___x_4142_);
v___x_4144_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4144_, 0, v___x_4143_);
v_msg_4001_ = v___x_4144_;
goto v___jp_4000_;
}
}
}
}
else
{
lean_dec(v___y_4126_);
lean_dec_ref(v___y_4124_);
lean_dec_ref(v___y_4123_);
lean_dec(v___x_4046_);
lean_dec(v_mod_3994_);
lean_dec(v_sp_3992_);
v_a_4006_ = v___y_4128_;
goto v___jp_4005_;
}
}
v___jp_4145_:
{
lean_object* v___x_4161_; lean_object* v___x_4162_; lean_object* v___x_4163_; lean_object* v___y_4164_; uint8_t v___y_4165_; 
v___x_4161_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__5, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__5_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__5);
lean_inc(v_currMacroScope_4153_);
lean_inc(v_quotContext_4152_);
lean_inc(v_maxHeartbeats_4151_);
lean_inc(v_openDecls_4149_);
lean_inc(v_currNamespace_4148_);
lean_inc_ref(v_fileMap_4147_);
lean_inc_ref(v_fileName_4146_);
v___x_4162_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_4162_, 0, v_fileName_4146_);
lean_ctor_set(v___x_4162_, 1, v_fileMap_4147_);
lean_ctor_set(v___x_4162_, 2, v___x_4023_);
lean_ctor_set(v___x_4162_, 3, v___x_4161_);
lean_ctor_set(v___x_4162_, 4, v_currNamespace_4148_);
lean_ctor_set(v___x_4162_, 5, v_openDecls_4149_);
lean_ctor_set(v___x_4162_, 6, v_initHeartbeats_4150_);
lean_ctor_set(v___x_4162_, 7, v_maxHeartbeats_4151_);
lean_ctor_set(v___x_4162_, 8, v_quotContext_4152_);
lean_ctor_set(v___x_4162_, 9, v_currMacroScope_4153_);
lean_ctor_set(v___x_4162_, 10, v_cancelTk_x3f_4154_);
lean_ctor_set(v___x_4162_, 11, v_inheritedTraceOptions_4155_);
lean_inc(v_ref_4157_);
v___x_4163_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_4163_, 0, v___x_4162_);
lean_ctor_set(v___x_4163_, 1, v_currRecDepth_4156_);
lean_ctor_set(v___x_4163_, 2, v_ref_4157_);
lean_ctor_set_uint16(v___x_4163_, sizeof(void*)*3, v___x_4031_);
lean_ctor_set_uint8(v___x_4163_, sizeof(void*)*3 + 2, v_suppressElabErrors_4158_);
lean_ctor_set_uint8(v___x_4163_, sizeof(void*)*3 + 3, v_checkDeprecated_4159_);
lean_ctor_set_uint8(v___x_4163_, sizeof(void*)*3 + 4, v_isRecordingDeps_4160_);
{
struct lean_results_1 _res = l_Lean_Linter_EnvLinter_getDeclsInPackage___redArg(v___x_4020_, v___x_4046_);
v___y_4164_ = _res.v0;
v___y_4165_ = _res.v1;
}
lean_dec(v___x_4020_);
if (v___y_4165_ == 0)
{
uint8_t v_lintOnly_4166_; 
v_lintOnly_4166_ = lean_ctor_get_uint8(v_args_3990_, sizeof(void*)*4);
if (v_lintOnly_4166_ == 0)
{
uint8_t v_mode_4167_; 
lean_dec_ref(v_linterOpts_3991_);
v_mode_4167_ = lean_ctor_get_uint8(v_args_3990_, sizeof(void*)*4 + 1);
lean_inc(v___x_4046_);
v___y_4123_ = v___y_4164_;
v___y_4124_ = v___x_4163_;
v___y_4125_ = v_mode_4167_;
v___y_4126_ = v___x_4046_;
v___y_4127_ = v___x_4029_;
goto v___jp_4122_;
}
else
{
uint8_t v_mode_4168_; lean_object* v___x_4169_; 
v_mode_4168_ = lean_ctor_get_uint8(v_args_3990_, sizeof(void*)*4 + 1);
v___x_4169_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4169_, 0, v_linterOpts_3991_);
lean_inc(v___x_4046_);
v___y_4123_ = v___y_4164_;
v___y_4124_ = v___x_4163_;
v___y_4125_ = v_mode_4168_;
v___y_4126_ = v___x_4046_;
v___y_4127_ = v___x_4169_;
goto v___jp_4122_;
}
}
else
{
lean_dec_ref_known(v___x_4163_, 3);
lean_dec(v___x_4046_);
lean_dec(v_mod_3994_);
lean_dec(v_sp_3992_);
lean_dec_ref(v_linterOpts_3991_);
v_a_4006_ = v___y_4164_;
goto v___jp_4005_;
}
}
v___jp_4173_:
{
lean_object* v___x_4175_; lean_object* v_env_4176_; lean_object* v_nextMacroScope_4177_; lean_object* v_ngen_4178_; lean_object* v_auxDeclNGen_4179_; lean_object* v_traceState_4180_; lean_object* v_recordedDeps_4181_; lean_object* v_messages_4182_; lean_object* v_infoState_4183_; lean_object* v_snapshotTasks_4184_; lean_object* v___x_4186_; uint8_t v_isShared_4187_; uint8_t v_isSharedCheck_4193_; 
v___x_4175_ = lean_st_ref_take(v___x_4046_);
v_env_4176_ = lean_ctor_get(v___x_4175_, 0);
v_nextMacroScope_4177_ = lean_ctor_get(v___x_4175_, 1);
v_ngen_4178_ = lean_ctor_get(v___x_4175_, 2);
v_auxDeclNGen_4179_ = lean_ctor_get(v___x_4175_, 3);
v_traceState_4180_ = lean_ctor_get(v___x_4175_, 4);
v_recordedDeps_4181_ = lean_ctor_get(v___x_4175_, 6);
v_messages_4182_ = lean_ctor_get(v___x_4175_, 7);
v_infoState_4183_ = lean_ctor_get(v___x_4175_, 8);
v_snapshotTasks_4184_ = lean_ctor_get(v___x_4175_, 9);
v_isSharedCheck_4193_ = !lean_is_exclusive(v___x_4175_);
if (v_isSharedCheck_4193_ == 0)
{
lean_object* v_unused_4194_; 
v_unused_4194_ = lean_ctor_get(v___x_4175_, 5);
lean_dec(v_unused_4194_);
v___x_4186_ = v___x_4175_;
v_isShared_4187_ = v_isSharedCheck_4193_;
goto v_resetjp_4185_;
}
else
{
lean_inc(v_snapshotTasks_4184_);
lean_inc(v_infoState_4183_);
lean_inc(v_messages_4182_);
lean_inc(v_recordedDeps_4181_);
lean_inc(v_traceState_4180_);
lean_inc(v_auxDeclNGen_4179_);
lean_inc(v_ngen_4178_);
lean_inc(v_nextMacroScope_4177_);
lean_inc(v_env_4176_);
lean_dec(v___x_4175_);
v___x_4186_ = lean_box(0);
v_isShared_4187_ = v_isSharedCheck_4193_;
goto v_resetjp_4185_;
}
v_resetjp_4185_:
{
lean_object* v___x_4188_; lean_object* v___x_4190_; 
v___x_4188_ = l_Lean_Kernel_enableDiag(v_env_4176_, v___y_4174_);
if (v_isShared_4187_ == 0)
{
lean_ctor_set(v___x_4186_, 5, v___x_4038_);
lean_ctor_set(v___x_4186_, 0, v___x_4188_);
v___x_4190_ = v___x_4186_;
goto v_reusejp_4189_;
}
else
{
lean_object* v_reuseFailAlloc_4192_; 
v_reuseFailAlloc_4192_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4192_, 0, v___x_4188_);
lean_ctor_set(v_reuseFailAlloc_4192_, 1, v_nextMacroScope_4177_);
lean_ctor_set(v_reuseFailAlloc_4192_, 2, v_ngen_4178_);
lean_ctor_set(v_reuseFailAlloc_4192_, 3, v_auxDeclNGen_4179_);
lean_ctor_set(v_reuseFailAlloc_4192_, 4, v_traceState_4180_);
lean_ctor_set(v_reuseFailAlloc_4192_, 5, v___x_4038_);
lean_ctor_set(v_reuseFailAlloc_4192_, 6, v_recordedDeps_4181_);
lean_ctor_set(v_reuseFailAlloc_4192_, 7, v_messages_4182_);
lean_ctor_set(v_reuseFailAlloc_4192_, 8, v_infoState_4183_);
lean_ctor_set(v_reuseFailAlloc_4192_, 9, v_snapshotTasks_4184_);
v___x_4190_ = v_reuseFailAlloc_4192_;
goto v_reusejp_4189_;
}
v_reusejp_4189_:
{
lean_object* v___x_4191_; 
v___x_4191_ = lean_st_ref_put(v___x_4046_, v___x_4190_);
v_fileName_4146_ = v___x_4021_;
v_fileMap_4147_ = v___x_4022_;
v_currNamespace_4148_ = v___x_4024_;
v_openDecls_4149_ = v___x_4025_;
v_initHeartbeats_4150_ = v___x_4045_;
v_maxHeartbeats_4151_ = v___x_4027_;
v_quotContext_4152_ = v___x_4024_;
v_currMacroScope_4153_ = v___x_4028_;
v_cancelTk_x3f_4154_ = v___x_4029_;
v_inheritedTraceOptions_4155_ = v___x_4171_;
v_currRecDepth_4156_ = v___x_4026_;
v_ref_4157_ = v___x_4030_;
v_suppressElabErrors_4158_ = v___x_4032_;
v_checkDeprecated_4159_ = v___x_4033_;
v_isRecordingDeps_4160_ = v___x_4032_;
goto v___jp_4145_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___boxed(lean_object* v_args_4198_, lean_object* v_linterOpts_4199_, lean_object* v_sp_4200_, lean_object* v_env_4201_, lean_object* v_mod_4202_, lean_object* v_a_4203_){
_start:
{
lean_object* v_res_4204_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters(v_args_4198_, v_linterOpts_4199_, v_sp_4200_, v_env_4201_, v_mod_4202_);
v_res_4204_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4204_, 0, _res.v0);
}
lean_dec_ref(v_args_4198_);
return v_res_4204_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__5(lean_object* v_00_u03b4_4205_, lean_object* v_t_4206_, lean_object* v_k_4207_, lean_object* v_fallback_4208_){
_start:
{
lean_object* v___x_4209_; 
v___x_4209_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__5___redArg(v_t_4206_, v_k_4207_, v_fallback_4208_);
return v___x_4209_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__5___boxed(lean_object* v_00_u03b4_4210_, lean_object* v_t_4211_, lean_object* v_k_4212_, lean_object* v_fallback_4213_){
_start:
{
lean_object* v_res_4214_; 
v_res_4214_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__5(v_00_u03b4_4210_, v_t_4211_, v_k_4212_, v_fallback_4213_);
lean_dec(v_fallback_4213_);
lean_dec_ref(v_k_4212_);
lean_dec(v_t_4211_);
return v_res_4214_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__6(lean_object* v_00_u03b2_4215_, lean_object* v_k_4216_, lean_object* v_v_4217_, lean_object* v_t_4218_, lean_object* v_hl_4219_){
_start:
{
lean_object* v___x_4220_; 
v___x_4220_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__6___redArg(v_k_4216_, v_v_4217_, v_t_4218_);
return v___x_4220_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__8(lean_object* v_fst_4221_, lean_object* v_init_4222_, lean_object* v_x_4223_, lean_object* v___y_4224_, lean_object* v___y_4225_){
_start:
{
return l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__8___redArg(v_fst_4221_, v_init_4222_, v_x_4223_);
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__8___boxed(lean_object* v_fst_4229_, lean_object* v_init_4230_, lean_object* v_x_4231_, lean_object* v___y_4232_, lean_object* v___y_4233_, lean_object* v___y_4234_){
_start:
{
lean_object* v_res_4235_; 
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__8(v_fst_4229_, v_init_4230_, v_x_4231_, v___y_4232_, v___y_4233_);
v_res_4235_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4235_, 0, _res.v0);
}
lean_dec(v___y_4233_);
lean_dec_ref(v___y_4232_);
return v_res_4235_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_4236_, lean_object* v_constName_4237_, lean_object* v___y_4238_, lean_object* v___y_4239_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1___redArg(v_constName_4237_, v___y_4238_, v___y_4239_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_4243_, lean_object* v_constName_4244_, lean_object* v___y_4245_, lean_object* v___y_4246_, lean_object* v___y_4247_){
_start:
{
lean_object* v_res_4248_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1(v_00_u03b1_4243_, v_constName_4244_, v___y_4245_, v___y_4246_);
v_res_4248_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4248_, 0, _res.v0);
}
lean_dec(v___y_4246_);
lean_dec_ref(v___y_4245_);
return v_res_4248_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12(lean_object* v_00_u03b1_4249_, lean_object* v_ref_4250_, lean_object* v_constName_4251_, lean_object* v___y_4252_, lean_object* v___y_4253_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg(v_ref_4250_, v_constName_4251_, v___y_4252_, v___y_4253_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___boxed(lean_object* v_00_u03b1_4257_, lean_object* v_ref_4258_, lean_object* v_constName_4259_, lean_object* v___y_4260_, lean_object* v___y_4261_, lean_object* v___y_4262_){
_start:
{
lean_object* v_res_4263_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12(v_00_u03b1_4257_, v_ref_4258_, v_constName_4259_, v___y_4260_, v___y_4261_);
v_res_4263_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4263_, 0, _res.v0);
}
lean_dec(v___y_4261_);
lean_dec_ref(v___y_4260_);
lean_dec(v_ref_4258_);
return v_res_4263_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13(lean_object* v_00_u03b1_4264_, lean_object* v_ref_4265_, lean_object* v_msg_4266_, lean_object* v_declHint_4267_, lean_object* v___y_4268_, lean_object* v___y_4269_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13___redArg(v_ref_4265_, v_msg_4266_, v_declHint_4267_, v___y_4268_, v___y_4269_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13___boxed(lean_object* v_00_u03b1_4273_, lean_object* v_ref_4274_, lean_object* v_msg_4275_, lean_object* v_declHint_4276_, lean_object* v___y_4277_, lean_object* v___y_4278_, lean_object* v___y_4279_){
_start:
{
lean_object* v_res_4280_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13(v_00_u03b1_4273_, v_ref_4274_, v_msg_4275_, v_declHint_4276_, v___y_4277_, v___y_4278_);
v_res_4280_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4280_, 0, _res.v0);
}
lean_dec(v___y_4278_);
lean_dec_ref(v___y_4277_);
lean_dec(v_ref_4274_);
return v_res_4280_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15(lean_object* v_msg_4281_, lean_object* v_declHint_4282_, lean_object* v___y_4283_, lean_object* v___y_4284_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg(v_msg_4281_, v_declHint_4282_, v___y_4284_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___boxed(lean_object* v_msg_4288_, lean_object* v_declHint_4289_, lean_object* v___y_4290_, lean_object* v___y_4291_, lean_object* v___y_4292_){
_start:
{
lean_object* v_res_4293_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15(v_msg_4288_, v_declHint_4289_, v___y_4290_, v___y_4291_);
v_res_4293_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4293_, 0, _res.v0);
}
lean_dec(v___y_4291_);
lean_dec_ref(v___y_4290_);
return v_res_4293_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15(lean_object* v_00_u03b1_4294_, lean_object* v_ref_4295_, lean_object* v_msg_4296_, lean_object* v___y_4297_, lean_object* v___y_4298_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15___redArg(v_ref_4295_, v_msg_4296_, v___y_4297_, v___y_4298_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15___boxed(lean_object* v_00_u03b1_4302_, lean_object* v_ref_4303_, lean_object* v_msg_4304_, lean_object* v___y_4305_, lean_object* v___y_4306_, lean_object* v___y_4307_){
_start:
{
lean_object* v_res_4308_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15(v_00_u03b1_4302_, v_ref_4303_, v_msg_4304_, v___y_4305_, v___y_4306_);
v_res_4308_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4308_, 0, _res.v0);
}
lean_dec(v___y_4306_);
lean_dec_ref(v___y_4305_);
lean_dec(v_ref_4303_);
return v_res_4308_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17(lean_object* v_00_u03b1_4309_, lean_object* v_msg_4310_, lean_object* v___y_4311_, lean_object* v___y_4312_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17___redArg(v_msg_4310_, v___y_4311_, v___y_4312_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17___boxed(lean_object* v_00_u03b1_4316_, lean_object* v_msg_4317_, lean_object* v___y_4318_, lean_object* v___y_4319_, lean_object* v___y_4320_){
_start:
{
lean_object* v_res_4321_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17(v_00_u03b1_4316_, v_msg_4317_, v___y_4318_, v___y_4319_);
v_res_4321_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4321_, 0, _res.v0);
}
lean_dec(v___y_4319_);
lean_dec_ref(v___y_4318_);
return v_res_4321_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__0(lean_object* v_s_4322_){
_start:
{
lean_object* v___x_4324_; lean_object* v___x_4325_; lean_object* v___x_4326_; uint32_t v___x_4327_; lean_object* v___x_4328_; 
v___x_4324_ = l_Std_Format_defWidth;
v___x_4325_ = lean_unsigned_to_nat(0u);
v___x_4326_ = l_Std_Format_pretty(v_s_4322_, v___x_4324_, v___x_4325_, v___x_4325_);
v___x_4327_ = 10;
v___x_4328_ = lean_string_push(v___x_4326_, v___x_4327_);
return l_IO_eprint___at___00IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17_spec__27(v___x_4328_);
}
}
LEAN_EXPORT lean_object* l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__0___boxed(lean_object* v_s_4331_, lean_object* v_a_4332_){
_start:
{
lean_object* v_res_4333_; 
{
struct lean_results_1 _res = l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__0(v_s_4331_);
v_res_4333_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4333_, 0, _res.v0);
}
return v_res_4333_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__1___redArg(lean_object* v_as_4334_, size_t v_sz_4335_, size_t v_i_4336_, lean_object* v_b_4337_, lean_object* v___y_4338_){
_start:
{
uint8_t v___x_4340_; 
v___x_4340_ = lean_usize_dec_lt(v_i_4336_, v_sz_4335_);
if (v___x_4340_ == 0)
{
uint8_t v_tag_4341_; 
v_tag_4341_ = 0;
struct lean_results_1 _res = {v_b_4337_, v_tag_4341_};
return _res;
}
else
{
lean_object* v___x_4342_; lean_object* v_a_4343_; lean_object* v___x_4344_; lean_object* v___x_4345_; lean_object* v_ref_4346_; lean_object* v___y_4347_; uint8_t v___y_4348_; 
v___x_4342_ = lean_box(0);
v_a_4343_ = lean_array_uget_borrowed(v_as_4334_, v_i_4336_);
v___x_4344_ = lean_box(0);
lean_inc(v_a_4343_);
v___x_4345_ = l_Lean_MessageData_format(v_a_4343_, v___x_4344_);
v_ref_4346_ = lean_ctor_get(v___y_4338_, 2);
{
struct lean_results_1 _res = l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__0(v___x_4345_);
v___y_4347_ = _res.v0;
v___y_4348_ = _res.v1;
}
if (v___y_4348_ == 0)
{
size_t v___x_4349_; size_t v___x_4350_; 
lean_dec(v___y_4347_);
v___x_4349_ = ((size_t)1ULL);
v___x_4350_ = lean_usize_add(v_i_4336_, v___x_4349_);
v_i_4336_ = v___x_4350_;
v_b_4337_ = v___x_4342_;
goto _start;
}
else
{
lean_object* v___x_4353_; lean_object* v___x_4354_; lean_object* v___x_4355_; lean_object* v___x_4356_; uint8_t v_tag_4357_; 
v___x_4353_ = lean_io_error_to_string(v___y_4347_);
v___x_4354_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4354_, 0, v___x_4353_);
v___x_4355_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4355_, 0, v___x_4354_);
lean_inc(v_ref_4346_);
v___x_4356_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4356_, 0, v_ref_4346_);
lean_ctor_set(v___x_4356_, 1, v___x_4355_);
v_tag_4357_ = 1;
struct lean_results_1 _res = {v___x_4356_, v_tag_4357_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__1___redArg___boxed(lean_object* v_as_4358_, lean_object* v_sz_4359_, lean_object* v_i_4360_, lean_object* v_b_4361_, lean_object* v___y_4362_, lean_object* v___y_4363_){
_start:
{
size_t v_sz_boxed_4364_; size_t v_i_boxed_4365_; lean_object* v_res_4366_; 
v_sz_boxed_4364_ = lean_unbox_usize(v_sz_4359_);
lean_dec(v_sz_4359_);
v_i_boxed_4365_ = lean_unbox_usize(v_i_4360_);
lean_dec(v_i_4360_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__1___redArg(v_as_4358_, v_sz_boxed_4364_, v_i_boxed_4365_, v_b_4361_, v___y_4362_);
v_res_4366_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4366_, 0, _res.v0);
}
lean_dec_ref(v___y_4362_);
lean_dec_ref(v_as_4358_);
return v_res_4366_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks___lam__0(lean_object* v_errors_4367_, lean_object* v_entries_4368_, lean_object* v_____r_4369_, uint8_t v_anyFailed_4370_, lean_object* v___y_4371_, lean_object* v___y_4372_){
_start:
{
lean_object* v___x_4374_; size_t v_sz_4375_; size_t v___x_4376_; lean_object* v___y_4377_; uint8_t v___y_4378_; 
v___x_4374_ = lean_box(0);
v_sz_4375_ = lean_array_size(v_errors_4367_);
v___x_4376_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__1___redArg(v_errors_4367_, v_sz_4375_, v___x_4376_, v___x_4374_, v___y_4371_);
v___y_4377_ = _res.v0;
v___y_4378_ = _res.v1;
}
if (v___y_4378_ == 0)
{
lean_object* v___x_4379_; lean_object* v___x_4380_; uint8_t v_tag_4381_; 
lean_dec(v___y_4377_);
v___x_4379_ = lean_box(v_anyFailed_4370_);
v___x_4380_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4380_, 0, v_entries_4368_);
lean_ctor_set(v___x_4380_, 1, v___x_4379_);
v_tag_4381_ = 0;
struct lean_results_1 _res = {v___x_4380_, v_tag_4381_};
return _res;
}
else
{
uint8_t v_tag_4382_; 
lean_dec_ref(v_entries_4368_);
v_tag_4382_ = 1;
struct lean_results_1 _res = {v___y_4377_, v_tag_4382_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks___lam__0___boxed(lean_object* v_errors_4383_, lean_object* v_entries_4384_, lean_object* v_____r_4385_, lean_object* v_anyFailed_4386_, lean_object* v___y_4387_, lean_object* v___y_4388_, lean_object* v___y_4389_){
_start:
{
uint8_t v_anyFailed_boxed_4390_; lean_object* v_res_4391_; 
v_anyFailed_boxed_4390_ = lean_unbox(v_anyFailed_4386_);
{
struct lean_results_1 _res = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks___lam__0(v_errors_4383_, v_entries_4384_, v_____r_4385_, v_anyFailed_boxed_4390_, v___y_4387_, v___y_4388_);
v_res_4391_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4391_, 0, _res.v0);
}
lean_dec(v___y_4388_);
lean_dec_ref(v___y_4387_);
lean_dec_ref(v_errors_4383_);
return v_res_4391_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks(lean_object* v_sp_4392_, lean_object* v_env_4393_, lean_object* v_mod_4394_){
_start:
{
lean_object* v_a_4397_; lean_object* v_a_4401_; uint8_t v_anyFailed_4418_; lean_object* v___x_4419_; lean_object* v___x_4420_; lean_object* v___x_4421_; lean_object* v___x_4422_; lean_object* v___x_4423_; lean_object* v___x_4424_; lean_object* v___x_4425_; lean_object* v___x_4426_; lean_object* v___x_4427_; lean_object* v___x_4428_; uint16_t v___x_4429_; uint8_t v___x_4430_; lean_object* v___x_4431_; lean_object* v___x_4432_; lean_object* v___x_4433_; lean_object* v___x_4434_; lean_object* v___x_4435_; lean_object* v___x_4436_; lean_object* v___x_4437_; lean_object* v___x_4438_; lean_object* v___x_4439_; lean_object* v___x_4440_; uint8_t v___x_4441_; lean_object* v___x_4442_; lean_object* v___x_4443_; lean_object* v___x_4444_; lean_object* v___x_4445_; lean_object* v___y_4447_; lean_object* v_fileName_4457_; lean_object* v_fileMap_4458_; lean_object* v_currNamespace_4459_; lean_object* v_openDecls_4460_; lean_object* v_initHeartbeats_4461_; lean_object* v_maxHeartbeats_4462_; lean_object* v_quotContext_4463_; lean_object* v_currMacroScope_4464_; lean_object* v_cancelTk_x3f_4465_; lean_object* v_inheritedTraceOptions_4466_; lean_object* v_currRecDepth_4467_; lean_object* v_ref_4468_; uint8_t v_suppressElabErrors_4469_; uint8_t v_checkDeprecated_4470_; uint8_t v_isRecordingDeps_4471_; lean_object* v___x_4488_; lean_object* v___x_4489_; lean_object* v___x_4490_; uint8_t v___y_4492_; lean_object* v_env_4513_; uint8_t v___x_4514_; uint8_t v___x_4515_; 
v_anyFailed_4418_ = 0;
v___x_4419_ = ((lean_object*)(l_Lake_BuiltinLint_instInhabitedExceptionRecord_default___closed__0));
v___x_4420_ = l_Lean_instInhabitedFileMap_default;
v___x_4421_ = l_Lean_Options_empty;
v___x_4422_ = lean_box(0);
v___x_4423_ = lean_box(0);
v___x_4424_ = lean_unsigned_to_nat(0u);
v___x_4425_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__5, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__5_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__5);
v___x_4426_ = l_Lean_firstFrontendMacroScope;
v___x_4427_ = lean_box(0);
v___x_4428_ = lean_box(0);
v___x_4429_ = lean_uint16_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__6, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__6_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__6);
v___x_4430_ = 0;
v___x_4431_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__7, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__7_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__7);
v___x_4432_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__10));
v___x_4433_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__11));
v___x_4434_ = lean_unsigned_to_nat(32u);
v___x_4435_ = lean_mk_empty_array_with_capacity(v___x_4434_);
lean_dec_ref(v___x_4435_);
v___x_4436_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__14, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__14_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__14);
v___x_4437_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__17, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__17_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__17);
v___x_4438_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__6___closed__0));
v___x_4439_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__18, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__18_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__18);
v___x_4440_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__19, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__19_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__19);
v___x_4441_ = 1;
v___x_4442_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__20, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__20_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__20);
v___x_4443_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_4443_, 0, v_env_4393_);
lean_ctor_set(v___x_4443_, 1, v___x_4431_);
lean_ctor_set(v___x_4443_, 2, v___x_4432_);
lean_ctor_set(v___x_4443_, 3, v___x_4433_);
lean_ctor_set(v___x_4443_, 4, v___x_4436_);
lean_ctor_set(v___x_4443_, 5, v___x_4437_);
lean_ctor_set(v___x_4443_, 6, v___x_4439_);
lean_ctor_set(v___x_4443_, 7, v___x_4440_);
lean_ctor_set(v___x_4443_, 8, v___x_4442_);
lean_ctor_set(v___x_4443_, 9, v___x_4438_);
v___x_4444_ = lean_io_get_num_heartbeats();
v___x_4445_ = lean_st_mk_ref(v___x_4443_);
v___x_4488_ = l_Lean_inheritedTraceOptions;
v___x_4489_ = lean_st_ref_get(v___x_4488_);
v___x_4490_ = lean_st_ref_get(v___x_4445_);
v_env_4513_ = lean_ctor_get(v___x_4490_, 0);
lean_inc_ref(v_env_4513_);
lean_dec(v___x_4490_);
v___x_4514_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_4513_);
lean_dec_ref(v_env_4513_);
v___x_4515_ = lean_uint8_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__22, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__22_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__22);
if (v___x_4515_ == 0)
{
if (v___x_4514_ == 0)
{
v___y_4492_ = v___x_4441_;
goto v___jp_4491_;
}
else
{
v_fileName_4457_ = v___x_4419_;
v_fileMap_4458_ = v___x_4420_;
v_currNamespace_4459_ = v___x_4422_;
v_openDecls_4460_ = v___x_4423_;
v_initHeartbeats_4461_ = v___x_4444_;
v_maxHeartbeats_4462_ = v___x_4425_;
v_quotContext_4463_ = v___x_4422_;
v_currMacroScope_4464_ = v___x_4426_;
v_cancelTk_x3f_4465_ = v___x_4427_;
v_inheritedTraceOptions_4466_ = v___x_4489_;
v_currRecDepth_4467_ = v___x_4424_;
v_ref_4468_ = v___x_4428_;
v_suppressElabErrors_4469_ = v_anyFailed_4418_;
v_checkDeprecated_4470_ = v___x_4430_;
v_isRecordingDeps_4471_ = v_anyFailed_4418_;
goto v___jp_4456_;
}
}
else
{
if (v___x_4514_ == 0)
{
v_fileName_4457_ = v___x_4419_;
v_fileMap_4458_ = v___x_4420_;
v_currNamespace_4459_ = v___x_4422_;
v_openDecls_4460_ = v___x_4423_;
v_initHeartbeats_4461_ = v___x_4444_;
v_maxHeartbeats_4462_ = v___x_4425_;
v_quotContext_4463_ = v___x_4422_;
v_currMacroScope_4464_ = v___x_4426_;
v_cancelTk_x3f_4465_ = v___x_4427_;
v_inheritedTraceOptions_4466_ = v___x_4489_;
v_currRecDepth_4467_ = v___x_4424_;
v_ref_4468_ = v___x_4428_;
v_suppressElabErrors_4469_ = v_anyFailed_4418_;
v_checkDeprecated_4470_ = v___x_4430_;
v_isRecordingDeps_4471_ = v_anyFailed_4418_;
goto v___jp_4456_;
}
else
{
v___y_4492_ = v_anyFailed_4418_;
goto v___jp_4491_;
}
}
v___jp_4396_:
{
lean_object* v___x_4398_; uint8_t v_tag_4399_; 
v___x_4398_ = lean_mk_io_user_error(v_a_4397_);
v_tag_4399_ = 1;
struct lean_results_1 _res = {v___x_4398_, v_tag_4399_};
return _res;
}
v___jp_4400_:
{
if (lean_ptr_tag(v_a_4401_) == 0)
{
lean_object* v_msg_4402_; lean_object* v___x_4403_; lean_object* v___x_4404_; uint8_t v_tag_4405_; 
v_msg_4402_ = lean_ctor_get(v_a_4401_, 1);
lean_inc_ref(v_msg_4402_);
lean_dec_ref_known(v_a_4401_, 2);
v___x_4403_ = l_Lean_MessageData_toString(v_msg_4402_);
v___x_4404_ = lean_mk_io_user_error(v___x_4403_);
v_tag_4405_ = 1;
struct lean_results_1 _res = {v___x_4404_, v_tag_4405_};
return _res;
}
else
{
lean_object* v_id_4406_; lean_object* v___y_4407_; uint8_t v___y_4408_; 
v_id_4406_ = lean_ctor_get(v_a_4401_, 0);
lean_inc(v_id_4406_);
lean_dec_ref_known(v_a_4401_, 2);
{
struct lean_results_1 _res = l_Lean_InternalExceptionId_getName(v_id_4406_);
v___y_4407_ = _res.v0;
v___y_4408_ = _res.v1;
}
if (v___y_4408_ == 0)
{
lean_object* v___x_4409_; uint8_t v___x_4410_; lean_object* v___x_4411_; lean_object* v___x_4412_; 
lean_dec(v_id_4406_);
v___x_4409_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__0));
v___x_4410_ = 1;
v___x_4411_ = l_Lean_Name_toString(v___y_4407_, v___x_4410_);
v___x_4412_ = lean_string_append(v___x_4409_, v___x_4411_);
lean_dec_ref(v___x_4411_);
v_a_4397_ = v___x_4412_;
goto v___jp_4396_;
}
else
{
lean_object* v___x_4413_; lean_object* v___x_4414_; lean_object* v___x_4415_; lean_object* v___x_4416_; lean_object* v___x_4417_; 
lean_dec(v___y_4407_);
v___x_4413_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__1));
v___x_4414_ = l_Nat_reprFast(v_id_4406_);
lean_dec(v_id_4406_);
v___x_4415_ = lean_string_append(v___x_4413_, v___x_4414_);
lean_dec_ref(v___x_4414_);
v___x_4416_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__2));
v___x_4417_ = lean_string_append(v___x_4415_, v___x_4416_);
v_a_4397_ = v___x_4417_;
goto v___jp_4396_;
}
}
}
v___jp_4446_:
{
if (lean_ptr_tag(v___y_4447_) == 0)
{
lean_object* v_a_4448_; lean_object* v___x_4449_; lean_object* v_fst_4450_; lean_object* v_snd_4451_; lean_object* v___x_4452_; uint8_t v___x_4453_; uint8_t v_tag_4454_; 
v_a_4448_ = lean_ctor_get(v___y_4447_, 0);
lean_inc(v_a_4448_);
lean_dec_ref_known(v___y_4447_, 1);
v___x_4449_ = lean_st_ref_get(v___x_4445_);
lean_dec(v___x_4445_);
lean_dec(v___x_4449_);
v_fst_4450_ = lean_ctor_get(v_a_4448_, 0);
lean_inc(v_fst_4450_);
v_snd_4451_ = lean_ctor_get(v_a_4448_, 1);
lean_inc(v_snd_4451_);
lean_dec(v_a_4448_);
v___x_4452_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4452_, 0, v_fst_4450_);
v___x_4453_ = lean_unbox(v_snd_4451_);
lean_dec(v_snd_4451_);
lean_ctor_set_uint8(v___x_4452_, sizeof(void*)*1, v___x_4453_);
v_tag_4454_ = 0;
struct lean_results_1 _res = {v___x_4452_, v_tag_4454_};
return _res;
}
else
{
lean_object* v_a_4455_; 
lean_dec(v___x_4445_);
v_a_4455_ = lean_ctor_get(v___y_4447_, 0);
lean_inc(v_a_4455_);
lean_dec_ref_known(v___y_4447_, 1);
v_a_4401_ = v_a_4455_;
goto v___jp_4400_;
}
}
v___jp_4456_:
{
lean_object* v___x_4472_; lean_object* v___x_4473_; lean_object* v___x_4474_; lean_object* v___y_4475_; uint8_t v___y_4476_; 
v___x_4472_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__5, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__5_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__5);
lean_inc(v_cancelTk_x3f_4465_);
lean_inc(v_currMacroScope_4464_);
lean_inc(v_quotContext_4463_);
lean_inc(v_maxHeartbeats_4462_);
lean_inc(v_openDecls_4460_);
lean_inc(v_currNamespace_4459_);
lean_inc_ref(v_fileMap_4458_);
lean_inc_ref(v_fileName_4457_);
v___x_4473_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_4473_, 0, v_fileName_4457_);
lean_ctor_set(v___x_4473_, 1, v_fileMap_4458_);
lean_ctor_set(v___x_4473_, 2, v___x_4421_);
lean_ctor_set(v___x_4473_, 3, v___x_4472_);
lean_ctor_set(v___x_4473_, 4, v_currNamespace_4459_);
lean_ctor_set(v___x_4473_, 5, v_openDecls_4460_);
lean_ctor_set(v___x_4473_, 6, v_initHeartbeats_4461_);
lean_ctor_set(v___x_4473_, 7, v_maxHeartbeats_4462_);
lean_ctor_set(v___x_4473_, 8, v_quotContext_4463_);
lean_ctor_set(v___x_4473_, 9, v_currMacroScope_4464_);
lean_ctor_set(v___x_4473_, 10, v_cancelTk_x3f_4465_);
lean_ctor_set(v___x_4473_, 11, v_inheritedTraceOptions_4466_);
lean_inc(v_ref_4468_);
v___x_4474_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_4474_, 0, v___x_4473_);
lean_ctor_set(v___x_4474_, 1, v_currRecDepth_4467_);
lean_ctor_set(v___x_4474_, 2, v_ref_4468_);
lean_ctor_set_uint16(v___x_4474_, sizeof(void*)*3, v___x_4429_);
lean_ctor_set_uint8(v___x_4474_, sizeof(void*)*3 + 2, v_suppressElabErrors_4469_);
lean_ctor_set_uint8(v___x_4474_, sizeof(void*)*3 + 3, v_checkDeprecated_4470_);
lean_ctor_set_uint8(v___x_4474_, sizeof(void*)*3 + 4, v_isRecordingDeps_4471_);
{
struct lean_results_1 _res = l_Lean_Linter_CodeQuality_getPackageChecks(v___x_4474_, v___x_4445_);
v___y_4475_ = _res.v0;
v___y_4476_ = _res.v1;
}
if (v___y_4476_ == 0)
{
lean_object* v___x_4477_; lean_object* v___y_4478_; uint8_t v___y_4479_; 
v___x_4477_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4477_, 0, v_sp_4392_);
lean_ctor_set(v___x_4477_, 1, v_mod_4394_);
{
struct lean_results_1 _res = l_Lean_Linter_CodeQuality_runPackageChecks(v___y_4475_, v___x_4477_, v___x_4474_, v___x_4445_);
v___y_4478_ = _res.v0;
v___y_4479_ = _res.v1;
}
if (v___y_4479_ == 0)
{
lean_object* v_entries_4480_; lean_object* v_errors_4481_; lean_object* v___x_4482_; uint8_t v___x_4483_; 
v_entries_4480_ = lean_ctor_get(v___y_4478_, 0);
lean_inc_ref(v_entries_4480_);
v_errors_4481_ = lean_ctor_get(v___y_4478_, 1);
lean_inc_ref(v_errors_4481_);
lean_dec(v___y_4478_);
v___x_4482_ = lean_array_get_size(v_errors_4481_);
v___x_4483_ = lean_nat_dec_eq(v___x_4482_, v___x_4424_);
if (v___x_4483_ == 0)
{
lean_object* v___x_4484_; lean_object* v___x_4485_; 
v___x_4484_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks___lam__0(v_errors_4481_, v_entries_4480_, v___x_4484_, v___x_4441_, v___x_4474_, v___x_4445_);
v___x_4485_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4485_, 0, _res.v0);
}
lean_dec_ref_known(v___x_4474_, 3);
lean_dec_ref(v_errors_4481_);
v___y_4447_ = v___x_4485_;
goto v___jp_4446_;
}
else
{
lean_object* v___x_4486_; lean_object* v___x_4487_; 
v___x_4486_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks___lam__0(v_errors_4481_, v_entries_4480_, v___x_4486_, v_anyFailed_4418_, v___x_4474_, v___x_4445_);
v___x_4487_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4487_, 0, _res.v0);
}
lean_dec_ref_known(v___x_4474_, 3);
lean_dec_ref(v_errors_4481_);
v___y_4447_ = v___x_4487_;
goto v___jp_4446_;
}
}
else
{
lean_dec_ref_known(v___x_4474_, 3);
lean_dec(v___x_4445_);
v_a_4401_ = v___y_4478_;
goto v___jp_4400_;
}
}
else
{
lean_dec_ref_known(v___x_4474_, 3);
lean_dec(v___x_4445_);
lean_dec(v_mod_4394_);
lean_dec(v_sp_4392_);
v_a_4401_ = v___y_4475_;
goto v___jp_4400_;
}
}
v___jp_4491_:
{
lean_object* v___x_4493_; lean_object* v_env_4494_; lean_object* v_nextMacroScope_4495_; lean_object* v_ngen_4496_; lean_object* v_auxDeclNGen_4497_; lean_object* v_traceState_4498_; lean_object* v_recordedDeps_4499_; lean_object* v_messages_4500_; lean_object* v_infoState_4501_; lean_object* v_snapshotTasks_4502_; lean_object* v___x_4504_; uint8_t v_isShared_4505_; uint8_t v_isSharedCheck_4511_; 
v___x_4493_ = lean_st_ref_take(v___x_4445_);
v_env_4494_ = lean_ctor_get(v___x_4493_, 0);
v_nextMacroScope_4495_ = lean_ctor_get(v___x_4493_, 1);
v_ngen_4496_ = lean_ctor_get(v___x_4493_, 2);
v_auxDeclNGen_4497_ = lean_ctor_get(v___x_4493_, 3);
v_traceState_4498_ = lean_ctor_get(v___x_4493_, 4);
v_recordedDeps_4499_ = lean_ctor_get(v___x_4493_, 6);
v_messages_4500_ = lean_ctor_get(v___x_4493_, 7);
v_infoState_4501_ = lean_ctor_get(v___x_4493_, 8);
v_snapshotTasks_4502_ = lean_ctor_get(v___x_4493_, 9);
v_isSharedCheck_4511_ = !lean_is_exclusive(v___x_4493_);
if (v_isSharedCheck_4511_ == 0)
{
lean_object* v_unused_4512_; 
v_unused_4512_ = lean_ctor_get(v___x_4493_, 5);
lean_dec(v_unused_4512_);
v___x_4504_ = v___x_4493_;
v_isShared_4505_ = v_isSharedCheck_4511_;
goto v_resetjp_4503_;
}
else
{
lean_inc(v_snapshotTasks_4502_);
lean_inc(v_infoState_4501_);
lean_inc(v_messages_4500_);
lean_inc(v_recordedDeps_4499_);
lean_inc(v_traceState_4498_);
lean_inc(v_auxDeclNGen_4497_);
lean_inc(v_ngen_4496_);
lean_inc(v_nextMacroScope_4495_);
lean_inc(v_env_4494_);
lean_dec(v___x_4493_);
v___x_4504_ = lean_box(0);
v_isShared_4505_ = v_isSharedCheck_4511_;
goto v_resetjp_4503_;
}
v_resetjp_4503_:
{
lean_object* v___x_4506_; lean_object* v___x_4508_; 
v___x_4506_ = l_Lean_Kernel_enableDiag(v_env_4494_, v___y_4492_);
if (v_isShared_4505_ == 0)
{
lean_ctor_set(v___x_4504_, 5, v___x_4437_);
lean_ctor_set(v___x_4504_, 0, v___x_4506_);
v___x_4508_ = v___x_4504_;
goto v_reusejp_4507_;
}
else
{
lean_object* v_reuseFailAlloc_4510_; 
v_reuseFailAlloc_4510_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4510_, 0, v___x_4506_);
lean_ctor_set(v_reuseFailAlloc_4510_, 1, v_nextMacroScope_4495_);
lean_ctor_set(v_reuseFailAlloc_4510_, 2, v_ngen_4496_);
lean_ctor_set(v_reuseFailAlloc_4510_, 3, v_auxDeclNGen_4497_);
lean_ctor_set(v_reuseFailAlloc_4510_, 4, v_traceState_4498_);
lean_ctor_set(v_reuseFailAlloc_4510_, 5, v___x_4437_);
lean_ctor_set(v_reuseFailAlloc_4510_, 6, v_recordedDeps_4499_);
lean_ctor_set(v_reuseFailAlloc_4510_, 7, v_messages_4500_);
lean_ctor_set(v_reuseFailAlloc_4510_, 8, v_infoState_4501_);
lean_ctor_set(v_reuseFailAlloc_4510_, 9, v_snapshotTasks_4502_);
v___x_4508_ = v_reuseFailAlloc_4510_;
goto v_reusejp_4507_;
}
v_reusejp_4507_:
{
lean_object* v___x_4509_; 
v___x_4509_ = lean_st_ref_put(v___x_4445_, v___x_4508_);
v_fileName_4457_ = v___x_4419_;
v_fileMap_4458_ = v___x_4420_;
v_currNamespace_4459_ = v___x_4422_;
v_openDecls_4460_ = v___x_4423_;
v_initHeartbeats_4461_ = v___x_4444_;
v_maxHeartbeats_4462_ = v___x_4425_;
v_quotContext_4463_ = v___x_4422_;
v_currMacroScope_4464_ = v___x_4426_;
v_cancelTk_x3f_4465_ = v___x_4427_;
v_inheritedTraceOptions_4466_ = v___x_4489_;
v_currRecDepth_4467_ = v___x_4424_;
v_ref_4468_ = v___x_4428_;
v_suppressElabErrors_4469_ = v_anyFailed_4418_;
v_checkDeprecated_4470_ = v___x_4430_;
v_isRecordingDeps_4471_ = v_anyFailed_4418_;
goto v___jp_4456_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks___boxed(lean_object* v_sp_4516_, lean_object* v_env_4517_, lean_object* v_mod_4518_, lean_object* v_a_4519_){
_start:
{
lean_object* v_res_4520_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks(v_sp_4516_, v_env_4517_, v_mod_4518_);
v_res_4520_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4520_, 0, _res.v0);
}
return v_res_4520_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__1(lean_object* v_as_4521_, size_t v_sz_4522_, size_t v_i_4523_, lean_object* v_b_4524_, lean_object* v___y_4525_, lean_object* v___y_4526_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__1___redArg(v_as_4521_, v_sz_4522_, v_i_4523_, v_b_4524_, v___y_4525_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__1___boxed(lean_object* v_as_4530_, lean_object* v_sz_4531_, lean_object* v_i_4532_, lean_object* v_b_4533_, lean_object* v___y_4534_, lean_object* v___y_4535_, lean_object* v___y_4536_){
_start:
{
size_t v_sz_boxed_4537_; size_t v_i_boxed_4538_; lean_object* v_res_4539_; 
v_sz_boxed_4537_ = lean_unbox_usize(v_sz_4531_);
lean_dec(v_sz_4531_);
v_i_boxed_4538_ = lean_unbox_usize(v_i_4532_);
lean_dec(v_i_4532_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__1(v_as_4530_, v_sz_boxed_4537_, v_i_boxed_4538_, v_b_4533_, v___y_4534_, v___y_4535_);
v_res_4539_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4539_, 0, _res.v0);
}
lean_dec(v___y_4535_);
lean_dec_ref(v___y_4534_);
lean_dec_ref(v_as_4530_);
return v_res_4539_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_run_unsafe__1(){
_start:
{
lean_object* v___x_4541_; 
v___x_4541_ = lean_enable_initializer_execution();
return v___x_4541_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_run_unsafe__1___boxed(lean_object* v_a_4542_){
_start:
{
lean_object* v_res_4543_; 
v_res_4543_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_run_unsafe__1();
return v_res_4543_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_run_unsafe__4(lean_object* v_region_4544_){
_start:
{
lean_object* v___x_4546_; 
v___x_4546_ = lean_compacted_region_free(v_region_4544_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4546_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4546_);
lean_dec_ref(v___x_4546_);
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_run_unsafe__4___boxed(lean_object* v_region_4547_, lean_object* v_a_4548_){
_start:
{
lean_object* v_res_4549_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_run_unsafe__4(v_region_4547_);
v_res_4549_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4549_, 0, _res.v0);
}
return v_res_4549_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lake_BuiltinLint_run_spec__0(lean_object* v_o_4553_, lean_object* v_k_4554_, uint8_t v_v_4555_){
_start:
{
lean_object* v_map_4556_; uint8_t v_hasTrace_4557_; lean_object* v___x_4559_; uint8_t v_isShared_4560_; uint8_t v_isSharedCheck_4571_; 
v_map_4556_ = lean_ctor_get(v_o_4553_, 0);
v_hasTrace_4557_ = lean_ctor_get_uint8(v_o_4553_, sizeof(void*)*1);
v_isSharedCheck_4571_ = !lean_is_exclusive(v_o_4553_);
if (v_isSharedCheck_4571_ == 0)
{
v___x_4559_ = v_o_4553_;
v_isShared_4560_ = v_isSharedCheck_4571_;
goto v_resetjp_4558_;
}
else
{
lean_inc(v_map_4556_);
lean_dec(v_o_4553_);
v___x_4559_ = lean_box(0);
v_isShared_4560_ = v_isSharedCheck_4571_;
goto v_resetjp_4558_;
}
v_resetjp_4558_:
{
lean_object* v___x_4561_; lean_object* v___x_4562_; 
v___x_4561_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_4561_, 0, v_v_4555_);
lean_inc(v_k_4554_);
v___x_4562_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_4554_, v___x_4561_, v_map_4556_);
if (v_hasTrace_4557_ == 0)
{
lean_object* v___x_4563_; uint8_t v___x_4564_; lean_object* v___x_4566_; 
v___x_4563_ = ((lean_object*)(l_Lean_Options_set___at___00Lake_BuiltinLint_run_spec__0___closed__1));
v___x_4564_ = l_Lean_Name_isPrefixOf(v___x_4563_, v_k_4554_);
lean_dec(v_k_4554_);
if (v_isShared_4560_ == 0)
{
lean_ctor_set(v___x_4559_, 0, v___x_4562_);
v___x_4566_ = v___x_4559_;
goto v_reusejp_4565_;
}
else
{
lean_object* v_reuseFailAlloc_4567_; 
v_reuseFailAlloc_4567_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_4567_, 0, v___x_4562_);
v___x_4566_ = v_reuseFailAlloc_4567_;
goto v_reusejp_4565_;
}
v_reusejp_4565_:
{
lean_ctor_set_uint8(v___x_4566_, sizeof(void*)*1, v___x_4564_);
return v___x_4566_;
}
}
else
{
lean_object* v___x_4569_; 
lean_dec(v_k_4554_);
if (v_isShared_4560_ == 0)
{
lean_ctor_set(v___x_4559_, 0, v___x_4562_);
v___x_4569_ = v___x_4559_;
goto v_reusejp_4568_;
}
else
{
lean_object* v_reuseFailAlloc_4570_; 
v_reuseFailAlloc_4570_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_4570_, 0, v___x_4562_);
lean_ctor_set_uint8(v_reuseFailAlloc_4570_, sizeof(void*)*1, v_hasTrace_4557_);
v___x_4569_ = v_reuseFailAlloc_4570_;
goto v_reusejp_4568_;
}
v_reusejp_4568_:
{
return v___x_4569_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lake_BuiltinLint_run_spec__0___boxed(lean_object* v_o_4572_, lean_object* v_k_4573_, lean_object* v_v_4574_){
_start:
{
uint8_t v_v_boxed_4575_; lean_object* v_res_4576_; 
v_v_boxed_4575_ = lean_unbox(v_v_4574_);
v_res_4576_ = l_Lean_Options_set___at___00Lake_BuiltinLint_run_spec__0(v_o_4572_, v_k_4573_, v_v_boxed_4575_);
return v_res_4576_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_println___at___00Lake_BuiltinLint_run_spec__4(lean_object* v_s_4577_){
_start:
{
lean_object* v___x_4579_; lean_object* v___x_4580_; uint32_t v___x_4581_; lean_object* v___x_4582_; 
v___x_4579_ = lean_unsigned_to_nat(80u);
v___x_4580_ = l_Lean_Json_pretty(v_s_4577_, v___x_4579_);
v___x_4581_ = 10;
v___x_4582_ = lean_string_push(v___x_4580_, v___x_4581_);
return l_IO_print___at___00IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13_spec__22(v___x_4582_);
}
}
LEAN_EXPORT lean_object* l_IO_println___at___00Lake_BuiltinLint_run_spec__4___boxed(lean_object* v_s_4585_, lean_object* v_a_4586_){
_start:
{
lean_object* v_res_4587_; 
{
struct lean_results_1 _res = l_IO_println___at___00Lake_BuiltinLint_run_spec__4(v_s_4585_);
v_res_4587_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4587_, 0, _res.v0);
}
return v_res_4587_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__5(lean_object* v_as_4588_, size_t v_sz_4589_, size_t v_i_4590_, lean_object* v_b_4591_){
_start:
{
uint8_t v___x_4593_; 
v___x_4593_ = lean_usize_dec_lt(v_i_4590_, v_sz_4589_);
if (v___x_4593_ == 0)
{
uint8_t v_tag_4594_; 
v_tag_4594_ = 0;
struct lean_results_1 _res = {v_b_4591_, v_tag_4594_};
return _res;
}
else
{
lean_object* v___x_4595_; lean_object* v_a_4596_; lean_object* v___x_4597_; lean_object* v___y_4598_; uint8_t v___y_4599_; 
v___x_4595_ = lean_box(0);
v_a_4596_ = lean_array_uget_borrowed(v_as_4588_, v_i_4590_);
lean_inc(v_a_4596_);
v___x_4597_ = l_Lean_Linter_CodeQuality_instToJsonEntry_toJson(v_a_4596_);
{
struct lean_results_1 _res = l_IO_println___at___00Lake_BuiltinLint_run_spec__4(v___x_4597_);
v___y_4598_ = _res.v0;
v___y_4599_ = _res.v1;
}
if (v___y_4599_ == 0)
{
size_t v___x_4600_; size_t v___x_4601_; 
lean_dec(v___y_4598_);
v___x_4600_ = ((size_t)1ULL);
v___x_4601_ = lean_usize_add(v_i_4590_, v___x_4600_);
v_i_4590_ = v___x_4601_;
v_b_4591_ = v___x_4595_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_4598_, v___y_4599_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__5___boxed(lean_object* v_as_4604_, lean_object* v_sz_4605_, lean_object* v_i_4606_, lean_object* v_b_4607_, lean_object* v___y_4608_){
_start:
{
size_t v_sz_boxed_4609_; size_t v_i_boxed_4610_; lean_object* v_res_4611_; 
v_sz_boxed_4609_ = lean_unbox_usize(v_sz_4605_);
lean_dec(v_sz_4605_);
v_i_boxed_4610_ = lean_unbox_usize(v_i_4606_);
lean_dec(v_i_4606_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__5(v_as_4604_, v_sz_boxed_4609_, v_i_boxed_4610_, v_b_4607_);
v_res_4611_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4611_, 0, _res.v0);
}
lean_dec_ref(v_as_4604_);
return v_res_4611_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_BuiltinLint_run_spec__1(lean_object* v___x_4612_, size_t v_sz_4613_, size_t v_i_4614_, lean_object* v_bs_4615_){
_start:
{
uint8_t v_anyUnlocated_4616_; 
v_anyUnlocated_4616_ = lean_usize_dec_lt(v_i_4614_, v_sz_4613_);
if (v_anyUnlocated_4616_ == 0)
{
return v_bs_4615_;
}
else
{
lean_object* v___x_4617_; uint8_t v_anyFailed_4618_; lean_object* v_xs_4619_; lean_object* v_v_4620_; lean_object* v_bs_x27_4621_; lean_object* v___x_4622_; size_t v___x_4623_; size_t v___x_4624_; lean_object* v___x_4625_; 
v___x_4617_ = lean_unsigned_to_nat(0u);
v_anyFailed_4618_ = lean_nat_dec_eq(v___x_4612_, v___x_4617_);
v_xs_4619_ = lean_ensure_exclusive_array(v_bs_4615_);
v_v_4620_ = lean_array_uget_borrowed(v_xs_4619_, v_i_4614_);
v_bs_x27_4621_ = lean_array_uset_exclusive_no_dec(v_xs_4619_, v_i_4614_, v___x_4617_);
v___x_4622_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v___x_4622_, 0, v_v_4620_);
lean_ctor_set_uint8(v___x_4622_, sizeof(void*)*1, v_anyFailed_4618_);
lean_ctor_set_uint8(v___x_4622_, sizeof(void*)*1 + 1, v_anyUnlocated_4616_);
lean_ctor_set_uint8(v___x_4622_, sizeof(void*)*1 + 2, v_anyFailed_4618_);
v___x_4623_ = ((size_t)1ULL);
v___x_4624_ = lean_usize_add(v_i_4614_, v___x_4623_);
v___x_4625_ = lean_array_uset(v_bs_x27_4621_, v_i_4614_, v___x_4622_);
v_i_4614_ = v___x_4624_;
v_bs_4615_ = v___x_4625_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_BuiltinLint_run_spec__1___boxed(lean_object* v___x_4627_, lean_object* v_sz_4628_, lean_object* v_i_4629_, lean_object* v_bs_4630_){
_start:
{
size_t v_sz_boxed_4631_; size_t v_i_boxed_4632_; lean_object* v_res_4633_; 
v_sz_boxed_4631_ = lean_unbox_usize(v_sz_4628_);
lean_dec(v_sz_4628_);
v_i_boxed_4632_ = lean_unbox_usize(v_i_4629_);
lean_dec(v_i_4629_);
v_res_4633_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_BuiltinLint_run_spec__1(v___x_4627_, v_sz_boxed_4631_, v_i_boxed_4632_, v_bs_4630_);
lean_dec(v___x_4627_);
return v_res_4633_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_BuiltinLint_run_spec__2(lean_object* v_as_4634_, size_t v_i_4635_, size_t v_stop_4636_, lean_object* v_b_4637_){
_start:
{
uint8_t v___x_4638_; 
v___x_4638_ = lean_usize_dec_eq(v_i_4635_, v_stop_4636_);
if (v___x_4638_ == 0)
{
lean_object* v___x_4639_; lean_object* v_fst_4640_; lean_object* v_snd_4641_; uint8_t v___x_4642_; lean_object* v___x_4643_; size_t v___x_4644_; size_t v___x_4645_; 
v___x_4639_ = lean_array_uget_borrowed(v_as_4634_, v_i_4635_);
v_fst_4640_ = lean_ctor_get(v___x_4639_, 0);
v_snd_4641_ = lean_ctor_get(v___x_4639_, 1);
v___x_4642_ = lean_unbox(v_snd_4641_);
lean_inc(v_fst_4640_);
v___x_4643_ = l_Lean_Options_set___at___00Lake_BuiltinLint_run_spec__0(v_b_4637_, v_fst_4640_, v___x_4642_);
v___x_4644_ = ((size_t)1ULL);
v___x_4645_ = lean_usize_add(v_i_4635_, v___x_4644_);
v_i_4635_ = v___x_4645_;
v_b_4637_ = v___x_4643_;
goto _start;
}
else
{
return v_b_4637_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_BuiltinLint_run_spec__2___boxed(lean_object* v_as_4647_, lean_object* v_i_4648_, lean_object* v_stop_4649_, lean_object* v_b_4650_){
_start:
{
size_t v_i_boxed_4651_; size_t v_stop_boxed_4652_; lean_object* v_res_4653_; 
v_i_boxed_4651_ = lean_unbox_usize(v_i_4648_);
lean_dec(v_i_4648_);
v_stop_boxed_4652_ = lean_unbox_usize(v_stop_4649_);
lean_dec(v_stop_4649_);
v_res_4653_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_BuiltinLint_run_spec__2(v_as_4647_, v_i_boxed_4651_, v_stop_boxed_4652_, v_b_4650_);
lean_dec_ref(v_as_4647_);
return v_res_4653_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__3(lean_object* v___x_4663_, lean_object* v_checkImports_4664_, lean_object* v_args_4665_, lean_object* v___x_4666_, lean_object* v_as_4667_, size_t v_sz_4668_, size_t v_i_4669_, lean_object* v_b_4670_){
_start:
{
lean_object* v_a_4673_; lean_object* v___x_4678_; uint8_t v_anyFailed_4679_; uint8_t v_anyUnlocated_4680_; lean_object* v___x_4681_; lean_object* v_envLinterModule_4682_; uint8_t v___x_4683_; 
v___x_4678_ = lean_unsigned_to_nat(0u);
v_anyFailed_4679_ = lean_nat_dec_eq(v___x_4663_, v___x_4678_);
v_anyUnlocated_4680_ = 1;
v___x_4681_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__3___closed__3));
v_envLinterModule_4682_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v_envLinterModule_4682_, 0, v___x_4681_);
lean_ctor_set_uint8(v_envLinterModule_4682_, sizeof(void*)*1, v_anyFailed_4679_);
lean_ctor_set_uint8(v_envLinterModule_4682_, sizeof(void*)*1 + 1, v_anyUnlocated_4680_);
lean_ctor_set_uint8(v_envLinterModule_4682_, sizeof(void*)*1 + 2, v_anyFailed_4679_);
v___x_4683_ = lean_usize_dec_lt(v_i_4669_, v_sz_4668_);
if (v___x_4683_ == 0)
{
uint8_t v_tag_4684_; 
lean_dec_ref_known(v_envLinterModule_4682_, 1);
lean_dec(v___x_4666_);
v_tag_4684_ = 0;
struct lean_results_1 _res = {v_b_4670_, v_tag_4684_};
return _res;
}
else
{
lean_object* v_snd_4685_; lean_object* v_snd_4686_; lean_object* v_snd_4687_; lean_object* v_snd_4688_; lean_object* v_fst_4689_; lean_object* v___x_4691_; uint8_t v_isShared_4692_; uint8_t v_isSharedCheck_4944_; 
v_snd_4685_ = lean_ctor_get(v_b_4670_, 1);
lean_inc(v_snd_4685_);
v_snd_4686_ = lean_ctor_get(v_snd_4685_, 1);
lean_inc(v_snd_4686_);
v_snd_4687_ = lean_ctor_get(v_snd_4686_, 1);
lean_inc(v_snd_4687_);
v_snd_4688_ = lean_ctor_get(v_snd_4687_, 1);
lean_inc(v_snd_4688_);
v_fst_4689_ = lean_ctor_get(v_b_4670_, 0);
v_isSharedCheck_4944_ = !lean_is_exclusive(v_b_4670_);
if (v_isSharedCheck_4944_ == 0)
{
lean_object* v_unused_4945_; 
v_unused_4945_ = lean_ctor_get(v_b_4670_, 1);
lean_dec(v_unused_4945_);
v___x_4691_ = v_b_4670_;
v_isShared_4692_ = v_isSharedCheck_4944_;
goto v_resetjp_4690_;
}
else
{
lean_inc(v_fst_4689_);
lean_dec(v_b_4670_);
v___x_4691_ = lean_box(0);
v_isShared_4692_ = v_isSharedCheck_4944_;
goto v_resetjp_4690_;
}
v_resetjp_4690_:
{
lean_object* v_fst_4693_; lean_object* v___x_4695_; uint8_t v_isShared_4696_; uint8_t v_isSharedCheck_4942_; 
v_fst_4693_ = lean_ctor_get(v_snd_4685_, 0);
v_isSharedCheck_4942_ = !lean_is_exclusive(v_snd_4685_);
if (v_isSharedCheck_4942_ == 0)
{
lean_object* v_unused_4943_; 
v_unused_4943_ = lean_ctor_get(v_snd_4685_, 1);
lean_dec(v_unused_4943_);
v___x_4695_ = v_snd_4685_;
v_isShared_4696_ = v_isSharedCheck_4942_;
goto v_resetjp_4694_;
}
else
{
lean_inc(v_fst_4693_);
lean_dec(v_snd_4685_);
v___x_4695_ = lean_box(0);
v_isShared_4696_ = v_isSharedCheck_4942_;
goto v_resetjp_4694_;
}
v_resetjp_4694_:
{
lean_object* v_fst_4697_; lean_object* v___x_4699_; uint8_t v_isShared_4700_; uint8_t v_isSharedCheck_4940_; 
v_fst_4697_ = lean_ctor_get(v_snd_4686_, 0);
v_isSharedCheck_4940_ = !lean_is_exclusive(v_snd_4686_);
if (v_isSharedCheck_4940_ == 0)
{
lean_object* v_unused_4941_; 
v_unused_4941_ = lean_ctor_get(v_snd_4686_, 1);
lean_dec(v_unused_4941_);
v___x_4699_ = v_snd_4686_;
v_isShared_4700_ = v_isSharedCheck_4940_;
goto v_resetjp_4698_;
}
else
{
lean_inc(v_fst_4697_);
lean_dec(v_snd_4686_);
v___x_4699_ = lean_box(0);
v_isShared_4700_ = v_isSharedCheck_4940_;
goto v_resetjp_4698_;
}
v_resetjp_4698_:
{
lean_object* v_fst_4701_; lean_object* v___x_4703_; uint8_t v_isShared_4704_; uint8_t v_isSharedCheck_4938_; 
v_fst_4701_ = lean_ctor_get(v_snd_4687_, 0);
v_isSharedCheck_4938_ = !lean_is_exclusive(v_snd_4687_);
if (v_isSharedCheck_4938_ == 0)
{
lean_object* v_unused_4939_; 
v_unused_4939_ = lean_ctor_get(v_snd_4687_, 1);
lean_dec(v_unused_4939_);
v___x_4703_ = v_snd_4687_;
v_isShared_4704_ = v_isSharedCheck_4938_;
goto v_resetjp_4702_;
}
else
{
lean_inc(v_fst_4701_);
lean_dec(v_snd_4687_);
v___x_4703_ = lean_box(0);
v_isShared_4704_ = v_isSharedCheck_4938_;
goto v_resetjp_4702_;
}
v_resetjp_4702_:
{
lean_object* v_fst_4705_; lean_object* v_snd_4706_; lean_object* v___x_4708_; uint8_t v_isShared_4709_; uint8_t v_isSharedCheck_4937_; 
v_fst_4705_ = lean_ctor_get(v_snd_4688_, 0);
v_snd_4706_ = lean_ctor_get(v_snd_4688_, 1);
v_isSharedCheck_4937_ = !lean_is_exclusive(v_snd_4688_);
if (v_isSharedCheck_4937_ == 0)
{
v___x_4708_ = v_snd_4688_;
v_isShared_4709_ = v_isSharedCheck_4937_;
goto v_resetjp_4707_;
}
else
{
lean_inc(v_snd_4706_);
lean_inc(v_fst_4705_);
lean_dec(v_snd_4688_);
v___x_4708_ = lean_box(0);
v_isShared_4709_ = v_isSharedCheck_4937_;
goto v_resetjp_4707_;
}
v_resetjp_4707_:
{
lean_object* v_a_4710_; lean_object* v___y_4712_; lean_object* v___y_4713_; uint8_t v_anyFailed_4714_; uint8_t v_anyUnlocated_4715_; lean_object* v_records_4716_; lean_object* v_codeQualityEntries_4717_; lean_object* v___y_4850_; lean_object* v___y_4851_; uint8_t v_anyFailed_4852_; uint8_t v_anyUnlocated_4853_; lean_object* v_records_4854_; lean_object* v_codeQualityEntries_4855_; lean_object* v___y_4866_; lean_object* v___y_4867_; lean_object* v___x_4901_; lean_object* v___y_4902_; uint8_t v___y_4903_; 
v_a_4710_ = lean_array_uget_borrowed(v_as_4667_, v_i_4669_);
v___x_4901_ = lean_enable_initializer_execution();
lean_inc(v_a_4710_);
{
struct lean_results_1 _res = l_Lean_findOLean(v_a_4710_);
v___y_4902_ = _res.v0;
v___y_4903_ = _res.v1;
}
if (v___y_4903_ == 0)
{
lean_object* v___y_4904_; uint8_t v___y_4905_; 
{
struct lean_results_1 _res = l_Lean_readModuleData(v___y_4902_);
v___y_4904_ = _res.v0;
v___y_4905_ = _res.v1;
}
lean_dec(v___y_4902_);
if (v___y_4905_ == 0)
{
lean_object* v_fst_4906_; lean_object* v_snd_4907_; uint8_t v___x_4908_; uint8_t v___y_4910_; 
v_fst_4906_ = lean_ctor_get(v___y_4904_, 0);
lean_inc(v_fst_4906_);
v_snd_4907_ = lean_ctor_get(v___y_4904_, 1);
lean_inc(v_snd_4907_);
lean_dec(v___y_4904_);
v___x_4908_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_getIsModule(v_fst_4906_);
lean_dec(v_fst_4906_);
if (v___x_4908_ == 0)
{
uint8_t v___x_4933_; 
v___x_4933_ = 2;
v___y_4910_ = v___x_4933_;
goto v___jp_4909_;
}
else
{
uint8_t v___x_4934_; 
v___x_4934_ = 1;
v___y_4910_ = v___x_4934_;
goto v___jp_4909_;
}
v___jp_4909_:
{
lean_object* v___x_4911_; 
v___x_4911_ = lean_compacted_region_free(v_snd_4907_);
if (lean_ptr_tag(v___x_4911_) == 0)
{
lean_object* v___x_4912_; lean_object* v___x_4913_; lean_object* v___x_4914_; lean_object* v___x_4915_; lean_object* v___x_4916_; lean_object* v___x_4917_; lean_object* v___x_4918_; uint32_t v___x_4919_; lean_object* v___x_4920_; lean_object* v___x_4921_; lean_object* v___y_4922_; uint8_t v___y_4923_; 
lean_dec_ref_known(v___x_4911_, 1);
lean_inc(v_a_4710_);
v___x_4912_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v___x_4912_, 0, v_a_4710_);
lean_ctor_set_uint8(v___x_4912_, sizeof(void*)*1, v_anyFailed_4679_);
lean_ctor_set_uint8(v___x_4912_, sizeof(void*)*1 + 1, v_anyUnlocated_4680_);
lean_ctor_set_uint8(v___x_4912_, sizeof(void*)*1 + 2, v_anyFailed_4679_);
v___x_4913_ = lean_unsigned_to_nat(2u);
v___x_4914_ = lean_mk_empty_array_with_capacity(v___x_4913_);
v___x_4915_ = lean_array_push(v___x_4914_, v___x_4912_);
v___x_4916_ = lean_array_push(v___x_4915_, v_envLinterModule_4682_);
v___x_4917_ = l_Array_append___redArg(v___x_4916_, v_checkImports_4664_);
v___x_4918_ = l_Lean_Options_empty;
v___x_4919_ = 1024;
v___x_4920_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__3___closed__4));
v___x_4921_ = lean_box(1);
{
struct lean_results_1 _res = l_Lean_importModules(v___x_4917_, v___x_4918_, v___x_4919_, v___x_4920_, v_anyFailed_4679_, v_anyUnlocated_4680_, v___y_4910_, v___x_4921_, v_anyFailed_4679_);
v___y_4922_ = _res.v0;
v___y_4923_ = _res.v1;
}
if (v___y_4923_ == 0)
{
lean_object* v_linterOverrides_4924_; lean_object* v___x_4925_; uint8_t v___x_4926_; 
v_linterOverrides_4924_ = lean_ctor_get(v_args_4665_, 0);
v___x_4925_ = lean_array_get_size(v_linterOverrides_4924_);
v___x_4926_ = lean_nat_dec_lt(v___x_4678_, v___x_4925_);
if (v___x_4926_ == 0)
{
v___y_4866_ = v___y_4922_;
v___y_4867_ = v___x_4918_;
goto v___jp_4865_;
}
else
{
size_t v___x_4927_; size_t v___x_4928_; lean_object* v___x_4929_; 
v___x_4927_ = ((size_t)0ULL);
v___x_4928_ = lean_usize_of_nat(v___x_4925_);
v___x_4929_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_BuiltinLint_run_spec__2(v_linterOverrides_4924_, v___x_4927_, v___x_4928_, v___x_4918_);
v___y_4866_ = v___y_4922_;
v___y_4867_ = v___x_4929_;
goto v___jp_4865_;
}
}
else
{
uint8_t v_tag_4930_; 
lean_del_object(v___x_4708_);
lean_dec(v_snd_4706_);
lean_dec(v_fst_4705_);
lean_del_object(v___x_4703_);
lean_dec(v_fst_4701_);
lean_del_object(v___x_4699_);
lean_dec(v_fst_4697_);
lean_del_object(v___x_4695_);
lean_dec(v_fst_4693_);
lean_del_object(v___x_4691_);
lean_dec(v_fst_4689_);
lean_dec(v___x_4666_);
v_tag_4930_ = 1;
struct lean_results_1 _res = {v___y_4922_, v_tag_4930_};
return _res;
}
}
else
{
lean_object* v_a_4931_; uint8_t v_tag_4932_; 
lean_del_object(v___x_4708_);
lean_dec(v_snd_4706_);
lean_dec(v_fst_4705_);
lean_del_object(v___x_4703_);
lean_dec(v_fst_4701_);
lean_del_object(v___x_4699_);
lean_dec(v_fst_4697_);
lean_del_object(v___x_4695_);
lean_dec(v_fst_4693_);
lean_del_object(v___x_4691_);
lean_dec(v_fst_4689_);
lean_dec_ref_known(v_envLinterModule_4682_, 1);
lean_dec(v___x_4666_);
v_a_4931_ = lean_ctor_get(v___x_4911_, 0);
lean_inc(v_a_4931_);
lean_dec_ref_known(v___x_4911_, 1);
v_tag_4932_ = 1;
struct lean_results_1 _res = {v_a_4931_, v_tag_4932_};
return _res;
}
}
}
else
{
uint8_t v_tag_4935_; 
lean_del_object(v___x_4708_);
lean_dec(v_snd_4706_);
lean_dec(v_fst_4705_);
lean_del_object(v___x_4703_);
lean_dec(v_fst_4701_);
lean_del_object(v___x_4699_);
lean_dec(v_fst_4697_);
lean_del_object(v___x_4695_);
lean_dec(v_fst_4693_);
lean_del_object(v___x_4691_);
lean_dec(v_fst_4689_);
lean_dec_ref_known(v_envLinterModule_4682_, 1);
lean_dec(v___x_4666_);
v_tag_4935_ = 1;
struct lean_results_1 _res = {v___y_4904_, v_tag_4935_};
return _res;
}
}
else
{
uint8_t v_tag_4936_; 
lean_del_object(v___x_4708_);
lean_dec(v_snd_4706_);
lean_dec(v_fst_4705_);
lean_del_object(v___x_4703_);
lean_dec(v_fst_4701_);
lean_del_object(v___x_4699_);
lean_dec(v_fst_4697_);
lean_del_object(v___x_4695_);
lean_dec(v_fst_4693_);
lean_del_object(v___x_4691_);
lean_dec(v_fst_4689_);
lean_dec_ref_known(v_envLinterModule_4682_, 1);
lean_dec(v___x_4666_);
v_tag_4936_ = 1;
struct lean_results_1 _res = {v___y_4902_, v_tag_4936_};
return _res;
}
v___jp_4711_:
{
uint8_t v_mode_4718_; uint8_t v___x_4719_; uint8_t v___x_4720_; 
v_mode_4718_ = lean_ctor_get_uint8(v_args_4665_, sizeof(void*)*4 + 1);
v___x_4719_ = 2;
v___x_4720_ = l_Lake_BuiltinLint_instBEqMode_beq(v_mode_4718_, v___x_4719_);
if (v___x_4720_ == 0)
{
lean_object* v___x_4721_; lean_object* v___y_4722_; uint8_t v___y_4723_; 
v___x_4721_ = l_Lean_Name_getRoot(v_a_4710_);
lean_inc(v___x_4666_);
{
struct lean_results_1 _res = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks(v_args_4665_, v___y_4713_, v___x_4666_, v___y_4712_, v___x_4721_, v_fst_4705_);
v___y_4722_ = _res.v0;
v___y_4723_ = _res.v1;
}
lean_dec_ref(v___y_4713_);
if (v___y_4723_ == 0)
{
lean_object* v_outcome_4724_; 
v_outcome_4724_ = lean_ctor_get(v___y_4722_, 0);
if (lean_ptr_tag(v_outcome_4724_) == 0)
{
uint8_t v_failed_4725_; 
v_failed_4725_ = lean_ctor_get_uint8(v_outcome_4724_, 0);
if (v_failed_4725_ == 0)
{
lean_object* v_checkedModules_4726_; lean_object* v___x_4728_; 
v_checkedModules_4726_ = lean_ctor_get(v___y_4722_, 1);
lean_inc(v_checkedModules_4726_);
lean_dec(v___y_4722_);
if (v_isShared_4709_ == 0)
{
lean_ctor_set(v___x_4708_, 0, v_checkedModules_4726_);
v___x_4728_ = v___x_4708_;
goto v_reusejp_4727_;
}
else
{
lean_object* v_reuseFailAlloc_4743_; 
v_reuseFailAlloc_4743_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4743_, 0, v_checkedModules_4726_);
lean_ctor_set(v_reuseFailAlloc_4743_, 1, v_snd_4706_);
v___x_4728_ = v_reuseFailAlloc_4743_;
goto v_reusejp_4727_;
}
v_reusejp_4727_:
{
lean_object* v___x_4730_; 
if (v_isShared_4704_ == 0)
{
lean_ctor_set(v___x_4703_, 1, v___x_4728_);
lean_ctor_set(v___x_4703_, 0, v_codeQualityEntries_4717_);
v___x_4730_ = v___x_4703_;
goto v_reusejp_4729_;
}
else
{
lean_object* v_reuseFailAlloc_4742_; 
v_reuseFailAlloc_4742_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4742_, 0, v_codeQualityEntries_4717_);
lean_ctor_set(v_reuseFailAlloc_4742_, 1, v___x_4728_);
v___x_4730_ = v_reuseFailAlloc_4742_;
goto v_reusejp_4729_;
}
v_reusejp_4729_:
{
lean_object* v___x_4732_; 
if (v_isShared_4700_ == 0)
{
lean_ctor_set(v___x_4699_, 1, v___x_4730_);
lean_ctor_set(v___x_4699_, 0, v_records_4716_);
v___x_4732_ = v___x_4699_;
goto v_reusejp_4731_;
}
else
{
lean_object* v_reuseFailAlloc_4741_; 
v_reuseFailAlloc_4741_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4741_, 0, v_records_4716_);
lean_ctor_set(v_reuseFailAlloc_4741_, 1, v___x_4730_);
v___x_4732_ = v_reuseFailAlloc_4741_;
goto v_reusejp_4731_;
}
v_reusejp_4731_:
{
lean_object* v___x_4733_; lean_object* v___x_4735_; 
v___x_4733_ = lean_box(v_anyUnlocated_4715_);
if (v_isShared_4696_ == 0)
{
lean_ctor_set(v___x_4695_, 1, v___x_4732_);
lean_ctor_set(v___x_4695_, 0, v___x_4733_);
v___x_4735_ = v___x_4695_;
goto v_reusejp_4734_;
}
else
{
lean_object* v_reuseFailAlloc_4740_; 
v_reuseFailAlloc_4740_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4740_, 0, v___x_4733_);
lean_ctor_set(v_reuseFailAlloc_4740_, 1, v___x_4732_);
v___x_4735_ = v_reuseFailAlloc_4740_;
goto v_reusejp_4734_;
}
v_reusejp_4734_:
{
lean_object* v___x_4736_; lean_object* v___x_4738_; 
v___x_4736_ = lean_box(v_anyFailed_4714_);
if (v_isShared_4692_ == 0)
{
lean_ctor_set(v___x_4691_, 1, v___x_4735_);
lean_ctor_set(v___x_4691_, 0, v___x_4736_);
v___x_4738_ = v___x_4691_;
goto v_reusejp_4737_;
}
else
{
lean_object* v_reuseFailAlloc_4739_; 
v_reuseFailAlloc_4739_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4739_, 0, v___x_4736_);
lean_ctor_set(v_reuseFailAlloc_4739_, 1, v___x_4735_);
v___x_4738_ = v_reuseFailAlloc_4739_;
goto v_reusejp_4737_;
}
v_reusejp_4737_:
{
v_a_4673_ = v___x_4738_;
goto v___jp_4672_;
}
}
}
}
}
}
else
{
lean_object* v_checkedModules_4744_; lean_object* v___x_4746_; 
v_checkedModules_4744_ = lean_ctor_get(v___y_4722_, 1);
lean_inc(v_checkedModules_4744_);
lean_dec(v___y_4722_);
if (v_isShared_4709_ == 0)
{
lean_ctor_set(v___x_4708_, 0, v_checkedModules_4744_);
v___x_4746_ = v___x_4708_;
goto v_reusejp_4745_;
}
else
{
lean_object* v_reuseFailAlloc_4761_; 
v_reuseFailAlloc_4761_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4761_, 0, v_checkedModules_4744_);
lean_ctor_set(v_reuseFailAlloc_4761_, 1, v_snd_4706_);
v___x_4746_ = v_reuseFailAlloc_4761_;
goto v_reusejp_4745_;
}
v_reusejp_4745_:
{
lean_object* v___x_4748_; 
if (v_isShared_4704_ == 0)
{
lean_ctor_set(v___x_4703_, 1, v___x_4746_);
lean_ctor_set(v___x_4703_, 0, v_codeQualityEntries_4717_);
v___x_4748_ = v___x_4703_;
goto v_reusejp_4747_;
}
else
{
lean_object* v_reuseFailAlloc_4760_; 
v_reuseFailAlloc_4760_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4760_, 0, v_codeQualityEntries_4717_);
lean_ctor_set(v_reuseFailAlloc_4760_, 1, v___x_4746_);
v___x_4748_ = v_reuseFailAlloc_4760_;
goto v_reusejp_4747_;
}
v_reusejp_4747_:
{
lean_object* v___x_4750_; 
if (v_isShared_4700_ == 0)
{
lean_ctor_set(v___x_4699_, 1, v___x_4748_);
lean_ctor_set(v___x_4699_, 0, v_records_4716_);
v___x_4750_ = v___x_4699_;
goto v_reusejp_4749_;
}
else
{
lean_object* v_reuseFailAlloc_4759_; 
v_reuseFailAlloc_4759_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4759_, 0, v_records_4716_);
lean_ctor_set(v_reuseFailAlloc_4759_, 1, v___x_4748_);
v___x_4750_ = v_reuseFailAlloc_4759_;
goto v_reusejp_4749_;
}
v_reusejp_4749_:
{
lean_object* v___x_4751_; lean_object* v___x_4753_; 
v___x_4751_ = lean_box(v_anyUnlocated_4715_);
if (v_isShared_4696_ == 0)
{
lean_ctor_set(v___x_4695_, 1, v___x_4750_);
lean_ctor_set(v___x_4695_, 0, v___x_4751_);
v___x_4753_ = v___x_4695_;
goto v_reusejp_4752_;
}
else
{
lean_object* v_reuseFailAlloc_4758_; 
v_reuseFailAlloc_4758_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4758_, 0, v___x_4751_);
lean_ctor_set(v_reuseFailAlloc_4758_, 1, v___x_4750_);
v___x_4753_ = v_reuseFailAlloc_4758_;
goto v_reusejp_4752_;
}
v_reusejp_4752_:
{
lean_object* v___x_4754_; lean_object* v___x_4756_; 
v___x_4754_ = lean_box(v_anyUnlocated_4680_);
if (v_isShared_4692_ == 0)
{
lean_ctor_set(v___x_4691_, 1, v___x_4753_);
lean_ctor_set(v___x_4691_, 0, v___x_4754_);
v___x_4756_ = v___x_4691_;
goto v_reusejp_4755_;
}
else
{
lean_object* v_reuseFailAlloc_4757_; 
v_reuseFailAlloc_4757_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4757_, 0, v___x_4754_);
lean_ctor_set(v_reuseFailAlloc_4757_, 1, v___x_4753_);
v___x_4756_ = v_reuseFailAlloc_4757_;
goto v_reusejp_4755_;
}
v_reusejp_4755_:
{
v_a_4673_ = v___x_4756_;
goto v___jp_4672_;
}
}
}
}
}
}
}
else
{
lean_object* v_checkedModules_4762_; lean_object* v_records_4763_; uint8_t v_unlocated_4764_; lean_object* v___x_4765_; 
lean_inc_ref(v_outcome_4724_);
v_checkedModules_4762_ = lean_ctor_get(v___y_4722_, 1);
lean_inc(v_checkedModules_4762_);
lean_dec(v___y_4722_);
v_records_4763_ = lean_ctor_get(v_outcome_4724_, 0);
lean_inc_ref(v_records_4763_);
v_unlocated_4764_ = lean_ctor_get_uint8(v_outcome_4724_, sizeof(void*)*1);
lean_dec_ref_known(v_outcome_4724_, 1);
v___x_4765_ = l_Array_append___redArg(v_records_4716_, v_records_4763_);
lean_dec_ref(v_records_4763_);
if (v_unlocated_4764_ == 0)
{
lean_object* v___x_4767_; 
if (v_isShared_4709_ == 0)
{
lean_ctor_set(v___x_4708_, 0, v_checkedModules_4762_);
v___x_4767_ = v___x_4708_;
goto v_reusejp_4766_;
}
else
{
lean_object* v_reuseFailAlloc_4782_; 
v_reuseFailAlloc_4782_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4782_, 0, v_checkedModules_4762_);
lean_ctor_set(v_reuseFailAlloc_4782_, 1, v_snd_4706_);
v___x_4767_ = v_reuseFailAlloc_4782_;
goto v_reusejp_4766_;
}
v_reusejp_4766_:
{
lean_object* v___x_4769_; 
if (v_isShared_4704_ == 0)
{
lean_ctor_set(v___x_4703_, 1, v___x_4767_);
lean_ctor_set(v___x_4703_, 0, v_codeQualityEntries_4717_);
v___x_4769_ = v___x_4703_;
goto v_reusejp_4768_;
}
else
{
lean_object* v_reuseFailAlloc_4781_; 
v_reuseFailAlloc_4781_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4781_, 0, v_codeQualityEntries_4717_);
lean_ctor_set(v_reuseFailAlloc_4781_, 1, v___x_4767_);
v___x_4769_ = v_reuseFailAlloc_4781_;
goto v_reusejp_4768_;
}
v_reusejp_4768_:
{
lean_object* v___x_4771_; 
if (v_isShared_4700_ == 0)
{
lean_ctor_set(v___x_4699_, 1, v___x_4769_);
lean_ctor_set(v___x_4699_, 0, v___x_4765_);
v___x_4771_ = v___x_4699_;
goto v_reusejp_4770_;
}
else
{
lean_object* v_reuseFailAlloc_4780_; 
v_reuseFailAlloc_4780_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4780_, 0, v___x_4765_);
lean_ctor_set(v_reuseFailAlloc_4780_, 1, v___x_4769_);
v___x_4771_ = v_reuseFailAlloc_4780_;
goto v_reusejp_4770_;
}
v_reusejp_4770_:
{
lean_object* v___x_4772_; lean_object* v___x_4774_; 
v___x_4772_ = lean_box(v_anyUnlocated_4715_);
if (v_isShared_4696_ == 0)
{
lean_ctor_set(v___x_4695_, 1, v___x_4771_);
lean_ctor_set(v___x_4695_, 0, v___x_4772_);
v___x_4774_ = v___x_4695_;
goto v_reusejp_4773_;
}
else
{
lean_object* v_reuseFailAlloc_4779_; 
v_reuseFailAlloc_4779_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4779_, 0, v___x_4772_);
lean_ctor_set(v_reuseFailAlloc_4779_, 1, v___x_4771_);
v___x_4774_ = v_reuseFailAlloc_4779_;
goto v_reusejp_4773_;
}
v_reusejp_4773_:
{
lean_object* v___x_4775_; lean_object* v___x_4777_; 
v___x_4775_ = lean_box(v_anyFailed_4714_);
if (v_isShared_4692_ == 0)
{
lean_ctor_set(v___x_4691_, 1, v___x_4774_);
lean_ctor_set(v___x_4691_, 0, v___x_4775_);
v___x_4777_ = v___x_4691_;
goto v_reusejp_4776_;
}
else
{
lean_object* v_reuseFailAlloc_4778_; 
v_reuseFailAlloc_4778_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4778_, 0, v___x_4775_);
lean_ctor_set(v_reuseFailAlloc_4778_, 1, v___x_4774_);
v___x_4777_ = v_reuseFailAlloc_4778_;
goto v_reusejp_4776_;
}
v_reusejp_4776_:
{
v_a_4673_ = v___x_4777_;
goto v___jp_4672_;
}
}
}
}
}
}
else
{
lean_object* v___x_4784_; 
if (v_isShared_4709_ == 0)
{
lean_ctor_set(v___x_4708_, 0, v_checkedModules_4762_);
v___x_4784_ = v___x_4708_;
goto v_reusejp_4783_;
}
else
{
lean_object* v_reuseFailAlloc_4799_; 
v_reuseFailAlloc_4799_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4799_, 0, v_checkedModules_4762_);
lean_ctor_set(v_reuseFailAlloc_4799_, 1, v_snd_4706_);
v___x_4784_ = v_reuseFailAlloc_4799_;
goto v_reusejp_4783_;
}
v_reusejp_4783_:
{
lean_object* v___x_4786_; 
if (v_isShared_4704_ == 0)
{
lean_ctor_set(v___x_4703_, 1, v___x_4784_);
lean_ctor_set(v___x_4703_, 0, v_codeQualityEntries_4717_);
v___x_4786_ = v___x_4703_;
goto v_reusejp_4785_;
}
else
{
lean_object* v_reuseFailAlloc_4798_; 
v_reuseFailAlloc_4798_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4798_, 0, v_codeQualityEntries_4717_);
lean_ctor_set(v_reuseFailAlloc_4798_, 1, v___x_4784_);
v___x_4786_ = v_reuseFailAlloc_4798_;
goto v_reusejp_4785_;
}
v_reusejp_4785_:
{
lean_object* v___x_4788_; 
if (v_isShared_4700_ == 0)
{
lean_ctor_set(v___x_4699_, 1, v___x_4786_);
lean_ctor_set(v___x_4699_, 0, v___x_4765_);
v___x_4788_ = v___x_4699_;
goto v_reusejp_4787_;
}
else
{
lean_object* v_reuseFailAlloc_4797_; 
v_reuseFailAlloc_4797_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4797_, 0, v___x_4765_);
lean_ctor_set(v_reuseFailAlloc_4797_, 1, v___x_4786_);
v___x_4788_ = v_reuseFailAlloc_4797_;
goto v_reusejp_4787_;
}
v_reusejp_4787_:
{
lean_object* v___x_4789_; lean_object* v___x_4791_; 
v___x_4789_ = lean_box(v_anyUnlocated_4680_);
if (v_isShared_4696_ == 0)
{
lean_ctor_set(v___x_4695_, 1, v___x_4788_);
lean_ctor_set(v___x_4695_, 0, v___x_4789_);
v___x_4791_ = v___x_4695_;
goto v_reusejp_4790_;
}
else
{
lean_object* v_reuseFailAlloc_4796_; 
v_reuseFailAlloc_4796_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4796_, 0, v___x_4789_);
lean_ctor_set(v_reuseFailAlloc_4796_, 1, v___x_4788_);
v___x_4791_ = v_reuseFailAlloc_4796_;
goto v_reusejp_4790_;
}
v_reusejp_4790_:
{
lean_object* v___x_4792_; lean_object* v___x_4794_; 
v___x_4792_ = lean_box(v_anyFailed_4714_);
if (v_isShared_4692_ == 0)
{
lean_ctor_set(v___x_4691_, 1, v___x_4791_);
lean_ctor_set(v___x_4691_, 0, v___x_4792_);
v___x_4794_ = v___x_4691_;
goto v_reusejp_4793_;
}
else
{
lean_object* v_reuseFailAlloc_4795_; 
v_reuseFailAlloc_4795_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4795_, 0, v___x_4792_);
lean_ctor_set(v_reuseFailAlloc_4795_, 1, v___x_4791_);
v___x_4794_ = v_reuseFailAlloc_4795_;
goto v_reusejp_4793_;
}
v_reusejp_4793_:
{
v_a_4673_ = v___x_4794_;
goto v___jp_4672_;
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
uint8_t v_tag_4800_; 
lean_dec_ref(v_codeQualityEntries_4717_);
lean_dec_ref(v_records_4716_);
lean_del_object(v___x_4708_);
lean_dec(v_snd_4706_);
lean_del_object(v___x_4703_);
lean_del_object(v___x_4699_);
lean_del_object(v___x_4695_);
lean_del_object(v___x_4691_);
lean_dec(v___x_4666_);
v_tag_4800_ = 1;
struct lean_results_1 _res = {v___y_4722_, v_tag_4800_};
return _res;
}
}
else
{
lean_object* v___x_4801_; lean_object* v_fst_4802_; lean_object* v_snd_4803_; lean_object* v___x_4805_; uint8_t v_isShared_4806_; uint8_t v_isSharedCheck_4848_; 
lean_del_object(v___x_4691_);
v___x_4801_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectRecordedCodeQuality(v_args_4665_, v___y_4713_, v___y_4712_, v_a_4710_, v_snd_4706_);
lean_dec_ref(v___y_4713_);
v_fst_4802_ = lean_ctor_get(v___x_4801_, 0);
v_snd_4803_ = lean_ctor_get(v___x_4801_, 1);
v_isSharedCheck_4848_ = !lean_is_exclusive(v___x_4801_);
if (v_isSharedCheck_4848_ == 0)
{
v___x_4805_ = v___x_4801_;
v_isShared_4806_ = v_isSharedCheck_4848_;
goto v_resetjp_4804_;
}
else
{
lean_inc(v_snd_4803_);
lean_inc(v_fst_4802_);
lean_dec(v___x_4801_);
v___x_4805_ = lean_box(0);
v_isShared_4806_ = v_isSharedCheck_4848_;
goto v_resetjp_4804_;
}
v_resetjp_4804_:
{
lean_object* v___x_4807_; lean_object* v___y_4808_; uint8_t v___y_4809_; 
v___x_4807_ = l_Array_append___redArg(v_codeQualityEntries_4717_, v_fst_4802_);
lean_dec(v_fst_4802_);
lean_inc(v_a_4710_);
lean_inc(v___x_4666_);
{
struct lean_results_1 _res = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks(v___x_4666_, v___y_4712_, v_a_4710_);
v___y_4808_ = _res.v0;
v___y_4809_ = _res.v1;
}
if (v___y_4809_ == 0)
{
lean_object* v_entries_4810_; uint8_t v_failed_4811_; lean_object* v___x_4812_; 
v_entries_4810_ = lean_ctor_get(v___y_4808_, 0);
lean_inc_ref(v_entries_4810_);
v_failed_4811_ = lean_ctor_get_uint8(v___y_4808_, sizeof(void*)*1);
lean_dec(v___y_4808_);
v___x_4812_ = l_Array_append___redArg(v___x_4807_, v_entries_4810_);
lean_dec_ref(v_entries_4810_);
if (v_failed_4811_ == 0)
{
lean_object* v___x_4814_; 
if (v_isShared_4806_ == 0)
{
lean_ctor_set(v___x_4805_, 0, v_fst_4705_);
v___x_4814_ = v___x_4805_;
goto v_reusejp_4813_;
}
else
{
lean_object* v_reuseFailAlloc_4829_; 
v_reuseFailAlloc_4829_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4829_, 0, v_fst_4705_);
lean_ctor_set(v_reuseFailAlloc_4829_, 1, v_snd_4803_);
v___x_4814_ = v_reuseFailAlloc_4829_;
goto v_reusejp_4813_;
}
v_reusejp_4813_:
{
lean_object* v___x_4816_; 
if (v_isShared_4709_ == 0)
{
lean_ctor_set(v___x_4708_, 1, v___x_4814_);
lean_ctor_set(v___x_4708_, 0, v___x_4812_);
v___x_4816_ = v___x_4708_;
goto v_reusejp_4815_;
}
else
{
lean_object* v_reuseFailAlloc_4828_; 
v_reuseFailAlloc_4828_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4828_, 0, v___x_4812_);
lean_ctor_set(v_reuseFailAlloc_4828_, 1, v___x_4814_);
v___x_4816_ = v_reuseFailAlloc_4828_;
goto v_reusejp_4815_;
}
v_reusejp_4815_:
{
lean_object* v___x_4818_; 
if (v_isShared_4704_ == 0)
{
lean_ctor_set(v___x_4703_, 1, v___x_4816_);
lean_ctor_set(v___x_4703_, 0, v_records_4716_);
v___x_4818_ = v___x_4703_;
goto v_reusejp_4817_;
}
else
{
lean_object* v_reuseFailAlloc_4827_; 
v_reuseFailAlloc_4827_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4827_, 0, v_records_4716_);
lean_ctor_set(v_reuseFailAlloc_4827_, 1, v___x_4816_);
v___x_4818_ = v_reuseFailAlloc_4827_;
goto v_reusejp_4817_;
}
v_reusejp_4817_:
{
lean_object* v___x_4819_; lean_object* v___x_4821_; 
v___x_4819_ = lean_box(v_anyUnlocated_4715_);
if (v_isShared_4700_ == 0)
{
lean_ctor_set(v___x_4699_, 1, v___x_4818_);
lean_ctor_set(v___x_4699_, 0, v___x_4819_);
v___x_4821_ = v___x_4699_;
goto v_reusejp_4820_;
}
else
{
lean_object* v_reuseFailAlloc_4826_; 
v_reuseFailAlloc_4826_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4826_, 0, v___x_4819_);
lean_ctor_set(v_reuseFailAlloc_4826_, 1, v___x_4818_);
v___x_4821_ = v_reuseFailAlloc_4826_;
goto v_reusejp_4820_;
}
v_reusejp_4820_:
{
lean_object* v___x_4822_; lean_object* v___x_4824_; 
v___x_4822_ = lean_box(v_anyFailed_4714_);
if (v_isShared_4696_ == 0)
{
lean_ctor_set(v___x_4695_, 1, v___x_4821_);
lean_ctor_set(v___x_4695_, 0, v___x_4822_);
v___x_4824_ = v___x_4695_;
goto v_reusejp_4823_;
}
else
{
lean_object* v_reuseFailAlloc_4825_; 
v_reuseFailAlloc_4825_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4825_, 0, v___x_4822_);
lean_ctor_set(v_reuseFailAlloc_4825_, 1, v___x_4821_);
v___x_4824_ = v_reuseFailAlloc_4825_;
goto v_reusejp_4823_;
}
v_reusejp_4823_:
{
v_a_4673_ = v___x_4824_;
goto v___jp_4672_;
}
}
}
}
}
}
else
{
lean_object* v___x_4831_; 
if (v_isShared_4806_ == 0)
{
lean_ctor_set(v___x_4805_, 0, v_fst_4705_);
v___x_4831_ = v___x_4805_;
goto v_reusejp_4830_;
}
else
{
lean_object* v_reuseFailAlloc_4846_; 
v_reuseFailAlloc_4846_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4846_, 0, v_fst_4705_);
lean_ctor_set(v_reuseFailAlloc_4846_, 1, v_snd_4803_);
v___x_4831_ = v_reuseFailAlloc_4846_;
goto v_reusejp_4830_;
}
v_reusejp_4830_:
{
lean_object* v___x_4833_; 
if (v_isShared_4709_ == 0)
{
lean_ctor_set(v___x_4708_, 1, v___x_4831_);
lean_ctor_set(v___x_4708_, 0, v___x_4812_);
v___x_4833_ = v___x_4708_;
goto v_reusejp_4832_;
}
else
{
lean_object* v_reuseFailAlloc_4845_; 
v_reuseFailAlloc_4845_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4845_, 0, v___x_4812_);
lean_ctor_set(v_reuseFailAlloc_4845_, 1, v___x_4831_);
v___x_4833_ = v_reuseFailAlloc_4845_;
goto v_reusejp_4832_;
}
v_reusejp_4832_:
{
lean_object* v___x_4835_; 
if (v_isShared_4704_ == 0)
{
lean_ctor_set(v___x_4703_, 1, v___x_4833_);
lean_ctor_set(v___x_4703_, 0, v_records_4716_);
v___x_4835_ = v___x_4703_;
goto v_reusejp_4834_;
}
else
{
lean_object* v_reuseFailAlloc_4844_; 
v_reuseFailAlloc_4844_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4844_, 0, v_records_4716_);
lean_ctor_set(v_reuseFailAlloc_4844_, 1, v___x_4833_);
v___x_4835_ = v_reuseFailAlloc_4844_;
goto v_reusejp_4834_;
}
v_reusejp_4834_:
{
lean_object* v___x_4836_; lean_object* v___x_4838_; 
v___x_4836_ = lean_box(v_anyUnlocated_4715_);
if (v_isShared_4700_ == 0)
{
lean_ctor_set(v___x_4699_, 1, v___x_4835_);
lean_ctor_set(v___x_4699_, 0, v___x_4836_);
v___x_4838_ = v___x_4699_;
goto v_reusejp_4837_;
}
else
{
lean_object* v_reuseFailAlloc_4843_; 
v_reuseFailAlloc_4843_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4843_, 0, v___x_4836_);
lean_ctor_set(v_reuseFailAlloc_4843_, 1, v___x_4835_);
v___x_4838_ = v_reuseFailAlloc_4843_;
goto v_reusejp_4837_;
}
v_reusejp_4837_:
{
lean_object* v___x_4839_; lean_object* v___x_4841_; 
v___x_4839_ = lean_box(v_anyUnlocated_4680_);
if (v_isShared_4696_ == 0)
{
lean_ctor_set(v___x_4695_, 1, v___x_4838_);
lean_ctor_set(v___x_4695_, 0, v___x_4839_);
v___x_4841_ = v___x_4695_;
goto v_reusejp_4840_;
}
else
{
lean_object* v_reuseFailAlloc_4842_; 
v_reuseFailAlloc_4842_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4842_, 0, v___x_4839_);
lean_ctor_set(v_reuseFailAlloc_4842_, 1, v___x_4838_);
v___x_4841_ = v_reuseFailAlloc_4842_;
goto v_reusejp_4840_;
}
v_reusejp_4840_:
{
v_a_4673_ = v___x_4841_;
goto v___jp_4672_;
}
}
}
}
}
}
}
else
{
uint8_t v_tag_4847_; 
lean_dec_ref(v___x_4807_);
lean_del_object(v___x_4805_);
lean_dec(v_snd_4803_);
lean_dec_ref(v_records_4716_);
lean_del_object(v___x_4708_);
lean_dec(v_fst_4705_);
lean_del_object(v___x_4703_);
lean_del_object(v___x_4699_);
lean_del_object(v___x_4695_);
lean_dec(v___x_4666_);
v_tag_4847_ = 1;
struct lean_results_1 _res = {v___y_4808_, v_tag_4847_};
return _res;
}
}
}
}
v___jp_4849_:
{
lean_object* v___y_4856_; uint8_t v___y_4857_; 
lean_inc(v_a_4710_);
lean_inc_ref(v___y_4850_);
lean_inc(v___x_4666_);
lean_inc_ref(v___y_4851_);
{
struct lean_results_1 _res = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters(v_args_4665_, v___y_4851_, v___x_4666_, v___y_4850_, v_a_4710_);
v___y_4856_ = _res.v0;
v___y_4857_ = _res.v1;
}
if (v___y_4857_ == 0)
{
switch(lean_obj_tag(v___y_4856_))
{
case 0:
{
uint8_t v_failed_4858_; 
v_failed_4858_ = lean_ctor_get_uint8(v___y_4856_, 0);
lean_dec_ref_known(v___y_4856_, 0);
if (v_failed_4858_ == 0)
{
v___y_4712_ = v___y_4850_;
v___y_4713_ = v___y_4851_;
v_anyFailed_4714_ = v_anyFailed_4852_;
v_anyUnlocated_4715_ = v_anyUnlocated_4853_;
v_records_4716_ = v_records_4854_;
v_codeQualityEntries_4717_ = v_codeQualityEntries_4855_;
goto v___jp_4711_;
}
else
{
v___y_4712_ = v___y_4850_;
v___y_4713_ = v___y_4851_;
v_anyFailed_4714_ = v_anyUnlocated_4680_;
v_anyUnlocated_4715_ = v_anyUnlocated_4853_;
v_records_4716_ = v_records_4854_;
v_codeQualityEntries_4717_ = v_codeQualityEntries_4855_;
goto v___jp_4711_;
}
}
case 1:
{
lean_object* v_records_4859_; uint8_t v_unlocated_4860_; lean_object* v___x_4861_; 
v_records_4859_ = lean_ctor_get(v___y_4856_, 0);
lean_inc_ref(v_records_4859_);
v_unlocated_4860_ = lean_ctor_get_uint8(v___y_4856_, sizeof(void*)*1);
lean_dec_ref_known(v___y_4856_, 1);
v___x_4861_ = l_Array_append___redArg(v_records_4854_, v_records_4859_);
lean_dec_ref(v_records_4859_);
if (v_unlocated_4860_ == 0)
{
v___y_4712_ = v___y_4850_;
v___y_4713_ = v___y_4851_;
v_anyFailed_4714_ = v_anyFailed_4852_;
v_anyUnlocated_4715_ = v_anyUnlocated_4853_;
v_records_4716_ = v___x_4861_;
v_codeQualityEntries_4717_ = v_codeQualityEntries_4855_;
goto v___jp_4711_;
}
else
{
v___y_4712_ = v___y_4850_;
v___y_4713_ = v___y_4851_;
v_anyFailed_4714_ = v_anyFailed_4852_;
v_anyUnlocated_4715_ = v_anyUnlocated_4680_;
v_records_4716_ = v___x_4861_;
v_codeQualityEntries_4717_ = v_codeQualityEntries_4855_;
goto v___jp_4711_;
}
}
case 2:
{
lean_object* v_entries_4862_; lean_object* v___x_4863_; 
v_entries_4862_ = lean_ctor_get(v___y_4856_, 0);
lean_inc_ref(v_entries_4862_);
lean_dec_ref_known(v___y_4856_, 1);
v___x_4863_ = l_Array_append___redArg(v_codeQualityEntries_4855_, v_entries_4862_);
lean_dec_ref(v_entries_4862_);
v___y_4712_ = v___y_4850_;
v___y_4713_ = v___y_4851_;
v_anyFailed_4714_ = v_anyFailed_4852_;
v_anyUnlocated_4715_ = v_anyUnlocated_4853_;
v_records_4716_ = v_records_4854_;
v_codeQualityEntries_4717_ = v___x_4863_;
goto v___jp_4711_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v_tag_4864_; 
lean_dec_ref(v_codeQualityEntries_4855_);
lean_dec_ref(v_records_4854_);
lean_dec_ref(v___y_4851_);
lean_dec_ref(v___y_4850_);
lean_del_object(v___x_4708_);
lean_dec(v_snd_4706_);
lean_dec(v_fst_4705_);
lean_del_object(v___x_4703_);
lean_del_object(v___x_4699_);
lean_del_object(v___x_4695_);
lean_del_object(v___x_4691_);
lean_dec(v___x_4666_);
v_tag_4864_ = 1;
struct lean_results_1 _res = {v___y_4856_, v_tag_4864_};
return _res;
}
}
v___jp_4865_:
{
lean_object* v___x_4868_; lean_object* v_toEnvExtension_4869_; lean_object* v_asyncMode_4870_; lean_object* v___x_4871_; lean_object* v___x_4872_; lean_object* v___x_4873_; lean_object* v_state_4874_; lean_object* v_merged_4875_; lean_object* v___x_4877_; uint8_t v_isShared_4878_; uint8_t v_isSharedCheck_4899_; 
v___x_4868_ = l_Lean_Linter_linterSetsExt;
v_toEnvExtension_4869_ = lean_ctor_get(v___x_4868_, 0);
v_asyncMode_4870_ = lean_ctor_get(v_toEnvExtension_4869_, 2);
v___x_4871_ = lean_box(0);
v___x_4872_ = lean_obj_once(&l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___redArg___closed__0, &l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___redArg___closed__0_once, _init_l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___redArg___closed__0);
v___x_4873_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_4872_, v_toEnvExtension_4869_, v___y_4866_, v_asyncMode_4870_, v___x_4871_, v_anyFailed_4679_);
v_state_4874_ = lean_ctor_get(v___x_4873_, 1);
lean_inc(v_state_4874_);
lean_dec(v___x_4873_);
v_merged_4875_ = lean_ctor_get(v_state_4874_, 0);
v_isSharedCheck_4899_ = !lean_is_exclusive(v_state_4874_);
if (v_isSharedCheck_4899_ == 0)
{
lean_object* v_unused_4900_; 
v_unused_4900_ = lean_ctor_get(v_state_4874_, 1);
lean_dec(v_unused_4900_);
v___x_4877_ = v_state_4874_;
v_isShared_4878_ = v_isSharedCheck_4899_;
goto v_resetjp_4876_;
}
else
{
lean_inc(v_merged_4875_);
lean_dec(v_state_4874_);
v___x_4877_ = lean_box(0);
v_isShared_4878_ = v_isSharedCheck_4899_;
goto v_resetjp_4876_;
}
v_resetjp_4876_:
{
lean_object* v___x_4880_; 
if (v_isShared_4878_ == 0)
{
lean_ctor_set(v___x_4877_, 1, v_merged_4875_);
lean_ctor_set(v___x_4877_, 0, v___y_4867_);
v___x_4880_ = v___x_4877_;
goto v_reusejp_4879_;
}
else
{
lean_object* v_reuseFailAlloc_4898_; 
v_reuseFailAlloc_4898_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4898_, 0, v___y_4867_);
lean_ctor_set(v_reuseFailAlloc_4898_, 1, v_merged_4875_);
v___x_4880_ = v_reuseFailAlloc_4898_;
goto v_reusejp_4879_;
}
v_reusejp_4879_:
{
lean_object* v___y_4881_; uint8_t v___y_4882_; 
lean_inc(v___x_4666_);
{
struct lean_results_1 _res = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters(v_args_4665_, v___x_4880_, v___x_4666_, v___y_4866_, v_a_4710_);
v___y_4881_ = _res.v0;
v___y_4882_ = _res.v1;
}
if (v___y_4882_ == 0)
{
switch(lean_obj_tag(v___y_4881_))
{
case 0:
{
uint8_t v___x_4883_; 
v___x_4883_ = lean_unbox(v_fst_4689_);
lean_dec(v_fst_4689_);
if (v___x_4883_ == 0)
{
uint8_t v_failed_4884_; uint8_t v___x_4885_; 
v_failed_4884_ = lean_ctor_get_uint8(v___y_4881_, 0);
lean_dec_ref_known(v___y_4881_, 0);
v___x_4885_ = lean_unbox(v_fst_4693_);
lean_dec(v_fst_4693_);
v___y_4850_ = v___y_4866_;
v___y_4851_ = v___x_4880_;
v_anyFailed_4852_ = v_failed_4884_;
v_anyUnlocated_4853_ = v___x_4885_;
v_records_4854_ = v_fst_4697_;
v_codeQualityEntries_4855_ = v_fst_4701_;
goto v___jp_4849_;
}
else
{
uint8_t v___x_4886_; 
lean_dec_ref_known(v___y_4881_, 0);
v___x_4886_ = lean_unbox(v_fst_4693_);
lean_dec(v_fst_4693_);
v___y_4850_ = v___y_4866_;
v___y_4851_ = v___x_4880_;
v_anyFailed_4852_ = v_anyUnlocated_4680_;
v_anyUnlocated_4853_ = v___x_4886_;
v_records_4854_ = v_fst_4697_;
v_codeQualityEntries_4855_ = v_fst_4701_;
goto v___jp_4849_;
}
}
case 1:
{
lean_object* v_records_4887_; uint8_t v_unlocated_4888_; lean_object* v___x_4889_; 
v_records_4887_ = lean_ctor_get(v___y_4881_, 0);
lean_inc_ref(v_records_4887_);
v_unlocated_4888_ = lean_ctor_get_uint8(v___y_4881_, sizeof(void*)*1);
lean_dec_ref_known(v___y_4881_, 1);
v___x_4889_ = l_Array_append___redArg(v_fst_4697_, v_records_4887_);
lean_dec_ref(v_records_4887_);
if (v_unlocated_4888_ == 0)
{
uint8_t v___x_4890_; uint8_t v___x_4891_; 
v___x_4890_ = lean_unbox(v_fst_4689_);
lean_dec(v_fst_4689_);
v___x_4891_ = lean_unbox(v_fst_4693_);
lean_dec(v_fst_4693_);
v___y_4850_ = v___y_4866_;
v___y_4851_ = v___x_4880_;
v_anyFailed_4852_ = v___x_4890_;
v_anyUnlocated_4853_ = v___x_4891_;
v_records_4854_ = v___x_4889_;
v_codeQualityEntries_4855_ = v_fst_4701_;
goto v___jp_4849_;
}
else
{
uint8_t v___x_4892_; 
lean_dec(v_fst_4693_);
v___x_4892_ = lean_unbox(v_fst_4689_);
lean_dec(v_fst_4689_);
v___y_4850_ = v___y_4866_;
v___y_4851_ = v___x_4880_;
v_anyFailed_4852_ = v___x_4892_;
v_anyUnlocated_4853_ = v_anyUnlocated_4680_;
v_records_4854_ = v___x_4889_;
v_codeQualityEntries_4855_ = v_fst_4701_;
goto v___jp_4849_;
}
}
case 2:
{
lean_object* v_entries_4893_; lean_object* v___x_4894_; uint8_t v___x_4895_; uint8_t v___x_4896_; 
v_entries_4893_ = lean_ctor_get(v___y_4881_, 0);
lean_inc_ref(v_entries_4893_);
lean_dec_ref_known(v___y_4881_, 1);
v___x_4894_ = l_Array_append___redArg(v_fst_4701_, v_entries_4893_);
lean_dec_ref(v_entries_4893_);
v___x_4895_ = lean_unbox(v_fst_4689_);
lean_dec(v_fst_4689_);
v___x_4896_ = lean_unbox(v_fst_4693_);
lean_dec(v_fst_4693_);
v___y_4850_ = v___y_4866_;
v___y_4851_ = v___x_4880_;
v_anyFailed_4852_ = v___x_4895_;
v_anyUnlocated_4853_ = v___x_4896_;
v_records_4854_ = v_fst_4697_;
v_codeQualityEntries_4855_ = v___x_4894_;
goto v___jp_4849_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v_tag_4897_; 
lean_dec_ref(v___x_4880_);
lean_dec_ref(v___y_4866_);
lean_del_object(v___x_4708_);
lean_dec(v_snd_4706_);
lean_dec(v_fst_4705_);
lean_del_object(v___x_4703_);
lean_dec(v_fst_4701_);
lean_del_object(v___x_4699_);
lean_dec(v_fst_4697_);
lean_del_object(v___x_4695_);
lean_dec(v_fst_4693_);
lean_del_object(v___x_4691_);
lean_dec(v_fst_4689_);
lean_dec(v___x_4666_);
v_tag_4897_ = 1;
struct lean_results_1 _res = {v___y_4881_, v_tag_4897_};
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
v___jp_4672_:
{
size_t v___x_4674_; size_t v___x_4675_; 
v___x_4674_ = ((size_t)1ULL);
v___x_4675_ = lean_usize_add(v_i_4669_, v___x_4674_);
v_i_4669_ = v___x_4675_;
v_b_4670_ = v_a_4673_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__3___boxed(lean_object* v___x_4946_, lean_object* v_checkImports_4947_, lean_object* v_args_4948_, lean_object* v___x_4949_, lean_object* v_as_4950_, lean_object* v_sz_4951_, lean_object* v_i_4952_, lean_object* v_b_4953_, lean_object* v___y_4954_){
_start:
{
size_t v_sz_boxed_4955_; size_t v_i_boxed_4956_; lean_object* v_res_4957_; 
v_sz_boxed_4955_ = lean_unbox_usize(v_sz_4951_);
lean_dec(v_sz_4951_);
v_i_boxed_4956_ = lean_unbox_usize(v_i_4952_);
lean_dec(v_i_4952_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__3(v___x_4946_, v_checkImports_4947_, v_args_4948_, v___x_4949_, v_as_4950_, v_sz_boxed_4955_, v_i_boxed_4956_, v_b_4953_);
v_res_4957_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4957_, 0, _res.v0);
}
lean_dec_ref(v_as_4950_);
lean_dec_ref(v_args_4948_);
lean_dec_ref(v_checkImports_4947_);
lean_dec(v___x_4946_);
return v_res_4957_;
}
}
static lean_object* _init_l_Lake_BuiltinLint_run___closed__0(void){
_start:
{
lean_object* v___x_4958_; lean_object* v___x_4959_; 
v___x_4958_ = l_Lean_NameSet_empty;
v___x_4959_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4959_, 0, v___x_4958_);
lean_ctor_set(v___x_4959_, 1, v___x_4958_);
return v___x_4959_;
}
}
static lean_object* _init_l_Lake_BuiltinLint_run___closed__1(void){
_start:
{
lean_object* v___x_4960_; lean_object* v___x_4961_; lean_object* v___x_4962_; 
v___x_4960_ = lean_obj_once(&l_Lake_BuiltinLint_run___closed__0, &l_Lake_BuiltinLint_run___closed__0_once, _init_l_Lake_BuiltinLint_run___closed__0);
v___x_4961_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__4));
v___x_4962_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4962_, 0, v___x_4961_);
lean_ctor_set(v___x_4962_, 1, v___x_4960_);
return v___x_4962_;
}
}
static lean_object* _init_l_Lake_BuiltinLint_run___closed__2(void){
_start:
{
lean_object* v___x_4963_; lean_object* v___x_4964_; lean_object* v___x_4965_; 
v___x_4963_ = lean_obj_once(&l_Lake_BuiltinLint_run___closed__1, &l_Lake_BuiltinLint_run___closed__1_once, _init_l_Lake_BuiltinLint_run___closed__1);
v___x_4964_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__4));
v___x_4965_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4965_, 0, v___x_4964_);
lean_ctor_set(v___x_4965_, 1, v___x_4963_);
return v___x_4965_;
}
}
static lean_object* _init_l_Lake_BuiltinLint_run___boxed__const__1(void){
_start:
{
uint32_t v___x_4967_; lean_object* v___x_4968_; 
v___x_4967_ = 0;
v___x_4968_ = lean_box_uint32(v___x_4967_);
return v___x_4968_;
}
}
static lean_object* _init_l_Lake_BuiltinLint_run___boxed__const__2(void){
_start:
{
uint32_t v___x_4969_; lean_object* v___x_4970_; 
v___x_4969_ = 1;
v___x_4970_ = lean_box_uint32(v___x_4969_);
return v___x_4970_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_BuiltinLint_run(lean_object* v_args_4971_){
_start:
{
lean_object* v_mods_4973_; uint8_t v_mode_4974_; lean_object* v_checks_4975_; lean_object* v_srcSearchPath_4976_; lean_object* v___x_4977_; lean_object* v___x_4978_; uint8_t v_anyFailed_4979_; 
v_mods_4973_ = lean_ctor_get(v_args_4971_, 1);
lean_inc_ref(v_mods_4973_);
v_mode_4974_ = lean_ctor_get_uint8(v_args_4971_, sizeof(void*)*4 + 1);
v_checks_4975_ = lean_ctor_get(v_args_4971_, 2);
v_srcSearchPath_4976_ = lean_ctor_get(v_args_4971_, 3);
v___x_4977_ = lean_array_get_size(v_mods_4973_);
v___x_4978_ = lean_unsigned_to_nat(0u);
v_anyFailed_4979_ = lean_nat_dec_eq(v___x_4977_, v___x_4978_);
if (v_anyFailed_4979_ == 0)
{
size_t v_sz_4980_; size_t v___x_4981_; lean_object* v_checkImports_4982_; lean_object* v___y_4983_; uint8_t v___y_4984_; 
v_sz_4980_ = lean_array_size(v_checks_4975_);
v___x_4981_ = ((size_t)0ULL);
lean_inc_ref(v_checks_4975_);
v_checkImports_4982_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_BuiltinLint_run_spec__1(v___x_4977_, v_sz_4980_, v___x_4981_, v_checks_4975_);
{
struct lean_results_1 _res = l_Lean_getSrcSearchPath();
v___y_4983_ = _res.v0;
v___y_4984_ = _res.v1;
}
if (v___y_4984_ == 0)
{
lean_object* v___x_4985_; lean_object* v___x_4986_; lean_object* v___x_4987_; lean_object* v___x_4988_; lean_object* v___x_4989_; lean_object* v___x_4990_; size_t v_sz_4991_; lean_object* v___y_4992_; uint8_t v___y_4993_; 
lean_inc(v_srcSearchPath_4976_);
v___x_4985_ = l_List_appendTR___redArg(v_srcSearchPath_4976_, v___y_4983_);
v___x_4986_ = lean_obj_once(&l_Lake_BuiltinLint_run___closed__2, &l_Lake_BuiltinLint_run___closed__2_once, _init_l_Lake_BuiltinLint_run___closed__2);
v___x_4987_ = lean_box(v_anyFailed_4979_);
v___x_4988_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4988_, 0, v___x_4987_);
lean_ctor_set(v___x_4988_, 1, v___x_4986_);
v___x_4989_ = lean_box(v_anyFailed_4979_);
v___x_4990_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4990_, 0, v___x_4989_);
lean_ctor_set(v___x_4990_, 1, v___x_4988_);
v_sz_4991_ = lean_array_size(v_mods_4973_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__3(v___x_4977_, v_checkImports_4982_, v_args_4971_, v___x_4985_, v_mods_4973_, v_sz_4991_, v___x_4981_, v___x_4990_);
v___y_4992_ = _res.v0;
v___y_4993_ = _res.v1;
}
lean_dec_ref(v_mods_4973_);
lean_dec_ref(v_args_4971_);
lean_dec_ref(v_checkImports_4982_);
if (v___y_4993_ == 0)
{
switch(v_mode_4974_)
{
case 0:
{
lean_object* v_fst_4994_; uint8_t v___x_4995_; 
v_fst_4994_ = lean_ctor_get(v___y_4992_, 0);
lean_inc(v_fst_4994_);
lean_dec(v___y_4992_);
v___x_4995_ = lean_unbox(v_fst_4994_);
lean_dec(v_fst_4994_);
if (v___x_4995_ == 0)
{
uint8_t v_tag_4996_; lean_object* v___x_4997_; 
v_tag_4996_ = 0;
v___x_4997_ = l_Lake_BuiltinLint_run___boxed__const__1;
struct lean_results_1 _res = {v___x_4997_, v_tag_4996_};
return _res;
}
else
{
uint8_t v_tag_4998_; lean_object* v___x_4999_; 
v_tag_4998_ = 0;
v___x_4999_ = l_Lake_BuiltinLint_run___boxed__const__2;
struct lean_results_1 _res = {v___x_4999_, v_tag_4998_};
return _res;
}
}
case 1:
{
lean_object* v_snd_5000_; lean_object* v_snd_5001_; lean_object* v_fst_5002_; lean_object* v_fst_5003_; lean_object* v___y_5004_; uint8_t v___y_5005_; 
v_snd_5000_ = lean_ctor_get(v___y_4992_, 1);
lean_inc(v_snd_5000_);
lean_dec(v___y_4992_);
v_snd_5001_ = lean_ctor_get(v_snd_5000_, 1);
lean_inc(v_snd_5001_);
v_fst_5002_ = lean_ctor_get(v_snd_5000_, 0);
lean_inc(v_fst_5002_);
lean_dec(v_snd_5000_);
v_fst_5003_ = lean_ctor_get(v_snd_5001_, 0);
lean_inc(v_fst_5003_);
lean_dec(v_snd_5001_);
{
struct lean_results_1 _res = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles(v_fst_5003_);
v___y_5004_ = _res.v0;
v___y_5005_ = _res.v1;
}
lean_dec(v_fst_5003_);
if (v___y_5005_ == 0)
{
uint8_t v___x_5006_; 
lean_dec(v___y_5004_);
v___x_5006_ = lean_unbox(v_fst_5002_);
lean_dec(v_fst_5002_);
if (v___x_5006_ == 0)
{
uint8_t v_tag_5007_; lean_object* v___x_5008_; 
v_tag_5007_ = 0;
v___x_5008_ = l_Lake_BuiltinLint_run___boxed__const__1;
struct lean_results_1 _res = {v___x_5008_, v_tag_5007_};
return _res;
}
else
{
uint8_t v_tag_5009_; lean_object* v___x_5010_; 
v_tag_5009_ = 0;
v___x_5010_ = l_Lake_BuiltinLint_run___boxed__const__2;
struct lean_results_1 _res = {v___x_5010_, v_tag_5009_};
return _res;
}
}
else
{
uint8_t v_tag_5011_; 
lean_dec(v_fst_5002_);
v_tag_5011_ = 1;
struct lean_results_1 _res = {v___y_5004_, v_tag_5011_};
return _res;
}
}
case 2:
{
lean_object* v_snd_5012_; lean_object* v_snd_5013_; lean_object* v_snd_5014_; lean_object* v_fst_5015_; lean_object* v_fst_5016_; lean_object* v___x_5017_; size_t v_sz_5018_; lean_object* v___y_5019_; uint8_t v___y_5020_; 
v_snd_5012_ = lean_ctor_get(v___y_4992_, 1);
v_snd_5013_ = lean_ctor_get(v_snd_5012_, 1);
v_snd_5014_ = lean_ctor_get(v_snd_5013_, 1);
lean_inc(v_snd_5014_);
v_fst_5015_ = lean_ctor_get(v___y_4992_, 0);
lean_inc(v_fst_5015_);
lean_dec(v___y_4992_);
v_fst_5016_ = lean_ctor_get(v_snd_5014_, 0);
lean_inc(v_fst_5016_);
lean_dec(v_snd_5014_);
v___x_5017_ = lean_box(0);
v_sz_5018_ = lean_array_size(v_fst_5016_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__5(v_fst_5016_, v_sz_5018_, v___x_4981_, v___x_5017_);
v___y_5019_ = _res.v0;
v___y_5020_ = _res.v1;
}
lean_dec(v_fst_5016_);
if (v___y_5020_ == 0)
{
uint8_t v___x_5021_; 
lean_dec(v___y_5019_);
v___x_5021_ = lean_unbox(v_fst_5015_);
lean_dec(v_fst_5015_);
if (v___x_5021_ == 0)
{
uint8_t v_tag_5022_; lean_object* v___x_5023_; 
v_tag_5022_ = 0;
v___x_5023_ = l_Lake_BuiltinLint_run___boxed__const__1;
struct lean_results_1 _res = {v___x_5023_, v_tag_5022_};
return _res;
}
else
{
uint8_t v_tag_5024_; lean_object* v___x_5025_; 
v_tag_5024_ = 0;
v___x_5025_ = l_Lake_BuiltinLint_run___boxed__const__2;
struct lean_results_1 _res = {v___x_5025_, v_tag_5024_};
return _res;
}
}
else
{
uint8_t v_tag_5026_; 
lean_dec(v_fst_5015_);
v_tag_5026_ = 1;
struct lean_results_1 _res = {v___y_5019_, v_tag_5026_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v_tag_5027_; 
v_tag_5027_ = 1;
struct lean_results_1 _res = {v___y_4992_, v_tag_5027_};
return _res;
}
}
else
{
uint8_t v_tag_5028_; 
lean_dec_ref(v_checkImports_4982_);
lean_dec_ref(v_mods_4973_);
lean_dec_ref(v_args_4971_);
v_tag_5028_ = 1;
struct lean_results_1 _res = {v___y_4983_, v_tag_5028_};
return _res;
}
}
else
{
lean_object* v___x_5029_; lean_object* v___y_5030_; uint8_t v___y_5031_; 
lean_dec_ref(v_mods_4973_);
lean_dec_ref(v_args_4971_);
v___x_5029_ = ((lean_object*)(l_Lake_BuiltinLint_run___closed__3));
{
struct lean_results_1 _res = l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17(v___x_5029_);
v___y_5030_ = _res.v0;
v___y_5031_ = _res.v1;
}
if (v___y_5031_ == 0)
{
uint8_t v_tag_5032_; lean_object* v___x_5033_; 
lean_dec(v___y_5030_);
v_tag_5032_ = 0;
v___x_5033_ = l_Lake_BuiltinLint_run___boxed__const__2;
struct lean_results_1 _res = {v___x_5033_, v_tag_5032_};
return _res;
}
else
{
uint8_t v_tag_5034_; 
v_tag_5034_ = 1;
struct lean_results_1 _res = {v___y_5030_, v_tag_5034_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_run___boxed(lean_object* v_args_5035_, lean_object* v_a_5036_){
_start:
{
lean_object* v_res_5037_; 
{
struct lean_results_1 _res = l_Lake_BuiltinLint_run(v_args_5035_);
v_res_5037_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5037_, 0, _res.v0);
}
return v_res_5037_;
}
}
lean_object* runtime_initialize_Lean_Linter_EnvLinter(uint8_t builtin);
lean_object* runtime_initialize_Lean_Linter_PersistentLintLog(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_DocString_Builtin_Postponed(uint8_t builtin);
lean_object* runtime_initialize_Lean_Linter_CodeQuality(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_CLI_BuiltinLint(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Lean_Linter_EnvLinter(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Linter_PersistentLintLog(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_DocString_Builtin_Postponed(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Linter_CodeQuality(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lake_BuiltinLint_instInhabitedExceptionRecord_default = _init_l_Lake_BuiltinLint_instInhabitedExceptionRecord_default();
lean_mark_persistent(l_Lake_BuiltinLint_instInhabitedExceptionRecord_default);
l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_instInhabitedExceptionRecord = _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_instInhabitedExceptionRecord();
lean_mark_persistent(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_instInhabitedExceptionRecord);
l_Lake_BuiltinLint_run___boxed__const__1 = _init_l_Lake_BuiltinLint_run___boxed__const__1();
lean_mark_persistent(l_Lake_BuiltinLint_run___boxed__const__1);
l_Lake_BuiltinLint_run___boxed__const__2 = _init_l_Lake_BuiltinLint_run___boxed__const__2();
lean_mark_persistent(l_Lake_BuiltinLint_run___boxed__const__2);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_CLI_BuiltinLint(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Linter_EnvLinter(uint8_t builtin);
lean_object* initialize_Lean_Linter_PersistentLintLog(uint8_t builtin);
lean_object* initialize_Lean_Elab_DocString_Builtin_Postponed(uint8_t builtin);
lean_object* initialize_Lean_Linter_CodeQuality(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_CLI_BuiltinLint(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Linter_EnvLinter(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Linter_PersistentLintLog(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_DocString_Builtin_Postponed(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Linter_CodeQuality(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_CLI_BuiltinLint(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_CLI_BuiltinLint(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_CLI_BuiltinLint(builtin);
}
#ifdef __cplusplus
}
#endif
